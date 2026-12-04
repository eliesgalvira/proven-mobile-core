#!/usr/bin/env python3
"""Differential oracle: pycrate's APER runtime against our codec on the NGAP vectors.

Every NGAP message in VECTORS is decoded by pycrate (from the pinned ASN.1,
compiled to a runtime module in a temporary directory) and by our codec
(tools/ngap-gen/oracle.bend, built with bend, which reads the same files in
the same order); both are printed in show.bend's normal form and must agree.
`pmc-tools ngap schema` says how each generated type prints. pycrate must also
re-encode each message to its octets, and a hand-made message's octets must be
pycrate's encoding of its `jer` value. Messages no vector holds, which
oracle.bend builds with the kernel's encoder and prints in hex after the
vectors, are compared the same way.
pycrate 0.8.1 gets a value in fragments (X.691 §11.9.3.8) wrong both ways, so
`defragment` and `fragment` below take the place of its two functions: what
agrees at 16384 bits and beyond is the value and everything around the
fragments, laid out by pycrate, and the fragments as laid out here.
pycrate stays the reference until a Rust APER codec independent of the
generator decodes this ASN.1 faithfully: docs/research/ngap-oracle-in-rust.md.
Run with python -I from the repository root; exits 1 on any difference.
"""
import json
import pathlib
import subprocess
import sys
import tempfile

from pycrate_asn1c.asnproc import compile_text, generate_modules
from pycrate_asn1c.generator import PycrateGenerator
from pycrate_asn1rt import codecs

ROOT = pathlib.Path(__file__).resolve().parents[2]
ASN = ROOT / "tools/ngap-gen/asn"
VECTORS = ["test-vectors/capture/vectors.json", "test-vectors/capture/handover.json", "test-vectors/hand/ngap-handover.json"]
CRIT = {"reject": 0, "ignore": 1, "notify": 2}
KIND = {"initiatingMessage": 0, "successfulOutcome": 1, "unsuccessfulOutcome": 2}
BITS = {"Bits", "ABits", "XBits", "BitStr", "XBitStr", "UBitStr", "WBitStr"}
FRAGMENT = 16384


def defragment(cla, char, ldet, bits=False):
    """The items of a value in fragments, `ldet` its first length, and how
    many they are. pycrate's `decode_fragbytes` leaves the first fragment out
    of the count and has the last length in it twice: 16384 bits read as 0."""
    unit = 1 if bits else 8
    parts, total = [], 0
    while True:
        parts.append(char.get_bytes(unit * ldet))
        cla._off[-1] += unit * ldet
        total += ldet
        if ldet % FRAGMENT or not ldet:
            return b"".join(parts), total
        ldet = cla.decode_count(char)


def fragment(cla, buf, bits=None):
    """The lengths and items of a value in fragments: the most of one to four
    times 16K items under each length, then the rest under its own. pycrate's
    `encode_fragbytes` slices a bit string's second fragment `buf[off:off+fs>>3]`,
    the shift taken last: 131072 bits come out as 9254 octets."""
    unit = 1 if bits else 8
    out, at, left = cla.encode_pad() if cla._off[-1] % 8 else [], 0, bits or len(buf)
    while True:
        whole = min(left // FRAGMENT, 4) * FRAGMENT
        n = whole or left
        out += cla.encode_count(n) + [(codecs.T_BYTES, buf[at // 8:(at + unit * n + 7) // 8], unit * n)]
        cla._off[-1] += unit * n
        at, left = at + unit * n, left - n
        if not whole:
            return out


codecs.ASN1CodecPER.decode_fragbytes = classmethod(defragment)
codecs.ASN1CodecPER.encode_fragbytes = classmethod(fragment)


def schema():
    cmd = ["cargo", "run", "--quiet", "--release", "--manifest-path", str(ROOT / "tools/pmc-tools/Cargo.toml"), "--", "ngap", "schema", str(ASN)]
    return json.loads(subprocess.run(cmd, check=True, capture_output=True, text=True).stdout)


def runtime(tmp):
    """pycrate's runtime objects for the pinned ASN.1, by type name."""
    files = sorted(ASN.glob("*.asn"))
    compile_text([f.read_text() for f in files], filenames=[f.name for f in files])
    path = pathlib.Path(tmp) / "ngap_rt.py"
    generate_modules(PycrateGenerator, str(path))
    sys.path.insert(0, tmp)
    import ngap_rt
    objs = {}
    for mod in (ngap_rt.NGAP_CommonDataTypes, ngap_rt.NGAP_IEs, ngap_rt.NGAP_PDU_Contents, ngap_rt.NGAP_PDU_Descriptions):
        for name in mod._all_:
            objs[name._name] = name
    return objs


class Normal:
    """The normal form of pycrate values, as show.bend prints ours."""

    def __init__(self, types, objs):
        self.types, self.objs = types, objs

    def octets(self, val):
        """Octets of a value pycrate decoded inside an open or containing type."""
        if isinstance(val, tuple) and isinstance(val[0], str):
            obj = self.objs[val[0]]
            obj.set_val(val[1])
            return obj.to_aper()
        return val

    def raw_ie(self, d, key):
        return f"{d['id']}/{CRIT[d['criticality']]}/{self.octets(d[key]).hex()}"

    def show(self, val, name):
        t = self.types[name]
        return getattr(self, t["kind"])(t, val)

    def exts(self, t, val):
        return "[" + "".join("," + self.raw_ie(d, "extensionValue") for d in val) + "]"

    def ie(self, t, val):
        return self.raw_ie(val, "value")

    def record(self, t, val):
        return "{" + ",".join(self.show(val[asn], ft) if asn in val else "-" for asn, ft in t["fields"]) + "}"

    def choice(self, t, val):
        j = [asn for asn, _ in t["alts"]].index(val[0])
        return f"{j}:" + self.show(val[1], t["alts"][j][1])

    def list(self, t, val):
        return "[" + "".join("," + self.show(x, t["item"]) for x in val) + "]"

    def message(self, t, val):
        known = dict(t["ies"])
        out = []
        for d in val["protocolIEs"]:
            tn, v = d["value"]
            shown = self.show(v, tn) if known.get(d["id"]) == tn else self.octets(d["value"]).hex()
            out.append(f",{d['id']}/{CRIT[d['criticality']]}/{shown}")
        return "[" + "".join(out) + "]"

    def alias(self, t, val):
        p = t["prim"]
        if t["contains"] is not None:
            return self.show(val[1], t["contains"])
        if p in ("Int", "AInt"):
            return str(val)
        if p in ("XInt", "XBig"):
            if t["lb"] <= val <= t["ub"]:
                return str(val) if p == "XInt" else unsigned(val).hex()
            return "x" + signed(val).hex()
        if p == "Big":
            return unsigned(val).hex()
        if p == "Enum":
            i = t["values"].index(val)
            return str(i) if i < t["root_count"] else f"x{i - t['root_count']}"
        if p in BITS:
            n, width = val
            return "b" + (format(n, f"0{width}b") if width else "")
        if p in ("Str", "XStr", "UStr"):
            return val.encode("ascii").hex()
        return self.octets(val).hex()


def unsigned(n):
    return n.to_bytes(max(1, (n.bit_length() + 7) // 8), "big")


def signed(n):
    length = (n.bit_length() + 8) // 8
    return n.to_bytes(max(1, length), "big", signed=True)


def ours(tmp):
    binary = pathlib.Path(tmp) / "oracle"
    subprocess.run(["bend", str(ROOT / "tools/ngap-gen/oracle.bend"), "-o", str(binary)], check=True, stdout=subprocess.DEVNULL)
    out = subprocess.run([str(binary)], check=True, capture_output=True, text=True).stdout
    return [line.split(": ", 1) for line in out.splitlines() if line]


def main():
    types = schema()
    messages = [m for f in VECTORS for m in json.loads((ROOT / f).read_text())["messages"] if m["protocol"] == "NGAP"]
    with tempfile.TemporaryDirectory() as tmp:
        objs = runtime(tmp)
        bend = ours(tmp)
    messages += [{"message": name.split(" ")[0], "hex": name.split(" ")[1], "built": True} for name, _ in bend[len(messages):]]
    bend = [(name.split(" ")[0], line) for name, line in bend]
    normal = Normal(types, objs)
    pdu = objs["NGAP-PDU"]
    status = 0
    if len(bend) != len(messages):
        print(f"FAIL our codec printed {len(bend)} messages, the vectors have {len(messages)}")
        return 1
    for m, (name, theirs_line) in zip(messages, bend):
        raw = bytes.fromhex(m["hex"])
        where = f"frame {m['frame']}" if "frame" in m else "built" if "built" in m else "hand-made"
        pdu.from_aper(raw)
        kind, body = pdu.get_val()
        if pdu.to_aper() != raw:
            print(f"FAIL {m['message']}: pycrate does not re-encode the octets")
            status = 1
        if "jer" in m:
            pdu.from_jer(json.dumps(m["jer"]))
            if pdu.to_aper() != raw:
                print(f"FAIL {m['message']}: the octets are not pycrate's encoding of its jer value")
                status = 1
        expected = f"{KIND[kind]}/{body['procedureCode']}/{CRIT[body['criticality']]}/" + normal.show(body["value"][1], body["value"][0])
        if name != m["message"] or theirs_line != expected:
            status = 1
            print(f"FAIL {m['message']} ({where})\n  pycrate: {expected}\n  ours:    {theirs_line}")
        else:
            print(f"ok   {m['message']} ({where})")
    print("oracle agrees" if status == 0 else "oracle disagrees")
    return status


if __name__ == "__main__":
    sys.exit(main())
