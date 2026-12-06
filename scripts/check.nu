#!/usr/bin/env nu
# The gate: docs/spec/milestone-1.md § Verification. Any failing command
# stops it, so the quick checks come first. `--verdict` runs the everyday
# checker before its own kernel, so the spec's step 2 is inside it. With
# --strict, the acceptance list requires every law it names, done ticket or
# not, and every stated law needs a proof PROOF.bend reaches.

def step [name: string] {
  print $"\n== ($name)"
}

# The working tree's pmc-tools: the dev shell's is as old as the shell.
def --wrapped pmc-tools [...args] {
  ^timeout 1500 cargo run --quiet --release --manifest-path tools/pmc-tools/Cargo.toml -- ...$args
}

def main [--strict, --jobs: int = 6] {
  cd ($env.FILE_PWD | path dirname)

  step "no @unsafe or foreign import outside kernel/main.bend"
  let unsafe = glob --no-dir kernel/**/*.bend
    | each {|f| $f | path relative-to (pwd) }
    | where $it != "kernel/main.bend"
    | each {|f| open --raw $f | lines | enumerate | where {|l| $l.item =~ '@unsafe|^\s*def\s+\S+\?\(|^\s*import\s+"' } | each {|l| $"($f):($l.index + 1):($l.item)" } }
    | flatten
  if ($unsafe | is-not-empty) {
    $unsafe | each {|l| print $l }
    error make {msg: "unsafe or foreign code outside kernel/main.bend"}
  }

  step "acceptance list, and laws whose meaning changed since main"
  pmc-tools acceptance --self-test
  pmc-tools acceptance --base origin/main ...(if $strict { [--strict] } else { [] })

  step "kernel/tests/vectors/ is current"
  pmc-tools gen-vectors --check

  step "bend kernel/PROOF.bend --verdict"
  ^timeout 1500 bend kernel/PROOF.bend --verdict

  step "kernel tests"
  ^nu scripts/test-kernel.nu --strict --jobs $jobs

  step "cargo test (edge), with the compiled kernel behind its link"
  mkdir build
  ^timeout 1500 bend kernel/main.bend -o build/kernel
  with-env {KERNEL_BIN: (pwd | path join build/kernel), REQUIRE_KERNEL: "1"} { cd edge; ^timeout 1500 cargo test --quiet }

  step "cargo test (pmc-tools)"
  do { cd tools/pmc-tools; ^timeout 1500 cargo test --quiet --release }

  step "ngap: generated code is current and agrees with pycrate on the NGAP vectors"
  pmc-tools ngap check tools/ngap-gen/asn kernel/ngap/gen
  ^python3 -I tools/ngap-gen/oracle.py

  print "\nCHECK OK"
}
