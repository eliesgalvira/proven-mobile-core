//! TS 35.206 Milenage and the TS 33.501 key derivations, independent of the kernel's own.

use aes::cipher::{BlockCipherEncrypt, KeyInit};
use aes::Aes128;
use cmac::{Cmac, Mac};
use hmac::Hmac;
use sha2::{Digest, Sha256};

pub type Block = [u8; 16];

pub fn aes(key: &Block, block: Block) -> Block {
    let mut block = block.into();
    Aes128::new(&(*key).into()).encrypt_block(&mut block);
    block.into()
}

pub fn xor<const N: usize>(a: [u8; N], b: [u8; N]) -> [u8; N] {
    std::array::from_fn(|i| a[i] ^ b[i])
}

/// AES-128 in counter mode from the initial counter block.
pub fn aes_ctr(key: &Block, initial: &Block, data: &[u8]) -> Vec<u8> {
    let stream = (0..).flat_map(|i| aes(key, u128::from_be_bytes(*initial).wrapping_add(i).to_be_bytes()));
    data.iter().zip(stream).map(|(a, b)| a ^ b).collect()
}

pub struct Milenage {
    pub mac_a: [u8; 8],
    pub mac_s: [u8; 8],
    pub res: [u8; 8],
    pub ak: [u8; 6],
    pub ck: Block,
    pub ik: Block,
    pub ak_star: [u8; 6],
}

fn part<const N: usize>(block: Block, at: usize) -> [u8; N] {
    std::array::from_fn(|i| block[at + i])
}

pub fn milenage(k: &Block, opc: Block, rand: Block, sqn: [u8; 6], amf: [u8; 2]) -> Milenage {
    let temp = aes(k, xor(rand, opc));
    let out = |input: Block, rotation: u32, constant: u128| {
        let rotated = u128::from_be_bytes(xor(input, opc)).rotate_left(rotation);
        (rotated ^ constant).to_be_bytes()
    };
    let in1: Block = std::array::from_fn(|i| if i % 8 < 6 { sqn[i % 8] } else { amf[i % 8 - 6] });
    let out1 = xor(aes(k, xor(temp, out(in1, 64, 0))), opc);
    let [out2, out3, out4, out5] = [(0, 1), (32, 2), (64, 4), (96, 8)].map(|(r, c)| xor(aes(k, out(temp, r, c)), opc));
    Milenage { mac_a: part(out1, 0), mac_s: part(out1, 8), res: part(out2, 8), ak: part(out2, 0), ck: out3, ik: out4, ak_star: part(out5, 0) }
}

pub fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
    let mut mac = Hmac::<Sha256>::new_from_slice(key).expect("HMAC takes any key length");
    mac.update(data);
    mac.finalize().into_bytes().into()
}

/// The KDF of TS 33.220 Annex B: each parameter is followed by its length.
pub fn kdf(key: &[u8], fc: u8, parameters: &[&[u8]]) -> [u8; 32] {
    let mut input = vec![fc];
    for p in parameters {
        input.extend_from_slice(p);
        input.extend_from_slice(&(p.len() as u16).to_be_bytes());
    }
    hmac_sha256(key, &input)
}

/// The last 16 bytes of a KDF's output.
pub fn low(key: [u8; 32]) -> Block {
    std::array::from_fn(|i| key[16 + i])
}

/// 128-NIA2 (TS 33.501 Annex D.3.1.3).
pub fn nia2(key: &Block, count: u32, bearer: u8, downlink: bool, message: &[u8]) -> [u8; 4] {
    let mut mac = Cmac::<Aes128>::new(&(*key).into());
    mac.update(&count.to_be_bytes());
    mac.update(&[bearer << 3 | u8::from(downlink) << 2, 0, 0, 0]);
    mac.update(message);
    let tag: Block = mac.finalize().into_bytes().into();
    part(tag, 0)
}

/// The ANSI X9.63 KDF's first `N` bytes.
pub fn x963_kdf<const N: usize>(secret: &[u8], shared_info: &[u8]) -> [u8; N] {
    let block = |i: u32| Sha256::new().chain_update(secret).chain_update(i.to_be_bytes()).chain_update(shared_info).finalize();
    let stream: Vec<u8> = (1..).map(block).take(N.div_ceil(32)).flatten().collect();
    std::array::from_fn(|i| stream[i])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bytes<const N: usize>(hex: &str) -> [u8; N] {
        hex::decode(hex).unwrap().try_into().unwrap()
    }

    /// TS 35.208 §4.3, test set 1.
    #[test]
    fn milenage_test_set_1() {
        let k = bytes("465b5ce8b199b49faa5f0a2ee238a6bc");
        let m = milenage(&k, bytes("cd63cb71954a9f4e48a5994e37a02baf"), bytes("23553cbe9637a89d218ae64dae47bf35"), bytes("ff9bb4d0b607"), bytes("b9b9"));
        assert_eq!(hex::encode(m.mac_a), "4a9ffac354dfafb3");
        assert_eq!(hex::encode(m.mac_s), "01cfaf9ec4e871e9");
        assert_eq!(hex::encode(m.res), "a54211d5e3ba50bf");
        assert_eq!(hex::encode(m.ak), "aa689c648370");
        assert_eq!(hex::encode(m.ck), "b40ba9a3c58b2a05bbf0d987b21bf8cb");
        assert_eq!(hex::encode(m.ik), "f769bcd751044604127672711c6d3441");
        assert_eq!(hex::encode(m.ak_star), "451e8beca43b");
    }

    /// TS 33.401 §C.2, 128-EIA2's test set 1, on whole bytes: 128-NIA2 is the same function.
    #[test]
    fn nia2_is_cmac_over_the_count_bearer_and_direction() {
        let key = bytes("d3c5d592327fb11c4035c6680af8c6d1");
        assert_eq!(hex::encode(nia2(&key, 0x398a59b4, 0x1a, true, &bytes::<8>("484583d5afe082ae"))), "b93787e6");
    }

    /// SP 800-38A §F.5.1.
    #[test]
    fn counter_mode_goes_past_one_block_and_its_carry() {
        let (key, counter) = (bytes("2b7e151628aed2a6abf7158809cf4f3c"), bytes("f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff"));
        let plain: [u8; 32] = bytes("6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51");
        assert_eq!(hex::encode(aes_ctr(&key, &counter, &plain)), "874d6191b620e3261bef6864990db6ce9806f66b7970fdff8617187bb9fffdff");
    }
}
