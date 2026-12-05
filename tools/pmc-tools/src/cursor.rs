//! Reads a message from its front, failing where it ends early.

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy)]
pub struct Cursor<'a>(pub &'a [u8]);

impl<'a> Cursor<'a> {
    pub fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (taken, rest) = self.0.split_at_checked(n).ok_or_else(|| format!("{n} bytes expected where {} are left", self.0.len()))?;
        self.0 = rest;
        Ok(taken)
    }

    /// A big-endian number of `n` bytes, at most 8.
    pub fn number(&mut self, n: usize) -> Result<u64> {
        Ok(self.take(n)?.iter().fold(0, |value, &byte| value << 8 | u64::from(byte)))
    }

    pub fn u8(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }

    pub fn u16(&mut self) -> Result<u16> {
        self.number(2).map(|n| n as u16)
    }

    pub fn u32(&mut self) -> Result<u32> {
        self.number(4).map(|n| n as u32)
    }

    /// Bytes after their length, a number of `n` bytes.
    pub fn sized(&mut self, n: usize) -> Result<&'a [u8]> {
        let length = self.number(n)?;
        self.take(length as usize)
    }
}
