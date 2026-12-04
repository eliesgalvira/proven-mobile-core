//! The blocks of a pcapng file, little-endian as Wireshark writes them on the test bench.

pub const SECTION: u32 = 0x0a0d0d0a;
pub const INTERFACE: u32 = 1;
pub const STATISTICS: u32 = 5;
pub const PACKET: u32 = 6;
pub const ETHERNET: u16 = 1;

pub struct Block<'a> {
    pub offset: usize,
    pub kind: u32,
    pub body: &'a [u8],
}

pub fn u16_at(data: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?))
}

pub fn u32_at(data: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?))
}

/// The blocks of `data`, ending at the first malformed one with its offset.
pub fn blocks(data: &[u8]) -> impl Iterator<Item = Result<Block<'_>, usize>> {
    let mut next = Some(0);
    std::iter::from_fn(move || {
        let offset = next.take()?;
        data.get(offset..offset + 12)?;
        let (kind, length) = (u32_at(data, offset)?, u32_at(data, offset + 4)? as usize);
        let Some(block) = data[offset..].get(..length).filter(|b| b.len() >= 12) else {
            return Some(Err(offset));
        };
        next = Some(offset + length);
        Some(Ok(Block { offset, kind, body: &block[8..length - 4] }))
    })
}

/// An Enhanced Packet Block's fields.
pub struct Packet<'a> {
    pub interface: usize,
    /// Ticks of the interface's clock.
    pub timestamp: u64,
    pub data: &'a [u8],
    pub options: &'a [u8],
}

impl<'a> Packet<'a> {
    pub fn parse(body: &'a [u8]) -> Option<Packet<'a>> {
        let field = |i: usize| u32_at(body, 4 * i);
        let captured = field(3)? as usize;
        let rest = body.get(20..)?;
        Some(Packet {
            interface: field(0)? as usize,
            timestamp: u64::from(field(1)?) << 32 | u64::from(field(2)?),
            data: rest.get(..captured)?,
            options: rest.get(captured.next_multiple_of(4)..).unwrap_or_default(),
        })
    }
}
