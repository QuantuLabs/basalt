//! Pure SLH-DSA-SHA2-128s verification with the wallet's 256-byte message limit.
#![no_std]
#![forbid(unsafe_code)]

mod hash;
pub mod receipt;
use hash::sha256;

/// Bytes of the randomizer and the FORS signature, the first part of a signature.
pub const HEAD_LEN: usize = 2928;
/// Bytes of one hypertree layer: a WOTS+ signature and its authentication path.
pub const LAYER_LEN: usize = 704;
/// Hypertree layers in a signature.
pub const LAYERS: u8 = 7;

type Node = [u8; 16];
// PK.seed padded to one SHA-256 block, then the 22-byte compressed address.
type Block = [u8; 86 + 35 * 16];

fn address(block: &mut Block, layer: u8, tree: u64, kind: u8, keypair: u32) {
    block[64] = layer;
    block[65..73].copy_from_slice(&tree.to_be_bytes());
    block[73] = kind;
    block[74..78].copy_from_slice(&keypair.to_be_bytes());
    block[78..86].copy_from_slice(&[0; 8]);
}

#[inline(always)]
fn truncate(hash: &[u8; 32]) -> Node {
    let mut node = [0; 16];
    node.copy_from_slice(&hash[..16]);
    node
}

fn message_digest(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> [u8; 32] {
    let mut input = [0; 50 + 255 + 256];
    input[..16].copy_from_slice(&sig[..16]);
    input[16..48].copy_from_slice(pk);
    input[49] = ctx.len() as u8;
    let message_start = 50 + ctx.len();
    let end = message_start + msg.len();
    input[50..message_start].copy_from_slice(ctx);
    input[message_start..end].copy_from_slice(msg);
    let inner = sha256(&input[..end]);

    // MGF1 needs only counter zero for the 30 digest bytes.
    let mut mgf = [0; 68];
    mgf[..16].copy_from_slice(&sig[..16]);
    mgf[16..32].copy_from_slice(&pk[..16]);
    mgf[32..64].copy_from_slice(&inner);
    sha256(&mgf)
}

fn digest_indices(digest: &[u8; 32]) -> (u64, u32) {
    let tree = u64::from_be_bytes([
        0, digest[21], digest[22], digest[23], digest[24], digest[25], digest[26], digest[27],
    ]);
    let leaf = u16::from_be_bytes([digest[28], digest[29]]);
    (tree % (1 << 54), (leaf % 512) as u32)
}

fn fors_digit(digest: &[u8; 32], i: usize) -> u32 {
    let p = (i / 2) * 3;
    if i % 2 == 0 {
        ((digest[p] as u32) << 4) | ((digest[p + 1] as u32) >> 4)
    } else {
        (((digest[p + 1] as u32) & 15) << 8) | digest[p + 2] as u32
    }
}

fn ascend(block: &mut Block, mut node: Node, path: &[u8], mut index: u32, height: usize) -> Node {
    let mut j = 0;
    while j < height {
        let sibling = &path[j * 16..j * 16 + 16];
        if index % 2 == 0 {
            block[86..102].copy_from_slice(&node);
            block[102..118].copy_from_slice(sibling);
        } else {
            block[86..102].copy_from_slice(sibling);
            block[102..118].copy_from_slice(&node);
        }
        index >>= 1;
        block[81] = (j + 1) as u8;
        block[82..86].copy_from_slice(&index.to_be_bytes());
        node = truncate(&sha256(&block[..118]));
        j += 1;
    }
    node
}

fn fors_pk(block: &mut Block, sig: &[u8], digest: &[u8; 32], tree: u64, leaf: u32) -> Node {
    let mut roots = [0; 14 * 16];
    address(block, 0, tree, 3, leaf);
    let mut i = 0;
    while i < 14 {
        let index = ((i as u32) << 12) | fors_digit(digest, i);
        block[81] = 0;
        block[82..86].copy_from_slice(&index.to_be_bytes());
        let start = 16 + i * 208;
        block[86..102].copy_from_slice(&sig[start..start + 16]);
        let node = truncate(&sha256(&block[..102]));
        let root = ascend(block, node, &sig[start + 16..start + 208], index, 12);
        roots[i * 16..i * 16 + 16].copy_from_slice(&root);
        i += 1;
    }
    address(block, 0, tree, 4, leaf);
    block[86..310].copy_from_slice(&roots);
    truncate(&sha256(&block[..310]))
}

fn nibbles(byte: u8) -> (u8, u8) {
    (byte >> 4, byte & 15)
}

fn wots_lengths(message: &Node) -> [u8; 35] {
    let mut lengths = [0; 35];
    let mut checksum = 0u16;
    let mut i = 0;
    while i < 16 {
        let (hi, lo) = nibbles(message[i]);
        lengths[2 * i] = hi;
        lengths[2 * i + 1] = lo;
        checksum += 30 - hi as u16 - lo as u16;
        i += 1;
    }
    lengths[32] = (checksum >> 8) as u8;
    let (hi, lo) = nibbles(checksum as u8);
    lengths[33] = hi;
    lengths[34] = lo;
    lengths
}

#[inline(always)]
fn chain(block: &mut Block, mut step: usize) {
    while step < 15 {
        block[85] = step as u8;
        let digest = sha256(&block[..102]);
        block[86..102].copy_from_slice(&digest[..16]);
        step += 1;
    }
}

#[inline(never)]
fn xmss_pk(block: &mut Block, sig: &[u8], message: &Node, layer: u8, tree: u64, leaf: u32) -> Node {
    let lengths = wots_lengths(message);
    let mut endpoints = [0; 35 * 16];
    address(block, layer, tree, 0, leaf);
    let mut i = 0;
    while i < 35 {
        block[81] = i as u8;
        let start = i * 16;
        block[86..102].copy_from_slice(&sig[start..start + 16]);
        chain(block, lengths[i] as usize);
        endpoints[start..start + 16].copy_from_slice(&block[86..102]);
        i += 1;
    }
    address(block, layer, tree, 1, leaf);
    block[86..646].copy_from_slice(&endpoints);
    let node = truncate(&sha256(block));
    address(block, layer, tree, 2, 0);
    ascend(block, node, &sig[560..704], leaf, 9)
}

fn next_layer(tree: u64) -> (u64, u32) {
    (tree >> 9, (tree % 512) as u32)
}

/// A verification between two parts of a signature.
pub struct Progress {
    pub node: [u8; 16],
    pub tree: u64,
    pub leaf: u32,
    pub layers: u8,
}

fn seeded(seed: &[u8]) -> Block {
    let mut block = [0; 646];
    block[..16].copy_from_slice(seed);
    block
}

/// Reads the head of a signature: the FORS public key and the hypertree position.
pub fn begin(pk: &[u8; 32], context: &[u8], message: &[u8], head: &[u8]) -> Option<Progress> {
    if context.len() > 255 || message.len() > 256 || head.len() != HEAD_LEN {
        return None;
    }
    let digest = message_digest(pk, context, message, head);
    let (tree, leaf) = digest_indices(&digest);
    let mut block = seeded(&pk[..16]);
    let node = fors_pk(&mut block, head, &digest, tree, leaf);
    Some(Progress {
        node,
        tree,
        leaf,
        layers: 0,
    })
}

/// Climbs one or more whole hypertree layers, in order.
pub fn advance(seed: &[u8; 16], progress: &Progress, layers: &[u8]) -> Option<Progress> {
    let count = layers.len() / LAYER_LEN;
    if progress.layers >= LAYERS
        || count == 0
        || layers.len() % LAYER_LEN != 0
        || count > (LAYERS - progress.layers) as usize
    {
        return None;
    }
    let mut block = seeded(seed);
    let mut node = progress.node;
    let (mut tree, mut leaf) = (progress.tree, progress.leaf);
    let mut i = 0;
    while i < count {
        let start = i * LAYER_LEN;
        node = xmss_pk(
            &mut block,
            &layers[start..start + LAYER_LEN],
            &node,
            progress.layers + i as u8,
            tree,
            leaf,
        );
        (tree, leaf) = next_layer(tree);
        i += 1;
    }
    Some(Progress {
        node,
        tree,
        leaf,
        layers: progress.layers + count as u8,
    })
}

/// Whether every layer was climbed and the top node is the public root.
pub fn complete(pk: &[u8; 32], progress: &Progress) -> bool {
    let mut diff = 0;
    let mut i = 0;
    while i < 16 {
        diff |= pk[16 + i] ^ progress.node[i];
        i += 1;
    }
    progress.layers == LAYERS && diff == 0
}

fn seed(pk: &[u8; 32]) -> [u8; 16] {
    let mut seed = [0; 16];
    seed.copy_from_slice(&pk[..16]);
    seed
}

/// Verifies a pure FIPS 205 signature under the supplied public key and context.
pub fn verify(pk: &[u8; 32], context: &[u8], message: &[u8], signature: &[u8; 7856]) -> bool {
    let Some(progress) = begin(pk, context, message, &signature[..HEAD_LEN]) else {
        return false;
    };
    match advance(&seed(pk), &progress, &signature[HEAD_LEN..]) {
        Some(progress) => complete(pk, &progress),
        None => false,
    }
}
