mod ir;
mod print;

pub use ir::{
    Block, BlockId, End, Graph, Instr, Layer, Letter, Op, Part, Piece,
    Reg, RegionId, Stepped,
};
pub use print::{print_graph, shown_end, shown_instr, shown_op, sign};

mod lower;

pub use lower::{
    PARKED, Untranslated, lower, lower_body, lower_body_lifted,
    lower_body_with_refs,
};

mod lifetimes;
mod liveness;

pub use lifetimes::{ends_on_edge, last_needed};
pub use liveness::{Reach, reachable};
pub use print::print_reach;

mod regions;

pub use regions::{Leaves, leaves, print_leaves, region_at};

mod freeing;

pub use freeing::{
    Freed, Where, freeing, freeing_all, placeholders, print_freed,
    print_freeing, returned_reads,
};
