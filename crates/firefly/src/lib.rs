//! Firefly: a binary goes in, functions in a simpler form come out, each with what is known about its being the
//! same.

pub mod agent;
pub mod builtin;
pub mod cexpr;
pub mod cname;
pub mod contract;
pub mod emulate;
mod fold;
pub mod gate;
mod known;
pub mod mcp;
pub mod oracle;
pub mod pseudo;
pub mod report;
pub mod sample;
pub mod shape;
mod stack;
pub mod text;
pub mod triage;
pub mod work;
