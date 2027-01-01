# Compiler/Native proofs: structural views and dispatch combinators
# ==================================================================
#
# Target-agnostic single-hit masked dispatchers, category/child-shape views,
# and structural eliminators/inductions for Nt.Cell, Nt.Wd, Nt.Exp, Nt.Ins,
# Nt.Test, Nt.Op, and Nt.Prim.

import Base
import ../../../Shared/f32.bend as F
import ../../../Book/impl.bend as Bk
import ../impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/view_pick.bend as P
import ../../../Shared/proofs/nums.bend as Nu

# Local slots and native register banks both count words.
def Wds.length(xs: List<&2, Nt.Wd>) -> Nat:
  List.length(&2, Nt.Wd, xs)

# =========================================================================
# 1. Nt.Cell (6 constructors)
# 0:ctor 1:pair 2:con 3:fun 4:exp 5:frame
# =========================================================================

def cell.sees(-R: Type, -d: Nt.Cell -> R) -> Nt.Cell -> R -> Type:
  P.cases(Nt.Cell -> R -> Type,
    \{Nt.Cell.ctor: k => n => P.Mark(R, d(Nt.Cell.ctor{k, n}));
    \{Nt.Cell.pair: q => P.Mark(R, d(Nt.Cell.pair{q}));
    \{Nt.Cell.con: P.Mark(R, d(Nt.Cell.con{}));
    \{Nt.Cell.fun: P.Mark(R, d(Nt.Cell.fun{}));
    \{Nt.Cell.exp: P.Mark(R, d(Nt.Cell.exp{}));
    \{Nt.Cell.frame: P.Mark(R, d(Nt.Cell.frame{})); \{}}}}}}})

def cell.def_f(-R: Type, d: Nt.Cell -> R) -> Nt.Cell -> R:
  \{Nt.Cell.ctor: k => n => d(Nt.Cell.ctor{k, n});
  \{Nt.Cell.pair: q => d(Nt.Cell.pair{q});
  \{Nt.Cell.con: d(Nt.Cell.con{});
  \{Nt.Cell.fun: d(Nt.Cell.fun{});
  \{Nt.Cell.exp: d(Nt.Cell.exp{});
  \{Nt.Cell.frame: d(Nt.Cell.frame{}); \{}}}}}}}

def cell.mask_f(+idx: Nat, -R: Type, f: Nt.Cell -> R, d: Nt.Cell -> R) -> Nt.Cell -> R:
  \{Nt.Cell.ctor: +k => +n => P.mask.f(Nat.is_eq(idx, 0n), R, f(Nt.Cell.ctor{k, n}), d(Nt.Cell.ctor{k, n}));
  \{Nt.Cell.pair: +q => P.mask.f(Nat.is_eq(idx, 1n), R, f(Nt.Cell.pair{q}), d(Nt.Cell.pair{q}));
  \{Nt.Cell.con: P.mask.f(Nat.is_eq(idx, 2n), R, f(Nt.Cell.con{}), d(Nt.Cell.con{}));
  \{Nt.Cell.fun: P.mask.f(Nat.is_eq(idx, 3n), R, f(Nt.Cell.fun{}), d(Nt.Cell.fun{}));
  \{Nt.Cell.exp: P.mask.f(Nat.is_eq(idx, 4n), R, f(Nt.Cell.exp{}), d(Nt.Cell.exp{}));
  \{Nt.Cell.frame: P.mask.f(Nat.is_eq(idx, 5n), R, f(Nt.Cell.frame{}), d(Nt.Cell.frame{})); \{}}}}}}}

def Cell.HitF(idx: Nat, -R: Type, f: Nt.Cell -> R, G: Nt.Cell -> R -> Type) -> Type:
  match idx:
    case 0n: @+k: List<&2, Word(8n)> -> @+n: Nat -> G(Nt.Cell.ctor{k, n}, P.applied(Nt.Cell, R, f, Nt.Cell.ctor{k, n}))
    case 1n: @+q: Bk.Quan -> G(Nt.Cell.pair{q}, P.applied(Nt.Cell, R, f, Nt.Cell.pair{q}))
    case 2n: G(Nt.Cell.con{}, P.applied(Nt.Cell, R, f, Nt.Cell.con{}))
    case 3n: G(Nt.Cell.fun{}, P.applied(Nt.Cell, R, f, Nt.Cell.fun{}))
    case 4n: G(Nt.Cell.exp{}, P.applied(Nt.Cell, R, f, Nt.Cell.exp{}))
    case 5n: G(Nt.Cell.frame{}, P.applied(Nt.Cell, R, f, Nt.Cell.frame{}))
    case _: Unit

def cell.at.f(+idx: Nat, -R: Type, t: Nt.Cell, -f: Nt.Cell -> R, -d: Nt.Cell -> R, -G: Nt.Cell -> R -> Type,
  hd: @+x: Nt.Cell -> G(x, d(x)),
  e: {cell.sees(R, cell.mask_f(idx, R, f, d)) == cell.sees(R, cell.def_f(R, d)) : Nt.Cell -> R -> Type},
  hit: Cell.HitF(idx, R, f, G)) -> G(t, f(t)):
  match t:
    case Nt.Cell.ctor{+k, +n}: P.at.f(idx, 0n, R, f(Nt.Cell.ctor{k, n}), d(Nt.Cell.ctor{k, n}), r => G(Nt.Cell.ctor{k, n}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.ctor{k, n}), P.point(Nt.Cell, R, Nt.Cell.ctor{k, n}, cell.sees(R, cell.mask_f(idx, R, f, d)), cell.sees(R, cell.def_f(R, d)), e, d(Nt.Cell.ctor{k, n}), {==}), hit, h => h(k, n))
    case Nt.Cell.pair{+q}: P.at.f(idx, 1n, R, f(Nt.Cell.pair{q}), d(Nt.Cell.pair{q}), r => G(Nt.Cell.pair{q}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.pair{q}), P.point(Nt.Cell, R, Nt.Cell.pair{q}, cell.sees(R, cell.mask_f(idx, R, f, d)), cell.sees(R, cell.def_f(R, d)), e, d(Nt.Cell.pair{q}), {==}), hit, h => h(q))
    case Nt.Cell.con{}: P.at.f(idx, 2n, R, f(Nt.Cell.con{}), d(Nt.Cell.con{}), r => G(Nt.Cell.con{}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.con{}), P.point(Nt.Cell, R, Nt.Cell.con{}, cell.sees(R, cell.mask_f(idx, R, f, d)), cell.sees(R, cell.def_f(R, d)), e, d(Nt.Cell.con{}), {==}), hit, h => h)
    case Nt.Cell.fun{}: P.at.f(idx, 3n, R, f(Nt.Cell.fun{}), d(Nt.Cell.fun{}), r => G(Nt.Cell.fun{}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.fun{}), P.point(Nt.Cell, R, Nt.Cell.fun{}, cell.sees(R, cell.mask_f(idx, R, f, d)), cell.sees(R, cell.def_f(R, d)), e, d(Nt.Cell.fun{}), {==}), hit, h => h)
    case Nt.Cell.exp{}: P.at.f(idx, 4n, R, f(Nt.Cell.exp{}), d(Nt.Cell.exp{}), r => G(Nt.Cell.exp{}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.exp{}), P.point(Nt.Cell, R, Nt.Cell.exp{}, cell.sees(R, cell.mask_f(idx, R, f, d)), cell.sees(R, cell.def_f(R, d)), e, d(Nt.Cell.exp{}), {==}), hit, h => h)
    case Nt.Cell.frame{}: P.at.f(idx, 5n, R, f(Nt.Cell.frame{}), d(Nt.Cell.frame{}), r => G(Nt.Cell.frame{}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.frame{}), P.point(Nt.Cell, R, Nt.Cell.frame{}, cell.sees(R, cell.mask_f(idx, R, f, d)), cell.sees(R, cell.def_f(R, d)), e, d(Nt.Cell.frame{}), {==}), hit, h => h)

def cell.except(+idx: Nat, -R: Type, v: Nt.Cell, -f: Nt.Cell -> R, -g: Nt.Cell -> R,
  e: {cell.sees(R, cell.mask_f(idx, R, f, g)) == cell.sees(R, cell.def_f(R, g)) : Nt.Cell -> R -> Type},
  hit: Cell.HitF(idx, R, f, x => y => {y == g(x) : R})) -> {f(v) == g(v) : R}:
  cell.at.f(idx, R, v, f, g, x => y => {y == g(x) : R}, _ => {==}, e, hit)

def cell.eq(-R: Type, v: Nt.Cell, -f: Nt.Cell -> R, -g: Nt.Cell -> R,
  e: {cell.sees(R, cell.def_f(R, f)) == cell.sees(R, cell.def_f(R, g)) : Nt.Cell -> R -> Type}) -> {f(v) == g(v) : R}:
  cell.at.f(6n, R, v, f, g, x => y => {y == g(x) : R}, _ => {==}, e, Unit{})

# =========================================================================
# 2. Nt.Wd (21 constructors)
# 0:ptr 1:ctor 2:odd 3:lab 4:rfl 5:opq 6:nil 7:nat 8:word 9:u32
# 10:fun 11:exp 12:none 13:hdr 14:fwd 15:adr 16:num 17:arr 18:flat
# 19:slot 20:raw
# =========================================================================

def wd.sees(-R: Type, -d: Nt.Wd -> R) -> Nt.Wd -> R -> Type:
  P.cases(Nt.Wd -> R -> Type,
    \{Nt.Wd.ptr: t => b => a => u => P.Mark(R, d(Nt.Wd.ptr{t, b, a, u}));
    \{Nt.Wd.ctor: k => P.Mark(R, d(Nt.Wd.ctor{k}));
    \{Nt.Wd.odd: k => P.Mark(R, d(Nt.Wd.odd{k}));
    \{Nt.Wd.lab: k => P.Mark(R, d(Nt.Wd.lab{k}));
    \{Nt.Wd.rfl: P.Mark(R, d(Nt.Wd.rfl{}));
    \{Nt.Wd.opq: P.Mark(R, d(Nt.Wd.opq{}));
    \{Nt.Wd.nil: P.Mark(R, d(Nt.Wd.nil{}));
    \{Nt.Wd.nat: n => P.Mark(R, d(Nt.Wd.nat{n}));
    \{Nt.Wd.word: n => w => P.Mark(R, d(Nt.Wd.word{n, w}));
    \{Nt.Wd.u32: w => P.Mark(R, d(Nt.Wd.u32{w}));
    \{Nt.Wd.fun: fn => P.Mark(R, d(Nt.Wd.fun{fn}));
    \{Nt.Wd.exp: fn => P.Mark(R, d(Nt.Wd.exp{fn}));
    \{Nt.Wd.none: P.Mark(R, d(Nt.Wd.none{}));
    \{Nt.Wd.hdr: n => fn => P.Mark(R, d(Nt.Wd.hdr{n, fn}));
    \{Nt.Wd.fwd: a => P.Mark(R, d(Nt.Wd.fwd{a}));
    \{Nt.Wd.adr: a => P.Mark(R, d(Nt.Wd.adr{a}));
    \{Nt.Wd.num: n => P.Mark(R, d(Nt.Wd.num{n}));
    \{Nt.Wd.arr: a => s => k => u => P.Mark(R, d(Nt.Wd.arr{a, s, k, u}));
    \{Nt.Wd.flat: ws => ps => P.Mark(R, d(Nt.Wd.flat{ws, ps}));
    \{Nt.Wd.slot: a => n => P.Mark(R, d(Nt.Wd.slot{a, n}));
    \{Nt.Wd.raw: bs => P.Mark(R, d(Nt.Wd.raw{bs})); \{}}}}}}}}}}}}}}}}}}}}}})

def wd.def_f(-R: Type, d: Nt.Wd -> R) -> Nt.Wd -> R:
  \{Nt.Wd.ptr: t => b => a => u => d(Nt.Wd.ptr{t, b, a, u});
  \{Nt.Wd.ctor: k => d(Nt.Wd.ctor{k});
  \{Nt.Wd.odd: k => d(Nt.Wd.odd{k});
  \{Nt.Wd.lab: k => d(Nt.Wd.lab{k});
  \{Nt.Wd.rfl: d(Nt.Wd.rfl{});
  \{Nt.Wd.opq: d(Nt.Wd.opq{});
  \{Nt.Wd.nil: d(Nt.Wd.nil{});
  \{Nt.Wd.nat: n => d(Nt.Wd.nat{n});
  \{Nt.Wd.word: n => w => d(Nt.Wd.word{n, w});
  \{Nt.Wd.u32: w => d(Nt.Wd.u32{w});
  \{Nt.Wd.fun: fn => d(Nt.Wd.fun{fn});
  \{Nt.Wd.exp: fn => d(Nt.Wd.exp{fn});
  \{Nt.Wd.none: d(Nt.Wd.none{});
  \{Nt.Wd.hdr: n => fn => d(Nt.Wd.hdr{n, fn});
  \{Nt.Wd.fwd: a => d(Nt.Wd.fwd{a});
  \{Nt.Wd.adr: a => d(Nt.Wd.adr{a});
  \{Nt.Wd.num: n => d(Nt.Wd.num{n});
  \{Nt.Wd.arr: a => s => k => u => d(Nt.Wd.arr{a, s, k, u});
  \{Nt.Wd.flat: ws => ps => d(Nt.Wd.flat{ws, ps});
  \{Nt.Wd.slot: a => n => d(Nt.Wd.slot{a, n});
  \{Nt.Wd.raw: bs => d(Nt.Wd.raw{bs}); \{}}}}}}}}}}}}}}}}}}}}}}

def wd.mask_f(+idx: Nat, -R: Type, f: Nt.Wd -> R, d: Nt.Wd -> R) -> Nt.Wd -> R:
  \{Nt.Wd.ptr: +t => +b => +a => +u => P.mask.f(Nat.is_eq(idx, 0n), R, f(Nt.Wd.ptr{t, b, a, u}), d(Nt.Wd.ptr{t, b, a, u}));
  \{Nt.Wd.ctor: +k => P.mask.f(Nat.is_eq(idx, 1n), R, f(Nt.Wd.ctor{k}), d(Nt.Wd.ctor{k}));
  \{Nt.Wd.odd: +k => P.mask.f(Nat.is_eq(idx, 2n), R, f(Nt.Wd.odd{k}), d(Nt.Wd.odd{k}));
  \{Nt.Wd.lab: +k => P.mask.f(Nat.is_eq(idx, 3n), R, f(Nt.Wd.lab{k}), d(Nt.Wd.lab{k}));
  \{Nt.Wd.rfl: P.mask.f(Nat.is_eq(idx, 4n), R, f(Nt.Wd.rfl{}), d(Nt.Wd.rfl{}));
  \{Nt.Wd.opq: P.mask.f(Nat.is_eq(idx, 5n), R, f(Nt.Wd.opq{}), d(Nt.Wd.opq{}));
  \{Nt.Wd.nil: P.mask.f(Nat.is_eq(idx, 6n), R, f(Nt.Wd.nil{}), d(Nt.Wd.nil{}));
  \{Nt.Wd.nat: +n => P.mask.f(Nat.is_eq(idx, 7n), R, f(Nt.Wd.nat{n}), d(Nt.Wd.nat{n}));
  \{Nt.Wd.word: +n => +w => P.mask.f(Nat.is_eq(idx, 8n), R, f(Nt.Wd.word{n, w}), d(Nt.Wd.word{n, w}));
  \{Nt.Wd.u32: +w => P.mask.f(Nat.is_eq(idx, 9n), R, f(Nt.Wd.u32{w}), d(Nt.Wd.u32{w}));
  \{Nt.Wd.fun: +fn => P.mask.f(Nat.is_eq(idx, 10n), R, f(Nt.Wd.fun{fn}), d(Nt.Wd.fun{fn}));
  \{Nt.Wd.exp: +fn => P.mask.f(Nat.is_eq(idx, 11n), R, f(Nt.Wd.exp{fn}), d(Nt.Wd.exp{fn}));
  \{Nt.Wd.none: P.mask.f(Nat.is_eq(idx, 12n), R, f(Nt.Wd.none{}), d(Nt.Wd.none{}));
  \{Nt.Wd.hdr: +n => +fn => P.mask.f(Nat.is_eq(idx, 13n), R, f(Nt.Wd.hdr{n, fn}), d(Nt.Wd.hdr{n, fn}));
  \{Nt.Wd.fwd: +a => P.mask.f(Nat.is_eq(idx, 14n), R, f(Nt.Wd.fwd{a}), d(Nt.Wd.fwd{a}));
  \{Nt.Wd.adr: +a => P.mask.f(Nat.is_eq(idx, 15n), R, f(Nt.Wd.adr{a}), d(Nt.Wd.adr{a}));
  \{Nt.Wd.num: +n => P.mask.f(Nat.is_eq(idx, Nu.n16()), R, f(Nt.Wd.num{n}), d(Nt.Wd.num{n}));
  \{Nt.Wd.arr: +a => +s => +k => +u => P.mask.f(Nat.is_eq(idx, Nu.n17()), R, f(Nt.Wd.arr{a, s, k, u}), d(Nt.Wd.arr{a, s, k, u}));
  \{Nt.Wd.flat: +ws => +ps => P.mask.f(Nat.is_eq(idx, Nu.n18()), R, f(Nt.Wd.flat{ws, ps}), d(Nt.Wd.flat{ws, ps}));
  \{Nt.Wd.slot: +a => +n => P.mask.f(Nat.is_eq(idx, Nu.n19()), R, f(Nt.Wd.slot{a, n}), d(Nt.Wd.slot{a, n}));
  \{Nt.Wd.raw: +bs => P.mask.f(Nat.is_eq(idx, Nu.n20()), R, f(Nt.Wd.raw{bs}), d(Nt.Wd.raw{bs})); \{}}}}}}}}}}}}}}}}}}}}}}

def wd.mask_f2(+i0: Nat, +i1: Nat, -R: Type, f: Nt.Wd -> R, d: Nt.Wd -> R) -> Nt.Wd -> R:
  \{Nt.Wd.ptr: +t => +b => +a => +u => P.mask.f(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Nt.Wd.ptr{t, b, a, u}), d(Nt.Wd.ptr{t, b, a, u}));
  \{Nt.Wd.ctor: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Nt.Wd.ctor{k}), d(Nt.Wd.ctor{k}));
  \{Nt.Wd.odd: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Nt.Wd.odd{k}), d(Nt.Wd.odd{k}));
  \{Nt.Wd.lab: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Nt.Wd.lab{k}), d(Nt.Wd.lab{k}));
  \{Nt.Wd.rfl: P.mask.f(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Nt.Wd.rfl{}), d(Nt.Wd.rfl{}));
  \{Nt.Wd.opq: P.mask.f(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Nt.Wd.opq{}), d(Nt.Wd.opq{}));
  \{Nt.Wd.nil: P.mask.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Nt.Wd.nil{}), d(Nt.Wd.nil{}));
  \{Nt.Wd.nat: +n => P.mask.f(Bool.or(Nat.is_eq(i0, 7n), Nat.is_eq(i1, 7n)), R, f(Nt.Wd.nat{n}), d(Nt.Wd.nat{n}));
  \{Nt.Wd.word: +n => +w => P.mask.f(Bool.or(Nat.is_eq(i0, 8n), Nat.is_eq(i1, 8n)), R, f(Nt.Wd.word{n, w}), d(Nt.Wd.word{n, w}));
  \{Nt.Wd.u32: +w => P.mask.f(Bool.or(Nat.is_eq(i0, 9n), Nat.is_eq(i1, 9n)), R, f(Nt.Wd.u32{w}), d(Nt.Wd.u32{w}));
  \{Nt.Wd.fun: +fn => P.mask.f(Bool.or(Nat.is_eq(i0, 10n), Nat.is_eq(i1, 10n)), R, f(Nt.Wd.fun{fn}), d(Nt.Wd.fun{fn}));
  \{Nt.Wd.exp: +fn => P.mask.f(Bool.or(Nat.is_eq(i0, 11n), Nat.is_eq(i1, 11n)), R, f(Nt.Wd.exp{fn}), d(Nt.Wd.exp{fn}));
  \{Nt.Wd.none: P.mask.f(Bool.or(Nat.is_eq(i0, 12n), Nat.is_eq(i1, 12n)), R, f(Nt.Wd.none{}), d(Nt.Wd.none{}));
  \{Nt.Wd.hdr: +n => +fn => P.mask.f(Bool.or(Nat.is_eq(i0, 13n), Nat.is_eq(i1, 13n)), R, f(Nt.Wd.hdr{n, fn}), d(Nt.Wd.hdr{n, fn}));
  \{Nt.Wd.fwd: +a => P.mask.f(Bool.or(Nat.is_eq(i0, 14n), Nat.is_eq(i1, 14n)), R, f(Nt.Wd.fwd{a}), d(Nt.Wd.fwd{a}));
  \{Nt.Wd.adr: +a => P.mask.f(Bool.or(Nat.is_eq(i0, 15n), Nat.is_eq(i1, 15n)), R, f(Nt.Wd.adr{a}), d(Nt.Wd.adr{a}));
  \{Nt.Wd.num: +n => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n16()), Nat.is_eq(i1, Nu.n16())), R, f(Nt.Wd.num{n}), d(Nt.Wd.num{n}));
  \{Nt.Wd.arr: +a => +s => +k => +u => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n17()), Nat.is_eq(i1, Nu.n17())), R, f(Nt.Wd.arr{a, s, k, u}), d(Nt.Wd.arr{a, s, k, u}));
  \{Nt.Wd.flat: +ws => +ps => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n18()), Nat.is_eq(i1, Nu.n18())), R, f(Nt.Wd.flat{ws, ps}), d(Nt.Wd.flat{ws, ps}));
  \{Nt.Wd.slot: +a => +n => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n19()), Nat.is_eq(i1, Nu.n19())), R, f(Nt.Wd.slot{a, n}), d(Nt.Wd.slot{a, n}));
  \{Nt.Wd.raw: +bs => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n20()), Nat.is_eq(i1, Nu.n20())), R, f(Nt.Wd.raw{bs}), d(Nt.Wd.raw{bs})); \{}}}}}}}}}}}}}}}}}}}}}}

def Wd.HitF(idx: Nat, -R: Type, f: Nt.Wd -> R, G: Nt.Wd -> R -> Type) -> Type:
  match idx:
    case 0n: @+t: Nt.Cell -> @+b: Bool -> @+a: Nat -> @+u: Bool -> G(Nt.Wd.ptr{t, b, a, u}, P.applied(Nt.Wd, R, f, Nt.Wd.ptr{t, b, a, u}))
    case 1n: @+k: List<&2, Word(8n)> -> G(Nt.Wd.ctor{k}, P.applied(Nt.Wd, R, f, Nt.Wd.ctor{k}))
    case 2n: @+k: List<&2, Word(8n)> -> G(Nt.Wd.odd{k}, P.applied(Nt.Wd, R, f, Nt.Wd.odd{k}))
    case 3n: @+k: List<&2, Word(8n)> -> G(Nt.Wd.lab{k}, P.applied(Nt.Wd, R, f, Nt.Wd.lab{k}))
    case 4n: G(Nt.Wd.rfl{}, P.applied(Nt.Wd, R, f, Nt.Wd.rfl{}))
    case 5n: G(Nt.Wd.opq{}, P.applied(Nt.Wd, R, f, Nt.Wd.opq{}))
    case 6n: G(Nt.Wd.nil{}, P.applied(Nt.Wd, R, f, Nt.Wd.nil{}))
    case 7n: @+n: Nat -> G(Nt.Wd.nat{n}, P.applied(Nt.Wd, R, f, Nt.Wd.nat{n}))
    case 8n: @+n: Nat -> @+w: Word(n) -> G(Nt.Wd.word{n, w}, P.applied(Nt.Wd, R, f, Nt.Wd.word{n, w}))
    case 9n: @+w: Word(Nu.n32()) -> G(Nt.Wd.u32{w}, P.applied(Nt.Wd, R, f, Nt.Wd.u32{w}))
    case 10n: @+fn: Nt.Fn -> G(Nt.Wd.fun{fn}, P.applied(Nt.Wd, R, f, Nt.Wd.fun{fn}))
    case 11n: @+fn: Nt.Fn -> G(Nt.Wd.exp{fn}, P.applied(Nt.Wd, R, f, Nt.Wd.exp{fn}))
    case 12n: G(Nt.Wd.none{}, P.applied(Nt.Wd, R, f, Nt.Wd.none{}))
    case 13n: @+n: Nat -> @+fn: Nt.Fn -> G(Nt.Wd.hdr{n, fn}, P.applied(Nt.Wd, R, f, Nt.Wd.hdr{n, fn}))
    case 14n: @+a: Nat -> G(Nt.Wd.fwd{a}, P.applied(Nt.Wd, R, f, Nt.Wd.fwd{a}))
    case 15n: @+a: Nat -> G(Nt.Wd.adr{a}, P.applied(Nt.Wd, R, f, Nt.Wd.adr{a}))
    case 16n: @+n: Nat -> G(Nt.Wd.num{n}, P.applied(Nt.Wd, R, f, Nt.Wd.num{n}))
    case 17n: @+a: Nat -> @+s: Nat -> @+k: Nat -> @+u: Bool -> G(Nt.Wd.arr{a, s, k, u}, P.applied(Nt.Wd, R, f, Nt.Wd.arr{a, s, k, u}))
    case 18n: @+ws: List<&2, Nt.Wd> -> @+ps: Nat -> G(Nt.Wd.flat{ws, ps}, P.applied(Nt.Wd, R, f, Nt.Wd.flat{ws, ps}))
    case 19n: @+a: Nat -> @+n: Nat -> G(Nt.Wd.slot{a, n}, P.applied(Nt.Wd, R, f, Nt.Wd.slot{a, n}))
    case 20n: @+bs: List<&2, Word(8n)> -> G(Nt.Wd.raw{bs}, P.applied(Nt.Wd, R, f, Nt.Wd.raw{bs}))
    case _: Unit

def wd.at.f(+idx: Nat, -R: Type, w: Nt.Wd, -f: Nt.Wd -> R, -d: Nt.Wd -> R, -G: Nt.Wd -> R -> Type,
  hd: @+x: Nt.Wd -> G(x, d(x)),
  e: {wd.sees(R, wd.mask_f(idx, R, f, d)) == wd.sees(R, wd.def_f(R, d)) : Nt.Wd -> R -> Type},
  hit: Wd.HitF(idx, R, f, G)) -> G(w, f(w)):
  match w:
    case Nt.Wd.ptr{+t, +b, +a, +u}: P.at.f(idx, 0n, R, f(Nt.Wd.ptr{t, b, a, u}), d(Nt.Wd.ptr{t, b, a, u}), r => G(Nt.Wd.ptr{t, b, a, u}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.ptr{t, b, a, u}), P.point(Nt.Wd, R, Nt.Wd.ptr{t, b, a, u}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.ptr{t, b, a, u}), {==}), hit, h => h(t, b, a, u))
    case Nt.Wd.ctor{+k}: P.at.f(idx, 1n, R, f(Nt.Wd.ctor{k}), d(Nt.Wd.ctor{k}), r => G(Nt.Wd.ctor{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.ctor{k}), P.point(Nt.Wd, R, Nt.Wd.ctor{k}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.ctor{k}), {==}), hit, h => h(k))
    case Nt.Wd.odd{+k}: P.at.f(idx, 2n, R, f(Nt.Wd.odd{k}), d(Nt.Wd.odd{k}), r => G(Nt.Wd.odd{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.odd{k}), P.point(Nt.Wd, R, Nt.Wd.odd{k}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.odd{k}), {==}), hit, h => h(k))
    case Nt.Wd.lab{+k}: P.at.f(idx, 3n, R, f(Nt.Wd.lab{k}), d(Nt.Wd.lab{k}), r => G(Nt.Wd.lab{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.lab{k}), P.point(Nt.Wd, R, Nt.Wd.lab{k}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.lab{k}), {==}), hit, h => h(k))
    case Nt.Wd.rfl{}: P.at.f(idx, 4n, R, f(Nt.Wd.rfl{}), d(Nt.Wd.rfl{}), r => G(Nt.Wd.rfl{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.rfl{}), P.point(Nt.Wd, R, Nt.Wd.rfl{}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.rfl{}), {==}), hit, h => h)
    case Nt.Wd.opq{}: P.at.f(idx, 5n, R, f(Nt.Wd.opq{}), d(Nt.Wd.opq{}), r => G(Nt.Wd.opq{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.opq{}), P.point(Nt.Wd, R, Nt.Wd.opq{}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.opq{}), {==}), hit, h => h)
    case Nt.Wd.nil{}: P.at.f(idx, 6n, R, f(Nt.Wd.nil{}), d(Nt.Wd.nil{}), r => G(Nt.Wd.nil{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.nil{}), P.point(Nt.Wd, R, Nt.Wd.nil{}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.nil{}), {==}), hit, h => h)
    case Nt.Wd.nat{+n}: P.at.f(idx, 7n, R, f(Nt.Wd.nat{n}), d(Nt.Wd.nat{n}), r => G(Nt.Wd.nat{n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.nat{n}), P.point(Nt.Wd, R, Nt.Wd.nat{n}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.nat{n}), {==}), hit, h => h(n))
    case Nt.Wd.word{+n, +w0}: P.at.f(idx, 8n, R, f(Nt.Wd.word{n, w0}), d(Nt.Wd.word{n, w0}), r => G(Nt.Wd.word{n, w0}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.word{n, w0}), P.point(Nt.Wd, R, Nt.Wd.word{n, w0}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.word{n, w0}), {==}), hit, h => h(n, w0))
    case Nt.Wd.u32{+w0}: P.at.f(idx, 9n, R, f(Nt.Wd.u32{w0}), d(Nt.Wd.u32{w0}), r => G(Nt.Wd.u32{w0}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.u32{w0}), P.point(Nt.Wd, R, Nt.Wd.u32{w0}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.u32{w0}), {==}), hit, h => h(w0))
    case Nt.Wd.fun{+fn}: P.at.f(idx, 10n, R, f(Nt.Wd.fun{fn}), d(Nt.Wd.fun{fn}), r => G(Nt.Wd.fun{fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.fun{fn}), P.point(Nt.Wd, R, Nt.Wd.fun{fn}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.fun{fn}), {==}), hit, h => h(fn))
    case Nt.Wd.exp{+fn}: P.at.f(idx, 11n, R, f(Nt.Wd.exp{fn}), d(Nt.Wd.exp{fn}), r => G(Nt.Wd.exp{fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.exp{fn}), P.point(Nt.Wd, R, Nt.Wd.exp{fn}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.exp{fn}), {==}), hit, h => h(fn))
    case Nt.Wd.none{}: P.at.f(idx, 12n, R, f(Nt.Wd.none{}), d(Nt.Wd.none{}), r => G(Nt.Wd.none{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.none{}), P.point(Nt.Wd, R, Nt.Wd.none{}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.none{}), {==}), hit, h => h)
    case Nt.Wd.hdr{+n, +fn}: P.at.f(idx, 13n, R, f(Nt.Wd.hdr{n, fn}), d(Nt.Wd.hdr{n, fn}), r => G(Nt.Wd.hdr{n, fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.hdr{n, fn}), P.point(Nt.Wd, R, Nt.Wd.hdr{n, fn}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.hdr{n, fn}), {==}), hit, h => h(n, fn))
    case Nt.Wd.fwd{+a}: P.at.f(idx, 14n, R, f(Nt.Wd.fwd{a}), d(Nt.Wd.fwd{a}), r => G(Nt.Wd.fwd{a}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.fwd{a}), P.point(Nt.Wd, R, Nt.Wd.fwd{a}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.fwd{a}), {==}), hit, h => h(a))
    case Nt.Wd.adr{+a}: P.at.f(idx, 15n, R, f(Nt.Wd.adr{a}), d(Nt.Wd.adr{a}), r => G(Nt.Wd.adr{a}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.adr{a}), P.point(Nt.Wd, R, Nt.Wd.adr{a}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.adr{a}), {==}), hit, h => h(a))
    case Nt.Wd.num{+n}: P.at.f(idx, Nu.n16(), R, f(Nt.Wd.num{n}), d(Nt.Wd.num{n}), r => G(Nt.Wd.num{n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.num{n}), P.point(Nt.Wd, R, Nt.Wd.num{n}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.num{n}), {==}), hit, h => h(n))
    case Nt.Wd.arr{+a, +s, +k, +u}: P.at.f(idx, Nu.n17(), R, f(Nt.Wd.arr{a, s, k, u}), d(Nt.Wd.arr{a, s, k, u}), r => G(Nt.Wd.arr{a, s, k, u}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.arr{a, s, k, u}), P.point(Nt.Wd, R, Nt.Wd.arr{a, s, k, u}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.arr{a, s, k, u}), {==}), hit, h => h(a, s, k, u))
    case Nt.Wd.flat{+ws, +ps}: P.at.f(idx, Nu.n18(), R, f(Nt.Wd.flat{ws, ps}), d(Nt.Wd.flat{ws, ps}), r => G(Nt.Wd.flat{ws, ps}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.flat{ws, ps}), P.point(Nt.Wd, R, Nt.Wd.flat{ws, ps}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.flat{ws, ps}), {==}), hit, h => h(ws, ps))
    case Nt.Wd.slot{+a, +n}: P.at.f(idx, Nu.n19(), R, f(Nt.Wd.slot{a, n}), d(Nt.Wd.slot{a, n}), r => G(Nt.Wd.slot{a, n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.slot{a, n}), P.point(Nt.Wd, R, Nt.Wd.slot{a, n}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.slot{a, n}), {==}), hit, h => h(a, n))
    case Nt.Wd.raw{+bs}: P.at.f(idx, Nu.n20(), R, f(Nt.Wd.raw{bs}), d(Nt.Wd.raw{bs}), r => G(Nt.Wd.raw{bs}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.raw{bs}), P.point(Nt.Wd, R, Nt.Wd.raw{bs}, wd.sees(R, wd.mask_f(idx, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.raw{bs}), {==}), hit, h => h(bs))

# Mask beyond the final constructor to compare on every wd shape.
def wd.eq(-R: Type, w: Nt.Wd, -f: Nt.Wd -> R, -d: Nt.Wd -> R,
  e: {wd.sees(R, wd.mask_f(Nu.n21(), R, f, d)) == wd.sees(R, wd.def_f(R, d)) : Nt.Wd -> R -> Type}) -> {f(w) == d(w) : R}:
  wd.at.f(Nu.n21(), R, w, f, d, x => r => {r == d(x) : R}, +_ => {==}, e, Unit{})

def wd.at(+idx: Nat, w: Nt.Wd, -pr: Nt.Wd -> Bool, -G: Nt.Wd -> Type,
  +h: {pr(w) == True{} : Bool},
  e: {wd.sees(Bool, wd.mask_f(idx, Bool, pr, _ => False{})) == wd.sees(Bool, wd.def_f(Bool, _ => False{})) : Nt.Wd -> Bool -> Type},
  hit: Wd.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(w):
  wd.at.f(idx, Bool, w, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

def wd.at.f2(+i0: Nat, +i1: Nat, -R: Type, w: Nt.Wd, -f: Nt.Wd -> R, -d: Nt.Wd -> R, -G: Nt.Wd -> R -> Type,
  hd: @+x: Nt.Wd -> G(x, d(x)),
  e: {wd.sees(R, wd.mask_f2(i0, i1, R, f, d)) == wd.sees(R, wd.def_f(R, d)) : Nt.Wd -> R -> Type},
  h0: Wd.HitF(i0, R, f, G),
  h1: Wd.HitF(i1, R, f, G)) -> G(w, f(w)):
  match w:
    case Nt.Wd.ptr{+t, +b, +a, +u}: P.at.f2(i0, i1, 0n, R, f(Nt.Wd.ptr{t, b, a, u}), d(Nt.Wd.ptr{t, b, a, u}), r => G(Nt.Wd.ptr{t, b, a, u}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.ptr{t, b, a, u}), P.point(Nt.Wd, R, Nt.Wd.ptr{t, b, a, u}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.ptr{t, b, a, u}), {==}), h0, h1, h => h(t, b, a, u))
    case Nt.Wd.ctor{+k}: P.at.f2(i0, i1, 1n, R, f(Nt.Wd.ctor{k}), d(Nt.Wd.ctor{k}), r => G(Nt.Wd.ctor{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.ctor{k}), P.point(Nt.Wd, R, Nt.Wd.ctor{k}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.ctor{k}), {==}), h0, h1, h => h(k))
    case Nt.Wd.odd{+k}: P.at.f2(i0, i1, 2n, R, f(Nt.Wd.odd{k}), d(Nt.Wd.odd{k}), r => G(Nt.Wd.odd{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.odd{k}), P.point(Nt.Wd, R, Nt.Wd.odd{k}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.odd{k}), {==}), h0, h1, h => h(k))
    case Nt.Wd.lab{+k}: P.at.f2(i0, i1, 3n, R, f(Nt.Wd.lab{k}), d(Nt.Wd.lab{k}), r => G(Nt.Wd.lab{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.lab{k}), P.point(Nt.Wd, R, Nt.Wd.lab{k}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.lab{k}), {==}), h0, h1, h => h(k))
    case Nt.Wd.rfl{}: P.at.f2(i0, i1, 4n, R, f(Nt.Wd.rfl{}), d(Nt.Wd.rfl{}), r => G(Nt.Wd.rfl{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.rfl{}), P.point(Nt.Wd, R, Nt.Wd.rfl{}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.rfl{}), {==}), h0, h1, h => h)
    case Nt.Wd.opq{}: P.at.f2(i0, i1, 5n, R, f(Nt.Wd.opq{}), d(Nt.Wd.opq{}), r => G(Nt.Wd.opq{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.opq{}), P.point(Nt.Wd, R, Nt.Wd.opq{}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.opq{}), {==}), h0, h1, h => h)
    case Nt.Wd.nil{}: P.at.f2(i0, i1, 6n, R, f(Nt.Wd.nil{}), d(Nt.Wd.nil{}), r => G(Nt.Wd.nil{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.nil{}), P.point(Nt.Wd, R, Nt.Wd.nil{}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.nil{}), {==}), h0, h1, h => h)
    case Nt.Wd.nat{+n}: P.at.f2(i0, i1, 7n, R, f(Nt.Wd.nat{n}), d(Nt.Wd.nat{n}), r => G(Nt.Wd.nat{n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.nat{n}), P.point(Nt.Wd, R, Nt.Wd.nat{n}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.nat{n}), {==}), h0, h1, h => h(n))
    case Nt.Wd.word{+n, +w0}: P.at.f2(i0, i1, 8n, R, f(Nt.Wd.word{n, w0}), d(Nt.Wd.word{n, w0}), r => G(Nt.Wd.word{n, w0}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.word{n, w0}), P.point(Nt.Wd, R, Nt.Wd.word{n, w0}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.word{n, w0}), {==}), h0, h1, h => h(n, w0))
    case Nt.Wd.u32{+w0}: P.at.f2(i0, i1, 9n, R, f(Nt.Wd.u32{w0}), d(Nt.Wd.u32{w0}), r => G(Nt.Wd.u32{w0}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.u32{w0}), P.point(Nt.Wd, R, Nt.Wd.u32{w0}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.u32{w0}), {==}), h0, h1, h => h(w0))
    case Nt.Wd.fun{+fn}: P.at.f2(i0, i1, 10n, R, f(Nt.Wd.fun{fn}), d(Nt.Wd.fun{fn}), r => G(Nt.Wd.fun{fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.fun{fn}), P.point(Nt.Wd, R, Nt.Wd.fun{fn}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.fun{fn}), {==}), h0, h1, h => h(fn))
    case Nt.Wd.exp{+fn}: P.at.f2(i0, i1, 11n, R, f(Nt.Wd.exp{fn}), d(Nt.Wd.exp{fn}), r => G(Nt.Wd.exp{fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.exp{fn}), P.point(Nt.Wd, R, Nt.Wd.exp{fn}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.exp{fn}), {==}), h0, h1, h => h(fn))
    case Nt.Wd.none{}: P.at.f2(i0, i1, 12n, R, f(Nt.Wd.none{}), d(Nt.Wd.none{}), r => G(Nt.Wd.none{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.none{}), P.point(Nt.Wd, R, Nt.Wd.none{}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.none{}), {==}), h0, h1, h => h)
    case Nt.Wd.hdr{+n, +fn}: P.at.f2(i0, i1, 13n, R, f(Nt.Wd.hdr{n, fn}), d(Nt.Wd.hdr{n, fn}), r => G(Nt.Wd.hdr{n, fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.hdr{n, fn}), P.point(Nt.Wd, R, Nt.Wd.hdr{n, fn}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.hdr{n, fn}), {==}), h0, h1, h => h(n, fn))
    case Nt.Wd.fwd{+a}: P.at.f2(i0, i1, 14n, R, f(Nt.Wd.fwd{a}), d(Nt.Wd.fwd{a}), r => G(Nt.Wd.fwd{a}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.fwd{a}), P.point(Nt.Wd, R, Nt.Wd.fwd{a}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.fwd{a}), {==}), h0, h1, h => h(a))
    case Nt.Wd.adr{+a}: P.at.f2(i0, i1, 15n, R, f(Nt.Wd.adr{a}), d(Nt.Wd.adr{a}), r => G(Nt.Wd.adr{a}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.adr{a}), P.point(Nt.Wd, R, Nt.Wd.adr{a}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.adr{a}), {==}), h0, h1, h => h(a))
    case Nt.Wd.num{+n}: P.at.f2(i0, i1, Nu.n16(), R, f(Nt.Wd.num{n}), d(Nt.Wd.num{n}), r => G(Nt.Wd.num{n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.num{n}), P.point(Nt.Wd, R, Nt.Wd.num{n}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.num{n}), {==}), h0, h1, h => h(n))
    case Nt.Wd.arr{+a, +s, +k, +u}: P.at.f2(i0, i1, Nu.n17(), R, f(Nt.Wd.arr{a, s, k, u}), d(Nt.Wd.arr{a, s, k, u}), r => G(Nt.Wd.arr{a, s, k, u}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.arr{a, s, k, u}), P.point(Nt.Wd, R, Nt.Wd.arr{a, s, k, u}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.arr{a, s, k, u}), {==}), h0, h1, h => h(a, s, k, u))
    case Nt.Wd.flat{+ws, +ps}: P.at.f2(i0, i1, Nu.n18(), R, f(Nt.Wd.flat{ws, ps}), d(Nt.Wd.flat{ws, ps}), r => G(Nt.Wd.flat{ws, ps}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.flat{ws, ps}), P.point(Nt.Wd, R, Nt.Wd.flat{ws, ps}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.flat{ws, ps}), {==}), h0, h1, h => h(ws, ps))
    case Nt.Wd.slot{+a, +n}: P.at.f2(i0, i1, Nu.n19(), R, f(Nt.Wd.slot{a, n}), d(Nt.Wd.slot{a, n}), r => G(Nt.Wd.slot{a, n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.slot{a, n}), P.point(Nt.Wd, R, Nt.Wd.slot{a, n}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.slot{a, n}), {==}), h0, h1, h => h(a, n))
    case Nt.Wd.raw{+bs}: P.at.f2(i0, i1, Nu.n20(), R, f(Nt.Wd.raw{bs}), d(Nt.Wd.raw{bs}), r => G(Nt.Wd.raw{bs}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.raw{bs}), P.point(Nt.Wd, R, Nt.Wd.raw{bs}, wd.sees(R, wd.mask_f2(i0, i1, R, f, d)), wd.sees(R, wd.def_f(R, d)), e, d(Nt.Wd.raw{bs}), {==}), h0, h1, h => h(bs))

def wd.at2(+i0: Nat, +i1: Nat, w: Nt.Wd, -pr: Nt.Wd -> Bool, -G: Nt.Wd -> Type,
  +h: {pr(w) == True{} : Bool},
  e: {wd.sees(Bool, wd.mask_f2(i0, i1, Bool, pr, _ => False{})) == wd.sees(Bool, wd.def_f(Bool, _ => False{})) : Nt.Wd -> Bool -> Type},
  h0: Wd.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Wd.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(w):
  wd.at.f2(i0, i1, Bool, w, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def Wd.Num.wd(x: Nt.Number) -> Nt.Wd:
  match x:
    case Nt.Number.nat{n}: Nt.Wd.nat{n}
    case Nt.Number.u32{U32{w}}: Nt.Wd.u32{w}
    case Nt.Number.word{n, w}: Nt.Wd.word{n, w}

# Eliminator for Nt.Wd.is_data(w) == True{} (8 data ctors; 13 others discharged)
# Eliminator separating u-bit words (ptr, arr) from the 19 non-u words
def wd.u_elim(-G: Nt.Wd -> Type, w: Nt.Wd,
  h_ptr: @+t: Nt.Cell -> @+d: Bool -> @+a: Nat -> @+u: Bool -> G(Nt.Wd.ptr{t, d, a, u}),
  h_arr: @+a: Nat -> @+s: Nat -> @+k: Nat -> @+u: Bool -> G(Nt.Wd.arr{a, s, k, u}),
  h_other: @+x: Nt.Wd -> {Nt.Wd.u(x) == False{} : Bool} -> (@+b: Bool -> {Nt.Wd.with_u(x, b) == x : Nt.Wd}) -> G(x)) -> G(w):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}: h_ptr(t, d, a, u)
    case Nt.Wd.arr{+a, +s, +k, +u}: h_arr(a, s, k, u)
    case Nt.Wd.ctor{+k}: h_other(Nt.Wd.ctor{k}, {==}, _ => {==})
    case Nt.Wd.odd{+k}: h_other(Nt.Wd.odd{k}, {==}, _ => {==})
    case Nt.Wd.lab{+k}: h_other(Nt.Wd.lab{k}, {==}, _ => {==})
    case Nt.Wd.rfl{}: h_other(Nt.Wd.rfl{}, {==}, _ => {==})
    case Nt.Wd.opq{}: h_other(Nt.Wd.opq{}, {==}, _ => {==})
    case Nt.Wd.nil{}: h_other(Nt.Wd.nil{}, {==}, _ => {==})
    case Nt.Wd.nat{+n}: h_other(Nt.Wd.nat{n}, {==}, _ => {==})
    case Nt.Wd.word{+n, +w0}: h_other(Nt.Wd.word{n, w0}, {==}, _ => {==})
    case Nt.Wd.u32{+w0}: h_other(Nt.Wd.u32{w0}, {==}, _ => {==})
    case Nt.Wd.fun{+fn}: h_other(Nt.Wd.fun{fn}, {==}, _ => {==})
    case Nt.Wd.exp{+fn}: h_other(Nt.Wd.exp{fn}, {==}, _ => {==})
    case Nt.Wd.none{}: h_other(Nt.Wd.none{}, {==}, _ => {==})
    case Nt.Wd.hdr{+n, +fn}: h_other(Nt.Wd.hdr{n, fn}, {==}, _ => {==})
    case Nt.Wd.fwd{+a}: h_other(Nt.Wd.fwd{a}, {==}, _ => {==})
    case Nt.Wd.adr{+a}: h_other(Nt.Wd.adr{a}, {==}, _ => {==})
    case Nt.Wd.num{+n}: h_other(Nt.Wd.num{n}, {==}, _ => {==})
    case Nt.Wd.flat{+ws, +ps}: h_other(Nt.Wd.flat{ws, ps}, {==}, _ => {==})
    case Nt.Wd.slot{+a, +n}: h_other(Nt.Wd.slot{a, n}, {==}, _ => {==})
    case Nt.Wd.raw{+bs}: h_other(Nt.Wd.raw{bs}, {==}, _ => {==})

# =========================================================================
# 3. Nt.Exp (8 constructors)
# 0:loc 1:imm 2:reg 3:load 4:field 5:byte 6:op 7:if
# =========================================================================

def exp.sees(-R: Type, -d: Nt.Exp -> R) -> Nt.Exp -> R -> Type:
  P.cases(Nt.Exp -> R -> Type,
    \{Nt.Exp.loc: i => P.Mark(R, d(Nt.Exp.loc{i}));
    \{Nt.Exp.imm: w => P.Mark(R, d(Nt.Exp.imm{w}));
    \{Nt.Exp.reg: i => P.Mark(R, d(Nt.Exp.reg{i}));
    \{Nt.Exp.load: e => i => P.Mark(R, d(Nt.Exp.load{e, i}));
    \{Nt.Exp.field: k => e => i => P.Mark(R, d(Nt.Exp.field{k, e, i}));
    \{Nt.Exp.byte: e => x => P.Mark(R, d(Nt.Exp.byte{e, x}));
    \{Nt.Exp.op: o => x => y => P.Mark(R, d(Nt.Exp.op{o, x, y}));
    \{Nt.Exp.if: o => x => y => a => b => P.Mark(R, d(Nt.Exp.if{o, x, y, a, b})); \{}}}}}}}}})

def exp.def_f(-R: Type, d: Nt.Exp -> R) -> Nt.Exp -> R:
  \{Nt.Exp.loc: i => d(Nt.Exp.loc{i});
  \{Nt.Exp.imm: w => d(Nt.Exp.imm{w});
  \{Nt.Exp.reg: i => d(Nt.Exp.reg{i});
  \{Nt.Exp.load: e => i => d(Nt.Exp.load{e, i});
  \{Nt.Exp.field: k => e => i => d(Nt.Exp.field{k, e, i});
  \{Nt.Exp.byte: e => x => d(Nt.Exp.byte{e, x});
  \{Nt.Exp.op: o => x => y => d(Nt.Exp.op{o, x, y});
  \{Nt.Exp.if: o => x => y => a => b => d(Nt.Exp.if{o, x, y, a, b}); \{}}}}}}}}}

def exp.mask_f(+idx: Nat, -R: Type, f: Nt.Exp -> R, d: Nt.Exp -> R) -> Nt.Exp -> R:
  \{Nt.Exp.loc: +i => P.mask.f(Nat.is_eq(idx, 0n), R, f(Nt.Exp.loc{i}), d(Nt.Exp.loc{i}));
  \{Nt.Exp.imm: +w => P.mask.f(Nat.is_eq(idx, 1n), R, f(Nt.Exp.imm{w}), d(Nt.Exp.imm{w}));
  \{Nt.Exp.reg: +i => P.mask.f(Nat.is_eq(idx, 2n), R, f(Nt.Exp.reg{i}), d(Nt.Exp.reg{i}));
  \{Nt.Exp.load: +e => +i => P.mask.f(Nat.is_eq(idx, 3n), R, f(Nt.Exp.load{e, i}), d(Nt.Exp.load{e, i}));
  \{Nt.Exp.field: +k => +e => +i => P.mask.f(Nat.is_eq(idx, 4n), R, f(Nt.Exp.field{k, e, i}), d(Nt.Exp.field{k, e, i}));
  \{Nt.Exp.byte: +e => +x => P.mask.f(Nat.is_eq(idx, 5n), R, f(Nt.Exp.byte{e, x}), d(Nt.Exp.byte{e, x}));
  \{Nt.Exp.op: +o => +x => +y => P.mask.f(Nat.is_eq(idx, 6n), R, f(Nt.Exp.op{o, x, y}), d(Nt.Exp.op{o, x, y}));
  \{Nt.Exp.if: +o => +x => +y => +a => +b => P.mask.f(Nat.is_eq(idx, 7n), R, f(Nt.Exp.if{o, x, y, a, b}), d(Nt.Exp.if{o, x, y, a, b})); \{}}}}}}}}}

def Exp.HitF(idx: Nat, -R: Type, f: Nt.Exp -> R, G: Nt.Exp -> R -> Type) -> Type:
  match idx:
    case 0n: @+i: Nat -> G(Nt.Exp.loc{i}, P.applied(Nt.Exp, R, f, Nt.Exp.loc{i}))
    case 1n: @+w: Nt.Wd -> G(Nt.Exp.imm{w}, P.applied(Nt.Exp, R, f, Nt.Exp.imm{w}))
    case 2n: @+i: Nat -> G(Nt.Exp.reg{i}, P.applied(Nt.Exp, R, f, Nt.Exp.reg{i}))
    case 3n: @+e: Nt.Exp -> @+i: Nat -> G(Nt.Exp.load{e, i}, P.applied(Nt.Exp, R, f, Nt.Exp.load{e, i}))
    case 4n: @+k: List<&2, Word(8n)> -> @+e: Nt.Exp -> @+i: Nat -> G(Nt.Exp.field{k, e, i}, P.applied(Nt.Exp, R, f, Nt.Exp.field{k, e, i}))
    case 5n: @+e: Nt.Exp -> @+x: Nt.Exp -> G(Nt.Exp.byte{e, x}, P.applied(Nt.Exp, R, f, Nt.Exp.byte{e, x}))
    case 6n: @+o: Nt.Op -> @+x: Nt.Exp -> @+y: Nt.Exp -> G(Nt.Exp.op{o, x, y}, P.applied(Nt.Exp, R, f, Nt.Exp.op{o, x, y}))
    case 7n: @+o: Nt.Test -> @+x: Nt.Exp -> @+y: Nt.Exp -> @+a: Nt.Exp -> @+b: Nt.Exp -> G(Nt.Exp.if{o, x, y, a, b}, P.applied(Nt.Exp, R, f, Nt.Exp.if{o, x, y, a, b}))
    case _: Unit

def exp.Masked(+idx: Nat, -R: Type, -f: Nt.Exp -> R, -d: Nt.Exp -> R) -> Type:
  {exp.sees(R, exp.mask_f(idx, R, f, d)) == exp.sees(R, exp.def_f(R, d)) : Nt.Exp -> R -> Type}

def exp.at.f(+idx: Nat, -R: Type, ex: Nt.Exp, -f: Nt.Exp -> R, -d: Nt.Exp -> R, -G: Nt.Exp -> R -> Type,
  hd: @+x: Nt.Exp -> G(x, d(x)),
  e: exp.Masked(idx, R, f, d),
  hit: Exp.HitF(idx, R, f, G)) -> G(ex, f(ex)):
  match ex:
    case Nt.Exp.loc{+i}: P.at.f(idx, 0n, R, f(Nt.Exp.loc{i}), d(Nt.Exp.loc{i}), r => G(Nt.Exp.loc{i}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.loc{i}), P.point(Nt.Exp, R, Nt.Exp.loc{i}, exp.sees(R, exp.mask_f(idx, R, f, d)), exp.sees(R, exp.def_f(R, d)), e, d(Nt.Exp.loc{i}), {==}), hit, h => h(i))
    case Nt.Exp.imm{+w}: P.at.f(idx, 1n, R, f(Nt.Exp.imm{w}), d(Nt.Exp.imm{w}), r => G(Nt.Exp.imm{w}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.imm{w}), P.point(Nt.Exp, R, Nt.Exp.imm{w}, exp.sees(R, exp.mask_f(idx, R, f, d)), exp.sees(R, exp.def_f(R, d)), e, d(Nt.Exp.imm{w}), {==}), hit, h => h(w))
    case Nt.Exp.reg{+i}: P.at.f(idx, 2n, R, f(Nt.Exp.reg{i}), d(Nt.Exp.reg{i}), r => G(Nt.Exp.reg{i}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.reg{i}), P.point(Nt.Exp, R, Nt.Exp.reg{i}, exp.sees(R, exp.mask_f(idx, R, f, d)), exp.sees(R, exp.def_f(R, d)), e, d(Nt.Exp.reg{i}), {==}), hit, h => h(i))
    case Nt.Exp.load{+e0, +i}: P.at.f(idx, 3n, R, f(Nt.Exp.load{e0, i}), d(Nt.Exp.load{e0, i}), r => G(Nt.Exp.load{e0, i}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.load{e0, i}), P.point(Nt.Exp, R, Nt.Exp.load{e0, i}, exp.sees(R, exp.mask_f(idx, R, f, d)), exp.sees(R, exp.def_f(R, d)), e, d(Nt.Exp.load{e0, i}), {==}), hit, h => h(e0, i))
    case Nt.Exp.field{+k, +e0, +i}: P.at.f(idx, 4n, R, f(Nt.Exp.field{k, e0, i}), d(Nt.Exp.field{k, e0, i}), r => G(Nt.Exp.field{k, e0, i}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.field{k, e0, i}), P.point(Nt.Exp, R, Nt.Exp.field{k, e0, i}, exp.sees(R, exp.mask_f(idx, R, f, d)), exp.sees(R, exp.def_f(R, d)), e, d(Nt.Exp.field{k, e0, i}), {==}), hit, h => h(k, e0, i))
    case Nt.Exp.byte{+e0, +x}: P.at.f(idx, 5n, R, f(Nt.Exp.byte{e0, x}), d(Nt.Exp.byte{e0, x}), r => G(Nt.Exp.byte{e0, x}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.byte{e0, x}), P.point(Nt.Exp, R, Nt.Exp.byte{e0, x}, exp.sees(R, exp.mask_f(idx, R, f, d)), exp.sees(R, exp.def_f(R, d)), e, d(Nt.Exp.byte{e0, x}), {==}), hit, h => h(e0, x))
    case Nt.Exp.op{+o, +x, +y}: P.at.f(idx, 6n, R, f(Nt.Exp.op{o, x, y}), d(Nt.Exp.op{o, x, y}), r => G(Nt.Exp.op{o, x, y}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.op{o, x, y}), P.point(Nt.Exp, R, Nt.Exp.op{o, x, y}, exp.sees(R, exp.mask_f(idx, R, f, d)), exp.sees(R, exp.def_f(R, d)), e, d(Nt.Exp.op{o, x, y}), {==}), hit, h => h(o, x, y))
    case Nt.Exp.if{+o, +x, +y, +a, +b}: P.at.f(idx, 7n, R, f(Nt.Exp.if{o, x, y, a, b}), d(Nt.Exp.if{o, x, y, a, b}), r => G(Nt.Exp.if{o, x, y, a, b}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.if{o, x, y, a, b}), P.point(Nt.Exp, R, Nt.Exp.if{o, x, y, a, b}, exp.sees(R, exp.mask_f(idx, R, f, d)), exp.sees(R, exp.def_f(R, d)), e, d(Nt.Exp.if{o, x, y, a, b}), {==}), hit, h => h(o, x, y, a, b))

# =========================================================================
# 4. Nt.Ins (16 constructors)
# 0:let 1:if 2:cell 3:call 4:fix 5:store 6:set 7:put
# 8:grow 9:flat_get 10:flat_set 11:flat_grow 12:jump 13:goto 14:ret 15:trap
# =========================================================================

# =========================================================================
# 5. Nt.Test (27 constructors)
# 0:eq 1:lt 2:is_ctor 3:ctor 4:count 5:exact 6:is_pair 7:pair 8:live
# 9:fun 10:exp 11:is_lab 12:lab 13:same 14:rfl 15:nil 16:con 17:none
# 18:small 19:bits 20:num 21:rel 22:ptr 23:data 24:fwd 25:arr 26:unique
# =========================================================================

def test.sees(-R: Type, -d: Nt.Test -> R) -> Nt.Test -> R -> Type:
  P.cases(Nt.Test -> R -> Type,
    \{Nt.Test.eq: P.Mark(R, d(Nt.Test.eq{}));
    \{Nt.Test.lt: P.Mark(R, d(Nt.Test.lt{}));
    \{Nt.Test.is_ctor: P.Mark(R, d(Nt.Test.is_ctor{}));
    \{Nt.Test.ctor: k => P.Mark(R, d(Nt.Test.ctor{k}));
    \{Nt.Test.count: k => n => P.Mark(R, d(Nt.Test.count{k, n}));
    \{Nt.Test.exact: k => n => P.Mark(R, d(Nt.Test.exact{k, n}));
    \{Nt.Test.is_pair: P.Mark(R, d(Nt.Test.is_pair{}));
    \{Nt.Test.pair: q => P.Mark(R, d(Nt.Test.pair{q}));
    \{Nt.Test.live: P.Mark(R, d(Nt.Test.live{}));
    \{Nt.Test.fun: P.Mark(R, d(Nt.Test.fun{}));
    \{Nt.Test.exp: P.Mark(R, d(Nt.Test.exp{}));
    \{Nt.Test.is_lab: P.Mark(R, d(Nt.Test.is_lab{}));
    \{Nt.Test.lab: k => P.Mark(R, d(Nt.Test.lab{k}));
    \{Nt.Test.same: P.Mark(R, d(Nt.Test.same{}));
    \{Nt.Test.rfl: P.Mark(R, d(Nt.Test.rfl{}));
    \{Nt.Test.nil: P.Mark(R, d(Nt.Test.nil{}));
    \{Nt.Test.con: P.Mark(R, d(Nt.Test.con{}));
    \{Nt.Test.none: P.Mark(R, d(Nt.Test.none{}));
    \{Nt.Test.small: P.Mark(R, d(Nt.Test.small{}));
    \{Nt.Test.bits: P.Mark(R, d(Nt.Test.bits{}));
    \{Nt.Test.num: t => P.Mark(R, d(Nt.Test.num{t}));
    \{Nt.Test.rel: r => P.Mark(R, d(Nt.Test.rel{r}));
    \{Nt.Test.ptr: P.Mark(R, d(Nt.Test.ptr{}));
    \{Nt.Test.data: P.Mark(R, d(Nt.Test.data{}));
    \{Nt.Test.fwd: P.Mark(R, d(Nt.Test.fwd{}));
    \{Nt.Test.arr: P.Mark(R, d(Nt.Test.arr{}));
    \{Nt.Test.unique: P.Mark(R, d(Nt.Test.unique{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}})

def test.def_f(-R: Type, d: Nt.Test -> R) -> Nt.Test -> R:
  \{Nt.Test.eq: d(Nt.Test.eq{});
  \{Nt.Test.lt: d(Nt.Test.lt{});
  \{Nt.Test.is_ctor: d(Nt.Test.is_ctor{});
  \{Nt.Test.ctor: k => d(Nt.Test.ctor{k});
  \{Nt.Test.count: k => n => d(Nt.Test.count{k, n});
  \{Nt.Test.exact: k => n => d(Nt.Test.exact{k, n});
  \{Nt.Test.is_pair: d(Nt.Test.is_pair{});
  \{Nt.Test.pair: q => d(Nt.Test.pair{q});
  \{Nt.Test.live: d(Nt.Test.live{});
  \{Nt.Test.fun: d(Nt.Test.fun{});
  \{Nt.Test.exp: d(Nt.Test.exp{});
  \{Nt.Test.is_lab: d(Nt.Test.is_lab{});
  \{Nt.Test.lab: k => d(Nt.Test.lab{k});
  \{Nt.Test.same: d(Nt.Test.same{});
  \{Nt.Test.rfl: d(Nt.Test.rfl{});
  \{Nt.Test.nil: d(Nt.Test.nil{});
  \{Nt.Test.con: d(Nt.Test.con{});
  \{Nt.Test.none: d(Nt.Test.none{});
  \{Nt.Test.small: d(Nt.Test.small{});
  \{Nt.Test.bits: d(Nt.Test.bits{});
  \{Nt.Test.num: t => d(Nt.Test.num{t});
  \{Nt.Test.rel: r => d(Nt.Test.rel{r});
  \{Nt.Test.ptr: d(Nt.Test.ptr{});
  \{Nt.Test.data: d(Nt.Test.data{});
  \{Nt.Test.fwd: d(Nt.Test.fwd{});
  \{Nt.Test.arr: d(Nt.Test.arr{});
  \{Nt.Test.unique: d(Nt.Test.unique{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def test.mask_f(+idx: Nat, -R: Type, f: Nt.Test -> R, d: Nt.Test -> R) -> Nt.Test -> R:
  \{Nt.Test.eq: P.mask.f(Nat.is_eq(idx, 0n), R, f(Nt.Test.eq{}), d(Nt.Test.eq{}));
  \{Nt.Test.lt: P.mask.f(Nat.is_eq(idx, 1n), R, f(Nt.Test.lt{}), d(Nt.Test.lt{}));
  \{Nt.Test.is_ctor: P.mask.f(Nat.is_eq(idx, 2n), R, f(Nt.Test.is_ctor{}), d(Nt.Test.is_ctor{}));
  \{Nt.Test.ctor: +k => P.mask.f(Nat.is_eq(idx, 3n), R, f(Nt.Test.ctor{k}), d(Nt.Test.ctor{k}));
  \{Nt.Test.count: +k => +n => P.mask.f(Nat.is_eq(idx, 4n), R, f(Nt.Test.count{k, n}), d(Nt.Test.count{k, n}));
  \{Nt.Test.exact: +k => +n => P.mask.f(Nat.is_eq(idx, 5n), R, f(Nt.Test.exact{k, n}), d(Nt.Test.exact{k, n}));
  \{Nt.Test.is_pair: P.mask.f(Nat.is_eq(idx, 6n), R, f(Nt.Test.is_pair{}), d(Nt.Test.is_pair{}));
  \{Nt.Test.pair: +q => P.mask.f(Nat.is_eq(idx, 7n), R, f(Nt.Test.pair{q}), d(Nt.Test.pair{q}));
  \{Nt.Test.live: P.mask.f(Nat.is_eq(idx, 8n), R, f(Nt.Test.live{}), d(Nt.Test.live{}));
  \{Nt.Test.fun: P.mask.f(Nat.is_eq(idx, 9n), R, f(Nt.Test.fun{}), d(Nt.Test.fun{}));
  \{Nt.Test.exp: P.mask.f(Nat.is_eq(idx, 10n), R, f(Nt.Test.exp{}), d(Nt.Test.exp{}));
  \{Nt.Test.is_lab: P.mask.f(Nat.is_eq(idx, 11n), R, f(Nt.Test.is_lab{}), d(Nt.Test.is_lab{}));
  \{Nt.Test.lab: +k => P.mask.f(Nat.is_eq(idx, 12n), R, f(Nt.Test.lab{k}), d(Nt.Test.lab{k}));
  \{Nt.Test.same: P.mask.f(Nat.is_eq(idx, 13n), R, f(Nt.Test.same{}), d(Nt.Test.same{}));
  \{Nt.Test.rfl: P.mask.f(Nat.is_eq(idx, 14n), R, f(Nt.Test.rfl{}), d(Nt.Test.rfl{}));
  \{Nt.Test.nil: P.mask.f(Nat.is_eq(idx, 15n), R, f(Nt.Test.nil{}), d(Nt.Test.nil{}));
  \{Nt.Test.con: P.mask.f(Nat.is_eq(idx, Nu.n16()), R, f(Nt.Test.con{}), d(Nt.Test.con{}));
  \{Nt.Test.none: P.mask.f(Nat.is_eq(idx, Nu.n17()), R, f(Nt.Test.none{}), d(Nt.Test.none{}));
  \{Nt.Test.small: P.mask.f(Nat.is_eq(idx, Nu.n18()), R, f(Nt.Test.small{}), d(Nt.Test.small{}));
  \{Nt.Test.bits: P.mask.f(Nat.is_eq(idx, Nu.n19()), R, f(Nt.Test.bits{}), d(Nt.Test.bits{}));
  \{Nt.Test.num: +t => P.mask.f(Nat.is_eq(idx, Nu.n20()), R, f(Nt.Test.num{t}), d(Nt.Test.num{t}));
  \{Nt.Test.rel: +r => P.mask.f(Nat.is_eq(idx, Nu.n21()), R, f(Nt.Test.rel{r}), d(Nt.Test.rel{r}));
  \{Nt.Test.ptr: P.mask.f(Nat.is_eq(idx, Nu.n22()), R, f(Nt.Test.ptr{}), d(Nt.Test.ptr{}));
  \{Nt.Test.data: P.mask.f(Nat.is_eq(idx, Nu.n23()), R, f(Nt.Test.data{}), d(Nt.Test.data{}));
  \{Nt.Test.fwd: P.mask.f(Nat.is_eq(idx, Nu.n24()), R, f(Nt.Test.fwd{}), d(Nt.Test.fwd{}));
  \{Nt.Test.arr: P.mask.f(Nat.is_eq(idx, Nu.n25()), R, f(Nt.Test.arr{}), d(Nt.Test.arr{}));
  \{Nt.Test.unique: P.mask.f(Nat.is_eq(idx, Nu.n26()), R, f(Nt.Test.unique{}), d(Nt.Test.unique{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Test.HitF(idx: Nat, -R: Type, f: Nt.Test -> R, G: Nt.Test -> R -> Type) -> Type:
  match idx:
    case 0n: G(Nt.Test.eq{}, P.applied(Nt.Test, R, f, Nt.Test.eq{}))
    case 1n: G(Nt.Test.lt{}, P.applied(Nt.Test, R, f, Nt.Test.lt{}))
    case 2n: G(Nt.Test.is_ctor{}, P.applied(Nt.Test, R, f, Nt.Test.is_ctor{}))
    case 3n: @+k: List<&2, Word(8n)> -> G(Nt.Test.ctor{k}, P.applied(Nt.Test, R, f, Nt.Test.ctor{k}))
    case 4n: @+k: List<&2, Word(8n)> -> @+n: Nat -> G(Nt.Test.count{k, n}, P.applied(Nt.Test, R, f, Nt.Test.count{k, n}))
    case 5n: @+k: List<&2, Word(8n)> -> @+n: Nat -> G(Nt.Test.exact{k, n}, P.applied(Nt.Test, R, f, Nt.Test.exact{k, n}))
    case 6n: G(Nt.Test.is_pair{}, P.applied(Nt.Test, R, f, Nt.Test.is_pair{}))
    case 7n: @+q: Bk.Quan -> G(Nt.Test.pair{q}, P.applied(Nt.Test, R, f, Nt.Test.pair{q}))
    case 8n: G(Nt.Test.live{}, P.applied(Nt.Test, R, f, Nt.Test.live{}))
    case 9n: G(Nt.Test.fun{}, P.applied(Nt.Test, R, f, Nt.Test.fun{}))
    case 10n: G(Nt.Test.exp{}, P.applied(Nt.Test, R, f, Nt.Test.exp{}))
    case 11n: G(Nt.Test.is_lab{}, P.applied(Nt.Test, R, f, Nt.Test.is_lab{}))
    case 12n: @+k: List<&2, Word(8n)> -> G(Nt.Test.lab{k}, P.applied(Nt.Test, R, f, Nt.Test.lab{k}))
    case 13n: G(Nt.Test.same{}, P.applied(Nt.Test, R, f, Nt.Test.same{}))
    case 14n: G(Nt.Test.rfl{}, P.applied(Nt.Test, R, f, Nt.Test.rfl{}))
    case 15n: G(Nt.Test.nil{}, P.applied(Nt.Test, R, f, Nt.Test.nil{}))
    case 16n: G(Nt.Test.con{}, P.applied(Nt.Test, R, f, Nt.Test.con{}))
    case 17n: G(Nt.Test.none{}, P.applied(Nt.Test, R, f, Nt.Test.none{}))
    case 18n: G(Nt.Test.small{}, P.applied(Nt.Test, R, f, Nt.Test.small{}))
    case 19n: G(Nt.Test.bits{}, P.applied(Nt.Test, R, f, Nt.Test.bits{}))
    case 20n: @+t: Nt.Num -> G(Nt.Test.num{t}, P.applied(Nt.Test, R, f, Nt.Test.num{t}))
    case 21n: @+r: Nt.Rel -> G(Nt.Test.rel{r}, P.applied(Nt.Test, R, f, Nt.Test.rel{r}))
    case 22n: G(Nt.Test.ptr{}, P.applied(Nt.Test, R, f, Nt.Test.ptr{}))
    case 23n: G(Nt.Test.data{}, P.applied(Nt.Test, R, f, Nt.Test.data{}))
    case 24n: G(Nt.Test.fwd{}, P.applied(Nt.Test, R, f, Nt.Test.fwd{}))
    case 25n: G(Nt.Test.arr{}, P.applied(Nt.Test, R, f, Nt.Test.arr{}))
    case 26n: G(Nt.Test.unique{}, P.applied(Nt.Test, R, f, Nt.Test.unique{}))
    case _: Unit

def test.at.f(+idx: Nat, -R: Type, o: Nt.Test, -f: Nt.Test -> R, -d: Nt.Test -> R, -G: Nt.Test -> R -> Type,
  hd: @+x: Nt.Test -> G(x, d(x)),
  e: {test.sees(R, test.mask_f(idx, R, f, d)) == test.sees(R, test.def_f(R, d)) : Nt.Test -> R -> Type},
  hit: Test.HitF(idx, R, f, G)) -> G(o, f(o)):
  match o:
    case Nt.Test.eq{}: P.at.f(idx, 0n, R, f(Nt.Test.eq{}), d(Nt.Test.eq{}), r => G(Nt.Test.eq{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.eq{}), P.point(Nt.Test, R, Nt.Test.eq{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.eq{}), {==}), hit, h => h)
    case Nt.Test.lt{}: P.at.f(idx, 1n, R, f(Nt.Test.lt{}), d(Nt.Test.lt{}), r => G(Nt.Test.lt{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.lt{}), P.point(Nt.Test, R, Nt.Test.lt{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.lt{}), {==}), hit, h => h)
    case Nt.Test.is_ctor{}: P.at.f(idx, 2n, R, f(Nt.Test.is_ctor{}), d(Nt.Test.is_ctor{}), r => G(Nt.Test.is_ctor{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.is_ctor{}), P.point(Nt.Test, R, Nt.Test.is_ctor{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.is_ctor{}), {==}), hit, h => h)
    case Nt.Test.ctor{+k}: P.at.f(idx, 3n, R, f(Nt.Test.ctor{k}), d(Nt.Test.ctor{k}), r => G(Nt.Test.ctor{k}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.ctor{k}), P.point(Nt.Test, R, Nt.Test.ctor{k}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.ctor{k}), {==}), hit, h => h(k))
    case Nt.Test.count{+k, +n}: P.at.f(idx, 4n, R, f(Nt.Test.count{k, n}), d(Nt.Test.count{k, n}), r => G(Nt.Test.count{k, n}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.count{k, n}), P.point(Nt.Test, R, Nt.Test.count{k, n}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.count{k, n}), {==}), hit, h => h(k, n))
    case Nt.Test.exact{+k, +n}: P.at.f(idx, 5n, R, f(Nt.Test.exact{k, n}), d(Nt.Test.exact{k, n}), r => G(Nt.Test.exact{k, n}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.exact{k, n}), P.point(Nt.Test, R, Nt.Test.exact{k, n}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.exact{k, n}), {==}), hit, h => h(k, n))
    case Nt.Test.is_pair{}: P.at.f(idx, 6n, R, f(Nt.Test.is_pair{}), d(Nt.Test.is_pair{}), r => G(Nt.Test.is_pair{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.is_pair{}), P.point(Nt.Test, R, Nt.Test.is_pair{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.is_pair{}), {==}), hit, h => h)
    case Nt.Test.pair{+q}: P.at.f(idx, 7n, R, f(Nt.Test.pair{q}), d(Nt.Test.pair{q}), r => G(Nt.Test.pair{q}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.pair{q}), P.point(Nt.Test, R, Nt.Test.pair{q}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.pair{q}), {==}), hit, h => h(q))
    case Nt.Test.live{}: P.at.f(idx, 8n, R, f(Nt.Test.live{}), d(Nt.Test.live{}), r => G(Nt.Test.live{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.live{}), P.point(Nt.Test, R, Nt.Test.live{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.live{}), {==}), hit, h => h)
    case Nt.Test.fun{}: P.at.f(idx, 9n, R, f(Nt.Test.fun{}), d(Nt.Test.fun{}), r => G(Nt.Test.fun{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.fun{}), P.point(Nt.Test, R, Nt.Test.fun{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.fun{}), {==}), hit, h => h)
    case Nt.Test.exp{}: P.at.f(idx, 10n, R, f(Nt.Test.exp{}), d(Nt.Test.exp{}), r => G(Nt.Test.exp{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.exp{}), P.point(Nt.Test, R, Nt.Test.exp{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.exp{}), {==}), hit, h => h)
    case Nt.Test.is_lab{}: P.at.f(idx, 11n, R, f(Nt.Test.is_lab{}), d(Nt.Test.is_lab{}), r => G(Nt.Test.is_lab{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.is_lab{}), P.point(Nt.Test, R, Nt.Test.is_lab{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.is_lab{}), {==}), hit, h => h)
    case Nt.Test.lab{+k}: P.at.f(idx, 12n, R, f(Nt.Test.lab{k}), d(Nt.Test.lab{k}), r => G(Nt.Test.lab{k}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.lab{k}), P.point(Nt.Test, R, Nt.Test.lab{k}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.lab{k}), {==}), hit, h => h(k))
    case Nt.Test.same{}: P.at.f(idx, 13n, R, f(Nt.Test.same{}), d(Nt.Test.same{}), r => G(Nt.Test.same{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.same{}), P.point(Nt.Test, R, Nt.Test.same{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.same{}), {==}), hit, h => h)
    case Nt.Test.rfl{}: P.at.f(idx, 14n, R, f(Nt.Test.rfl{}), d(Nt.Test.rfl{}), r => G(Nt.Test.rfl{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.rfl{}), P.point(Nt.Test, R, Nt.Test.rfl{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.rfl{}), {==}), hit, h => h)
    case Nt.Test.nil{}: P.at.f(idx, 15n, R, f(Nt.Test.nil{}), d(Nt.Test.nil{}), r => G(Nt.Test.nil{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.nil{}), P.point(Nt.Test, R, Nt.Test.nil{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.nil{}), {==}), hit, h => h)
    case Nt.Test.con{}: P.at.f(idx, Nu.n16(), R, f(Nt.Test.con{}), d(Nt.Test.con{}), r => G(Nt.Test.con{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.con{}), P.point(Nt.Test, R, Nt.Test.con{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.con{}), {==}), hit, h => h)
    case Nt.Test.none{}: P.at.f(idx, Nu.n17(), R, f(Nt.Test.none{}), d(Nt.Test.none{}), r => G(Nt.Test.none{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.none{}), P.point(Nt.Test, R, Nt.Test.none{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.none{}), {==}), hit, h => h)
    case Nt.Test.small{}: P.at.f(idx, Nu.n18(), R, f(Nt.Test.small{}), d(Nt.Test.small{}), r => G(Nt.Test.small{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.small{}), P.point(Nt.Test, R, Nt.Test.small{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.small{}), {==}), hit, h => h)
    case Nt.Test.bits{}: P.at.f(idx, Nu.n19(), R, f(Nt.Test.bits{}), d(Nt.Test.bits{}), r => G(Nt.Test.bits{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.bits{}), P.point(Nt.Test, R, Nt.Test.bits{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.bits{}), {==}), hit, h => h)
    case Nt.Test.num{+t}: P.at.f(idx, Nu.n20(), R, f(Nt.Test.num{t}), d(Nt.Test.num{t}), r => G(Nt.Test.num{t}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.num{t}), P.point(Nt.Test, R, Nt.Test.num{t}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.num{t}), {==}), hit, h => h(t))
    case Nt.Test.rel{+r0}: P.at.f(idx, Nu.n21(), R, f(Nt.Test.rel{r0}), d(Nt.Test.rel{r0}), r => G(Nt.Test.rel{r0}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.rel{r0}), P.point(Nt.Test, R, Nt.Test.rel{r0}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.rel{r0}), {==}), hit, h => h(r0))
    case Nt.Test.ptr{}: P.at.f(idx, Nu.n22(), R, f(Nt.Test.ptr{}), d(Nt.Test.ptr{}), r => G(Nt.Test.ptr{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.ptr{}), P.point(Nt.Test, R, Nt.Test.ptr{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.ptr{}), {==}), hit, h => h)
    case Nt.Test.data{}: P.at.f(idx, Nu.n23(), R, f(Nt.Test.data{}), d(Nt.Test.data{}), r => G(Nt.Test.data{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.data{}), P.point(Nt.Test, R, Nt.Test.data{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.data{}), {==}), hit, h => h)
    case Nt.Test.fwd{}: P.at.f(idx, Nu.n24(), R, f(Nt.Test.fwd{}), d(Nt.Test.fwd{}), r => G(Nt.Test.fwd{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.fwd{}), P.point(Nt.Test, R, Nt.Test.fwd{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.fwd{}), {==}), hit, h => h)
    case Nt.Test.arr{}: P.at.f(idx, Nu.n25(), R, f(Nt.Test.arr{}), d(Nt.Test.arr{}), r => G(Nt.Test.arr{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.arr{}), P.point(Nt.Test, R, Nt.Test.arr{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.arr{}), {==}), hit, h => h)
    case Nt.Test.unique{}: P.at.f(idx, Nu.n26(), R, f(Nt.Test.unique{}), d(Nt.Test.unique{}), r => G(Nt.Test.unique{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.unique{}), P.point(Nt.Test, R, Nt.Test.unique{}, test.sees(R, test.mask_f(idx, R, f, d)), test.sees(R, test.def_f(R, d)), e, d(Nt.Test.unique{}), {==}), hit, h => h)

# Mask beyond the final constructor to compare on every test shape.
def test.eq(-R: Type, w: Nt.Test, -f: Nt.Test -> R, -d: Nt.Test -> R,
  e: {test.sees(R, test.mask_f(Nu.n27(), R, f, d)) == test.sees(R, test.def_f(R, d)) : Nt.Test -> R -> Type}) -> {f(w) == d(w) : R}:
  test.at.f(Nu.n27(), R, w, f, d, x => r => {r == d(x) : R}, +_ => {==}, e, Unit{})

# =========================================================================
# 6. Nt.Op (35 constructors)
# 0:q1 1:succ 2:cons 3:snoc 4:to_u32 5:label 6:build 7:odd 8:data 9:prim
# 10:move 11:adr 12:fwd 13:size 14:plus 15:minus 16:at 17:span 18:add 19:sub
# 20:half 21:words 22:slot 23:left 24:right 25:from 26:count 27:arr 28:num
# 29:mul 30:u32_of_num 31:share 32:keep 33:own 34:fresh
# =========================================================================

def op.sees(-R: Type, -d: Nt.Op -> R) -> Nt.Op -> R -> Type:
  P.cases(Nt.Op -> R -> Type,
    \{Nt.Op.q1: P.Mark(R, d(Nt.Op.q1{}));
    \{Nt.Op.succ: P.Mark(R, d(Nt.Op.succ{}));
    \{Nt.Op.cons: P.Mark(R, d(Nt.Op.cons{}));
    \{Nt.Op.snoc: P.Mark(R, d(Nt.Op.snoc{}));
    \{Nt.Op.to_u32: P.Mark(R, d(Nt.Op.to_u32{}));
    \{Nt.Op.label: P.Mark(R, d(Nt.Op.label{}));
    \{Nt.Op.build: P.Mark(R, d(Nt.Op.build{}));
    \{Nt.Op.odd: P.Mark(R, d(Nt.Op.odd{}));
    \{Nt.Op.data: P.Mark(R, d(Nt.Op.data{}));
    \{Nt.Op.prim: p => P.Mark(R, d(Nt.Op.prim{p}));
    \{Nt.Op.move: P.Mark(R, d(Nt.Op.move{}));
    \{Nt.Op.adr: P.Mark(R, d(Nt.Op.adr{}));
    \{Nt.Op.fwd: P.Mark(R, d(Nt.Op.fwd{}));
    \{Nt.Op.size: P.Mark(R, d(Nt.Op.size{}));
    \{Nt.Op.plus: P.Mark(R, d(Nt.Op.plus{}));
    \{Nt.Op.minus: P.Mark(R, d(Nt.Op.minus{}));
    \{Nt.Op.at: P.Mark(R, d(Nt.Op.at{}));
    \{Nt.Op.span: P.Mark(R, d(Nt.Op.span{}));
    \{Nt.Op.add: P.Mark(R, d(Nt.Op.add{}));
    \{Nt.Op.sub: P.Mark(R, d(Nt.Op.sub{}));
    \{Nt.Op.half: P.Mark(R, d(Nt.Op.half{}));
    \{Nt.Op.words: P.Mark(R, d(Nt.Op.words{}));
    \{Nt.Op.slot: P.Mark(R, d(Nt.Op.slot{}));
    \{Nt.Op.left: P.Mark(R, d(Nt.Op.left{}));
    \{Nt.Op.right: P.Mark(R, d(Nt.Op.right{}));
    \{Nt.Op.from: P.Mark(R, d(Nt.Op.from{}));
    \{Nt.Op.count: P.Mark(R, d(Nt.Op.count{}));
    \{Nt.Op.arr: P.Mark(R, d(Nt.Op.arr{}));
    \{Nt.Op.num: P.Mark(R, d(Nt.Op.num{}));
    \{Nt.Op.mul: P.Mark(R, d(Nt.Op.mul{}));
    \{Nt.Op.u32_of_num: P.Mark(R, d(Nt.Op.u32_of_num{}));
    \{Nt.Op.share: P.Mark(R, d(Nt.Op.share{}));
    \{Nt.Op.keep: P.Mark(R, d(Nt.Op.keep{}));
    \{Nt.Op.own: P.Mark(R, d(Nt.Op.own{}));
    \{Nt.Op.fresh: P.Mark(R, d(Nt.Op.fresh{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})

def op.def_f(-R: Type, d: Nt.Op -> R) -> Nt.Op -> R:
  \{Nt.Op.q1: d(Nt.Op.q1{});
  \{Nt.Op.succ: d(Nt.Op.succ{});
  \{Nt.Op.cons: d(Nt.Op.cons{});
  \{Nt.Op.snoc: d(Nt.Op.snoc{});
  \{Nt.Op.to_u32: d(Nt.Op.to_u32{});
  \{Nt.Op.label: d(Nt.Op.label{});
  \{Nt.Op.build: d(Nt.Op.build{});
  \{Nt.Op.odd: d(Nt.Op.odd{});
  \{Nt.Op.data: d(Nt.Op.data{});
  \{Nt.Op.prim: p => d(Nt.Op.prim{p});
  \{Nt.Op.move: d(Nt.Op.move{});
  \{Nt.Op.adr: d(Nt.Op.adr{});
  \{Nt.Op.fwd: d(Nt.Op.fwd{});
  \{Nt.Op.size: d(Nt.Op.size{});
  \{Nt.Op.plus: d(Nt.Op.plus{});
  \{Nt.Op.minus: d(Nt.Op.minus{});
  \{Nt.Op.at: d(Nt.Op.at{});
  \{Nt.Op.span: d(Nt.Op.span{});
  \{Nt.Op.add: d(Nt.Op.add{});
  \{Nt.Op.sub: d(Nt.Op.sub{});
  \{Nt.Op.half: d(Nt.Op.half{});
  \{Nt.Op.words: d(Nt.Op.words{});
  \{Nt.Op.slot: d(Nt.Op.slot{});
  \{Nt.Op.left: d(Nt.Op.left{});
  \{Nt.Op.right: d(Nt.Op.right{});
  \{Nt.Op.from: d(Nt.Op.from{});
  \{Nt.Op.count: d(Nt.Op.count{});
  \{Nt.Op.arr: d(Nt.Op.arr{});
  \{Nt.Op.num: d(Nt.Op.num{});
  \{Nt.Op.mul: d(Nt.Op.mul{});
  \{Nt.Op.u32_of_num: d(Nt.Op.u32_of_num{});
  \{Nt.Op.share: d(Nt.Op.share{});
  \{Nt.Op.keep: d(Nt.Op.keep{});
  \{Nt.Op.own: d(Nt.Op.own{});
  \{Nt.Op.fresh: d(Nt.Op.fresh{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def op.mask_f(+idx: Nat, -R: Type, f: Nt.Op -> R, d: Nt.Op -> R) -> Nt.Op -> R:
  \{Nt.Op.q1: P.mask.f(Nat.is_eq(idx, 0n), R, f(Nt.Op.q1{}), d(Nt.Op.q1{}));
  \{Nt.Op.succ: P.mask.f(Nat.is_eq(idx, 1n), R, f(Nt.Op.succ{}), d(Nt.Op.succ{}));
  \{Nt.Op.cons: P.mask.f(Nat.is_eq(idx, 2n), R, f(Nt.Op.cons{}), d(Nt.Op.cons{}));
  \{Nt.Op.snoc: P.mask.f(Nat.is_eq(idx, 3n), R, f(Nt.Op.snoc{}), d(Nt.Op.snoc{}));
  \{Nt.Op.to_u32: P.mask.f(Nat.is_eq(idx, 4n), R, f(Nt.Op.to_u32{}), d(Nt.Op.to_u32{}));
  \{Nt.Op.label: P.mask.f(Nat.is_eq(idx, 5n), R, f(Nt.Op.label{}), d(Nt.Op.label{}));
  \{Nt.Op.build: P.mask.f(Nat.is_eq(idx, 6n), R, f(Nt.Op.build{}), d(Nt.Op.build{}));
  \{Nt.Op.odd: P.mask.f(Nat.is_eq(idx, 7n), R, f(Nt.Op.odd{}), d(Nt.Op.odd{}));
  \{Nt.Op.data: P.mask.f(Nat.is_eq(idx, 8n), R, f(Nt.Op.data{}), d(Nt.Op.data{}));
  \{Nt.Op.prim: +p => P.mask.f(Nat.is_eq(idx, 9n), R, f(Nt.Op.prim{p}), d(Nt.Op.prim{p}));
  \{Nt.Op.move: P.mask.f(Nat.is_eq(idx, 10n), R, f(Nt.Op.move{}), d(Nt.Op.move{}));
  \{Nt.Op.adr: P.mask.f(Nat.is_eq(idx, 11n), R, f(Nt.Op.adr{}), d(Nt.Op.adr{}));
  \{Nt.Op.fwd: P.mask.f(Nat.is_eq(idx, 12n), R, f(Nt.Op.fwd{}), d(Nt.Op.fwd{}));
  \{Nt.Op.size: P.mask.f(Nat.is_eq(idx, 13n), R, f(Nt.Op.size{}), d(Nt.Op.size{}));
  \{Nt.Op.plus: P.mask.f(Nat.is_eq(idx, 14n), R, f(Nt.Op.plus{}), d(Nt.Op.plus{}));
  \{Nt.Op.minus: P.mask.f(Nat.is_eq(idx, 15n), R, f(Nt.Op.minus{}), d(Nt.Op.minus{}));
  \{Nt.Op.at: P.mask.f(Nat.is_eq(idx, Nu.n16()), R, f(Nt.Op.at{}), d(Nt.Op.at{}));
  \{Nt.Op.span: P.mask.f(Nat.is_eq(idx, Nu.n17()), R, f(Nt.Op.span{}), d(Nt.Op.span{}));
  \{Nt.Op.add: P.mask.f(Nat.is_eq(idx, Nu.n18()), R, f(Nt.Op.add{}), d(Nt.Op.add{}));
  \{Nt.Op.sub: P.mask.f(Nat.is_eq(idx, Nu.n19()), R, f(Nt.Op.sub{}), d(Nt.Op.sub{}));
  \{Nt.Op.half: P.mask.f(Nat.is_eq(idx, Nu.n20()), R, f(Nt.Op.half{}), d(Nt.Op.half{}));
  \{Nt.Op.words: P.mask.f(Nat.is_eq(idx, Nu.n21()), R, f(Nt.Op.words{}), d(Nt.Op.words{}));
  \{Nt.Op.slot: P.mask.f(Nat.is_eq(idx, Nu.n22()), R, f(Nt.Op.slot{}), d(Nt.Op.slot{}));
  \{Nt.Op.left: P.mask.f(Nat.is_eq(idx, Nu.n23()), R, f(Nt.Op.left{}), d(Nt.Op.left{}));
  \{Nt.Op.right: P.mask.f(Nat.is_eq(idx, Nu.n24()), R, f(Nt.Op.right{}), d(Nt.Op.right{}));
  \{Nt.Op.from: P.mask.f(Nat.is_eq(idx, Nu.n25()), R, f(Nt.Op.from{}), d(Nt.Op.from{}));
  \{Nt.Op.count: P.mask.f(Nat.is_eq(idx, Nu.n26()), R, f(Nt.Op.count{}), d(Nt.Op.count{}));
  \{Nt.Op.arr: P.mask.f(Nat.is_eq(idx, Nu.n27()), R, f(Nt.Op.arr{}), d(Nt.Op.arr{}));
  \{Nt.Op.num: P.mask.f(Nat.is_eq(idx, Nu.n28()), R, f(Nt.Op.num{}), d(Nt.Op.num{}));
  \{Nt.Op.mul: P.mask.f(Nat.is_eq(idx, Nu.n29()), R, f(Nt.Op.mul{}), d(Nt.Op.mul{}));
  \{Nt.Op.u32_of_num: P.mask.f(Nat.is_eq(idx, Nu.n30()), R, f(Nt.Op.u32_of_num{}), d(Nt.Op.u32_of_num{}));
  \{Nt.Op.share: P.mask.f(Nat.is_eq(idx, Nu.n31()), R, f(Nt.Op.share{}), d(Nt.Op.share{}));
  \{Nt.Op.keep: P.mask.f(Nat.is_eq(idx, Nu.n32()), R, f(Nt.Op.keep{}), d(Nt.Op.keep{}));
  \{Nt.Op.own: P.mask.f(Nat.is_eq(idx, Nu.n33()), R, f(Nt.Op.own{}), d(Nt.Op.own{}));
  \{Nt.Op.fresh: P.mask.f(Nat.is_eq(idx, Nu.n34()), R, f(Nt.Op.fresh{}), d(Nt.Op.fresh{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Op.HitF(idx: Nat, -R: Type, f: Nt.Op -> R, G: Nt.Op -> R -> Type) -> Type:
  match idx:
    case 0n: G(Nt.Op.q1{}, P.applied(Nt.Op, R, f, Nt.Op.q1{}))
    case 1n: G(Nt.Op.succ{}, P.applied(Nt.Op, R, f, Nt.Op.succ{}))
    case 2n: G(Nt.Op.cons{}, P.applied(Nt.Op, R, f, Nt.Op.cons{}))
    case 3n: G(Nt.Op.snoc{}, P.applied(Nt.Op, R, f, Nt.Op.snoc{}))
    case 4n: G(Nt.Op.to_u32{}, P.applied(Nt.Op, R, f, Nt.Op.to_u32{}))
    case 5n: G(Nt.Op.label{}, P.applied(Nt.Op, R, f, Nt.Op.label{}))
    case 6n: G(Nt.Op.build{}, P.applied(Nt.Op, R, f, Nt.Op.build{}))
    case 7n: G(Nt.Op.odd{}, P.applied(Nt.Op, R, f, Nt.Op.odd{}))
    case 8n: G(Nt.Op.data{}, P.applied(Nt.Op, R, f, Nt.Op.data{}))
    case 9n: @+p: Nt.Prim -> G(Nt.Op.prim{p}, P.applied(Nt.Op, R, f, Nt.Op.prim{p}))
    case 10n: G(Nt.Op.move{}, P.applied(Nt.Op, R, f, Nt.Op.move{}))
    case 11n: G(Nt.Op.adr{}, P.applied(Nt.Op, R, f, Nt.Op.adr{}))
    case 12n: G(Nt.Op.fwd{}, P.applied(Nt.Op, R, f, Nt.Op.fwd{}))
    case 13n: G(Nt.Op.size{}, P.applied(Nt.Op, R, f, Nt.Op.size{}))
    case 14n: G(Nt.Op.plus{}, P.applied(Nt.Op, R, f, Nt.Op.plus{}))
    case 15n: G(Nt.Op.minus{}, P.applied(Nt.Op, R, f, Nt.Op.minus{}))
    case 16n: G(Nt.Op.at{}, P.applied(Nt.Op, R, f, Nt.Op.at{}))
    case 17n: G(Nt.Op.span{}, P.applied(Nt.Op, R, f, Nt.Op.span{}))
    case 18n: G(Nt.Op.add{}, P.applied(Nt.Op, R, f, Nt.Op.add{}))
    case 19n: G(Nt.Op.sub{}, P.applied(Nt.Op, R, f, Nt.Op.sub{}))
    case 20n: G(Nt.Op.half{}, P.applied(Nt.Op, R, f, Nt.Op.half{}))
    case 21n: G(Nt.Op.words{}, P.applied(Nt.Op, R, f, Nt.Op.words{}))
    case 22n: G(Nt.Op.slot{}, P.applied(Nt.Op, R, f, Nt.Op.slot{}))
    case 23n: G(Nt.Op.left{}, P.applied(Nt.Op, R, f, Nt.Op.left{}))
    case 24n: G(Nt.Op.right{}, P.applied(Nt.Op, R, f, Nt.Op.right{}))
    case 25n: G(Nt.Op.from{}, P.applied(Nt.Op, R, f, Nt.Op.from{}))
    case 26n: G(Nt.Op.count{}, P.applied(Nt.Op, R, f, Nt.Op.count{}))
    case 27n: G(Nt.Op.arr{}, P.applied(Nt.Op, R, f, Nt.Op.arr{}))
    case 28n: G(Nt.Op.num{}, P.applied(Nt.Op, R, f, Nt.Op.num{}))
    case 29n: G(Nt.Op.mul{}, P.applied(Nt.Op, R, f, Nt.Op.mul{}))
    case 30n: G(Nt.Op.u32_of_num{}, P.applied(Nt.Op, R, f, Nt.Op.u32_of_num{}))
    case 31n: G(Nt.Op.share{}, P.applied(Nt.Op, R, f, Nt.Op.share{}))
    case 32n: G(Nt.Op.keep{}, P.applied(Nt.Op, R, f, Nt.Op.keep{}))
    case 33n: G(Nt.Op.own{}, P.applied(Nt.Op, R, f, Nt.Op.own{}))
    case 34n: G(Nt.Op.fresh{}, P.applied(Nt.Op, R, f, Nt.Op.fresh{}))
    case _: Unit

def op.at.f(+idx: Nat, -R: Type, o: Nt.Op, -f: Nt.Op -> R, -d: Nt.Op -> R, -G: Nt.Op -> R -> Type,
  hd: @+x: Nt.Op -> G(x, d(x)),
  e: {op.sees(R, op.mask_f(idx, R, f, d)) == op.sees(R, op.def_f(R, d)) : Nt.Op -> R -> Type},
  hit: Op.HitF(idx, R, f, G)) -> G(o, f(o)):
  match o:
    case Nt.Op.q1{}: P.at.f(idx, 0n, R, f(Nt.Op.q1{}), d(Nt.Op.q1{}), r => G(Nt.Op.q1{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.q1{}), P.point(Nt.Op, R, Nt.Op.q1{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.q1{}), {==}), hit, h => h)
    case Nt.Op.succ{}: P.at.f(idx, 1n, R, f(Nt.Op.succ{}), d(Nt.Op.succ{}), r => G(Nt.Op.succ{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.succ{}), P.point(Nt.Op, R, Nt.Op.succ{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.succ{}), {==}), hit, h => h)
    case Nt.Op.cons{}: P.at.f(idx, 2n, R, f(Nt.Op.cons{}), d(Nt.Op.cons{}), r => G(Nt.Op.cons{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.cons{}), P.point(Nt.Op, R, Nt.Op.cons{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.cons{}), {==}), hit, h => h)
    case Nt.Op.snoc{}: P.at.f(idx, 3n, R, f(Nt.Op.snoc{}), d(Nt.Op.snoc{}), r => G(Nt.Op.snoc{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.snoc{}), P.point(Nt.Op, R, Nt.Op.snoc{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.snoc{}), {==}), hit, h => h)
    case Nt.Op.to_u32{}: P.at.f(idx, 4n, R, f(Nt.Op.to_u32{}), d(Nt.Op.to_u32{}), r => G(Nt.Op.to_u32{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.to_u32{}), P.point(Nt.Op, R, Nt.Op.to_u32{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.to_u32{}), {==}), hit, h => h)
    case Nt.Op.label{}: P.at.f(idx, 5n, R, f(Nt.Op.label{}), d(Nt.Op.label{}), r => G(Nt.Op.label{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.label{}), P.point(Nt.Op, R, Nt.Op.label{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.label{}), {==}), hit, h => h)
    case Nt.Op.build{}: P.at.f(idx, 6n, R, f(Nt.Op.build{}), d(Nt.Op.build{}), r => G(Nt.Op.build{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.build{}), P.point(Nt.Op, R, Nt.Op.build{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.build{}), {==}), hit, h => h)
    case Nt.Op.odd{}: P.at.f(idx, 7n, R, f(Nt.Op.odd{}), d(Nt.Op.odd{}), r => G(Nt.Op.odd{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.odd{}), P.point(Nt.Op, R, Nt.Op.odd{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.odd{}), {==}), hit, h => h)
    case Nt.Op.data{}: P.at.f(idx, 8n, R, f(Nt.Op.data{}), d(Nt.Op.data{}), r => G(Nt.Op.data{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.data{}), P.point(Nt.Op, R, Nt.Op.data{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.data{}), {==}), hit, h => h)
    case Nt.Op.prim{+p}: P.at.f(idx, 9n, R, f(Nt.Op.prim{p}), d(Nt.Op.prim{p}), r => G(Nt.Op.prim{p}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.prim{p}), P.point(Nt.Op, R, Nt.Op.prim{p}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.prim{p}), {==}), hit, h => h(p))
    case Nt.Op.move{}: P.at.f(idx, 10n, R, f(Nt.Op.move{}), d(Nt.Op.move{}), r => G(Nt.Op.move{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.move{}), P.point(Nt.Op, R, Nt.Op.move{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.move{}), {==}), hit, h => h)
    case Nt.Op.adr{}: P.at.f(idx, 11n, R, f(Nt.Op.adr{}), d(Nt.Op.adr{}), r => G(Nt.Op.adr{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.adr{}), P.point(Nt.Op, R, Nt.Op.adr{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.adr{}), {==}), hit, h => h)
    case Nt.Op.fwd{}: P.at.f(idx, 12n, R, f(Nt.Op.fwd{}), d(Nt.Op.fwd{}), r => G(Nt.Op.fwd{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.fwd{}), P.point(Nt.Op, R, Nt.Op.fwd{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.fwd{}), {==}), hit, h => h)
    case Nt.Op.size{}: P.at.f(idx, 13n, R, f(Nt.Op.size{}), d(Nt.Op.size{}), r => G(Nt.Op.size{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.size{}), P.point(Nt.Op, R, Nt.Op.size{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.size{}), {==}), hit, h => h)
    case Nt.Op.plus{}: P.at.f(idx, 14n, R, f(Nt.Op.plus{}), d(Nt.Op.plus{}), r => G(Nt.Op.plus{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.plus{}), P.point(Nt.Op, R, Nt.Op.plus{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.plus{}), {==}), hit, h => h)
    case Nt.Op.minus{}: P.at.f(idx, 15n, R, f(Nt.Op.minus{}), d(Nt.Op.minus{}), r => G(Nt.Op.minus{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.minus{}), P.point(Nt.Op, R, Nt.Op.minus{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.minus{}), {==}), hit, h => h)
    case Nt.Op.at{}: P.at.f(idx, Nu.n16(), R, f(Nt.Op.at{}), d(Nt.Op.at{}), r => G(Nt.Op.at{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.at{}), P.point(Nt.Op, R, Nt.Op.at{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.at{}), {==}), hit, h => h)
    case Nt.Op.span{}: P.at.f(idx, Nu.n17(), R, f(Nt.Op.span{}), d(Nt.Op.span{}), r => G(Nt.Op.span{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.span{}), P.point(Nt.Op, R, Nt.Op.span{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.span{}), {==}), hit, h => h)
    case Nt.Op.add{}: P.at.f(idx, Nu.n18(), R, f(Nt.Op.add{}), d(Nt.Op.add{}), r => G(Nt.Op.add{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.add{}), P.point(Nt.Op, R, Nt.Op.add{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.add{}), {==}), hit, h => h)
    case Nt.Op.sub{}: P.at.f(idx, Nu.n19(), R, f(Nt.Op.sub{}), d(Nt.Op.sub{}), r => G(Nt.Op.sub{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.sub{}), P.point(Nt.Op, R, Nt.Op.sub{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.sub{}), {==}), hit, h => h)
    case Nt.Op.half{}: P.at.f(idx, Nu.n20(), R, f(Nt.Op.half{}), d(Nt.Op.half{}), r => G(Nt.Op.half{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.half{}), P.point(Nt.Op, R, Nt.Op.half{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.half{}), {==}), hit, h => h)
    case Nt.Op.words{}: P.at.f(idx, Nu.n21(), R, f(Nt.Op.words{}), d(Nt.Op.words{}), r => G(Nt.Op.words{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.words{}), P.point(Nt.Op, R, Nt.Op.words{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.words{}), {==}), hit, h => h)
    case Nt.Op.slot{}: P.at.f(idx, Nu.n22(), R, f(Nt.Op.slot{}), d(Nt.Op.slot{}), r => G(Nt.Op.slot{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.slot{}), P.point(Nt.Op, R, Nt.Op.slot{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.slot{}), {==}), hit, h => h)
    case Nt.Op.left{}: P.at.f(idx, Nu.n23(), R, f(Nt.Op.left{}), d(Nt.Op.left{}), r => G(Nt.Op.left{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.left{}), P.point(Nt.Op, R, Nt.Op.left{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.left{}), {==}), hit, h => h)
    case Nt.Op.right{}: P.at.f(idx, Nu.n24(), R, f(Nt.Op.right{}), d(Nt.Op.right{}), r => G(Nt.Op.right{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.right{}), P.point(Nt.Op, R, Nt.Op.right{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.right{}), {==}), hit, h => h)
    case Nt.Op.from{}: P.at.f(idx, Nu.n25(), R, f(Nt.Op.from{}), d(Nt.Op.from{}), r => G(Nt.Op.from{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.from{}), P.point(Nt.Op, R, Nt.Op.from{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.from{}), {==}), hit, h => h)
    case Nt.Op.count{}: P.at.f(idx, Nu.n26(), R, f(Nt.Op.count{}), d(Nt.Op.count{}), r => G(Nt.Op.count{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.count{}), P.point(Nt.Op, R, Nt.Op.count{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.count{}), {==}), hit, h => h)
    case Nt.Op.arr{}: P.at.f(idx, Nu.n27(), R, f(Nt.Op.arr{}), d(Nt.Op.arr{}), r => G(Nt.Op.arr{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.arr{}), P.point(Nt.Op, R, Nt.Op.arr{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.arr{}), {==}), hit, h => h)
    case Nt.Op.num{}: P.at.f(idx, Nu.n28(), R, f(Nt.Op.num{}), d(Nt.Op.num{}), r => G(Nt.Op.num{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.num{}), P.point(Nt.Op, R, Nt.Op.num{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.num{}), {==}), hit, h => h)
    case Nt.Op.mul{}: P.at.f(idx, Nu.n29(), R, f(Nt.Op.mul{}), d(Nt.Op.mul{}), r => G(Nt.Op.mul{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.mul{}), P.point(Nt.Op, R, Nt.Op.mul{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.mul{}), {==}), hit, h => h)
    case Nt.Op.u32_of_num{}: P.at.f(idx, Nu.n30(), R, f(Nt.Op.u32_of_num{}), d(Nt.Op.u32_of_num{}), r => G(Nt.Op.u32_of_num{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.u32_of_num{}), P.point(Nt.Op, R, Nt.Op.u32_of_num{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.u32_of_num{}), {==}), hit, h => h)
    case Nt.Op.share{}: P.at.f(idx, Nu.n31(), R, f(Nt.Op.share{}), d(Nt.Op.share{}), r => G(Nt.Op.share{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.share{}), P.point(Nt.Op, R, Nt.Op.share{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.share{}), {==}), hit, h => h)
    case Nt.Op.keep{}: P.at.f(idx, Nu.n32(), R, f(Nt.Op.keep{}), d(Nt.Op.keep{}), r => G(Nt.Op.keep{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.keep{}), P.point(Nt.Op, R, Nt.Op.keep{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.keep{}), {==}), hit, h => h)
    case Nt.Op.own{}: P.at.f(idx, Nu.n33(), R, f(Nt.Op.own{}), d(Nt.Op.own{}), r => G(Nt.Op.own{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.own{}), P.point(Nt.Op, R, Nt.Op.own{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.own{}), {==}), hit, h => h)
    case Nt.Op.fresh{}: P.at.f(idx, Nu.n34(), R, f(Nt.Op.fresh{}), d(Nt.Op.fresh{}), r => G(Nt.Op.fresh{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.fresh{}), P.point(Nt.Op, R, Nt.Op.fresh{}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Nt.Op.fresh{}), {==}), hit, h => h)

def op.at(+idx: Nat, o: Nt.Op, -pr: Nt.Op -> Bool, -G: Nt.Op -> Type,
  +h: {pr(o) == True{} : Bool},
  e: {op.sees(Bool, op.mask_f(idx, Bool, pr, _ => False{})) == op.sees(Bool, op.def_f(Bool, _ => False{})) : Nt.Op -> Bool -> Type},
  hit: Op.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(o):
  op.at.f(idx, Bool, o, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

# =========================================================================
# 7. Nt.Prim (30 constructors)
# 0:nat_add 1:nat_sub 2:nat_mul 3:nat_double 4:nat_pred 5:nat_div 6:nat_mod
# 7:u32_add 8:u32_sub 9:u32_mul 10:u32_div 11:u32_mod 12:u32_and 13:u32_or
# 14:u32_xor 15:u32_not 16:u32_inc 17:u32_shl 18:u32_shr 19:u32_shln
# 20:u32_shrn 21:u32_to_nat 22:u32_count 23:u32_from_nat 24:u32_fit
# 25:word_u32 26:word_nat 27:u32_word 28:word_tail 29:f32
# =========================================================================

def prim.sees(-R: Type, -d: Nt.Prim -> R) -> Nt.Prim -> R -> Type:
  P.cases(Nt.Prim -> R -> Type,
    \{Nt.Prim.nat_add: P.Mark(R, d(Nt.Prim.nat_add{}));
    \{Nt.Prim.nat_sub: P.Mark(R, d(Nt.Prim.nat_sub{}));
    \{Nt.Prim.nat_mul: P.Mark(R, d(Nt.Prim.nat_mul{}));
    \{Nt.Prim.nat_double: P.Mark(R, d(Nt.Prim.nat_double{}));
    \{Nt.Prim.nat_pred: P.Mark(R, d(Nt.Prim.nat_pred{}));
    \{Nt.Prim.nat_div: P.Mark(R, d(Nt.Prim.nat_div{}));
    \{Nt.Prim.nat_mod: P.Mark(R, d(Nt.Prim.nat_mod{}));
    \{Nt.Prim.u32_add: P.Mark(R, d(Nt.Prim.u32_add{}));
    \{Nt.Prim.u32_sub: P.Mark(R, d(Nt.Prim.u32_sub{}));
    \{Nt.Prim.u32_mul: P.Mark(R, d(Nt.Prim.u32_mul{}));
    \{Nt.Prim.u32_div: P.Mark(R, d(Nt.Prim.u32_div{}));
    \{Nt.Prim.u32_mod: P.Mark(R, d(Nt.Prim.u32_mod{}));
    \{Nt.Prim.u32_and: P.Mark(R, d(Nt.Prim.u32_and{}));
    \{Nt.Prim.u32_or: P.Mark(R, d(Nt.Prim.u32_or{}));
    \{Nt.Prim.u32_xor: P.Mark(R, d(Nt.Prim.u32_xor{}));
    \{Nt.Prim.u32_not: P.Mark(R, d(Nt.Prim.u32_not{}));
    \{Nt.Prim.u32_inc: P.Mark(R, d(Nt.Prim.u32_inc{}));
    \{Nt.Prim.u32_shl: P.Mark(R, d(Nt.Prim.u32_shl{}));
    \{Nt.Prim.u32_shr: P.Mark(R, d(Nt.Prim.u32_shr{}));
    \{Nt.Prim.u32_shln: P.Mark(R, d(Nt.Prim.u32_shln{}));
    \{Nt.Prim.u32_shrn: P.Mark(R, d(Nt.Prim.u32_shrn{}));
    \{Nt.Prim.u32_to_nat: P.Mark(R, d(Nt.Prim.u32_to_nat{}));
    \{Nt.Prim.u32_count: c => P.Mark(R, d(Nt.Prim.u32_count{c}));
    \{Nt.Prim.u32_from_nat: P.Mark(R, d(Nt.Prim.u32_from_nat{}));
    \{Nt.Prim.u32_fit: n => P.Mark(R, d(Nt.Prim.u32_fit{n}));
    \{Nt.Prim.word_u32: n => P.Mark(R, d(Nt.Prim.word_u32{n}));
    \{Nt.Prim.word_nat: n => P.Mark(R, d(Nt.Prim.word_nat{n}));
    \{Nt.Prim.u32_word: P.Mark(R, d(Nt.Prim.u32_word{}));
    \{Nt.Prim.word_tail: n => P.Mark(R, d(Nt.Prim.word_tail{n}));
    \{Nt.Prim.f32: o => P.Mark(R, d(Nt.Prim.f32{o})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})

def prim.def_f(-R: Type, d: Nt.Prim -> R) -> Nt.Prim -> R:
  \{Nt.Prim.nat_add: d(Nt.Prim.nat_add{});
  \{Nt.Prim.nat_sub: d(Nt.Prim.nat_sub{});
  \{Nt.Prim.nat_mul: d(Nt.Prim.nat_mul{});
  \{Nt.Prim.nat_double: d(Nt.Prim.nat_double{});
  \{Nt.Prim.nat_pred: d(Nt.Prim.nat_pred{});
  \{Nt.Prim.nat_div: d(Nt.Prim.nat_div{});
  \{Nt.Prim.nat_mod: d(Nt.Prim.nat_mod{});
  \{Nt.Prim.u32_add: d(Nt.Prim.u32_add{});
  \{Nt.Prim.u32_sub: d(Nt.Prim.u32_sub{});
  \{Nt.Prim.u32_mul: d(Nt.Prim.u32_mul{});
  \{Nt.Prim.u32_div: d(Nt.Prim.u32_div{});
  \{Nt.Prim.u32_mod: d(Nt.Prim.u32_mod{});
  \{Nt.Prim.u32_and: d(Nt.Prim.u32_and{});
  \{Nt.Prim.u32_or: d(Nt.Prim.u32_or{});
  \{Nt.Prim.u32_xor: d(Nt.Prim.u32_xor{});
  \{Nt.Prim.u32_not: d(Nt.Prim.u32_not{});
  \{Nt.Prim.u32_inc: d(Nt.Prim.u32_inc{});
  \{Nt.Prim.u32_shl: d(Nt.Prim.u32_shl{});
  \{Nt.Prim.u32_shr: d(Nt.Prim.u32_shr{});
  \{Nt.Prim.u32_shln: d(Nt.Prim.u32_shln{});
  \{Nt.Prim.u32_shrn: d(Nt.Prim.u32_shrn{});
  \{Nt.Prim.u32_to_nat: d(Nt.Prim.u32_to_nat{});
  \{Nt.Prim.u32_count: c => d(Nt.Prim.u32_count{c});
  \{Nt.Prim.u32_from_nat: d(Nt.Prim.u32_from_nat{});
  \{Nt.Prim.u32_fit: n => d(Nt.Prim.u32_fit{n});
  \{Nt.Prim.word_u32: n => d(Nt.Prim.word_u32{n});
  \{Nt.Prim.word_nat: n => d(Nt.Prim.word_nat{n});
  \{Nt.Prim.u32_word: d(Nt.Prim.u32_word{});
  \{Nt.Prim.word_tail: n => d(Nt.Prim.word_tail{n});
  \{Nt.Prim.f32: o => d(Nt.Prim.f32{o}); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def prim.mask_f(+idx: Nat, -R: Type, f: Nt.Prim -> R, d: Nt.Prim -> R) -> Nt.Prim -> R:
  \{Nt.Prim.nat_add: P.mask.f(Nat.is_eq(idx, 0n), R, f(Nt.Prim.nat_add{}), d(Nt.Prim.nat_add{}));
  \{Nt.Prim.nat_sub: P.mask.f(Nat.is_eq(idx, 1n), R, f(Nt.Prim.nat_sub{}), d(Nt.Prim.nat_sub{}));
  \{Nt.Prim.nat_mul: P.mask.f(Nat.is_eq(idx, 2n), R, f(Nt.Prim.nat_mul{}), d(Nt.Prim.nat_mul{}));
  \{Nt.Prim.nat_double: P.mask.f(Nat.is_eq(idx, 3n), R, f(Nt.Prim.nat_double{}), d(Nt.Prim.nat_double{}));
  \{Nt.Prim.nat_pred: P.mask.f(Nat.is_eq(idx, 4n), R, f(Nt.Prim.nat_pred{}), d(Nt.Prim.nat_pred{}));
  \{Nt.Prim.nat_div: P.mask.f(Nat.is_eq(idx, 5n), R, f(Nt.Prim.nat_div{}), d(Nt.Prim.nat_div{}));
  \{Nt.Prim.nat_mod: P.mask.f(Nat.is_eq(idx, 6n), R, f(Nt.Prim.nat_mod{}), d(Nt.Prim.nat_mod{}));
  \{Nt.Prim.u32_add: P.mask.f(Nat.is_eq(idx, 7n), R, f(Nt.Prim.u32_add{}), d(Nt.Prim.u32_add{}));
  \{Nt.Prim.u32_sub: P.mask.f(Nat.is_eq(idx, 8n), R, f(Nt.Prim.u32_sub{}), d(Nt.Prim.u32_sub{}));
  \{Nt.Prim.u32_mul: P.mask.f(Nat.is_eq(idx, 9n), R, f(Nt.Prim.u32_mul{}), d(Nt.Prim.u32_mul{}));
  \{Nt.Prim.u32_div: P.mask.f(Nat.is_eq(idx, 10n), R, f(Nt.Prim.u32_div{}), d(Nt.Prim.u32_div{}));
  \{Nt.Prim.u32_mod: P.mask.f(Nat.is_eq(idx, 11n), R, f(Nt.Prim.u32_mod{}), d(Nt.Prim.u32_mod{}));
  \{Nt.Prim.u32_and: P.mask.f(Nat.is_eq(idx, 12n), R, f(Nt.Prim.u32_and{}), d(Nt.Prim.u32_and{}));
  \{Nt.Prim.u32_or: P.mask.f(Nat.is_eq(idx, 13n), R, f(Nt.Prim.u32_or{}), d(Nt.Prim.u32_or{}));
  \{Nt.Prim.u32_xor: P.mask.f(Nat.is_eq(idx, 14n), R, f(Nt.Prim.u32_xor{}), d(Nt.Prim.u32_xor{}));
  \{Nt.Prim.u32_not: P.mask.f(Nat.is_eq(idx, 15n), R, f(Nt.Prim.u32_not{}), d(Nt.Prim.u32_not{}));
  \{Nt.Prim.u32_inc: P.mask.f(Nat.is_eq(idx, Nu.n16()), R, f(Nt.Prim.u32_inc{}), d(Nt.Prim.u32_inc{}));
  \{Nt.Prim.u32_shl: P.mask.f(Nat.is_eq(idx, Nu.n17()), R, f(Nt.Prim.u32_shl{}), d(Nt.Prim.u32_shl{}));
  \{Nt.Prim.u32_shr: P.mask.f(Nat.is_eq(idx, Nu.n18()), R, f(Nt.Prim.u32_shr{}), d(Nt.Prim.u32_shr{}));
  \{Nt.Prim.u32_shln: P.mask.f(Nat.is_eq(idx, Nu.n19()), R, f(Nt.Prim.u32_shln{}), d(Nt.Prim.u32_shln{}));
  \{Nt.Prim.u32_shrn: P.mask.f(Nat.is_eq(idx, Nu.n20()), R, f(Nt.Prim.u32_shrn{}), d(Nt.Prim.u32_shrn{}));
  \{Nt.Prim.u32_to_nat: P.mask.f(Nat.is_eq(idx, Nu.n21()), R, f(Nt.Prim.u32_to_nat{}), d(Nt.Prim.u32_to_nat{}));
  \{Nt.Prim.u32_count: +c => P.mask.f(Nat.is_eq(idx, Nu.n22()), R, f(Nt.Prim.u32_count{c}), d(Nt.Prim.u32_count{c}));
  \{Nt.Prim.u32_from_nat: P.mask.f(Nat.is_eq(idx, Nu.n23()), R, f(Nt.Prim.u32_from_nat{}), d(Nt.Prim.u32_from_nat{}));
  \{Nt.Prim.u32_fit: +n => P.mask.f(Nat.is_eq(idx, Nu.n24()), R, f(Nt.Prim.u32_fit{n}), d(Nt.Prim.u32_fit{n}));
  \{Nt.Prim.word_u32: +n => P.mask.f(Nat.is_eq(idx, Nu.n25()), R, f(Nt.Prim.word_u32{n}), d(Nt.Prim.word_u32{n}));
  \{Nt.Prim.word_nat: +n => P.mask.f(Nat.is_eq(idx, Nu.n26()), R, f(Nt.Prim.word_nat{n}), d(Nt.Prim.word_nat{n}));
  \{Nt.Prim.u32_word: P.mask.f(Nat.is_eq(idx, Nu.n27()), R, f(Nt.Prim.u32_word{}), d(Nt.Prim.u32_word{}));
  \{Nt.Prim.word_tail: +n => P.mask.f(Nat.is_eq(idx, Nu.n28()), R, f(Nt.Prim.word_tail{n}), d(Nt.Prim.word_tail{n}));
  \{Nt.Prim.f32: +o => P.mask.f(Nat.is_eq(idx, Nu.n29()), R, f(Nt.Prim.f32{o}), d(Nt.Prim.f32{o})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Prim.HitF(idx: Nat, -R: Type, f: Nt.Prim -> R, G: Nt.Prim -> R -> Type) -> Type:
  match idx:
    case 0n: G(Nt.Prim.nat_add{}, P.applied(Nt.Prim, R, f, Nt.Prim.nat_add{}))
    case 1n: G(Nt.Prim.nat_sub{}, P.applied(Nt.Prim, R, f, Nt.Prim.nat_sub{}))
    case 2n: G(Nt.Prim.nat_mul{}, P.applied(Nt.Prim, R, f, Nt.Prim.nat_mul{}))
    case 3n: G(Nt.Prim.nat_double{}, P.applied(Nt.Prim, R, f, Nt.Prim.nat_double{}))
    case 4n: G(Nt.Prim.nat_pred{}, P.applied(Nt.Prim, R, f, Nt.Prim.nat_pred{}))
    case 5n: G(Nt.Prim.nat_div{}, P.applied(Nt.Prim, R, f, Nt.Prim.nat_div{}))
    case 6n: G(Nt.Prim.nat_mod{}, P.applied(Nt.Prim, R, f, Nt.Prim.nat_mod{}))
    case 7n: G(Nt.Prim.u32_add{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_add{}))
    case 8n: G(Nt.Prim.u32_sub{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_sub{}))
    case 9n: G(Nt.Prim.u32_mul{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_mul{}))
    case 10n: G(Nt.Prim.u32_div{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_div{}))
    case 11n: G(Nt.Prim.u32_mod{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_mod{}))
    case 12n: G(Nt.Prim.u32_and{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_and{}))
    case 13n: G(Nt.Prim.u32_or{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_or{}))
    case 14n: G(Nt.Prim.u32_xor{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_xor{}))
    case 15n: G(Nt.Prim.u32_not{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_not{}))
    case 16n: G(Nt.Prim.u32_inc{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_inc{}))
    case 17n: G(Nt.Prim.u32_shl{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_shl{}))
    case 18n: G(Nt.Prim.u32_shr{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_shr{}))
    case 19n: G(Nt.Prim.u32_shln{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_shln{}))
    case 20n: G(Nt.Prim.u32_shrn{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_shrn{}))
    case 21n: G(Nt.Prim.u32_to_nat{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_to_nat{}))
    case 22n: @+c: Nt.Count -> G(Nt.Prim.u32_count{c}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_count{c}))
    case 23n: G(Nt.Prim.u32_from_nat{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_from_nat{}))
    case 24n: @+n: Nat -> G(Nt.Prim.u32_fit{n}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_fit{n}))
    case 25n: @+n: Nat -> G(Nt.Prim.word_u32{n}, P.applied(Nt.Prim, R, f, Nt.Prim.word_u32{n}))
    case 26n: @+n: Nat -> G(Nt.Prim.word_nat{n}, P.applied(Nt.Prim, R, f, Nt.Prim.word_nat{n}))
    case 27n: G(Nt.Prim.u32_word{}, P.applied(Nt.Prim, R, f, Nt.Prim.u32_word{}))
    case 28n: @+n: Nat -> G(Nt.Prim.word_tail{n}, P.applied(Nt.Prim, R, f, Nt.Prim.word_tail{n}))
    case 29n: @+o: F.Flo -> G(Nt.Prim.f32{o}, P.applied(Nt.Prim, R, f, Nt.Prim.f32{o}))
    case _: Unit

def prim.at.f(+idx: Nat, -R: Type, p: Nt.Prim, -f: Nt.Prim -> R, -d: Nt.Prim -> R, -G: Nt.Prim -> R -> Type,
  hd: @+x: Nt.Prim -> G(x, d(x)),
  e: {prim.sees(R, prim.mask_f(idx, R, f, d)) == prim.sees(R, prim.def_f(R, d)) : Nt.Prim -> R -> Type},
  hit: Prim.HitF(idx, R, f, G)) -> G(p, f(p)):
  match p:
    case Nt.Prim.nat_add{}: P.at.f(idx, 0n, R, f(Nt.Prim.nat_add{}), d(Nt.Prim.nat_add{}), r => G(Nt.Prim.nat_add{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_add{}), P.point(Nt.Prim, R, Nt.Prim.nat_add{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.nat_add{}), {==}), hit, h => h)
    case Nt.Prim.nat_sub{}: P.at.f(idx, 1n, R, f(Nt.Prim.nat_sub{}), d(Nt.Prim.nat_sub{}), r => G(Nt.Prim.nat_sub{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_sub{}), P.point(Nt.Prim, R, Nt.Prim.nat_sub{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.nat_sub{}), {==}), hit, h => h)
    case Nt.Prim.nat_mul{}: P.at.f(idx, 2n, R, f(Nt.Prim.nat_mul{}), d(Nt.Prim.nat_mul{}), r => G(Nt.Prim.nat_mul{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_mul{}), P.point(Nt.Prim, R, Nt.Prim.nat_mul{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.nat_mul{}), {==}), hit, h => h)
    case Nt.Prim.nat_double{}: P.at.f(idx, 3n, R, f(Nt.Prim.nat_double{}), d(Nt.Prim.nat_double{}), r => G(Nt.Prim.nat_double{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_double{}), P.point(Nt.Prim, R, Nt.Prim.nat_double{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.nat_double{}), {==}), hit, h => h)
    case Nt.Prim.nat_pred{}: P.at.f(idx, 4n, R, f(Nt.Prim.nat_pred{}), d(Nt.Prim.nat_pred{}), r => G(Nt.Prim.nat_pred{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_pred{}), P.point(Nt.Prim, R, Nt.Prim.nat_pred{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.nat_pred{}), {==}), hit, h => h)
    case Nt.Prim.nat_div{}: P.at.f(idx, 5n, R, f(Nt.Prim.nat_div{}), d(Nt.Prim.nat_div{}), r => G(Nt.Prim.nat_div{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_div{}), P.point(Nt.Prim, R, Nt.Prim.nat_div{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.nat_div{}), {==}), hit, h => h)
    case Nt.Prim.nat_mod{}: P.at.f(idx, 6n, R, f(Nt.Prim.nat_mod{}), d(Nt.Prim.nat_mod{}), r => G(Nt.Prim.nat_mod{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_mod{}), P.point(Nt.Prim, R, Nt.Prim.nat_mod{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.nat_mod{}), {==}), hit, h => h)
    case Nt.Prim.u32_add{}: P.at.f(idx, 7n, R, f(Nt.Prim.u32_add{}), d(Nt.Prim.u32_add{}), r => G(Nt.Prim.u32_add{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_add{}), P.point(Nt.Prim, R, Nt.Prim.u32_add{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_add{}), {==}), hit, h => h)
    case Nt.Prim.u32_sub{}: P.at.f(idx, 8n, R, f(Nt.Prim.u32_sub{}), d(Nt.Prim.u32_sub{}), r => G(Nt.Prim.u32_sub{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_sub{}), P.point(Nt.Prim, R, Nt.Prim.u32_sub{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_sub{}), {==}), hit, h => h)
    case Nt.Prim.u32_mul{}: P.at.f(idx, 9n, R, f(Nt.Prim.u32_mul{}), d(Nt.Prim.u32_mul{}), r => G(Nt.Prim.u32_mul{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_mul{}), P.point(Nt.Prim, R, Nt.Prim.u32_mul{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_mul{}), {==}), hit, h => h)
    case Nt.Prim.u32_div{}: P.at.f(idx, 10n, R, f(Nt.Prim.u32_div{}), d(Nt.Prim.u32_div{}), r => G(Nt.Prim.u32_div{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_div{}), P.point(Nt.Prim, R, Nt.Prim.u32_div{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_div{}), {==}), hit, h => h)
    case Nt.Prim.u32_mod{}: P.at.f(idx, 11n, R, f(Nt.Prim.u32_mod{}), d(Nt.Prim.u32_mod{}), r => G(Nt.Prim.u32_mod{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_mod{}), P.point(Nt.Prim, R, Nt.Prim.u32_mod{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_mod{}), {==}), hit, h => h)
    case Nt.Prim.u32_and{}: P.at.f(idx, 12n, R, f(Nt.Prim.u32_and{}), d(Nt.Prim.u32_and{}), r => G(Nt.Prim.u32_and{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_and{}), P.point(Nt.Prim, R, Nt.Prim.u32_and{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_and{}), {==}), hit, h => h)
    case Nt.Prim.u32_or{}: P.at.f(idx, 13n, R, f(Nt.Prim.u32_or{}), d(Nt.Prim.u32_or{}), r => G(Nt.Prim.u32_or{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_or{}), P.point(Nt.Prim, R, Nt.Prim.u32_or{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_or{}), {==}), hit, h => h)
    case Nt.Prim.u32_xor{}: P.at.f(idx, 14n, R, f(Nt.Prim.u32_xor{}), d(Nt.Prim.u32_xor{}), r => G(Nt.Prim.u32_xor{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_xor{}), P.point(Nt.Prim, R, Nt.Prim.u32_xor{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_xor{}), {==}), hit, h => h)
    case Nt.Prim.u32_not{}: P.at.f(idx, 15n, R, f(Nt.Prim.u32_not{}), d(Nt.Prim.u32_not{}), r => G(Nt.Prim.u32_not{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_not{}), P.point(Nt.Prim, R, Nt.Prim.u32_not{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_not{}), {==}), hit, h => h)
    case Nt.Prim.u32_inc{}: P.at.f(idx, Nu.n16(), R, f(Nt.Prim.u32_inc{}), d(Nt.Prim.u32_inc{}), r => G(Nt.Prim.u32_inc{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_inc{}), P.point(Nt.Prim, R, Nt.Prim.u32_inc{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_inc{}), {==}), hit, h => h)
    case Nt.Prim.u32_shl{}: P.at.f(idx, Nu.n17(), R, f(Nt.Prim.u32_shl{}), d(Nt.Prim.u32_shl{}), r => G(Nt.Prim.u32_shl{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_shl{}), P.point(Nt.Prim, R, Nt.Prim.u32_shl{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_shl{}), {==}), hit, h => h)
    case Nt.Prim.u32_shr{}: P.at.f(idx, Nu.n18(), R, f(Nt.Prim.u32_shr{}), d(Nt.Prim.u32_shr{}), r => G(Nt.Prim.u32_shr{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_shr{}), P.point(Nt.Prim, R, Nt.Prim.u32_shr{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_shr{}), {==}), hit, h => h)
    case Nt.Prim.u32_shln{}: P.at.f(idx, Nu.n19(), R, f(Nt.Prim.u32_shln{}), d(Nt.Prim.u32_shln{}), r => G(Nt.Prim.u32_shln{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_shln{}), P.point(Nt.Prim, R, Nt.Prim.u32_shln{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_shln{}), {==}), hit, h => h)
    case Nt.Prim.u32_shrn{}: P.at.f(idx, Nu.n20(), R, f(Nt.Prim.u32_shrn{}), d(Nt.Prim.u32_shrn{}), r => G(Nt.Prim.u32_shrn{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_shrn{}), P.point(Nt.Prim, R, Nt.Prim.u32_shrn{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_shrn{}), {==}), hit, h => h)
    case Nt.Prim.u32_to_nat{}: P.at.f(idx, Nu.n21(), R, f(Nt.Prim.u32_to_nat{}), d(Nt.Prim.u32_to_nat{}), r => G(Nt.Prim.u32_to_nat{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_to_nat{}), P.point(Nt.Prim, R, Nt.Prim.u32_to_nat{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_to_nat{}), {==}), hit, h => h)
    case Nt.Prim.u32_count{+c}: P.at.f(idx, Nu.n22(), R, f(Nt.Prim.u32_count{c}), d(Nt.Prim.u32_count{c}), r => G(Nt.Prim.u32_count{c}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_count{c}), P.point(Nt.Prim, R, Nt.Prim.u32_count{c}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_count{c}), {==}), hit, h => h(c))
    case Nt.Prim.u32_from_nat{}: P.at.f(idx, Nu.n23(), R, f(Nt.Prim.u32_from_nat{}), d(Nt.Prim.u32_from_nat{}), r => G(Nt.Prim.u32_from_nat{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_from_nat{}), P.point(Nt.Prim, R, Nt.Prim.u32_from_nat{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_from_nat{}), {==}), hit, h => h)
    case Nt.Prim.u32_fit{+n}: P.at.f(idx, Nu.n24(), R, f(Nt.Prim.u32_fit{n}), d(Nt.Prim.u32_fit{n}), r => G(Nt.Prim.u32_fit{n}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_fit{n}), P.point(Nt.Prim, R, Nt.Prim.u32_fit{n}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_fit{n}), {==}), hit, h => h(n))
    case Nt.Prim.word_u32{+n}: P.at.f(idx, Nu.n25(), R, f(Nt.Prim.word_u32{n}), d(Nt.Prim.word_u32{n}), r => G(Nt.Prim.word_u32{n}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.word_u32{n}), P.point(Nt.Prim, R, Nt.Prim.word_u32{n}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.word_u32{n}), {==}), hit, h => h(n))
    case Nt.Prim.word_nat{+n}: P.at.f(idx, Nu.n26(), R, f(Nt.Prim.word_nat{n}), d(Nt.Prim.word_nat{n}), r => G(Nt.Prim.word_nat{n}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.word_nat{n}), P.point(Nt.Prim, R, Nt.Prim.word_nat{n}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.word_nat{n}), {==}), hit, h => h(n))
    case Nt.Prim.u32_word{}: P.at.f(idx, Nu.n27(), R, f(Nt.Prim.u32_word{}), d(Nt.Prim.u32_word{}), r => G(Nt.Prim.u32_word{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_word{}), P.point(Nt.Prim, R, Nt.Prim.u32_word{}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.u32_word{}), {==}), hit, h => h)
    case Nt.Prim.word_tail{+n}: P.at.f(idx, Nu.n28(), R, f(Nt.Prim.word_tail{n}), d(Nt.Prim.word_tail{n}), r => G(Nt.Prim.word_tail{n}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.word_tail{n}), P.point(Nt.Prim, R, Nt.Prim.word_tail{n}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.word_tail{n}), {==}), hit, h => h(n))
    case Nt.Prim.f32{+o}: P.at.f(idx, Nu.n29(), R, f(Nt.Prim.f32{o}), d(Nt.Prim.f32{o}), r => G(Nt.Prim.f32{o}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.f32{o}), P.point(Nt.Prim, R, Nt.Prim.f32{o}, prim.sees(R, prim.mask_f(idx, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Nt.Prim.f32{o}), {==}), hit, h => h(o))

def prim.at(+idx: Nat, p: Nt.Prim, -pr: Nt.Prim -> Bool, -G: Nt.Prim -> Type,
  +h: {pr(p) == True{} : Bool},
  e: {prim.sees(Bool, prim.mask_f(idx, Bool, pr, _ => False{})) == prim.sees(Bool, prim.def_f(Bool, _ => False{})) : Nt.Prim -> Bool -> Type},
  hit: Prim.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(p):
  prim.at.f(idx, Bool, p, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)
