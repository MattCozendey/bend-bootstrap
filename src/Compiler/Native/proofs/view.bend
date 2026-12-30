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

# =========================================================================
# 1. Nt.Cell (6 constructors)
# 0:ctor 1:pair 2:con 3:fun 4:exp 5:frame
# =========================================================================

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
    case 0n: @+k: List<&2, Word(8n)> -> @+n: Nat -> G(Nt.Cell.ctor{k, n}, f(Nt.Cell.ctor{k, n}))
    case 1n: @+q: Bk.Quan -> G(Nt.Cell.pair{q}, f(Nt.Cell.pair{q}))
    case 2n: G(Nt.Cell.con{}, f(Nt.Cell.con{}))
    case 3n: G(Nt.Cell.fun{}, f(Nt.Cell.fun{}))
    case 4n: G(Nt.Cell.exp{}, f(Nt.Cell.exp{}))
    case 5n: G(Nt.Cell.frame{}, f(Nt.Cell.frame{}))
    case _: Unit

def cell.at.f(+idx: Nat, -R: Type, t: Nt.Cell, -f: Nt.Cell -> R, -d: Nt.Cell -> R, -G: Nt.Cell -> R -> Type,
  hd: @+x: Nt.Cell -> G(x, d(x)),
  e: {cell.mask_f(idx, R, f, d) == cell.def_f(R, d) : Nt.Cell -> R},
  hit: Cell.HitF(idx, R, f, G)) -> G(t, f(t)):
  match t:
    case Nt.Cell.ctor{+k, +n}: P.at.f(idx, 0n, R, f(Nt.Cell.ctor{k, n}), d(Nt.Cell.ctor{k, n}), r => G(Nt.Cell.ctor{k, n}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.ctor{k, n}), Equal.cong(Nt.Cell -> R, R, g => g(Nt.Cell.ctor{k, n}), cell.mask_f(idx, R, f, d), cell.def_f(R, d), e), hit, h => h(k, n))
    case Nt.Cell.pair{+q}: P.at.f(idx, 1n, R, f(Nt.Cell.pair{q}), d(Nt.Cell.pair{q}), r => G(Nt.Cell.pair{q}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.pair{q}), Equal.cong(Nt.Cell -> R, R, g => g(Nt.Cell.pair{q}), cell.mask_f(idx, R, f, d), cell.def_f(R, d), e), hit, h => h(q))
    case Nt.Cell.con{}: P.at.f(idx, 2n, R, f(Nt.Cell.con{}), d(Nt.Cell.con{}), r => G(Nt.Cell.con{}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.con{}), Equal.cong(Nt.Cell -> R, R, g => g(Nt.Cell.con{}), cell.mask_f(idx, R, f, d), cell.def_f(R, d), e), hit, h => h)
    case Nt.Cell.fun{}: P.at.f(idx, 3n, R, f(Nt.Cell.fun{}), d(Nt.Cell.fun{}), r => G(Nt.Cell.fun{}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.fun{}), Equal.cong(Nt.Cell -> R, R, g => g(Nt.Cell.fun{}), cell.mask_f(idx, R, f, d), cell.def_f(R, d), e), hit, h => h)
    case Nt.Cell.exp{}: P.at.f(idx, 4n, R, f(Nt.Cell.exp{}), d(Nt.Cell.exp{}), r => G(Nt.Cell.exp{}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.exp{}), Equal.cong(Nt.Cell -> R, R, g => g(Nt.Cell.exp{}), cell.mask_f(idx, R, f, d), cell.def_f(R, d), e), hit, h => h)
    case Nt.Cell.frame{}: P.at.f(idx, 5n, R, f(Nt.Cell.frame{}), d(Nt.Cell.frame{}), r => G(Nt.Cell.frame{}, r), j => Cell.HitF(j, R, f, G), hd(Nt.Cell.frame{}), Equal.cong(Nt.Cell -> R, R, g => g(Nt.Cell.frame{}), cell.mask_f(idx, R, f, d), cell.def_f(R, d), e), hit, h => h)

def cell.at(+idx: Nat, t: Nt.Cell, -pr: Nt.Cell -> Bool, -G: Nt.Cell -> Type,
  +h: {pr(t) == True{} : Bool},
  e: {cell.mask_f(idx, Bool, pr, _ => False{}) == cell.def_f(Bool, _ => False{}) : Nt.Cell -> Bool},
  hit: Cell.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(t):
  cell.at.f(idx, Bool, t, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

type Cell.Unit is Data:
  Cell.Unit.con{}
  Cell.Unit.fun{}
  Cell.Unit.exp{}
  Cell.Unit.frame{}

def Cell.Unit.cell(u: Cell.Unit) -> Nt.Cell:
  match u:
    case Cell.Unit.con{}: Nt.Cell.con{}
    case Cell.Unit.fun{}: Nt.Cell.fun{}
    case Cell.Unit.exp{}: Nt.Cell.exp{}
    case Cell.Unit.frame{}: Nt.Cell.frame{}

def cell.shape_elim(-G: Nt.Cell -> Type, t: Nt.Cell,
  h_ctor: @+k: List<&2, Word(8n)> -> @+n: Nat -> G(Nt.Cell.ctor{k, n}),
  h_pair: @+q: Bk.Quan -> G(Nt.Cell.pair{q}),
  h_unit: @+u: Cell.Unit -> G(Cell.Unit.cell(u))) -> G(t):
  match t:
    case Nt.Cell.ctor{+k, +n}: h_ctor(k, n)
    case Nt.Cell.pair{+q}: h_pair(q)
    case Nt.Cell.con{}: h_unit(Cell.Unit.con{})
    case Nt.Cell.fun{}: h_unit(Cell.Unit.fun{})
    case Nt.Cell.exp{}: h_unit(Cell.Unit.exp{})
    case Nt.Cell.frame{}: h_unit(Cell.Unit.frame{})

# =========================================================================
# 2. Nt.Wd (21 constructors)
# 0:ptr 1:ctor 2:odd 3:lab 4:rfl 5:opq 6:nil 7:nat 8:word 9:u32
# 10:fun 11:exp 12:none 13:hdr 14:fwd 15:adr 16:num 17:arr 18:flat
# 19:slot 20:raw
# =========================================================================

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
  \{Nt.Wd.num: +n => P.mask.f(Nat.is_eq(idx, 16n), R, f(Nt.Wd.num{n}), d(Nt.Wd.num{n}));
  \{Nt.Wd.arr: +a => +s => +k => +u => P.mask.f(Nat.is_eq(idx, 17n), R, f(Nt.Wd.arr{a, s, k, u}), d(Nt.Wd.arr{a, s, k, u}));
  \{Nt.Wd.flat: +ws => +ps => P.mask.f(Nat.is_eq(idx, 18n), R, f(Nt.Wd.flat{ws, ps}), d(Nt.Wd.flat{ws, ps}));
  \{Nt.Wd.slot: +a => +n => P.mask.f(Nat.is_eq(idx, 19n), R, f(Nt.Wd.slot{a, n}), d(Nt.Wd.slot{a, n}));
  \{Nt.Wd.raw: +bs => P.mask.f(Nat.is_eq(idx, 20n), R, f(Nt.Wd.raw{bs}), d(Nt.Wd.raw{bs})); \{}}}}}}}}}}}}}}}}}}}}}}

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
  \{Nt.Wd.num: +n => P.mask.f(Bool.or(Nat.is_eq(i0, 16n), Nat.is_eq(i1, 16n)), R, f(Nt.Wd.num{n}), d(Nt.Wd.num{n}));
  \{Nt.Wd.arr: +a => +s => +k => +u => P.mask.f(Bool.or(Nat.is_eq(i0, 17n), Nat.is_eq(i1, 17n)), R, f(Nt.Wd.arr{a, s, k, u}), d(Nt.Wd.arr{a, s, k, u}));
  \{Nt.Wd.flat: +ws => +ps => P.mask.f(Bool.or(Nat.is_eq(i0, 18n), Nat.is_eq(i1, 18n)), R, f(Nt.Wd.flat{ws, ps}), d(Nt.Wd.flat{ws, ps}));
  \{Nt.Wd.slot: +a => +n => P.mask.f(Bool.or(Nat.is_eq(i0, 19n), Nat.is_eq(i1, 19n)), R, f(Nt.Wd.slot{a, n}), d(Nt.Wd.slot{a, n}));
  \{Nt.Wd.raw: +bs => P.mask.f(Bool.or(Nat.is_eq(i0, 20n), Nat.is_eq(i1, 20n)), R, f(Nt.Wd.raw{bs}), d(Nt.Wd.raw{bs})); \{}}}}}}}}}}}}}}}}}}}}}}

def Wd.HitF(idx: Nat, -R: Type, f: Nt.Wd -> R, G: Nt.Wd -> R -> Type) -> Type:
  match idx:
    case 0n: @+t: Nt.Cell -> @+b: Bool -> @+a: Nat -> @+u: Bool -> G(Nt.Wd.ptr{t, b, a, u}, f(Nt.Wd.ptr{t, b, a, u}))
    case 1n: @+k: List<&2, Word(8n)> -> G(Nt.Wd.ctor{k}, f(Nt.Wd.ctor{k}))
    case 2n: @+k: List<&2, Word(8n)> -> G(Nt.Wd.odd{k}, f(Nt.Wd.odd{k}))
    case 3n: @+k: List<&2, Word(8n)> -> G(Nt.Wd.lab{k}, f(Nt.Wd.lab{k}))
    case 4n: G(Nt.Wd.rfl{}, f(Nt.Wd.rfl{}))
    case 5n: G(Nt.Wd.opq{}, f(Nt.Wd.opq{}))
    case 6n: G(Nt.Wd.nil{}, f(Nt.Wd.nil{}))
    case 7n: @+n: Nat -> G(Nt.Wd.nat{n}, f(Nt.Wd.nat{n}))
    case 8n: @+n: Nat -> @+w: Word(n) -> G(Nt.Wd.word{n, w}, f(Nt.Wd.word{n, w}))
    case 9n: @+w: Word(32n) -> G(Nt.Wd.u32{w}, f(Nt.Wd.u32{w}))
    case 10n: @+fn: Nt.Fn -> G(Nt.Wd.fun{fn}, f(Nt.Wd.fun{fn}))
    case 11n: @+fn: Nt.Fn -> G(Nt.Wd.exp{fn}, f(Nt.Wd.exp{fn}))
    case 12n: G(Nt.Wd.none{}, f(Nt.Wd.none{}))
    case 13n: @+n: Nat -> @+fn: Nt.Fn -> G(Nt.Wd.hdr{n, fn}, f(Nt.Wd.hdr{n, fn}))
    case 14n: @+a: Nat -> G(Nt.Wd.fwd{a}, f(Nt.Wd.fwd{a}))
    case 15n: @+a: Nat -> G(Nt.Wd.adr{a}, f(Nt.Wd.adr{a}))
    case 16n: @+n: Nat -> G(Nt.Wd.num{n}, f(Nt.Wd.num{n}))
    case 17n: @+a: Nat -> @+s: Nat -> @+k: Nat -> @+u: Bool -> G(Nt.Wd.arr{a, s, k, u}, f(Nt.Wd.arr{a, s, k, u}))
    case 18n: @+ws: List<&2, Nt.Wd> -> @+ps: Nat -> G(Nt.Wd.flat{ws, ps}, f(Nt.Wd.flat{ws, ps}))
    case 19n: @+a: Nat -> @+n: Nat -> G(Nt.Wd.slot{a, n}, f(Nt.Wd.slot{a, n}))
    case 20n: @+bs: List<&2, Word(8n)> -> G(Nt.Wd.raw{bs}, f(Nt.Wd.raw{bs}))
    case _: Unit

def wd.at.f(+idx: Nat, -R: Type, w: Nt.Wd, -f: Nt.Wd -> R, -d: Nt.Wd -> R, -G: Nt.Wd -> R -> Type,
  hd: @+x: Nt.Wd -> G(x, d(x)),
  e: {wd.mask_f(idx, R, f, d) == wd.def_f(R, d) : Nt.Wd -> R},
  hit: Wd.HitF(idx, R, f, G)) -> G(w, f(w)):
  match w:
    case Nt.Wd.ptr{+t, +b, +a, +u}: P.at.f(idx, 0n, R, f(Nt.Wd.ptr{t, b, a, u}), d(Nt.Wd.ptr{t, b, a, u}), r => G(Nt.Wd.ptr{t, b, a, u}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.ptr{t, b, a, u}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.ptr{t, b, a, u}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(t, b, a, u))
    case Nt.Wd.ctor{+k}: P.at.f(idx, 1n, R, f(Nt.Wd.ctor{k}), d(Nt.Wd.ctor{k}), r => G(Nt.Wd.ctor{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.ctor{k}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.ctor{k}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(k))
    case Nt.Wd.odd{+k}: P.at.f(idx, 2n, R, f(Nt.Wd.odd{k}), d(Nt.Wd.odd{k}), r => G(Nt.Wd.odd{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.odd{k}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.odd{k}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(k))
    case Nt.Wd.lab{+k}: P.at.f(idx, 3n, R, f(Nt.Wd.lab{k}), d(Nt.Wd.lab{k}), r => G(Nt.Wd.lab{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.lab{k}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.lab{k}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(k))
    case Nt.Wd.rfl{}: P.at.f(idx, 4n, R, f(Nt.Wd.rfl{}), d(Nt.Wd.rfl{}), r => G(Nt.Wd.rfl{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.rfl{}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.rfl{}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h)
    case Nt.Wd.opq{}: P.at.f(idx, 5n, R, f(Nt.Wd.opq{}), d(Nt.Wd.opq{}), r => G(Nt.Wd.opq{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.opq{}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.opq{}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h)
    case Nt.Wd.nil{}: P.at.f(idx, 6n, R, f(Nt.Wd.nil{}), d(Nt.Wd.nil{}), r => G(Nt.Wd.nil{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.nil{}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.nil{}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h)
    case Nt.Wd.nat{+n}: P.at.f(idx, 7n, R, f(Nt.Wd.nat{n}), d(Nt.Wd.nat{n}), r => G(Nt.Wd.nat{n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.nat{n}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.nat{n}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(n))
    case Nt.Wd.word{+n, +w0}: P.at.f(idx, 8n, R, f(Nt.Wd.word{n, w0}), d(Nt.Wd.word{n, w0}), r => G(Nt.Wd.word{n, w0}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.word{n, w0}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.word{n, w0}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(n, w0))
    case Nt.Wd.u32{+w0}: P.at.f(idx, 9n, R, f(Nt.Wd.u32{w0}), d(Nt.Wd.u32{w0}), r => G(Nt.Wd.u32{w0}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.u32{w0}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.u32{w0}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(w0))
    case Nt.Wd.fun{+fn}: P.at.f(idx, 10n, R, f(Nt.Wd.fun{fn}), d(Nt.Wd.fun{fn}), r => G(Nt.Wd.fun{fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.fun{fn}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.fun{fn}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(fn))
    case Nt.Wd.exp{+fn}: P.at.f(idx, 11n, R, f(Nt.Wd.exp{fn}), d(Nt.Wd.exp{fn}), r => G(Nt.Wd.exp{fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.exp{fn}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.exp{fn}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(fn))
    case Nt.Wd.none{}: P.at.f(idx, 12n, R, f(Nt.Wd.none{}), d(Nt.Wd.none{}), r => G(Nt.Wd.none{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.none{}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.none{}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h)
    case Nt.Wd.hdr{+n, +fn}: P.at.f(idx, 13n, R, f(Nt.Wd.hdr{n, fn}), d(Nt.Wd.hdr{n, fn}), r => G(Nt.Wd.hdr{n, fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.hdr{n, fn}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.hdr{n, fn}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(n, fn))
    case Nt.Wd.fwd{+a}: P.at.f(idx, 14n, R, f(Nt.Wd.fwd{a}), d(Nt.Wd.fwd{a}), r => G(Nt.Wd.fwd{a}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.fwd{a}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.fwd{a}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(a))
    case Nt.Wd.adr{+a}: P.at.f(idx, 15n, R, f(Nt.Wd.adr{a}), d(Nt.Wd.adr{a}), r => G(Nt.Wd.adr{a}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.adr{a}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.adr{a}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(a))
    case Nt.Wd.num{+n}: P.at.f(idx, 16n, R, f(Nt.Wd.num{n}), d(Nt.Wd.num{n}), r => G(Nt.Wd.num{n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.num{n}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.num{n}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(n))
    case Nt.Wd.arr{+a, +s, +k, +u}: P.at.f(idx, 17n, R, f(Nt.Wd.arr{a, s, k, u}), d(Nt.Wd.arr{a, s, k, u}), r => G(Nt.Wd.arr{a, s, k, u}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.arr{a, s, k, u}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.arr{a, s, k, u}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(a, s, k, u))
    case Nt.Wd.flat{+ws, +ps}: P.at.f(idx, 18n, R, f(Nt.Wd.flat{ws, ps}), d(Nt.Wd.flat{ws, ps}), r => G(Nt.Wd.flat{ws, ps}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.flat{ws, ps}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.flat{ws, ps}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(ws, ps))
    case Nt.Wd.slot{+a, +n}: P.at.f(idx, 19n, R, f(Nt.Wd.slot{a, n}), d(Nt.Wd.slot{a, n}), r => G(Nt.Wd.slot{a, n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.slot{a, n}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.slot{a, n}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(a, n))
    case Nt.Wd.raw{+bs}: P.at.f(idx, 20n, R, f(Nt.Wd.raw{bs}), d(Nt.Wd.raw{bs}), r => G(Nt.Wd.raw{bs}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.raw{bs}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.raw{bs}), wd.mask_f(idx, R, f, d), wd.def_f(R, d), e), hit, h => h(bs))

def wd.at(+idx: Nat, w: Nt.Wd, -pr: Nt.Wd -> Bool, -G: Nt.Wd -> Type,
  +h: {pr(w) == True{} : Bool},
  e: {wd.mask_f(idx, Bool, pr, _ => False{}) == wd.def_f(Bool, _ => False{}) : Nt.Wd -> Bool},
  hit: Wd.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(w):
  wd.at.f(idx, Bool, w, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

def wd.at.f2(+i0: Nat, +i1: Nat, -R: Type, w: Nt.Wd, -f: Nt.Wd -> R, -d: Nt.Wd -> R, -G: Nt.Wd -> R -> Type,
  hd: @+x: Nt.Wd -> G(x, d(x)),
  e: {wd.mask_f2(i0, i1, R, f, d) == wd.def_f(R, d) : Nt.Wd -> R},
  h0: Wd.HitF(i0, R, f, G),
  h1: Wd.HitF(i1, R, f, G)) -> G(w, f(w)):
  match w:
    case Nt.Wd.ptr{+t, +b, +a, +u}: P.at.f2(i0, i1, 0n, R, f(Nt.Wd.ptr{t, b, a, u}), d(Nt.Wd.ptr{t, b, a, u}), r => G(Nt.Wd.ptr{t, b, a, u}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.ptr{t, b, a, u}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.ptr{t, b, a, u}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(t, b, a, u))
    case Nt.Wd.ctor{+k}: P.at.f2(i0, i1, 1n, R, f(Nt.Wd.ctor{k}), d(Nt.Wd.ctor{k}), r => G(Nt.Wd.ctor{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.ctor{k}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.ctor{k}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(k))
    case Nt.Wd.odd{+k}: P.at.f2(i0, i1, 2n, R, f(Nt.Wd.odd{k}), d(Nt.Wd.odd{k}), r => G(Nt.Wd.odd{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.odd{k}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.odd{k}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(k))
    case Nt.Wd.lab{+k}: P.at.f2(i0, i1, 3n, R, f(Nt.Wd.lab{k}), d(Nt.Wd.lab{k}), r => G(Nt.Wd.lab{k}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.lab{k}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.lab{k}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(k))
    case Nt.Wd.rfl{}: P.at.f2(i0, i1, 4n, R, f(Nt.Wd.rfl{}), d(Nt.Wd.rfl{}), r => G(Nt.Wd.rfl{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.rfl{}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.rfl{}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h)
    case Nt.Wd.opq{}: P.at.f2(i0, i1, 5n, R, f(Nt.Wd.opq{}), d(Nt.Wd.opq{}), r => G(Nt.Wd.opq{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.opq{}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.opq{}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h)
    case Nt.Wd.nil{}: P.at.f2(i0, i1, 6n, R, f(Nt.Wd.nil{}), d(Nt.Wd.nil{}), r => G(Nt.Wd.nil{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.nil{}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.nil{}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h)
    case Nt.Wd.nat{+n}: P.at.f2(i0, i1, 7n, R, f(Nt.Wd.nat{n}), d(Nt.Wd.nat{n}), r => G(Nt.Wd.nat{n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.nat{n}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.nat{n}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(n))
    case Nt.Wd.word{+n, +w0}: P.at.f2(i0, i1, 8n, R, f(Nt.Wd.word{n, w0}), d(Nt.Wd.word{n, w0}), r => G(Nt.Wd.word{n, w0}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.word{n, w0}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.word{n, w0}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(n, w0))
    case Nt.Wd.u32{+w0}: P.at.f2(i0, i1, 9n, R, f(Nt.Wd.u32{w0}), d(Nt.Wd.u32{w0}), r => G(Nt.Wd.u32{w0}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.u32{w0}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.u32{w0}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(w0))
    case Nt.Wd.fun{+fn}: P.at.f2(i0, i1, 10n, R, f(Nt.Wd.fun{fn}), d(Nt.Wd.fun{fn}), r => G(Nt.Wd.fun{fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.fun{fn}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.fun{fn}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(fn))
    case Nt.Wd.exp{+fn}: P.at.f2(i0, i1, 11n, R, f(Nt.Wd.exp{fn}), d(Nt.Wd.exp{fn}), r => G(Nt.Wd.exp{fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.exp{fn}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.exp{fn}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(fn))
    case Nt.Wd.none{}: P.at.f2(i0, i1, 12n, R, f(Nt.Wd.none{}), d(Nt.Wd.none{}), r => G(Nt.Wd.none{}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.none{}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.none{}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h)
    case Nt.Wd.hdr{+n, +fn}: P.at.f2(i0, i1, 13n, R, f(Nt.Wd.hdr{n, fn}), d(Nt.Wd.hdr{n, fn}), r => G(Nt.Wd.hdr{n, fn}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.hdr{n, fn}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.hdr{n, fn}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(n, fn))
    case Nt.Wd.fwd{+a}: P.at.f2(i0, i1, 14n, R, f(Nt.Wd.fwd{a}), d(Nt.Wd.fwd{a}), r => G(Nt.Wd.fwd{a}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.fwd{a}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.fwd{a}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(a))
    case Nt.Wd.adr{+a}: P.at.f2(i0, i1, 15n, R, f(Nt.Wd.adr{a}), d(Nt.Wd.adr{a}), r => G(Nt.Wd.adr{a}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.adr{a}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.adr{a}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(a))
    case Nt.Wd.num{+n}: P.at.f2(i0, i1, 16n, R, f(Nt.Wd.num{n}), d(Nt.Wd.num{n}), r => G(Nt.Wd.num{n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.num{n}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.num{n}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(n))
    case Nt.Wd.arr{+a, +s, +k, +u}: P.at.f2(i0, i1, 17n, R, f(Nt.Wd.arr{a, s, k, u}), d(Nt.Wd.arr{a, s, k, u}), r => G(Nt.Wd.arr{a, s, k, u}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.arr{a, s, k, u}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.arr{a, s, k, u}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(a, s, k, u))
    case Nt.Wd.flat{+ws, +ps}: P.at.f2(i0, i1, 18n, R, f(Nt.Wd.flat{ws, ps}), d(Nt.Wd.flat{ws, ps}), r => G(Nt.Wd.flat{ws, ps}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.flat{ws, ps}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.flat{ws, ps}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(ws, ps))
    case Nt.Wd.slot{+a, +n}: P.at.f2(i0, i1, 19n, R, f(Nt.Wd.slot{a, n}), d(Nt.Wd.slot{a, n}), r => G(Nt.Wd.slot{a, n}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.slot{a, n}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.slot{a, n}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(a, n))
    case Nt.Wd.raw{+bs}: P.at.f2(i0, i1, 20n, R, f(Nt.Wd.raw{bs}), d(Nt.Wd.raw{bs}), r => G(Nt.Wd.raw{bs}, r), j => Wd.HitF(j, R, f, G), hd(Nt.Wd.raw{bs}), Equal.cong(Nt.Wd -> R, R, g => g(Nt.Wd.raw{bs}), wd.mask_f2(i0, i1, R, f, d), wd.def_f(R, d), e), h0, h1, h => h(bs))

def wd.at2(+i0: Nat, +i1: Nat, w: Nt.Wd, -pr: Nt.Wd -> Bool, -G: Nt.Wd -> Type,
  +h: {pr(w) == True{} : Bool},
  e: {wd.mask_f2(i0, i1, Bool, pr, _ => False{}) == wd.def_f(Bool, _ => False{}) : Nt.Wd -> Bool},
  h0: Wd.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Wd.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(w):
  wd.at.f2(i0, i1, Bool, w, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

# Structural category views on Nt.Wd
type Wd.Owned is Data:
  Wd.Owned.ptr{t: Nt.Cell, d: Bool, a: Nat, u: Bool}
  Wd.Owned.arr{a: Nat, s: Nat, k: Nat, u: Bool}

def Wd.Owned.wd(x: Wd.Owned) -> Nt.Wd:
  match x:
    case Wd.Owned.ptr{t, d, a, u}: Nt.Wd.ptr{t, d, a, u}
    case Wd.Owned.arr{a, s, k, u}: Nt.Wd.arr{a, s, k, u}

type Wd.Named is Data:
  Wd.Named.ctor{k: List<&2, Word(8n)>}
  Wd.Named.odd{k: List<&2, Word(8n)>}
  Wd.Named.lab{k: List<&2, Word(8n)>}

def Wd.Named.wd(x: Wd.Named) -> Nt.Wd:
  match x:
    case Wd.Named.ctor{k}: Nt.Wd.ctor{k}
    case Wd.Named.odd{k}: Nt.Wd.odd{k}
    case Wd.Named.lab{k}: Nt.Wd.lab{k}

type Wd.Atom is Data:
  Wd.Atom.rfl{}
  Wd.Atom.opq{}
  Wd.Atom.nil{}
  Wd.Atom.none{}

def Wd.Atom.wd(x: Wd.Atom) -> Nt.Wd:
  match x:
    case Wd.Atom.rfl{}: Nt.Wd.rfl{}
    case Wd.Atom.opq{}: Nt.Wd.opq{}
    case Wd.Atom.nil{}: Nt.Wd.nil{}
    case Wd.Atom.none{}: Nt.Wd.none{}

type Wd.Code is Data:
  Wd.Code.fun{f: Nt.Fn}
  Wd.Code.exp{f: Nt.Fn}
  Wd.Code.hdr{n: Nat, f: Nt.Fn}

def Wd.Code.wd(x: Wd.Code) -> Nt.Wd:
  match x:
    case Wd.Code.fun{f}: Nt.Wd.fun{f}
    case Wd.Code.exp{f}: Nt.Wd.exp{f}
    case Wd.Code.hdr{n, f}: Nt.Wd.hdr{n, f}

type Wd.Meta is Data:
  Wd.Meta.fwd{a: Nat}
  Wd.Meta.adr{a: Nat}
  Wd.Meta.num{n: Nat}
  Wd.Meta.flat{ws: List<&2, Nt.Wd>, pages: Nat}
  Wd.Meta.slot{a: Nat, n: Nat}
  Wd.Meta.raw{bs: List<&2, Word(8n)>}

def Wd.Meta.wd(x: Wd.Meta) -> Nt.Wd:
  match x:
    case Wd.Meta.fwd{a}: Nt.Wd.fwd{a}
    case Wd.Meta.adr{a}: Nt.Wd.adr{a}
    case Wd.Meta.num{n}: Nt.Wd.num{n}
    case Wd.Meta.flat{ws, ps}: Nt.Wd.flat{ws, ps}
    case Wd.Meta.slot{a, n}: Nt.Wd.slot{a, n}
    case Wd.Meta.raw{bs}: Nt.Wd.raw{bs}

def Wd.Num.wd(x: Nt.Number) -> Nt.Wd:
  match x:
    case Nt.Number.nat{n}: Nt.Wd.nat{n}
    case Nt.Number.u32{U32{w}}: Nt.Wd.u32{w}
    case Nt.Number.word{n, w}: Nt.Wd.word{n, w}

def wd.shape_elim(-G: Nt.Wd -> Type, w: Nt.Wd,
  h_own: @+x: Wd.Owned -> G(Wd.Owned.wd(x)),
  h_nam: @+x: Wd.Named -> G(Wd.Named.wd(x)),
  h_atm: @+x: Wd.Atom -> G(Wd.Atom.wd(x)),
  h_num: @+x: Nt.Number -> G(Wd.Num.wd(x)),
  h_cod: @+x: Wd.Code -> G(Wd.Code.wd(x)),
  h_met: @+x: Wd.Meta -> G(Wd.Meta.wd(x))) -> G(w):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}: h_own(Wd.Owned.ptr{t, d, a, u})
    case Nt.Wd.arr{+a, +s, +k, +u}: h_own(Wd.Owned.arr{a, s, k, u})
    case Nt.Wd.ctor{+k}: h_nam(Wd.Named.ctor{k})
    case Nt.Wd.odd{+k}: h_nam(Wd.Named.odd{k})
    case Nt.Wd.lab{+k}: h_nam(Wd.Named.lab{k})
    case Nt.Wd.rfl{}: h_atm(Wd.Atom.rfl{})
    case Nt.Wd.opq{}: h_atm(Wd.Atom.opq{})
    case Nt.Wd.nil{}: h_atm(Wd.Atom.nil{})
    case Nt.Wd.none{}: h_atm(Wd.Atom.none{})
    case Nt.Wd.nat{+n}: h_num(Nt.Number.nat{n})
    case Nt.Wd.u32{+w0}: h_num(Nt.Number.u32{U32{w0}})
    case Nt.Wd.word{+n, +w0}: h_num(Nt.Number.word{n, w0})
    case Nt.Wd.fun{+fn}: h_cod(Wd.Code.fun{fn})
    case Nt.Wd.exp{+fn}: h_cod(Wd.Code.exp{fn})
    case Nt.Wd.hdr{+n, +fn}: h_cod(Wd.Code.hdr{n, fn})
    case Nt.Wd.fwd{+a}: h_met(Wd.Meta.fwd{a})
    case Nt.Wd.adr{+a}: h_met(Wd.Meta.adr{a})
    case Nt.Wd.num{+n}: h_met(Wd.Meta.num{n})
    case Nt.Wd.flat{+ws, +ps}: h_met(Wd.Meta.flat{ws, ps})
    case Nt.Wd.slot{+a, +n}: h_met(Wd.Meta.slot{a, n})
    case Nt.Wd.raw{+bs}: h_met(Wd.Meta.raw{bs})

# Eliminator for Nt.Wd.is_data(w) == True{} (8 data ctors; 13 others discharged)
def wd.data_elim(-G: Nt.Wd -> Type, w: Nt.Wd, h: {Nt.Wd.is_data(w) == True{} : Bool},
  h_ptr: @+t: Nt.Cell -> @+a: Nat -> @+u: Bool -> G(Nt.Wd.ptr{t, True{}, a, u}),
  h_ctor: @+k: List<&2, Word(8n)> -> G(Nt.Wd.ctor{k}),
  h_lab: @+k: List<&2, Word(8n)> -> G(Nt.Wd.lab{k}),
  h_rfl: G(Nt.Wd.rfl{}),
  h_num: @+x: Nt.Number -> G(Wd.Num.wd(x)),
  h_arr: @+a: Nat -> @+s: Nat -> @+k: Nat -> @+u: Bool -> G(Nt.Wd.arr{a, s, k, u})) -> G(w):
  match w h:
    case Nt.Wd.ptr{+t, True{}, +a, +u} _: h_ptr(t, a, u)
    case Nt.Wd.ptr{t, False{}, a, u} h0: K.ff(G(Nt.Wd.ptr{t, False{}, a, u}), h0)
    case Nt.Wd.ctor{+k} _: h_ctor(k)
    case Nt.Wd.lab{+k} _: h_lab(k)
    case Nt.Wd.rfl{} _: h_rfl
    case Nt.Wd.nat{+n} _: h_num(Nt.Number.nat{n})
    case Nt.Wd.u32{+w0} _: h_num(Nt.Number.u32{U32{w0}})
    case Nt.Wd.word{+n, +w0} _: h_num(Nt.Number.word{n, w0})
    case Nt.Wd.arr{+a, +s, +k, +u} _: h_arr(a, s, k, u)
    case Nt.Wd.odd{k} h0: K.ff(G(Nt.Wd.odd{k}), h0)
    case Nt.Wd.opq{} h0: K.ff(G(Nt.Wd.opq{}), h0)
    case Nt.Wd.nil{} h0: K.ff(G(Nt.Wd.nil{}), h0)
    case Nt.Wd.fun{fn} h0: K.ff(G(Nt.Wd.fun{fn}), h0)
    case Nt.Wd.exp{fn} h0: K.ff(G(Nt.Wd.exp{fn}), h0)
    case Nt.Wd.none{} h0: K.ff(G(Nt.Wd.none{}), h0)
    case Nt.Wd.hdr{n, fn} h0: K.ff(G(Nt.Wd.hdr{n, fn}), h0)
    case Nt.Wd.fwd{a} h0: K.ff(G(Nt.Wd.fwd{a}), h0)
    case Nt.Wd.adr{a} h0: K.ff(G(Nt.Wd.adr{a}), h0)
    case Nt.Wd.num{n} h0: K.ff(G(Nt.Wd.num{n}), h0)
    case Nt.Wd.flat{ws, ps} h0: K.ff(G(Nt.Wd.flat{ws, ps}), h0)
    case Nt.Wd.slot{a, n} h0: K.ff(G(Nt.Wd.slot{a, n}), h0)
    case Nt.Wd.raw{bs} h0: K.ff(G(Nt.Wd.raw{bs}), h0)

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
    case 0n: @+i: Nat -> G(Nt.Exp.loc{i}, f(Nt.Exp.loc{i}))
    case 1n: @+w: Nt.Wd -> G(Nt.Exp.imm{w}, f(Nt.Exp.imm{w}))
    case 2n: @+i: Nat -> G(Nt.Exp.reg{i}, f(Nt.Exp.reg{i}))
    case 3n: @+e: Nt.Exp -> @+i: Nat -> G(Nt.Exp.load{e, i}, f(Nt.Exp.load{e, i}))
    case 4n: @+k: List<&2, Word(8n)> -> @+e: Nt.Exp -> @+i: Nat -> G(Nt.Exp.field{k, e, i}, f(Nt.Exp.field{k, e, i}))
    case 5n: @+e: Nt.Exp -> @+x: Nt.Exp -> G(Nt.Exp.byte{e, x}, f(Nt.Exp.byte{e, x}))
    case 6n: @+o: Nt.Op -> @+x: Nt.Exp -> @+y: Nt.Exp -> G(Nt.Exp.op{o, x, y}, f(Nt.Exp.op{o, x, y}))
    case 7n: @+o: Nt.Test -> @+x: Nt.Exp -> @+y: Nt.Exp -> @+a: Nt.Exp -> @+b: Nt.Exp -> G(Nt.Exp.if{o, x, y, a, b}, f(Nt.Exp.if{o, x, y, a, b}))
    case _: Unit

def exp.at.f(+idx: Nat, -R: Type, ex: Nt.Exp, -f: Nt.Exp -> R, -d: Nt.Exp -> R, -G: Nt.Exp -> R -> Type,
  hd: @+x: Nt.Exp -> G(x, d(x)),
  e: {exp.mask_f(idx, R, f, d) == exp.def_f(R, d) : Nt.Exp -> R},
  hit: Exp.HitF(idx, R, f, G)) -> G(ex, f(ex)):
  match ex:
    case Nt.Exp.loc{+i}: P.at.f(idx, 0n, R, f(Nt.Exp.loc{i}), d(Nt.Exp.loc{i}), r => G(Nt.Exp.loc{i}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.loc{i}), Equal.cong(Nt.Exp -> R, R, g => g(Nt.Exp.loc{i}), exp.mask_f(idx, R, f, d), exp.def_f(R, d), e), hit, h => h(i))
    case Nt.Exp.imm{+w}: P.at.f(idx, 1n, R, f(Nt.Exp.imm{w}), d(Nt.Exp.imm{w}), r => G(Nt.Exp.imm{w}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.imm{w}), Equal.cong(Nt.Exp -> R, R, g => g(Nt.Exp.imm{w}), exp.mask_f(idx, R, f, d), exp.def_f(R, d), e), hit, h => h(w))
    case Nt.Exp.reg{+i}: P.at.f(idx, 2n, R, f(Nt.Exp.reg{i}), d(Nt.Exp.reg{i}), r => G(Nt.Exp.reg{i}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.reg{i}), Equal.cong(Nt.Exp -> R, R, g => g(Nt.Exp.reg{i}), exp.mask_f(idx, R, f, d), exp.def_f(R, d), e), hit, h => h(i))
    case Nt.Exp.load{+e0, +i}: P.at.f(idx, 3n, R, f(Nt.Exp.load{e0, i}), d(Nt.Exp.load{e0, i}), r => G(Nt.Exp.load{e0, i}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.load{e0, i}), Equal.cong(Nt.Exp -> R, R, g => g(Nt.Exp.load{e0, i}), exp.mask_f(idx, R, f, d), exp.def_f(R, d), e), hit, h => h(e0, i))
    case Nt.Exp.field{+k, +e0, +i}: P.at.f(idx, 4n, R, f(Nt.Exp.field{k, e0, i}), d(Nt.Exp.field{k, e0, i}), r => G(Nt.Exp.field{k, e0, i}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.field{k, e0, i}), Equal.cong(Nt.Exp -> R, R, g => g(Nt.Exp.field{k, e0, i}), exp.mask_f(idx, R, f, d), exp.def_f(R, d), e), hit, h => h(k, e0, i))
    case Nt.Exp.byte{+e0, +x}: P.at.f(idx, 5n, R, f(Nt.Exp.byte{e0, x}), d(Nt.Exp.byte{e0, x}), r => G(Nt.Exp.byte{e0, x}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.byte{e0, x}), Equal.cong(Nt.Exp -> R, R, g => g(Nt.Exp.byte{e0, x}), exp.mask_f(idx, R, f, d), exp.def_f(R, d), e), hit, h => h(e0, x))
    case Nt.Exp.op{+o, +x, +y}: P.at.f(idx, 6n, R, f(Nt.Exp.op{o, x, y}), d(Nt.Exp.op{o, x, y}), r => G(Nt.Exp.op{o, x, y}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.op{o, x, y}), Equal.cong(Nt.Exp -> R, R, g => g(Nt.Exp.op{o, x, y}), exp.mask_f(idx, R, f, d), exp.def_f(R, d), e), hit, h => h(o, x, y))
    case Nt.Exp.if{+o, +x, +y, +a, +b}: P.at.f(idx, 7n, R, f(Nt.Exp.if{o, x, y, a, b}), d(Nt.Exp.if{o, x, y, a, b}), r => G(Nt.Exp.if{o, x, y, a, b}, r), j => Exp.HitF(j, R, f, G), hd(Nt.Exp.if{o, x, y, a, b}), Equal.cong(Nt.Exp -> R, R, g => g(Nt.Exp.if{o, x, y, a, b}), exp.mask_f(idx, R, f, d), exp.def_f(R, d), e), hit, h => h(o, x, y, a, b))

def exp.at(+idx: Nat, ex: Nt.Exp, -pr: Nt.Exp -> Bool, -G: Nt.Exp -> Type,
  +h: {pr(ex) == True{} : Bool},
  e: {exp.mask_f(idx, Bool, pr, _ => False{}) == exp.def_f(Bool, _ => False{}) : Nt.Exp -> Bool},
  hit: Exp.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(ex):
  exp.at.f(idx, Bool, ex, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

# Child-shape view and structural induction on Nt.Exp
type Exp.Leaf is Data:
  Exp.Leaf.loc{i: Nat}
  Exp.Leaf.imm{w: Nt.Wd}
  Exp.Leaf.reg{i: Nat}

def Exp.Leaf.exp(k: Exp.Leaf) -> Nt.Exp:
  match k:
    case Exp.Leaf.loc{i}: Nt.Exp.loc{i}
    case Exp.Leaf.imm{w}: Nt.Exp.imm{w}
    case Exp.Leaf.reg{i}: Nt.Exp.reg{i}

type Exp.U1 is Data:
  Exp.U1.load{i: Nat}
  Exp.U1.field{k: List<&2, Word(8n)>, i: Nat}

def Exp.U1.exp(k: Exp.U1, e: Nt.Exp) -> Nt.Exp:
  match k:
    case Exp.U1.load{i}: Nt.Exp.load{e, i}
    case Exp.U1.field{nm, i}: Nt.Exp.field{nm, e, i}

type Exp.U2 is Data:
  Exp.U2.byte{}
  Exp.U2.op{o: Nt.Op}

def Exp.U2.exp(k: Exp.U2, x: Nt.Exp, y: Nt.Exp) -> Nt.Exp:
  match k:
    case Exp.U2.byte{}: Nt.Exp.byte{x, y}
    case Exp.U2.op{o}: Nt.Exp.op{o, x, y}

def exp.shape_ind(~G: Nt.Exp -> Type,
  ~h0: @+k: Exp.Leaf -> G(Exp.Leaf.exp(k)),
  ~h1: @+k: Exp.U1 -> @+e: Nt.Exp -> G(e) -> G(Exp.U1.exp(k, e)),
  ~h2: @+k: Exp.U2 -> @+x: Nt.Exp -> @+y: Nt.Exp -> G(x) -> G(y) -> G(Exp.U2.exp(k, x, y)),
  ~h4: @+o: Nt.Test -> @+x: Nt.Exp -> @+y: Nt.Exp -> @+a: Nt.Exp -> @+b: Nt.Exp -> G(x) -> G(y) -> G(a) -> G(b) -> G(Nt.Exp.if{o, x, y, a, b}),
  ex: Nt.Exp) -> G(ex):
  match ex:
    case Nt.Exp.loc{+i}: h0(Exp.Leaf.loc{i})
    case Nt.Exp.imm{+w}: h0(Exp.Leaf.imm{w})
    case Nt.Exp.reg{+i}: h0(Exp.Leaf.reg{i})
    case Nt.Exp.load{+e, +i}: h1(Exp.U1.load{i}, e, exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, e))
    case Nt.Exp.field{+k, +e, +i}: h1(Exp.U1.field{k, i}, e, exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, e))
    case Nt.Exp.byte{+x, +y}: h2(Exp.U2.byte{}, x, y, exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, x), exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, y))
    case Nt.Exp.op{+o, +x, +y}: h2(Exp.U2.op{o}, x, y, exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, x), exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, y))
    case Nt.Exp.if{+o, +x, +y, +a, +b}: h4(o, x, y, a, b, exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, x), exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, y), exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, a), exp.shape_ind(~G, ~h0, ~h1, ~h2, ~h4, b))

# =========================================================================
# 4. Nt.Ins (16 constructors)
# 0:let 1:if 2:cell 3:call 4:fix 5:store 6:set 7:put
# 8:grow 9:flat_get 10:flat_set 11:flat_grow 12:jump 13:goto 14:ret 15:trap
# =========================================================================

def ins.def_f(-R: Type, d: Nt.Ins -> R) -> Nt.Ins -> R:
  \{Nt.Ins.let: e => c => d(Nt.Ins.let{e, c});
  \{Nt.Ins.if: o => x => y => h => m => d(Nt.Ins.if{o, x, y, h, m});
  \{Nt.Ins.cell: t => es => c => d(Nt.Ins.cell{t, es, c});
  \{Nt.Ins.call: u => es => c => d(Nt.Ins.call{u, es, c});
  \{Nt.Ins.fix: o => x => y => a => u => es => c => d(Nt.Ins.fix{o, x, y, a, u, es, c});
  \{Nt.Ins.store: a => i => e => c => d(Nt.Ins.store{a, i, e, c});
  \{Nt.Ins.set: i => e => c => d(Nt.Ins.set{i, e, c});
  \{Nt.Ins.put: a => x => e => c => d(Nt.Ins.put{a, x, e, c});
  \{Nt.Ins.grow: e => c => d(Nt.Ins.grow{e, c});
  \{Nt.Ins.flat_get: e => c => d(Nt.Ins.flat_get{e, c});
  \{Nt.Ins.flat_set: a => e => c => d(Nt.Ins.flat_set{a, e, c});
  \{Nt.Ins.flat_grow: e => c => d(Nt.Ins.flat_grow{e, c});
  \{Nt.Ins.jump: fn => es => d(Nt.Ins.jump{fn, es});
  \{Nt.Ins.goto: i => es => d(Nt.Ins.goto{i, es});
  \{Nt.Ins.ret: e => d(Nt.Ins.ret{e});
  \{Nt.Ins.trap: d(Nt.Ins.trap{}); \{}}}}}}}}}}}}}}}}}

def ins.mask_f(+idx: Nat, -R: Type, f: Nt.Ins -> R, d: Nt.Ins -> R) -> Nt.Ins -> R:
  \{Nt.Ins.let: +e => +c => P.mask.f(Nat.is_eq(idx, 0n), R, f(Nt.Ins.let{e, c}), d(Nt.Ins.let{e, c}));
  \{Nt.Ins.if: +o => +x => +y => +h => +m => P.mask.f(Nat.is_eq(idx, 1n), R, f(Nt.Ins.if{o, x, y, h, m}), d(Nt.Ins.if{o, x, y, h, m}));
  \{Nt.Ins.cell: +t => +es => +c => P.mask.f(Nat.is_eq(idx, 2n), R, f(Nt.Ins.cell{t, es, c}), d(Nt.Ins.cell{t, es, c}));
  \{Nt.Ins.call: +u => +es => +c => P.mask.f(Nat.is_eq(idx, 3n), R, f(Nt.Ins.call{u, es, c}), d(Nt.Ins.call{u, es, c}));
  \{Nt.Ins.fix: +o => +x => +y => +a => +u => +es => +c => P.mask.f(Nat.is_eq(idx, 4n), R, f(Nt.Ins.fix{o, x, y, a, u, es, c}), d(Nt.Ins.fix{o, x, y, a, u, es, c}));
  \{Nt.Ins.store: +a => +i => +e => +c => P.mask.f(Nat.is_eq(idx, 5n), R, f(Nt.Ins.store{a, i, e, c}), d(Nt.Ins.store{a, i, e, c}));
  \{Nt.Ins.set: +i => +e => +c => P.mask.f(Nat.is_eq(idx, 6n), R, f(Nt.Ins.set{i, e, c}), d(Nt.Ins.set{i, e, c}));
  \{Nt.Ins.put: +a => +x => +e => +c => P.mask.f(Nat.is_eq(idx, 7n), R, f(Nt.Ins.put{a, x, e, c}), d(Nt.Ins.put{a, x, e, c}));
  \{Nt.Ins.grow: +e => +c => P.mask.f(Nat.is_eq(idx, 8n), R, f(Nt.Ins.grow{e, c}), d(Nt.Ins.grow{e, c}));
  \{Nt.Ins.flat_get: +e => +c => P.mask.f(Nat.is_eq(idx, 9n), R, f(Nt.Ins.flat_get{e, c}), d(Nt.Ins.flat_get{e, c}));
  \{Nt.Ins.flat_set: +a => +e => +c => P.mask.f(Nat.is_eq(idx, 10n), R, f(Nt.Ins.flat_set{a, e, c}), d(Nt.Ins.flat_set{a, e, c}));
  \{Nt.Ins.flat_grow: +e => +c => P.mask.f(Nat.is_eq(idx, 11n), R, f(Nt.Ins.flat_grow{e, c}), d(Nt.Ins.flat_grow{e, c}));
  \{Nt.Ins.jump: +fn => +es => P.mask.f(Nat.is_eq(idx, 12n), R, f(Nt.Ins.jump{fn, es}), d(Nt.Ins.jump{fn, es}));
  \{Nt.Ins.goto: +i => +es => P.mask.f(Nat.is_eq(idx, 13n), R, f(Nt.Ins.goto{i, es}), d(Nt.Ins.goto{i, es}));
  \{Nt.Ins.ret: +e => P.mask.f(Nat.is_eq(idx, 14n), R, f(Nt.Ins.ret{e}), d(Nt.Ins.ret{e}));
  \{Nt.Ins.trap: P.mask.f(Nat.is_eq(idx, 15n), R, f(Nt.Ins.trap{}), d(Nt.Ins.trap{})); \{}}}}}}}}}}}}}}}}}

def Ins.HitF(idx: Nat, -R: Type, f: Nt.Ins -> R, G: Nt.Ins -> R -> Type) -> Type:
  match idx:
    case 0n: @+e: Nt.Exp -> @+c: Nt.Ins -> G(Nt.Ins.let{e, c}, f(Nt.Ins.let{e, c}))
    case 1n: @+o: Nt.Test -> @+x: Nt.Exp -> @+y: Nt.Exp -> @+h: Nt.Ins -> @+m: Nt.Ins -> G(Nt.Ins.if{o, x, y, h, m}, f(Nt.Ins.if{o, x, y, h, m}))
    case 2n: @+t: Nt.Cell -> @+es: List<&2, Nt.Exp> -> @+c: Nt.Ins -> G(Nt.Ins.cell{t, es, c}, f(Nt.Ins.cell{t, es, c}))
    case 3n: @+u: Nat -> @+es: List<&2, Nt.Exp> -> @+c: Nt.Ins -> G(Nt.Ins.call{u, es, c}, f(Nt.Ins.call{u, es, c}))
    case 4n: @+o: Nt.Test -> @+x: Nt.Exp -> @+y: Nt.Exp -> @+a: Nt.Exp -> @+u: Nat -> @+es: List<&2, Nt.Exp> -> @+c: Nt.Ins -> G(Nt.Ins.fix{o, x, y, a, u, es, c}, f(Nt.Ins.fix{o, x, y, a, u, es, c}))
    case 5n: @+a: Nt.Exp -> @+i: Nat -> @+e: Nt.Exp -> @+c: Nt.Ins -> G(Nt.Ins.store{a, i, e, c}, f(Nt.Ins.store{a, i, e, c}))
    case 6n: @+i: Nat -> @+e: Nt.Exp -> @+c: Nt.Ins -> G(Nt.Ins.set{i, e, c}, f(Nt.Ins.set{i, e, c}))
    case 7n: @+a: Nt.Exp -> @+x: Nt.Exp -> @+e: Nt.Exp -> @+c: Nt.Ins -> G(Nt.Ins.put{a, x, e, c}, f(Nt.Ins.put{a, x, e, c}))
    case 8n: @+e: Nt.Exp -> @+c: Nt.Ins -> G(Nt.Ins.grow{e, c}, f(Nt.Ins.grow{e, c}))
    case 9n: @+e: Nt.Exp -> @+c: Nt.Ins -> G(Nt.Ins.flat_get{e, c}, f(Nt.Ins.flat_get{e, c}))
    case 10n: @+a: Nt.Exp -> @+e: Nt.Exp -> @+c: Nt.Ins -> G(Nt.Ins.flat_set{a, e, c}, f(Nt.Ins.flat_set{a, e, c}))
    case 11n: @+e: Nt.Exp -> @+c: Nt.Ins -> G(Nt.Ins.flat_grow{e, c}, f(Nt.Ins.flat_grow{e, c}))
    case 12n: @+fn: Nt.Fn -> @+es: List<&2, Nt.Exp> -> G(Nt.Ins.jump{fn, es}, f(Nt.Ins.jump{fn, es}))
    case 13n: @+i: Nt.Exp -> @+es: List<&2, Nt.Exp> -> G(Nt.Ins.goto{i, es}, f(Nt.Ins.goto{i, es}))
    case 14n: @+e: Nt.Exp -> G(Nt.Ins.ret{e}, f(Nt.Ins.ret{e}))
    case 15n: G(Nt.Ins.trap{}, f(Nt.Ins.trap{}))
    case _: Unit

def ins.at.f(+idx: Nat, -R: Type, c: Nt.Ins, -f: Nt.Ins -> R, -d: Nt.Ins -> R, -G: Nt.Ins -> R -> Type,
  hd: @+x: Nt.Ins -> G(x, d(x)),
  e: {ins.mask_f(idx, R, f, d) == ins.def_f(R, d) : Nt.Ins -> R},
  hit: Ins.HitF(idx, R, f, G)) -> G(c, f(c)):
  match c:
    case Nt.Ins.let{+e0, +c0}: P.at.f(idx, 0n, R, f(Nt.Ins.let{e0, c0}), d(Nt.Ins.let{e0, c0}), r => G(Nt.Ins.let{e0, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.let{e0, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.let{e0, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(e0, c0))
    case Nt.Ins.if{+o, +x, +y, +h0, +m}: P.at.f(idx, 1n, R, f(Nt.Ins.if{o, x, y, h0, m}), d(Nt.Ins.if{o, x, y, h0, m}), r => G(Nt.Ins.if{o, x, y, h0, m}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.if{o, x, y, h0, m}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.if{o, x, y, h0, m}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(o, x, y, h0, m))
    case Nt.Ins.cell{+t, +es, +c0}: P.at.f(idx, 2n, R, f(Nt.Ins.cell{t, es, c0}), d(Nt.Ins.cell{t, es, c0}), r => G(Nt.Ins.cell{t, es, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.cell{t, es, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.cell{t, es, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(t, es, c0))
    case Nt.Ins.call{+u, +es, +c0}: P.at.f(idx, 3n, R, f(Nt.Ins.call{u, es, c0}), d(Nt.Ins.call{u, es, c0}), r => G(Nt.Ins.call{u, es, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.call{u, es, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.call{u, es, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(u, es, c0))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c0}: P.at.f(idx, 4n, R, f(Nt.Ins.fix{o, x, y, a, u, es, c0}), d(Nt.Ins.fix{o, x, y, a, u, es, c0}), r => G(Nt.Ins.fix{o, x, y, a, u, es, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.fix{o, x, y, a, u, es, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.fix{o, x, y, a, u, es, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(o, x, y, a, u, es, c0))
    case Nt.Ins.store{+a, +i, +e0, +c0}: P.at.f(idx, 5n, R, f(Nt.Ins.store{a, i, e0, c0}), d(Nt.Ins.store{a, i, e0, c0}), r => G(Nt.Ins.store{a, i, e0, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.store{a, i, e0, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.store{a, i, e0, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(a, i, e0, c0))
    case Nt.Ins.set{+i, +e0, +c0}: P.at.f(idx, 6n, R, f(Nt.Ins.set{i, e0, c0}), d(Nt.Ins.set{i, e0, c0}), r => G(Nt.Ins.set{i, e0, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.set{i, e0, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.set{i, e0, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(i, e0, c0))
    case Nt.Ins.put{+a, +x, +e0, +c0}: P.at.f(idx, 7n, R, f(Nt.Ins.put{a, x, e0, c0}), d(Nt.Ins.put{a, x, e0, c0}), r => G(Nt.Ins.put{a, x, e0, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.put{a, x, e0, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.put{a, x, e0, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(a, x, e0, c0))
    case Nt.Ins.grow{+e0, +c0}: P.at.f(idx, 8n, R, f(Nt.Ins.grow{e0, c0}), d(Nt.Ins.grow{e0, c0}), r => G(Nt.Ins.grow{e0, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.grow{e0, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.grow{e0, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(e0, c0))
    case Nt.Ins.flat_get{+e0, +c0}: P.at.f(idx, 9n, R, f(Nt.Ins.flat_get{e0, c0}), d(Nt.Ins.flat_get{e0, c0}), r => G(Nt.Ins.flat_get{e0, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.flat_get{e0, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.flat_get{e0, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(e0, c0))
    case Nt.Ins.flat_set{+a, +e0, +c0}: P.at.f(idx, 10n, R, f(Nt.Ins.flat_set{a, e0, c0}), d(Nt.Ins.flat_set{a, e0, c0}), r => G(Nt.Ins.flat_set{a, e0, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.flat_set{a, e0, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.flat_set{a, e0, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(a, e0, c0))
    case Nt.Ins.flat_grow{+e0, +c0}: P.at.f(idx, 11n, R, f(Nt.Ins.flat_grow{e0, c0}), d(Nt.Ins.flat_grow{e0, c0}), r => G(Nt.Ins.flat_grow{e0, c0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.flat_grow{e0, c0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.flat_grow{e0, c0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(e0, c0))
    case Nt.Ins.jump{+fn, +es}: P.at.f(idx, 12n, R, f(Nt.Ins.jump{fn, es}), d(Nt.Ins.jump{fn, es}), r => G(Nt.Ins.jump{fn, es}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.jump{fn, es}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.jump{fn, es}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(fn, es))
    case Nt.Ins.goto{+i, +es}: P.at.f(idx, 13n, R, f(Nt.Ins.goto{i, es}), d(Nt.Ins.goto{i, es}), r => G(Nt.Ins.goto{i, es}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.goto{i, es}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.goto{i, es}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(i, es))
    case Nt.Ins.ret{+e0}: P.at.f(idx, 14n, R, f(Nt.Ins.ret{e0}), d(Nt.Ins.ret{e0}), r => G(Nt.Ins.ret{e0}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.ret{e0}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.ret{e0}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h(e0))
    case Nt.Ins.trap{}: P.at.f(idx, 15n, R, f(Nt.Ins.trap{}), d(Nt.Ins.trap{}), r => G(Nt.Ins.trap{}, r), j => Ins.HitF(j, R, f, G), hd(Nt.Ins.trap{}), Equal.cong(Nt.Ins -> R, R, g => g(Nt.Ins.trap{}), ins.mask_f(idx, R, f, d), ins.def_f(R, d), e), hit, h => h)

def ins.at(+idx: Nat, c: Nt.Ins, -pr: Nt.Ins -> Bool, -G: Nt.Ins -> Type,
  +h: {pr(c) == True{} : Bool},
  e: {ins.mask_f(idx, Bool, pr, _ => False{}) == ins.def_f(Bool, _ => False{}) : Nt.Ins -> Bool},
  hit: Ins.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(c):
  ins.at.f(idx, Bool, c, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

# Child-shape view and structural induction on Nt.Ins (with binder-depth env)
type Ins.Bind1 is Data:
  Ins.Bind1.let{}
  Ins.Bind1.set{i: Nat}
  Ins.Bind1.grow{}
  Ins.Bind1.flat_get{}
  Ins.Bind1.flat_grow{}

def Ins.Bind1.delta(k: Ins.Bind1) -> Nat:
  match k:
    case Ins.Bind1.set{_}: 0n
    case _: 1n

def Ins.Bind1.ins(k: Ins.Bind1, e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  match k:
    case Ins.Bind1.let{}: Nt.Ins.let{e, c}
    case Ins.Bind1.set{i}: Nt.Ins.set{i, e, c}
    case Ins.Bind1.grow{}: Nt.Ins.grow{e, c}
    case Ins.Bind1.flat_get{}: Nt.Ins.flat_get{e, c}
    case Ins.Bind1.flat_grow{}: Nt.Ins.flat_grow{e, c}

type Ins.BindEs is Data:
  Ins.BindEs.cell{t: Nt.Cell}
  Ins.BindEs.call{u: Nat}

def Ins.BindEs.ins(k: Ins.BindEs, es: List<&2, Nt.Exp>, c: Nt.Ins) -> Nt.Ins:
  match k:
    case Ins.BindEs.cell{t}: Nt.Ins.cell{t, es, c}
    case Ins.BindEs.call{u}: Nt.Ins.call{u, es, c}

type Ins.Store2 is Data:
  Ins.Store2.store{i: Nat}
  Ins.Store2.flat_set{}

def Ins.Store2.ins(k: Ins.Store2, a: Nt.Exp, e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  match k:
    case Ins.Store2.store{i}: Nt.Ins.store{a, i, e, c}
    case Ins.Store2.flat_set{}: Nt.Ins.flat_set{a, e, c}

type Ins.Tail is Data:
  Ins.Tail.jump{f: Nt.Fn, es: List<&2, Nt.Exp>}
  Ins.Tail.goto{i: Nt.Exp, es: List<&2, Nt.Exp>}
  Ins.Tail.ret{e: Nt.Exp}
  Ins.Tail.trap{}

def Ins.Tail.ins(k: Ins.Tail) -> Nt.Ins:
  match k:
    case Ins.Tail.jump{fn, es}: Nt.Ins.jump{fn, es}
    case Ins.Tail.goto{i, es}: Nt.Ins.goto{i, es}
    case Ins.Tail.ret{e}: Nt.Ins.ret{e}
    case Ins.Tail.trap{}: Nt.Ins.trap{}

def ins.shape_ind(~E: Data, ~up: Nat -> E -> E, ~G: E -> Nt.Ins -> Type,
  ~h_b1: @+env: E -> @+k: Ins.Bind1 -> @+e: Nt.Exp -> @+c: Nt.Ins -> G(up(Ins.Bind1.delta(k), env), c) -> G(env, Ins.Bind1.ins(k, e, c)),
  ~h_bes: @+env: E -> @+k: Ins.BindEs -> @+es: List<&2, Nt.Exp> -> @+c: Nt.Ins -> G(up(1n, env), c) -> G(env, Ins.BindEs.ins(k, es, c)),
  ~h_st2: @+env: E -> @+k: Ins.Store2 -> @+a: Nt.Exp -> @+e: Nt.Exp -> @+c: Nt.Ins -> G(up(0n, env), c) -> G(env, Ins.Store2.ins(k, a, e, c)),
  ~h_put: @+env: E -> @+a: Nt.Exp -> @+x: Nt.Exp -> @+e: Nt.Exp -> @+c: Nt.Ins -> G(up(0n, env), c) -> G(env, Nt.Ins.put{a, x, e, c}),
  ~h_if: @+env: E -> @+o: Nt.Test -> @+x: Nt.Exp -> @+y: Nt.Exp -> @+h: Nt.Ins -> @+m: Nt.Ins -> G(up(0n, env), h) -> G(up(0n, env), m) -> G(env, Nt.Ins.if{o, x, y, h, m}),
  ~h_fix: @+env: E -> @+o: Nt.Test -> @+x: Nt.Exp -> @+y: Nt.Exp -> @+a: Nt.Exp -> @+u: Nat -> @+es: List<&2, Nt.Exp> -> @+c: Nt.Ins -> G(up(1n, env), c) -> G(env, Nt.Ins.fix{o, x, y, a, u, es, c}),
  ~h_tail: @+env: E -> @+k: Ins.Tail -> G(env, Ins.Tail.ins(k)),
  c: Nt.Ins, +env: E) -> G(env, c):
  match c:
    case Nt.Ins.let{+e, +c0}: h_b1(env, Ins.Bind1.let{}, e, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(1n, env)))
    case Nt.Ins.set{+i, +e, +c0}: h_b1(env, Ins.Bind1.set{i}, e, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(0n, env)))
    case Nt.Ins.grow{+e, +c0}: h_b1(env, Ins.Bind1.grow{}, e, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(1n, env)))
    case Nt.Ins.flat_get{+e, +c0}: h_b1(env, Ins.Bind1.flat_get{}, e, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(1n, env)))
    case Nt.Ins.flat_grow{+e, +c0}: h_b1(env, Ins.Bind1.flat_grow{}, e, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(1n, env)))
    case Nt.Ins.cell{+t, +es, +c0}: h_bes(env, Ins.BindEs.cell{t}, es, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(1n, env)))
    case Nt.Ins.call{+u, +es, +c0}: h_bes(env, Ins.BindEs.call{u}, es, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(1n, env)))
    case Nt.Ins.store{+a, +i, +e, +c0}: h_st2(env, Ins.Store2.store{i}, a, e, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(0n, env)))
    case Nt.Ins.flat_set{+a, +e, +c0}: h_st2(env, Ins.Store2.flat_set{}, a, e, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(0n, env)))
    case Nt.Ins.put{+a, +x, +e, +c0}: h_put(env, a, x, e, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(0n, env)))
    case Nt.Ins.if{+o, +x, +y, +h0, +m}: h_if(env, o, x, y, h0, m, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, h0, up(0n, env)), ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, m, up(0n, env)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c0}: h_fix(env, o, x, y, a, u, es, c0, ins.shape_ind(~E, ~up, ~G, ~h_b1, ~h_bes, ~h_st2, ~h_put, ~h_if, ~h_fix, ~h_tail, c0, up(1n, env)))
    case Nt.Ins.jump{+fn, +es}: h_tail(env, Ins.Tail.jump{fn, es})
    case Nt.Ins.goto{+i, +es}: h_tail(env, Ins.Tail.goto{i, es})
    case Nt.Ins.ret{+e}: h_tail(env, Ins.Tail.ret{e})
    case Nt.Ins.trap{}: h_tail(env, Ins.Tail.trap{})

# =========================================================================
# 5. Nt.Test (27 constructors)
# 0:eq 1:lt 2:is_ctor 3:ctor 4:count 5:exact 6:is_pair 7:pair 8:live
# 9:fun 10:exp 11:is_lab 12:lab 13:same 14:rfl 15:nil 16:con 17:none
# 18:small 19:bits 20:num 21:rel 22:ptr 23:data 24:fwd 25:arr 26:unique
# =========================================================================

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
  \{Nt.Test.con: P.mask.f(Nat.is_eq(idx, 16n), R, f(Nt.Test.con{}), d(Nt.Test.con{}));
  \{Nt.Test.none: P.mask.f(Nat.is_eq(idx, 17n), R, f(Nt.Test.none{}), d(Nt.Test.none{}));
  \{Nt.Test.small: P.mask.f(Nat.is_eq(idx, 18n), R, f(Nt.Test.small{}), d(Nt.Test.small{}));
  \{Nt.Test.bits: P.mask.f(Nat.is_eq(idx, 19n), R, f(Nt.Test.bits{}), d(Nt.Test.bits{}));
  \{Nt.Test.num: +t => P.mask.f(Nat.is_eq(idx, 20n), R, f(Nt.Test.num{t}), d(Nt.Test.num{t}));
  \{Nt.Test.rel: +r => P.mask.f(Nat.is_eq(idx, 21n), R, f(Nt.Test.rel{r}), d(Nt.Test.rel{r}));
  \{Nt.Test.ptr: P.mask.f(Nat.is_eq(idx, 22n), R, f(Nt.Test.ptr{}), d(Nt.Test.ptr{}));
  \{Nt.Test.data: P.mask.f(Nat.is_eq(idx, 23n), R, f(Nt.Test.data{}), d(Nt.Test.data{}));
  \{Nt.Test.fwd: P.mask.f(Nat.is_eq(idx, 24n), R, f(Nt.Test.fwd{}), d(Nt.Test.fwd{}));
  \{Nt.Test.arr: P.mask.f(Nat.is_eq(idx, 25n), R, f(Nt.Test.arr{}), d(Nt.Test.arr{}));
  \{Nt.Test.unique: P.mask.f(Nat.is_eq(idx, 26n), R, f(Nt.Test.unique{}), d(Nt.Test.unique{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Test.HitF(idx: Nat, -R: Type, f: Nt.Test -> R, G: Nt.Test -> R -> Type) -> Type:
  match idx:
    case 0n: G(Nt.Test.eq{}, f(Nt.Test.eq{}))
    case 1n: G(Nt.Test.lt{}, f(Nt.Test.lt{}))
    case 2n: G(Nt.Test.is_ctor{}, f(Nt.Test.is_ctor{}))
    case 3n: @+k: List<&2, Word(8n)> -> G(Nt.Test.ctor{k}, f(Nt.Test.ctor{k}))
    case 4n: @+k: List<&2, Word(8n)> -> @+n: Nat -> G(Nt.Test.count{k, n}, f(Nt.Test.count{k, n}))
    case 5n: @+k: List<&2, Word(8n)> -> @+n: Nat -> G(Nt.Test.exact{k, n}, f(Nt.Test.exact{k, n}))
    case 6n: G(Nt.Test.is_pair{}, f(Nt.Test.is_pair{}))
    case 7n: @+q: Bk.Quan -> G(Nt.Test.pair{q}, f(Nt.Test.pair{q}))
    case 8n: G(Nt.Test.live{}, f(Nt.Test.live{}))
    case 9n: G(Nt.Test.fun{}, f(Nt.Test.fun{}))
    case 10n: G(Nt.Test.exp{}, f(Nt.Test.exp{}))
    case 11n: G(Nt.Test.is_lab{}, f(Nt.Test.is_lab{}))
    case 12n: @+k: List<&2, Word(8n)> -> G(Nt.Test.lab{k}, f(Nt.Test.lab{k}))
    case 13n: G(Nt.Test.same{}, f(Nt.Test.same{}))
    case 14n: G(Nt.Test.rfl{}, f(Nt.Test.rfl{}))
    case 15n: G(Nt.Test.nil{}, f(Nt.Test.nil{}))
    case 16n: G(Nt.Test.con{}, f(Nt.Test.con{}))
    case 17n: G(Nt.Test.none{}, f(Nt.Test.none{}))
    case 18n: G(Nt.Test.small{}, f(Nt.Test.small{}))
    case 19n: G(Nt.Test.bits{}, f(Nt.Test.bits{}))
    case 20n: @+t: Nt.Num -> G(Nt.Test.num{t}, f(Nt.Test.num{t}))
    case 21n: @+r: Nt.Rel -> G(Nt.Test.rel{r}, f(Nt.Test.rel{r}))
    case 22n: G(Nt.Test.ptr{}, f(Nt.Test.ptr{}))
    case 23n: G(Nt.Test.data{}, f(Nt.Test.data{}))
    case 24n: G(Nt.Test.fwd{}, f(Nt.Test.fwd{}))
    case 25n: G(Nt.Test.arr{}, f(Nt.Test.arr{}))
    case 26n: G(Nt.Test.unique{}, f(Nt.Test.unique{}))
    case _: Unit

def test.at.f(+idx: Nat, -R: Type, o: Nt.Test, -f: Nt.Test -> R, -d: Nt.Test -> R, -G: Nt.Test -> R -> Type,
  hd: @+x: Nt.Test -> G(x, d(x)),
  e: {test.mask_f(idx, R, f, d) == test.def_f(R, d) : Nt.Test -> R},
  hit: Test.HitF(idx, R, f, G)) -> G(o, f(o)):
  match o:
    case Nt.Test.eq{}: P.at.f(idx, 0n, R, f(Nt.Test.eq{}), d(Nt.Test.eq{}), r => G(Nt.Test.eq{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.eq{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.eq{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.lt{}: P.at.f(idx, 1n, R, f(Nt.Test.lt{}), d(Nt.Test.lt{}), r => G(Nt.Test.lt{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.lt{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.lt{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.is_ctor{}: P.at.f(idx, 2n, R, f(Nt.Test.is_ctor{}), d(Nt.Test.is_ctor{}), r => G(Nt.Test.is_ctor{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.is_ctor{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.is_ctor{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.ctor{+k}: P.at.f(idx, 3n, R, f(Nt.Test.ctor{k}), d(Nt.Test.ctor{k}), r => G(Nt.Test.ctor{k}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.ctor{k}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.ctor{k}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h(k))
    case Nt.Test.count{+k, +n}: P.at.f(idx, 4n, R, f(Nt.Test.count{k, n}), d(Nt.Test.count{k, n}), r => G(Nt.Test.count{k, n}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.count{k, n}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.count{k, n}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h(k, n))
    case Nt.Test.exact{+k, +n}: P.at.f(idx, 5n, R, f(Nt.Test.exact{k, n}), d(Nt.Test.exact{k, n}), r => G(Nt.Test.exact{k, n}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.exact{k, n}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.exact{k, n}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h(k, n))
    case Nt.Test.is_pair{}: P.at.f(idx, 6n, R, f(Nt.Test.is_pair{}), d(Nt.Test.is_pair{}), r => G(Nt.Test.is_pair{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.is_pair{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.is_pair{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.pair{+q}: P.at.f(idx, 7n, R, f(Nt.Test.pair{q}), d(Nt.Test.pair{q}), r => G(Nt.Test.pair{q}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.pair{q}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.pair{q}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h(q))
    case Nt.Test.live{}: P.at.f(idx, 8n, R, f(Nt.Test.live{}), d(Nt.Test.live{}), r => G(Nt.Test.live{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.live{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.live{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.fun{}: P.at.f(idx, 9n, R, f(Nt.Test.fun{}), d(Nt.Test.fun{}), r => G(Nt.Test.fun{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.fun{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.fun{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.exp{}: P.at.f(idx, 10n, R, f(Nt.Test.exp{}), d(Nt.Test.exp{}), r => G(Nt.Test.exp{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.exp{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.exp{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.is_lab{}: P.at.f(idx, 11n, R, f(Nt.Test.is_lab{}), d(Nt.Test.is_lab{}), r => G(Nt.Test.is_lab{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.is_lab{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.is_lab{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.lab{+k}: P.at.f(idx, 12n, R, f(Nt.Test.lab{k}), d(Nt.Test.lab{k}), r => G(Nt.Test.lab{k}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.lab{k}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.lab{k}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h(k))
    case Nt.Test.same{}: P.at.f(idx, 13n, R, f(Nt.Test.same{}), d(Nt.Test.same{}), r => G(Nt.Test.same{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.same{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.same{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.rfl{}: P.at.f(idx, 14n, R, f(Nt.Test.rfl{}), d(Nt.Test.rfl{}), r => G(Nt.Test.rfl{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.rfl{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.rfl{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.nil{}: P.at.f(idx, 15n, R, f(Nt.Test.nil{}), d(Nt.Test.nil{}), r => G(Nt.Test.nil{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.nil{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.nil{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.con{}: P.at.f(idx, 16n, R, f(Nt.Test.con{}), d(Nt.Test.con{}), r => G(Nt.Test.con{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.con{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.con{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.none{}: P.at.f(idx, 17n, R, f(Nt.Test.none{}), d(Nt.Test.none{}), r => G(Nt.Test.none{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.none{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.none{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.small{}: P.at.f(idx, 18n, R, f(Nt.Test.small{}), d(Nt.Test.small{}), r => G(Nt.Test.small{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.small{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.small{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.bits{}: P.at.f(idx, 19n, R, f(Nt.Test.bits{}), d(Nt.Test.bits{}), r => G(Nt.Test.bits{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.bits{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.bits{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.num{+t}: P.at.f(idx, 20n, R, f(Nt.Test.num{t}), d(Nt.Test.num{t}), r => G(Nt.Test.num{t}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.num{t}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.num{t}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h(t))
    case Nt.Test.rel{+r0}: P.at.f(idx, 21n, R, f(Nt.Test.rel{r0}), d(Nt.Test.rel{r0}), r => G(Nt.Test.rel{r0}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.rel{r0}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.rel{r0}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h(r0))
    case Nt.Test.ptr{}: P.at.f(idx, 22n, R, f(Nt.Test.ptr{}), d(Nt.Test.ptr{}), r => G(Nt.Test.ptr{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.ptr{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.ptr{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.data{}: P.at.f(idx, 23n, R, f(Nt.Test.data{}), d(Nt.Test.data{}), r => G(Nt.Test.data{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.data{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.data{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.fwd{}: P.at.f(idx, 24n, R, f(Nt.Test.fwd{}), d(Nt.Test.fwd{}), r => G(Nt.Test.fwd{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.fwd{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.fwd{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.arr{}: P.at.f(idx, 25n, R, f(Nt.Test.arr{}), d(Nt.Test.arr{}), r => G(Nt.Test.arr{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.arr{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.arr{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)
    case Nt.Test.unique{}: P.at.f(idx, 26n, R, f(Nt.Test.unique{}), d(Nt.Test.unique{}), r => G(Nt.Test.unique{}, r), j => Test.HitF(j, R, f, G), hd(Nt.Test.unique{}), Equal.cong(Nt.Test -> R, R, g => g(Nt.Test.unique{}), test.mask_f(idx, R, f, d), test.def_f(R, d), e), hit, h => h)

def test.at(+idx: Nat, o: Nt.Test, -pr: Nt.Test -> Bool, -G: Nt.Test -> Type,
  +h: {pr(o) == True{} : Bool},
  e: {test.mask_f(idx, Bool, pr, _ => False{}) == test.def_f(Bool, _ => False{}) : Nt.Test -> Bool},
  hit: Test.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(o):
  test.at.f(idx, Bool, o, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

# Category view on Nt.Test (8 groups)
type Test.Cmp2 is Data:
  Test.Cmp2.eq{}
  Test.Cmp2.lt{}

def Test.Cmp2.test(x: Test.Cmp2) -> Nt.Test:
  match x:
    case Test.Cmp2.eq{}: Nt.Test.eq{}
    case Test.Cmp2.lt{}: Nt.Test.lt{}

type Test.Ctor is Data:
  Test.Ctor.is_ctor{}
  Test.Ctor.ctor{k: List<&2, Word(8n)>}
  Test.Ctor.count{k: List<&2, Word(8n)>, n: Nat}
  Test.Ctor.exact{k: List<&2, Word(8n)>, n: Nat}

def Test.Ctor.test(x: Test.Ctor) -> Nt.Test:
  match x:
    case Test.Ctor.is_ctor{}: Nt.Test.is_ctor{}
    case Test.Ctor.ctor{k}: Nt.Test.ctor{k}
    case Test.Ctor.count{k, n}: Nt.Test.count{k, n}
    case Test.Ctor.exact{k, n}: Nt.Test.exact{k, n}

type Test.Pair is Data:
  Test.Pair.is_pair{}
  Test.Pair.pair{q: Bk.Quan}
  Test.Pair.live{}

def Test.Pair.test(x: Test.Pair) -> Nt.Test:
  match x:
    case Test.Pair.is_pair{}: Nt.Test.is_pair{}
    case Test.Pair.pair{q}: Nt.Test.pair{q}
    case Test.Pair.live{}: Nt.Test.live{}

type Test.Code is Data:
  Test.Code.fun{}
  Test.Code.exp{}

def Test.Code.test(x: Test.Code) -> Nt.Test:
  match x:
    case Test.Code.fun{}: Nt.Test.fun{}
    case Test.Code.exp{}: Nt.Test.exp{}

type Test.Lab is Data:
  Test.Lab.is_lab{}
  Test.Lab.lab{k: List<&2, Word(8n)>}
  Test.Lab.same{}

def Test.Lab.test(x: Test.Lab) -> Nt.Test:
  match x:
    case Test.Lab.is_lab{}: Nt.Test.is_lab{}
    case Test.Lab.lab{k}: Nt.Test.lab{k}
    case Test.Lab.same{}: Nt.Test.same{}

type Test.Atom is Data:
  Test.Atom.rfl{}
  Test.Atom.nil{}
  Test.Atom.con{}
  Test.Atom.none{}

def Test.Atom.test(x: Test.Atom) -> Nt.Test:
  match x:
    case Test.Atom.rfl{}: Nt.Test.rfl{}
    case Test.Atom.nil{}: Nt.Test.nil{}
    case Test.Atom.con{}: Nt.Test.con{}
    case Test.Atom.none{}: Nt.Test.none{}

type Test.Num is Data:
  Test.Num.small{}
  Test.Num.bits{}
  Test.Num.num{t: Nt.Num}
  Test.Num.rel{r: Nt.Rel}

def Test.Num.test(x: Test.Num) -> Nt.Test:
  match x:
    case Test.Num.small{}: Nt.Test.small{}
    case Test.Num.bits{}: Nt.Test.bits{}
    case Test.Num.num{t}: Nt.Test.num{t}
    case Test.Num.rel{r}: Nt.Test.rel{r}

type Test.Meta is Data:
  Test.Meta.ptr{}
  Test.Meta.data{}
  Test.Meta.fwd{}
  Test.Meta.arr{}
  Test.Meta.unique{}

def Test.Meta.test(x: Test.Meta) -> Nt.Test:
  match x:
    case Test.Meta.ptr{}: Nt.Test.ptr{}
    case Test.Meta.data{}: Nt.Test.data{}
    case Test.Meta.fwd{}: Nt.Test.fwd{}
    case Test.Meta.arr{}: Nt.Test.arr{}
    case Test.Meta.unique{}: Nt.Test.unique{}

def test.cat_elim(-G: Nt.Test -> Type, o: Nt.Test,
  h_cmp: @+x: Test.Cmp2 -> G(Test.Cmp2.test(x)),
  h_ctr: @+x: Test.Ctor -> G(Test.Ctor.test(x)),
  h_pr: @+x: Test.Pair -> G(Test.Pair.test(x)),
  h_cod: @+x: Test.Code -> G(Test.Code.test(x)),
  h_lab: @+x: Test.Lab -> G(Test.Lab.test(x)),
  h_atm: @+x: Test.Atom -> G(Test.Atom.test(x)),
  h_num: @+x: Test.Num -> G(Test.Num.test(x)),
  h_met: @+x: Test.Meta -> G(Test.Meta.test(x))) -> G(o):
  match o:
    case Nt.Test.eq{}: h_cmp(Test.Cmp2.eq{})
    case Nt.Test.lt{}: h_cmp(Test.Cmp2.lt{})
    case Nt.Test.is_ctor{}: h_ctr(Test.Ctor.is_ctor{})
    case Nt.Test.ctor{+k}: h_ctr(Test.Ctor.ctor{k})
    case Nt.Test.count{+k, +n}: h_ctr(Test.Ctor.count{k, n})
    case Nt.Test.exact{+k, +n}: h_ctr(Test.Ctor.exact{k, n})
    case Nt.Test.is_pair{}: h_pr(Test.Pair.is_pair{})
    case Nt.Test.pair{+q}: h_pr(Test.Pair.pair{q})
    case Nt.Test.live{}: h_pr(Test.Pair.live{})
    case Nt.Test.fun{}: h_cod(Test.Code.fun{})
    case Nt.Test.exp{}: h_cod(Test.Code.exp{})
    case Nt.Test.is_lab{}: h_lab(Test.Lab.is_lab{})
    case Nt.Test.lab{+k}: h_lab(Test.Lab.lab{k})
    case Nt.Test.same{}: h_lab(Test.Lab.same{})
    case Nt.Test.rfl{}: h_atm(Test.Atom.rfl{})
    case Nt.Test.nil{}: h_atm(Test.Atom.nil{})
    case Nt.Test.con{}: h_atm(Test.Atom.con{})
    case Nt.Test.none{}: h_atm(Test.Atom.none{})
    case Nt.Test.small{}: h_num(Test.Num.small{})
    case Nt.Test.bits{}: h_num(Test.Num.bits{})
    case Nt.Test.num{+t}: h_num(Test.Num.num{t})
    case Nt.Test.rel{+r}: h_num(Test.Num.rel{r})
    case Nt.Test.ptr{}: h_met(Test.Meta.ptr{})
    case Nt.Test.data{}: h_met(Test.Meta.data{})
    case Nt.Test.fwd{}: h_met(Test.Meta.fwd{})
    case Nt.Test.arr{}: h_met(Test.Meta.arr{})
    case Nt.Test.unique{}: h_met(Test.Meta.unique{})

# =========================================================================
# 6. Nt.Op (35 constructors)
# 0:q1 1:succ 2:cons 3:snoc 4:to_u32 5:label 6:build 7:odd 8:data 9:prim
# 10:move 11:adr 12:fwd 13:size 14:plus 15:minus 16:at 17:span 18:add 19:sub
# 20:half 21:words 22:slot 23:left 24:right 25:from 26:count 27:arr 28:num
# 29:mul 30:u32_of_num 31:share 32:keep 33:own 34:fresh
# =========================================================================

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
  \{Nt.Op.at: P.mask.f(Nat.is_eq(idx, 16n), R, f(Nt.Op.at{}), d(Nt.Op.at{}));
  \{Nt.Op.span: P.mask.f(Nat.is_eq(idx, 17n), R, f(Nt.Op.span{}), d(Nt.Op.span{}));
  \{Nt.Op.add: P.mask.f(Nat.is_eq(idx, 18n), R, f(Nt.Op.add{}), d(Nt.Op.add{}));
  \{Nt.Op.sub: P.mask.f(Nat.is_eq(idx, 19n), R, f(Nt.Op.sub{}), d(Nt.Op.sub{}));
  \{Nt.Op.half: P.mask.f(Nat.is_eq(idx, 20n), R, f(Nt.Op.half{}), d(Nt.Op.half{}));
  \{Nt.Op.words: P.mask.f(Nat.is_eq(idx, 21n), R, f(Nt.Op.words{}), d(Nt.Op.words{}));
  \{Nt.Op.slot: P.mask.f(Nat.is_eq(idx, 22n), R, f(Nt.Op.slot{}), d(Nt.Op.slot{}));
  \{Nt.Op.left: P.mask.f(Nat.is_eq(idx, 23n), R, f(Nt.Op.left{}), d(Nt.Op.left{}));
  \{Nt.Op.right: P.mask.f(Nat.is_eq(idx, 24n), R, f(Nt.Op.right{}), d(Nt.Op.right{}));
  \{Nt.Op.from: P.mask.f(Nat.is_eq(idx, 25n), R, f(Nt.Op.from{}), d(Nt.Op.from{}));
  \{Nt.Op.count: P.mask.f(Nat.is_eq(idx, 26n), R, f(Nt.Op.count{}), d(Nt.Op.count{}));
  \{Nt.Op.arr: P.mask.f(Nat.is_eq(idx, 27n), R, f(Nt.Op.arr{}), d(Nt.Op.arr{}));
  \{Nt.Op.num: P.mask.f(Nat.is_eq(idx, 28n), R, f(Nt.Op.num{}), d(Nt.Op.num{}));
  \{Nt.Op.mul: P.mask.f(Nat.is_eq(idx, 29n), R, f(Nt.Op.mul{}), d(Nt.Op.mul{}));
  \{Nt.Op.u32_of_num: P.mask.f(Nat.is_eq(idx, 30n), R, f(Nt.Op.u32_of_num{}), d(Nt.Op.u32_of_num{}));
  \{Nt.Op.share: P.mask.f(Nat.is_eq(idx, 31n), R, f(Nt.Op.share{}), d(Nt.Op.share{}));
  \{Nt.Op.keep: P.mask.f(Nat.is_eq(idx, 32n), R, f(Nt.Op.keep{}), d(Nt.Op.keep{}));
  \{Nt.Op.own: P.mask.f(Nat.is_eq(idx, 33n), R, f(Nt.Op.own{}), d(Nt.Op.own{}));
  \{Nt.Op.fresh: P.mask.f(Nat.is_eq(idx, 34n), R, f(Nt.Op.fresh{}), d(Nt.Op.fresh{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Op.HitF(idx: Nat, -R: Type, f: Nt.Op -> R, G: Nt.Op -> R -> Type) -> Type:
  match idx:
    case 0n: G(Nt.Op.q1{}, f(Nt.Op.q1{}))
    case 1n: G(Nt.Op.succ{}, f(Nt.Op.succ{}))
    case 2n: G(Nt.Op.cons{}, f(Nt.Op.cons{}))
    case 3n: G(Nt.Op.snoc{}, f(Nt.Op.snoc{}))
    case 4n: G(Nt.Op.to_u32{}, f(Nt.Op.to_u32{}))
    case 5n: G(Nt.Op.label{}, f(Nt.Op.label{}))
    case 6n: G(Nt.Op.build{}, f(Nt.Op.build{}))
    case 7n: G(Nt.Op.odd{}, f(Nt.Op.odd{}))
    case 8n: G(Nt.Op.data{}, f(Nt.Op.data{}))
    case 9n: @+p: Nt.Prim -> G(Nt.Op.prim{p}, f(Nt.Op.prim{p}))
    case 10n: G(Nt.Op.move{}, f(Nt.Op.move{}))
    case 11n: G(Nt.Op.adr{}, f(Nt.Op.adr{}))
    case 12n: G(Nt.Op.fwd{}, f(Nt.Op.fwd{}))
    case 13n: G(Nt.Op.size{}, f(Nt.Op.size{}))
    case 14n: G(Nt.Op.plus{}, f(Nt.Op.plus{}))
    case 15n: G(Nt.Op.minus{}, f(Nt.Op.minus{}))
    case 16n: G(Nt.Op.at{}, f(Nt.Op.at{}))
    case 17n: G(Nt.Op.span{}, f(Nt.Op.span{}))
    case 18n: G(Nt.Op.add{}, f(Nt.Op.add{}))
    case 19n: G(Nt.Op.sub{}, f(Nt.Op.sub{}))
    case 20n: G(Nt.Op.half{}, f(Nt.Op.half{}))
    case 21n: G(Nt.Op.words{}, f(Nt.Op.words{}))
    case 22n: G(Nt.Op.slot{}, f(Nt.Op.slot{}))
    case 23n: G(Nt.Op.left{}, f(Nt.Op.left{}))
    case 24n: G(Nt.Op.right{}, f(Nt.Op.right{}))
    case 25n: G(Nt.Op.from{}, f(Nt.Op.from{}))
    case 26n: G(Nt.Op.count{}, f(Nt.Op.count{}))
    case 27n: G(Nt.Op.arr{}, f(Nt.Op.arr{}))
    case 28n: G(Nt.Op.num{}, f(Nt.Op.num{}))
    case 29n: G(Nt.Op.mul{}, f(Nt.Op.mul{}))
    case 30n: G(Nt.Op.u32_of_num{}, f(Nt.Op.u32_of_num{}))
    case 31n: G(Nt.Op.share{}, f(Nt.Op.share{}))
    case 32n: G(Nt.Op.keep{}, f(Nt.Op.keep{}))
    case 33n: G(Nt.Op.own{}, f(Nt.Op.own{}))
    case 34n: G(Nt.Op.fresh{}, f(Nt.Op.fresh{}))
    case _: Unit

def op.at.f(+idx: Nat, -R: Type, o: Nt.Op, -f: Nt.Op -> R, -d: Nt.Op -> R, -G: Nt.Op -> R -> Type,
  hd: @+x: Nt.Op -> G(x, d(x)),
  e: {op.mask_f(idx, R, f, d) == op.def_f(R, d) : Nt.Op -> R},
  hit: Op.HitF(idx, R, f, G)) -> G(o, f(o)):
  match o:
    case Nt.Op.q1{}: P.at.f(idx, 0n, R, f(Nt.Op.q1{}), d(Nt.Op.q1{}), r => G(Nt.Op.q1{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.q1{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.q1{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.succ{}: P.at.f(idx, 1n, R, f(Nt.Op.succ{}), d(Nt.Op.succ{}), r => G(Nt.Op.succ{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.succ{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.succ{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.cons{}: P.at.f(idx, 2n, R, f(Nt.Op.cons{}), d(Nt.Op.cons{}), r => G(Nt.Op.cons{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.cons{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.cons{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.snoc{}: P.at.f(idx, 3n, R, f(Nt.Op.snoc{}), d(Nt.Op.snoc{}), r => G(Nt.Op.snoc{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.snoc{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.snoc{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.to_u32{}: P.at.f(idx, 4n, R, f(Nt.Op.to_u32{}), d(Nt.Op.to_u32{}), r => G(Nt.Op.to_u32{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.to_u32{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.to_u32{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.label{}: P.at.f(idx, 5n, R, f(Nt.Op.label{}), d(Nt.Op.label{}), r => G(Nt.Op.label{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.label{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.label{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.build{}: P.at.f(idx, 6n, R, f(Nt.Op.build{}), d(Nt.Op.build{}), r => G(Nt.Op.build{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.build{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.build{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.odd{}: P.at.f(idx, 7n, R, f(Nt.Op.odd{}), d(Nt.Op.odd{}), r => G(Nt.Op.odd{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.odd{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.odd{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.data{}: P.at.f(idx, 8n, R, f(Nt.Op.data{}), d(Nt.Op.data{}), r => G(Nt.Op.data{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.data{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.data{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.prim{+p}: P.at.f(idx, 9n, R, f(Nt.Op.prim{p}), d(Nt.Op.prim{p}), r => G(Nt.Op.prim{p}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.prim{p}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.prim{p}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h(p))
    case Nt.Op.move{}: P.at.f(idx, 10n, R, f(Nt.Op.move{}), d(Nt.Op.move{}), r => G(Nt.Op.move{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.move{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.move{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.adr{}: P.at.f(idx, 11n, R, f(Nt.Op.adr{}), d(Nt.Op.adr{}), r => G(Nt.Op.adr{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.adr{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.adr{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.fwd{}: P.at.f(idx, 12n, R, f(Nt.Op.fwd{}), d(Nt.Op.fwd{}), r => G(Nt.Op.fwd{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.fwd{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.fwd{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.size{}: P.at.f(idx, 13n, R, f(Nt.Op.size{}), d(Nt.Op.size{}), r => G(Nt.Op.size{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.size{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.size{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.plus{}: P.at.f(idx, 14n, R, f(Nt.Op.plus{}), d(Nt.Op.plus{}), r => G(Nt.Op.plus{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.plus{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.plus{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.minus{}: P.at.f(idx, 15n, R, f(Nt.Op.minus{}), d(Nt.Op.minus{}), r => G(Nt.Op.minus{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.minus{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.minus{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.at{}: P.at.f(idx, 16n, R, f(Nt.Op.at{}), d(Nt.Op.at{}), r => G(Nt.Op.at{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.at{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.at{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.span{}: P.at.f(idx, 17n, R, f(Nt.Op.span{}), d(Nt.Op.span{}), r => G(Nt.Op.span{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.span{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.span{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.add{}: P.at.f(idx, 18n, R, f(Nt.Op.add{}), d(Nt.Op.add{}), r => G(Nt.Op.add{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.add{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.add{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.sub{}: P.at.f(idx, 19n, R, f(Nt.Op.sub{}), d(Nt.Op.sub{}), r => G(Nt.Op.sub{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.sub{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.sub{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.half{}: P.at.f(idx, 20n, R, f(Nt.Op.half{}), d(Nt.Op.half{}), r => G(Nt.Op.half{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.half{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.half{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.words{}: P.at.f(idx, 21n, R, f(Nt.Op.words{}), d(Nt.Op.words{}), r => G(Nt.Op.words{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.words{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.words{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.slot{}: P.at.f(idx, 22n, R, f(Nt.Op.slot{}), d(Nt.Op.slot{}), r => G(Nt.Op.slot{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.slot{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.slot{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.left{}: P.at.f(idx, 23n, R, f(Nt.Op.left{}), d(Nt.Op.left{}), r => G(Nt.Op.left{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.left{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.left{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.right{}: P.at.f(idx, 24n, R, f(Nt.Op.right{}), d(Nt.Op.right{}), r => G(Nt.Op.right{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.right{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.right{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.from{}: P.at.f(idx, 25n, R, f(Nt.Op.from{}), d(Nt.Op.from{}), r => G(Nt.Op.from{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.from{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.from{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.count{}: P.at.f(idx, 26n, R, f(Nt.Op.count{}), d(Nt.Op.count{}), r => G(Nt.Op.count{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.count{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.count{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.arr{}: P.at.f(idx, 27n, R, f(Nt.Op.arr{}), d(Nt.Op.arr{}), r => G(Nt.Op.arr{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.arr{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.arr{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.num{}: P.at.f(idx, 28n, R, f(Nt.Op.num{}), d(Nt.Op.num{}), r => G(Nt.Op.num{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.num{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.num{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.mul{}: P.at.f(idx, 29n, R, f(Nt.Op.mul{}), d(Nt.Op.mul{}), r => G(Nt.Op.mul{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.mul{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.mul{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.u32_of_num{}: P.at.f(idx, 30n, R, f(Nt.Op.u32_of_num{}), d(Nt.Op.u32_of_num{}), r => G(Nt.Op.u32_of_num{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.u32_of_num{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.u32_of_num{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.share{}: P.at.f(idx, 31n, R, f(Nt.Op.share{}), d(Nt.Op.share{}), r => G(Nt.Op.share{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.share{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.share{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.keep{}: P.at.f(idx, 32n, R, f(Nt.Op.keep{}), d(Nt.Op.keep{}), r => G(Nt.Op.keep{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.keep{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.keep{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.own{}: P.at.f(idx, 33n, R, f(Nt.Op.own{}), d(Nt.Op.own{}), r => G(Nt.Op.own{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.own{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.own{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)
    case Nt.Op.fresh{}: P.at.f(idx, 34n, R, f(Nt.Op.fresh{}), d(Nt.Op.fresh{}), r => G(Nt.Op.fresh{}, r), j => Op.HitF(j, R, f, G), hd(Nt.Op.fresh{}), Equal.cong(Nt.Op -> R, R, g => g(Nt.Op.fresh{}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h)

def op.at(+idx: Nat, o: Nt.Op, -pr: Nt.Op -> Bool, -G: Nt.Op -> Type,
  +h: {pr(o) == True{} : Bool},
  e: {op.mask_f(idx, Bool, pr, _ => False{}) == op.def_f(Bool, _ => False{}) : Nt.Op -> Bool},
  hit: Op.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(o):
  op.at.f(idx, Bool, o, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

# Category view on Nt.Op (7 groups)
type Op.Tag is Data:
  Op.Tag.q1{}
  Op.Tag.label{}
  Op.Tag.build{}
  Op.Tag.odd{}
  Op.Tag.data{}
  Op.Tag.move{}
  Op.Tag.adr{}
  Op.Tag.fwd{}
  Op.Tag.size{}

def Op.Tag.op(x: Op.Tag) -> Nt.Op:
  match x:
    case Op.Tag.q1{}: Nt.Op.q1{}
    case Op.Tag.label{}: Nt.Op.label{}
    case Op.Tag.build{}: Nt.Op.build{}
    case Op.Tag.odd{}: Nt.Op.odd{}
    case Op.Tag.data{}: Nt.Op.data{}
    case Op.Tag.move{}: Nt.Op.move{}
    case Op.Tag.adr{}: Nt.Op.adr{}
    case Op.Tag.fwd{}: Nt.Op.fwd{}
    case Op.Tag.size{}: Nt.Op.size{}

type Op.Pack is Data:
  Op.Pack.succ{}
  Op.Pack.cons{}
  Op.Pack.snoc{}
  Op.Pack.to_u32{}

def Op.Pack.op(x: Op.Pack) -> Nt.Op:
  match x:
    case Op.Pack.succ{}: Nt.Op.succ{}
    case Op.Pack.cons{}: Nt.Op.cons{}
    case Op.Pack.snoc{}: Nt.Op.snoc{}
    case Op.Pack.to_u32{}: Nt.Op.to_u32{}

type Op.Addr is Data:
  Op.Addr.plus{}
  Op.Addr.minus{}
  Op.Addr.at{}
  Op.Addr.span{}
  Op.Addr.slot{}

def Op.Addr.op(x: Op.Addr) -> Nt.Op:
  match x:
    case Op.Addr.plus{}: Nt.Op.plus{}
    case Op.Addr.minus{}: Nt.Op.minus{}
    case Op.Addr.at{}: Nt.Op.at{}
    case Op.Addr.span{}: Nt.Op.span{}
    case Op.Addr.slot{}: Nt.Op.slot{}

type Op.Arith is Data:
  Op.Arith.add{}
  Op.Arith.sub{}
  Op.Arith.half{}
  Op.Arith.words{}
  Op.Arith.num{}
  Op.Arith.mul{}
  Op.Arith.u32_of_num{}

def Op.Arith.op(x: Op.Arith) -> Nt.Op:
  match x:
    case Op.Arith.add{}: Nt.Op.add{}
    case Op.Arith.sub{}: Nt.Op.sub{}
    case Op.Arith.half{}: Nt.Op.half{}
    case Op.Arith.words{}: Nt.Op.words{}
    case Op.Arith.num{}: Nt.Op.num{}
    case Op.Arith.mul{}: Nt.Op.mul{}
    case Op.Arith.u32_of_num{}: Nt.Op.u32_of_num{}

type Op.Arr is Data:
  Op.Arr.left{}
  Op.Arr.right{}
  Op.Arr.from{}
  Op.Arr.count{}
  Op.Arr.arr{}

def Op.Arr.op(x: Op.Arr) -> Nt.Op:
  match x:
    case Op.Arr.left{}: Nt.Op.left{}
    case Op.Arr.right{}: Nt.Op.right{}
    case Op.Arr.from{}: Nt.Op.from{}
    case Op.Arr.count{}: Nt.Op.count{}
    case Op.Arr.arr{}: Nt.Op.arr{}

type Op.Own is Data:
  Op.Own.share{}
  Op.Own.keep{}
  Op.Own.own{}
  Op.Own.fresh{}

def Op.Own.op(x: Op.Own) -> Nt.Op:
  match x:
    case Op.Own.share{}: Nt.Op.share{}
    case Op.Own.keep{}: Nt.Op.keep{}
    case Op.Own.own{}: Nt.Op.own{}
    case Op.Own.fresh{}: Nt.Op.fresh{}

def op.cat_elim(-G: Nt.Op -> Type, o: Nt.Op,
  h_tag: @+x: Op.Tag -> G(Op.Tag.op(x)),
  h_pck: @+x: Op.Pack -> G(Op.Pack.op(x)),
  h_prm: @+p: Nt.Prim -> G(Nt.Op.prim{p}),
  h_adr: @+x: Op.Addr -> G(Op.Addr.op(x)),
  h_ari: @+x: Op.Arith -> G(Op.Arith.op(x)),
  h_arr: @+x: Op.Arr -> G(Op.Arr.op(x)),
  h_own: @+x: Op.Own -> G(Op.Own.op(x))) -> G(o):
  match o:
    case Nt.Op.q1{}: h_tag(Op.Tag.q1{})
    case Nt.Op.label{}: h_tag(Op.Tag.label{})
    case Nt.Op.build{}: h_tag(Op.Tag.build{})
    case Nt.Op.odd{}: h_tag(Op.Tag.odd{})
    case Nt.Op.data{}: h_tag(Op.Tag.data{})
    case Nt.Op.move{}: h_tag(Op.Tag.move{})
    case Nt.Op.adr{}: h_tag(Op.Tag.adr{})
    case Nt.Op.fwd{}: h_tag(Op.Tag.fwd{})
    case Nt.Op.size{}: h_tag(Op.Tag.size{})
    case Nt.Op.succ{}: h_pck(Op.Pack.succ{})
    case Nt.Op.cons{}: h_pck(Op.Pack.cons{})
    case Nt.Op.snoc{}: h_pck(Op.Pack.snoc{})
    case Nt.Op.to_u32{}: h_pck(Op.Pack.to_u32{})
    case Nt.Op.prim{+p}: h_prm(p)
    case Nt.Op.plus{}: h_adr(Op.Addr.plus{})
    case Nt.Op.minus{}: h_adr(Op.Addr.minus{})
    case Nt.Op.at{}: h_adr(Op.Addr.at{})
    case Nt.Op.span{}: h_adr(Op.Addr.span{})
    case Nt.Op.slot{}: h_adr(Op.Addr.slot{})
    case Nt.Op.add{}: h_ari(Op.Arith.add{})
    case Nt.Op.sub{}: h_ari(Op.Arith.sub{})
    case Nt.Op.half{}: h_ari(Op.Arith.half{})
    case Nt.Op.words{}: h_ari(Op.Arith.words{})
    case Nt.Op.num{}: h_ari(Op.Arith.num{})
    case Nt.Op.mul{}: h_ari(Op.Arith.mul{})
    case Nt.Op.u32_of_num{}: h_ari(Op.Arith.u32_of_num{})
    case Nt.Op.left{}: h_arr(Op.Arr.left{})
    case Nt.Op.right{}: h_arr(Op.Arr.right{})
    case Nt.Op.from{}: h_arr(Op.Arr.from{})
    case Nt.Op.count{}: h_arr(Op.Arr.count{})
    case Nt.Op.arr{}: h_arr(Op.Arr.arr{})
    case Nt.Op.share{}: h_own(Op.Own.share{})
    case Nt.Op.keep{}: h_own(Op.Own.keep{})
    case Nt.Op.own{}: h_own(Op.Own.own{})
    case Nt.Op.fresh{}: h_own(Op.Own.fresh{})

# =========================================================================
# 7. Nt.Prim (30 constructors)
# 0:nat_add 1:nat_sub 2:nat_mul 3:nat_double 4:nat_pred 5:nat_div 6:nat_mod
# 7:u32_add 8:u32_sub 9:u32_mul 10:u32_div 11:u32_mod 12:u32_and 13:u32_or
# 14:u32_xor 15:u32_not 16:u32_inc 17:u32_shl 18:u32_shr 19:u32_shln
# 20:u32_shrn 21:u32_to_nat 22:u32_count 23:u32_from_nat 24:u32_fit
# 25:word_u32 26:word_nat 27:u32_word 28:word_tail 29:f32
# =========================================================================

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
  \{Nt.Prim.u32_inc: P.mask.f(Nat.is_eq(idx, 16n), R, f(Nt.Prim.u32_inc{}), d(Nt.Prim.u32_inc{}));
  \{Nt.Prim.u32_shl: P.mask.f(Nat.is_eq(idx, 17n), R, f(Nt.Prim.u32_shl{}), d(Nt.Prim.u32_shl{}));
  \{Nt.Prim.u32_shr: P.mask.f(Nat.is_eq(idx, 18n), R, f(Nt.Prim.u32_shr{}), d(Nt.Prim.u32_shr{}));
  \{Nt.Prim.u32_shln: P.mask.f(Nat.is_eq(idx, 19n), R, f(Nt.Prim.u32_shln{}), d(Nt.Prim.u32_shln{}));
  \{Nt.Prim.u32_shrn: P.mask.f(Nat.is_eq(idx, 20n), R, f(Nt.Prim.u32_shrn{}), d(Nt.Prim.u32_shrn{}));
  \{Nt.Prim.u32_to_nat: P.mask.f(Nat.is_eq(idx, 21n), R, f(Nt.Prim.u32_to_nat{}), d(Nt.Prim.u32_to_nat{}));
  \{Nt.Prim.u32_count: +c => P.mask.f(Nat.is_eq(idx, 22n), R, f(Nt.Prim.u32_count{c}), d(Nt.Prim.u32_count{c}));
  \{Nt.Prim.u32_from_nat: P.mask.f(Nat.is_eq(idx, 23n), R, f(Nt.Prim.u32_from_nat{}), d(Nt.Prim.u32_from_nat{}));
  \{Nt.Prim.u32_fit: +n => P.mask.f(Nat.is_eq(idx, 24n), R, f(Nt.Prim.u32_fit{n}), d(Nt.Prim.u32_fit{n}));
  \{Nt.Prim.word_u32: +n => P.mask.f(Nat.is_eq(idx, 25n), R, f(Nt.Prim.word_u32{n}), d(Nt.Prim.word_u32{n}));
  \{Nt.Prim.word_nat: +n => P.mask.f(Nat.is_eq(idx, 26n), R, f(Nt.Prim.word_nat{n}), d(Nt.Prim.word_nat{n}));
  \{Nt.Prim.u32_word: P.mask.f(Nat.is_eq(idx, 27n), R, f(Nt.Prim.u32_word{}), d(Nt.Prim.u32_word{}));
  \{Nt.Prim.word_tail: +n => P.mask.f(Nat.is_eq(idx, 28n), R, f(Nt.Prim.word_tail{n}), d(Nt.Prim.word_tail{n}));
  \{Nt.Prim.f32: +o => P.mask.f(Nat.is_eq(idx, 29n), R, f(Nt.Prim.f32{o}), d(Nt.Prim.f32{o})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Prim.HitF(idx: Nat, -R: Type, f: Nt.Prim -> R, G: Nt.Prim -> R -> Type) -> Type:
  match idx:
    case 0n: G(Nt.Prim.nat_add{}, f(Nt.Prim.nat_add{}))
    case 1n: G(Nt.Prim.nat_sub{}, f(Nt.Prim.nat_sub{}))
    case 2n: G(Nt.Prim.nat_mul{}, f(Nt.Prim.nat_mul{}))
    case 3n: G(Nt.Prim.nat_double{}, f(Nt.Prim.nat_double{}))
    case 4n: G(Nt.Prim.nat_pred{}, f(Nt.Prim.nat_pred{}))
    case 5n: G(Nt.Prim.nat_div{}, f(Nt.Prim.nat_div{}))
    case 6n: G(Nt.Prim.nat_mod{}, f(Nt.Prim.nat_mod{}))
    case 7n: G(Nt.Prim.u32_add{}, f(Nt.Prim.u32_add{}))
    case 8n: G(Nt.Prim.u32_sub{}, f(Nt.Prim.u32_sub{}))
    case 9n: G(Nt.Prim.u32_mul{}, f(Nt.Prim.u32_mul{}))
    case 10n: G(Nt.Prim.u32_div{}, f(Nt.Prim.u32_div{}))
    case 11n: G(Nt.Prim.u32_mod{}, f(Nt.Prim.u32_mod{}))
    case 12n: G(Nt.Prim.u32_and{}, f(Nt.Prim.u32_and{}))
    case 13n: G(Nt.Prim.u32_or{}, f(Nt.Prim.u32_or{}))
    case 14n: G(Nt.Prim.u32_xor{}, f(Nt.Prim.u32_xor{}))
    case 15n: G(Nt.Prim.u32_not{}, f(Nt.Prim.u32_not{}))
    case 16n: G(Nt.Prim.u32_inc{}, f(Nt.Prim.u32_inc{}))
    case 17n: G(Nt.Prim.u32_shl{}, f(Nt.Prim.u32_shl{}))
    case 18n: G(Nt.Prim.u32_shr{}, f(Nt.Prim.u32_shr{}))
    case 19n: G(Nt.Prim.u32_shln{}, f(Nt.Prim.u32_shln{}))
    case 20n: G(Nt.Prim.u32_shrn{}, f(Nt.Prim.u32_shrn{}))
    case 21n: G(Nt.Prim.u32_to_nat{}, f(Nt.Prim.u32_to_nat{}))
    case 22n: @+c: Nt.Count -> G(Nt.Prim.u32_count{c}, f(Nt.Prim.u32_count{c}))
    case 23n: G(Nt.Prim.u32_from_nat{}, f(Nt.Prim.u32_from_nat{}))
    case 24n: @+n: Nat -> G(Nt.Prim.u32_fit{n}, f(Nt.Prim.u32_fit{n}))
    case 25n: @+n: Nat -> G(Nt.Prim.word_u32{n}, f(Nt.Prim.word_u32{n}))
    case 26n: @+n: Nat -> G(Nt.Prim.word_nat{n}, f(Nt.Prim.word_nat{n}))
    case 27n: G(Nt.Prim.u32_word{}, f(Nt.Prim.u32_word{}))
    case 28n: @+n: Nat -> G(Nt.Prim.word_tail{n}, f(Nt.Prim.word_tail{n}))
    case 29n: @+o: F.Flo -> G(Nt.Prim.f32{o}, f(Nt.Prim.f32{o}))
    case _: Unit

def prim.at.f(+idx: Nat, -R: Type, p: Nt.Prim, -f: Nt.Prim -> R, -d: Nt.Prim -> R, -G: Nt.Prim -> R -> Type,
  hd: @+x: Nt.Prim -> G(x, d(x)),
  e: {prim.mask_f(idx, R, f, d) == prim.def_f(R, d) : Nt.Prim -> R},
  hit: Prim.HitF(idx, R, f, G)) -> G(p, f(p)):
  match p:
    case Nt.Prim.nat_add{}: P.at.f(idx, 0n, R, f(Nt.Prim.nat_add{}), d(Nt.Prim.nat_add{}), r => G(Nt.Prim.nat_add{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_add{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.nat_add{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.nat_sub{}: P.at.f(idx, 1n, R, f(Nt.Prim.nat_sub{}), d(Nt.Prim.nat_sub{}), r => G(Nt.Prim.nat_sub{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_sub{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.nat_sub{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.nat_mul{}: P.at.f(idx, 2n, R, f(Nt.Prim.nat_mul{}), d(Nt.Prim.nat_mul{}), r => G(Nt.Prim.nat_mul{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_mul{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.nat_mul{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.nat_double{}: P.at.f(idx, 3n, R, f(Nt.Prim.nat_double{}), d(Nt.Prim.nat_double{}), r => G(Nt.Prim.nat_double{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_double{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.nat_double{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.nat_pred{}: P.at.f(idx, 4n, R, f(Nt.Prim.nat_pred{}), d(Nt.Prim.nat_pred{}), r => G(Nt.Prim.nat_pred{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_pred{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.nat_pred{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.nat_div{}: P.at.f(idx, 5n, R, f(Nt.Prim.nat_div{}), d(Nt.Prim.nat_div{}), r => G(Nt.Prim.nat_div{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_div{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.nat_div{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.nat_mod{}: P.at.f(idx, 6n, R, f(Nt.Prim.nat_mod{}), d(Nt.Prim.nat_mod{}), r => G(Nt.Prim.nat_mod{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.nat_mod{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.nat_mod{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_add{}: P.at.f(idx, 7n, R, f(Nt.Prim.u32_add{}), d(Nt.Prim.u32_add{}), r => G(Nt.Prim.u32_add{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_add{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_add{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_sub{}: P.at.f(idx, 8n, R, f(Nt.Prim.u32_sub{}), d(Nt.Prim.u32_sub{}), r => G(Nt.Prim.u32_sub{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_sub{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_sub{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_mul{}: P.at.f(idx, 9n, R, f(Nt.Prim.u32_mul{}), d(Nt.Prim.u32_mul{}), r => G(Nt.Prim.u32_mul{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_mul{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_mul{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_div{}: P.at.f(idx, 10n, R, f(Nt.Prim.u32_div{}), d(Nt.Prim.u32_div{}), r => G(Nt.Prim.u32_div{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_div{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_div{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_mod{}: P.at.f(idx, 11n, R, f(Nt.Prim.u32_mod{}), d(Nt.Prim.u32_mod{}), r => G(Nt.Prim.u32_mod{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_mod{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_mod{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_and{}: P.at.f(idx, 12n, R, f(Nt.Prim.u32_and{}), d(Nt.Prim.u32_and{}), r => G(Nt.Prim.u32_and{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_and{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_and{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_or{}: P.at.f(idx, 13n, R, f(Nt.Prim.u32_or{}), d(Nt.Prim.u32_or{}), r => G(Nt.Prim.u32_or{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_or{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_or{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_xor{}: P.at.f(idx, 14n, R, f(Nt.Prim.u32_xor{}), d(Nt.Prim.u32_xor{}), r => G(Nt.Prim.u32_xor{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_xor{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_xor{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_not{}: P.at.f(idx, 15n, R, f(Nt.Prim.u32_not{}), d(Nt.Prim.u32_not{}), r => G(Nt.Prim.u32_not{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_not{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_not{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_inc{}: P.at.f(idx, 16n, R, f(Nt.Prim.u32_inc{}), d(Nt.Prim.u32_inc{}), r => G(Nt.Prim.u32_inc{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_inc{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_inc{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_shl{}: P.at.f(idx, 17n, R, f(Nt.Prim.u32_shl{}), d(Nt.Prim.u32_shl{}), r => G(Nt.Prim.u32_shl{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_shl{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_shl{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_shr{}: P.at.f(idx, 18n, R, f(Nt.Prim.u32_shr{}), d(Nt.Prim.u32_shr{}), r => G(Nt.Prim.u32_shr{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_shr{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_shr{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_shln{}: P.at.f(idx, 19n, R, f(Nt.Prim.u32_shln{}), d(Nt.Prim.u32_shln{}), r => G(Nt.Prim.u32_shln{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_shln{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_shln{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_shrn{}: P.at.f(idx, 20n, R, f(Nt.Prim.u32_shrn{}), d(Nt.Prim.u32_shrn{}), r => G(Nt.Prim.u32_shrn{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_shrn{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_shrn{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_to_nat{}: P.at.f(idx, 21n, R, f(Nt.Prim.u32_to_nat{}), d(Nt.Prim.u32_to_nat{}), r => G(Nt.Prim.u32_to_nat{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_to_nat{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_to_nat{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_count{+c}: P.at.f(idx, 22n, R, f(Nt.Prim.u32_count{c}), d(Nt.Prim.u32_count{c}), r => G(Nt.Prim.u32_count{c}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_count{c}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_count{c}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h(c))
    case Nt.Prim.u32_from_nat{}: P.at.f(idx, 23n, R, f(Nt.Prim.u32_from_nat{}), d(Nt.Prim.u32_from_nat{}), r => G(Nt.Prim.u32_from_nat{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_from_nat{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_from_nat{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.u32_fit{+n}: P.at.f(idx, 24n, R, f(Nt.Prim.u32_fit{n}), d(Nt.Prim.u32_fit{n}), r => G(Nt.Prim.u32_fit{n}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_fit{n}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_fit{n}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h(n))
    case Nt.Prim.word_u32{+n}: P.at.f(idx, 25n, R, f(Nt.Prim.word_u32{n}), d(Nt.Prim.word_u32{n}), r => G(Nt.Prim.word_u32{n}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.word_u32{n}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.word_u32{n}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h(n))
    case Nt.Prim.word_nat{+n}: P.at.f(idx, 26n, R, f(Nt.Prim.word_nat{n}), d(Nt.Prim.word_nat{n}), r => G(Nt.Prim.word_nat{n}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.word_nat{n}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.word_nat{n}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h(n))
    case Nt.Prim.u32_word{}: P.at.f(idx, 27n, R, f(Nt.Prim.u32_word{}), d(Nt.Prim.u32_word{}), r => G(Nt.Prim.u32_word{}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.u32_word{}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.u32_word{}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h)
    case Nt.Prim.word_tail{+n}: P.at.f(idx, 28n, R, f(Nt.Prim.word_tail{n}), d(Nt.Prim.word_tail{n}), r => G(Nt.Prim.word_tail{n}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.word_tail{n}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.word_tail{n}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h(n))
    case Nt.Prim.f32{+o}: P.at.f(idx, 29n, R, f(Nt.Prim.f32{o}), d(Nt.Prim.f32{o}), r => G(Nt.Prim.f32{o}, r), j => Prim.HitF(j, R, f, G), hd(Nt.Prim.f32{o}), Equal.cong(Nt.Prim -> R, R, g => g(Nt.Prim.f32{o}), prim.mask_f(idx, R, f, d), prim.def_f(R, d), e), hit, h => h(o))

def prim.at(+idx: Nat, p: Nt.Prim, -pr: Nt.Prim -> Bool, -G: Nt.Prim -> Type,
  +h: {pr(p) == True{} : Bool},
  e: {prim.mask_f(idx, Bool, pr, _ => False{}) == prim.def_f(Bool, _ => False{}) : Nt.Prim -> Bool},
  hit: Prim.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(p):
  prim.at.f(idx, Bool, p, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

# Category view on Nt.Prim (7 groups)
type Prim.NatBin is Data:
  Prim.NatBin.add{}
  Prim.NatBin.sub{}
  Prim.NatBin.mul{}
  Prim.NatBin.div{}
  Prim.NatBin.mod{}

def Prim.NatBin.prim(x: Prim.NatBin) -> Nt.Prim:
  match x:
    case Prim.NatBin.add{}: Nt.Prim.nat_add{}
    case Prim.NatBin.sub{}: Nt.Prim.nat_sub{}
    case Prim.NatBin.mul{}: Nt.Prim.nat_mul{}
    case Prim.NatBin.div{}: Nt.Prim.nat_div{}
    case Prim.NatBin.mod{}: Nt.Prim.nat_mod{}

type Prim.NatUn is Data:
  Prim.NatUn.double{}
  Prim.NatUn.pred{}

def Prim.NatUn.prim(x: Prim.NatUn) -> Nt.Prim:
  match x:
    case Prim.NatUn.double{}: Nt.Prim.nat_double{}
    case Prim.NatUn.pred{}: Nt.Prim.nat_pred{}

type Prim.U32Bin is Data:
  Prim.U32Bin.add{}
  Prim.U32Bin.sub{}
  Prim.U32Bin.mul{}
  Prim.U32Bin.div{}
  Prim.U32Bin.mod{}
  Prim.U32Bin.and{}
  Prim.U32Bin.or{}
  Prim.U32Bin.xor{}

def Prim.U32Bin.prim(x: Prim.U32Bin) -> Nt.Prim:
  match x:
    case Prim.U32Bin.add{}: Nt.Prim.u32_add{}
    case Prim.U32Bin.sub{}: Nt.Prim.u32_sub{}
    case Prim.U32Bin.mul{}: Nt.Prim.u32_mul{}
    case Prim.U32Bin.div{}: Nt.Prim.u32_div{}
    case Prim.U32Bin.mod{}: Nt.Prim.u32_mod{}
    case Prim.U32Bin.and{}: Nt.Prim.u32_and{}
    case Prim.U32Bin.or{}: Nt.Prim.u32_or{}
    case Prim.U32Bin.xor{}: Nt.Prim.u32_xor{}

type Prim.U32Un is Data:
  Prim.U32Un.not{}
  Prim.U32Un.inc{}
  Prim.U32Un.shl{}
  Prim.U32Un.shr{}
  Prim.U32Un.count{c: Nt.Count}

def Prim.U32Un.prim(x: Prim.U32Un) -> Nt.Prim:
  match x:
    case Prim.U32Un.not{}: Nt.Prim.u32_not{}
    case Prim.U32Un.inc{}: Nt.Prim.u32_inc{}
    case Prim.U32Un.shl{}: Nt.Prim.u32_shl{}
    case Prim.U32Un.shr{}: Nt.Prim.u32_shr{}
    case Prim.U32Un.count{c}: Nt.Prim.u32_count{c}

type Prim.U32Shift is Data:
  Prim.U32Shift.shln{}
  Prim.U32Shift.shrn{}

def Prim.U32Shift.prim(x: Prim.U32Shift) -> Nt.Prim:
  match x:
    case Prim.U32Shift.shln{}: Nt.Prim.u32_shln{}
    case Prim.U32Shift.shrn{}: Nt.Prim.u32_shrn{}

type Prim.Conv is Data:
  Prim.Conv.u32_to_nat{}
  Prim.Conv.u32_from_nat{}
  Prim.Conv.u32_fit{n: Nat}
  Prim.Conv.word_u32{n: Nat}
  Prim.Conv.word_nat{n: Nat}
  Prim.Conv.u32_word{}
  Prim.Conv.word_tail{n: Nat}

def Prim.Conv.prim(x: Prim.Conv) -> Nt.Prim:
  match x:
    case Prim.Conv.u32_to_nat{}: Nt.Prim.u32_to_nat{}
    case Prim.Conv.u32_from_nat{}: Nt.Prim.u32_from_nat{}
    case Prim.Conv.u32_fit{n}: Nt.Prim.u32_fit{n}
    case Prim.Conv.word_u32{n}: Nt.Prim.word_u32{n}
    case Prim.Conv.word_nat{n}: Nt.Prim.word_nat{n}
    case Prim.Conv.u32_word{}: Nt.Prim.u32_word{}
    case Prim.Conv.word_tail{n}: Nt.Prim.word_tail{n}

def prim.cat_elim(-G: Nt.Prim -> Type, p: Nt.Prim,
  h_nb: @+x: Prim.NatBin -> G(Prim.NatBin.prim(x)),
  h_nu: @+x: Prim.NatUn -> G(Prim.NatUn.prim(x)),
  h_ub: @+x: Prim.U32Bin -> G(Prim.U32Bin.prim(x)),
  h_uu: @+x: Prim.U32Un -> G(Prim.U32Un.prim(x)),
  h_sh: @+x: Prim.U32Shift -> G(Prim.U32Shift.prim(x)),
  h_cv: @+x: Prim.Conv -> G(Prim.Conv.prim(x)),
  h_fl: @+o: F.Flo -> G(Nt.Prim.f32{o})) -> G(p):
  match p:
    case Nt.Prim.nat_add{}: h_nb(Prim.NatBin.add{})
    case Nt.Prim.nat_sub{}: h_nb(Prim.NatBin.sub{})
    case Nt.Prim.nat_mul{}: h_nb(Prim.NatBin.mul{})
    case Nt.Prim.nat_div{}: h_nb(Prim.NatBin.div{})
    case Nt.Prim.nat_mod{}: h_nb(Prim.NatBin.mod{})
    case Nt.Prim.nat_double{}: h_nu(Prim.NatUn.double{})
    case Nt.Prim.nat_pred{}: h_nu(Prim.NatUn.pred{})
    case Nt.Prim.u32_add{}: h_ub(Prim.U32Bin.add{})
    case Nt.Prim.u32_sub{}: h_ub(Prim.U32Bin.sub{})
    case Nt.Prim.u32_mul{}: h_ub(Prim.U32Bin.mul{})
    case Nt.Prim.u32_div{}: h_ub(Prim.U32Bin.div{})
    case Nt.Prim.u32_mod{}: h_ub(Prim.U32Bin.mod{})
    case Nt.Prim.u32_and{}: h_ub(Prim.U32Bin.and{})
    case Nt.Prim.u32_or{}: h_ub(Prim.U32Bin.or{})
    case Nt.Prim.u32_xor{}: h_ub(Prim.U32Bin.xor{})
    case Nt.Prim.u32_not{}: h_uu(Prim.U32Un.not{})
    case Nt.Prim.u32_inc{}: h_uu(Prim.U32Un.inc{})
    case Nt.Prim.u32_shl{}: h_uu(Prim.U32Un.shl{})
    case Nt.Prim.u32_shr{}: h_uu(Prim.U32Un.shr{})
    case Nt.Prim.u32_count{+c}: h_uu(Prim.U32Un.count{c})
    case Nt.Prim.u32_shln{}: h_sh(Prim.U32Shift.shln{})
    case Nt.Prim.u32_shrn{}: h_sh(Prim.U32Shift.shrn{})
    case Nt.Prim.u32_to_nat{}: h_cv(Prim.Conv.u32_to_nat{})
    case Nt.Prim.u32_from_nat{}: h_cv(Prim.Conv.u32_from_nat{})
    case Nt.Prim.u32_fit{+n}: h_cv(Prim.Conv.u32_fit{n})
    case Nt.Prim.word_u32{+n}: h_cv(Prim.Conv.word_u32{n})
    case Nt.Prim.word_nat{+n}: h_cv(Prim.Conv.word_nat{n})
    case Nt.Prim.u32_word{}: h_cv(Prim.Conv.u32_word{})
    case Nt.Prim.word_tail{+n}: h_cv(Prim.Conv.word_tail{n})
    case Nt.Prim.f32{+o}: h_fl(o)
