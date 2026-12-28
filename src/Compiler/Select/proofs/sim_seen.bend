# selection: which constructor a word is
# =======================================
#
# The code that asks for a constructor looks at Exp.seen, which gives for a flat array a cell
# of the constructor that it stands for. So the tests say of each value what Flow says.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../../Shared/proofs/numop.bend as Q
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ./sim_node.bend as Nd
import ./sim_make.bend as Mk
import ../../../Shared/proofs/u32.bend as U321

# Numbers
# -------

def U32.low(u: U32) -> Bool:
  match u:
    case U32{WCon{b, _}}:
      b

def even.low(+n: Nat) -> {U32.low(U32.from_nat(Nat.double(n))) == False{} : Bool}:
  %Equal.sym(U32, U32.from_nat(Nat.double(n)), U32{Nu.from(32n, Nat.double(n))}, Nu.u32.from(Nat.double(n))) : {U32.low(_) == False{} : Bool}
  %Equal.sym(Word(32n), Nu.from(32n, Nat.double(n)), WCon{False{}, Nu.from(31n, n)}, Q.from.double(n, 31n)) : {U32.low(U32{_}) == False{} : Bool}
  {==}

def not.one(b: Bool, +u: U32, low: {U32.low(u) == False{} : Bool}, e: {U32.is_eq(u, 1) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      %low : {True{} == _ : Bool}
      %Equal.sym(U32, u, 1, U321.u32.eq(u, 1, e)) : {True{} == U32.low(_) : Bool}
      {==}
    case False{}:
      {==}

# Words
# -----

def Cell.leaf() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, 0n, False{}}

def Cell.node() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, 0n, False{}}

# the cell that the array w stands for, or w
def Tree.seen(w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.arr{_, _, 0n, uw1775}:
      Cell.leaf()
    case Nt.Wd.arr{_, _, 1n+_, uw1776}:
      Cell.node()
    case w0:
      w0

def Seen(t: Sl.Tree, w: Nt.Wd) -> Nt.Wd:
  match t:
    case Sl.Tree.none{}:
      w
    case _:
      Tree.seen(w)

def Wd.is_arr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.arr{_, _, _, _}:
      True{}
    case _:
      False{}

# the test for an array says if w is one
def Is.known(w: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.arr{}, w, Nt.Wd.none{}) == Some{Wd.is_arr(w)} : Maybe<&2, Bool>}

def one.is(u: U32, b: Bool, e: {U32.is_eq(u, 1) == b : Bool}) -> {Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.fit(Nt.Number.wd(Nt.Number.u32{u})), Some{Sl.Wd.of(Fl.Val.u32{1})}) == Some{b} : Maybe<&2, Bool>}:
  match u:
    case U32{+w}:
      Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, U32.is_eq(U32{w}, 1), b, e)

# what Exp.tree gives for the word x
def Run(+x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.arr{}, x, Some{Nt.Wd.none{}}), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, x, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), x)

def run.arr(k: Nat, +a: Nat, +s: Nat, +u: Bool) -> {Run(Some{Nt.Wd.arr{a, s, k, u}}) == Some{Tree.seen(Nt.Wd.arr{a, s, k, u})} : Maybe<&2, Nt.Wd>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.fit(Nt.Number.wd(Nt.Number.u32{U32.from_nat(Nat.double(Nt.Flat.size(p)))})), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{False{}},
        one.is(U32.from_nat(Nat.double(Nt.Flat.size(p))), False{}, not.one(U32.is_eq(U32.from_nat(Nat.double(Nt.Flat.size(p))), 1), U32.from_nat(Nat.double(Nt.Flat.size(p))), even.low(Nt.Flat.size(p)), {==}))) :
        {Nt.Exp.if.run(_, Some{Cell.leaf()}, Some{Cell.node()}) == Some{Cell.node()} : Maybe<&2, Nt.Wd>}
      {==}

def run.is(w: Nt.Wd, known: Is.known(w)) -> {Run(Some{w}) == Some{Tree.seen(w)} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.arr{+a, +s, +k, +uw1777}:
      run.arr(k, a, s, uw1777)
    case Nt.Wd.none{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.none{}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.none{}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.none{}}) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.hdr{+a, +b}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.hdr{a, b}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.hdr{a, b}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.hdr{a, b}}) == Some{Nt.Wd.hdr{a, b}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.fwd{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.fwd{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.fwd{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.fwd{a}}) == Some{Nt.Wd.fwd{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.adr{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.adr{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.adr{a}}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.num{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.num{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.num{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.num{a}}) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.slot{+a, +b}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.slot{a, b}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.slot{a, b}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.slot{a, b}}) == Some{Nt.Wd.slot{a, b}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.raw{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.raw{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.raw{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.raw{a}}) == Some{Nt.Wd.raw{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.flat{+a, +b}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.flat{a, b}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.flat{a, b}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.flat{a, b}}) == Some{Nt.Wd.flat{a, b}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.ptr{+a, +b, +c, +uw1778}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.ptr{a, b, c, uw1778}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.ptr{a, b, c, uw1778}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.ptr{a, b, c, uw1778}}) == Some{Nt.Wd.ptr{a, b, c, uw1778}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.ctor{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.ctor{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.ctor{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.ctor{a}}) == Some{Nt.Wd.ctor{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.odd{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.odd{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.odd{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.odd{a}}) == Some{Nt.Wd.odd{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.lab{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.lab{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.lab{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.lab{a}}) == Some{Nt.Wd.lab{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.rfl{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.rfl{}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.rfl{}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.rfl{}}) == Some{Nt.Wd.rfl{}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.opq{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.opq{}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.opq{}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.opq{}}) == Some{Nt.Wd.opq{}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.nil{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.nil{}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.nil{}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.nil{}}) == Some{Nt.Wd.nil{}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.nat{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.nat{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.nat{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.nat{a}}) == Some{Nt.Wd.nat{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.word{+a, +b}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.word{a, b}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.word{a, b}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.word{a, b}}) == Some{Nt.Wd.word{a, b}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.u32{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.u32{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.u32{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.u32{a}}) == Some{Nt.Wd.u32{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.fun{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.fun{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.fun{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.fun{a}}) == Some{Nt.Wd.fun{a}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Wd.exp{+a}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.arr{}, Nt.Wd.exp{a}, Nt.Wd.none{}), Some{False{}}, known) : {Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Exp.op.run(Nt.Op.count{}, Some{Nt.Wd.exp{a}}, Some{Nt.Wd.none{}}), Some{Sl.Wd.of(Fl.Val.u32{1})}), Some{Cell.leaf()}, Some{Cell.node()}), Some{Nt.Wd.exp{a}}) == Some{Nt.Wd.exp{a}} : Maybe<&2, Nt.Wd>}
      {==}

def seen.run(t: Sl.Tree, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +w: Nt.Wd, g: {Nt.Exp.run(e, ls, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, known: Is.known(w)) ->
  {Nt.Exp.run(Sl.Exp.seen(t, e), ls, m, gs, pages) == Some{Seen(t, w)} : Maybe<&2, Nt.Wd>}:
  match t:
    case Sl.Tree.none{}:
      g
    case Sl.Tree.leaf{}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(e, ls, m, gs, pages), Some{w}, g) : {Run(_) == Some{Tree.seen(w)} : Maybe<&2, Nt.Wd>}
      run.is(w, known)
    case Sl.Tree.node{}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(e, ls, m, gs, pages), Some{w}, g) : {Run(_) == Some{Tree.seen(w)} : Maybe<&2, Nt.Wd>}
      run.is(w, known)

# LAW: Exp.seen gives the word that the tests look at
def seen.exp(+t: Sl.Tree, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, known: Is.known(w)) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.seen(t, e), ls) == Some{Seen(t, w)} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      seen.run(t, e, ls, m, Gc.Regs.words(r), Hp.Eng.pages(g0), w, g, known)

# The words of a value
# --------------------

# w is the cell c, or an array that stands for the cell c0 of the name k
def Stands(+w: Nt.Wd, +c: Nt.Wd, +c0: Nt.Wd, +k: Maybe<&2, List<&2, Word(8n)>>) -> Data:
  Gc.Alt({w == c : Nt.Wd}, Hp.Ex(Nat, b => Hp.Ex(Nat, s => Hp.Ex(Nat, n => Hp.Ex(Bool, u => Gc.And({w == Nt.Wd.arr{b, s, n, u} : Nt.Wd}, Gc.And({Tree.seen(Nt.Wd.arr{b, s, n, u}) == c0 : Nt.Wd},
    Gc.Alt({k == Some{Sl.Name.leaf()} : Maybe<&2, List<&2, Word(8n)>>}, {k == Some{Sl.Name.node()} : Maybe<&2, List<&2, Word(8n)>>}))))))))

def some.name(+k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, e: {k == j : List<&2, Word(8n)>}) -> {Some{k} == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, x => Some{x}, k, j, e)

def cell.same(+k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +n: Nat, +m: Nat, e: {k == j : List<&2, Word(8n)>}, q: {n == m : Nat}) -> {Nt.Wd.ptr{Nt.Cell.ctor{j, m}, True{}, 0n, False{}} == Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, 0n, False{}} : Nt.Wd}:
  %Equal.sym(List<&2, Word(8n)>, k, j, e) : {Nt.Wd.ptr{Nt.Cell.ctor{j, m}, True{}, 0n, False{}} == Nt.Wd.ptr{Nt.Cell.ctor{_, n}, True{}, 0n, False{}} : Nt.Wd}
  %Equal.sym(Nat, n, m, q) : {Nt.Wd.ptr{Nt.Cell.ctor{j, m}, True{}, 0n, False{}} == Nt.Wd.ptr{Nt.Cell.ctor{j, _}, True{}, 0n, False{}} : Nt.Wd}
  {==}

def stands.at(t: Sl.Tree, a: Sv.Ad, +k: List<&2, Word(8n)>, +n: Nat, i: Mk.Is.of(t, k, n)) -> Stands(Sv.Ad.word(t, a, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, Sv.Ad.a(a), Sv.Ad.u(a)}), Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, Sv.Ad.a(a), Sv.Ad.u(a)}, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, 0n, False{}}, Some{k}):
  match t a i:
    case Sl.Tree.none{} Sv.Ad{_, _, _, _, _} _:
      Inl{{==}}
    case Sl.Tree.leaf{} Sv.Ad{+b, +s, +m, True{}, +u} Tuple{+e, q}:
      Inr{(b, (s, (0n, (u, ({==}, (cell.same(k, Sl.Name.leaf(), n, 1n, e, q), Inl{some.name(k, Sl.Name.leaf(), e)}))))))}
    case Sl.Tree.node{} Sv.Ad{+b, +s, +m, True{}, +u} Tuple{+e, q}:
      Inr{(b, (s, (1n+m, (u, ({==}, (cell.same(k, Sl.Name.node(), n, 2n, e, q), Inr{some.name(k, Sl.Name.node(), e)}))))))}
    case Sl.Tree.leaf{} Sv.Ad{_, _, _, False{}, _} _:
      Inl{{==}}
    case Sl.Tree.node{} Sv.Ad{_, _, _, False{}, _} _:
      Inl{{==}}

def stands.ctor(n: Nat, d: Bool, +k: List<&2, Word(8n)>, +xs: Gc.Tree, +a: Sv.Ad) -> Stands(Sv.Tree.word(Re.Ctor.tree(n, k, d, xs), a), Sv.Tree.cell(Re.Ctor.tree(n, k, d, xs), Sv.Ad.a(a), Sv.Ad.u(a)), Sv.Tree.cell(Re.Ctor.tree(n, k, d, xs), 0n, False{}), Some{k}):
  match n d:
    case 0n _:
      Inl{{==}}
    case 1n+(+p) True{}:
      stands.at(Sl.Tree.of(k, 1n+p), a, k, 1n+p, Mk.of(k, 1n+p))
    case 1n+(+p) False{}:
      Inl{{==}}

def stands.fun(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, +a: Sv.Ad, +k: Maybe<&2, List<&2, Word(8n)>>, one: @+d: Bool -> {Sv.Cell.word(t, d, a) == Nt.Wd.ptr{t, d, Sv.Ad.a(a), Sv.Ad.u(a)} : Nt.Wd}) -> Stands(Sv.Tree.word(Re.Held.tree(n, w, t, f, xs), a), Sv.Tree.cell(Re.Held.tree(n, w, t, f, xs), Sv.Ad.a(a), Sv.Ad.u(a)), Sv.Tree.cell(Re.Held.tree(n, w, t, f, xs), 0n, False{}), k):
  match n:
    case 0n:
      Inl{{==}}
    case 1n+_:
      Inl{one(False{})}

# LAW: the word of a value is its cell, or an array that stands for it
def stands(v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v))) -> Stands(Sv.Val.word(v, a), Sv.Val.cell(v, Sv.Ad.a(a), Sv.Ad.u(a)), Sv.Val.cell(v, 0n, False{}), Sv.View.label(Fl.Val.view(v))):
  match v:
    case Fl.Val.ctor{+k, +vs}:
      stands.ctor(Fl.Val.length(vs), Fl.Val.is_data(Fl.Val.ctor{k, vs}), k, Re.Val.tree(vs, True{}), a)
    case Fl.Val.fun{+f, +vs}:
      stands.fun(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), a, None{}, d => {==})
    case Fl.Val.exp{+f, +vs}:
      stands.fun(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), a, None{}, d => {==})
    case Fl.Val.lab{_}:
      Inl{{==}}
    case Fl.Val.rfl{}:
      Inl{{==}}
    case Fl.Val.opq{}:
      Inl{{==}}
    case Fl.Val.tup{_, _, _}:
      Inl{{==}}
    case Fl.Val.nat{_}:
      Inl{{==}}
    case Fl.Val.u32{U32{_}}:
      Inl{{==}}
    case Fl.Val.word{_, _}:
      Inl{{==}}
    case Fl.Val.odd{_}:
      Inl{{==}}
    case Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.con{+x, +y}:
      K.ff(Stands(Sv.Val.word(Fl.Val.con{x, y}, a), Sv.Val.cell(Fl.Val.con{x, y}, Sv.Ad.a(a), Sv.Ad.u(a)), Sv.Val.cell(Fl.Val.con{x, y}, 0n, False{}), Sv.View.label(Fl.Val.view(Fl.Val.con{x, y}))), term)

def Is.none(t: Sl.Tree) -> Bool:
  match t:
    case Sl.Tree.none{}:
      True{}
    case _:
      False{}

def whole.known(w: Nt.Wd, whole: Ss.T(Nd.Wd.is_whole(w))) -> Is.known(w):
  match w:
    case Nt.Wd.none{}:
      K.ff(Is.known(Nt.Wd.none{}), whole)
    case Nt.Wd.hdr{+a, +b}:
      K.ff(Is.known(Nt.Wd.hdr{a, b}), whole)
    case Nt.Wd.fwd{+a}:
      K.ff(Is.known(Nt.Wd.fwd{a}), whole)
    case Nt.Wd.adr{+a}:
      K.ff(Is.known(Nt.Wd.adr{a}), whole)
    case Nt.Wd.num{+a}:
      K.ff(Is.known(Nt.Wd.num{a}), whole)
    case Nt.Wd.slot{+a, +b}:
      K.ff(Is.known(Nt.Wd.slot{a, b}), whole)
    case Nt.Wd.raw{+a}:
      K.ff(Is.known(Nt.Wd.raw{a}), whole)
    case Nt.Wd.flat{+a, +b}:
      K.ff(Is.known(Nt.Wd.flat{a, b}), whole)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{+a, +b, +c, +uw1779}:
      K.ff(Is.known(Nt.Wd.arr{a, b, c, uw1779}), whole)

def whole.seen(w: Nt.Wd, whole: Ss.T(Nd.Wd.is_whole(w))) -> {Tree.seen(w) == w : Nt.Wd}:
  match w:
    case Nt.Wd.none{}:
      K.ff({Tree.seen(Nt.Wd.none{}) == Nt.Wd.none{} : Nt.Wd}, whole)
    case Nt.Wd.hdr{+a, +b}:
      K.ff({Tree.seen(Nt.Wd.hdr{a, b}) == Nt.Wd.hdr{a, b} : Nt.Wd}, whole)
    case Nt.Wd.fwd{+a}:
      K.ff({Tree.seen(Nt.Wd.fwd{a}) == Nt.Wd.fwd{a} : Nt.Wd}, whole)
    case Nt.Wd.adr{+a}:
      K.ff({Tree.seen(Nt.Wd.adr{a}) == Nt.Wd.adr{a} : Nt.Wd}, whole)
    case Nt.Wd.num{+a}:
      K.ff({Tree.seen(Nt.Wd.num{a}) == Nt.Wd.num{a} : Nt.Wd}, whole)
    case Nt.Wd.slot{+a, +b}:
      K.ff({Tree.seen(Nt.Wd.slot{a, b}) == Nt.Wd.slot{a, b} : Nt.Wd}, whole)
    case Nt.Wd.raw{+a}:
      K.ff({Tree.seen(Nt.Wd.raw{a}) == Nt.Wd.raw{a} : Nt.Wd}, whole)
    case Nt.Wd.flat{+a, +b}:
      K.ff({Tree.seen(Nt.Wd.flat{a, b}) == Nt.Wd.flat{a, b} : Nt.Wd}, whole)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{+a, +b, +c, +uw1780}:
      K.ff({Tree.seen(Nt.Wd.arr{a, b, c, uw1780}) == Nt.Wd.arr{a, b, c, uw1780} : Nt.Wd}, whole)

def cell.tree.known(z: Gc.Tree, +a: Nat, +u: Bool, whole: Ss.T(Nd.Is.whole(z))) -> Is.known(Sv.Tree.cell(z, a, u)):
  match z:
    case Gc.Tree.leaf{w}:
      whole.known(w, whole)
    case Gc.Tree.cell{_, _, _}:
      {==}
    case Gc.Tree.nil{}:
      K.ff(Is.known(Sv.Tree.cell(Gc.Tree.nil{}, a, False{})), whole)
    case Gc.Tree.con{+x, +y}:
      K.ff(Is.known(Sv.Tree.cell(Gc.Tree.con{x, y}, a, False{})), whole)

def cell.known(+v: Fl.Val, +a: Nat, +u: Bool, _: Ss.T(Fl.Val.is_term(v))) -> Is.known(Sv.Val.cell(v, a, u)):
  cell.tree.known(Re.Tree.of(v), a, u, Mk.tree.whole(v))

def cell.tree.seen(z: Gc.Tree, +a: Nat, +u: Bool, value: Ss.T(Nd.Is.whole(z))) -> {Tree.seen(Sv.Tree.cell(z, a, u)) == Sv.Tree.cell(z, a, u) : Nt.Wd}:
  match z:
    case Gc.Tree.leaf{w}:
      whole.seen(w, value)
    case Gc.Tree.cell{_, _, _}:
      {==}
    case Gc.Tree.nil{}:
      {==}
    case Gc.Tree.con{_, _}:
      {==}

def cell.seen(+v: Fl.Val, +a: Nat, +u: Bool) -> {Tree.seen(Sv.Val.cell(v, a, u)) == Sv.Val.cell(v, a, u) : Nt.Wd}:
  cell.tree.seen(Re.Tree.of(v), a, u, Mk.tree.whole(v))

# what holds for the cell that w stands for, and for an array when the test looks for another name
def seen.by(-P: @-w: Nt.Wd -> Data, t: Sl.Tree, +w: Nt.Wd, +c: Nt.Wd, +c0: Nt.Wd, +k: Maybe<&2, List<&2, Word(8n)>>, s: Stands(w, c, c0, k), same: {Tree.seen(c) == c : Nt.Wd}, one: P(c), two: P(c0),
  three: @+b: Nat -> @+s: Nat -> @+n: Nat -> @+u: Bool -> Gc.And({t == Sl.Tree.none{} : Sl.Tree}, Gc.Alt({k == Some{Sl.Name.leaf()} : Maybe<&2, List<&2, Word(8n)>>}, {k == Some{Sl.Name.node()} : Maybe<&2, List<&2, Word(8n)>>})) -> P(Nt.Wd.arr{b, s, n, u})) -> P(Seen(t, w)):
  match t s:
    case Sl.Tree.none{} Inl{e}:
      %Equal.sym(Nt.Wd, w, c, e) : P(_)
      one
    case Sl.Tree.none{} Inr{Tuple{+b, Tuple{+s, Tuple{+n, Tuple{+u, Tuple{e, Tuple{_, name}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{b, s, n, u}, e) : P(_)
      three(b, s, n, u, ({==}, name))
    case Sl.Tree.leaf{} Inl{e}:
      %Equal.sym(Nt.Wd, w, c, e) : P(Tree.seen(_))
      %Equal.sym(Nt.Wd, Tree.seen(c), c, same) : P(_)
      one
    case Sl.Tree.leaf{} Inr{Tuple{+b, Tuple{+s, Tuple{+n, Tuple{+u, Tuple{e, Tuple{q, name}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{b, s, n, u}, e) : P(Tree.seen(_))
      %Equal.sym(Nt.Wd, Tree.seen(Nt.Wd.arr{b, s, n, u}), c0, q) : P(_)
      two
    case Sl.Tree.node{} Inl{e}:
      %Equal.sym(Nt.Wd, w, c, e) : P(Tree.seen(_))
      %Equal.sym(Nt.Wd, Tree.seen(c), c, same) : P(_)
      one
    case Sl.Tree.node{} Inr{Tuple{+b, Tuple{+s, Tuple{+n, Tuple{+u, Tuple{e, Tuple{q, name}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{b, s, n, u}, e) : P(Tree.seen(_))
      %Equal.sym(Nt.Wd, Tree.seen(Nt.Wd.arr{b, s, n, u}), c0, q) : P(_)
      two

def no.name(+k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, e: {Nm.Name.same(j, k) == False{} : Bool}) -> {Sd.Name.is_eq(k, j) == False{} : Bool}:
  Np.name.sym(j, k, (%Np.same.is(j, k) : {_ == False{} : Bool}; e))

def named.none(b: Bool, c: Bool, +j: List<&2, Word(8n)>, e1: {Nm.Name.same(j, Sl.Name.leaf()) == b : Bool}, e2: {Nm.Name.same(j, Sl.Name.node()) == c : Bool}, e: {Sl.Tree.or(Sl.Tree.if(b, Sl.Tree.leaf{}), Sl.Tree.if(c, Sl.Tree.node{})) == Sl.Tree.none{} : Sl.Tree}) ->
  Gc.And({Sd.Name.is_eq(Sl.Name.leaf(), j) == False{} : Bool}, {Sd.Name.is_eq(Sl.Name.node(), j) == False{} : Bool}):
  match b c:
    case False{} False{}:
      (no.name(Sl.Name.leaf(), j, e1), no.name(Sl.Name.node(), j, e2))
    case True{} _:
      K.ft(Gc.And({Sd.Name.is_eq(Sl.Name.leaf(), j) == False{} : Bool}, {Sd.Name.is_eq(Sl.Name.node(), j) == False{} : Bool}), Equal.cong(Sl.Tree, Bool, t => Bool.not(Is.none(t)), Sl.Tree.leaf{}, Sl.Tree.none{}, e))
    case False{} True{}:
      K.ft(Gc.And({Sd.Name.is_eq(Sl.Name.leaf(), j) == False{} : Bool}, {Sd.Name.is_eq(Sl.Name.node(), j) == False{} : Bool}), Equal.cong(Sl.Tree, Bool, t => Bool.not(Is.none(t)), Sl.Tree.node{}, Sl.Tree.none{}, e))

# an array has none of the other names
def other.of(+k: Maybe<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, n: Gc.And({Sd.Name.is_eq(Sl.Name.leaf(), j) == False{} : Bool}, {Sd.Name.is_eq(Sl.Name.node(), j) == False{} : Bool}), h: Gc.Alt({k == Some{Sl.Name.leaf()} : Maybe<&2, List<&2, Word(8n)>>}, {k == Some{Sl.Name.node()} : Maybe<&2, List<&2, Word(8n)>>})) -> {Nt.Label.is(k, j) == False{} : Bool}:
  match n h:
    case Tuple{a, _} Inl{e}:
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, k, Some{Sl.Name.leaf()}, e) : {Nt.Label.is(_, j) == False{} : Bool}
      a
    case Tuple{_, b} Inr{e}:
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, k, Some{Sl.Name.node()}, e) : {Nt.Label.is(_, j) == False{} : Bool}
      b

def other(+k: Maybe<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, h: Gc.And({Sl.Tree.named(j) == Sl.Tree.none{} : Sl.Tree}, Gc.Alt({k == Some{Sl.Name.leaf()} : Maybe<&2, List<&2, Word(8n)>>}, {k == Some{Sl.Name.node()} : Maybe<&2, List<&2, Word(8n)>>}))) -> {Nt.Label.is(k, j) == False{} : Bool}:
  (e, n) = h
  other.of(k, j, named.none(Nm.Name.same(j, Sl.Name.leaf()), Nm.Name.same(j, Sl.Name.node()), j, {==}, {==}, e), n)

# LAW: the test Test.ctor says of the value v what Flow says
def test.ctor(+v: Fl.Val, +j: List<&2, Word(8n)>, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.ctor{j}, Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)} : Maybe<&2, Bool>}:
  seen.by(w => {Nt.Test.run(Nt.Test.ctor{j}, w, Nt.Wd.none{}) == Some{Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)} : Maybe<&2, Bool>}, Sl.Tree.named(j), Sv.Val.word(v, a), Sv.Val.cell(v, Sv.Ad.a(a), Sv.Ad.u(a)), Sv.Val.cell(v, 0n, False{}), Sv.View.label(Fl.Val.view(v)), stands(v, a, term), cell.seen(v, Sv.Ad.a(a), Sv.Ad.u(a)),
    Sv.test.ctor(v, j, Sv.Ad.a(a), Sv.Ad.u(a), term), Sv.test.ctor(v, j, 0n, False{}, term),
    b => s => n => u0 => h => (%Equal.sym(Bool, Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j), False{}, other(Sv.View.label(Fl.Val.view(v)), j, h)) : {Nt.Test.run(Nt.Test.ctor{j}, Nt.Wd.arr{b, s, n, u0}, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; {==}))

# LAW: the test Test.exact says of the value v what Flow says
def test.exact(+v: Fl.Val, +j: List<&2, Word(8n)>, +m: Nat, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.exact{j, m}, Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j), Nat.is_eq(m, Sv.View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}:
  seen.by(w => {Nt.Test.run(Nt.Test.exact{j, m}, w, Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j), Nat.is_eq(m, Sv.View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}, Sl.Tree.named(j), Sv.Val.word(v, a), Sv.Val.cell(v, Sv.Ad.a(a), Sv.Ad.u(a)), Sv.Val.cell(v, 0n, False{}), Sv.View.label(Fl.Val.view(v)), stands(v, a, term), cell.seen(v, Sv.Ad.a(a), Sv.Ad.u(a)),
    Sv.test.exact(v, j, m, Sv.Ad.a(a), Sv.Ad.u(a), term), Sv.test.exact(v, j, m, 0n, False{}, term),
    b => s => n => u0 => h => (%Equal.sym(Bool, Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j), False{}, other(Sv.View.label(Fl.Val.view(v)), j, h)) : {Nt.Test.run(Nt.Test.exact{j, m}, Nt.Wd.arr{b, s, n, u0}, Nt.Wd.none{}) == Some{Bool.and(_, Nat.is_eq(m, Sv.View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}; {==}))

# LAW: the test Test.count says of the value v what Flow says
def test.count(+v: Fl.Val, +j: List<&2, Word(8n)>, +m: Nat, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.count{j, m}, Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j), m, Sv.View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}:
  seen.by(w => {Nt.Test.run(Nt.Test.count{j, m}, w, Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j), m, Sv.View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}, Sl.Tree.named(j), Sv.Val.word(v, a), Sv.Val.cell(v, Sv.Ad.a(a), Sv.Ad.u(a)), Sv.Val.cell(v, 0n, False{}), Sv.View.label(Fl.Val.view(v)), stands(v, a, term), cell.seen(v, Sv.Ad.a(a), Sv.Ad.u(a)),
    Sv.test.count(v, j, m, Sv.Ad.a(a), Sv.Ad.u(a), term), Sv.test.count(v, j, m, 0n, False{}, term),
    b => s => n => u0 => h => (%Equal.sym(Bool, Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j), False{}, other(Sv.View.label(Fl.Val.view(v)), j, h)) : {Nt.Test.run(Nt.Test.count{j, m}, Nt.Wd.arr{b, s, n, u0}, Nt.Wd.none{}) == Nt.Test.count.if(_, m, Sv.View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}; {==}))

# LAW: the test for an array says if the word of v is one
def known(+v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v))) -> Is.known(Sv.Val.word(v, a)):
  seen.by(w => Is.known(w), Sl.Tree.none{}, Sv.Val.word(v, a), Sv.Val.cell(v, Sv.Ad.a(a), Sv.Ad.u(a)), Sv.Val.cell(v, 0n, False{}), Sv.View.label(Fl.Val.view(v)), stands(v, a, term), cell.seen(v, Sv.Ad.a(a), Sv.Ad.u(a)),
    cell.known(v, Sv.Ad.a(a), Sv.Ad.u(a), term), cell.known(v, 0n, False{}, term), b => s => n => u0 => _ => {==})
