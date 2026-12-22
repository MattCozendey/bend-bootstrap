# selection: the cases of a constructor
# =====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../Prims/proofs/kit.bend as Nm
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St

# One field
# ---------

# the tree of the field i
def tree.at(vs: Fl.Val, i: Nat, +u: Fl.Val, at: {Fl.Val.at(vs, i) == Some{u} : Maybe<&2, Fl.Val>}) -> {Hp.Tree.at(Re.Val.tree(vs, True{}), i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}:
  match vs i:
    case Fl.Val.con{+a1, _} 0n:
      Equal.cong(Fl.Val, Maybe<&2, Gc.Tree>, v => Some{Re.Tree.of(v)}, a1, u, K.some.inj(Fl.Val, a1, u, at))
    case Fl.Val.con{_, b1} 1n+j:
      tree.at(b1, j, u, at)
    case Fl.Val.lab{+k1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.lab{k1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.rfl{} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.rfl{}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.opq{} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.opq{}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.ctor{+k1, +vs1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.nat{+n1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.nat{n1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.u32{+u1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.u32{u1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.word{+n1, +w1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.word{n1, w1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.odd{+k1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.odd{k1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.fun{+f1, +vs1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.exp{+f1, +vs1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.nil{} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.nil{}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)

def at.lt(vs: Fl.Val, i: Nat, +u: Fl.Val, at: {Fl.Val.at(vs, i) == Some{u} : Maybe<&2, Fl.Val>}) -> Ss.T(Nat.is_lt(i, Fl.Val.length(vs))):
  match vs i:
    case Fl.Val.con{_, _} 0n:
      {==}
    case Fl.Val.con{_, b1} 1n+j:
      at.lt(b1, j, u, at)
    case Fl.Val.lab{+k1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.lab{k1}))), u, at)
    case Fl.Val.rfl{} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.rfl{}))), u, at)
    case Fl.Val.opq{} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.opq{}))), u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.tup{q1, a1, b1}))), u, at)
    case Fl.Val.ctor{+k1, +vs1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.ctor{k1, vs1}))), u, at)
    case Fl.Val.nat{+n1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.nat{n1}))), u, at)
    case Fl.Val.u32{+u1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.u32{u1}))), u, at)
    case Fl.Val.word{+n1, +w1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.word{n1, w1}))), u, at)
    case Fl.Val.odd{+k1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.odd{k1}))), u, at)
    case Fl.Val.fun{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.fun{f1, vs1}))), u, at)
    case Fl.Val.exp{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.exp{f1, vs1}))), u, at)
    case Fl.Val.nil{} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.nil{}))), u, at)

# e, a constructor of the name j with the word w, gives its field i
def Field(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +u: Fl.Val) -> Data:
  Se.Evals(Nt.Exp.field{j, e, i}, Re.Tree.of(u), ls, h)

# the field i of the constructor w
def Field.of(h: Ss.Here, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  match h:
    case Ss.Here{ms, _, +g0, _, _}:
      Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i)

def field.run(h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, l: Ss.T(Nt.Label.is(Nt.Wd.label(w), j)), c: Ss.T(Nat.is_lt(i, Nt.Wd.count(w)))) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, e, i}, ls) == Field.of(h, w, i) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(ms, r, g0), e, ls), Some{w}, g) : {Nt.Exp.field.run(ms, Hp.Eng.pages(g0), j, _, i) == Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Bool, Nt.Label.is(Nt.Wd.label(w), j) && Nat.is_lt(i, Nt.Wd.count(w)), True{}, K.and.i(Nt.Label.is(Nt.Wd.label(w), j), Nat.is_lt(i, Nt.Wd.count(w)), l, c)) :
        {Nt.Exp.field.if(_, ms, Hp.Eng.pages(g0), w, i) == Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      {==}

# from a cell, it is a load
def field.load(h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.ptr{t, d, a}} : Maybe<&2, Nt.Wd>}) ->
  {Field.of(h, Nt.Wd.ptr{t, d, a}, i) == Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(ms, r, g0), e, ls), Some{Nt.Wd.ptr{t, d, a}}, g) :
        {Field.of(Ss.Here{ms, r, g0, new, old}, Nt.Wd.ptr{t, d, a}, i) == Nt.Exp.load.run(ms, Hp.Eng.pages(g0), _, i) : Maybe<&2, Nt.Wd>}
      {==}

def View.fields(c: Maybe<&2, Fl.View>) -> Fl.Val:
  match c:
    case Some{Fl.View{_, vs}}:
      vs
    case None{}:
      Fl.Val.nil{}

# the fields of v as Flow sees them
def Val.fields(v: Fl.Val) -> Fl.Val:
  View.fields(Fl.Val.view(v))

def Is.cell(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _}:
      True{}
    case _:
      False{}

def part.of(w: Nt.Wd, +ms: List<&2, Nt.Wd>, +pages: Nat, +i: Nat, +y: Nt.Wd, e: {Nt.Wd.part(w, i) == Some{y} : Maybe<&2, Nt.Wd>}, s: {Is.cell(w) == False{} : Bool}) -> {Nt.Exp.field.if(True{}, ms, pages, w, i) == Some{y} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{+t1, +d1, +a1}:
      K.ft({Nt.Exp.field.if(True{}, ms, pages, Nt.Wd.ptr{t1, d1, a1}, i) == Some{y} : Maybe<&2, Nt.Wd>}, s)
    case Nt.Wd.ctor{_}:
      e
    case Nt.Wd.odd{_}:
      e
    case Nt.Wd.lab{_}:
      e
    case Nt.Wd.rfl{}:
      e
    case Nt.Wd.opq{}:
      e
    case Nt.Wd.nil{}:
      e
    case Nt.Wd.nat{_}:
      e
    case Nt.Wd.word{_, _}:
      e
    case Nt.Wd.u32{_}:
      e
    case Nt.Wd.fun{_}:
      e
    case Nt.Wd.exp{_}:
      e
    case Nt.Wd.none{}:
      e
    case Nt.Wd.hdr{_, _}:
      e
    case Nt.Wd.fwd{_}:
      e
    case Nt.Wd.adr{_}:
      e
    case Nt.Wd.num{_}:
      e
    case Nt.Wd.slot{_, _}:
      e
    case Nt.Wd.raw{_}:
      e

def part.eq(h: Ss.Here, +w: Nt.Wd, +i: Nat, +y: Nt.Wd, e: {Nt.Wd.part(w, i) == Some{y} : Maybe<&2, Nt.Wd>}, s: {Is.cell(w) == False{} : Bool}) -> {Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      part.of(w, ms, Hp.Eng.pages(g0), i, y, e, s)
