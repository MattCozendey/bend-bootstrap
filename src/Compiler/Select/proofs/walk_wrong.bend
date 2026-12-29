# selection: the array functions with values of no term
# ======================================================
#
# A list of values that stands where one value must be is wrong in Flow, where the function looks
# at it.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./walk_val.bend as W
import ./walk_flow.bend as Wf

def Wrong(+bs: List<&2, Fl.Block>, +t: Fl.Step) -> Data:
  Hp.Ex(Nat, m => {Fl.State.run(m, bs, t) == Fl.Step.wrong{} : Fl.Step})

def wrong.run(+j: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +u: Fl.Step, e: {Fl.State.run(j, bs, t) == u : Fl.Step}, w: Wrong(bs, u)) -> Wrong(bs, t):
  match w:
    case Tuple{+m, f}:
      (Nat.add(j, m), Equal.trans(Fl.Step, Fl.State.run(Nat.add(j, m), bs, t), Fl.State.run(m, bs, Fl.State.run(j, bs, t)), Fl.Step.wrong{}, Wf.run.add(j, m, bs, t), (%Equal.sym(Fl.Step, Fl.State.run(j, bs, t), u, e) : {Fl.State.run(m, bs, _) == Fl.Step.wrong{} : Fl.Step}; f)))

def E1(+a: Fl.Val, rest: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, rest}

def No(+v: Fl.Val) -> Data:
  {Fl.Val.is_term(v) == False{} : Bool}

def None.num(+v: Fl.Val) -> Data:
  {Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>}

# Each value
# ----------

def get.array(a: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(a)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(a, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}):
  match a:
    case Fl.Val.lab{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.lab{a1}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.rfl{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.rfl{}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.opq{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.opq{}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.tup{+a1, +a2, +a3}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.tup{a1, a2, a3}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.ctor{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.ctor{a1, a2}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.nat{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.nat{a1}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.word{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.word{a1, a2}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.u32{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.u32{a1}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.odd{+a1}:
      (1n, {==})
    case Fl.Val.fun{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.fun{a1, a2}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.exp{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(Fl.Val.exp{a1, a2}, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.nil{}:
      (1n, {==})
    case Fl.Val.con{+a1, +a2}:
      (1n, {==})

def get.flag(z: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(z)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}):
  match z:
    case Fl.Val.lab{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.lab{a1}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.rfl{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.rfl{}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.opq{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.opq{}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.tup{+a1, +a2, +a3}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.tup{a1, a2, a3}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.ctor{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.ctor{a1, a2}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.nat{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.nat{a1}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.word{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.word{a1, a2}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.u32{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.u32{a1}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.odd{+a1}:
      (5n, {==})
    case Fl.Val.fun{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.fun{a1, a2}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.exp{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.exp{a1, a2}, Fl.Val.nil{}))))), fs}}), h1)
    case Fl.Val.nil{}:
      (5n, {==})
    case Fl.Val.con{+a1, +a2}:
      (5n, {==})

def get.count(b: Bool, n: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +i: Fl.Val, +fs: List<&2, Fl.Frame>, h1: None.num(n)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.bool(b), Fl.Val.nil{}))))), fs}}):
  match b n:
    case True{} Fl.Val.lab{+a1}:
      (8n, {==})
    case True{} Fl.Val.rfl{}:
      (8n, {==})
    case True{} Fl.Val.opq{}:
      (8n, {==})
    case True{} Fl.Val.tup{+a1, +a2, +a3}:
      (8n, {==})
    case True{} Fl.Val.ctor{+a1, +a2}:
      (8n, {==})
    case True{} Fl.Val.nat{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.nat{a1}, E1(i, E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}), Nt.Number.nat{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{a1}}, None{}, h1))
    case True{} Fl.Val.word{+a1, +a2}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.word{a1, a2}, E1(i, E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}), Nt.Number.word{a1, a2}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{a1, a2}}, None{}, h1))
    case True{} Fl.Val.u32{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{a1}, E1(i, E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}), Nt.Number.u32{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{a1}}, None{}, h1))
    case True{} Fl.Val.odd{+a1}:
      (8n, {==})
    case True{} Fl.Val.fun{+a1, +a2}:
      (8n, {==})
    case True{} Fl.Val.exp{+a1, +a2}:
      (8n, {==})
    case True{} Fl.Val.nil{}:
      (8n, {==})
    case True{} Fl.Val.con{+a1, +a2}:
      (8n, {==})
    case False{} Fl.Val.lab{+a1}:
      (8n, {==})
    case False{} Fl.Val.rfl{}:
      (8n, {==})
    case False{} Fl.Val.opq{}:
      (8n, {==})
    case False{} Fl.Val.tup{+a1, +a2, +a3}:
      (8n, {==})
    case False{} Fl.Val.ctor{+a1, +a2}:
      (8n, {==})
    case False{} Fl.Val.nat{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.nat{a1}, E1(i, E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}), Nt.Number.nat{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{a1}}, None{}, h1))
    case False{} Fl.Val.word{+a1, +a2}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.word{a1, a2}, E1(i, E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}), Nt.Number.word{a1, a2}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{a1, a2}}, None{}, h1))
    case False{} Fl.Val.u32{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{a1}, E1(i, E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}), Nt.Number.u32{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{a1}}, None{}, h1))
    case False{} Fl.Val.odd{+a1}:
      (8n, {==})
    case False{} Fl.Val.fun{+a1, +a2}:
      (8n, {==})
    case False{} Fl.Val.exp{+a1, +a2}:
      (8n, {==})
    case False{} Fl.Val.nil{}:
      (8n, {==})
    case False{} Fl.Val.con{+a1, +a2}:
      (8n, {==})

def get.place(b: Bool, i: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +fs: List<&2, Fl.Frame>, h1: None.num(i)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(i, E1(Fl.Val.bool(b), Fl.Val.nil{}))))), fs}}):
  match b i:
    case True{} Fl.Val.lab{+a1}:
      (9n, {==})
    case True{} Fl.Val.rfl{}:
      (9n, {==})
    case True{} Fl.Val.opq{}:
      (9n, {==})
    case True{} Fl.Val.tup{+a1, +a2, +a3}:
      (9n, {==})
    case True{} Fl.Val.ctor{+a1, +a2}:
      (9n, {==})
    case True{} Fl.Val.nat{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.nat{a1}, E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}), Nt.Number.nat{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{a1}}, None{}, h1))
    case True{} Fl.Val.word{+a1, +a2}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.word{a1, a2}, E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}), Nt.Number.word{a1, a2}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{a1, a2}}, None{}, h1))
    case True{} Fl.Val.u32{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{a1}, E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}), Nt.Number.u32{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{a1}}, None{}, h1))
    case True{} Fl.Val.odd{+a1}:
      (9n, {==})
    case True{} Fl.Val.fun{+a1, +a2}:
      (9n, {==})
    case True{} Fl.Val.exp{+a1, +a2}:
      (9n, {==})
    case True{} Fl.Val.nil{}:
      (9n, {==})
    case True{} Fl.Val.con{+a1, +a2}:
      (9n, {==})
    case False{} Fl.Val.lab{+a1}:
      (9n, {==})
    case False{} Fl.Val.rfl{}:
      (9n, {==})
    case False{} Fl.Val.opq{}:
      (9n, {==})
    case False{} Fl.Val.tup{+a1, +a2, +a3}:
      (9n, {==})
    case False{} Fl.Val.ctor{+a1, +a2}:
      (9n, {==})
    case False{} Fl.Val.nat{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.nat{a1}, E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}), Nt.Number.nat{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{a1}}, None{}, h1))
    case False{} Fl.Val.word{+a1, +a2}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.word{a1, a2}, E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}), Nt.Number.word{a1, a2}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{a1, a2}}, None{}, h1))
    case False{} Fl.Val.u32{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{a1}, E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}), Nt.Number.u32{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{a1}}, None{}, h1))
    case False{} Fl.Val.odd{+a1}:
      (9n, {==})
    case False{} Fl.Val.fun{+a1, +a2}:
      (9n, {==})
    case False{} Fl.Val.exp{+a1, +a2}:
      (9n, {==})
    case False{} Fl.Val.nil{}:
      (9n, {==})
    case False{} Fl.Val.con{+a1, +a2}:
      (9n, {==})

def set.array(a: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(a)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(a, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}):
  match a:
    case Fl.Val.lab{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.lab{a1}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.rfl{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.rfl{}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.opq{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.opq{}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.tup{+a1, +a2, +a3}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.tup{a1, a2, a3}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.ctor{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.ctor{a1, a2}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.nat{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.nat{a1}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.word{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.word{a1, a2}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.u32{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.u32{a1}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.odd{+a1}:
      (1n, {==})
    case Fl.Val.fun{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.fun{a1, a2}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.exp{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(Fl.Val.exp{a1, a2}, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.nil{}:
      (1n, {==})
    case Fl.Val.con{+a1, +a2}:
      (1n, {==})

def set.flag(z: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(z)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}):
  match z:
    case Fl.Val.lab{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.lab{a1}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.rfl{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.rfl{}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.opq{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.opq{}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.tup{+a1, +a2, +a3}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.tup{a1, a2, a3}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.ctor{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.ctor{a1, a2}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.nat{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.nat{a1}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.word{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.word{a1, a2}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.u32{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.u32{a1}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.odd{+a1}:
      (5n, {==})
    case Fl.Val.fun{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.fun{a1, a2}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.exp{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.exp{a1, a2}, Fl.Val.nil{})))))), fs}}), h1)
    case Fl.Val.nil{}:
      (5n, {==})
    case Fl.Val.con{+a1, +a2}:
      (5n, {==})

def set.count(b: Bool, n: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +i: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: None.num(n)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.bool(b), Fl.Val.nil{})))))), fs}}):
  match b n:
    case True{} Fl.Val.lab{+a1}:
      (8n, {==})
    case True{} Fl.Val.rfl{}:
      (8n, {==})
    case True{} Fl.Val.opq{}:
      (8n, {==})
    case True{} Fl.Val.tup{+a1, +a2, +a3}:
      (8n, {==})
    case True{} Fl.Val.ctor{+a1, +a2}:
      (8n, {==})
    case True{} Fl.Val.nat{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.nat{a1}, E1(i, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}), Nt.Number.nat{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{a1}}, None{}, h1))
    case True{} Fl.Val.word{+a1, +a2}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.word{a1, a2}, E1(i, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}), Nt.Number.word{a1, a2}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{a1, a2}}, None{}, h1))
    case True{} Fl.Val.u32{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{a1}, E1(i, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}), Nt.Number.u32{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{a1}}, None{}, h1))
    case True{} Fl.Val.odd{+a1}:
      (8n, {==})
    case True{} Fl.Val.fun{+a1, +a2}:
      (8n, {==})
    case True{} Fl.Val.exp{+a1, +a2}:
      (8n, {==})
    case True{} Fl.Val.nil{}:
      (8n, {==})
    case True{} Fl.Val.con{+a1, +a2}:
      (8n, {==})
    case False{} Fl.Val.lab{+a1}:
      (8n, {==})
    case False{} Fl.Val.rfl{}:
      (8n, {==})
    case False{} Fl.Val.opq{}:
      (8n, {==})
    case False{} Fl.Val.tup{+a1, +a2, +a3}:
      (8n, {==})
    case False{} Fl.Val.ctor{+a1, +a2}:
      (8n, {==})
    case False{} Fl.Val.nat{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.nat{a1}, E1(i, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}), Nt.Number.nat{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{a1}}, None{}, h1))
    case False{} Fl.Val.word{+a1, +a2}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.word{a1, a2}, E1(i, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}), Nt.Number.word{a1, a2}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{a1, a2}}, None{}, h1))
    case False{} Fl.Val.u32{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{a1}, E1(i, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}), Nt.Number.u32{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{a1}}, None{}, h1))
    case False{} Fl.Val.odd{+a1}:
      (8n, {==})
    case False{} Fl.Val.fun{+a1, +a2}:
      (8n, {==})
    case False{} Fl.Val.exp{+a1, +a2}:
      (8n, {==})
    case False{} Fl.Val.nil{}:
      (8n, {==})
    case False{} Fl.Val.con{+a1, +a2}:
      (8n, {==})

def set.place(b: Bool, i: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: None.num(i)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(i, E1(v, E1(Fl.Val.bool(b), Fl.Val.nil{})))))), fs}}):
  match b i:
    case True{} Fl.Val.lab{+a1}:
      (9n, {==})
    case True{} Fl.Val.rfl{}:
      (9n, {==})
    case True{} Fl.Val.opq{}:
      (9n, {==})
    case True{} Fl.Val.tup{+a1, +a2, +a3}:
      (9n, {==})
    case True{} Fl.Val.ctor{+a1, +a2}:
      (9n, {==})
    case True{} Fl.Val.nat{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.nat{a1}, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}), Nt.Number.nat{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{a1}}, None{}, h1))
    case True{} Fl.Val.word{+a1, +a2}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.word{a1, a2}, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}), Nt.Number.word{a1, a2}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{a1, a2}}, None{}, h1))
    case True{} Fl.Val.u32{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{a1}, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}), Nt.Number.u32{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{a1}}, None{}, h1))
    case True{} Fl.Val.odd{+a1}:
      (9n, {==})
    case True{} Fl.Val.fun{+a1, +a2}:
      (9n, {==})
    case True{} Fl.Val.exp{+a1, +a2}:
      (9n, {==})
    case True{} Fl.Val.nil{}:
      (9n, {==})
    case True{} Fl.Val.con{+a1, +a2}:
      (9n, {==})
    case False{} Fl.Val.lab{+a1}:
      (9n, {==})
    case False{} Fl.Val.rfl{}:
      (9n, {==})
    case False{} Fl.Val.opq{}:
      (9n, {==})
    case False{} Fl.Val.tup{+a1, +a2, +a3}:
      (9n, {==})
    case False{} Fl.Val.ctor{+a1, +a2}:
      (9n, {==})
    case False{} Fl.Val.nat{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.nat{a1}, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}), Nt.Number.nat{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{a1}}, None{}, h1))
    case False{} Fl.Val.word{+a1, +a2}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.word{a1, a2}, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}), Nt.Number.word{a1, a2}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{a1, a2}}, None{}, h1))
    case False{} Fl.Val.u32{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{a1}, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}), Nt.Number.u32{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{a1}}, None{}, h1))
    case False{} Fl.Val.odd{+a1}:
      (9n, {==})
    case False{} Fl.Val.fun{+a1, +a2}:
      (9n, {==})
    case False{} Fl.Val.exp{+a1, +a2}:
      (9n, {==})
    case False{} Fl.Val.nil{}:
      (9n, {==})
    case False{} Fl.Val.con{+a1, +a2}:
      (9n, {==})

def size.array(a: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(a)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(a, Fl.Val.nil{})), fs}}):
  match a:
    case Fl.Val.lab{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.lab{a1}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.rfl{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.rfl{}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.opq{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.opq{}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.tup{+a1, +a2, +a3}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.tup{a1, a2, a3}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.ctor{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.ctor{a1, a2}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.nat{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.nat{a1}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.word{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.word{a1, a2}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.u32{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.u32{a1}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.odd{+a1}:
      (1n, {==})
    case Fl.Val.fun{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.fun{a1, a2}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.exp{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(Fl.Val.exp{a1, a2}, Fl.Val.nil{})), fs}}), h1)
    case Fl.Val.nil{}:
      (1n, {==})
    case Fl.Val.con{+a1, +a2}:
      (1n, {==})

def new.count(n: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: None.num(n)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(n, E1(v, Fl.Val.nil{}))), fs}}):
  match n:
    case Fl.Val.lab{+a1}:
      (1n, {==})
    case Fl.Val.rfl{}:
      (1n, {==})
    case Fl.Val.opq{}:
      (1n, {==})
    case Fl.Val.tup{+a1, +a2, +a3}:
      (1n, {==})
    case Fl.Val.ctor{+a1, +a2}:
      (1n, {==})
    case Fl.Val.nat{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{a1}, E1(v, Fl.Val.nil{}))), fs}}), Nt.Number.nat{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{a1}}, None{}, h1))
    case Fl.Val.word{+a1, +a2}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.word{a1, a2}, E1(v, Fl.Val.nil{}))), fs}}), Nt.Number.word{a1, a2}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{a1, a2}}, None{}, h1))
    case Fl.Val.u32{+a1}:
      K.none.some(Nt.Number, Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.u32{a1}, E1(v, Fl.Val.nil{}))), fs}}), Nt.Number.u32{a1}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{a1}}, None{}, h1))
    case Fl.Val.odd{+a1}:
      (1n, {==})
    case Fl.Val.fun{+a1, +a2}:
      (1n, {==})
    case Fl.Val.exp{+a1, +a2}:
      (1n, {==})
    case Fl.Val.nil{}:
      (1n, {==})
    case Fl.Val.con{+a1, +a2}:
      (1n, {==})

def new.zero(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}}):
  match v:
    case Fl.Val.lab{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.lab{a1}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.rfl{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.rfl{}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.opq{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.opq{}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.tup{+a1, +a2, +a3}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.tup{a1, a2, a3}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.ctor{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.ctor{a1, a2}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.nat{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.nat{a1}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.word{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.word{a1, a2}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.u32{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.u32{a1}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.odd{+a1}:
      (2n, {==})
    case Fl.Val.fun{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.fun{a1, a2}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.exp{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(Fl.Val.exp{a1, a2}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.nil{}:
      (2n, {==})
    case Fl.Val.con{+a1, +a2}:
      (2n, {==})

def new.more(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +p: Nat, +fs: List<&2, Fl.Frame>, h1: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}}):
  match v:
    case Fl.Val.lab{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.lab{a1}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.rfl{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.rfl{}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.opq{}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.opq{}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.tup{+a1, +a2, +a3}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.tup{a1, a2, a3}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.ctor{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.ctor{a1, a2}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.nat{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.nat{a1}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.word{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.word{a1, a2}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.u32{+a1}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.u32{a1}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.odd{+a1}:
      (2n, {==})
    case Fl.Val.fun{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.fun{a1, a2}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.exp{+a1, +a2}:
      K.ft(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(Fl.Val.exp{a1, a2}, Fl.Val.nil{}))), fs}}), h1)
    case Fl.Val.nil{}:
      (2n, {==})
    case Fl.Val.con{+a1, +a2}:
      (2n, {==})

def new.value(+n: Nat, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{n}, E1(v, Fl.Val.nil{}))), fs}}):
  match n:
    case 0n:
      new.zero(v, bs, h, l, r, ty, fs, h1)
    case 1n+(+p):
      new.more(v, bs, h, l, r, ty, p, fs, h1)

# The value to put
# ----------------

def put.go(b: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +i: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +lt: Wf.Lt(i, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +e: {Nat.is_lt(i, W.Size(p)) == b : Bool},
  low: Wf.Lt(i, W.Size(p)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, p)), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}), high: Wf.Lt(Nat.sub(i, W.Size(p)), W.Size(p)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(v, E1(Fl.Val.bool(Wf.is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}})) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(b), Fl.Val.nil{})))))), fs}}):
  match b:
    case True{}:
      +l1 = {K.lt.le(i, W.Size(p), e) : Wf.Lt(i, W.Size(p))}
      wrong.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, p)), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, Wf.set.low.n(bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, p, i, v, fs, find, f, Wf.fits.half(p, f), Wf.fits.lt(i, W.Size(1n+p), lt, f)), low(l1))
    case False{}:
      +l2 = {K.lt.not(i, W.Size(p), e) : W.T(Nat.is_le(W.Size(p), i))}
      +l3 = {Wf.rest.lt(i, W.Size(p), l2, lt) : Wf.Lt(Nat.sub(i, W.Size(p)), W.Size(p))}
      wrong.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(v, E1(Fl.Val.bool(Wf.is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}}, Wf.set.high.n(bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, p, i, v, fs, find, f, Wf.fits.half(p, f), Wf.fits.lt(i, W.Size(1n+p), lt, f), l2, Wf.fits.lt(Nat.sub(i, W.Size(p)), W.Size(p), l3, Wf.fits.half(p, f))), high(l3))

# LAW: an array gets no value of no term
def put(k: Nat, t: Lf.Leaf<Fl.Val>, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +i: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(k, t)), +lt: Wf.Lt(i, W.Size(k)), +f: W.Fits(W.Size(k)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +no: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(t), E1(W.Num(W.Size(k)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, k)), Fl.Val.nil{})))))), fs}}):
  match k t:
    case 0n Lf.Leaf.one{+e}:
      (3n, Wf.set.leaf.wrong(bs, h, l, r, e, ty, W.Num(W.Size(0n)), W.Num(i), v, Fl.Val.bool(Wf.is.low(i, 0n)), fs, no))
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      %Equal.sym(Bool, Wf.is.low(i, 1n+p), Nat.is_lt(i, W.Size(p)), Wf.z.eq(i, p)) : Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(_), Fl.Val.nil{})))))), fs}})
      put.go(Nat.is_lt(i, W.Size(p)), bs, h, l, r, p, x, y, i, v, ty, fs, lt, f, find, {==},
        lt2 => put(p, x, bs, h, l, r, i, v, ty, Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist), lt2, Wf.fits.half(p, f), find, no),
        lt2 => put(p, y, bs, h, l, r, Nat.sub(i, W.Size(p)), v, ty, Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}, K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist), lt2, Wf.fits.half(p, f), find, no))
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(0n)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, 0n)), Fl.Val.nil{})))))), fs}}), ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.one{e}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, 1n+p)), Fl.Val.nil{})))))), fs}}), ist)
