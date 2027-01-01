# selection: the array functions with values of no term
# ======================================================
#
# A list of values that stands where one value must be is wrong in Flow, where the function looks
# at it.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_heap.bend as Hp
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
