# selection: the end of a turn
# ============================
#
# The last call of a turn gives its value v to Rt.done, which reads it as a request Do{req, k}
# or as a list of bytes, and puts these bytes past the cells. A value may be pairs where Flow
# means a constructor. Rt.strict reads them, when all have the quantity Q1. The fields go to
# fixed words of the memory (Rt.Strict.fields), so no new cell stays.
#
# The laws strict and byte are for the proof of the law ends, which is all that the runs need.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv

# What is read
# ------------

# the constructor c is a leaf of an array
def View.leaf(+c: Maybe<&2, Fl.View>) -> Bool:
  Bool.and(Nat.is_eq(1n, Sv.View.count(c)), Nt.Label.is(Sv.View.label(c), Sl.Name.leaf()))

# the fields of the constructor c, at most n; a leaf has none here
def Fields.open(+c: Maybe<&2, Fl.View>, n: Nat) -> Maybe<&2, Fl.Val>:
  Bool.pick(Maybe<&2, Fl.Val>, View.leaf(c), None{}, Fl.Fields.view(c, n))

# the fields that the pairs of v hold, at most n, as Fl.Val.fields, but only for pairs of the
# quantity Q1, and not for a leaf of an array: Rt.leaf would make a cell
def Strict.fields(n: Nat, v: Fl.Val) -> Maybe<&2, Fl.Val>:
  match n v:
    case _ Fl.Val.lab{k}:
      Fl.Fields.end(Sd.Name.is_eq(k, Pg.Program.name.unit()))
    case 1n+p Fl.Val.tup{Bk.Quan.Q1{}, a, b}:
      Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, Strict.fields(p, b))
    case n0 v0:
      Fields.open(Fl.Val.view(v0), n0)

# v as a constructor; odd{} for a value that is none
def Val.strict(v: Fl.Val) -> Fl.Val:
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b}:
      Fl.Norm.of(k, Strict.fields(15n, b))
    case _:
      Fl.Val.odd{Pg.Program.name.unit()}

# the byte that v is
def Val.byte(v: Fl.Val) -> Maybe<&2, Word(8n)>:
  Pg.Program.unword(8n, Fs.Val.term(v, False{}))

def Byte.word(b: Maybe<&2, Word(8n)>) -> Nt.Wd:
  match b:
    case Some{w}:
      Nt.Wd.word{8n, w}
    case None{}:
      Nt.Wd.none{}

# The memory
# ----------

# h with the words m for its memory
def Here.with(h: Ss.Here, m: List<&2, Nt.Wd>) -> Ss.Here:
  match h:
    case Ss.Here{_, r, g, new, old}:
      Ss.Here{m, r, g, new, old}

# there are words for one run of Rt.split, some of them past the room for cells
def Here.spare(x: Ss.Fix, h: Ss.Here) -> Data:
  match x h:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{_, +r, _, _, _}:
      Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r))

# the address a is past the words that such a run takes
def Here.past(h: Ss.Here, a: Nat) -> Data:
  match h:
    case Ss.Here{_, r, _, _, _}:
      Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), a)

# the k words at the address a are none that such a run writes: they are past those words, or between the fixed ones and the cells
def Here.apart(h: Ss.Here, +a: Nat, +k: Nat) -> Data:
  match h:
    case Ss.Here{_, +r, _, _, _}:
      Gc.Alt(Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), a), Gc.And(Gc.Le(24n, a), Gc.Le(Nat.add(k, a), Gc.Regs.hp(r))))

def past.apart(h: Ss.Here, -a: Nat, -k: Nat, p: Here.past(h, a)) -> Here.apart(h, a, k):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Inl{p}

# in the memory m the cells of h are as they were, and so are the k words at the address a; the
# flat arrays are good
def Here.keeps(h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat) -> Data:
  match h:
    case Ss.Here{+m0, _, +g, +new, +old}:
      Gc.And(Ah.Keeps(m0, new, old, m, new, old), Gc.And({Hp.Mem.words(k, m, a) == Hp.Mem.words(k, m0, a) : List<&2, Nt.Wd>}, Ah.Flats(m, Hp.Eng.max(g))))

# the fields of the constructor v are in the words from the address a on
def Here.fields(h: Ss.Here, v: Fl.Val, +m: List<&2, Nt.Wd>, a: Nat) -> Data:
  match h v:
    case Ss.Here{_, _, _, +new, +old} Fl.Val.ctor{_, vs}:
      Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, a)
    case _ _:
      Unit

# Rt.strict and Rt.byte
# ---------------------

# LAW: Rt.strict makes the constructor that v is, whose fields are at Strict.fields, or it
# gives odd{}. No cell stays, and hp is where it was
law strict:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: Ss.Here.live(x, h)
  for +spare: Here.spare(x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +a: Nat
  for +past: Here.past(h, a)
  for +k: Nat
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Rt.Rt.strict(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ss.Helper.run(x, n, Rt.Rt.strict(), [w], h) == Nt.Res.ret{Sv.Val.cell(Val.strict(v), Rt.Strict.fields(), False{}), Ss.Here.state(Here.with(h, m))} : Nt.Res},
      Gc.And(Here.keeps(h, m, a, k), Here.fields(h, Val.strict(v), m, Rt.Strict.fields())))))

# enough steps for Rt.byte
def Byte.steps(+x: Ss.Fix) -> Nat:
  Nat.add(64n, Ss.Helper.steps(x))

# LAW: Rt.byte gives the byte that v is, or none
law byte:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: Ss.Here.live(x, h)
  for +spare: Here.spare(x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +a: Nat
  for +past: Here.past(h, a)
  for +k: Nat
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Byte.steps(x), n, Ss.Helper.run(x, n, Rt.Rt.byte(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ss.Helper.run(x, n, Rt.Rt.byte(), [w], h) == Nt.Res.ret{Byte.word(Val.byte(v)), Ss.Here.state(Here.with(h, m))} : Nt.Res}, Here.keeps(h, m, a, k))))

# The end
# -------

# how many parts v has: a list has no more values than this
def Val.size(v: Fl.Val) -> Nat:
  match v:
    case Fl.Val.tup{_, a, b}:
      1n+Nat.add(Val.size(a), Val.size(b))
    case Fl.Val.ctor{_, vs}:
      1n+Val.size(vs)
    case Fl.Val.con{a, b}:
      1n+Nat.add(Val.size(a), Val.size(b))
    case _:
      0n

# enough steps to read v. Rt.ensure may grow the memory
def Done.steps(max: Nat, v: Fl.Val) -> Nat:
  Nat.add(Val.size(v), Nat.add(256n, Gc.Steps(max)))

# Reg.next holds the tree z
def Here.next(h: Ss.Here, z: Gc.Tree) -> Data:
  match h:
    case Ss.Here{+m, r, _, +new, +old}:
      Ah.Holds(z, m, new, old, Gc.Regs.next(r))

# the run r ends the turn as Flow does, with t. After a request the heap is there for the next
# turn, and Reg.next holds the function that takes the answer
def Ended(+x: Ss.Fix, t: Fs.Turn, +r: Nt.Res) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      Hp.Ex(Nt.State, s => Gc.And({r == Nt.Res.ret{Nt.Status.ok(), s} : Nt.Res}, {Nt.State.read(s) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}))
    case Fs.Turn.ask{+req, +k}:
      Hp.Ex(Ss.Here, h => Gc.And({r == Nt.Res.ret{Nt.Status.more(), Ss.Here.state(h)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(h)) == Some{req} : Maybe<&2, List<&2, Word(8n)>>},
        Gc.And(Ss.Here.live(x, h), Gc.And(Here.next(h, Re.Tree.of(k)), Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{})))))))
    case Fs.Turn.none{}:
      Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})
    case _:
      Empty

# there is no memory for the bytes: nothing is known of it then
def Ends.full(x: Ss.Fix, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}), {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool})

# LAW: Rt.done ends the turn as Flow does
law ends:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +v: Fl.Val
  for +good: Ss.T(Ss.Call.is_good(Ss.Call.done{v}))
  for +h: Ss.Here
  for +live: Ss.Here.tight(x, h)
  for +ws: List<&2, Nt.Wd>
  for +holds: Ss.Here.all(h, Ss.Call.trees(Ss.Call.done{v}), ws)
  for +asks: Ss.Call.asks(x, Ss.Call.done{v})
  for +o: Ss.Go
  for +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{v})} : Maybe<&2, Nt.Fn>}
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Done.steps(Ss.Fix.max(x), v), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x))), Gc.Alt(Ends.full(x, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x))),
    Ended(x, Fs.Val.turn(v), Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x)))))
