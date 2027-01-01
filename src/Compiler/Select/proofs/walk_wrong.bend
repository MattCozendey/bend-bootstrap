# selection: the array functions with values of no term
# ======================================================
#
# A list of values that stands where one value must be is wrong in Flow, where the function looks
# at it.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./walk_flow.bend as Wf
import ../../Flow/proofs/view.bend as Fv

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

def no.wrong(v: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, -st: Fl.Val -> Fl.Step, h1: No(v),
  ho: @+a: List<&2, Word(8n)> -> {Fl.State.run(k, bs, st(Fl.Val.odd{a})) == Fl.Step.wrong{} : Fl.Step},
  hn: {Fl.State.run(k, bs, st(Fl.Val.nil{})) == Fl.Step.wrong{} : Fl.Step},
  hc: @+a: Fl.Val -> @+b: Fl.Val -> {Fl.State.run(k, bs, st(Fl.Val.con{a, b})) == Fl.Step.wrong{} : Fl.Step}) -> Wrong(bs, st(v)):
  (k, Fv.val.nonterm.elim(v, u => {Fl.State.run(k, bs, st(u)) == Fl.Step.wrong{} : Fl.Step}, h1, ho, hn, hc))

def nonnum.wrong(v: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, -st: Fl.Val -> Fl.Step, h1: None.num(v),
  e: {Fv.val.sees(Fl.Step, Fv.val.mask_num(Fl.Step, u => Fl.State.run(k, bs, st(u)), _ => Fl.Step.wrong{})) == Fv.val.sees(Fl.Step, Fv.val.def_f(Fl.Step, _ => Fl.Step.wrong{})) : Fl.Val -> Fl.Step -> Type}) -> Wrong(bs, st(v)):
  (k, Fv.val.nonnum.f(Fl.Step, v, u => Fl.State.run(k, bs, st(u)), _ => Fl.Step.wrong{}, _ => r => {r == Fl.Step.wrong{} : Fl.Step}, h1, _ => {==}, e))

# Each value
# ----------

def get.array(a: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(a)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(a, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}):
  no.wrong(a, 1n, bs, u => Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(u, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def set.array(a: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(a)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(a, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}):
  no.wrong(a, 1n, bs, u => Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(u, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def size.array(a: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(a)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(a, Fl.Val.nil{})), fs}}):
  no.wrong(a, 1n, bs, u => Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(u, Fl.Val.nil{})), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def new.count(n: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: None.num(n)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(n, E1(v, Fl.Val.nil{}))), fs}}):
  nonnum.wrong(n, 1n, bs, u => Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(u, E1(v, Fl.Val.nil{}))), fs}}, h1, {==})

def new.zero(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}}):
  no.wrong(v, 2n, bs, u => Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(u, Fl.Val.nil{}))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def new.more(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +ty: Fl.Val, +p: Nat, +fs: List<&2, Fl.Frame>, h1: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}}):
  no.wrong(v, 2n, bs, u => Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(u, Fl.Val.nil{}))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def new.value(+n: Nat, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{n}, E1(v, Fl.Val.nil{}))), fs}}):
  match n:
    case 0n:
      new.zero(v, bs, h, l, ty, fs, h1)
    case 1n+(+p):
      new.more(v, bs, h, l, ty, p, fs, h1)

# The value to put
# ----------------
