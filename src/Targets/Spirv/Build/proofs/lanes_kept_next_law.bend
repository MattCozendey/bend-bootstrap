# Kept.next.law
# =============
#
# The proof of the law of ./lanes_kept_next.bend. open.law of ./lane_law.bend says where the run comes to, and by which functions. kept of ./lanes_kept_rule.bend says that a run that keeps the rule comes to some call, or to the end, but not that it is the same one.
# It is: both are one run, and ./lane_live.bend takes the run with the rule over each function on the way of the other. On this way is no call but the last function: ./lane_out_names.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_pass.bend as Cp
import ../../../../Compiler/Native/proofs/checked_hits.bend as Ch
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./seen_law/lanes_block.bend as Wb
import ./lanes_last.bend as La
import ./lane_law.bend as Ll
import ./lane_live.bend as Lv
import ./lane_named.bend as Nm
import ./lane_out_names.bend as On
import ./lane_twice.bend as Tw
import ./lanes_block.bend as Bl
import ./lanes_kept_next.bend as Kn
import ./lanes_kept_rule.bend as Kr
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./wrong_near.bend as Wn

def Fs(+x: Ss.Fix) -> List<&2, Nt.Fun>:
  Bl.Lane.fs(x)

def St(+p: Bl.Where, +h: Ss.Here) -> Nt.State:
  Bl.Lane.state(p, h)

def Has(+x: Ss.Fix, +f: Nt.Fn) -> Bool:
  Tu.Fns.has(N.Fns(Ss.Fix.bs(x)), f)

# the stop of the run with the rule is a call, and as far as the law of this run says
def Free(a: Lv.Aim, +n: Nat, +x: Ss.Fix) -> Data:
  match a:
    case Lv.Aim.go{P.Stop{+j, +f, _, _}}:
      Gc.And(Wb.Far(n, j), {Has(x, f) == True{} : Bool})
    case Lv.Aim.end{_}:
      Unit

# No stop before the last function
# --------------------------------

def miss.name(-G: Type, +n: Nat, +x: Ss.Fix, +j: Nat, +f: Nt.Fn, h: Gc.And(Wb.Far(n, j), {Has(x, f) == True{} : Bool}), +no: {Has(x, f) == False{} : Bool}) -> G:
  (_, yes) = h
  K.ft(G, Equal.trans(Bool, True{}, Has(x, f), False{}, Equal.sym(Bool, Has(x, f), True{}, yes), no))

def is.zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def no.next(-G: Type, j: Nat, e: {1n+j == j : Nat}) -> G:
  match j:
    case 0n:
      K.ff(G, Equal.cong(Nat, Bool, k => is.zero(k), 1n, 0n, e))
    case 1n+(+p):
      no.next(G, p, Equal.cong(Nat, Nat, k => less(k), 2n+p, 1n+p, e))

def miss.two.far(-G: Type, +j: Nat, h: Wb.Far(2n+j, j)) -> G:
  match h:
    case Inl{e}:
      no.next(G, j, Equal.cong(Nat, Nat, k => less(k), 2n+j, 1n+j, e))
    case Inr{e}:
      no.next(G, j, Equal.sym(Nat, j, 1n+j, Equal.cong(Nat, Nat, k => less(less(k)), 2n+j, 3n+j, e)))

def miss.two(-G: Type, +x: Ss.Fix, +n: Nat, +j: Nat, +f: Nt.Fn, +en: {n == 2n+j : Nat}, h: Gc.And(Wb.Far(n, j), {Has(x, f) == True{} : Bool})) -> G:
  (far, _) = h
  miss.two.far(G, j, (%en : Wb.Far(_, j); far))

def free.at(+a: Lv.Aim, +n: Nat, +x: Ss.Fix, +j: Nat, +f: Nt.Fn, +us: Bl.Words(), +t: Nt.State, e: {a == Lv.Aim.go{P.Stop{j, f, us, t}} : Lv.Aim}, h: Free(a, n, x)) -> Gc.And(Wb.Far(n, j), {Has(x, f) == True{} : Bool}):
  (%e : Free(_, n, x); h)

# One function of the way
# -----------------------

def one.code(+f: Maybe<&2, Nt.Ins>, +b: Nt.Ins, +c: Nt.Ins, eb: {f == Some{b} : Maybe<&2, Nt.Ins>}, ec: {f == Some{c} : Maybe<&2, Nt.Ins>}) -> {b == c : Nt.Ins}:
  K.some.inj(Nt.Ins, b, c, Equal.trans(Maybe<&2, Nt.Ins>, Some{b}, f, Some{c}, Equal.sym(Maybe<&2, Nt.Ins>, f, Some{b}, eb), ec))

# f comes, it has the code c, and the run with the rule does not stop there
def goes(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +n: Nat, +j: Nat, +f: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +c: Nt.Ins, at: Lv.At(q, a, j, f, us, t, Fs(x)), +cd: Bl.Code.is(x, f, us, c), no: Gc.And(Wb.Far(n, j), {Has(x, f) == True{} : Bool}) -> Empty, fr: Free(a, n, x)) -> Lv.Live(q, a, j, c, us, t, Fs(x)):
  match at:
    case Tuple{+b, Tuple{eb, Inl{e}}}:
      Empty.absurd(Lv.Live(q, a, j, c, us, t, Fs(x)), no(free.at(a, n, x, j, f, us, t, e, fr)))
    case Tuple{+b, Tuple{eb, Inr{l}}}:
      %one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f), List.length(&2, Nt.Wd, us)), b, c, Hc.up(q, Fs(x), f, List.length(&2, Nt.Wd, us), b, eb), cd) : Lv.Live(q, a, j, _, us, t, Fs(x))
      l

# f comes, and from its code c the run passes g
def enters(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +j: Nat, +f: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +c: Nt.Ins, +g: P.Stop, at: Lv.At(q, a, j, f, us, t, Fs(x)), +cd: Bl.Code.is(x, f, us, c), k: Pc.Passes(q, j, c, us, t, Fs(x), g)) -> Pc.Enter(q, j, f, us, t, Fs(x), g, b => Pc.Passes(q, j, b, us, t, Fs(x), g)):
  (+b, (+eb, _)) = at
  (b, (eb, (False{}, (%Equal.sym(Nt.Ins, b, c, one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f), List.length(&2, Nt.Wd, us)), b, c, Hc.up(q, Fs(x), f, List.length(&2, Nt.Wd, us), b, eb), cd)) : Pc.Passes(q, j, _, us, t, Fs(x), g); k))))

# The way over the collector
# --------------------------

def CodeC(+x: Ss.Fix, +us: Bl.Words(), +ws: Bl.Words(), +c: Nt.Ins) -> Data:
  Bl.Code.is(x, Tw.Collector(ws), us, c)

def once.on(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +n: Nat, +c: Nt.Ins, +ws: Bl.Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +c1: Nt.Ins, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +l: Lv.Live(q, a, n, c, ws, s, Fs(x)), w: Tw.Once(Fs(x), n, c, ws, s, j, f1, us, t), +cd: Bl.Code.is(x, f1, us, c1), fr: Free(a, n, x)) ->
  Lv.Live(q, a, j, c1, us, t, Fs(x)):
  ((_, +ef), ((_, +few), +er)) = w
  goes(q, a, x, n, j, f1, us, t, c1, Lv.on(q, a, n, c, ws, s, Fs(x), j, f1, us, t, l, er), cd, h => miss.name(Empty, n, x, j, f1, h, (%Equal.sym(Nt.Fn, f1, Tw.Collector(ws), ef) : {Has(x, _) == False{} : Bool}; On.collector(x, List.length(&2, Nt.Wd, ws), fine, lanes, few))), fr)

def once.back(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +n: Nat, +c: Nt.Ins, +ws: Bl.Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +c1: Nt.Ins, +g: P.Stop, +l: Lv.Live(q, a, n, c, ws, s, Fs(x)), w: Tw.Once(Fs(x), n, c, ws, s, j, f1, us, t), +cd: Bl.Code.is(x, f1, us, c1), k: Pc.Passes(q, j, c1, us, t, Fs(x), g)) ->
  Pc.Passes(q, n, c, ws, s, Fs(x), g):
  (_, (_, +er)) = w
  Lv.back(q, a, n, c, ws, s, Fs(x), j, f1, us, t, g, l, er, enters(q, a, x, j, f1, us, t, c1, g, Lv.on(q, a, n, c, ws, s, Fs(x), j, f1, us, t, l, er), cd, k))

def twice.on(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +n: Nat, +f: Nt.Fn, +c: Nt.Ins, +ws: Bl.Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +c1: Nt.Ins, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +l: Lv.Live(q, a, n, c, ws, s, Fs(x)), w: Tw.Twice(Fs(x), n, f, c, ws, s, j, f1, us, t), +cd: Bl.Code.is(x, f1, us, c1), +fr: Free(a, n, x)) ->
  Lv.Live(q, a, j, c1, us, t, Fs(x)):
  (+vs, (+d, ((+en, +ef), (w1, (+ed, +er))))) = w
  goes(q, a, x, n, j, f1, us, t, c1, Lv.on(q, a, 1n+j, d, vs, s, Fs(x), j, f1, us, t, once.on(q, a, x, n, c, ws, s, 1n+j, Tw.Collector(ws), vs, s, d, fine, lanes, l, w1, ed, fr), (%ef : {Ho.run(1n+j, d, vs, s, Fs(x)) == Ho.tail(j, _, us, t) : Nt.Res}; er)), cd, h => miss.two(Empty, x, n, j, f1, en, h), fr)

def twice.back(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +n: Nat, +f: Nt.Fn, +c: Nt.Ins, +ws: Bl.Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +c1: Nt.Ins, +g: P.Stop, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +l: Lv.Live(q, a, n, c, ws, s, Fs(x)), w: Tw.Twice(Fs(x), n, f, c, ws, s, j, f1, us, t), +cd: Bl.Code.is(x, f1, us, c1), +fr: Free(a, n, x), k: Pc.Passes(q, j, c1, us, t, Fs(x), g)) ->
  Pc.Passes(q, n, c, ws, s, Fs(x), g):
  (+vs, (+d, ((_, +ef), (+w1, (+ed, +er))))) = w
  +l1 = {once.on(q, a, x, n, c, ws, s, 1n+j, Tw.Collector(ws), vs, s, d, fine, lanes, l, w1, ed, fr) : Lv.Live(q, a, 1n+j, d, vs, s, Fs(x))}
  +er1 = {(%ef : {Ho.run(1n+j, d, vs, s, Fs(x)) == Ho.tail(j, _, us, t) : Nt.Res}; er) : {Ho.run(1n+j, d, vs, s, Fs(x)) == Ho.tail(j, f1, us, t) : Nt.Res}}
  once.back(q, a, x, n, c, ws, s, 1n+j, Tw.Collector(ws), vs, s, d, g, l, w1, ed, Lv.back(q, a, 1n+j, d, vs, s, Fs(x), j, f1, us, t, g, l1, er1, enters(q, a, x, j, f1, us, t, c1, g, Lv.on(q, a, 1n+j, d, vs, s, Fs(x), j, f1, us, t, l1, er1), cd, k)))

# LEMMA: the run with the rule comes to the last function of the way
def without.on(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +p: Bl.Where, +n: Nat, +f: Nt.Fn, +ws: Bl.Words(), +h: Ss.Here, +c: Nt.Ins, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +k: Ss.Here, +c1: Nt.Ins, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +cd: Bl.Code.is(x, f, ws, c), l: Lv.Live(q, a, n, c, ws, St(p, h), Fs(x)), w: Bl.Without(x, p, n, f, ws, h, j, f1, us, k),
  +cd1: Bl.Code.is(x, f1, us, c1), +fr: Free(a, n, x)) -> Lv.Live(q, a, j, c1, us, St(p, k), Fs(x)):
  match w:
    case Inl{Tuple{en, Tuple{+ef, Tuple{+ew, eh}}}}:
      %en : Lv.Live(q, a, _, c1, us, St(p, k), Fs(x))
      %eh : Lv.Live(q, a, n, c1, us, St(p, _), Fs(x))
      %one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f1), List.length(&2, Nt.Wd, us)), c, c1, (%ef : Bl.Code.is(x, _, us, c); (%ew : Bl.Code.is(x, f, _, c); cd)), cd1) : Lv.Live(q, a, n, _, us, St(p, h), Fs(x))
      %ew : Lv.Live(q, a, n, c, _, St(p, h), Fs(x))
      l
    case Inr{Tuple{+c0, Tuple{cd0, Tuple{_, Inl{o}}}}}:
      once.on(q, a, x, n, c0, ws, St(p, h), j, f1, us, St(p, k), c1, fine, lanes, (%one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f), List.length(&2, Nt.Wd, ws)), c, c0, cd, cd0) : Lv.Live(q, a, n, _, ws, St(p, h), Fs(x)); l), o, cd1, fr)
    case Inr{Tuple{+c0, Tuple{cd0, Tuple{_, Inr{o}}}}}:
      twice.on(q, a, x, n, f, c0, ws, St(p, h), j, f1, us, St(p, k), c1, fine, lanes, (%one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f), List.length(&2, Nt.Wd, ws)), c, c0, cd, cd0) : Lv.Live(q, a, n, _, ws, St(p, h), Fs(x)); l), o, cd1, fr)

# LEMMA: and what it passes from there, it passes from the start
def without.back(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +p: Bl.Where, +n: Nat, +f: Nt.Fn, +ws: Bl.Words(), +h: Ss.Here, +c: Nt.Ins, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +k: Ss.Here, +c1: Nt.Ins, +g: P.Stop, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +cd: Bl.Code.is(x, f, ws, c), l: Lv.Live(q, a, n, c, ws, St(p, h), Fs(x)), w: Bl.Without(x, p, n, f, ws, h, j, f1, us, k),
  +cd1: Bl.Code.is(x, f1, us, c1), +fr: Free(a, n, x), ps: Pc.Passes(q, j, c1, us, St(p, k), Fs(x), g)) -> Pc.Passes(q, n, c, ws, St(p, h), Fs(x), g):
  match w:
    case Inl{Tuple{+en, Tuple{+ef, Tuple{+ew, +eh}}}}:
      %Equal.sym(Nat, n, j, en) : Pc.Passes(q, _, c, ws, St(p, h), Fs(x), g)
      %Equal.sym(Ss.Here, h, k, eh) : Pc.Passes(q, j, c, ws, St(p, _), Fs(x), g)
      %Equal.sym(Nt.Ins, c, c1, one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f1), List.length(&2, Nt.Wd, us)), c, c1, (%ef : Bl.Code.is(x, _, us, c); (%ew : Bl.Code.is(x, f, _, c); cd)), cd1)) : Pc.Passes(q, j, _, ws, St(p, k), Fs(x), g)
      %Equal.sym(Bl.Words(), ws, us, ew) : Pc.Passes(q, j, c1, _, St(p, k), Fs(x), g)
      ps
    case Inr{Tuple{+c0, Tuple{+cd0, Tuple{_, Inl{o}}}}}:
      %one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f), List.length(&2, Nt.Wd, ws)), c0, c, cd0, cd) : Pc.Passes(q, n, _, ws, St(p, h), Fs(x), g)
      once.back(q, a, x, n, c0, ws, St(p, h), j, f1, us, St(p, k), c1, g, (%one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f), List.length(&2, Nt.Wd, ws)), c, c0, cd, cd0) : Lv.Live(q, a, n, _, ws, St(p, h), Fs(x)); l), o, cd1, ps)
    case Inr{Tuple{+c0, Tuple{+cd0, Tuple{_, Inr{o}}}}}:
      %one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f), List.length(&2, Nt.Wd, ws)), c0, c, cd0, cd) : Pc.Passes(q, n, _, ws, St(p, h), Fs(x), g)
      twice.back(q, a, x, n, f, c0, ws, St(p, h), j, f1, us, St(p, k), c1, g, fine, lanes, (%one.code(Nt.Fun.code(Nt.Fun.find(Fs(x), f), List.length(&2, Nt.Wd, ws)), c, c0, cd, cd0) : Lv.Live(q, a, n, _, ws, St(p, h), Fs(x)); l), o, cd1, fr, ps)

# No call on the way
# ------------------

def Alone(+m: Nat, +x: Ss.Fix, +n: Nat, +f: Nt.Fn, +ws: Bl.Words(), +s: Nt.State, +e: Nt.Res) -> Data:
  Tu.Alone.run(m, N.Fns(Ss.Fix.bs(x)), x, n, f, ws, s, e)

def once.near(+x: Ss.Fix, +n: Nat, +f: Nt.Fn, +c: Nt.Ins, +ws: Bl.Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +m: Nat, +e: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +cd: Bl.Code.is(x, f, ws, c), w: Tw.Once(Fs(x), n, c, ws, s, j, f1, us, t), al: Alone(m, x, j, f1, us, t, e)) -> Alone(1n+m, x, n, f, ws, s, e):
  ((_, +ef), ((_, +few), +er)) = w
  (c, (j, (f1, (us, (t, (cd, (er, (Inl{(%Equal.sym(Nt.Fn, f1, Tw.Collector(ws), ef) : {Has(x, _) == False{} : Bool}; On.collector(x, List.length(&2, Nt.Wd, ws), fine, lanes, few))}, al))))))))

def sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def back.name(+ws: Bl.Words(), +vs: Bl.Words(), e: {List.length(&2, Nt.Wd, vs) == 2n+List.length(&2, Nt.Wd, ws) : Nat}) -> {Tw.Collector(ws) == Nt.Fn.rt{Sl.Rt.collect(Nat.sub(List.length(&2, Nt.Wd, vs), 2n))} : Nt.Fn}:
  %Equal.sym(Nat, List.length(&2, Nt.Wd, vs), 2n+List.length(&2, Nt.Wd, ws), e) : {Tw.Collector(ws) == Nt.Fn.rt{Sl.Rt.collect(Nat.sub(_, 2n))} : Nt.Fn}
  Equal.cong(Nat, Nt.Fn, k => Nt.Fn.rt{Sl.Rt.collect(k)}, List.length(&2, Nt.Wd, ws), Nat.sub(2n+List.length(&2, Nt.Wd, ws), 2n), Equal.sym(Nat, Nat.sub(List.length(&2, Nt.Wd, ws), 0n), List.length(&2, Nt.Wd, ws), sub.zero(List.length(&2, Nt.Wd, ws))))

def once.long(+fs: Tw.Funs(), +n: Nat, +c: Nt.Ins, +ws: Bl.Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +t: Nt.State, w: Tw.Once(fs, n, c, ws, s, j, f1, us, t)) -> {List.length(&2, Nt.Wd, us) == 2n+List.length(&2, Nt.Wd, ws) : Nat}:
  (_, ((e, _), _)) = w
  e

def twice.near(+x: Ss.Fix, +n: Nat, +f: Nt.Fn, +c: Nt.Ins, +ws: Bl.Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +m: Nat, +e: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +cd: Bl.Code.is(x, f, ws, c), w: Tw.Twice(Fs(x), n, f, c, ws, s, j, f1, us, t), al: Alone(m, x, j, f1, us, t, e)) -> Alone(2n+m, x, n, f, ws, s, e):
  (+vs, (+d, ((_, +ef), (+w1, (+ed, +er))))) = w
  once.near(x, n, f, c, ws, s, 1n+j, Tw.Collector(ws), vs, s, 1n+m, e, fine, lanes, cd, w1, (d, (j, (f1, (us, (t, (ed, ((%ef : {Ho.run(1n+j, d, vs, s, Fs(x)) == Ho.tail(j, _, us, t) : Nt.Res}; er), (Inr{back.name(ws, vs, once.long(Fs(x), n, c, ws, s, 1n+j, Tw.Collector(ws), vs, s, w1))}, al)))))))))

# LEMMA
def without.near(+x: Ss.Fix, +p: Bl.Where, +n: Nat, +f: Nt.Fn, +ws: Bl.Words(), +h: Ss.Here, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +k: Ss.Here, +m: Nat, +e: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), w: Bl.Without(x, p, n, f, ws, h, j, f1, us, k), al: Alone(m, x, j, f1, us, St(p, k), e)) -> Hp.Ex(Nat, m2 => Alone(m2, x, n, f, ws, St(p, h), e)):
  match w:
    case Inl{Tuple{+en, Tuple{+ef, Tuple{+ew, +eh}}}}:
      %Equal.sym(Nat, n, j, en) : Hp.Ex(Nat, m2 => Alone(m2, x, _, f, ws, St(p, h), e))
      %Equal.sym(Ss.Here, h, k, eh) : Hp.Ex(Nat, m2 => Alone(m2, x, j, f, ws, St(p, _), e))
      %Equal.sym(Nt.Fn, f, f1, ef) : Hp.Ex(Nat, m2 => Alone(m2, x, j, _, ws, St(p, k), e))
      %Equal.sym(Bl.Words(), ws, us, ew) : Hp.Ex(Nat, m2 => Alone(m2, x, j, f1, _, St(p, k), e))
      (m, al)
    case Inr{Tuple{+c0, Tuple{cd0, Tuple{_, Inl{o}}}}}:
      (1n+m, once.near(x, n, f, c0, ws, St(p, h), j, f1, us, St(p, k), m, e, fine, lanes, cd0, o, al))
    case Inr{Tuple{+c0, Tuple{cd0, Tuple{_, Inr{o}}}}}:
      (2n+m, twice.near(x, n, f, c0, ws, St(p, h), j, f1, us, St(p, k), m, e, fine, lanes, cd0, o, al))

# The next call
# -------------

# the run with the rule starts in the function f of the call
def Start(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Ins, c => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And(Bl.Code.is(x, f, ws, c), Lv.Live(q, a, n, c, ws, St(p, h), Fs(x))))))

def In(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +f: Nt.Fn, +ws: Bl.Words()) -> Data:
  Hp.Ex(Nt.Ins, c => Gc.And(Bl.Code.is(x, f, ws, c), Lv.Live(q, a, n, c, ws, St(p, h), Fs(x))))

def start.in(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +f: Nt.Fn, +e: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, s: Start(q, a, x, p, h, n, o, ws)) -> In(q, a, x, p, h, n, f, ws):
  (+f0, (+c, (e0, (cd, l)))) = s
  %K.some.inj(Nt.Fn, f0, f, Equal.trans(Maybe<&2, Nt.Fn>, Some{f0}, Ss.Go.fn(o), Some{f}, Equal.sym(Maybe<&2, Nt.Fn>, Ss.Go.fn(o), Some{f0}, e0), e)) : In(q, a, x, p, h, n, _, ws)
  (c, (cd, l))

# the last function makes the call
def last.hop(+as: List<&2, Nat>, +j1: Nat, +c: Nt.Ins, +vs: Bl.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +f: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +e: {Hc.run(La.Frames.only(as), j1, c, vs, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}) -> {Ho.run(j1, c, vs, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}:
  Equal.trans(Nt.Res, Ho.run(j1, c, vs, s, fs), Hc.run(La.Frames.only(as), j1, c, vs, s, fs), Ho.tail(j, f, us, t), Equal.sym(Nt.Res, Hc.run(La.Frames.only(as), j1, c, vs, s, fs), Ho.run(j1, c, vs, s, fs),
    Lv.one.of(Hc.run(La.Frames.only(as), j1, c, vs, s, fs), Ho.run(j1, c, vs, s, fs), (%Equal.sym(Nt.Res, Hc.run(La.Frames.only(as), j1, c, vs, s, fs), Ho.tail(j, f, us, t), e) : {Cs.Bad(_) == False{} : Bool}; {==}), Ch.hops(La.Frames.only(as), j1, c, vs, s, fs))), e)

def stop.at(+q: Ck.Rule, +a: Lv.Aim, +j: Nat, +f: Nt.Fn, +us: Bl.Words(), +t: Nt.State, +fs: List<&2, Nt.Fun>, at: Lv.At(q, a, j, f, us, t, fs)) -> Pc.Enter(q, j, f, us, t, fs, P.Stop{j, f, us, t}, b => Pc.Passes(q, j, b, us, t, fs, P.Stop{j, f, us, t})):
  (+b, (e, _)) = at
  (b, (e, (True{}, {==})))

def goes.in(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +fr: Free(a, n, x), +f: Nt.Fn, +f2: Nt.Fn, +e1: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +e2: {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>},
  +j1: Nat, +f1: Nt.Fn, +vs: Bl.Words(), +h1: Ss.Here, +c1: Nt.Ins, +w: Bl.Without(x, p, n, f, ws, h, j1, f1, vs, h1), +cd1: Bl.Code.is(x, f1, vs, c1), +er: {Ho.run(j1, c1, vs, St(p, h1), Fs(x)) == Ho.tail(j, f2, us, St(p, k)) : Nt.Res}, i: In(q, a, x, p, h, n, f, ws)) -> Kr.Goes.kept(q, x, p, h, n, o, ws, j, o2, us, k):
  (+c, (+cd, +l)) = i
  +l1 = {without.on(q, a, x, p, n, f, ws, h, c, j1, f1, vs, h1, c1, fine, lanes, cd, l, w, cd1, fr) : Lv.Live(q, a, j1, c1, vs, St(p, h1), Fs(x))}
  (f, (c, (f2, ((e1, e2), (cd, without.back(q, a, x, p, n, f, ws, h, c, j1, f1, vs, h1, c1, P.Stop{j, f2, us, St(p, k)}, fine, lanes, cd, l, w, cd1, fr,
    Lv.back(q, a, j1, c1, vs, St(p, h1), Fs(x), j, f2, us, St(p, k), P.Stop{j, f2, us, St(p, k)}, l1, er, stop.at(q, a, j, f2, us, St(p, k), Fs(x), Lv.on(q, a, j1, c1, vs, St(p, h1), Fs(x), j, f2, us, St(p, k), l1, er))))))))) 

def near.of(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here, +f: Nt.Fn, +f2: Nt.Fn, +e1: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +e2: {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>}, a: Hp.Ex(Nat, m => Alone(m, x, n, f, ws, St(p, h), Ho.tail(j, f2, us, St(p, k))))) ->
  Tu.Near.call(x, p, h, n, o, ws, j, o2, us, k):
  (+m, al) = a
  (m, (f, (f2, ((e1, e2), al))))

# LEMMA: the run to the next call keeps the rule, and comes to no call before it
def call(+q: Ck.Rule, +a: Lv.Aim, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +fr: Free(a, n, x), s: Start(q, a, x, p, h, n, o, ws), nc: Bl.Next.call(x, p, h, n, o, ws, d, j, o2, us, k)) ->
  Gc.And(Kr.Goes.kept(q, x, p, h, n, o, ws, j, o2, us, k), Tu.Near.call(x, p, h, n, o, ws, j, o2, us, k)):
  (+f, (+f2, (+j1, (+f1, (+vs, (+h1, (+c1, (+as, ((+e1, +e2), (+w, (+cd1, (+hr, _)))))))))))) = nc
  +er = {last.hop(as, j1, c1, vs, St(p, h1), Fs(x), j, f2, us, St(p, k), hr) : {Ho.run(j1, c1, vs, St(p, h1), Fs(x)) == Ho.tail(j, f2, us, St(p, k)) : Nt.Res}}
  (goes.in(q, a, x, p, h, n, o, ws, j, o2, us, k, fine, lanes, fr, f, f2, e1, e2, j1, f1, vs, h1, c1, w, cd1, er, start.in(q, a, x, p, h, n, o, ws, f, e1, s)), near.of(x, p, h, n, o, ws, j, o2, us, k, f, f2, e1, e2, without.near(x, p, n, f, ws, h, j1, f1, vs, h1, 0n, Ho.tail(j, f2, us, St(p, k)), fine, lanes, w, (c1, (cd1, er)))))

# An end
# ------

# a run that passes a function has no result at its first jump
def no.goes(r: Nt.Res, +fs: List<&2, Nt.Fun>, +g: P.Stop, h: Ho.Goes(Bl.Last.is(r), fs, g)) -> Empty:
  match r:
    case Nt.Res.ret{_, _}:
      h
    case Nt.Res.trap{}:
      h
    case Nt.Res.more{}:
      h
    case Nt.Res.wrong{}:
      h

def no.end(+q: Ck.Rule, +n: Nat, +c: Nt.Ins, +ws: Bl.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +g: P.Stop, +r: Nt.Res, l: Pc.Passes(q, n, c, ws, s, fs, g), e: {Ho.run(n, c, ws, s, fs) == Bl.Last.is(r) : Nt.Res}) -> Empty:
  no.goes(r, fs, g, (%e : Ho.Goes(_, fs, g); Ho.comes(n, c, ws, s, fs, g, Cp.plain(q, n, c, ws, s, fs, g, l))))

def quits.no(+q: Ck.Rule, +g: P.Stop, +x: Ss.Fix, +p: Bl.Where, +n: Nat, +j: Nat, +c: Nt.Ins, +vs: Bl.Words(), +h: Ss.Here, +r: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +l: Pc.Passes(q, j, c, vs, St(p, h), Fs(x), g), +fr: Free(Lv.Aim.go{g}, n, x), w: Bl.Quits.with(x, p, j, c, vs, h, r)) -> Empty:
  match w:
    case Inl{e}:
      no.end(q, j, c, vs, St(p, h), Fs(x), g, r, l, e)
    case Inr{Tuple{+i, Tuple{+us, Tuple{+k, Tuple{+d, Tuple{+e1, Tuple{+cd, e2}}}}}}}:
      no.end(q, i, d, us, St(p, k), Fs(x), g, r, goes(q, Lv.Aim.go{g}, x, n, i, Nt.Fn.rt{Sl.Rt.output()}, us, St(p, k), d, Lv.on(q, Lv.Aim.go{g}, j, c, vs, St(p, h), Fs(x), i, Nt.Fn.rt{Sl.Rt.output()}, us, St(p, k), l, e1), cd, m => miss.name(Empty, n, x, i, Nt.Fn.rt{Sl.Rt.output()}, m, On.output(x, fine, lanes)), fr), e2)

def end.no.in(+q: Ck.Rule, +g: P.Stop, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +f: Nt.Fn, +ws: Bl.Words(), +r: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +fr: Free(Lv.Aim.go{g}, n, x), +j1: Nat, +f1: Nt.Fn, +vs: Bl.Words(), +h1: Ss.Here, +c1: Nt.Ins, +w: Bl.Without(x, p, n, f, ws, h, j1, f1, vs, h1), +cd1: Bl.Code.is(x, f1, vs, c1), +qu: Bl.Quits.with(x, p, j1, c1, vs, h1, r),
  i: In(q, Lv.Aim.go{g}, x, p, h, n, f, ws)) -> Empty:
  (+c, (+cd, +l)) = i
  quits.no(q, g, x, p, n, j1, c1, vs, h1, r, fine, lanes, without.on(q, Lv.Aim.go{g}, x, p, n, f, ws, h, c, j1, f1, vs, h1, c1, fine, lanes, cd, l, w, cd1, fr), fr, qu)

# LEMMA: a run that ends before a call passes none
def end.no(+q: Ck.Rule, +g: P.Stop, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +fr: Free(Lv.Aim.go{g}, n, x), s: Start(q, Lv.Aim.go{g}, x, p, h, n, o, ws), ne: Bl.Next.end(x, p, h, n, o, ws, r)) -> Empty:
  (+f, (+j1, (+f1, (+vs, (+h1, (+c1, (+e1, (+w, (+cd1, +qu))))))))) = ne
  end.no.in(q, g, x, p, h, n, f, ws, r, fine, lanes, fr, j1, f1, vs, h1, c1, w, cd1, qu, start.in(q, Lv.Aim.go{g}, x, p, h, n, o, ws, f, e1, s))

def quits.near(+x: Ss.Fix, +p: Bl.Where, +j: Nat, +f: Nt.Fn, +c: Nt.Ins, +vs: Bl.Words(), +h: Ss.Here, +r: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +cd: Bl.Code.is(x, f, vs, c), w: Bl.Quits.with(x, p, j, c, vs, h, r)) -> Hp.Ex(Nat, m => Alone(m, x, j, f, vs, St(p, h), Bl.Last.is(r))):
  match w:
    case Inl{e}:
      (0n, (c, (cd, e)))
    case Inr{Tuple{+i, Tuple{+us, Tuple{+k, Tuple{+d, Tuple{+e1, Tuple{+cd1, e2}}}}}}}:
      (1n, (c, (i, (Nt.Fn.rt{Sl.Rt.output()}, (us, (St(p, k), (cd, (e1, (Inl{On.output(x, fine, lanes)}, (d, (cd1, e2)))))))))))

def near.end.at(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +f: Nt.Fn, +e1: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, a: Hp.Ex(Nat, m => Alone(m, x, n, f, ws, St(p, h), Bl.Last.is(r)))) -> Tu.Near.end(x, p, h, n, o, ws, r):
  (+m, al) = a
  (m, (f, (e1, al)))

def near.end.by(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +f: Nt.Fn, +e1: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +j1: Nat, +f1: Nt.Fn, +vs: Bl.Words(), +h1: Ss.Here, w: Bl.Without(x, p, n, f, ws, h, j1, f1, vs, h1), a: Hp.Ex(Nat, m => Alone(m, x, j1, f1, vs, St(p, h1), Bl.Last.is(r)))) -> Tu.Near.end(x, p, h, n, o, ws, r):
  (+m, al) = a
  near.end.at(x, p, h, n, o, ws, r, f, e1, without.near(x, p, n, f, ws, h, j1, f1, vs, h1, m, Bl.Last.is(r), fine, lanes, w, al))

# LEMMA
def near.end(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), ne: Bl.Next.end(x, p, h, n, o, ws, r)) -> Tu.Near.end(x, p, h, n, o, ws, r):
  (+f, (+j1, (+f1, (+vs, (+h1, (+c1, (e1, (w, (+cd1, qu))))))))) = ne
  near.end.by(x, p, h, n, o, ws, r, fine, lanes, f, e1, j1, f1, vs, h1, w, quits.near(x, p, j1, f1, c1, vs, h1, r, fine, lanes, cd1, qu))

# What the run with the rule says
# -------------------------------

def Z(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +ws: Bl.Words(), +o: Ss.Go, +n: Nat) -> Nt.Res:
  Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))

def G(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat) -> Data:
  Kn.Goal(q, x, p, h, zs, c, ws, o, n, Z(x, p, h, ws, o, n))

# the law holds at once; or that run goes to the function of a stop, which is a call; or it ends with the result of the run
def View(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat) -> Data:
  Gc.Alt(G(q, x, p, h, zs, c, ws, o, n), Gc.Alt(Hp.Ex(P.Stop, g => Gc.And(Free(Lv.Aim.go{g}, n, x), Start(q, Lv.Aim.go{g}, x, p, h, n, o, ws))), Start(q, Lv.Aim.end{Z(x, p, h, ws, o, n)}, x, p, h, n, o, ws)))

def no.self(n: Nat, h: Gc.Lt(n, n)) -> Empty:
  match n:
    case 0n:
      K.ff(Empty, h)
    case 1n+p:
      no.self(p, h)

def few(+b: Nat, +n: Nat, le: Gc.Le(b, n), lt: Gc.Lt(n, b)) -> Empty:
  no.self(b, K.le.lt.lt(b, n, b, le, lt))

def stuck.good(+x: Ss.Fix, +t: Fl.Step, +z: Nt.Res, h: Ss.Ends.stuck(x, t, z)) -> {Cs.Bad(z) == False{} : Bool}:
  match h:
    case Tuple{_, Inl{Tuple{+s, e}}}:
      %Equal.sym(Nt.Res, z, Nt.Res.ret{Nt.Status.none(), s}, e) : {Cs.Bad(_) == False{} : Bool}
      {==}
    case Tuple{_, Inr{e}}:
      %Equal.sym(Nt.Res, z, Nt.Res.trap{}, e) : {Cs.Bad(_) == False{} : Bool}
      {==}

def memory.good(+x: Ss.Fix, +t: Fl.Step, +z: Nt.Res, h: Ss.Ends.memory(x, t, z)) -> {Cs.Bad(z) == False{} : Bool}:
  match h:
    case Tuple{Tuple{+s, e}, _}:
      %Equal.sym(Nt.Res, z, Nt.Res.ret{Nt.Status.memory(), s}, e) : {Cs.Bad(_) == False{} : Bool}
      {==}

def view.last(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +nb: {Cs.Bad(Z(x, p, h, ws, o, n)) == False{} : Bool}, l: Kr.Ends.last(q, x, p, h, n, o, ws, Z(x, p, h, ws, o, n)), g: Hp.Ex(Nt.Fn, f => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == None{} : Maybe<&2, Nt.Ins>})) -> G(q, x, p, h, zs, c, ws, o, n)) -> View(q, x, p, h, zs, c, ws, o, n):
  match l:
    case Inl{Tuple{+f, Tuple{+b, Tuple{nm, Tuple{cd, e}}}}}:
      Inr{Inr{(f, (b, (nm, (cd, (e, nb)))))}}
    case Inr{e}:
      Inl{g(e)}

# the next call d of that run: it has a block, or its step is wrong
def view.next(b: Bool, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here, +eb: {Has(x, Ss.Call.fn(d)) == b : Bool}, far: Wb.Far(n, j), nm: {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>}, gk: Kr.Goes.kept(q, x, p, h, n, o, ws, j, o2, us, k),
  w: {Ss.Call.step(Ss.Fix.bs(x), d) == Fl.Step.wrong{} : Fl.Step} -> Wn.Block(x, c)) -> View(q, x, p, h, zs, c, ws, o, n):
  match b gk:
    case False{} _:
      Inl{Inl{w(On.call(Ss.Fix.bs(x), d, eb))}}
    case True{} Tuple{+f, Tuple{+c0, Tuple{+f2, Tuple{Tuple{e1, e2}, Tuple{cd, ps}}}}}:
      Inr{Inl{(P.Stop{j, f2, us, Bl.Lane.state(p, k)}, ((far, (%K.some.inj(Nt.Fn, Ss.Call.fn(d), f2, Equal.trans(Maybe<&2, Nt.Fn>, Some{Ss.Call.fn(d)}, Ss.Go.fn(o2), Some{f2}, Equal.sym(Maybe<&2, Nt.Fn>, Ss.Go.fn(o2), Some{Ss.Call.fn(d)}, nm), e2)) : {Has(x, _) == True{} : Bool}; eb)), (f, (c0, (e1, (cd, ps))))))}}

def view.at(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +d: Ss.Call, +j: Nat, far: Wb.Far(n, j), i: Kr.Is.next(q, x, p, h, zs, c, d, j, n, o, ws), w: {Ss.Call.step(Ss.Fix.bs(x), d) == Fl.Step.wrong{} : Fl.Step} -> Wn.Block(x, c)) -> View(q, x, p, h, zs, c, ws, o, n):
  (+o2, (+us, (+k, (+i9, (_, ((_, ((nm, _), _)), gk)))))) = i
  view.next(Has(x, Ss.Call.fn(d)), q, x, p, h, zs, c, ws, o, n, d, j, o2, us, k, {==}, far, nm, gk, w)

def view(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +b: Nat, +le: Gc.Le(b, n), g: Kr.Goal(q, x, p, h, zs, c, ws, o, n, b, Z(x, p, h, ws, o, n))) -> View(q, x, p, h, zs, c, ws, o, n):
  match g:
    case Inl{e}:
      Inl{Inl{e}}
    case Inr{Inl{Tuple{+e, l}}}:
      view.last(q, x, p, h, zs, c, ws, o, n, stuck.good(x, Ss.Call.step(Ss.Fix.bs(x), c), Z(x, p, h, ws, o, n), e), l, m => Inr{Inl{(e, Inr{m})}})
    case Inr{Inr{Inl{lt}}}:
      Empty.absurd(View(q, x, p, h, zs, c, ws, o, n), few(b, n, le, lt))
    case Inr{Inr{Inr{Inl{Tuple{+e, l}}}}}:
      view.last(q, x, p, h, zs, c, ws, o, n, memory.good(x, Ss.Call.step(Ss.Fix.bs(x), c), Z(x, p, h, ws, o, n), e), l, m => Inr{Inr{Inl{(e, Inr{m})}}})
    case Inr{Inr{Inr{Inr{Inl{Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+j, Tuple{+path, Tuple{+step, Tuple{+to, Tuple{Tuple{_, far}, nx}}}}}}}}}}}}}:
      view.at(q, x, p, h, zs, c, ws, o, n, d, j, far, nx, e => Wn.calls(x, c, i, s, d, path, step, to, e))
    case Inr{Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+j, Tuple{+step, Tuple{_, Tuple{_, Tuple{Tuple{_, far}, nx}}}}}}}}}}}:
      view.at(q, x, p, h, zs, c, ws, o, n, d, j, far, nx, e => Inl{Equal.trans(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Call.step(Ss.Fix.bs(x), d), Fl.Step.wrong{}, step, e)})

# Both together
# -------------

def both.call(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +a: Lv.Aim, +fr: Free(a, n, x), st: Start(q, a, x, p, h, n, o, ws), +d: Ss.Call, +j: Nat, i: Bl.Is.next(x, p, h, zs, c, d, j, n, o, ws)) -> Kn.Is.next(q, x, p, h, zs, c, d, j, n, o, ws):
  (+o2, (+us, (+k, (+i9, ((kept, (cells, +nc)), calls))))) = i
  (o2, (us, (k, (i9, ((kept, (cells, nc)), (calls, call(q, a, x, p, h, n, o, ws, d, j, o2, us, k, fine, lanes, fr, st, nc)))))))

def both.end(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), a: Hp.Ex(P.Stop, g => Gc.And(Free(Lv.Aim.go{g}, n, x), Start(q, Lv.Aim.go{g}, x, p, h, n, o, ws))), l: Bl.Ends.last(x, p, h, n, o, ws, Z(x, p, h, ws, o, n))) -> Kn.Ends.last(q, x, p, h, n, o, ws, Z(x, p, h, ws, o, n)):
  match a l:
    case Tuple{+g, Tuple{+fr, st}} Inl{ne}:
      Empty.absurd(Kn.Ends.last(q, x, p, h, n, o, ws, Z(x, p, h, ws, o, n)), end.no(q, g, x, p, h, n, o, ws, Z(x, p, h, ws, o, n), fine, lanes, fr, st, ne))
    case _ Inr{e}:
      Inr{e}

def both.last(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), a: Start(q, Lv.Aim.end{Z(x, p, h, ws, o, n)}, x, p, h, n, o, ws), l: Bl.Ends.last(x, p, h, n, o, ws, Z(x, p, h, ws, o, n))) -> Kn.Ends.last(q, x, p, h, n, o, ws, Z(x, p, h, ws, o, n)):
  match a l:
    case Tuple{+f, Tuple{+b, Tuple{nm, Tuple{cd, Tuple{e, _}}}}} Inl{+ne}:
      Inl{(ne, ((f, (b, (nm, (cd, e)))), near.end(x, p, h, n, o, ws, Z(x, p, h, ws, o, n), fine, lanes, ne)))}
    case _ Inr{e}:
      Inr{e}

def and.go(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +b: Nat, +le: Gc.Le(b, n), +g0: P.Stop, +fr: Free(Lv.Aim.go{g0}, n, x), +st: Start(q, Lv.Aim.go{g0}, x, p, h, n, o, ws), g: Ll.Goal(x, p, h, zs, c, ws, o, n, b)) -> G(q, x, p, h, zs, c, ws, o, n):
  match g:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{e, l}}}:
      Inr{Inl{(e, both.end(q, x, p, h, zs, c, ws, o, n, fine, lanes, (g0, (fr, st)), l))}}
    case Inr{Inr{Inl{Tuple{_, lt}}}}:
      Empty.absurd(G(q, x, p, h, zs, c, ws, o, n), few(b, n, le, lt))
    case Inr{Inr{Inr{Inl{Tuple{e, l}}}}}:
      Inr{Inr{Inl{(e, both.end(q, x, p, h, zs, c, ws, o, n, fine, lanes, (g0, (fr, st)), l))}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{ke, Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+j, Tuple{path, Tuple{step, Tuple{to, Tuple{fuel, nx}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inl{(i, (s, (d, (j, (path, (step, ((to, ke), (fuel, both.call(q, x, p, h, zs, c, ws, o, n, fine, lanes, Lv.Aim.go{g0}, fr, st, d, j, nx)))))))))}}}}
    case Inr{Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+j, Tuple{step, Tuple{ov, Tuple{rank, Tuple{fuel, nx}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{(d, (j, (step, (ov, (rank, (fuel, both.call(q, x, p, h, zs, c, ws, o, n, fine, lanes, Lv.Aim.go{g0}, fr, st, d, j, nx)))))))}}}}

def and.end(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +b: Nat, +le: Gc.Le(b, n), +st: Start(q, Lv.Aim.end{Z(x, p, h, ws, o, n)}, x, p, h, n, o, ws), g: Ll.Goal(x, p, h, zs, c, ws, o, n, b)) -> G(q, x, p, h, zs, c, ws, o, n):
  match g:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{e, l}}}:
      Inr{Inl{(e, both.last(q, x, p, h, zs, c, ws, o, n, fine, lanes, st, l))}}
    case Inr{Inr{Inl{Tuple{_, lt}}}}:
      Empty.absurd(G(q, x, p, h, zs, c, ws, o, n), few(b, n, le, lt))
    case Inr{Inr{Inr{Inl{Tuple{e, l}}}}}:
      Inr{Inr{Inl{(e, both.last(q, x, p, h, zs, c, ws, o, n, fine, lanes, st, l))}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{ke, Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+j, Tuple{path, Tuple{step, Tuple{to, Tuple{fuel, nx}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inl{(i, (s, (d, (j, (path, (step, ((to, ke), (fuel, both.call(q, x, p, h, zs, c, ws, o, n, fine, lanes, Lv.Aim.end{Z(x, p, h, ws, o, n)}, Unit{}, st, d, j, nx)))))))))}}}}
    case Inr{Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+j, Tuple{step, Tuple{ov, Tuple{rank, Tuple{fuel, nx}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{(d, (j, (step, (ov, (rank, (fuel, both.call(q, x, p, h, zs, c, ws, o, n, fine, lanes, Lv.Aim.end{Z(x, p, h, ws, o, n)}, Unit{}, st, d, j, nx)))))))}}}}

def combine(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +b: Nat, +le: Gc.Le(b, n), g: Ll.Goal(x, p, h, zs, c, ws, o, n, b), v: View(q, x, p, h, zs, c, ws, o, n)) -> G(q, x, p, h, zs, c, ws, o, n):
  match v:
    case Inl{e}:
      e
    case Inr{Inl{Tuple{+g0, Tuple{+fr, +st}}}}:
      and.go(q, x, p, h, zs, c, ws, o, n, fine, lanes, b, le, g0, fr, st, g)
    case Inr{Inr{+st}}:
      and.end(q, x, p, h, zs, c, ws, o, n, fine, lanes, b, le, st, g)

# FACT: Kept.next.law of ./lanes_kept_next.bend
def kept.next() -> Kn.Kept.next.law():
  +n9 => +x => +p => +h => +zs => +c => +ws => +o => +n => +b => +fine => +lanes => +wf => +goes => +good => +tight => +all => +names => +suits => +eb => +le =>
    combine(Kr.Rule(n9, x, p), x, p, h, zs, c, ws, o, n, fine, lanes, b, le, Ll.open.law(x, p, h, zs, c, ws, o, n, b, fine, lanes, wf, goes, good, tight, all, names, suits, eb),
      view(Kr.Rule(n9, x, p), x, p, h, zs, c, ws, o, n, b, le, Kr.kept(n9, x, p, h, zs, c, ws, o, n, b, fine, lanes, wf, goes, good, tight, all, names, suits, eb)))
