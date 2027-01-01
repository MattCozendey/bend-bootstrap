# A step inside a function keeps the rule that lets jumps go too
# ==============================================================
#
# For ./lanes_follows_law.bend. The rules Iq.Host and Iq.Hop of ../../Link/proofs/ruled_ins.bend differ only in hops. ../../Machine/proofs/host/order.bend has this for a rule with a list of forks; here the rule may have none.

import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/order.bend as Or
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/together.bend as T
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me

def Lows() -> Data:
  Maybe<&2, List<&2, U32>>

def has(f: Lows(), x: Maybe<&2, U32>, +zo: Ck.Rule, h: {Qr.Low.has(Qr.Rule{f, zo, False{}}, x) == True{} : Bool}) -> {Qr.Low.has(Qr.Rule{f, zo, True{}}, x) == True{} : Bool}:
  match f x:
    case Some{_} Some{_}:
      h
    case None{} Some{_}:
      h
    case _ None{}:
      h

def cfg(d: Md.Cfg, +f: Lows(), +zo: Ck.Rule, h: {Qr.Cfg.fine(Qr.Rule{f, zo, False{}}, d) == True{} : Bool}) -> {Qr.Cfg.fine(Qr.Rule{f, zo, True{}}, d) == True{} : Bool}:
  match d:
    case Md.Cfg.on{+vs, +m, _, _}:
      +x = Me.At(U32, vs, Ma.RL(), 0)
      Or.or.up(Bool.not(Qr.Is.fork(Me.Exp.eval(Qr.Forks(), 0, vs, m))), Qr.Low.has(Qr.Rule{f, zo, False{}}, x), Qr.Low.has(Qr.Rule{f, zo, True{}}, x), h, e => has(f, x, zo, e))
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      {==}

def mem(+f: Lows(), +zo: Ck.Rule, +vs: List<&2, U32>, +u: Mm.Buffers, +h: {Qr.Mem.may(Qr.Rule{f, zo, False{}}, vs, u) == True{} : Bool}) -> {Qr.Mem.may(Qr.Rule{f, zo, True{}}, vs, u) == True{} : Bool}:
  +x = Mz.Touches.may(zo, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u))
  K.and.i(x, True{}, K.and.l(x, Qr.Hop.may(Qr.Rule{f, zo, False{}}, vs, u), h), {==})

def vars(+f: Lows(), +zo: Ck.Rule, +ch: Bool, +vs: List<&2, U32>, +u: Mm.Buffers, +h: {Qr.Vars.may(Qr.Rule{f, zo, False{}}, ch, vs, u) == True{} : Bool}) -> {Qr.Vars.may(Qr.Rule{f, zo, True{}}, ch, vs, u) == True{} : Bool}:
  +a = Bool.not(Mk.Vars.mark(vs, u) && ch)
  +s = Mk.Sure.of(u, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0))
  +m = Qr.Mem.may(Qr.Rule{f, zo, False{}}, vs, u)
  +m2 = Qr.Mem.may(Qr.Rule{f, zo, True{}}, vs, u)
  +o = Qr.Owns(vs, u)
  +r = {K.and.r(a, (s && m) && o, h) : {((s && m) && o) == True{} : Bool}}
  +l = {K.and.l(s && m, o, r) : {(s && m) == True{} : Bool}}
  K.and.i(a, (s && m2) && o, K.and.l(a, (s && m) && o, h), K.and.i(s && m2, o, K.and.i(s, m2, K.and.l(s, m, l), mem(f, zo, vs, u, K.and.r(s, m, l))), K.and.r(s && m, o, r)))

def run(r: Maybe<&2, U32>, +k: Bool, +f: Lows(), +zo: Ck.Rule, +ch: Bool, +vs: List<&2, U32>, +u: Mm.Buffers, +d: Md.Cfg, h: {Qr.Run.fine(r, k, Qr.Vars.may(Qr.Rule{f, zo, False{}}, ch, vs, u), Qr.Rule{f, zo, False{}}, d) == True{} : Bool}) ->
  {Qr.Run.fine(r, k, Qr.Vars.may(Qr.Rule{f, zo, True{}}, ch, vs, u), Qr.Rule{f, zo, True{}}, d) == True{} : Bool}:
  match r:
    case None{}:
      {==}
    case Some{+x}:
      +v = Qr.Vars.may(Qr.Rule{f, zo, False{}}, ch, vs, u)
      +w = Qr.Cfg.fine(Qr.Rule{f, zo, False{}}, d)
      +v2 = Qr.Vars.may(Qr.Rule{f, zo, True{}}, ch, vs, u)
      +w2 = Qr.Cfg.fine(Qr.Rule{f, zo, True{}}, d)
      Or.run.pick(U32.is_eq(x, 0), k, v, w, v2, w2, h, +e => K.and.i(v2, w2, vars(f, zo, ch, vs, u, K.and.l(v, w, e)), cfg(d, f, zo, K.and.r(v, w, e))))

def guard(c: Md.Cfg, +d: Md.Cfg, +most: U32, +f: Lows(), +zo: Ck.Rule, h: {Qr.Guard(Qr.Rule{f, zo, False{}}, c, d, most) == True{} : Bool}) -> {Qr.Guard(Qr.Rule{f, zo, True{}}, c, d, most) == True{} : Bool}:
  match c:
    case Md.Cfg.on{+vs, +m, _, +r}:
      +us = Su.Full(Su.Short(vs, most), vs)
      run(Me.At(U32, vs, 0, 0), Qr.Asks.fine(vs, m), f, zo, Mk.Chosen(vs, m, r), us, Su.Turn.sees(us, m, r, most), d, h)
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      {==}

def step(mark: Bool, +c: Md.Cfg, +most: U32, +f: Lows(), +zo: Ck.Rule, h: {Bool.pick(Bool, mark, Mk.Mark.may(zo, c, Mk.Mark(c)), Qr.Guard(Qr.Rule{f, zo, False{}}, c, Su.Step(c, most), most)) == True{} : Bool}) ->
  {Bool.pick(Bool, mark, Mk.Mark.may(zo, c, Mk.Mark(c)), Qr.Guard(Qr.Rule{f, zo, True{}}, c, Su.Step(c, most), most)) == True{} : Bool}:
  match mark:
    case True{}:
      h
    case False{}:
      guard(c, Su.Step(c, most), most, f, zo, h)

# LEMMA
def kept(k: Nat, +nr: Ck.Rule, +c: Md.Cfg, +most: U32, +h: {Kt.Steps.kept(Iq.Host(nr), k, c, most) == True{} : Bool}) -> {Kt.Steps.kept(Iq.Hop(nr), k, c, most) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +d = Mk.Step(c, most)
      +x = Kt.Step.kept(Iq.Host(nr), c, most)
      +y = Kt.Steps.kept(Iq.Host(nr), p, d, most)
      K.and.i(Kt.Step.kept(Iq.Hop(nr), c, most), Kt.Steps.kept(Iq.Hop(nr), p, d, most), step(Mk.Cfg.mark(c), c, most, Iq.Forks(nr), nr, K.and.l(x, y, h)), kept(p, nr, d, most, K.and.r(x, y, h)))

def succ(k: Nat, +c: Md.Cfg, +most: U32) -> {Mk.Steps(1n+k, c, most) == Mk.Step(Mk.Steps(k, c, most), most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      succ(p, Mk.Step(c, most), most)

# LEMMA: k steps inside, and the jump, are the steps of the rule that lets jumps go
def steps(+k: Nat, +nr: Ck.Rule, +c: Md.Cfg, +most: U32, +h: {Kt.Steps.kept(Iq.Host(nr), k, c, most) == True{} : Bool}, +j: {Kt.Step.kept(Iq.Hop(nr), Mk.Steps(k, c, most), most) == True{} : Bool}) ->
  {Qr.Steps(Iq.Hop(nr), 1n+k, c, most) == Mk.Step(Mk.Steps(k, c, most), most) : Md.Cfg}:
  +q = {Iq.Hop(nr) : Qr.Rule}
  %Equal.sym(Md.Cfg, Qr.Steps(q, 1n+k, c, most), Qr.Step(q, Qr.Steps(q, k, c, most), most), Qr.steps.succ(q, k, c, most)) : {_ == Mk.Step(Mk.Steps(k, c, most), most) : Md.Cfg}
  %Equal.sym(Md.Cfg, Qr.Steps(q, k, c, most), Mk.Steps(k, c, most), Or.steps.kept(k, q, c, most, kept(k, nr, c, most, h))) : {Qr.Step(q, _, most) == Mk.Step(Mk.Steps(k, c, most), most) : Md.Cfg}
  Or.steps.kept(1n, q, Mk.Steps(k, c, most), most, K.and.i(Kt.Step.kept(q, Mk.Steps(k, c, most), most), True{}, j, {==}))
