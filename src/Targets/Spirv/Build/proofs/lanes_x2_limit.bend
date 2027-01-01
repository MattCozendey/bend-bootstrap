# X2: the program stays in the limit that the state says
# ======================================================
#
# LAW bound: Bound.law of ./lanes_x2_laws.bend. With a driver that has limits the state says none. Else `at` of ./lanes_x2_lives.bend gives the words of the turn, and `back` of ../../../shared/roles/proofs/turns_flow.bend that it ends.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Session/impl.bend as Se
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/run_memory.bend as Rm
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bound.bend as Bo
import ./lanes_four.bend as R
import ./lanes_x2.bend as X
import ./lanes_x2_one.bend as O
import ./lanes_x2_lives.bend as Lv
import ./lanes_x2_laws.bend as L

# The turn ends
# -------------

def Goes(y: Fs.Turn) -> Data:
  match y:
    case Fs.Turn.more{}:
      Empty
    case _:
      Unit

def goes.not(+y: Fs.Turn, +us: X.Bs(), +asked: X.Bs(), +tr: Se.Session.Trace, h: F.Fits(y, us, asked, tr)) -> Goes(y):
  match h:
    case Inl{Tuple{+out, Tuple{+e, _}}}:
      %Equal.sym(Fs.Turn, y, Fs.Turn.halt{out}, e) : Goes(_)
      Unit{}
    case Inr{Tuple{+a, Tuple{+f, Tuple{+e, _}}}}:
      %Equal.sym(Fs.Turn, y, Fs.Turn.ask{a, f}, e) : Goes(_)
      Unit{}

def ends(s: Fl.Step, h: Goes(Fs.Step.turn(s))) -> Bo.Ends(s):
  match s h:
    case Fl.Step.next{_} h0:
      h0
    case Fl.Step.done{_} _:
      Unit{}
    case Fl.Step.stuck{} _:
      Unit{}
    case Fl.Step.wrong{} _:
      Unit{}

# the limit
# ---------

def lives(+z: X.Fixed, +l: Nat, +m: Nat, +eb: {Fs.Prog.blocks(X.Run.q(X.Fixed.run(z))) == X.Fixed.blocks(z) : S.Blocks()}, h: X.Lives(X.Run.q(X.Fixed.run(z)), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), l, m),
  +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +g: F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, j)) -> Gc.And(Gc.Le(Fs.Blocks.room(X.Fixed.blocks(z)), m), Bo.Lives(X.Fixed.blocks(z), X.Start(k, j), l)):
  match h:
    case Tuple{+r, Tuple{+p, Tuple{+tr, Tuple{+e, Tuple{+a, +v}}}}}:
      +bs = {X.Fixed.blocks(z) : S.Blocks()}
      +i = {X.Run.i(X.Fixed.run(z)) : T.Bytes()}
      +rs = {X.Run.rs(X.Fixed.run(z)) : X.Bs()}
      +e2 = {(%eb : {Fs.Flow.run.of(p, _, i, rs) == Nu.Trace.end(tr) : Nt.End}; e) : {Fs.Flow.run.of(p, bs, i, rs) == Nu.Trace.end(tr) : Nt.End}}
      +w = {F.back(p, bs, i, rs, tr, e2, t, n, us, asked, k, j, g) : Gc.And(F.At(t, p, bs, None{}, i, rs, us, asked, k, j), F.Fits(F.Turn(p, bs, k, j), us, asked, tr))}
      +u = {Lv.at.go(t, p, bs, None{}, i, rs, us, asked, k, j, l, m, K.p2.fst(F.At(t, p, bs, None{}, i, rs, us, asked, k, j), F.Fits(F.Turn(p, bs, k, j), us, asked, tr), w), (%eb : X.Live.turn(p, _, None{}, i, l, m); a), (%eb : X.Live.next(rs, F.Turn(p, _, None{}, i), p, _, l, m); v)) : X.Live.turn(p, bs, k, j, l, m)}
      Tuple{(%eb : Gc.Le(Fs.Blocks.room(_), m); r), Tuple{p, Tuple{ends(Fl.State.run(p, bs, X.Start(k, j)), goes.not(F.Turn(p, bs, k, j), us, asked, tr, K.p2.snd(F.At(t, p, bs, None{}, i, rs, us, asked, k, j), F.Fits(F.Turn(p, bs, k, j), us, asked, tr), w))),
        K.p2.fst(Gc.Le(Fs.Turn.words(p, bs, k, j), l), Gc.Le(Fs.Input.room(j), m), u)}}}

def fix.q(q: Fs.Prog, +y: Rt.Layout, +lim: Gc.Lim, +max: Nat) -> {lim == Ss.Fix.q(X.Fix.of(q, y, lim, max)) : Gc.Lim}:
  match q:
    case Fs.Prog{_, _}:
      {==}

def fix.max(q: Fs.Prog, +y: Rt.Layout, +lim: Gc.Lim, +max: Nat) -> {max == Ss.Fix.max(X.Fix.of(q, y, lim, max)) : Nat}:
  match q:
    case Fs.Prog{_, _}:
      {==}

def no.at(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +ma: X.Made, +pages: Word(64n), +kk: Word(16n), +lim: Gc.Lim, +e: {lim == Gc.Lim.none{} : Gc.Lim}) -> {Ss.Fix.q(X.Fixed.x(O.Of(q, ma, i, rs, free, pages, kk, lim))) == Gc.Lim.none{} : Gc.Lim}:
  %fix.q(q, N.Prog.layout(X.Made.g(ma)), lim, U32.to_nat(Sv.Spirv.most(pages))) : {_ == Gc.Lim.none{} : Gc.Lim}
  e

def some.at(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +ma: X.Made, +pages: Word(64n), +kk: Word(16n), +lim: Gc.Lim, +l: Nat, +m: Nat, +el: {lim == Rm.Bounds(l, m) : Gc.Lim}, +g: Gc.Lim.grants(Tune.layout(), lim, U32.to_nat(Sv.Spirv.most(pages)), Nil{}), +lv: Bo.Leaves(lim, U32.to_nat(Sv.Spirv.most(pages))), +s: Fl.Step,
  +w: Gc.And(Gc.Le(Fs.Blocks.room(N.Prog.blocks(X.Made.g(ma))), m), Bo.Lives(N.Prog.blocks(X.Made.g(ma)), s, l))) -> Bo.Limited(X.Made.g(ma), X.Fixed.x(O.Of(q, ma, i, rs, True{}, pages, kk, lim)), s, l, m):
  +max = {U32.to_nat(Sv.Spirv.most(pages)) : Nat}
  +qq = {fix.q(q, N.Prog.layout(X.Made.g(ma)), lim, max) : {lim == Ss.Fix.q(X.Fix.of(q, N.Prog.layout(X.Made.g(ma)), lim, max)) : Gc.Lim}}
  +mm = {fix.max(q, N.Prog.layout(X.Made.g(ma)), lim, max) : {max == Ss.Fix.max(X.Fix.of(q, N.Prog.layout(X.Made.g(ma)), lim, max)) : Nat}}
  Tuple{Tuple{(%qq : {_ == Rm.Bounds(l, m) : Gc.Lim}; el), Tuple{(%qq : Gc.Lim.grants(Tune.layout(), _, Ss.Fix.max(X.Fixed.x(O.Of(q, ma, i, rs, True{}, pages, kk, lim))), Nil{}); %mm : Gc.Lim.grants(Tune.layout(), lim, _, Nil{}); g), (%qq : Bo.Leaves(_, Ss.Fix.max(X.Fixed.x(O.Of(q, ma, i, rs, True{}, pages, kk, lim)))); %mm : Bo.Leaves(lim, _); lv)}}, w}

def free.of(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +ma: X.Made, +pages: Word(64n), +kk: Word(16n), +lim: Gc.Lim, +eb: {Fs.Prog.blocks(q) == N.Prog.blocks(X.Made.g(ma)) : S.Blocks()}, h: X.Limited(free, lim, q, i, rs, pages),
  +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +at0: F.At(t, n, N.Prog.blocks(X.Made.g(ma)), None{}, i, rs, us, asked, k, j)) -> Bo.Bound(X.Made.g(ma), X.Fixed.x(O.Of(q, ma, i, rs, free, pages, kk, lim)), X.Start(k, j)):
  match free h:
    case False{} +e:
      Inl{no.at(q, i, rs, False{}, ma, pages, kk, lim, e)}
    case True{} Tuple{+l, Tuple{+m, Tuple{+el, Tuple{Tuple{+g, +lv}, +v}}}}:
      +z = {O.Of(q, ma, i, rs, True{}, pages, kk, lim) : X.Fixed}
      Inr{Tuple{l, Tuple{m, some.at(q, i, rs, ma, pages, kk, lim, l, m, el, g, lv, X.Start(k, j), lives(z, l, m, eb, v, t, n, us, asked, k, j, at0))}}}

def start.at(z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), fi: X.Fixed.fine(z), +at0: F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, j)) -> Bo.Bound(X.Fixed.g(z), X.Fixed.x(z), X.Start(k, j)):
  match z fi at0:
    case X.Fixed{R.Run{+q, +i, +rs, +free}, +ma, +pages, +kk, +lim} Tuple{Tuple{+eb, _}, Tuple{_, +src}} +at1:
      free.of(q, i, rs, free, ma, pages, kk, lim, eb, Lv.limited(q, i, rs, free, pages, lim, src), t, n, us, asked, k, j, at1)

def bound.of(+z: X.Fixed, +s: Fl.Step, h: L.Legal(z, s)) -> Bo.Bound(X.Fixed.g(z), X.Fixed.x(z), s):
  match h:
    case Tuple{+fi, Tuple{+t, Tuple{+n, Tuple{+us, Tuple{+asked, Tuple{+k, Tuple{+j, Tuple{+at0, +e}}}}}}}}:
      %Equal.sym(Fl.Step, s, X.Start(k, j), e) : Bo.Bound(X.Fixed.g(z), X.Fixed.x(z), _)
      start.at(z, t, n, us, asked, k, j, fi, at0)

# LAW: Bound.law of ./lanes_x2_laws.bend
def bound() -> L.Bound.law():
  +z => +s => +l => bound.of(z, s, l)
