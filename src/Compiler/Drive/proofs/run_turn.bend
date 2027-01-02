# Drive: a turn of the program and a turn of the plain code
# =========================================================
#
# From the first step of a turn on (turn.begins), with the runs of run_long.bend: a turn of
# the program ends as one of the plain code does, and the other way round, and it holds at
# most 8 words more.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/book.bend as Bo
import ../../Code/proofs/turns.bend as Kt
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ../../Build/proofs/whole.bend as Bw
import ../../Build/proofs/whole_ask.bend as Wa5
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_steps.bend as M
import ./run_long.bend as L
import ./turn_last.bend as Tl
import ./turn_input.bend as Ti
import ./turn_begin.bend as Tb
import ./run_sane.bend as Rs
import ./whole_turn.bend as Wt
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L1
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/arith.bend as A1
import ../../Build/impl.bend as Imp
import ../../Facts/impl.bend as Imp2
import ../../Facts/proofs/both.bend as Bot
import ./terms.bend as Te

# The start of a turn
# -------------------

# the bytes of an input name no function
def bytes.homes(i: List<&2, Word(8n)>, +r: List<&2, Nt.Home>) -> {Bp.Val.homes(Fs.Bytes.val(i), r) == r : List<&2, Nt.Home>}:
  match i:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      bytes.homes(rest, r)

def start.within(k: Maybe<&2, Fl.Val>, u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +E: D.Env, +p: Fs.Prog, h: B.Waiting(k, u, E, p)) -> S.Within(Fs.Turn.start(k, i), S.Env.names(E), p):
  match k u:
    case None{} None{}:
      %Equal.sym(List<&2, Nt.Home>, Bp.Val.homes(Fs.Bytes.val(i), Nil{}), Nil{}, bytes.homes(i, Nil{})) : K1.Yes(Bp.Homes.within(Con{Nt.Home.rt{}, _}, S.Env.names(E), S.Prog.parts(p)))
      {==}
    case Some{+f} Some{_}:
      (_, (_, w)) = h
      %Equal.sym(List<&2, Nt.Home>, Bp.Val.homes(Fs.Bytes.val(i), Nil{}), Nil{}, bytes.homes(i, Nil{})) : K1.Yes(Bp.Homes.within(Bp.Val.homes(f, _), S.Env.names(E), S.Prog.parts(p)))
      w
    case None{} Some{_}:
      Empty.absurd(S.Within(Fs.Turn.start(k, i), S.Env.names(E), p), h)
    case Some{_} None{}:
      Empty.absurd(S.Within(Fs.Turn.start(k, i), S.Env.names(E), p), h)

def start.words(k: Maybe<&2, Fl.Val>, u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +E: D.Env, -p: Fs.Prog, h: B.Waiting(k, u, E, p)) -> T.Le(Fs.State.words(Fs.Turn.start(k, i)), Nu.Start.words(u, i)):
  match k u:
    case None{} None{}:
      +a = Fs.Val.words(Fs.Bytes.val(i), False{})
      %Equal.sym(Nat, Nat.add(Nat.add(a, 0n), 0n), a, (%K1.add.zero(a) : {Nat.add(Nat.add(a, 0n), 0n) == _ : Nat}; K1.add.zero(Nat.add(a, 0n)))) : T.Le(_, Sp.Val.words(Te.of.bytes(i), False{}))
      V.val.words(E, Fs.Bytes.val(i), Te.of.bytes(i), B.input.same(E, i))
    case Some{+f} Some{+g}:
      (d, _) = h
      +fd = Bw.Book.found(D.Env.book(E))
      +g2 = N.Val.with(fd, g)
      +a = Fs.Val.words(f, False{})
      +b = Fs.Val.words(Fs.Bytes.val(i), False{})
      %Equal.sym(Nat, Nat.add(Nat.add(a, b), 0n), Nat.add(a, b), K1.add.zero(Nat.add(a, b))) : T.Le(_, Nat.add(Sp.Val.words(g, False{}), Sp.Val.words(Te.of.bytes(i), False{})))
      %Tb.own.with(fd, g) : T.Le(Nat.add(a, b), Nat.add(_, Sp.Val.words(Te.of.bytes(i), False{})))
      L1.le.sum(a, Sp.Val.words(g2, False{}), b, Sp.Val.words(Te.of.bytes(i), False{}), V.val.words(E, f, g2, d), V.val.words(E, Fs.Bytes.val(i), Te.of.bytes(i), B.input.same(E, i)))
    case None{} Some{_}:
      Empty.absurd(T.Le(Fs.State.words(Fs.Turn.start(k, i)), Nu.Start.words(u, i)), h)
    case Some{_} None{}:
      Empty.absurd(T.Le(Fs.State.words(Fs.Turn.start(k, i)), Nu.Start.words(u, i)), h)

# What a run of the plain code holds
# ----------------------------------

# after m steps it is at the end of a block, and holds w words
def words.at(m: Nat, s: Cd.Step, +kd: List<&2, Cd.Def>, +t: Cd.State, +w: Nat, e: {Cd.State.run(m, kd, s) == Cd.Step.next{t} : Cd.Step}, h: {Sp.State.words(kd, t) == Some{w} : Maybe<&2, Nat>}) -> T.Le(w, Nu.Run.words(1n+m, kd, s)):
  match m s:
    case 0n Cd.Step.next{+s0}:
      %Equal.sym(Cd.Step, s, Cd.Step.next{t}, e) : T.Le(w, Nu.Run.words(1n, kd, _))
      %Equal.sym(Maybe<&2, Nat>, Sp.State.words(kd, t), Some{w}, h) : T.Le(w, Nat.max(Sd.Maybe.nat(_), 0n))
      A1.max.l(w, 0n)
    case 1n+(+m0) Cd.Step.next{+s0}:
      +a = Sd.Maybe.nat(Sp.State.words(kd, s0))
      +b = Nu.Run.words(1n+m0, kd, Cd.State.step(kd, s0))
      K1.le.trans(w, b, Nat.max(a, b), words.at(m0, Cd.State.step(kd, s0), kd, t, w, e, h), A1.max.r(a, b))
    case +m1 Cd.Step.done{+v}:
      M.k.no(T.Le(w, Nu.Run.words(1n+m1, kd, s)), m1, kd, s, {==}, t, e)
    case +m1 Cd.Step.stuck{}:
      M.k.no(T.Le(w, Nu.Run.words(1n+m1, kd, s)), m1, kd, s, {==}, t, e)
    case +m1 Cd.Step.wrong{}:
      M.k.no(T.Le(w, Nu.Run.words(1n+m1, kd, s)), m1, kd, s, {==}, t, e)

# Whole-code helpers
# ------------------

def step.val(s: Cd.Step, d: Cd.Val) -> Cd.Val:
  match s:
    case Cd.Step.done{v}:
      v
    case _:
      d

def step.is_done(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.done{_}:
      True{}
    case _:
      False{}

def step.is_stuck(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.stuck{}:
      True{}
    case _:
      False{}

def whole.done(s: Cd.Step, +v: Cd.Val, e: {W.Step.whole(s) == Cd.Step.done{v} : Cd.Step}) ->
  Sigma<&2, &2, Cd.Val, v0 => K1.P2({s == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>:
  match s:
    case Cd.Step.done{+v0}:
      (v0, ({==}, (%e : {step.val(Cd.Step.done{W.Val.all(v0)}, v) == step.val(_, v) : Cd.Val}; {==})))
    case Cd.Step.next{+t}:
      K1.ff(Sigma<&2, &2, Cd.Val, v0 => K1.P2({s == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>, (%e : {step.is_done(Cd.Step.next{W.State.whole(t)}) == step.is_done(_) : Bool}; {==}))
    case Cd.Step.stuck{}:
      K1.ff(Sigma<&2, &2, Cd.Val, v0 => K1.P2({s == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>, (%e : {step.is_done(s) == step.is_done(_) : Bool}; {==}))
    case Cd.Step.wrong{}:
      K1.ff(Sigma<&2, &2, Cd.Val, v0 => K1.P2({s == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>, (%e : {step.is_done(s) == step.is_done(_) : Bool}; {==}))

def raw.same.plain(a: Fs.Turn, b: Nu.Turn, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, ef: K1.No(Bw.Book.found(ds)), h: B.Turn.same.raw(a, b, D.Env{ds, ts}, p)) ->
  B.Turn.same(a, b, D.Env{ds, ts}, p):
  match a b:
    case Fs.Turn.halt{_} Nu.Turn.halt{_}:
      h
    case Fs.Turn.ask{_, +k} Nu.Turn.ask{_, +u}:
      (er, w) = h
      (er, (%Equal.sym(Bool, Bw.Book.found(ds), False{}, ef) : B.Waiting.raw(Some{k}, Some{N.Val.with(_, u)}, D.Env{ds, ts}, p); w))
    case Fs.Turn.none{} Nu.Turn.none{}:
      Unit{}
    case Fs.Turn.halt{_} Nu.Turn.ask{_, _}:
      Empty.absurd(Empty, h)
    case Fs.Turn.halt{_} Nu.Turn.none{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.halt{_} Nu.Turn.wrong{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.halt{_} Nu.Turn.more{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.ask{_, _} Nu.Turn.halt{_}:
      Empty.absurd(Empty, h)
    case Fs.Turn.ask{_, _} Nu.Turn.none{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.ask{_, _} Nu.Turn.wrong{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.ask{_, _} Nu.Turn.more{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.none{} Nu.Turn.halt{_}:
      Empty.absurd(Empty, h)
    case Fs.Turn.none{} Nu.Turn.ask{_, _}:
      Empty.absurd(Empty, h)
    case Fs.Turn.none{} Nu.Turn.wrong{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.none{} Nu.Turn.more{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.wrong{} _:
      Empty.absurd(Empty, h)
    case Fs.Turn.more{} _:
      Empty.absurd(Empty, h)

def raw.same.whole(a: Fs.Turn, b: Nu.Turn, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, ef: K1.Yes(Bw.Book.found(ds)), h: B.Turn.same.raw(a, Wa5.Turn.whole(b), D.Env{ds, ts}, p)) ->
  B.Turn.same(a, b, D.Env{ds, ts}, p):
  match a b:
    case Fs.Turn.halt{_} Nu.Turn.halt{_}:
      h
    case Fs.Turn.ask{_, +k} Nu.Turn.ask{_, +u}:
      (er, w) = h
      (er, (%Equal.sym(Bool, Bw.Book.found(ds), True{}, ef) : B.Waiting.raw(Some{k}, Some{N.Val.with(_, u)}, D.Env{ds, ts}, p); w))
    case Fs.Turn.none{} Nu.Turn.none{}:
      Unit{}
    case Fs.Turn.halt{_} Nu.Turn.ask{_, _}:
      Empty.absurd(Empty, h)
    case Fs.Turn.halt{_} Nu.Turn.none{}:
      Empty.absurd(Empty, h)
    case _ Nu.Turn.wrong{}:
      Empty.absurd(Empty, h)
    case _ Nu.Turn.more{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.ask{_, _} Nu.Turn.halt{_}:
      Empty.absurd(Empty, h)
    case Fs.Turn.ask{_, _} Nu.Turn.none{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.none{} Nu.Turn.halt{_}:
      Empty.absurd(Empty, h)
    case Fs.Turn.none{} Nu.Turn.ask{_, _}:
      Empty.absurd(Empty, h)
    case Fs.Turn.wrong{} Nu.Turn.halt{_}:
      Empty.absurd(Empty, h)
    case Fs.Turn.wrong{} Nu.Turn.ask{_, _}:
      Empty.absurd(Empty, h)
    case Fs.Turn.wrong{} Nu.Turn.none{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.more{} Nu.Turn.halt{_}:
      Empty.absurd(Empty, h)
    case Fs.Turn.more{} Nu.Turn.ask{_, _}:
      Empty.absurd(Empty, h)
    case Fs.Turn.more{} Nu.Turn.none{}:
      Empty.absurd(Empty, h)
def words.made.if(fd: Bool, +ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +m: Nat, +t: Cd.State, +v: Nat, ws: Nu.Waits(js, u, ds),
  e: {Cd.State.run(m, Bw.code.of(ds, fd), N.Turn.start.if(fd, u, ds, i)) == Cd.Step.next{t} : Cd.Step},
  h: {Sp.State.words(Bw.code.of(ds, fd), t) == Some{v} : Maybe<&2, Nat>}) -> T.Le(v, Nu.Run.words(1n+m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i))):
  match fd:
    case False{}:
      +t1 = Nv.Book.code(ds)
      +e1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(fd, u, ds, i)) == Cd.Step.next{t} : Cd.Step}; e) : {Cd.State.run(m, t1, N.Turn.start.if(fd, u, ds, i)) == Cd.Step.next{t} : Cd.Step}}
      +e2 = {(%Rs.start.plain(u, ds, i) : {Cd.State.run(m, t1, _) == Cd.Step.next{t} : Cd.Step}; e1) : {Te.run.code(m, ds, u, i) == Cd.Step.next{t} : Cd.Step}}
      +h1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Sp.State.words(_, t) == Some{v} : Maybe<&2, Nat>}; h) : {Sp.State.words(t1, t) == Some{v} : Maybe<&2, Nat>}}
      words.at(m, Nu.Turn.start(u, ds, i), t1, t, v, e2, h1)
    case True{}:
      +t4 = Nu.Turn.start(u, ds, i)
      -t3: Cd.Step = Cd.Step.next{t}
      +kd = Nv.Book.code(ds)
      +t2 = W.Defs.whole(kd)
      +wp = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws))
      +e1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(fd, u, ds, i)) == t3 : Cd.Step}; e) : {Cd.State.run(m, t2, N.Turn.start.if(fd, u, ds, i)) == t3 : Cd.Step}}
      +e2 = {(%Rs.start.whole(u, ds, i) : {Cd.State.run(m, t2, _) == t3 : Cd.Step}; e1) : {Cd.State.run(m, t2, Wt.Turn.start(Wt.Val.may(u), ds, i)) == t3 : Cd.Step}}
      +e3 = {(%Wt.start.whole(u, ds, i) : {Cd.State.run(m, t2, _) == t3 : Cd.Step}; e2) : {Cd.State.run(m, t2, W.Step.whole(t4)) == t3 : Cd.Step}}
      +h1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Sp.State.words(_, t) == Some{v} : Maybe<&2, Nat>}; h) : {Sp.State.words(t2, t) == Some{v} : Maybe<&2, Nat>}}
      %Wt.words.whole(1n+m, kd, t4, Bo.book.k(ds), wp) : T.Le(v, _)
      words.at(m, W.Step.whole(t4), t2, t, v, e3, h1)

# One turn
# --------

# the run of the plain code in the turn of the function u with the input i
def Turn.x(+ds: List<&2, Bk.Def>, ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> R.Cx:
  R.Cx{D.Env{ds, ts}, N.Turn.start(u, ds, i), Nu.Start.words(u, i), 0n, Nil{}, False{}}

# the runs of run_long.bend ask it of the environment of Turn.x
def whole.x(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +p: Fs.Prog, w: L.Whole(p, D.Env{ds, ts})) -> L.Whole(p, R.Cx.env(Turn.x(ds, ts, u, i))):
  (%{{==} : {D.Env{ds, ts} == R.Cx.env(Turn.x(ds, ts, u, i)) : D.Env}} : L.Whole(p, _); w)

def turn.real(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds)) -> N.Real(Turn.x(ds, ts, u, i)):
  (js, (u, (i, (w, ({==}, {==})))))

# the words that K held at some time, the turn holds
def ever.side(first: Bool, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds), -n: Nat, +w: Nat, +v: Nat, at: R.Held.at(first, Turn.x(ds, ts, u, i), n, v), l: T.Le(w, 8n+v)) ->
  Sigma<&2, &2, Nat, j => T.Le(w, 8n+Nu.Turn.words(j, ds, u, i))>:
  match first:
    case True{}:
      +a = Nu.Start.words(u, i)
      +b = Nu.Run.words(0n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i))
      (0n, K1.le.trans(w, 8n+v, 8n+Nat.max(a, b), l, K1.le.trans(v, a, Nat.max(a, b), L1.eq.le(v, a, at), A1.max.l(a, b))))
    case False{}:
      (+m, (+t, (_, (e, h)))) = at
      +a = Nu.Start.words(u, i)
      +b = Nu.Run.words(1n+m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i))
      (1n+m, K1.le.trans(w, 8n+v, 8n+Nat.max(a, b), l, K1.le.trans(v, b, Nat.max(a, b), words.made.if(Bw.Book.found(ds), ds, js, u, i, m, t, v, ws, e, h), A1.max.r(a, b))))

# where the program ends, the plain code ends in the same way
def final.same(r: Fl.Step, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +p: Fs.Prog, +ws: Nu.Waits(js, u, ds), f: L.Final(r, p, Turn.x(ds, ts, u, i)), o: K1.No(Rk.is_next(r))) ->
  Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Step.turn(r), Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>:
  match r:
    case Fl.Step.next{_}:
      K1.ft(Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Turn.more{}, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>, o)
    case Fl.Step.done{+v}:
      ((+m, (+u2, (+d, (+t, at)))), +w) = f
      +t8 = Nv.Book.code(ds)
      -t7 = Te.run.code(m, ds, u, i)
      +t5 = Fs.Val.turn(v)
      -t6 = B.Turn.same(t5, Nu.Book.turn(m, ds, u, i), D.Env{ds, ts}, p)
      -t1: Cd.Step = Cd.Step.done{u2}
      (m, By.bool.of(Bw.Book.found(ds), fd => @at4: {Cd.State.run(m, Bw.code.of(ds, fd), N.Turn.start.if(fd, u, ds, i)) == t1 : Cd.Step} -> t6, +ef => at4 => (+kd = t8; +t4 = Cd.State.run(m, kd, Nu.Turn.start(u, ds, i)); -t3 = Cd.State.run(m, W.Defs.whole(kd), Wt.Turn.start(Wt.Val.may(u), ds, i)); +wp = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws)); +at1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(True{}, u, ds, i)) == t1 : Cd.Step}; at4) : {Cd.State.run(m, W.Defs.whole(kd), N.Turn.start.if(True{}, u, ds, i)) == t1 : Cd.Step}}; +at2 = {(%Rs.start.whole(u, ds, i) : {Cd.State.run(m, W.Defs.whole(kd), _) == t1 : Cd.Step}; at1) : {t3 == t1 : Cd.Step}}; +at3 = {Equal.trans(Cd.Step, W.Step.whole(t4), t3, t1, Equal.sym(Cd.Step, t3, W.Step.whole(t4), Wt.turn.whole(m, ds, u, i, wp)), at2) : {W.Step.whole(t4) == t1 : Cd.Step}}; {\{Tuple: +u0 => \{Tuple: +at0 => eu => (+kd3 = t8; +ea = {Wa5.ask.found(0n, ds, ef, (+k = Imp.Known.work(Imp.Defs.of(ds)); K1.and.r(Imp2.Book.is_found(k, ds), Imp2.Book.is_whole(ds), (%Bot.book.found_whole.eq(k, ds) : K1.Yes(_); ef))), js, u, ws, i, m, u0, at0) : {Nu.Val.turn(W.Val.all(u0)) == Wa5.Turn.whole(Nu.Val.turn(u0)) : Nu.Turn}}; +r0 = {(%Equal.sym(Cd.Val, W.Val.all(u0), u2, eu) : B.Turn.same.raw(t5, Nu.Val.turn(_), D.Env{ds, ts}, p); B.last.same(D.Env{ds, ts}, p, v, u2, d, t, w)) : B.Turn.same.raw(t5, Nu.Val.turn(W.Val.all(u0)), D.Env{ds, ts}, p)}; +r1 = {(%ea : B.Turn.same.raw(t5, _, D.Env{ds, ts}, p); r0) : B.Turn.same.raw(t5, Wa5.Turn.whole(Nu.Val.turn(u0)), D.Env{ds, ts}, p)}; %Equal.sym(Cd.Step, Cd.State.run(m, kd3, Nu.Turn.start(u, ds, i)), Cd.Step.done{u0}, at0) : B.Turn.same(t5, Nu.Step.turn(_), D.Env{ds, ts}, p); raw.same.whole(t5, Nu.Val.turn(u0), ds, ts, p, ef, r1)); \{}}; \{}} : @wd2: Sigma<&2, &2, Cd.Val, v0 => K1.P2({t7 == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == u2 : Cd.Val})> -> t6}(whole.done(t4, u2, at3))), ef => at4 => (+at1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(False{}, u, ds, i)) == t1 : Cd.Step}; at4) : {Cd.State.run(m, t8, N.Turn.start.if(False{}, u, ds, i)) == t1 : Cd.Step}}; +at2 = {(%Rs.start.plain(u, ds, i) : {Cd.State.run(m, t8, _) == t1 : Cd.Step}; at1) : {t7 == t1 : Cd.Step}}; %Equal.sym(Cd.Step, t7, t1, at2) : B.Turn.same(t5, Nu.Step.turn(_), D.Env{ds, ts}, p); raw.same.plain(t5, Nu.Val.turn(u2), ds, ts, p, ef, B.last.same(D.Env{ds, ts}, p, v, u2, d, t, w))))(at))
    case Fl.Step.stuck{}:
      ((+n, e), _) = f
      -t9: Cd.Step = Cd.Step.stuck{}
      (n, (%Equal.sym(Cd.Step, Te.run.code(n, ds, u, i), t9, By.bool(Bw.Book.found(ds), fd2 => @e3: {Cd.State.run(n, Bw.code.of(ds, fd2), N.Turn.start.if(fd2, u, ds, i)) == t9 : Cd.Step} -> {Te.run.code(n, ds, u, i) == t9 : Cd.Step}, e3 => (+kd2 = Nv.Book.code(ds); +wp2 = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws)); +e1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(n, _, N.Turn.start.if(True{}, u, ds, i)) == t9 : Cd.Step}; e3) : {Cd.State.run(n, W.Defs.whole(kd2), N.Turn.start.if(True{}, u, ds, i)) == t9 : Cd.Step}}; +e2 = {(%Rs.start.whole(u, ds, i) : {Cd.State.run(n, W.Defs.whole(kd2), _) == t9 : Cd.Step}; e1) : {Cd.State.run(n, W.Defs.whole(kd2), Wt.Turn.start(Wt.Val.may(u), ds, i)) == t9 : Cd.Step}}; {\{Cd.Step.stuck: e4 => {==}; \{Cd.Step.next: +t2 => e4 => K1.ff({Cd.Step.next{t2} == t9 : Cd.Step}, (%e4 : {step.is_stuck(Cd.Step.next{W.State.whole(t2)}) == step.is_stuck(_) : Bool}; {==})); \{Cd.Step.done: +v2 => e4 => K1.ff({Cd.Step.done{v2} == t9 : Cd.Step}, (%e4 : {step.is_stuck(Cd.Step.done{W.Val.all(v2)}) == step.is_stuck(_) : Bool}; {==})); \{Cd.Step.wrong: e4 => K1.ff({Cd.Step.wrong{} == t9 : Cd.Step}, (%e4 : {step.is_stuck(Cd.Step.wrong{}) == step.is_stuck(_) : Bool}; {==})); \{}}}}} : @s2: Cd.Step -> @e4: {W.Step.whole(s2) == t9 : Cd.Step} -> {s2 == t9 : Cd.Step}}(Cd.State.run(n, kd2, Nu.Turn.start(u, ds, i)), (%Wt.turn.whole(n, ds, u, i, wp2) : {_ == t9 : Cd.Step}; e2))), e3 => (+e1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(n, _, N.Turn.start.if(False{}, u, ds, i)) == t9 : Cd.Step}; e3) : {Cd.State.run(n, Nv.Book.code(ds), N.Turn.start.if(False{}, u, ds, i)) == t9 : Cd.Step}}; (%Rs.start.plain(u, ds, i) : {Cd.State.run(n, Nv.Book.code(ds), _) == t9 : Cd.Step}; e1)))(e)) : B.Turn.same(Fs.Turn.none{}, Nu.Step.turn(_), D.Env{ds, ts}, p); Unit{}))
    case Fl.Step.wrong{}:
      (e, _) = f
      Empty.absurd(Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Turn.wrong{}, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>, e)

def over.end(r: Fl.Step, h: K1.Yes(B.Turn.is_over(Fs.Step.turn(r)))) -> K1.No(Rk.is_next(r)):
  match r:
    case Fl.Step.next{_}:
      K1.ff(K1.No(Rk.is_next(r)), h)
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def past.end(r: Cd.Step, h: K1.Yes(B.Turn.is_past(Nu.Step.turn(r)))) -> K1.No(M.k.is_next(r)):
  match r:
    case Cd.Step.next{_}:
      K1.ff(K1.No(M.k.is_next(r)), h)
    case Cd.Step.done{_}:
      {==}
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      {==}

# A turn of a program p with the templates ts of the book ds, from its first step on
# ----------------------------------------------------------------------------------

def First(-ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, p: Fs.Prog, k: Maybe<&2, Fl.Val>, -u: Maybe<&2, Cd.Val>, i: List<&2, Word(8n)>) -> Data:
  S.Step.right(Te.step.blocks(p, k, i), p, Turn.x(ds, ts, u, i), 0n, 8n)

def first.in(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(p, D.Env{ds, ts}), +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: B.Waiting(k, u, D.Env{ds, ts}, p)) ->
  L.In(Te.step.blocks(p, k, i), D.Env{ds, ts}, p):
  L.in.step(p, D.Env{ds, ts}, w, Fs.Turn.start(k, i), start.within(k, u, i, D.Env{ds, ts}, p, h))

# m steps after the first one
def turn.run(+m: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds),
  h: B.Waiting(k, u, D.Env{ds, ts}, p), b: First(ds, ts, p, k, u, i)) ->
  K1.P2(L.Final(Fl.State.run(m, Fs.Prog.blocks(p), Te.step.blocks(p, k, i)), p, Turn.x(ds, ts, u, i)), R.Ever(Turn.x(ds, ts, u, i), Fs.Run.words(m, Fs.Prog.blocks(p), Te.step.blocks(p, k, i)))):
  L.sound.go(m, Te.step.blocks(p, k, i), 0n, p, Turn.x(ds, ts, u, i), whole.x(ds, ts, u, i, p, w), turn.real(ds, ts, js, u, i, ws), first.in(ds, ts, p, w, k, u, i, h), (0n, (8n, (Rk.ever.zero(Turn.x(ds, ts, u, i)), b))))

def Sames(-t: Fs.Turn, -ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, -p: Fs.Prog, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, j => B.Turn.same(t, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>

def Sames2(-t: Nu.Turn, -ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, m => B.Turn.same(Te.turn.blocks(m, p, k, i), t, D.Env{ds, ts}, p)>

# The laws
# --------

def book.whole(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs)) -> L.Whole(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs)):
  (n, (ds, (hs, ({==}, ({==}, ok)))))

# The turns of a book
# -------------------
#
# E and p are variables here: the environment and the program of a book are long, and Bend
# would unfold them to see that E is made of its two parts.

def book.defs(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> {D.Env.book(B.Book.env(n, ds, hs)) == ds : List<&2, Bk.Def>}:
  {==}

def sound.env(E: D.Env, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Te.step.blocks(p, k, i), p, B.Turn.cx(E, u, i), 0n, 8n), +o: K1.Yes(B.Turn.is_over(Te.turn.blocks(m, p, k, i)))) -> Sigma<&2, &2, Nat, j => B.Turn.same(Te.turn.blocks(m, p, k, i), Nu.Book.turn(j, ds, u, i), E, p)>:
  match E:
    case D.Env{+ds2, +ts}:
      %d : Sigma<&2, &2, Nat, j => B.Turn.same(Te.turn.blocks(m, p, k, i), Nu.Book.turn(j, _, u, i), E, p)>
      By.nat(m, m2 => @o2: K1.Yes(B.Turn.is_over(Te.turn.blocks(m2, p, k, i))) -> Sames(Te.turn.blocks(m2, p, k, i), ds2, ts, p, u, i), o2 => K1.ff(Sames(Fs.Turn.more{}, ds2, ts, p, u, i), o2), +m0 => o2 => (+r = Fl.State.run(m0, Fs.Prog.blocks(p), Te.step.blocks(p, k, i)); final.same(r, ds2, ts, js, u, i, p, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), K1.p2.fst(L.Final(r, p, Turn.x(ds2, ts, u, i)), R.Ever(Turn.x(ds2, ts, u, i), Fs.Run.words(m0, Fs.Prog.blocks(p), Te.step.blocks(p, k, i))), turn.run(m0, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b)), over.end(r, o2))))(o)

def complete.env(E: D.Env, +j: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Te.step.blocks(p, k, i), p, B.Turn.cx(E, u, i), 0n, 8n), +o: K1.Yes(B.Turn.is_past(Nu.Book.turn(j, ds, u, i)))) -> Sigma<&2, &2, Nat, m => B.Turn.same(Te.turn.blocks(m, p, k, i), Nu.Book.turn(j, ds, u, i), E, p)>:
  match E:
    case D.Env{+ds2, +ts}:
      +t7 = Nu.Turn.start(u, ds2, i)
      +t6 = Nv.Book.code(ds2)
      +t4 = Te.step.blocks(p, k, i)
      %d : Sigma<&2, &2, Nat, m => B.Turn.same(Te.turn.blocks(m, p, k, i), Nu.Book.turn(j, _, u, i), E, p)>
      {\{Tuple: +m2 => ne => (+r = Fl.State.run(m2, Fs.Prog.blocks(p), t4); +t5 = Fs.Step.turn(r); (1n+m2, {\{Tuple: +j2 => g0 => (+g = {g0 : B.Turn.same(t5, Nu.Book.turn(j2, ds2, u, i), D.Env{ds2, ts}, p)}; +kd2 = t6; +s = t7; +t3 = Cd.State.run(j, kd2, s); +t2 = Cd.State.run(j2, kd2, s); %{{\{Tuple: b => k => By.bool(b, b22 => @l2: K1.Data.if(b22, T.Le(j2, j), T.Le(j, j2)) -> {t2 == t3 : Cd.Step}, l2 => Equal.sym(Cd.Step, t3, t2, M.k.stays(j2, j, kd2, s, past.end(t2, {\{Nu.Turn.halt: _ => _ => h2 => {==}; \{Nu.Turn.ask: _ => _ => _ => h2 => {==}; \{Nu.Turn.none: _ => h2 => {==}; \{Nu.Turn.wrong: _ => h2 => {==}; \{Nu.Turn.more: \{Fs.Turn.halt: _ => h2 => K1.absurd.of2(h2); \{Fs.Turn.ask: _ => _ => h2 => K1.absurd.of2(h2); \{Fs.Turn.none: h2 => K1.absurd.of2(h2); \{Fs.Turn.wrong: h2 => K1.absurd.of2(h2); \{Fs.Turn.more: h2 => K1.absurd.of2(h2); \{}}}}}}; \{}}}}}} : @b2: Nu.Turn -> @a2: Fs.Turn -> @h2: B.Turn.same(a2, b2, D.Env{ds2, ts}, p) -> K1.Yes(B.Turn.is_past(b2))}(Nu.Book.turn(j2, ds2, u, i), t5, g)), l2)), l2 => M.k.stays(j, j2, kd2, s, past.end(t3, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : K1.Yes(B.Turn.is_past(Nu.Book.turn(j, _, u, i))); o)), l2))(k); \{}} : @l3: K1.Alt(T.Le(j2, j), T.Le(j, j2)) -> {t2 == t3 : Cd.Step}}(M.le.total(j2, j)) : {t2 == t3 : Cd.Step}} : B.Turn.same(t5, Nu.Step.turn(_), D.Env{ds2, ts}, p); g); \{}} : @h3: Sames(t5, ds2, ts, p, u, i) -> B.Turn.same(t5, Nu.Book.turn(j, ds2, u, i), D.Env{ds2, ts}, p)}(final.same(r, ds2, ts, js, u, i, p, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), K1.p2.fst(L.Final(r, p, Turn.x(ds2, ts, u, i)), R.Ever(Turn.x(ds2, ts, u, i), Fs.Run.words(m2, Fs.Prog.blocks(p), t4)), turn.run(m2, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b)), ne)))); \{}} : @e2: L.Ends(t4, p) -> Sames2(Nu.Book.turn(j, ds2, u, i), ds2, ts, p, k, i)}(L.ends.all(j, p, Turn.x(ds2, ts, u, i), whole.x(ds2, ts, u, i, p, w), turn.real(ds2, ts, js, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws)), j, By.bool(Bw.Book.found(ds2), fd => K1.No(M.k.is_next(Cd.State.run(j, Bw.code.of(ds2, fd), N.Turn.start.if(fd, u, ds2, i)))), (+kd = t6; +t1 = Cd.State.run(j, kd, t7); +wp = Kt.turn.wp(ds2, u, i, Kt.waits.wk(js, ds2, u, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws))); %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds2, True{}, Nv.Sigs.of(ds2)), W.Defs.whole(kd), Bw.code.whole(ds2, Nv.Sigs.of(ds2))) : K1.No(M.k.is_next(Cd.State.run(j, _, N.Turn.start.if(True{}, u, ds2, i)))); %Equal.sym(Cd.Step, N.Turn.start.if(True{}, u, ds2, i), Wt.Turn.start(Wt.Val.may(u), ds2, i), Rs.start.whole(u, ds2, i)) : K1.No(M.k.is_next(Cd.State.run(j, W.Defs.whole(kd), _))); %Equal.sym(Cd.Step, Cd.State.run(j, W.Defs.whole(kd), Wt.Turn.start(Wt.Val.may(u), ds2, i)), W.Step.whole(t1), Wt.turn.whole(j, ds2, u, i, wp)) : K1.No(M.k.is_next(_)); %Equal.sym(Bool, M.k.is_next(W.Step.whole(t1)), M.k.is_next(t1), {\{Cd.Step.next: _ => {==}; \{Cd.Step.done: _ => {==}; \{Cd.Step.stuck: {==}; \{Cd.Step.wrong: {==}; \{}}}}} : @s2: Cd.Step -> {M.k.is_next(W.Step.whole(s2)) == M.k.is_next(s2) : Bool}}(t1)) : K1.No(_); past.end(t1, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : K1.Yes(B.Turn.is_past(Nu.Book.turn(j, _, u, i))); o))), (%Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds2, False{}, Nv.Sigs.of(ds2)), t6, Bw.code.plain(ds2, Nv.Sigs.of(ds2))) : K1.No(M.k.is_next(Cd.State.run(j, _, N.Turn.start.if(False{}, u, ds2, i)))); %Equal.sym(Cd.Step, N.Turn.start.if(False{}, u, ds2, i), t7, Rs.start.plain(u, ds2, i)) : K1.No(M.k.is_next(Cd.State.run(j, t6, _))); past.end(Te.run.code(j, ds2, u, i), (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : K1.Yes(B.Turn.is_past(Nu.Book.turn(j, _, u, i))); o)))), t4, 0n, 8n, first.in(ds2, ts, p, w, k, u, i, h), b, K1.le.refl(j), K1.le.refl(8n)))

def words.env(E: D.Env, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Te.step.blocks(p, k, i), p, B.Turn.cx(E, u, i), 0n, 8n)) -> Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, ds, u, i))>:
  match E:
    case D.Env{+ds2, +ts}:
      +t2 = Fs.Prog.blocks(p)
      +t1 = Turn.x(ds2, ts, u, i)
      %d : Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, t2, k, i), 8n+Nu.Turn.words(j, _, u, i))>
      +ws2 = {(%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws) : Nu.Waits(js, u, ds2)}
      {\{Tuple: n => \{Tuple: first => \{Tuple: v => \{Tuple: at => l => ever.side(first, ds2, ts, js, u, i, ws2, n, Fs.Turn.words(m, t2, k, i), v, at, l); \{}}; \{}}; \{}}; \{}} : @h2: R.Ever(t1, Fs.Turn.words(m, t2, k, i)) -> Sigma<&2, &2, Nat, j3 => T.Le(Fs.Turn.words(m, t2, k, i), 8n+Nu.Turn.words(j3, ds2, u, i))>}(By.nat(m, m2 => R.Ever(t1, Fs.Turn.words(m2, t2, k, i)), Rk.ever.zero(t1), +m0 => (+r = Te.step.blocks(p, k, i); Rk.ever.max(t1, Fs.State.words(Fs.Turn.start(k, i)), Fs.Run.words(m0, t2, r), (0n, (True{}, (R.Cx.words(t1), ({==}, K1.le.trans(Fs.State.words(Fs.Turn.start(k, i)), R.Cx.words(t1), 8n+R.Cx.words(t1), start.words(k, u, i, D.Env{ds2, ts}, p, h), L1.le.up(8n, R.Cx.words(t1))))))), K1.p2.snd(L.Final(Fl.State.run(m0, t2, r), p, t1), R.Ever(t1, Fs.Run.words(m0, t2, r)), turn.run(m0, ds2, ts, p, w, js, k, u, i, ws2, h, b))))))

def exs.sound(-t: Fs.Turn, -ds: List<&2, Bk.Def>, -E: D.Env, -p: Fs.Prog, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, h: Sigma<&2, &2, Nat, j => B.Turn.same(t, Nu.Book.turn(j, ds, u, i), E, p)>) -> &j: Nat -> B.Turn.same(t, Nu.Book.turn(j, ds, u, i), E, p):
  (j, g) = h
  (j, g)

def exs.complete(-t: Nu.Turn, -E: D.Env, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, h: Sigma<&2, &2, Nat, m => B.Turn.same(Te.turn.blocks(m, p, k, i), t, E, p)>) -> &m: Nat -> B.Turn.same(Te.turn.blocks(m, p, k, i), t, E, p):
  (m, g) = h
  (m, g)

def exs.words(-w: Nat, -ds: List<&2, Bk.Def>, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, h: Sigma<&2, &2, Nat, j => T.Le(w, 8n+Nu.Turn.words(j, ds, u, i))>) -> &j: Nat -> K1.Yes(Nat.is_le(w, 8n+Nu.Turn.words(j, ds, u, i))):
  (j, g) = h
  (j, g)

def B.turn.sound(n, ds, hs, ok, js, k, u, w, h, i, m, over):
  +ok2 = {ok : Bp.Homes.are_ok(n, ds, hs)}
  +w2 = {w : Nu.Waits(js, u, ds)}
  +h2 = {h : B.Waiting(k, u, B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))}
  exs.sound(Fs.Flow.turn(m, Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), k, i), ds, B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs), u, i,
    sound.env(B.Book.env(n, ds, hs), m, ds, Bp.Book.prog(n, ds, hs), book.defs(n, ds, hs), book.whole(n, ds, hs, ok2), js, k, u, i, w2, h2, B.turn.begins(n, ds, hs, ok2, js, k, u, w2, h2, i), over))

def B.turn.complete(n, ds, hs, ok, js, k, u, w, h, i, j, over):
  +ok2 = {ok : Bp.Homes.are_ok(n, ds, hs)}
  +w2 = {w : Nu.Waits(js, u, ds)}
  +h2 = {h : B.Waiting(k, u, B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))}
  exs.complete(Nu.Book.turn(j, ds, u, i), B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs), k, i,
    complete.env(B.Book.env(n, ds, hs), j, ds, Bp.Book.prog(n, ds, hs), book.defs(n, ds, hs), book.whole(n, ds, hs, ok2), js, k, u, i, w2, h2, B.turn.begins(n, ds, hs, ok2, js, k, u, w2, h2, i), over))

def B.turn.words(n, ds, hs, ok, js, k, u, w, h, i, m):
  +ok2 = {ok : Bp.Homes.are_ok(n, ds, hs)}
  +w2 = {w : Nu.Waits(js, u, ds)}
  +h2 = {h : B.Waiting(k, u, B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))}
  exs.words(Fs.Turn.words(m, Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), k, i), ds, u, i,
    words.env(B.Book.env(n, ds, hs), m, ds, Bp.Book.prog(n, ds, hs), book.defs(n, ds, hs), book.whole(n, ds, hs, ok2), js, k, u, i, w2, h2, B.turn.begins(n, ds, hs, ok2, js, k, u, w2, h2, i)))
