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
import ./tab_kit.bend as K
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
      %Equal.sym(List<&2, Nt.Home>, Bp.Val.homes(Fs.Bytes.val(i), Nil{}), Nil{}, bytes.homes(i, Nil{})) : R.True(Bp.Homes.within(Con{Nt.Home.rt{}, _}, S.Env.names(E), S.Prog.parts(p)))
      {==}
    case Some{+f} Some{_}:
      (_, (_, w)) = h
      %Equal.sym(List<&2, Nt.Home>, Bp.Val.homes(Fs.Bytes.val(i), Nil{}), Nil{}, bytes.homes(i, Nil{})) : R.True(Bp.Homes.within(Bp.Val.homes(f, _), S.Env.names(E), S.Prog.parts(p)))
      w
    case None{} Some{_}:
      Empty.absurd(S.Within(Fs.Turn.start(k, i), S.Env.names(E), p), h)
    case Some{_} None{}:
      Empty.absurd(S.Within(Fs.Turn.start(k, i), S.Env.names(E), p), h)

def start.words(k: Maybe<&2, Fl.Val>, u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +E: D.Env, -p: Fs.Prog, h: B.Waiting(k, u, E, p)) -> T.Le(Fs.State.words(Fs.Turn.start(k, i)), Nu.Start.words(u, i)):
  match k u:
    case None{} None{}:
      +a = Fs.Val.words(Fs.Bytes.val(i), False{})
      %Equal.sym(Nat, Nat.add(Nat.add(a, 0n), 0n), a, Equal.trans(Nat, Nat.add(Nat.add(a, 0n), 0n), Nat.add(a, 0n), a, T.add.zero(Nat.add(a, 0n)), T.add.zero(a))) : T.Le(_, Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{}))
      V.val.words(E, Fs.Bytes.val(i), Sp.Val.of(Pg.Program.bytes(i)), B.input.same(E, i))
    case Some{+f} Some{+g}:
      (d, _) = h
      +fd = Bw.Book.found(D.Env.book(E))
      +g2 = N.Val.with(fd, g)
      +a = Fs.Val.words(f, False{})
      +b = Fs.Val.words(Fs.Bytes.val(i), False{})
      %Equal.sym(Nat, Nat.add(Nat.add(a, b), 0n), Nat.add(a, b), T.add.zero(Nat.add(a, b))) : T.Le(_, Nat.add(Sp.Val.words(g, False{}), Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{})))
      %Tb.own.with(fd, g) : T.Le(Nat.add(a, b), Nat.add(_, Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{})))
      T.le.add(a, Sp.Val.words(g2, False{}), b, Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{}), V.val.words(E, f, g2, d), V.val.words(E, Fs.Bytes.val(i), Sp.Val.of(Pg.Program.bytes(i)), B.input.same(E, i)))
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
      %Equal.sym(Maybe<&2, Nat>, Sp.State.words(kd, t), Some{w}, h) : T.Le(w, Nat.max(Nu.Words.or(_), 0n))
      Rk.max.l(w, 0n)
    case 1n+(+m0) Cd.Step.next{+s0}:
      +a = Nu.Words.or(Sp.State.words(kd, s0))
      +b = Nu.Run.words(1n+m0, kd, Cd.State.step(kd, s0))
      T.le.trans(w, b, Nat.max(a, b), words.at(m0, Cd.State.step(kd, s0), kd, t, w, e, h), Rk.max.r(a, b))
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
  Sigma<&2, &2, Cd.Val, v0 => R.P2({s == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>:
  match s:
    case Cd.Step.done{+v0}:
      (v0, ({==}, Equal.cong(Cd.Step, Cd.Val, z => step.val(z, v), Cd.Step.done{W.Val.all(v0)}, Cd.Step.done{v}, e)))
    case Cd.Step.next{+t}:
      K.ff(Sigma<&2, &2, Cd.Val, v0 => R.P2({s == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>,
        Equal.cong(Cd.Step, Bool, z => step.is_done(z), Cd.Step.next{W.State.whole(t)}, Cd.Step.done{v}, e))
    case Cd.Step.stuck{}:
      K.ff(Sigma<&2, &2, Cd.Val, v0 => R.P2({s == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>,
        Equal.cong(Cd.Step, Bool, z => step.is_done(z), s, Cd.Step.done{v}, e))
    case Cd.Step.wrong{}:
      K.ff(Sigma<&2, &2, Cd.Val, v0 => R.P2({s == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>,
        Equal.cong(Cd.Step, Bool, z => step.is_done(z), s, Cd.Step.done{v}, e))

def raw.same.plain(a: Fs.Turn, b: Nu.Turn, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, ef: {Bw.Book.found(ds) == False{} : Bool}, h: B.Turn.same.raw(a, b, D.Env{ds, ts}, p)) ->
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

def raw.same.whole(a: Fs.Turn, b: Nu.Turn, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, ef: {Bw.Book.found(ds) == True{} : Bool}, h: B.Turn.same.raw(a, Wa5.Turn.whole(b), D.Env{ds, ts}, p)) ->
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
    case Fs.Turn.wrong{} Nu.Turn.halt{_}:
      Empty.absurd(Empty, h)
    case Fs.Turn.wrong{} Nu.Turn.ask{_, _}:
      Empty.absurd(Empty, h)
    case Fs.Turn.wrong{} Nu.Turn.none{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.wrong{} Nu.Turn.wrong{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.wrong{} Nu.Turn.more{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.more{} Nu.Turn.halt{_}:
      Empty.absurd(Empty, h)
    case Fs.Turn.more{} Nu.Turn.ask{_, _}:
      Empty.absurd(Empty, h)
    case Fs.Turn.more{} Nu.Turn.none{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.more{} Nu.Turn.wrong{}:
      Empty.absurd(Empty, h)
    case Fs.Turn.more{} Nu.Turn.more{}:
      Empty.absurd(Empty, h)

def words.made.if(fd: Bool, +ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +m: Nat, +t: Cd.State, +v: Nat, ws: Nu.Waits(js, u, ds),
  e: {Cd.State.run(m, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Turn.start.if(fd, u, ds, i)) == Cd.Step.next{t} : Cd.Step},
  h: {Sp.State.words(Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), t) == Some{v} : Maybe<&2, Nat>}) -> T.Le(v, Nu.Run.words(1n+m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i))):
  match fd:
    case False{}:
      +e1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(fd, u, ds, i)) == Cd.Step.next{t} : Cd.Step}; e) : {Cd.State.run(m, Nv.Book.code(ds), N.Turn.start.if(fd, u, ds, i)) == Cd.Step.next{t} : Cd.Step}}
      +e2 = {(%Rs.start.plain(u, ds, i) : {Cd.State.run(m, Nv.Book.code(ds), _) == Cd.Step.next{t} : Cd.Step}; e1) : {Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)) == Cd.Step.next{t} : Cd.Step}}
      +h1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Sp.State.words(_, t) == Some{v} : Maybe<&2, Nat>}; h) : {Sp.State.words(Nv.Book.code(ds), t) == Some{v} : Maybe<&2, Nat>}}
      words.at(m, Nu.Turn.start(u, ds, i), Nv.Book.code(ds), t, v, e2, h1)
    case True{}:
      +kd = Nv.Book.code(ds)
      +wp = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws))
      +e1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(fd, u, ds, i)) == Cd.Step.next{t} : Cd.Step}; e) : {Cd.State.run(m, W.Defs.whole(kd), N.Turn.start.if(fd, u, ds, i)) == Cd.Step.next{t} : Cd.Step}}
      +e2 = {(%Rs.start.whole(u, ds, i) : {Cd.State.run(m, W.Defs.whole(kd), _) == Cd.Step.next{t} : Cd.Step}; e1) : {Cd.State.run(m, W.Defs.whole(kd), Wt.Turn.start(Wt.Val.may(u), ds, i)) == Cd.Step.next{t} : Cd.Step}}
      +e3 = {(%Wt.start.whole(u, ds, i) : {Cd.State.run(m, W.Defs.whole(kd), _) == Cd.Step.next{t} : Cd.Step}; e2) : {Cd.State.run(m, W.Defs.whole(kd), W.Step.whole(Nu.Turn.start(u, ds, i))) == Cd.Step.next{t} : Cd.Step}}
      +h1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Sp.State.words(_, t) == Some{v} : Maybe<&2, Nat>}; h) : {Sp.State.words(W.Defs.whole(kd), t) == Some{v} : Maybe<&2, Nat>}}
      %Wt.words.whole(1n+m, kd, Nu.Turn.start(u, ds, i), Bo.book.k(ds), wp) : T.Le(v, _)
      words.at(m, W.Step.whole(Nu.Turn.start(u, ds, i)), W.Defs.whole(kd), t, v, e3, h1)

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
      (0n, T.le.trans(w, 8n+v, 8n+Nat.max(a, b), l, T.le.trans(v, a, Nat.max(a, b), T.le.eq(v, a, at), Rk.max.l(a, b))))
    case False{}:
      (+m, (+t, (_, (e, h)))) = at
      +a = Nu.Start.words(u, i)
      +b = Nu.Run.words(1n+m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i))
      (1n+m, T.le.trans(w, 8n+v, 8n+Nat.max(a, b), l, T.le.trans(v, b, Nat.max(a, b), words.made.if(Bw.Book.found(ds), ds, js, u, i, m, t, v, ws, e, h), Rk.max.r(a, b))))

# where the program ends, the plain code ends in the same way
def final.same(r: Fl.Step, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +p: Fs.Prog, +ws: Nu.Waits(js, u, ds), f: L.Final(r, p, Turn.x(ds, ts, u, i)), o: {Rk.is_next(r) == False{} : Bool}) ->
  Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Step.turn(r), Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>:
  match r:
    case Fl.Step.next{_}:
      K.ft(Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Turn.more{}, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>, o)
    case Fl.Step.done{+v}:
      ((+m, (+u2, (+d, (+t, at)))), +w) = f
      (m, By.bool.of(Bw.Book.found(ds), fd => @at4: {Cd.State.run(m, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Turn.start.if(fd, u, ds, i)) == Cd.Step.done{u2} : Cd.Step} -> B.Turn.same(Fs.Val.turn(v), Nu.Book.turn(m, ds, u, i), D.Env{ds, ts}, p), +ef => at4 => (+kd = Nv.Book.code(ds); +wp = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws)); +at1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.done{u2} : Cd.Step}; at4) : {Cd.State.run(m, W.Defs.whole(kd), N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.done{u2} : Cd.Step}}; +at2 = {(%Rs.start.whole(u, ds, i) : {Cd.State.run(m, W.Defs.whole(kd), _) == Cd.Step.done{u2} : Cd.Step}; at1) : {Cd.State.run(m, W.Defs.whole(kd), Wt.Turn.start(Wt.Val.may(u), ds, i)) == Cd.Step.done{u2} : Cd.Step}}; +at3 = {Equal.trans(Cd.Step, W.Step.whole(Cd.State.run(m, kd, Nu.Turn.start(u, ds, i))), Cd.State.run(m, W.Defs.whole(kd), Wt.Turn.start(Wt.Val.may(u), ds, i)), Cd.Step.done{u2}, Equal.sym(Cd.Step, Cd.State.run(m, W.Defs.whole(kd), Wt.Turn.start(Wt.Val.may(u), ds, i)), W.Step.whole(Cd.State.run(m, kd, Nu.Turn.start(u, ds, i))), Wt.turn.whole(m, ds, u, i, wp)), at2) : {W.Step.whole(Cd.State.run(m, kd, Nu.Turn.start(u, ds, i))) == Cd.Step.done{u2} : Cd.Step}}; {\{Tuple: +u0 => \{Tuple: +at0 => +eu => (+kd3 = Nv.Book.code(ds); +ea = {Wa5.ask.found(0n, ds, ef, Bw.found.whole(ds, ef), js, u, ws, i, m, u0, at0) : {Nu.Val.turn(W.Val.all(u0)) == Wa5.Turn.whole(Nu.Val.turn(u0)) : Nu.Turn}}; +r0 = {(%Equal.sym(Cd.Val, W.Val.all(u0), u2, eu) : B.Turn.same.raw(Fs.Val.turn(v), Nu.Val.turn(_), D.Env{ds, ts}, p); B.last.same(D.Env{ds, ts}, p, v, u2, d, t, w)) : B.Turn.same.raw(Fs.Val.turn(v), Nu.Val.turn(W.Val.all(u0)), D.Env{ds, ts}, p)}; +r1 = {(%ea : B.Turn.same.raw(Fs.Val.turn(v), _, D.Env{ds, ts}, p); r0) : B.Turn.same.raw(Fs.Val.turn(v), Wa5.Turn.whole(Nu.Val.turn(u0)), D.Env{ds, ts}, p)}; %Equal.sym(Cd.Step, Cd.State.run(m, kd3, Nu.Turn.start(u, ds, i)), Cd.Step.done{u0}, at0) : B.Turn.same(Fs.Val.turn(v), Nu.Step.turn(_), D.Env{ds, ts}, p); raw.same.whole(Fs.Val.turn(v), Nu.Val.turn(u0), ds, ts, p, ef, r1)); \{}}; \{}} : @wd2: Sigma<&2, &2, Cd.Val, v0 => R.P2({Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)) == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == u2 : Cd.Val})> -> B.Turn.same(Fs.Val.turn(v), Nu.Book.turn(m, ds, u, i), D.Env{ds, ts}, p)}(whole.done(Cd.State.run(m, kd, Nu.Turn.start(u, ds, i)), u2, at3))), +ef => at4 => (+at1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.done{u2} : Cd.Step}; at4) : {Cd.State.run(m, Nv.Book.code(ds), N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.done{u2} : Cd.Step}}; +at2 = {(%Rs.start.plain(u, ds, i) : {Cd.State.run(m, Nv.Book.code(ds), _) == Cd.Step.done{u2} : Cd.Step}; at1) : {Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)) == Cd.Step.done{u2} : Cd.Step}}; %Equal.sym(Cd.Step, Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), Cd.Step.done{u2}, at2) : B.Turn.same(Fs.Val.turn(v), Nu.Step.turn(_), D.Env{ds, ts}, p); raw.same.plain(Fs.Val.turn(v), Nu.Val.turn(u2), ds, ts, p, ef, B.last.same(D.Env{ds, ts}, p, v, u2, d, t, w))))(at))
    case Fl.Step.stuck{}:
      ((+n, e), _) = f
      (n, (%Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), Cd.Step.stuck{}, By.bool(Bw.Book.found(ds), fd2 => @e3: {Cd.State.run(n, Bw.Defs.code(ds, fd2, Nv.Sigs.of(ds)), N.Turn.start.if(fd2, u, ds, i)) == Cd.Step.stuck{} : Cd.Step} -> {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)) == Cd.Step.stuck{} : Cd.Step}, e3 => (+kd2 = Nv.Book.code(ds); +wp2 = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws)); +e1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(n, _, N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.stuck{} : Cd.Step}; e3) : {Cd.State.run(n, W.Defs.whole(kd2), N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.stuck{} : Cd.Step}}; +e2 = {(%Rs.start.whole(u, ds, i) : {Cd.State.run(n, W.Defs.whole(kd2), _) == Cd.Step.stuck{} : Cd.Step}; e1) : {Cd.State.run(n, W.Defs.whole(kd2), Wt.Turn.start(Wt.Val.may(u), ds, i)) == Cd.Step.stuck{} : Cd.Step}}; {\{Cd.Step.stuck: e4 => {==}; \{Cd.Step.next: +t2 => e4 => K.ff({Cd.Step.next{t2} == Cd.Step.stuck{} : Cd.Step}, Equal.cong(Cd.Step, Bool, z => step.is_stuck(z), Cd.Step.next{W.State.whole(t2)}, Cd.Step.stuck{}, e4)); \{Cd.Step.done: +v2 => e4 => K.ff({Cd.Step.done{v2} == Cd.Step.stuck{} : Cd.Step}, Equal.cong(Cd.Step, Bool, z => step.is_stuck(z), Cd.Step.done{W.Val.all(v2)}, Cd.Step.stuck{}, e4)); \{Cd.Step.wrong: e4 => K.ff({Cd.Step.wrong{} == Cd.Step.stuck{} : Cd.Step}, Equal.cong(Cd.Step, Bool, z => step.is_stuck(z), Cd.Step.wrong{}, Cd.Step.stuck{}, e4)); \{}}}}} : @s2: Cd.Step -> @e4: {W.Step.whole(s2) == Cd.Step.stuck{} : Cd.Step} -> {s2 == Cd.Step.stuck{} : Cd.Step}}(Cd.State.run(n, kd2, Nu.Turn.start(u, ds, i)), Equal.trans(Cd.Step, W.Step.whole(Cd.State.run(n, kd2, Nu.Turn.start(u, ds, i))), Cd.State.run(n, W.Defs.whole(kd2), Wt.Turn.start(Wt.Val.may(u), ds, i)), Cd.Step.stuck{}, Equal.sym(Cd.Step, Cd.State.run(n, W.Defs.whole(kd2), Wt.Turn.start(Wt.Val.may(u), ds, i)), W.Step.whole(Cd.State.run(n, kd2, Nu.Turn.start(u, ds, i))), Wt.turn.whole(n, ds, u, i, wp2)), e2))), e3 => (+e1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(n, _, N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.stuck{} : Cd.Step}; e3) : {Cd.State.run(n, Nv.Book.code(ds), N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.stuck{} : Cd.Step}}; (%Rs.start.plain(u, ds, i) : {Cd.State.run(n, Nv.Book.code(ds), _) == Cd.Step.stuck{} : Cd.Step}; e1)))(e)) : B.Turn.same(Fs.Turn.none{}, Nu.Step.turn(_), D.Env{ds, ts}, p); Unit{}))
    case Fl.Step.wrong{}:
      (e, _) = f
      Empty.absurd(Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Turn.wrong{}, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>, e)

def over.end(r: Fl.Step, h: R.True(B.Turn.is_over(Fs.Step.turn(r)))) -> {Rk.is_next(r) == False{} : Bool}:
  match r:
    case Fl.Step.next{_}:
      K.ff({Rk.is_next(r) == False{} : Bool}, h)
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def past.end(r: Cd.Step, h: R.True(B.Turn.is_past(Nu.Step.turn(r)))) -> {M.k.is_next(r) == False{} : Bool}:
  match r:
    case Cd.Step.next{_}:
      K.ff({M.k.is_next(r) == False{} : Bool}, h)
    case Cd.Step.done{_}:
      {==}
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      {==}

# A turn of a program p with the templates ts of the book ds, from its first step on
# ----------------------------------------------------------------------------------

def First(-ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, p: Fs.Prog, k: Maybe<&2, Fl.Val>, -u: Maybe<&2, Cd.Val>, i: List<&2, Word(8n)>) -> Data:
  S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, Turn.x(ds, ts, u, i), 0n, 8n)

def first.in(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(p, D.Env{ds, ts}), +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: B.Waiting(k, u, D.Env{ds, ts}, p)) ->
  L.In(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), D.Env{ds, ts}, p):
  L.in.step(p, D.Env{ds, ts}, w, Fs.Turn.start(k, i), start.within(k, u, i, D.Env{ds, ts}, p, h))

# m steps after the first one
def turn.run(+m: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds),
  h: B.Waiting(k, u, D.Env{ds, ts}, p), b: First(ds, ts, p, k, u, i)) ->
  R.P2(L.Final(Fl.State.run(m, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i))), p, Turn.x(ds, ts, u, i)), R.Ever(Turn.x(ds, ts, u, i), Fs.Run.words(m, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i))))):
  L.sound.go(m, Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), 0n, p, Turn.x(ds, ts, u, i), whole.x(ds, ts, u, i, p, w), turn.real(ds, ts, js, u, i, ws), first.in(ds, ts, p, w, k, u, i, h), (0n, (8n, (Rk.ever.zero(Turn.x(ds, ts, u, i)), b))))

def Sames(-t: Fs.Turn, -ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, -p: Fs.Prog, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, j => B.Turn.same(t, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>

def Sames2(-t: Nu.Turn, -ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, D.Env{ds, ts}, p)>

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
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, B.Turn.cx(E, u, i), 0n, 8n), +o: R.True(B.Turn.is_over(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)))) -> Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>:
  match E:
    case D.Env{+ds2, +ts}:
      %d : Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, _, u, i), E, p)>
      By.nat(m, m2 => @o2: R.True(B.Turn.is_over(Fs.Flow.turn(m2, Fs.Prog.blocks(p), k, i))) -> Sames(Fs.Flow.turn(m2, Fs.Prog.blocks(p), k, i), ds2, ts, p, u, i), o2 => K.ff(Sames(Fs.Turn.more{}, ds2, ts, p, u, i), o2), +m0 => o2 => (+r = Fl.State.run(m0, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i))); final.same(r, ds2, ts, js, u, i, p, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), K.fst(L.Final(r, p, Turn.x(ds2, ts, u, i)), R.Ever(Turn.x(ds2, ts, u, i), Fs.Run.words(m0, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))), turn.run(m0, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b)), over.end(r, o2))))(o)

def complete.env(E: D.Env, +j: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, B.Turn.cx(E, u, i), 0n, 8n), +o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i)))) -> Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>:
  match E:
    case D.Env{+ds2, +ts}:
      %d : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, _, u, i), E, p)>
      {\{Tuple: +m2 => ne => (+r = Fl.State.run(m2, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i))); (1n+m2, {\{Tuple: +j2 => g0 => (+g = {g0 : B.Turn.same(Fs.Step.turn(r), Nu.Book.turn(j2, ds2, u, i), D.Env{ds2, ts}, p)}; +kd2 = Nv.Book.code(ds2); +s = Nu.Turn.start(u, ds2, i); %M.k.same(j2, j, kd2, s, past.end(Cd.State.run(j2, kd2, s), {\{Nu.Turn.halt: _ => _ => h2 => {==}; \{Nu.Turn.ask: _ => _ => _ => h2 => {==}; \{Nu.Turn.none: _ => h2 => {==}; \{Nu.Turn.wrong: _ => h2 => {==}; \{Nu.Turn.more: \{Fs.Turn.halt: _ => h2 => Empty.absurd(R.True(False{}), h2); \{Fs.Turn.ask: _ => _ => h2 => Empty.absurd(R.True(False{}), h2); \{Fs.Turn.none: h2 => Empty.absurd(R.True(False{}), h2); \{Fs.Turn.wrong: h2 => Empty.absurd(R.True(False{}), h2); \{Fs.Turn.more: h2 => Empty.absurd(R.True(False{}), h2); \{}}}}}}; \{}}}}}} : @b2: Nu.Turn -> @a2: Fs.Turn -> @h2: B.Turn.same(a2, b2, D.Env{ds2, ts}, p) -> R.True(B.Turn.is_past(b2))}(Nu.Book.turn(j2, ds2, u, i), Fs.Step.turn(r), g)), past.end(Cd.State.run(j, kd2, s), (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : R.True(B.Turn.is_past(Nu.Book.turn(j, _, u, i))); o))) : B.Turn.same(Fs.Step.turn(r), Nu.Step.turn(_), D.Env{ds2, ts}, p); g); \{}} : @h3: Sames(Fs.Step.turn(r), ds2, ts, p, u, i) -> B.Turn.same(Fs.Step.turn(r), Nu.Book.turn(j, ds2, u, i), D.Env{ds2, ts}, p)}(final.same(r, ds2, ts, js, u, i, p, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), K.fst(L.Final(r, p, Turn.x(ds2, ts, u, i)), R.Ever(Turn.x(ds2, ts, u, i), Fs.Run.words(m2, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))), turn.run(m2, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b)), ne)))); \{}} : @e2: L.Ends(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p) -> Sames2(Nu.Book.turn(j, ds2, u, i), ds2, ts, p, k, i)}(L.ends(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, Turn.x(ds2, ts, u, i), whole.x(ds2, ts, u, i, p, w), turn.real(ds2, ts, js, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws)), j, By.bool(Bw.Book.found(ds2), fd => {M.k.is_next(Cd.State.run(j, Bw.Defs.code(ds2, fd, Nv.Sigs.of(ds2)), N.Turn.start.if(fd, u, ds2, i))) == False{} : Bool}, (+kd = Nv.Book.code(ds2); +wp = Kt.turn.wp(ds2, u, i, Kt.waits.wk(js, ds2, u, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws))); %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds2, True{}, Nv.Sigs.of(ds2)), W.Defs.whole(kd), Bw.code.whole(ds2, Nv.Sigs.of(ds2))) : {M.k.is_next(Cd.State.run(j, _, N.Turn.start.if(True{}, u, ds2, i))) == False{} : Bool}; %Equal.sym(Cd.Step, N.Turn.start.if(True{}, u, ds2, i), Wt.Turn.start(Wt.Val.may(u), ds2, i), Rs.start.whole(u, ds2, i)) : {M.k.is_next(Cd.State.run(j, W.Defs.whole(kd), _)) == False{} : Bool}; %Equal.sym(Cd.Step, Cd.State.run(j, W.Defs.whole(kd), Wt.Turn.start(Wt.Val.may(u), ds2, i)), W.Step.whole(Cd.State.run(j, kd, Nu.Turn.start(u, ds2, i))), Wt.turn.whole(j, ds2, u, i, wp)) : {M.k.is_next(_) == False{} : Bool}; %Equal.sym(Bool, M.k.is_next(W.Step.whole(Cd.State.run(j, kd, Nu.Turn.start(u, ds2, i)))), M.k.is_next(Cd.State.run(j, kd, Nu.Turn.start(u, ds2, i))), {\{Cd.Step.next: _ => {==}; \{Cd.Step.done: _ => {==}; \{Cd.Step.stuck: {==}; \{Cd.Step.wrong: {==}; \{}}}}} : @s2: Cd.Step -> {M.k.is_next(W.Step.whole(s2)) == M.k.is_next(s2) : Bool}}(Cd.State.run(j, kd, Nu.Turn.start(u, ds2, i)))) : {_ == False{} : Bool}; past.end(Cd.State.run(j, kd, Nu.Turn.start(u, ds2, i)), (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : R.True(B.Turn.is_past(Nu.Book.turn(j, _, u, i))); o))), (%Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds2, False{}, Nv.Sigs.of(ds2)), Nv.Book.code(ds2), Bw.code.plain(ds2, Nv.Sigs.of(ds2))) : {M.k.is_next(Cd.State.run(j, _, N.Turn.start.if(False{}, u, ds2, i))) == False{} : Bool}; %Equal.sym(Cd.Step, N.Turn.start.if(False{}, u, ds2, i), Nu.Turn.start(u, ds2, i), Rs.start.plain(u, ds2, i)) : {M.k.is_next(Cd.State.run(j, Nv.Book.code(ds2), _)) == False{} : Bool}; past.end(Cd.State.run(j, Nv.Book.code(ds2), Nu.Turn.start(u, ds2, i)), (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : R.True(B.Turn.is_past(Nu.Book.turn(j, _, u, i))); o)))), first.in(ds2, ts, p, w, k, u, i, h), 8n, b, T.le.refl(8n)))

def words.env(E: D.Env, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, B.Turn.cx(E, u, i), 0n, 8n)) -> Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, ds, u, i))>:
  match E:
    case D.Env{+ds2, +ts}:
      %d : Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, _, u, i))>
      +ws2 = {(%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws) : Nu.Waits(js, u, ds2)}
      {\{Tuple: n => \{Tuple: first => \{Tuple: +v => \{Tuple: at => l => ever.side(first, ds2, ts, js, u, i, ws2, n, Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), v, at, l); \{}}; \{}}; \{}}; \{}} : @h2: R.Ever(Turn.x(ds2, ts, u, i), Fs.Turn.words(m, Fs.Prog.blocks(p), k, i)) -> Sigma<&2, &2, Nat, j3 => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j3, ds2, u, i))>}(By.nat(m, m2 => R.Ever(Turn.x(ds2, ts, u, i), Fs.Turn.words(m2, Fs.Prog.blocks(p), k, i)), Rk.ever.zero(Turn.x(ds2, ts, u, i)), +m0 => (+r = Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)); Rk.ever.max(Turn.x(ds2, ts, u, i), Fs.State.words(Fs.Turn.start(k, i)), Fs.Run.words(m0, Fs.Prog.blocks(p), r), (0n, (True{}, (R.Cx.words(Turn.x(ds2, ts, u, i)), ({==}, T.le.trans(Fs.State.words(Fs.Turn.start(k, i)), R.Cx.words(Turn.x(ds2, ts, u, i)), 8n+R.Cx.words(Turn.x(ds2, ts, u, i)), start.words(k, u, i, D.Env{ds2, ts}, p, h), T.le.more(8n, R.Cx.words(Turn.x(ds2, ts, u, i)))))))), K.snd(L.Final(Fl.State.run(m0, Fs.Prog.blocks(p), r), p, Turn.x(ds2, ts, u, i)), R.Ever(Turn.x(ds2, ts, u, i), Fs.Run.words(m0, Fs.Prog.blocks(p), r)), turn.run(m0, ds2, ts, p, w, js, k, u, i, ws2, h, b))))))

def exs.sound(-t: Fs.Turn, -ds: List<&2, Bk.Def>, -E: D.Env, -p: Fs.Prog, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, h: Sigma<&2, &2, Nat, j => B.Turn.same(t, Nu.Book.turn(j, ds, u, i), E, p)>) -> &j: Nat -> B.Turn.same(t, Nu.Book.turn(j, ds, u, i), E, p):
  (j, g) = h
  (j, g)

def exs.complete(-t: Nu.Turn, -E: D.Env, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, h: Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, E, p)>) -> &m: Nat -> B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, E, p):
  (m, g) = h
  (m, g)

def exs.words(-w: Nat, -ds: List<&2, Bk.Def>, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, h: Sigma<&2, &2, Nat, j => T.Le(w, 8n+Nu.Turn.words(j, ds, u, i))>) -> &j: Nat -> R.True(Nat.is_le(w, 8n+Nu.Turn.words(j, ds, u, i))):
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
