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
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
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

# The start of a turn
# -------------------

# the bytes of an input name no function
def bytes.homes(i: List<&2, Word(8n)>, +r: List<&2, Nt.Home>) -> {Bp.Val.homes(Fs.Bytes.val(i), r) == r : List<&2, Nt.Home>}:
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      bytes.homes(rest, r)

def start.within(k: Maybe<&2, Fl.Val>, u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +E: D.Env, +p: Fs.Prog, h: B.Waiting(k, u, E, p)) -> S.Within(Fs.Turn.start(k, i), S.Env.names(E), p):
  match k u:
    case None{} None{}:
      %Equal.sym(List<&2, Nt.Home>, Bp.Val.homes(Fs.Bytes.val(i), Nil{}), Nil{}, bytes.homes(i, Nil{})) : R.True(Bp.Homes.within(Con{Nt.Home.rt{}, _}, S.Env.names(E), S.Prog.parts(p)))
      {==}
    case Some{+f} Some{+g}:
      (_, (_, w)) = h
      %Equal.sym(List<&2, Nt.Home>, Bp.Val.homes(Fs.Bytes.val(i), Nil{}), Nil{}, bytes.homes(i, Nil{})) : R.True(Bp.Homes.within(Bp.Val.homes(f, _), S.Env.names(E), S.Prog.parts(p)))
      w
    case None{} Some{+g}:
      Empty.absurd(S.Within(Fs.Turn.start(None{}, i), S.Env.names(E), p), h)
    case Some{+f} None{}:
      Empty.absurd(S.Within(Fs.Turn.start(Some{f}, i), S.Env.names(E), p), h)

# K held w words at the start of the turn
def start.held(+x: R.Cx, +w: Nat, l: T.Le(w, R.Cx.words(x))) -> R.Ever(x, w):
  (0n, (True{}, (R.Cx.words(x), ({==}, T.le.trans(w, R.Cx.words(x), 8n+R.Cx.words(x), l, T.le.more(8n, R.Cx.words(x)))))))

def start.words(k: Maybe<&2, Fl.Val>, u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +E: D.Env, -p: Fs.Prog, h: B.Waiting(k, u, E, p)) -> T.Le(Fs.State.words(Fs.Turn.start(k, i)), Nu.Start.words(u, i)):
  match k u:
    case None{} None{}:
      +a = Fs.Val.words(Fs.Bytes.val(i), False{})
      %Equal.sym(Nat, Nat.add(Nat.add(a, 0n), 0n), a, Equal.trans(Nat, Nat.add(Nat.add(a, 0n), 0n), Nat.add(a, 0n), a, T.add.zero(Nat.add(a, 0n)), T.add.zero(a))) : T.Le(_, Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{}))
      V.val.words(E, Fs.Bytes.val(i), Sp.Val.of(Pg.Program.bytes(i)), B.input.same(E, i))
    case Some{+f} Some{+g}:
      (d, _) = h
      +a = Fs.Val.words(f, False{})
      +b = Fs.Val.words(Fs.Bytes.val(i), False{})
      %Equal.sym(Nat, Nat.add(Nat.add(a, b), 0n), Nat.add(a, b), T.add.zero(Nat.add(a, b))) : T.Le(_, Nat.add(Sp.Val.words(g, False{}), Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{})))
      T.le.add(a, Sp.Val.words(g, False{}), b, Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{}), V.val.words(E, f, g, d), V.val.words(E, Fs.Bytes.val(i), Sp.Val.of(Pg.Program.bytes(i)), B.input.same(E, i)))
    case None{} Some{+g}:
      Empty.absurd(T.Le(Fs.State.words(Fs.Turn.start(None{}, i)), Nu.Start.words(Some{g}, i)), h)
    case Some{+f} None{}:
      Empty.absurd(T.Le(Fs.State.words(Fs.Turn.start(Some{f}, i)), Nu.Start.words(None{}, i)), h)

# What a run of the plain code holds
# ----------------------------------

# after m steps it is at the end of a block, and holds w words
def words.at(m: Nat, s: Cd.Step, +kd: List<&2, Cd.Def>, +t: Cd.State, +w: Nat, e: {Cd.State.run(m, kd, s) == Cd.Step.next{t} : Cd.Step}, h: {Sp.State.words(kd, t) == Some{w} : Maybe<&2, Nat>}) -> T.Le(w, Nu.Run.words(1n+m, kd, s)):
  match m s:
    case 0n Cd.Step.next{+s0}:
      %Equal.sym(Cd.Step, Cd.Step.next{s0}, Cd.Step.next{t}, e) : T.Le(w, Nu.Run.words(1n, kd, _))
      %Equal.sym(Maybe<&2, Nat>, Sp.State.words(kd, t), Some{w}, h) : T.Le(w, Nat.max(Nu.Words.or(_), 0n))
      Rk.max.l(w, 0n)
    case 1n+(+m0) Cd.Step.next{+s0}:
      +a = Nu.Words.or(Sp.State.words(kd, s0))
      +b = Nu.Run.words(1n+m0, kd, Cd.State.step(kd, s0))
      T.le.trans(w, b, Nat.max(a, b), words.at(m0, Cd.State.step(kd, s0), kd, t, w, e, h), Rk.max.r(a, b))
    case +m1 Cd.Step.done{+v}:
      M.k.no(T.Le(w, Nu.Run.words(1n+m1, kd, Cd.Step.done{v})), m1, kd, Cd.Step.done{v}, {==}, t, e)
    case +m1 Cd.Step.stuck{}:
      M.k.no(T.Le(w, Nu.Run.words(1n+m1, kd, Cd.Step.stuck{})), m1, kd, Cd.Step.stuck{}, {==}, t, e)
    case +m1 Cd.Step.wrong{}:
      M.k.no(T.Le(w, Nu.Run.words(1n+m1, kd, Cd.Step.wrong{})), m1, kd, Cd.Step.wrong{}, {==}, t, e)

# One turn
# --------

# the run of the plain code in the turn of the function u with the input i
def Turn.x(+ds: List<&2, Bk.Def>, ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> R.Cx:
  R.Cx{D.Env{ds, ts}, Nu.Turn.start(u, ds, i), Nu.Start.words(u, i), 0n, Nil{}, False{}}

def cx.env(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> {D.Env{ds, ts} == R.Cx.env(Turn.x(ds, ts, u, i)) : D.Env}:
  {==}

# the runs of run_long.bend ask it of the environment of Turn.x
def whole.x(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +p: Fs.Prog, w: L.Whole(p, D.Env{ds, ts})) -> L.Whole(p, R.Cx.env(Turn.x(ds, ts, u, i))):
  (%cx.env(ds, ts, u, i) : L.Whole(p, _); w)

def turn.real(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds)) -> N.Real(Turn.x(ds, ts, u, i)):
  (js, (u, (i, (w, ({==}, {==})))))

# the words that K held at some time, the turn holds
def ever.side(first: Bool, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, -n: Nat, +w: Nat, +v: Nat, at: R.Held.at(first, Turn.x(ds, ts, u, i), n, v), l: T.Le(w, 8n+v)) ->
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
      (1n+m, T.le.trans(w, 8n+v, 8n+Nat.max(a, b), l, T.le.trans(v, b, Nat.max(a, b), words.at(m, Nu.Turn.start(u, ds, i), Nv.Book.code(ds), t, v, e, h), Rk.max.r(a, b))))

def ever.turn(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +w: Nat, h: R.Ever(Turn.x(ds, ts, u, i), w)) -> Sigma<&2, &2, Nat, j => T.Le(w, 8n+Nu.Turn.words(j, ds, u, i))>:
  (n, (first, (+v, (at, l)))) = h
  ever.side(first, ds, ts, u, i, n, w, v, at, l)

# where the program ends, the plain code ends in the same way
def final.same(r: Fl.Step, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +p: Fs.Prog, f: L.Final(r, p, Turn.x(ds, ts, u, i)), o: {Rk.is_next(r) == False{} : Bool}) ->
  Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Step.turn(r), Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>:
  match r:
    case Fl.Step.next{+s}:
      K.ft(Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Turn.more{}, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>, o)
    case Fl.Step.done{+v}:
      ((+m, (+u2, (d, (t, at)))), w) = f
      (m, (%Equal.sym(Cd.Step, Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), Cd.Step.done{u2}, at) : B.Turn.same(Fs.Val.turn(v), Nu.Step.turn(_), D.Env{ds, ts}, p); B.last.same(D.Env{ds, ts}, p, v, u2, d, t, w)))
    case Fl.Step.stuck{}:
      ((+n, e), _) = f
      (n, (%Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), Cd.Step.stuck{}, e) : B.Turn.same(Fs.Turn.none{}, Nu.Step.turn(_), D.Env{ds, ts}, p); Unit{}))
    case Fl.Step.wrong{}:
      (e, _) = f
      Empty.absurd(Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Turn.wrong{}, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>, e)

def over.end(r: Fl.Step, h: R.True(B.Turn.is_over(Fs.Step.turn(r)))) -> {Rk.is_next(r) == False{} : Bool}:
  match r:
    case Fl.Step.next{+s}:
      K.ff({Rk.is_next(Fl.Step.next{s}) == False{} : Bool}, h)
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def past.end(r: Cd.Step, h: R.True(B.Turn.is_past(Nu.Step.turn(r)))) -> {M.k.is_next(r) == False{} : Bool}:
  match r:
    case Cd.Step.next{+s}:
      K.ff({M.k.is_next(Cd.Step.next{s}) == False{} : Bool}, h)
    case Cd.Step.done{_}:
      {==}
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      {==}

# a turn that ends as another one is over
def same.past(b: Nu.Turn, a: Fs.Turn, -E: D.Env, -p: Fs.Prog, h: B.Turn.same(a, b, E, p)) -> R.True(B.Turn.is_past(b)):
  match b a:
    case Nu.Turn.halt{_} _:
      {==}
    case Nu.Turn.ask{_, _} _:
      {==}
    case Nu.Turn.none{} _:
      {==}
    case Nu.Turn.wrong{} _:
      {==}
    case Nu.Turn.more{} Fs.Turn.halt{_}:
      Empty.absurd(R.True(False{}), h)
    case Nu.Turn.more{} Fs.Turn.ask{_, _}:
      Empty.absurd(R.True(False{}), h)
    case Nu.Turn.more{} Fs.Turn.none{}:
      Empty.absurd(R.True(False{}), h)
    case Nu.Turn.more{} Fs.Turn.wrong{}:
      Empty.absurd(R.True(False{}), h)
    case Nu.Turn.more{} Fs.Turn.more{}:
      Empty.absurd(R.True(False{}), h)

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

def sound.at(m: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds),
  h: B.Waiting(k, u, D.Env{ds, ts}, p), b: First(ds, ts, p, k, u, i), o: R.True(B.Turn.is_over(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)))) -> Sames(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), ds, ts, p, u, i):
  match m:
    case 0n:
      K.ff(Sames(Fs.Turn.more{}, ds, ts, p, u, i), o)
    case 1n+(+m0):
      +r = Fl.State.run(m0, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))
      final.same(r, ds, ts, u, i, p, K.fst(L.Final(r, p, Turn.x(ds, ts, u, i)), R.Ever(Turn.x(ds, ts, u, i), Fs.Run.words(m0, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))),
        turn.run(m0, ds, ts, p, w, js, k, u, i, ws, h, b)), over.end(r, o))

# the plain code ends after j steps, and after j2 steps in the same way as t
def same.again(+t: Fs.Turn, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +j: Nat, o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i))), h: Sames(t, ds, ts, p, u, i)) ->
  B.Turn.same(t, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p):
  (+j2, g0) = h
  +g = {g0 : B.Turn.same(t, Nu.Book.turn(j2, ds, u, i), D.Env{ds, ts}, p)}
  +kd = Nv.Book.code(ds)
  +s = Nu.Turn.start(u, ds, i)
  %M.k.same(j2, j, kd, s, past.end(Cd.State.run(j2, kd, s), same.past(Nu.Book.turn(j2, ds, u, i), t, D.Env{ds, ts}, p, g)), past.end(Cd.State.run(j, kd, s), o)) : B.Turn.same(t, Nu.Step.turn(_), D.Env{ds, ts}, p)
  g

def Sames2(-t: Nu.Turn, -ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, D.Env{ds, ts}, p)>

def complete.end(+j: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds),
  h: B.Waiting(k, u, D.Env{ds, ts}, p), b: First(ds, ts, p, k, u, i), o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i))), e: L.Ends(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p)) -> Sames2(Nu.Book.turn(j, ds, u, i), ds, ts, p, k, i):
  (+m, ne) = e
  +r = Fl.State.run(m, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))
  (1n+m, same.again(Fs.Step.turn(r), ds, ts, p, u, i, j, o, final.same(r, ds, ts, u, i, p, K.fst(L.Final(r, p, Turn.x(ds, ts, u, i)), R.Ever(Turn.x(ds, ts, u, i), Fs.Run.words(m, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))),
    turn.run(m, ds, ts, p, w, js, k, u, i, ws, h, b)), ne)))

def complete.at(+j: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, D.Env{ds, ts}, p), +b: First(ds, ts, p, k, u, i), +o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i)))) -> Sames2(Nu.Book.turn(j, ds, u, i), ds, ts, p, k, i):
  complete.end(j, ds, ts, p, w, js, k, u, i, ws, h, b, o,
    L.ends(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, Turn.x(ds, ts, u, i), whole.x(ds, ts, u, i, p, w), turn.real(ds, ts, js, u, i, ws), j, past.end(Cd.State.run(j, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), o), first.in(ds, ts, p, w, k, u, i, h), 8n, b, T.le.refl(8n)))

def words.of(m: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, D.Env{ds, ts}, p), b: First(ds, ts, p, k, u, i)) -> R.Ever(Turn.x(ds, ts, u, i), Fs.Turn.words(m, Fs.Prog.blocks(p), k, i)):
  match m:
    case 0n:
      Rk.ever.zero(Turn.x(ds, ts, u, i))
    case 1n+(+m0):
      +r = Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i))
      Rk.ever.max(Turn.x(ds, ts, u, i), Fs.State.words(Fs.Turn.start(k, i)), Fs.Run.words(m0, Fs.Prog.blocks(p), r), start.held(Turn.x(ds, ts, u, i), Fs.State.words(Fs.Turn.start(k, i)), start.words(k, u, i, D.Env{ds, ts}, p, h)),
        K.snd(L.Final(Fl.State.run(m0, Fs.Prog.blocks(p), r), p, Turn.x(ds, ts, u, i)), R.Ever(Turn.x(ds, ts, u, i), Fs.Run.words(m0, Fs.Prog.blocks(p), r)), turn.run(m0, ds, ts, p, w, js, k, u, i, ws, h, b)))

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
      %d : Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, _, u, i), D.Env{ds2, ts}, p)>
      sound.at(m, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b, o)

def complete.env(E: D.Env, +j: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, B.Turn.cx(E, u, i), 0n, 8n), +o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i)))) -> Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>:
  match E:
    case D.Env{+ds2, +ts}:
      %d : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, _, u, i), D.Env{ds2, ts}, p)>
      complete.at(j, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : R.True(B.Turn.is_past(Nu.Book.turn(j, _, u, i))); o))

def words.env(E: D.Env, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, B.Turn.cx(E, u, i), 0n, 8n)) -> Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, ds, u, i))>:
  match E:
    case D.Env{+ds2, +ts}:
      %d : Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, _, u, i))>
      ever.turn(ds2, ts, u, i, Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), words.of(m, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b))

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
