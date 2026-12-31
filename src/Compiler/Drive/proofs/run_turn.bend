# Drive: a turn of the program and a turn of the plain code
# =========================================================
#
# From the first step of a turn on (turn.begins), with the runs of run_long.bend: a turn of
# the program ends as one of the plain code does, and the other way round, and it holds at
# most 8 words more.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Ktp
import ../../../Shared/proofs/lin.bend as Li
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
import ../../Naive/proofs/way_turn.bend as Wy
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
import ./whole_turn.bend as Wt

# Where a turn starts
# -------------------

def start.plain(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) ->
  {N.Turn.start.if(False{}, k, ds, i) == Nu.Turn.start(k, ds, i) : Cd.Step}:
  match k:
    case None{}:
      {==}
    case Some{+f}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, False{}, Nv.Sigs.of(ds)), Nv.Book.code(ds), Bw.code.plain(ds, Nv.Sigs.of(ds))) : {Cd.Step.app(_, False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{}) == Cd.Step.app(Nv.Book.code(ds), False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{}) : Cd.Step}
      {==}

def start.whole(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) ->
  {N.Turn.start.if(True{}, k, ds, i) == Wt.Turn.start(W.Mb.all(k), ds, i) : Cd.Step}:
  match k:
    case None{}:
      {==}
    case Some{+f}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), W.Defs.whole(Nv.Book.code(ds)), Bw.code.whole(ds, Nv.Sigs.of(ds))) : {Cd.Step.app(_, False{}, W.Val.all(f), Sp.Val.of(Pg.Program.bytes(i)), Nil{}) == Cd.Step.app(W.Defs.whole(Nv.Book.code(ds)), False{}, W.Val.all(f), Sp.Val.of(Pg.Program.bytes(i)), Nil{}) : Cd.Step}
      {==}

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
      %Equal.sym(Nat, Nat.add(Nat.add(a, 0n), 0n), a, Equal.trans(Nat, Nat.add(Nat.add(a, 0n), 0n), Nat.add(a, 0n), a, Ktp.add.zero(Nat.add(a, 0n)), Ktp.add.zero(a))) : T.Le(_, Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{}))
      V.val.words(E, Fs.Bytes.val(i), Sp.Val.of(Pg.Program.bytes(i)), B.input.same(E, i))
    case Some{+f} Some{+g}:
      (d, _) = h
      +fd = Bw.Book.found(D.Env.book(E))
      +g2 = N.Val.with(fd, g)
      +a = Fs.Val.words(f, False{})
      +b = Fs.Val.words(Fs.Bytes.val(i), False{})
      %Equal.sym(Nat, Nat.add(Nat.add(a, b), 0n), Nat.add(a, b), Ktp.add.zero(Nat.add(a, b))) : T.Le(_, Nat.add(Sp.Val.words(g, False{}), Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{})))
      %Tb.own.with(fd, g) : T.Le(Nat.add(a, b), Nat.add(_, Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{})))
      T.le.add(a, Sp.Val.words(g2, False{}), b, Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{}), V.val.words(E, f, g2, d), V.val.words(E, Fs.Bytes.val(i), Sp.Val.of(Pg.Program.bytes(i)), B.input.same(E, i)))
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
      K.ff(Sigma<&2, &2, Cd.Val, v0 => R.P2({Cd.Step.next{t} == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>,
        Equal.cong(Cd.Step, Bool, z => step.is_done(z), Cd.Step.next{W.State.whole(t)}, Cd.Step.done{v}, e))
    case Cd.Step.stuck{}:
      K.ff(Sigma<&2, &2, Cd.Val, v0 => R.P2({Cd.Step.stuck{} == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>,
        Equal.cong(Cd.Step, Bool, z => step.is_done(z), Cd.Step.stuck{}, Cd.Step.done{v}, e))
    case Cd.Step.wrong{}:
      K.ff(Sigma<&2, &2, Cd.Val, v0 => R.P2({Cd.Step.wrong{} == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == v : Cd.Val})>,
        Equal.cong(Cd.Step, Bool, z => step.is_done(z), Cd.Step.wrong{}, Cd.Step.done{v}, e))

def whole.stuck(s: Cd.Step, e: {W.Step.whole(s) == Cd.Step.stuck{} : Cd.Step}) -> {s == Cd.Step.stuck{} : Cd.Step}:
  match s:
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.next{+t}:
      K.ff({Cd.Step.next{t} == Cd.Step.stuck{} : Cd.Step},
        Equal.cong(Cd.Step, Bool, z => step.is_stuck(z), Cd.Step.next{W.State.whole(t)}, Cd.Step.stuck{}, e))
    case Cd.Step.done{+v}:
      K.ff({Cd.Step.done{v} == Cd.Step.stuck{} : Cd.Step},
        Equal.cong(Cd.Step, Bool, z => step.is_stuck(z), Cd.Step.done{W.Val.all(v)}, Cd.Step.stuck{}, e))
    case Cd.Step.wrong{}:
      K.ff({Cd.Step.wrong{} == Cd.Step.stuck{} : Cd.Step},
        Equal.cong(Cd.Step, Bool, z => step.is_stuck(z), Cd.Step.wrong{}, Cd.Step.stuck{}, e))

def is_next.whole(s: Cd.Step) -> {M.k.is_next(W.Step.whole(s)) == M.k.is_next(s) : Bool}:
  match s:
    case Cd.Step.next{_}:
      {==}
    case Cd.Step.done{_}:
      {==}
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      {==}

def raw.same.plain(a: Fs.Turn, b: Nu.Turn, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, ef: {Bw.Book.found(ds) == False{} : Bool}, h: B.Turn.same.raw(a, b, D.Env{ds, ts}, p)) ->
  B.Turn.same(a, b, D.Env{ds, ts}, p):
  match a b:
    case Fs.Turn.halt{_} Nu.Turn.halt{_}:
      h
    case Fs.Turn.ask{+r, +k} Nu.Turn.ask{+r2, +u}:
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
    case Fs.Turn.ask{+r, +k} Nu.Turn.ask{+r2, +u}:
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
      +e1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.next{t} : Cd.Step}; e) : {Cd.State.run(m, Nv.Book.code(ds), N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.next{t} : Cd.Step}}
      +e2 = {(%start.plain(u, ds, i) : {Cd.State.run(m, Nv.Book.code(ds), _) == Cd.Step.next{t} : Cd.Step}; e1) : {Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)) == Cd.Step.next{t} : Cd.Step}}
      +h1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Sp.State.words(_, t) == Some{v} : Maybe<&2, Nat>}; h) : {Sp.State.words(Nv.Book.code(ds), t) == Some{v} : Maybe<&2, Nat>}}
      words.at(m, Nu.Turn.start(u, ds, i), Nv.Book.code(ds), t, v, e2, h1)
    case True{}:
      +kd = Nv.Book.code(ds)
      +wp = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws))
      +e1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.next{t} : Cd.Step}; e) : {Cd.State.run(m, W.Defs.whole(kd), N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.next{t} : Cd.Step}}
      +e2 = {(%start.whole(u, ds, i) : {Cd.State.run(m, W.Defs.whole(kd), _) == Cd.Step.next{t} : Cd.Step}; e1) : {Cd.State.run(m, W.Defs.whole(kd), Wt.Turn.start(W.Mb.all(u), ds, i)) == Cd.Step.next{t} : Cd.Step}}
      +e3 = {(%Wt.start.whole(u, ds, i) : {Cd.State.run(m, W.Defs.whole(kd), _) == Cd.Step.next{t} : Cd.Step}; e2) : {Cd.State.run(m, W.Defs.whole(kd), W.Step.whole(Nu.Turn.start(u, ds, i))) == Cd.Step.next{t} : Cd.Step}}
      +h1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Sp.State.words(_, t) == Some{v} : Maybe<&2, Nat>}; h) : {Sp.State.words(W.Defs.whole(kd), t) == Some{v} : Maybe<&2, Nat>}}
      %Wt.words.whole(1n+m, kd, Nu.Turn.start(u, ds, i), Bo.book.k(ds), wp) : T.Le(v, _)
      words.at(m, W.Step.whole(Nu.Turn.start(u, ds, i)), W.Defs.whole(kd), t, v, e3, h1)

def done.same.whole(~limits: Cfg.Limits, +m: Nat, +ds: List<&2, Bk.Def>, +ef: {Bw.Book.found(ds) == True{} : Bool}, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +p: Fs.Prog, +ws: Nu.Waits(js, u, ds),
  +v: Fl.Val, +u2: Cd.Val, d: R.Is(D.Val.den(D.Env{ds, ts}, v), u2), t: R.True(Ks.Val.is_term(u2)), w: R.True(Bp.Homes.within(Bp.Val.homes(v, Nil{}), S.Env.names(D.Env{ds, ts}), S.Prog.parts(p))),
  wd: Sigma<&2, &2, Cd.Val, v0 => R.P2({Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)) == Cd.Step.done{v0} : Cd.Step}, {W.Val.all(v0) == u2 : Cd.Val})>) ->
  B.Turn.same(Fs.Val.turn(v), Nu.Book.turn(m, ds, u, i), D.Env{ds, ts}, p):
  (+u0, (+at0, +eu)) = wd
  +kd = Nv.Book.code(ds)
  +ea = {Wa5.ask.found(~limits, 0n, ds, ef, Bw.found.whole(ds, ef), js, u, ws, i, m, u0, at0) : {Nu.Val.turn(W.Val.all(u0)) == Wa5.Turn.whole(Nu.Val.turn(u0)) : Nu.Turn}}
  +r0 = {(%Equal.sym(Cd.Val, W.Val.all(u0), u2, eu) : B.Turn.same.raw(Fs.Val.turn(v), Nu.Val.turn(_), D.Env{ds, ts}, p); B.last.same(D.Env{ds, ts}, p, v, u2, d, t, w)) : B.Turn.same.raw(Fs.Val.turn(v), Nu.Val.turn(W.Val.all(u0)), D.Env{ds, ts}, p)}
  +r1 = {(%ea : B.Turn.same.raw(Fs.Val.turn(v), _, D.Env{ds, ts}, p); r0) : B.Turn.same.raw(Fs.Val.turn(v), Wa5.Turn.whole(Nu.Val.turn(u0)), D.Env{ds, ts}, p)}
  %Equal.sym(Cd.Step, Cd.State.run(m, kd, Nu.Turn.start(u, ds, i)), Cd.Step.done{u0}, at0) : B.Turn.same(Fs.Val.turn(v), Nu.Step.turn(_), D.Env{ds, ts}, p)
  raw.same.whole(Fs.Val.turn(v), Nu.Val.turn(u0), ds, ts, p, ef, r1)

def done.same.if(~limits: Cfg.Limits, fd: Bool, +m: Nat, +ds: List<&2, Bk.Def>, +ef: {Bw.Book.found(ds) == fd : Bool}, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +p: Fs.Prog, +ws: Nu.Waits(js, u, ds),
  +v: Fl.Val, +u2: Cd.Val, d: R.Is(D.Val.den(D.Env{ds, ts}, v), u2), t: R.True(Ks.Val.is_term(u2)), w: R.True(Bp.Homes.within(Bp.Val.homes(v, Nil{}), S.Env.names(D.Env{ds, ts}), S.Prog.parts(p))),
  at: {Cd.State.run(m, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Turn.start.if(fd, u, ds, i)) == Cd.Step.done{u2} : Cd.Step}) ->
  B.Turn.same(Fs.Val.turn(v), Nu.Book.turn(m, ds, u, i), D.Env{ds, ts}, p):
  match fd:
    case False{}:
      +at1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.done{u2} : Cd.Step}; at) : {Cd.State.run(m, Nv.Book.code(ds), N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.done{u2} : Cd.Step}}
      +at2 = {(%start.plain(u, ds, i) : {Cd.State.run(m, Nv.Book.code(ds), _) == Cd.Step.done{u2} : Cd.Step}; at1) : {Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)) == Cd.Step.done{u2} : Cd.Step}}
      %Equal.sym(Cd.Step, Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), Cd.Step.done{u2}, at2) : B.Turn.same(Fs.Val.turn(v), Nu.Step.turn(_), D.Env{ds, ts}, p)
      raw.same.plain(Fs.Val.turn(v), Nu.Val.turn(u2), ds, ts, p, ef, B.last.same(D.Env{ds, ts}, p, v, u2, d, t, w))
    case True{}:
      +kd = Nv.Book.code(ds)
      +wp = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws))
      +at1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.done{u2} : Cd.Step}; at) : {Cd.State.run(m, W.Defs.whole(kd), N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.done{u2} : Cd.Step}}
      +at2 = {(%start.whole(u, ds, i) : {Cd.State.run(m, W.Defs.whole(kd), _) == Cd.Step.done{u2} : Cd.Step}; at1) : {Cd.State.run(m, W.Defs.whole(kd), Wt.Turn.start(W.Mb.all(u), ds, i)) == Cd.Step.done{u2} : Cd.Step}}
      +at3 = {Equal.trans(Cd.Step, W.Step.whole(Cd.State.run(m, kd, Nu.Turn.start(u, ds, i))), Cd.State.run(m, W.Defs.whole(kd), Wt.Turn.start(W.Mb.all(u), ds, i)), Cd.Step.done{u2},
        Equal.sym(Cd.Step, Cd.State.run(m, W.Defs.whole(kd), Wt.Turn.start(W.Mb.all(u), ds, i)), W.Step.whole(Cd.State.run(m, kd, Nu.Turn.start(u, ds, i))), Wt.turn.whole(m, ds, u, i, wp)), at2) : {W.Step.whole(Cd.State.run(m, kd, Nu.Turn.start(u, ds, i))) == Cd.Step.done{u2} : Cd.Step}}
      done.same.whole(~limits, m, ds, ef, ts, js, u, i, p, ws, v, u2, d, t, w, whole.done(Cd.State.run(m, kd, Nu.Turn.start(u, ds, i)), u2, at3))

def stuck.same.if(fd: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds),
  e: {Cd.State.run(n, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Turn.start.if(fd, u, ds, i)) == Cd.Step.stuck{} : Cd.Step}) ->
  {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)) == Cd.Step.stuck{} : Cd.Step}:
  match fd:
    case False{}:
      +e1 = {(%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(n, _, N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.stuck{} : Cd.Step}; e) : {Cd.State.run(n, Nv.Book.code(ds), N.Turn.start.if(False{}, u, ds, i)) == Cd.Step.stuck{} : Cd.Step}}
      (%start.plain(u, ds, i) : {Cd.State.run(n, Nv.Book.code(ds), _) == Cd.Step.stuck{} : Cd.Step}; e1)
    case True{}:
      +kd = Nv.Book.code(ds)
      +wp = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws))
      +e1 = {(%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(n, _, N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.stuck{} : Cd.Step}; e) : {Cd.State.run(n, W.Defs.whole(kd), N.Turn.start.if(True{}, u, ds, i)) == Cd.Step.stuck{} : Cd.Step}}
      +e2 = {(%start.whole(u, ds, i) : {Cd.State.run(n, W.Defs.whole(kd), _) == Cd.Step.stuck{} : Cd.Step}; e1) : {Cd.State.run(n, W.Defs.whole(kd), Wt.Turn.start(W.Mb.all(u), ds, i)) == Cd.Step.stuck{} : Cd.Step}}
      whole.stuck(Cd.State.run(n, kd, Nu.Turn.start(u, ds, i)),
        Equal.trans(Cd.Step, W.Step.whole(Cd.State.run(n, kd, Nu.Turn.start(u, ds, i))), Cd.State.run(n, W.Defs.whole(kd), Wt.Turn.start(W.Mb.all(u), ds, i)), Cd.Step.stuck{},
          Equal.sym(Cd.Step, Cd.State.run(n, W.Defs.whole(kd), Wt.Turn.start(W.Mb.all(u), ds, i)), W.Step.whole(Cd.State.run(n, kd, Nu.Turn.start(u, ds, i))), Wt.turn.whole(n, ds, u, i, wp)), e2))

# One turn
# --------

# the run of the plain code in the turn of the function u with the input i
def Turn.x(+ds: List<&2, Bk.Def>, ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> R.Cx:
  R.Cx{D.Env{ds, ts}, N.Turn.start(u, ds, i), Nu.Start.words(u, i), 0n, Nil{}, False{}}

def cx.env(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> {D.Env{ds, ts} == R.Cx.env(Turn.x(ds, ts, u, i)) : D.Env}:
  {==}

# the runs of run_long.bend ask it of the environment of Turn.x
def whole.x(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +p: Fs.Prog, w: L.Whole(~limits, p, D.Env{ds, ts})) -> L.Whole(~limits, p, R.Cx.env(Turn.x(ds, ts, u, i))):
  (%cx.env(ds, ts, u, i) : L.Whole(~limits, p, _); w)

def start.with(fd: Bool, +k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> {N.Turn.start.if(fd, k, ds, i) == N.Step.with(fd, Nu.Turn.start(k, ds, i)) : Cd.Step}:
  match fd:
    case True{}:
      Equal.trans(Cd.Step, N.Turn.start.if(True{}, k, ds, i), Wt.Turn.start(W.Mb.all(k), ds, i), W.Step.whole(Nu.Turn.start(k, ds, i)), start.whole(k, ds, i), Wt.start.whole(k, ds, i))
    case False{}:
      start.plain(k, ds, i)

# a turn of a session starts with types
def turn.real(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +w: Nu.Waits(js, u, ds)) -> N.Real(Turn.x(ds, ts, u, i)):
  (Nu.Turn.start(u, ds, i), ((Wy.turn(ds, js, u, w, i), Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, w))), start.with(Bw.Book.found(ds), u, ds, i)))

# the words that K held at some time, the turn holds
def ever.side(first: Bool, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds), -n: Nat, +w: Nat, +v: Nat, at: R.Held.at(first, Turn.x(ds, ts, u, i), n, v), l: T.Le(w, 8n+v)) ->
  Sigma<&2, &2, Nat, j => T.Le(w, 8n+Nu.Turn.words(j, ds, u, i))>:
  match first:
    case True{}:
      +a = Nu.Start.words(u, i)
      +b = Nu.Run.words(0n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i))
      (0n, T.le.trans(w, 8n+v, 8n+Nat.max(a, b), l, T.le.trans(v, a, Nat.max(a, b), Li.eq.le(v, a, at), Rk.max.l(a, b))))
    case False{}:
      (+m, (+t, (_, (e, h)))) = at
      +a = Nu.Start.words(u, i)
      +b = Nu.Run.words(1n+m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i))
      (1n+m, T.le.trans(w, 8n+v, 8n+Nat.max(a, b), l, T.le.trans(v, b, Nat.max(a, b), words.made.if(Bw.Book.found(ds), ds, js, u, i, m, t, v, ws, e, h), Rk.max.r(a, b))))

def ever.turn(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds), +w: Nat, h: R.Ever(Turn.x(ds, ts, u, i), w)) -> Sigma<&2, &2, Nat, j => T.Le(w, 8n+Nu.Turn.words(j, ds, u, i))>:
  (n, (first, (+v, (at, l)))) = h
  ever.side(first, ds, ts, js, u, i, ws, n, w, v, at, l)

# where the program ends, the plain code ends in the same way
def final.same(~limits: Cfg.Limits, r: Fl.Step, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +p: Fs.Prog, ws: Nu.Waits(js, u, ds), f: L.Final(r, p, Turn.x(ds, ts, u, i)), o: {Rk.is_next(r) == False{} : Bool}) ->
  Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Step.turn(r), Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>:
  match r:
    case Fl.Step.next{+s}:
      K.ft(Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Turn.more{}, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>, o)
    case Fl.Step.done{+v}:
      ((+m, (+u2, (d, (t, at)))), w) = f
      (m, done.same.if(~limits, Bw.Book.found(ds), m, ds, {==}, ts, js, u, i, p, ws, v, u2, d, t, w, at))
    case Fl.Step.stuck{}:
      ((+n, e), _) = f
      (n, (%Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), Cd.Step.stuck{}, stuck.same.if(Bw.Book.found(ds), n, ds, js, u, i, ws, e)) : B.Turn.same(Fs.Turn.none{}, Nu.Step.turn(_), D.Env{ds, ts}, p); Unit{}))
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

def past.made.if(fd: Bool, +j: Nat, +ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds), o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i)))) ->
  {M.k.is_next(Cd.State.run(j, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Turn.start.if(fd, u, ds, i))) == False{} : Bool}:
  match fd:
    case False{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, False{}, Nv.Sigs.of(ds)), Nv.Book.code(ds), Bw.code.plain(ds, Nv.Sigs.of(ds))) :
        {M.k.is_next(Cd.State.run(j, _, N.Turn.start.if(False{}, u, ds, i))) == False{} : Bool}
      %Equal.sym(Cd.Step, N.Turn.start.if(False{}, u, ds, i), Nu.Turn.start(u, ds, i), start.plain(u, ds, i)) :
        {M.k.is_next(Cd.State.run(j, Nv.Book.code(ds), _)) == False{} : Bool}
      past.end(Cd.State.run(j, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), o)
    case True{}:
      +kd = Nv.Book.code(ds)
      +wp = Kt.turn.wp(ds, u, i, Kt.waits.wk(js, ds, u, ws))
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), W.Defs.whole(kd), Bw.code.whole(ds, Nv.Sigs.of(ds))) :
        {M.k.is_next(Cd.State.run(j, _, N.Turn.start.if(True{}, u, ds, i))) == False{} : Bool}
      %Equal.sym(Cd.Step, N.Turn.start.if(True{}, u, ds, i), Wt.Turn.start(W.Mb.all(u), ds, i), start.whole(u, ds, i)) :
        {M.k.is_next(Cd.State.run(j, W.Defs.whole(kd), _)) == False{} : Bool}
      %Equal.sym(Cd.Step, Cd.State.run(j, W.Defs.whole(kd), Wt.Turn.start(W.Mb.all(u), ds, i)), W.Step.whole(Cd.State.run(j, kd, Nu.Turn.start(u, ds, i))), Wt.turn.whole(j, ds, u, i, wp)) :
        {M.k.is_next(_) == False{} : Bool}
      %Equal.sym(Bool, M.k.is_next(W.Step.whole(Cd.State.run(j, kd, Nu.Turn.start(u, ds, i)))), M.k.is_next(Cd.State.run(j, kd, Nu.Turn.start(u, ds, i))), is_next.whole(Cd.State.run(j, kd, Nu.Turn.start(u, ds, i)))) :
        {_ == False{} : Bool}
      past.end(Cd.State.run(j, kd, Nu.Turn.start(u, ds, i)), o)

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

def first.in(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(~limits, p, D.Env{ds, ts}), +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: B.Waiting(k, u, D.Env{ds, ts}, p)) ->
  L.In(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), D.Env{ds, ts}, p):
  L.in.step(~limits, p, D.Env{ds, ts}, w, Fs.Turn.start(k, i), start.within(k, u, i, D.Env{ds, ts}, p, h))

# m steps after the first one
def turn.run(~limits: Cfg.Limits, +m: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(~limits, p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds),
  h: B.Waiting(k, u, D.Env{ds, ts}, p), b: First(ds, ts, p, k, u, i)) ->
  R.P2(L.Final(Fl.State.run(m, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i))), p, Turn.x(ds, ts, u, i)), R.Ever(Turn.x(ds, ts, u, i), Fs.Run.words(m, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i))))):
  L.sound.go(~limits, m, Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), 0n, p, Turn.x(ds, ts, u, i), whole.x(~limits, ds, ts, u, i, p, w), turn.real(ds, ts, js, u, i, ws), first.in(~limits, ds, ts, p, w, k, u, i, h), (0n, (8n, (Rk.ever.zero(Turn.x(ds, ts, u, i)), b))))

def Sames(-t: Fs.Turn, -ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, -p: Fs.Prog, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, j => B.Turn.same(t, Nu.Book.turn(j, ds, u, i), D.Env{ds, ts}, p)>

def sound.at(~limits: Cfg.Limits, m: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(~limits, p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  h: B.Waiting(k, u, D.Env{ds, ts}, p), b: First(ds, ts, p, k, u, i), o: R.True(B.Turn.is_over(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)))) -> Sames(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), ds, ts, p, u, i):
  match m:
    case 0n:
      K.ff(Sames(Fs.Turn.more{}, ds, ts, p, u, i), o)
    case 1n+(+m0):
      +r = Fl.State.run(m0, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))
      final.same(~limits, r, ds, ts, js, u, i, p, ws, K.fst(L.Final(r, p, Turn.x(ds, ts, u, i)), R.Ever(Turn.x(ds, ts, u, i), Fs.Run.words(m0, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))),
        turn.run(~limits, m0, ds, ts, p, w, js, k, u, i, ws, h, b)), over.end(r, o))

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

def complete.end(~limits: Cfg.Limits, +j: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(~limits, p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  h: B.Waiting(k, u, D.Env{ds, ts}, p), b: First(ds, ts, p, k, u, i), o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i))), e: L.Ends(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p)) -> Sames2(Nu.Book.turn(j, ds, u, i), ds, ts, p, k, i):
  (+m, ne) = e
  +r = Fl.State.run(m, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))
  (1n+m, same.again(Fs.Step.turn(r), ds, ts, p, u, i, j, o, final.same(~limits, r, ds, ts, js, u, i, p, ws, K.fst(L.Final(r, p, Turn.x(ds, ts, u, i)), R.Ever(Turn.x(ds, ts, u, i), Fs.Run.words(m, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)))),
    turn.run(~limits, m, ds, ts, p, w, js, k, u, i, ws, h, b)), ne)))

def complete.at(~limits: Cfg.Limits, +j: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(~limits, p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, D.Env{ds, ts}, p), +b: First(ds, ts, p, k, u, i), +o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i)))) -> Sames2(Nu.Book.turn(j, ds, u, i), ds, ts, p, k, i):
  complete.end(~limits, j, ds, ts, p, w, js, k, u, i, ws, h, b, o,
    L.ends(~limits, Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, Turn.x(ds, ts, u, i), whole.x(~limits, ds, ts, u, i, p, w), turn.real(ds, ts, js, u, i, ws), j, past.made.if(Bw.Book.found(ds), j, ds, js, u, i, ws, o), first.in(~limits, ds, ts, p, w, k, u, i, h), 8n, b, T.le.refl(8n)))

def words.of(~limits: Cfg.Limits, m: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(~limits, p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, D.Env{ds, ts}, p), b: First(ds, ts, p, k, u, i)) -> R.Ever(Turn.x(ds, ts, u, i), Fs.Turn.words(m, Fs.Prog.blocks(p), k, i)):
  match m:
    case 0n:
      Rk.ever.zero(Turn.x(ds, ts, u, i))
    case 1n+(+m0):
      +r = Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i))
      Rk.ever.max(Turn.x(ds, ts, u, i), Fs.State.words(Fs.Turn.start(k, i)), Fs.Run.words(m0, Fs.Prog.blocks(p), r), start.held(Turn.x(ds, ts, u, i), Fs.State.words(Fs.Turn.start(k, i)), start.words(k, u, i, D.Env{ds, ts}, p, h)),
        K.snd(L.Final(Fl.State.run(m0, Fs.Prog.blocks(p), r), p, Turn.x(ds, ts, u, i)), R.Ever(Turn.x(ds, ts, u, i), Fs.Run.words(m0, Fs.Prog.blocks(p), r)), turn.run(~limits, m0, ds, ts, p, w, js, k, u, i, ws, h, b)))

# The laws
# --------

def book.whole(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(~limits, n, ds, hs)) -> L.Whole(~limits, Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs)):
  (n, (ds, (hs, ({==}, ({==}, ok)))))

# The turns of a book
# -------------------
#
# E and p are variables here: the environment and the program of a book are long, and Bend
# would unfold them to see that E is made of its two parts.

def book.defs(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> {D.Env.book(B.Book.env(~limits, n, ds, hs)) == ds : List<&2, Bk.Def>}:
  {==}

def sound.env(~limits: Cfg.Limits, E: D.Env, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(~limits, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, B.Turn.cx(E, u, i), 0n, 8n), +o: R.True(B.Turn.is_over(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)))) -> Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>:
  match E:
    case D.Env{+ds2, +ts}:
      %d : Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, _, u, i), D.Env{ds2, ts}, p)>
      sound.at(~limits, m, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b, o)

def complete.env(~limits: Cfg.Limits, E: D.Env, +j: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(~limits, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, B.Turn.cx(E, u, i), 0n, 8n), +o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i)))) -> Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>:
  match E:
    case D.Env{+ds2, +ts}:
      %d : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, _, u, i), D.Env{ds2, ts}, p)>
      complete.at(~limits, j, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : R.True(B.Turn.is_past(Nu.Book.turn(j, _, u, i))); o))

def words.env(~limits: Cfg.Limits, E: D.Env, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(~limits, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, E, p), +b: S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, B.Turn.cx(E, u, i), 0n, 8n)) -> Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, ds, u, i))>:
  match E:
    case D.Env{+ds2, +ts}:
      %d : Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, _, u, i))>
      +ws2 = {(%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws) : Nu.Waits(js, u, ds2)}
      ever.turn(ds2, ts, js, u, i, ws2, Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), words.of(~limits, m, ds2, ts, p, w, js, k, u, i, ws2, h, b))

def exs.sound(-t: Fs.Turn, -ds: List<&2, Bk.Def>, -E: D.Env, -p: Fs.Prog, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, h: Sigma<&2, &2, Nat, j => B.Turn.same(t, Nu.Book.turn(j, ds, u, i), E, p)>) -> &j: Nat -> B.Turn.same(t, Nu.Book.turn(j, ds, u, i), E, p):
  (j, g) = h
  (j, g)

def exs.complete(-t: Nu.Turn, -E: D.Env, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, h: Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, E, p)>) -> &m: Nat -> B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, E, p):
  (m, g) = h
  (m, g)

def exs.words(-w: Nat, -ds: List<&2, Bk.Def>, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, h: Sigma<&2, &2, Nat, j => T.Le(w, 8n+Nu.Turn.words(j, ds, u, i))>) -> &j: Nat -> R.True(Nat.is_le(w, 8n+Nu.Turn.words(j, ds, u, i))):
  (j, g) = h
  (j, g)

def B.turn.sound(limits, n, ds, hs, ok, js, k, u, w, h, i, m, over):
  +ok2 = {ok : Bp.Homes.are_ok(~limits, n, ds, hs)}
  +w2 = {w : Nu.Waits(js, u, ds)}
  +h2 = {h : B.Waiting(k, u, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs))}
  exs.sound(Fs.Flow.turn(m, Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)), k, i), ds, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs), u, i,
    sound.env(~limits, B.Book.env(~limits, n, ds, hs), m, ds, Bp.Book.prog(~limits, n, ds, hs), book.defs(~limits, n, ds, hs), book.whole(~limits, n, ds, hs, ok2), js, k, u, i, w2, h2, B.turn.begins(~limits, n, ds, hs, ok2, js, k, u, w2, h2, i), over))

def B.turn.complete(limits, n, ds, hs, ok, js, k, u, w, h, i, j, over):
  +ok2 = {ok : Bp.Homes.are_ok(~limits, n, ds, hs)}
  +w2 = {w : Nu.Waits(js, u, ds)}
  +h2 = {h : B.Waiting(k, u, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs))}
  exs.complete(Nu.Book.turn(j, ds, u, i), B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs), k, i,
    complete.env(~limits, B.Book.env(~limits, n, ds, hs), j, ds, Bp.Book.prog(~limits, n, ds, hs), book.defs(~limits, n, ds, hs), book.whole(~limits, n, ds, hs, ok2), js, k, u, i, w2, h2, B.turn.begins(~limits, n, ds, hs, ok2, js, k, u, w2, h2, i), over))

def B.turn.words(limits, n, ds, hs, ok, js, k, u, w, h, i, m):
  +ok2 = {ok : Bp.Homes.are_ok(~limits, n, ds, hs)}
  +w2 = {w : Nu.Waits(js, u, ds)}
  +h2 = {h : B.Waiting(k, u, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs))}
  exs.words(Fs.Turn.words(m, Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)), k, i), ds, u, i,
    words.env(~limits, B.Book.env(~limits, n, ds, hs), m, ds, Bp.Book.prog(~limits, n, ds, hs), book.defs(~limits, n, ds, hs), book.whole(~limits, n, ds, hs, ok2), js, k, u, i, w2, h2, B.turn.begins(~limits, n, ds, hs, ok2, js, k, u, w2, h2, i)))
