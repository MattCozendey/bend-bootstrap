# Drive: the program of a book, turn after turn
# =============================================
#
# The laws of ../../Build/program.bend on what the program of a book says, whether it is
# ever wrong, and what it holds: from the laws of one turn (run_turn.bend), by induction on
# the answers of the host. Each turn needs its own number of steps, and a session has one
# for all turns: so each claim holds from some number on.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/turns.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_book.bend as B
import ./run_steps.bend as M
import ./run_long.bend as L
import ./run_turn.bend as U

# The program of the book ds
# --------------------------

# p is the program of the book ds with some homes, and E has the templates of its blocks
def Of(-ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    R.P3({p == Bp.Book.prog(n, ds, hs) : Fs.Prog}, {E == B.Book.env(n, ds, hs) : D.Env}, Bp.Homes.are_ok(n, ds, hs))>>

# how the turn of k ends after m steps, the turn of u ends after some
def Sound(-ds: List<&2, Bk.Def>, p: Fs.Prog, -E: D.Env) -> Type:
  @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Fl.Val> -> @+u: Maybe<&2, Cd.Val> -> @w: Nu.Waits(js, u, ds) -> @h: B.Waiting(k, u, E, p) -> @+i: List<&2, Word(8n)> -> @+m: Nat ->
    @o: R.True(B.Turn.is_over(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i))) -> Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>

def of.sound(+ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(ds, p, E)) -> Sound(ds, p, E):
  (+n, (+hs, (ep, (ee, ok0)))) = o
  +ok = {ok0 : Bp.Homes.are_ok(n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(n, ds, hs), ep) : Sound(ds, _, E)
  %Equal.sym(D.Env, E, B.Book.env(n, ds, hs), ee) : Sound(ds, Bp.Book.prog(n, ds, hs), _)
  js => k => u => +w => +h => i => m => o1 => U.sound.at(m, ds, N.Env.specs(B.Book.env(n, ds, hs)), Bp.Book.prog(n, ds, hs), U.book.whole(n, ds, hs, ok), js, k, u, i, w, h, B.turn.begins(n, ds, hs, ok, js, k, u, w, h, i), o1)

def Complete(-ds: List<&2, Bk.Def>, p: Fs.Prog, -E: D.Env) -> Type:
  @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Fl.Val> -> @+u: Maybe<&2, Cd.Val> -> @w: Nu.Waits(js, u, ds) -> @h: B.Waiting(k, u, E, p) -> @+i: List<&2, Word(8n)> -> @+j: Nat ->
    @o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i))) -> Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>

def of.complete(+ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(ds, p, E)) -> Complete(ds, p, E):
  (+n, (+hs, (ep, (ee, ok0)))) = o
  +ok = {ok0 : Bp.Homes.are_ok(n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(n, ds, hs), ep) : Complete(ds, _, E)
  %Equal.sym(D.Env, E, B.Book.env(n, ds, hs), ee) : Complete(ds, Bp.Book.prog(n, ds, hs), _)
  js => k => u => +w => +h => i => j => o1 => U.complete.at(j, ds, N.Env.specs(B.Book.env(n, ds, hs)), Bp.Book.prog(n, ds, hs), U.book.whole(n, ds, hs, ok), js, k, u, i, w, h, B.turn.begins(n, ds, hs, ok, js, k, u, w, h, i), o1)

def Words(-ds: List<&2, Bk.Def>, p: Fs.Prog, -E: D.Env) -> Type:
  @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Fl.Val> -> @+u: Maybe<&2, Cd.Val> -> @w: Nu.Waits(js, u, ds) -> @h: B.Waiting(k, u, E, p) -> @+i: List<&2, Word(8n)> -> @+m: Nat ->
    Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, ds, u, i))>

def of.words(+ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(ds, p, E)) -> Words(ds, p, E):
  (+n, (+hs, (ep, (ee, ok0)))) = o
  +ok = {ok0 : Bp.Homes.are_ok(n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(n, ds, hs), ep) : Words(ds, _, E)
  %Equal.sym(D.Env, E, B.Book.env(n, ds, hs), ee) : Words(ds, Bp.Book.prog(n, ds, hs), _)
  js => k => u => +w => +h => i => m => U.ever.turn(ds, N.Env.specs(B.Book.env(n, ds, hs)), u, i, Fs.Turn.words(m, Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), k, i),
    U.words.of(m, ds, N.Env.specs(B.Book.env(n, ds, hs)), Bp.Book.prog(n, ds, hs), U.book.whole(n, ds, hs, ok), js, k, u, i, w, h, B.turn.begins(n, ds, hs, ok, js, k, u, w, h, i)))

# Turns that are over stay so
# ---------------------------

def turn.later(+n: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +t: Nu.Turn, e: {Nu.Book.turn(n, ds, u, i) == t : Nu.Turn}, o: R.True(B.Turn.is_past(t)), l: T.Le(n, m)) -> {Nu.Book.turn(m, ds, u, i) == t : Nu.Turn}:
  +e1 = {e : {Nu.Book.turn(n, ds, u, i) == t : Nu.Turn}}
  %Equal.sym(Cd.Step, Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)),
    M.k.stays(n, m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i), U.past.end(Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), (%Equal.sym(Nu.Turn, Nu.Book.turn(n, ds, u, i), t, e1) : R.True(B.Turn.is_past(_)); o)), l)) :
    {Nu.Step.turn(_) == t : Nu.Turn}
  e1

def flow.later(+n: Nat, +m: Nat, +bs: List<&2, Fl.Block>, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +t: Fs.Turn, e: {Fs.Flow.turn(n, bs, k, i) == t : Fs.Turn}, o: R.True(B.Turn.is_over(t)), l: T.Le(n, m)) -> {Fs.Flow.turn(m, bs, k, i) == t : Fs.Turn}:
  +e1 = {e : {Fs.Flow.turn(n, bs, k, i) == t : Fs.Turn}}
  %Equal.sym(Fl.Step, Fl.State.run(m, bs, Fl.Step.next{Fs.Turn.start(k, i)}), Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)}),
    M.run.stays(n, m, bs, Fl.Step.next{Fs.Turn.start(k, i)}, U.over.end(Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)}), (%Equal.sym(Fs.Turn, Fs.Flow.turn(n, bs, k, i), t, e1) : R.True(B.Turn.is_over(_)); o)), l)) :
    {Fs.Step.turn(_) == t : Fs.Turn}
  e1
