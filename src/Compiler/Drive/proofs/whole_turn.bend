# Drive: the turns of the whole code
# ==================================
#
# A turn of a session starts with the function that waits for the answer and the bytes of the answer (Nu.Turn.start). In
# the whole code that function is the whole of the one of the code, and the bytes are whole; so the run of a turn of the
# whole code is the whole of the run of the turn, with as many words at each block.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Build/proofs/whole.bend as Bw
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/kinds.bend as Kc
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Code/proofs/run.bend as Rc
import ../../Code/proofs/fine.bend as Fi
import ../../Code/proofs/book.bend as Bo
import ./whole_prim.bend as Wp

# the start of a turn of the whole code of ds (Nu.Turn.start, on W.Defs.whole)
def Turn.start(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>) -> Cd.Step:
  match k:
    case None{}:
      Sp.Book.begin(ds, i)
    case Some{f}:
      Cd.Step.app(W.Defs.whole(Nv.Book.code(ds)), False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{})

def tup.whole(+a: Cd.Val, +b: Cd.Val, ha: Wp.Whole(a), hb: Wp.Whole(b)) -> Wp.Whole(Cd.Val.tup{Bk.Quan.Q1{}, a, b}):
  %Equal.sym(Cd.Val, W.Val.all(a), a, ha) : {Cd.Val.tup{Bk.Quan.Q1{}, _, W.Val.all(b)} == Cd.Val.tup{Bk.Quan.Q1{}, a, b} : Cd.Val}
  %Equal.sym(Cd.Val, W.Val.all(b), b, hb) : {Cd.Val.tup{Bk.Quan.Q1{}, a, _} == Cd.Val.tup{Bk.Quan.Q1{}, a, b} : Cd.Val}
  {==}

def ctor2.whole(+k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, ha: Wp.Whole(Sp.Val.of(a)), hb: Wp.Whole(Sp.Val.of(b))) -> Wp.Whole(Sp.Val.of(Pg.Program.ctor(k, [a, b]))):
  tup.whole(Cd.Val.lab{k}, Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(b), Cd.Val.lab{Pg.Program.name.unit()}}}, {==}, tup.whole(Sp.Val.of(a), Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(b), Cd.Val.lab{Pg.Program.name.unit()}}, ha, tup.whole(Sp.Val.of(b), Cd.Val.lab{Pg.Program.name.unit()}, hb, {==})))

def bit.whole(b: Bool) -> Wp.Whole(Sp.Val.of(Pg.Program.bit(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def word.whole(n: Nat, w: Word(n)) -> Wp.Whole(Sp.Val.of(Pg.Program.word(n, w))):
  match n w:
    case 0n _:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      ctor2.whole(Pg.Program.name.wcon(), Pg.Program.bit(b), Pg.Program.word(p, t), bit.whole(b), word.whole(p, t))

# the bytes of an input are whole
def bytes.whole(i: List<&2, Word(8n)>) -> Wp.Whole(Sp.Val.of(Pg.Program.bytes(i))):
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      ctor2.whole(Pg.Program.name.con(), Pg.Program.word(8n, b), Pg.Program.bytes(rest), word.whole(8n, b), bytes.whole(rest))

# the start of a turn of the whole code, after the whole of the function k, is the whole of the start
def start.whole(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> {Turn.start(W.Mb.all(k), ds, i) == W.Step.whole(Nu.Turn.start(k, ds, i)) : Cd.Step}:
  match k:
    case None{}:
      Equal.sym(Cd.Step, W.Step.whole(Sp.Book.begin(ds, i)), Sp.Book.begin(ds, i), W.begin.whole(ds, i))
    case Some{+f}:
      %bytes.whole(i) : {Cd.Step.app(W.Defs.whole(Nv.Book.code(ds)), False{}, W.Val.all(f), _, Nil{}) == W.Step.whole(Cd.Step.app(Nv.Book.code(ds), False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{})) : Cd.Step}
      W.app(Nv.Book.code(ds), False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{})

# FACT: the run of a turn of the whole code is the whole of the run of the turn, where its start's kinds hold
def turn.whole(n: Nat, +ds: List<&2, Bk.Def>, +k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +w: Kc.Wp(Nu.Turn.start(k, ds, i), Nv.Book.code(ds))) ->
  {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), Turn.start(W.Mb.all(k), ds, i)) == W.Step.whole(Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i))) : Cd.Step}:
  %Equal.sym(Cd.Step, Turn.start(W.Mb.all(k), ds, i), W.Step.whole(Nu.Turn.start(k, ds, i)), start.whole(k, ds, i)) : {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), _) == W.Step.whole(Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i))) : Cd.Step}
  Bw.run.go(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i), Bo.book.k(ds), w)

# and holds as many words at the end of each block
def words.whole(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +p: Kc.Dfs(kd, kd), +w: Kc.Wp(s, kd)) ->
  {Nu.Run.words(n, W.Defs.whole(kd), W.Step.whole(s)) == Nu.Run.words(n, kd, s) : Nat}:
  match n s:
    case 1n+m Cd.Step.next{+t}:
      %Equal.sym(Maybe<&2, Nat>, Sp.State.words(W.Defs.whole(kd), W.State.whole(t)), Sp.State.words(kd, t), W.words.whole(kd, t)) : {Nat.max(Nu.Words.or(_), Nu.Run.words(m, W.Defs.whole(kd), Cd.State.step(W.Defs.whole(kd), W.State.whole(t)))) == Nat.max(Nu.Words.or(Sp.State.words(kd, t)), Nu.Run.words(m, kd, Cd.State.step(kd, t))) : Nat}
      %Equal.sym(Cd.Step, Cd.State.step(W.Defs.whole(kd), W.State.whole(t)), W.Step.whole(Cd.State.step(kd, t)), W.step.whole(kd, t, Fi.ws.fine(kd, t, w))) : {Nat.max(Nu.Words.or(Sp.State.words(kd, t)), Nu.Run.words(m, W.Defs.whole(kd), _)) == Nat.max(Nu.Words.or(Sp.State.words(kd, t)), Nu.Run.words(m, kd, Cd.State.step(kd, t))) : Nat}
      %Equal.sym(Nat, Nu.Run.words(m, W.Defs.whole(kd), W.Step.whole(Cd.State.step(kd, t))), Nu.Run.words(m, kd, Cd.State.step(kd, t)), words.whole(m, kd, Cd.State.step(kd, t), p, Rc.step.wp(kd, t, p, w))) : {Nat.max(Nu.Words.or(Sp.State.words(kd, t)), _) == Nat.max(Nu.Words.or(Sp.State.words(kd, t)), Nu.Run.words(m, kd, Cd.State.step(kd, t))) : Nat}
      {==}
    case 0n _:
      {==}
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}
