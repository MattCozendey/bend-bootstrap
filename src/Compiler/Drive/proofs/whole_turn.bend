# Drive: the turns of the whole code
# ==================================
#
# A turn of a session starts with the function that waits for the answer and the bytes of the answer (Nu.Turn.start). In
# the whole code that function is the whole of the one of the code, and the bytes are whole; so the run of a turn of the
# whole code is the whole of the run of the turn (./whole_prim.bend's run.whole), with as many words at each block.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/kinds.bend as Kc
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Code/proofs/run.bend as Rc
import ../../Code/proofs/fine.bend as Fi
import ../../Code/proofs/book.bend as Bo
import ./whole_prim.bend as Wp

def Val.may(k: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match k:
    case Some{f}:
      Some{W.Val.all(f)}
    case None{}:
      None{}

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

def if.whole(b: Bool, +st: Cd.State) -> {Cd.Step.if(b, W.State.whole(st)) == W.Step.whole(Cd.Step.if(b, st)) : Cd.Step}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def call.all(m: Maybe<&2, Cd.Def>, +xs: Cd.Val, +kf: List<&2, Cd.Frame>) -> {Cd.Step.call(Wp.Def.may(m), W.Val.all(xs), W.Frames.whole(kf)) == W.Step.whole(Cd.Step.call(m, xs, kf)) : Cd.Step}:
  match m:
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
      {==}

def append.all(vs: Cd.Val, +ys: Cd.Val) -> {W.Val.all(Cd.Val.append(vs, ys)) == Cd.Val.append(W.Val.all(vs), W.Val.all(ys)) : Cd.Val}:
  match vs:
    case Cd.Val.con{+a, +b}:
      %Equal.sym(Cd.Val, W.Val.all(Cd.Val.append(b, ys)), Cd.Val.append(W.Val.all(b), W.Val.all(ys)), append.all(b, ys)) : {Cd.Val.con{W.Val.all(a), _} == Cd.Val.con{W.Val.all(a), Cd.Val.append(W.Val.all(b), W.Val.all(ys))} : Cd.Val}
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

def pap.whole(b: Bool, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +vs: Cd.Val, +d: Bool, +x: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.app.pap(b, W.Defs.whole(kd), k, W.Val.all(vs), d, W.Val.all(x), W.Frames.whole(fs)) == W.Step.whole(Cd.Step.app.pap(b, kd, k, vs, d, x, fs)) : Cd.Step}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(W.Defs.whole(kd), k), Wp.Def.may(Cd.Def.find(kd, k)), Wp.find.whole(kd, k)) : {Cd.Step.call(_, Cd.Val.append(W.Val.all(vs), Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{W.Val.all(x), Cd.Val.nil{}}}), W.Frames.whole(fs)) == W.Step.whole(Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), fs)) : Cd.Step}
      %append.all(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}) : {Cd.Step.call(Wp.Def.may(Cd.Def.find(kd, k)), _, W.Frames.whole(fs)) == W.Step.whole(Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), fs)) : Cd.Step}
      call.all(Cd.Def.find(kd, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), fs)
    case False{}:
      {==}

# an application in the whole code of the whole of a function is the whole of the application
def app.whole(+kd: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.app(W.Defs.whole(kd), d, W.Val.all(f), W.Val.all(x), W.Frames.whole(fs)) == W.Step.whole(Cd.Step.app(kd, d, f, x, fs)) : Cd.Step}:
  match f:
    case Cd.Val.fun{+d2, +g, +vs}:
      %Wp.snoc.all(vs, x) : {Cd.Step.if(Cd.Bool.is_eq(d, d2), Cd.State{Cd.Code.whole(g), _, W.Frames.whole(fs)}) == W.Step.whole(Cd.Step.if(Cd.Bool.is_eq(d, d2), Cd.State{g, Cd.Val.snoc(vs, x), fs})) : Cd.Step}
      if.whole(Cd.Bool.is_eq(d, d2), Cd.State{g, Cd.Val.snoc(vs, x), fs})
    case Cd.Val.pap{+k, +d2, +vs}:
      pap.whole(Cd.Bool.is_eq(d, d2), kd, k, vs, d, x, fs)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# the start of a turn of the whole code, after the whole of the function k, is the whole of the start
def start.whole(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> {Turn.start(Val.may(k), ds, i) == W.Step.whole(Nu.Turn.start(k, ds, i)) : Cd.Step}:
  match k:
    case None{}:
      Equal.sym(Cd.Step, W.Step.whole(Sp.Book.begin(ds, i)), Sp.Book.begin(ds, i), W.begin.whole(ds, i))
    case Some{+f}:
      %bytes.whole(i) : {Cd.Step.app(W.Defs.whole(Nv.Book.code(ds)), False{}, W.Val.all(f), _, Nil{}) == W.Step.whole(Cd.Step.app(Nv.Book.code(ds), False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{})) : Cd.Step}
      app.whole(Nv.Book.code(ds), False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{})

# FACT: the run of a turn of the whole code is the whole of the run of the turn, where its start's kinds hold
def turn.whole(n: Nat, +ds: List<&2, Bk.Def>, +k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +w: Kc.Wp(Nu.Turn.start(k, ds, i), Nv.Book.code(ds))) ->
  {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), Turn.start(Val.may(k), ds, i)) == W.Step.whole(Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i))) : Cd.Step}:
  %Equal.sym(Cd.Step, Turn.start(Val.may(k), ds, i), W.Step.whole(Nu.Turn.start(k, ds, i)), start.whole(k, ds, i)) : {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), _) == W.Step.whole(Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i))) : Cd.Step}
  Wp.run.whole(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i), Bo.book.k(ds), w)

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
