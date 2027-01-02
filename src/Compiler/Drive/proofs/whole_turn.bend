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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Imp
import ./terms.bend as Te

def Val.may(k: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match k:
    case Some{f}:
      Some{W.Val.all(f)}
    case None{}:
      k

# the start of a turn of the whole code of ds (Nu.Turn.start, on W.Defs.whole)
def Turn.start(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>) -> Cd.Step:
  match k:
    case None{}:
      Sp.Book.begin(ds, i)
    case Some{f}:
      Cd.Step.app(W.whole.code(ds), False{}, f, Te.of.bytes(i), Nil{})

def tup.whole(+a: Cd.Val, +b: Cd.Val, ha: Wp.Whole(a), hb: Wp.Whole(b)) -> Wp.Whole(Te.tup.Q1(a, b)):
  %Equal.sym(Cd.Val, W.Val.all(a), a, ha) : {Cd.Val.tup{Bk.Quan.Q1{}, _, W.Val.all(b)} == Te.tup.Q1(a, b) : Cd.Val}
  %Equal.sym(Cd.Val, W.Val.all(b), b, hb) : {Cd.Val.tup{Bk.Quan.Q1{}, a, _} == Te.tup.Q1(a, b) : Cd.Val}
  {==}

def ctor2.whole(+k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, ha: Wp.Whole(Sp.Val.of(a)), hb: Wp.Whole(Sp.Val.of(b))) -> Wp.Whole(Sp.Val.of(Pg.Program.ctor(k, [a, b]))):
  +t1: Cd.Val = Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(b), Te.lab.unit()}
  tup.whole(Cd.Val.lab{k}, Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), t1}, {==}, tup.whole(Sp.Val.of(a), t1, ha, tup.whole(Sp.Val.of(b), Te.lab.unit(), hb, {==})))

def word.whole(n: Nat, w: Word(n)) -> Wp.Whole(Sp.Val.of(Pg.Program.word(n, w))):
  match n w:
    case 0n _:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      ctor2.whole(Pg.Program.name.wcon(), Pg.Program.bit(b), Pg.Program.word(p, t), By.bool(b, b2 => Wp.Whole(Sp.Val.of(Pg.Program.bit(b2))), {==}, {==}), word.whole(p, t))

# the bytes of an input are whole
def bytes.whole(i: List<&2, Word(8n)>) -> Wp.Whole(Te.of.bytes(i)):
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      ctor2.whole(Pg.Program.name.con(), Pg.Program.word(8n, b), Pg.Program.bytes(rest), word.whole(8n, b), bytes.whole(rest))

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

# an application in the whole code of the whole of a function is the whole of the application
def app.whole(+kd: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.app(W.Defs.whole(kd), d, W.Val.all(f), W.Val.all(x), W.Frames.whole(fs)) == W.Step.whole(Cd.Step.app(kd, d, f, x, fs)) : Cd.Step}:
  match f:
    case Cd.Val.fun{+d2, +g, +vs}:
      -t1: Cd.State = Cd.State{g, Cd.Val.snoc(vs, x), fs}
      %Wp.snoc.all(vs, x) : {Cd.Step.if(Sd.Bool.is_eq(d, d2), Cd.State{Cd.Code.whole(g), _, W.Frames.whole(fs)}) == W.Step.whole(Cd.Step.if(Sd.Bool.is_eq(d, d2), t1)) : Cd.Step}
      By.bool(Sd.Bool.is_eq(d, d2), b => {Cd.Step.if(b, W.State.whole(t1)) == W.Step.whole(Cd.Step.if(b, t1)) : Cd.Step}, {==}, {==})
    case Cd.Val.pap{+k, +d2, +vs}:
      -t4 = W.Frames.whole(fs)
      +t3 = Cd.Def.find(kd, k)
      -t2 = Cd.Val.append(vs, Te.con.lab(d, x))
      By.bool(Sd.Bool.is_eq(d, d2), b2 => {Cd.Step.app.pap(b2, W.Defs.whole(kd), k, W.Val.all(vs), d, W.Val.all(x), t4) == W.Step.whole(Cd.Step.app.pap(b2, kd, k, vs, d, x, fs)) : Cd.Step}, (%Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(W.Defs.whole(kd), k), Wp.Def.may(t3), Wp.find.whole(kd, k)) : {Cd.Step.call(_, Cd.Val.append(W.Val.all(vs), Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{W.Val.all(x), Cd.Val.nil{}}}), t4) == W.Step.whole(Cd.Step.call(t3, t2, fs)) : Cd.Step}; %append.all(vs, Te.con.lab(d, x)) : {Cd.Step.call(Wp.Def.may(t3), _, t4) == W.Step.whole(Cd.Step.call(t3, t2, fs)) : Cd.Step}; {\{Some: \{Cd.Def.fun: _ => _ => _ => {==}; \{Cd.Def.run: _ => _ => {==}; \{}}}; \{None: {==}; \{}}} : @m2: Maybe<&2, Cd.Def> -> {Cd.Step.call(Wp.Def.may(m2), W.Val.all(t2), t4) == W.Step.whole(Cd.Step.call(m2, t2, fs)) : Cd.Step}}(t3)), {==})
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
      -t1 = Sp.Book.begin(ds, i)
      Equal.sym(Cd.Step, W.Step.whole(t1), t1, (+sg = Nv.Sigs.of(ds); +v = {Te.of.bytes(i) : Cd.Val}; %W.start(sg, Pg.Program.name.main()) : {Cd.Step.next{Cd.State{_, Cd.Val.con{W.Val.all(v), Cd.Val.nil{}}, Nil{}}} == t1 : Cd.Step}; %W.of.bytes(i) : {Cd.Step.next{Cd.State{Nv.Book.start(sg, Pg.Program.name.main()), Cd.Val.con{_, Cd.Val.nil{}}, Nil{}}} == t1 : Cd.Step}; {==}))
    case Some{+f}:
      %bytes.whole(i) : {Cd.Step.app(W.whole.code(ds), False{}, W.Val.all(f), _, Nil{}) == W.Step.whole(Cd.Step.app(Nv.Book.code(ds), False{}, f, Te.of.bytes(i), Nil{})) : Cd.Step}
      app.whole(Nv.Book.code(ds), False{}, f, Te.of.bytes(i), Nil{})

# FACT: the run of a turn of the whole code is the whole of the run of the turn, where its start's kinds hold
def turn.whole(n: Nat, +ds: List<&2, Bk.Def>, +k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +w: Kc.Wp(Nu.Turn.start(k, ds, i), Nv.Book.code(ds))) ->
  {Cd.State.run(n, W.whole.code(ds), Turn.start(Val.may(k), ds, i)) == W.Step.whole(Te.run.code(n, ds, k, i)) : Cd.Step}:
  %Equal.sym(Cd.Step, Turn.start(Val.may(k), ds, i), W.Step.whole(Nu.Turn.start(k, ds, i)), start.whole(k, ds, i)) : {Cd.State.run(n, W.whole.code(ds), _) == W.Step.whole(Te.run.code(n, ds, k, i)) : Cd.Step}
  Wp.run.whole(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i), Bo.book.k(ds), w)

# and holds as many words at the end of each block
def words.whole(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +p: Kc.Dfs(kd, kd), +w: Kc.Wp(s, kd)) ->
  {Nu.Run.words(n, W.Defs.whole(kd), W.Step.whole(s)) == Nu.Run.words(n, kd, s) : Nat}:
  match n s:
    case 1n+m Cd.Step.next{+t}:
      -t3 = Sp.State.words(kd, t)
      -t2 = W.Defs.whole(kd)
      -t1 = Nat.max(Sd.Maybe.nat(t3), Nu.Run.words(m, kd, Cd.State.step(kd, t)))
      %Equal.sym(Maybe<&2, Nat>, Sp.State.words(t2, W.State.whole(t)), t3, W.words.whole(kd, t)) : {Nat.max(Sd.Maybe.nat(_), Nu.Run.words(m, t2, Cd.State.step(t2, W.State.whole(t)))) == t1 : Nat}
      %Equal.sym(Cd.Step, Cd.State.step(t2, W.State.whole(t)), W.whole.step(kd, t), W.step.whole(kd, t, Fi.ws.fine(kd, t, w))) : {Nat.max(Sd.Maybe.nat(t3), Nu.Run.words(m, t2, _)) == t1 : Nat}
      %Equal.sym(Nat, Nu.Run.words(m, t2, W.whole.step(kd, t)), Nu.Run.words(m, kd, Cd.State.step(kd, t)), words.whole(m, kd, Cd.State.step(kd, t), p, Rc.step.wp(kd, t, p, w))) : {Nat.max(Sd.Maybe.nat(t3), _) == t1 : Nat}
      {==}
    case 0n _:
      {==}
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}
