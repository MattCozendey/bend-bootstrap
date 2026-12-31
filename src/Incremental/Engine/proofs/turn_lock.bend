# The engine: the walk over a book that does not change
# =====================================================
#
# Two programs come from a walk that keeps nothing: the one of a fresh compile, and the one
# of an engine without the optimizer (Src). An engine that starts with the same fuel makes the
# same steps (walk). So what holds of its walk holds of these too.

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../core.bend as Co
import ../spec.bend as Sp
import ./moves.bend as Mv
import ./ops.bend as Op
import ./laws.bend as La
import ./tab_history.bend as Hi
# the proofs of the laws that are used here
import ./tab_laws.bend as Ta
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be

# The defs of an engine
# ---------------------
#
# They do not depend on what it was opened with, nor on what it was asked for.

def made.defs(+st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> {En.Engine.defs(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.made(st, s, k))) == En.Engine.defs(st) : Nm.Trie<Bk.Def>}:
  Hi.made.rest(rt => ds => kn => ws => {ds == En.Engine.defs(st) : Nm.Trie<Bk.Def>}, s, k, st, {==})

def last.defs(-R: Data, -O: Data, -L: Data, st: Co.Engine<R, O, L>, -pl: Bool, -la: Co.Last<O, L>) -> {Co.Engine.defs(R, O, L, Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), pl)) == Co.Engine.defs(R, O, L, st) : Nm.Trie<Bk.Def>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def move.defs(-R: Data, -O: Data, -L: Data, m: Mv.Move, +st: Co.Engine<R, O, L>, +su: Co.Engine<R, O, L>, e: {Co.Engine.defs(R, O, L, st) == Co.Engine.defs(R, O, L, su) : Nm.Trie<Bk.Def>}) -> {Mv.Move.defs(R, O, L, m, st) == Mv.Move.defs(R, O, L, m, su) : Nm.Trie<Bk.Def>}:
  match m:
    case Mv.Move.load{_}:
      {==}
    case Mv.Move.edit{+es}:
      Equal.cong(Nm.Trie<Bk.Def>, Nm.Trie<Bk.Def>, t => Co.Defs.edit(es, t), Co.Engine.defs(R, O, L, st), Co.Engine.defs(R, O, L, su), e)

def run.defs(+m: Mv.Move, +st: En.Engine) -> {En.Engine.defs(Mv.Move.run(m, st)) == Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, st) : Nm.Trie<Bk.Def>}:
  {==}

# FACT: two engines with the same operations have the same defs
def defs.same(h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +m: Op.Seed<Ob.Obj>) -> {En.Engine.defs(Op.run(h, n)) == En.Engine.defs(Op.run(h, m)) : Nm.Trie<Bk.Def>}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+mv}, +rest}:
      +a = Op.run(rest, n)
      +b = Op.run(rest, m)
      Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(Mv.Move.run(mv, a)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, mv, a), En.Engine.defs(Mv.Move.run(mv, b)), run.defs(mv, a),
        Equal.trans(Nm.Trie<Bk.Def>, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, mv, a), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, mv, b), En.Engine.defs(Mv.Move.run(mv, b)), move.defs(Ob.Obj, Ob.Obj, Lk.Linked, mv, a, b, defs.same(rest, n, m)), Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(Mv.Move.run(mv, b)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, mv, b), run.defs(mv, b))))
    case Con{Op.Op.made{+s, +k}, +rest}:
      +a = Op.run(rest, n)
      +b = Op.run(rest, m)
      Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.made(a, s, k))), En.Engine.defs(a), En.Engine.defs(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.made(b, s, k))), made.defs(a, s, k),
        Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(a), En.Engine.defs(b), En.Engine.defs(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.made(b, s, k))), defs.same(rest, n, m), Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.made(b, s, k))), En.Engine.defs(b), made.defs(b, s, k))))
    case Con{Op.Op.last{+pl, +la}, +rest}:
      +a = Op.run(rest, n)
      +b = Op.run(rest, m)
      Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(En.Engine.linked(En.Engine.with(a, la), pl)), En.Engine.defs(a), En.Engine.defs(En.Engine.linked(En.Engine.with(b, la), pl)), last.defs(Ob.Obj, Ob.Obj, Lk.Linked, a, pl, la),
        Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(a), En.Engine.defs(b), En.Engine.defs(En.Engine.linked(En.Engine.with(b, la), pl)), defs.same(rest, n, m), Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(En.Engine.linked(En.Engine.with(b, la), pl)), En.Engine.defs(b), last.defs(Ob.Obj, Ob.Obj, Lk.Linked, b, pl, la))))

# Books that do not change
# ------------------------

type Src<-R: Data, -O: Data, -L: Data> is Data:
  # what an engine compiles without the optimizer after the operations h
  Src.bare{n: Op.Seed<R>, h: Op.Ops(O, L)}
  # a fresh compile of the book ds
  Src.fresh{f: Nat, rt: R, ds: List<&2, Bk.Def>}

def Src.book(s: Src<Ob.Obj, Ob.Obj, Lk.Linked>) -> Bd.Book:
  match s:
    case Src.bare{n, h}:
      La.Bare(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n))
    case Src.fresh{f, _, ds}:
      Op.Fresh.book(f, ds)

# the engine that makes the same steps
def Src.seed(-R: Data, -O: Data, -L: Data, s: Src<R, O, L>) -> Op.Seed<R>:
  match s:
    case Src.bare{n, _}:
      Op.Seed{0n, Op.Seed.runtime(R, n)}
    case Src.fresh{f, rt, _}:
      Op.Seed{f, rt}

def Src.ops(-R: Data, -O: Data, -L: Data, s: Src<R, O, L>) -> Op.Ops(O, L):
  match s:
    case Src.bare{_, h}:
      h
    case Src.fresh{_, _, ds}:
      [Op.Op.move{Mv.Move.load{ds}}]

# ds is the book of s
def Fits(-R: Data, -O: Data, -L: Data, s: Src<R, O, L>, +ds: List<&2, Bk.Def>) -> Data:
  match s:
    case Src.bare{_, +h}:
      Op.Same(O, L, ds, h)
    case Src.fresh{_, _, es}:
      {es == ds : List<&2, Bk.Def>}

def agree.refl(ks: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>) -> Sp.Books.agree(ks, ds, ds):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, agree.refl(rest, ds))

def fits.same(-R: Data, -O: Data, -L: Data, s: Src<R, O, L>, +ds: List<&2, Bk.Def>, f: Fits(R, O, L, s, ds)) -> Op.Same(O, L, ds, Src.ops(R, O, L, s)):
  match s:
    case Src.bare{_, _}:
      f
    case Src.fresh{_, _, +es}:
      %f : Sp.Books.same(_, es)
      agree.refl(Sp.Book.names(es, Sp.Book.names(es, Nil{})), es)

# the engine after it was asked for the homes as
def Src.run(+s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +as: List<&2, Nt.Home>) -> En.Engine:
  Op.run(Op.asks(Ob.Obj, Lk.Linked, as, Src.ops(Ob.Obj, Ob.Obj, Lk.Linked, s)), Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s))

def book.defs(s: Src<Ob.Obj, Ob.Obj, Lk.Linked>) -> {En.Engine.defs(Src.run(s, Nil{})) == Bd.Book.defs(Src.book(s)) : Nm.Trie<Bk.Def>}:
  match s:
    case Src.bare{+n, +h}:
      defs.same(h, Op.Seed{0n, Op.Seed.runtime(Ob.Obj, n)}, n)
    case Src.fresh{_, _, _}:
      {==}

def book.object(s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, f: Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +i: Nt.Home) -> {La.Got.obj(Bd.Book, Bui.Book.get(Src.book(s), i)) == La.Object(Op.Seed.fuel(Ob.Obj, Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s)), ds, i) : Maybe<&2, Ob.Obj>}:
  match s:
    case Src.bare{+n, +h}:
      La.a_plain_object(n, h, ds, f, i)
    case Src.fresh{+u, _, +es}:
      %f : {La.Got.obj(Bd.Book, Bui.Book.get(Op.Fresh.book(u, es), i)) == La.Object(u, _, i) : Maybe<&2, Ob.Obj>}
      {==}

# the operations after it was asked have the same book
def asks.same(-O: Data, -L: Data, +as: List<&2, Nt.Home>, +h: Op.Ops(O, L), +ds: List<&2, Bk.Def>, e: Op.Same(O, L, ds, h)) -> Op.Same(O, L, ds, Op.asks(O, L, as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(O, L, Op.asks(O, L, as, h)), Op.book(O, L, h), Op.asks.book(O, L, as, h)) : Sp.Books.same(ds, _)
  e

def run.object(+s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +as: List<&2, Nt.Home>, +i: Nt.Home) -> {La.Got.obj(En.Engine, En.Engine.get(Src.run(s, as), i)) == La.Object(Op.Seed.fuel(Ob.Obj, Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s)), ds, i) : Maybe<&2, Ob.Obj>}:
  La.an_object(Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s), Op.asks(Ob.Obj, Lk.Linked, as, Src.ops(Ob.Obj, Ob.Obj, Lk.Linked, s)), ds, asks.same(Ob.Obj, Lk.Linked, as, Src.ops(Ob.Obj, Ob.Obj, Lk.Linked, s), ds, fits.same(Ob.Obj, Ob.Obj, Lk.Linked, s, ds, f)), i)

# The same steps
# --------------

# the walk of the engine and that of the book have the same homes
def Both(-w: Wk.Walk<En.Engine, Ob.Obj>, -v: Wk.Walk<Bd.Book, Ob.Obj>, +s: Src<Ob.Obj, Ob.Obj, Lk.Linked>) -> Data:
  Sigma<&2, &2, List<&2, Bd.Want>, ns => Sigma<&2, &2, Hm.Homes<Wk.Seen<Ob.Obj>>, hs => Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, Nt.Home>, ts => Sigma<&2, &2, List<&2, Nt.Home>, as =>
    K.P2({w == Wk.Walk{ns, hs, k, ts, Src.run(s, as)} : Wk.Walk<En.Engine, Ob.Obj>}, {v == Wk.Walk{ns, hs, k, ts, Src.book(s)} : Wk.Walk<Bd.Book, Ob.Obj>})>>>>>

def Got.book(-O: Data, g: Wk.Got<Bd.Book, O>) -> Bd.Book:
  match g:
    case Wk.Got{_, b}:
      b

def got(g: Wk.Got<En.Engine, Ob.Obj>, q: Wk.Got<Bd.Book, Ob.Obj>, +s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +as: List<&2, Nt.Home>, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>,
  +e: {La.Got.obj(En.Engine, g) == La.Got.obj(Bd.Book, q) : Maybe<&2, Ob.Obj>}, eg: {Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, g) == Src.run(s, as) : En.Engine}, eq: {Got.book(Ob.Obj, q) == Src.book(s) : Bd.Book}) -> Both(Wk.Walk.got(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, g, i, p, ns, hs, k, ts), Wk.Walk.got(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, q, i, p, ns, hs, k, ts), s):
  match g q:
    case Wk.Got{Some{Wk.Out{+o, _, _}}, +st} Wk.Got{Some{Wk.Out{+u, _, _}}, +b}:
      +xs = Bd.Homes.wants(Ob.Obj.homes(o, Nil{}), Some{i}, ns)
      +t = Hm.Homes.set(Wk.Seen<Ob.Obj>, i, Some{Wk.Seen{o, k, p}}, hs)
      (xs, (t, (1n+k, (Con{i, ts}, (as, (Equal.cong(En.Engine, Wk.Walk<En.Engine, Ob.Obj>, x => Wk.Walk{xs, t, 1n+k, Con{i, ts}, x}, st, Src.run(s, as), eg),
        (%K.some.inj(Ob.Obj, o, u, e) : {Wk.Walk{Bd.Homes.wants(Ob.Obj.homes(_, Nil{}), Some{i}, ns), Hm.Homes.set(Wk.Seen<Ob.Obj>, i, Some{Wk.Seen{_, k, p}}, hs), 1n+k, Con{i, ts}, b} == Wk.Walk{xs, t, 1n+k, Con{i, ts}, Src.book(s)} : Wk.Walk<Bd.Book, Ob.Obj>};
         Equal.cong(Bd.Book, Wk.Walk<Bd.Book, Ob.Obj>, x => Wk.Walk{xs, t, 1n+k, Con{i, ts}, x}, b, Src.book(s), eq))))))))
    case Wk.Got{None{}, +st} Wk.Got{None{}, +b}:
      (ns, (hs, (k, (ts, (as, (Equal.cong(En.Engine, Wk.Walk<En.Engine, Ob.Obj>, x => Wk.Walk{ns, hs, k, ts, x}, st, Src.run(s, as), eg), Equal.cong(Bd.Book, Wk.Walk<Bd.Book, Ob.Obj>, x => Wk.Walk{ns, hs, k, ts, x}, b, Src.book(s), eq)))))))
    case Wk.Got{None{}, +st} Wk.Got{Some{Wk.Out{+u, +lg, +ks}}, +b}:
      K.none.some(Ob.Obj, Both(Wk.Walk.got(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, Wk.Got{None{}, st}, i, p, ns, hs, k, ts), Wk.Walk.got(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, Wk.Got{Some{Wk.Out{u, lg, ks}}, b}, i, p, ns, hs, k, ts), s), u, e)
    case Wk.Got{Some{Wk.Out{+o, +lg, +ks}}, +st} Wk.Got{None{}, +b}:
      K.none.some(Ob.Obj, Both(Wk.Walk.got(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, Wk.Got{Some{Wk.Out{o, lg, ks}}, st}, i, p, ns, hs, k, ts), Wk.Walk.got(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, Wk.Got{None{}, b}, i, p, ns, hs, k, ts), s), o, Equal.sym(Maybe<&2, Ob.Obj>, Some{o}, None{}, e))

def get.state(i: Nt.Home, +s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +as: List<&2, Nt.Home>) -> {Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.get(Src.run(s, as), i)) == Src.run(s, Con{i, as}) : En.Engine}:
  match i:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def get.book(b: Bd.Book, i: Nt.Home) -> {Got.book(Ob.Obj, Bui.Book.get(b, i)) == b : Bd.Book}:
  match b i:
    case Bd.Book{_, _} Nt.Home.def{_, _}:
      {==}
    case Bd.Book{_, _} Nt.Home.rt{}:
      {==}

def if(has: Bool, +s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +as: List<&2, Nt.Home>, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>) ->
  Both(Wk.Walk.if(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), has, i, p, ns, hs, k, ts, Src.run(s, as)), Wk.Walk.if(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, has, i, p, ns, hs, k, ts, Src.book(s)), s):
  match has:
    case True{}:
      (ns, (hs, (k, (ts, (as, ({==}, {==}))))))
    case False{}:
      +g = En.Engine.get(Src.run(s, as), i)
      +q = Bui.Book.get(Src.book(s), i)
      got(g, q, s, Con{i, as}, i, p, ns, hs, k, ts, Equal.trans(Maybe<&2, Ob.Obj>, La.Got.obj(En.Engine, g), La.Object(Op.Seed.fuel(Ob.Obj, Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s)), ds, i), La.Got.obj(Bd.Book, q), run.object(s, ds, f, as, i), Equal.sym(Maybe<&2, Ob.Obj>, La.Got.obj(Bd.Book, q), La.Object(Op.Seed.fuel(Ob.Obj, Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s)), ds, i), book.object(s, ds, f, i))),
        get.state(i, s, as), get.book(Src.book(s), i))

# Rounds
# ------

# after two walks with the same homes come two again
def then(-w: Wk.Walk<En.Engine, Ob.Obj>, -v: Wk.Walk<Bd.Book, Ob.Obj>, +s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, -F: Wk.Walk<En.Engine, Ob.Obj> -> Wk.Walk<En.Engine, Ob.Obj>, -H: Wk.Walk<Bd.Book, Ob.Obj> -> Wk.Walk<Bd.Book, Ob.Obj>, q: Both(w, v, s),
  ih: @+ns: List<&2, Bd.Want> -> @+hs: Hm.Homes<Wk.Seen<Ob.Obj>> -> @+k: Nat -> @+ts: List<&2, Nt.Home> -> @+as: List<&2, Nt.Home> -> Both(F(Wk.Walk{ns, hs, k, ts, Src.run(s, as)}), H(Wk.Walk{ns, hs, k, ts, Src.book(s)}), s)) -> Both(F(w), H(v), s):
  (+ns, r1) = q
  (+hs, r2) = r1
  (+k, r3) = r2
  (+ts, r4) = r3
  (+as, r5) = r4
  (e1, e2) = r5
  %Equal.sym(Wk.Walk<En.Engine, Ob.Obj>, w, Wk.Walk{ns, hs, k, ts, Src.run(s, as)}, e1) : Both(F(_), H(v), s)
  %Equal.sym(Wk.Walk<Bd.Book, Ob.Obj>, v, Wk.Walk{ns, hs, k, ts, Src.book(s)}, e2) : Both(F(Wk.Walk{ns, hs, k, ts, Src.run(s, as)}), H(_), s)
  ih(ns, hs, k, ts, as)

def round(js: List<&2, Bd.Want>, +s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>, +as: List<&2, Nt.Home>) ->
  Both(Wk.Walk.round(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), js, Wk.Walk{ns, hs, k, ts, Src.run(s, as)}), Wk.Walk.round(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, js, Wk.Walk{ns, hs, k, ts, Src.book(s)}), s):
  match js:
    case Nil{}:
      (ns, (hs, (k, (ts, (as, ({==}, {==}))))))
    case Con{Bd.Want{+i, +p}, +rest}:
      +b = Wk.Homes.has(Wk.Seen<Ob.Obj>, i, hs)
      then(Wk.Walk.if(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), b, i, p, ns, hs, k, ts, Src.run(s, as)), Wk.Walk.if(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, b, i, p, ns, hs, k, ts, Src.book(s)), s,
        w => Wk.Walk.round(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), rest, w), v => Wk.Walk.round(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, rest, v), if(b, s, ds, f, as, i, p, ns, hs, k, ts), xs => t => j => us => bs => round(rest, s, ds, f, xs, t, j, us, bs))

def go(n: Nat, ns: List<&2, Bd.Want>, +s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>, +as: List<&2, Nt.Home>) ->
  Both(Wk.Walk.go(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), n, Wk.Walk{ns, hs, k, ts, Src.run(s, as)}), Wk.Walk.go(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, n, Wk.Walk{ns, hs, k, ts, Src.book(s)}), s):
  match n ns:
    case 0n +xs:
      (xs, (hs, (k, (ts, (as, ({==}, {==}))))))
    case 1n+_ Nil{}:
      (Nil{}, (hs, (k, (ts, (as, ({==}, {==}))))))
    case 1n++m Con{+x, +rest}:
      +js = {Con{x, rest} : List<&2, Bd.Want>}
      then(Wk.Walk.round(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), js, Wk.Walk{Nil{}, hs, k, ts, Src.run(s, as)}), Wk.Walk.round(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, js, Wk.Walk{Nil{}, hs, k, ts, Src.book(s)}), s,
        w => Wk.Walk.go(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), m, w), v => Wk.Walk.go(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, m, v), round(js, s, ds, f, Nil{}, hs, k, ts, as), xs => t => j => us => bs => go(m, xs, s, ds, f, t, j, us, bs))

# the walk over the book of s, from the homes ss on
def Src.walk(+s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ss: List<&2, Nt.Home>) -> Wk.Walk<Bd.Book, Ob.Obj>:
  Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(Src.book(s)), ss, Src.book(s))

def Src.engine(+s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ss: List<&2, Nt.Home>) -> Wk.Walk<En.Engine, Ob.Obj>:
  La.Engine.walk(Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s), Src.ops(Ob.Obj, Ob.Obj, Lk.Linked, s), ss)

# FACT: the engine makes the same steps
def walk(+s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +ss: List<&2, Nt.Home>) -> Both(Src.engine(s, ss), Src.walk(s, ss), s):
  %book.defs(s) : Both(Src.engine(s, ss), Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, _, ss, Src.book(s)), s)
  go(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, En.Engine.defs(Src.run(s, Nil{})), 0n)), Bd.Homes.wants(ss, None{}, Nil{}), s, ds, f, Hm.Homes.none(Wk.Seen<Ob.Obj>), 0n, Nil{}, Nil{})

# so it has the same edits
def both.edits(-w: Wk.Walk<En.Engine, Ob.Obj>, -v: Wk.Walk<Bd.Book, Ob.Obj>, +s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, q: Both(w, v, s)) -> {La.Walk.edits(En.Engine, w) == La.Walk.edits(Bd.Book, v) : List<&2, Be.Edit<Ob.Obj>>}:
  (+ns, r1) = q
  (+hs, r2) = r1
  (+k, r3) = r2
  (+ts, r4) = r3
  (+as, r5) = r4
  (e1, e2) = r5
  %Equal.sym(Wk.Walk<En.Engine, Ob.Obj>, w, Wk.Walk{ns, hs, k, ts, Src.run(s, as)}, e1) : {La.Walk.edits(En.Engine, _) == La.Walk.edits(Bd.Book, v) : List<&2, Be.Edit<Ob.Obj>>}
  %Equal.sym(Wk.Walk<Bd.Book, Ob.Obj>, v, Wk.Walk{ns, hs, k, ts, Src.book(s)}, e2) : {La.Walk.edits(En.Engine, Wk.Walk{ns, hs, k, ts, Src.run(s, as)}) == La.Walk.edits(Bd.Book, _) : List<&2, Be.Edit<Ob.Obj>>}
  {==}

def edits.same(+s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +ss: List<&2, Nt.Home>) -> {La.Walk.edits(En.Engine, Src.engine(s, ss)) == La.Walk.edits(Bd.Book, Src.walk(s, ss)) : List<&2, Be.Edit<Ob.Obj>>}:
  both.edits(Src.engine(s, ss), Src.walk(s, ss), s, walk(s, ds, f, ss))

# and the same table
def both.table(-w: Wk.Walk<En.Engine, Ob.Obj>, -v: Wk.Walk<Bd.Book, Ob.Obj>, +s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, q: Both(w, v, s)) -> {La.Walk.table(Ob.Obj, En.Engine, w) == La.Walk.table(Ob.Obj, Bd.Book, v) : Hm.Homes<Wk.Seen<Ob.Obj>>}:
  (+ns, r1) = q
  (+hs, r2) = r1
  (+k, r3) = r2
  (+ts, r4) = r3
  (+as, r5) = r4
  (e1, e2) = r5
  %Equal.sym(Wk.Walk<En.Engine, Ob.Obj>, w, Wk.Walk{ns, hs, k, ts, Src.run(s, as)}, e1) : {La.Walk.table(Ob.Obj, En.Engine, _) == La.Walk.table(Ob.Obj, Bd.Book, v) : Hm.Homes<Wk.Seen<Ob.Obj>>}
  %Equal.sym(Wk.Walk<Bd.Book, Ob.Obj>, v, Wk.Walk{ns, hs, k, ts, Src.book(s)}, e2) : {La.Walk.table(Ob.Obj, En.Engine, Wk.Walk{ns, hs, k, ts, Src.run(s, as)}) == La.Walk.table(Ob.Obj, Bd.Book, _) : Hm.Homes<Wk.Seen<Ob.Obj>>}
  {==}

def table.same(+s: Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +ss: List<&2, Nt.Home>) -> {La.Walk.table(Ob.Obj, En.Engine, Src.engine(s, ss)) == La.Walk.table(Ob.Obj, Bd.Book, Src.walk(s, ss)) : Hm.Homes<Wk.Seen<Ob.Obj>>}:
  both.table(Src.engine(s, ss), Src.walk(s, ss), s, walk(s, ds, f, ss))
