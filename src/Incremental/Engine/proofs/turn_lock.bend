# The engine: the walk over a book that does not change
# =====================================================
#
# Two programs come from a walk that keeps nothing: the one of a fresh compile, and the one
# of an engine without the optimizer (Src). An engine that starts with the same fuel makes the
# same steps (walk). So what holds of its walk holds of these too.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/proofs/num_reg.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as En
import ../spec.bend as Sp
import ./moves.bend as Mv
import ./ops.bend as Op
import ./laws.bend as La
# the proofs of the laws that are used here
import ./tab_laws.bend as Ta

# The defs of an engine
# ---------------------
#
# They do not depend on what it was opened with, nor on what it was asked for.

def make.defs(o: Maybe<&2, Bd.Out>, -s: Nt.Side, +k: List<&2, Word(8n)>, +st: En.Engine) -> {En.Engine.defs(Op.Got.state(En.Engine.make(o, s, k, st))) == En.Engine.defs(st) : Nm.Trie<Bk.Def>}:
  match o:
    case Some{_}:
      {==}
    case None{}:
      {==}

def look.defs(o: Maybe<&2, Bd.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: En.Engine) -> {En.Engine.defs(Op.Got.state(En.Engine.look(o, s, k, st))) == En.Engine.defs(st) : Nm.Trie<Bk.Def>}:
  match o:
    case Some{_}:
      {==}
    case None{}:
      make.defs(Bd.Known.made(Nm.Trie.get(Bk.Def, k, En.Engine.defs(st)), En.Engine.known(st), s), s, k, st)

def made.defs(+st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> {En.Engine.defs(Op.Got.state(En.Engine.made(st, s, k))) == En.Engine.defs(st) : Nm.Trie<Bk.Def>}:
  look.defs(En.Entry.out(Nm.Trie.get(En.Entry, k, En.Engine.entries(st)), s), s, k, st)

def last.defs(st: En.Engine, -pl: Bool, -la: En.Last) -> {En.Engine.defs(En.Engine.linked(En.Engine.with(st, la), pl)) == En.Engine.defs(st) : Nm.Trie<Bk.Def>}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _}:
      {==}

def move.defs(m: Mv.Move, +st: En.Engine, +su: En.Engine, e: {En.Engine.defs(st) == En.Engine.defs(su) : Nm.Trie<Bk.Def>}) -> {Mv.Move.defs(m, st) == Mv.Move.defs(m, su) : Nm.Trie<Bk.Def>}:
  match m:
    case Mv.Move.load{_}:
      {==}
    case Mv.Move.edit{+es}:
      Equal.cong(Nm.Trie<Bk.Def>, Nm.Trie<Bk.Def>, t => En.Defs.edit(es, t), En.Engine.defs(st), En.Engine.defs(su), e)

def run.defs(+m: Mv.Move, +st: En.Engine) -> {En.Engine.defs(Mv.Move.run(m, st)) == Mv.Move.defs(m, st) : Nm.Trie<Bk.Def>}:
  {==}

# FACT: two engines with the same operations have the same defs
def defs.same(h: Op.Ops(), +n: Op.Seed, +m: Op.Seed) -> {En.Engine.defs(Op.run(h, n)) == En.Engine.defs(Op.run(h, m)) : Nm.Trie<Bk.Def>}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+mv}, +rest}:
      +a = Op.run(rest, n)
      +b = Op.run(rest, m)
      Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(Mv.Move.run(mv, a)), Mv.Move.defs(mv, a), En.Engine.defs(Mv.Move.run(mv, b)), run.defs(mv, a),
        Equal.trans(Nm.Trie<Bk.Def>, Mv.Move.defs(mv, a), Mv.Move.defs(mv, b), En.Engine.defs(Mv.Move.run(mv, b)), move.defs(mv, a, b, defs.same(rest, n, m)), Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(Mv.Move.run(mv, b)), Mv.Move.defs(mv, b), run.defs(mv, b))))
    case Con{Op.Op.made{+s, +k}, +rest}:
      +a = Op.run(rest, n)
      +b = Op.run(rest, m)
      Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(Op.Got.state(En.Engine.made(a, s, k))), En.Engine.defs(a), En.Engine.defs(Op.Got.state(En.Engine.made(b, s, k))), made.defs(a, s, k),
        Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(a), En.Engine.defs(b), En.Engine.defs(Op.Got.state(En.Engine.made(b, s, k))), defs.same(rest, n, m), Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(Op.Got.state(En.Engine.made(b, s, k))), En.Engine.defs(b), made.defs(b, s, k))))
    case Con{Op.Op.last{+pl, +la}, +rest}:
      +a = Op.run(rest, n)
      +b = Op.run(rest, m)
      Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(En.Engine.linked(En.Engine.with(a, la), pl)), En.Engine.defs(a), En.Engine.defs(En.Engine.linked(En.Engine.with(b, la), pl)), last.defs(a, pl, la),
        Equal.trans(Nm.Trie<Bk.Def>, En.Engine.defs(a), En.Engine.defs(b), En.Engine.defs(En.Engine.linked(En.Engine.with(b, la), pl)), defs.same(rest, n, m), Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(En.Engine.linked(En.Engine.with(b, la), pl)), En.Engine.defs(b), last.defs(b, pl, la))))

# Books that do not change
# ------------------------

type Src is Data:
  # what an engine compiles without the optimizer after the operations h
  Src.bare{n: Op.Seed, h: Op.Ops()}
  # a fresh compile of the book ds
  Src.fresh{f: Nat, rt: Ob.Obj, ds: List<&2, Bk.Def>}

def Src.book(s: Src) -> Bd.Book:
  match s:
    case Src.bare{n, h}:
      La.Bare(Op.run(h, n))
    case Src.fresh{f, _, ds}:
      Op.Fresh.book(f, ds)

# the engine that makes the same steps
def Src.seed(s: Src) -> Op.Seed:
  match s:
    case Src.bare{n, _}:
      Op.Seed{0n, Op.Seed.runtime(n)}
    case Src.fresh{f, rt, _}:
      Op.Seed{f, rt}

def Src.ops(s: Src) -> Op.Ops():
  match s:
    case Src.bare{_, h}:
      h
    case Src.fresh{_, _, ds}:
      [Op.Op.move{Mv.Move.load{ds}}]

# ds is the book of s
def Fits(s: Src, +ds: List<&2, Bk.Def>) -> Data:
  match s:
    case Src.bare{_, +h}:
      Op.Same(ds, h)
    case Src.fresh{_, _, es}:
      {es == ds : List<&2, Bk.Def>}

def agree.refl(ks: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>) -> Sp.Books.agree(ks, ds, ds):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, agree.refl(rest, ds))

def fits.same(s: Src, +ds: List<&2, Bk.Def>, f: Fits(s, ds)) -> Op.Same(ds, Src.ops(s)):
  match s:
    case Src.bare{_, _}:
      f
    case Src.fresh{_, _, +es}:
      %f : Sp.Books.same(_, es)
      agree.refl(Sp.Book.names(es, Sp.Book.names(es, Nil{})), es)

# the engine after it was asked for the homes as
def Src.run(+s: Src, +as: List<&2, Nt.Home>) -> En.Engine:
  Op.run(Op.asks(as, Src.ops(s)), Src.seed(s))

def book.defs(s: Src) -> {En.Engine.defs(Src.run(s, Nil{})) == Bd.Book.defs(Src.book(s)) : Nm.Trie<Bk.Def>}:
  match s:
    case Src.bare{+n, +h}:
      defs.same(h, Op.Seed{0n, Op.Seed.runtime(n)}, n)
    case Src.fresh{_, _, _}:
      {==}

def book.object(s: Src, +ds: List<&2, Bk.Def>, f: Fits(s, ds), +i: Nt.Home) -> {La.Got.obj(Bd.Book, Bd.Book.get(Src.book(s), i)) == La.Object(Op.Seed.fuel(Src.seed(s)), ds, i) : G.Obj()}:
  match s:
    case Src.bare{+n, +h}:
      La.a_plain_object(n, h, ds, f, i)
    case Src.fresh{+u, _, +es}:
      %f : {La.Got.obj(Bd.Book, Bd.Book.get(Op.Fresh.book(u, es), i)) == La.Object(u, _, i) : G.Obj()}
      {==}

# the operations after it was asked have the same book
def asks.same(+as: List<&2, Nt.Home>, +h: Op.Ops(), +ds: List<&2, Bk.Def>, e: Op.Same(ds, h)) -> Op.Same(ds, Op.asks(as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(Op.asks(as, h)), Op.book(h), Op.asks.book(as, h)) : Sp.Books.same(ds, _)
  e

def run.object(+s: Src, +ds: List<&2, Bk.Def>, +f: Fits(s, ds), +as: List<&2, Nt.Home>, +i: Nt.Home) -> {La.Got.obj(En.Engine, En.Engine.get(Src.run(s, as), i)) == La.Object(Op.Seed.fuel(Src.seed(s)), ds, i) : G.Obj()}:
  La.an_object(Src.seed(s), Op.asks(as, Src.ops(s)), ds, asks.same(as, Src.ops(s), ds, fits.same(s, ds, f)), i)

# The same steps
# --------------

# the walk of the engine and that of the book have the same homes
def Both(-w: Bd.Walk<En.Engine>, -v: Bd.Walk<Bd.Book>, +s: Src) -> Data:
  Sigma<&2, &2, List<&2, Bd.Want>, ns => Sigma<&2, &2, Lk.Homes<Bd.Seen>, hs => Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, Nt.Home>, ts => Sigma<&2, &2, List<&2, Nt.Home>, as =>
    K.P2({w == Bd.Walk{ns, hs, k, ts, Src.run(s, as)} : Bd.Walk<En.Engine>}, {v == Bd.Walk{ns, hs, k, ts, Src.book(s)} : Bd.Walk<Bd.Book>})>>>>>

def Got.book(g: Bd.Got<Bd.Book>) -> Bd.Book:
  match g:
    case Bd.Got{_, b}:
      b

def got(g: Bd.Got<En.Engine>, q: Bd.Got<Bd.Book>, +s: Src, +as: List<&2, Nt.Home>, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Lk.Homes<Bd.Seen>, +k: Nat, +ts: List<&2, Nt.Home>,
  +e: {La.Got.obj(En.Engine, g) == La.Got.obj(Bd.Book, q) : G.Obj()}, eg: {Op.Got.state(g) == Src.run(s, as) : En.Engine}, eq: {Got.book(q) == Src.book(s) : Bd.Book}) -> Both(Bd.Walk.got(~En.Engine, g, i, p, ns, hs, k, ts), Bd.Walk.got(~Bd.Book, q, i, p, ns, hs, k, ts), s):
  match g q:
    case Bd.Got{Some{Bd.Out{+o, _, _}}, +st} Bd.Got{Some{Bd.Out{+u, _, _}}, +b}:
      +xs = Bd.Homes.wants(Ob.Obj.homes(o, Nil{}), Some{i}, ns)
      +t = Lk.Homes.set(Bd.Seen, i, Some{Bd.Seen{o, k, p}}, hs)
      (xs, (t, (1n+k, (Con{i, ts}, (as, (Equal.cong(En.Engine, Bd.Walk<En.Engine>, x => Bd.Walk{xs, t, 1n+k, Con{i, ts}, x}, st, Src.run(s, as), eg),
        (%K.some.inj(Ob.Obj, o, u, e) : {Bd.Walk{Bd.Homes.wants(Ob.Obj.homes(_, Nil{}), Some{i}, ns), Lk.Homes.set(Bd.Seen, i, Some{Bd.Seen{_, k, p}}, hs), 1n+k, Con{i, ts}, b} == Bd.Walk{xs, t, 1n+k, Con{i, ts}, Src.book(s)} : Bd.Walk<Bd.Book>};
         Equal.cong(Bd.Book, Bd.Walk<Bd.Book>, x => Bd.Walk{xs, t, 1n+k, Con{i, ts}, x}, b, Src.book(s), eq))))))))
    case Bd.Got{None{}, +st} Bd.Got{None{}, +b}:
      (ns, (hs, (k, (ts, (as, (Equal.cong(En.Engine, Bd.Walk<En.Engine>, x => Bd.Walk{ns, hs, k, ts, x}, st, Src.run(s, as), eg), Equal.cong(Bd.Book, Bd.Walk<Bd.Book>, x => Bd.Walk{ns, hs, k, ts, x}, b, Src.book(s), eq)))))))
    case Bd.Got{None{}, +st} Bd.Got{Some{Bd.Out{+u, +lg, +ks}}, +b}:
      K.none.some(Ob.Obj, Both(Bd.Walk.got(~En.Engine, Bd.Got{None{}, st}, i, p, ns, hs, k, ts), Bd.Walk.got(~Bd.Book, Bd.Got{Some{Bd.Out{u, lg, ks}}, b}, i, p, ns, hs, k, ts), s), u, e)
    case Bd.Got{Some{Bd.Out{+o, +lg, +ks}}, +st} Bd.Got{None{}, +b}:
      K.none.some(Ob.Obj, Both(Bd.Walk.got(~En.Engine, Bd.Got{Some{Bd.Out{o, lg, ks}}, st}, i, p, ns, hs, k, ts), Bd.Walk.got(~Bd.Book, Bd.Got{None{}, b}, i, p, ns, hs, k, ts), s), o, Equal.sym(G.Obj(), Some{o}, None{}, e))

def get.state(i: Nt.Home, +s: Src, +as: List<&2, Nt.Home>) -> {Op.Got.state(En.Engine.get(Src.run(s, as), i)) == Src.run(s, Con{i, as}) : En.Engine}:
  match i:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def get.book(b: Bd.Book, i: Nt.Home) -> {Got.book(Bd.Book.get(b, i)) == b : Bd.Book}:
  match b i:
    case Bd.Book{_, _} Nt.Home.def{_, _}:
      {==}
    case Bd.Book{_, _} Nt.Home.rt{}:
      {==}

def if(has: Bool, +s: Src, +ds: List<&2, Bk.Def>, +f: Fits(s, ds), +as: List<&2, Nt.Home>, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Lk.Homes<Bd.Seen>, +k: Nat, +ts: List<&2, Nt.Home>) ->
  Both(Bd.Walk.if(~En.Engine, ~En.Engine.get, has, i, p, ns, hs, k, ts, Src.run(s, as)), Bd.Walk.if(~Bd.Book, ~Bd.Book.get, has, i, p, ns, hs, k, ts, Src.book(s)), s):
  match has:
    case True{}:
      (ns, (hs, (k, (ts, (as, ({==}, {==}))))))
    case False{}:
      +g = En.Engine.get(Src.run(s, as), i)
      +q = Bd.Book.get(Src.book(s), i)
      got(g, q, s, Con{i, as}, i, p, ns, hs, k, ts, Equal.trans(G.Obj(), La.Got.obj(En.Engine, g), La.Object(Op.Seed.fuel(Src.seed(s)), ds, i), La.Got.obj(Bd.Book, q), run.object(s, ds, f, as, i), Equal.sym(G.Obj(), La.Got.obj(Bd.Book, q), La.Object(Op.Seed.fuel(Src.seed(s)), ds, i), book.object(s, ds, f, i))),
        get.state(i, s, as), get.book(Src.book(s), i))

# Rounds
# ------

# after two walks with the same homes come two again
def then(-w: Bd.Walk<En.Engine>, -v: Bd.Walk<Bd.Book>, +s: Src, -F: Bd.Walk<En.Engine> -> Bd.Walk<En.Engine>, -H: Bd.Walk<Bd.Book> -> Bd.Walk<Bd.Book>, q: Both(w, v, s),
  ih: @+ns: List<&2, Bd.Want> -> @+hs: Lk.Homes<Bd.Seen> -> @+k: Nat -> @+ts: List<&2, Nt.Home> -> @+as: List<&2, Nt.Home> -> Both(F(Bd.Walk{ns, hs, k, ts, Src.run(s, as)}), H(Bd.Walk{ns, hs, k, ts, Src.book(s)}), s)) -> Both(F(w), H(v), s):
  (+ns, r1) = q
  (+hs, r2) = r1
  (+k, r3) = r2
  (+ts, r4) = r3
  (+as, r5) = r4
  (e1, e2) = r5
  %Equal.sym(Bd.Walk<En.Engine>, w, Bd.Walk{ns, hs, k, ts, Src.run(s, as)}, e1) : Both(F(_), H(v), s)
  %Equal.sym(Bd.Walk<Bd.Book>, v, Bd.Walk{ns, hs, k, ts, Src.book(s)}, e2) : Both(F(Bd.Walk{ns, hs, k, ts, Src.run(s, as)}), H(_), s)
  ih(ns, hs, k, ts, as)

def round(js: List<&2, Bd.Want>, +s: Src, +ds: List<&2, Bk.Def>, +f: Fits(s, ds), +ns: List<&2, Bd.Want>, +hs: Lk.Homes<Bd.Seen>, +k: Nat, +ts: List<&2, Nt.Home>, +as: List<&2, Nt.Home>) ->
  Both(Bd.Walk.round(~En.Engine, ~En.Engine.get, js, Bd.Walk{ns, hs, k, ts, Src.run(s, as)}), Bd.Walk.round(~Bd.Book, ~Bd.Book.get, js, Bd.Walk{ns, hs, k, ts, Src.book(s)}), s):
  match js:
    case Nil{}:
      (ns, (hs, (k, (ts, (as, ({==}, {==}))))))
    case Con{Bd.Want{+i, +p}, +rest}:
      +b = Bd.Homes.has(Bd.Seen, i, hs)
      then(Bd.Walk.if(~En.Engine, ~En.Engine.get, b, i, p, ns, hs, k, ts, Src.run(s, as)), Bd.Walk.if(~Bd.Book, ~Bd.Book.get, b, i, p, ns, hs, k, ts, Src.book(s)), s,
        w => Bd.Walk.round(~En.Engine, ~En.Engine.get, rest, w), v => Bd.Walk.round(~Bd.Book, ~Bd.Book.get, rest, v), if(b, s, ds, f, as, i, p, ns, hs, k, ts), xs => t => j => us => bs => round(rest, s, ds, f, xs, t, j, us, bs))

def go(n: Nat, ns: List<&2, Bd.Want>, +s: Src, +ds: List<&2, Bk.Def>, +f: Fits(s, ds), +hs: Lk.Homes<Bd.Seen>, +k: Nat, +ts: List<&2, Nt.Home>, +as: List<&2, Nt.Home>) ->
  Both(Bd.Walk.go(~En.Engine, ~En.Engine.get, n, Bd.Walk{ns, hs, k, ts, Src.run(s, as)}), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, n, Bd.Walk{ns, hs, k, ts, Src.book(s)}), s):
  match n ns:
    case 0n +xs:
      (xs, (hs, (k, (ts, (as, ({==}, {==}))))))
    case 1n+_ Nil{}:
      (Nil{}, (hs, (k, (ts, (as, ({==}, {==}))))))
    case 1n++m Con{+x, +rest}:
      +js = {Con{x, rest} : List<&2, Bd.Want>}
      then(Bd.Walk.round(~En.Engine, ~En.Engine.get, js, Bd.Walk{Nil{}, hs, k, ts, Src.run(s, as)}), Bd.Walk.round(~Bd.Book, ~Bd.Book.get, js, Bd.Walk{Nil{}, hs, k, ts, Src.book(s)}), s,
        w => Bd.Walk.go(~En.Engine, ~En.Engine.get, m, w), v => Bd.Walk.go(~Bd.Book, ~Bd.Book.get, m, v), round(js, s, ds, f, Nil{}, hs, k, ts, as), xs => t => j => us => bs => go(m, xs, s, ds, f, t, j, us, bs))

# the walk over the book of s, from the homes ss on
def Src.walk(+s: Src, +ss: List<&2, Nt.Home>) -> Bd.Walk<Bd.Book>:
  Bd.Program.walk(~Bd.Book, ~Bd.Book.get, Bd.Book.defs(Src.book(s)), ss, Src.book(s))

def Src.engine(+s: Src, +ss: List<&2, Nt.Home>) -> Bd.Walk<En.Engine>:
  La.Engine.walk(Src.seed(s), Src.ops(s), ss)

# FACT: the engine makes the same steps
def walk(+s: Src, +ds: List<&2, Bk.Def>, +f: Fits(s, ds), +ss: List<&2, Nt.Home>) -> Both(Src.engine(s, ss), Src.walk(s, ss), s):
  %book.defs(s) : Both(Src.engine(s, ss), Bd.Program.walk(~Bd.Book, ~Bd.Book.get, _, ss, Src.book(s)), s)
  go(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, En.Engine.defs(Src.run(s, Nil{})), 0n)), Bd.Homes.wants(ss, None{}, Nil{}), s, ds, f, Lk.Homes.none(Bd.Seen), 0n, Nil{}, Nil{})

# so it has the same edits
def both.edits(-w: Bd.Walk<En.Engine>, -v: Bd.Walk<Bd.Book>, +s: Src, q: Both(w, v, s)) -> {La.Walk.edits(En.Engine, w) == La.Walk.edits(Bd.Book, v) : List<&2, Lk.Edit>}:
  (+ns, r1) = q
  (+hs, r2) = r1
  (+k, r3) = r2
  (+ts, r4) = r3
  (+as, r5) = r4
  (e1, e2) = r5
  %Equal.sym(Bd.Walk<En.Engine>, w, Bd.Walk{ns, hs, k, ts, Src.run(s, as)}, e1) : {La.Walk.edits(En.Engine, _) == La.Walk.edits(Bd.Book, v) : List<&2, Lk.Edit>}
  %Equal.sym(Bd.Walk<Bd.Book>, v, Bd.Walk{ns, hs, k, ts, Src.book(s)}, e2) : {La.Walk.edits(En.Engine, Bd.Walk{ns, hs, k, ts, Src.run(s, as)}) == La.Walk.edits(Bd.Book, _) : List<&2, Lk.Edit>}
  {==}

def edits.same(+s: Src, +ds: List<&2, Bk.Def>, +f: Fits(s, ds), +ss: List<&2, Nt.Home>) -> {La.Walk.edits(En.Engine, Src.engine(s, ss)) == La.Walk.edits(Bd.Book, Src.walk(s, ss)) : List<&2, Lk.Edit>}:
  both.edits(Src.engine(s, ss), Src.walk(s, ss), s, walk(s, ds, f, ss))

# and the same table
def both.table(-w: Bd.Walk<En.Engine>, -v: Bd.Walk<Bd.Book>, +s: Src, q: Both(w, v, s)) -> {La.Walk.table(En.Engine, w) == La.Walk.table(Bd.Book, v) : Lk.Homes<Bd.Seen>}:
  (+ns, r1) = q
  (+hs, r2) = r1
  (+k, r3) = r2
  (+ts, r4) = r3
  (+as, r5) = r4
  (e1, e2) = r5
  %Equal.sym(Bd.Walk<En.Engine>, w, Bd.Walk{ns, hs, k, ts, Src.run(s, as)}, e1) : {La.Walk.table(En.Engine, _) == La.Walk.table(Bd.Book, v) : Lk.Homes<Bd.Seen>}
  %Equal.sym(Bd.Walk<Bd.Book>, v, Bd.Walk{ns, hs, k, ts, Src.book(s)}, e2) : {La.Walk.table(En.Engine, Bd.Walk{ns, hs, k, ts, Src.run(s, as)}) == La.Walk.table(Bd.Book, _) : Lk.Homes<Bd.Seen>}
  {==}

def table.same(+s: Src, +ds: List<&2, Bk.Def>, +f: Fits(s, ds), +ss: List<&2, Nt.Home>) -> {La.Walk.table(En.Engine, Src.engine(s, ss)) == La.Walk.table(Bd.Book, Src.walk(s, ss)) : Lk.Homes<Bd.Seen>}:
  both.table(Src.engine(s, ss), Src.walk(s, ss), s, walk(s, ds, f, ss))
