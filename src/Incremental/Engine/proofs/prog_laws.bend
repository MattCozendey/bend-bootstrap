# The engine: the program that its walk finds
# ===========================================
#
# The law the_walked_program of laws.bend. The engine only keeps the objects that the walk asks
# it for. So its state is always the one after some questions more, and it has an object for
# each home that came.
#
# tab_laws.bend is imported since it proves the laws of part D that are used here.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Wasm/Build/proofs/walk_homes.bend as H
import ../../../Compiler/Wasm/Build/proofs/walk_step.bend as S
import ../../../Compiler/Wasm/Build/proofs/walk_go.bend as Go
import ../../../Compiler/Wasm/Build/proofs/walk_ok.bend as O
import ../spec.bend as Sp
import ../impl.bend as En
import ./ops.bend as Op
import ./laws.bend as La
import ./tab_laws.bend as Ta
import ./prog_items.bend as I
import ./prog_walk.bend as W
import ../../../Shared/proofs/bools.bend as Boo
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# What the engine is asked for
# ----------------------------

# the engine st has the object of each item
def Its(qs: List<&2, H.Item>, +st: En.Engine) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, v}, rest}:
      K.P2({En.Engine.object(Nt.Home.def{s, k}, st) == Some{S.Seen.obj(v)} : G.Obj()}, Its(rest, st))

# st is the engine after the operations h, and then it was asked for some homes
def Asked(+n: Op.Seed, +h: Op.Ops(), +st: En.Engine, +qs: List<&2, H.Item>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => K.P2({st == Op.run(Op.asks(as, h), n) : En.Engine}, Its(qs, st))>

def its.keep(qs: List<&2, H.Item>, +n: Op.Seed, +h: Op.Ops(), +s: Nt.Side, +k: List<&2, Word(8n)>, i: Its(qs, Op.run(h, n))) -> Its(qs, Op.run(Con{Op.Op.made{s, k}, h}, n)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+t, +j, +v}, +rest}:
      (a, b) = i
      (La.an_object_stays(n, h, s, k, Nt.Home.def{t, j}, S.Seen.obj(v), a), its.keep(rest, n, h, s, k, b))

def got.right(g: Bui.Got<En.Engine>, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +as: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +p: Maybe<&2, Nt.Home>, +qs: List<&2, H.Item>,
  eo: {La.Got.obj(En.Engine, g) == La.Object(Op.Seed.fuel(n), ds, Nt.Home.def{s, k}) : G.Obj()}, +es: {Op.Got.state(g) == Op.run(Con{Op.Op.made{s, k}, Op.asks(as, h)}, n) : En.Engine},
  new: {En.Engine.object(Nt.Home.def{s, k}, Op.run(Con{Op.Op.made{s, k}, Op.asks(as, h)}, n)) == La.Got.obj(En.Engine, g) : G.Obj()}, i: Its(qs, Op.run(Con{Op.Op.made{s, k}, Op.asks(as, h)}, n))) ->
  Go.Right(En.Engine, g, Nt.Home.def{s, k}, p, qs, a => La.Object(Op.Seed.fuel(n), ds, a), y => q => Asked(n, h, y, q)):
  match g:
    case Bui.Got{Some{Bui.Out{+ob, _, _}}, +st}:
      (Equal.sym(G.Obj(), Some{ob}, La.Object(Op.Seed.fuel(n), ds, Nt.Home.def{s, k}), eo), (Con{Nt.Home.def{s, k}, as}, (es,
        (%Equal.sym(En.Engine, st, Op.run(Con{Op.Op.made{s, k}, Op.asks(as, h)}, n), es) : Its(Con{H.Item{s, k, Bui.Seen{ob, List.length(&2, H.Item, qs), p}}, qs}, _); (new, i)))))
    case Bui.Got{None{}, +st}:
      (Equal.sym(G.Obj(), None{}, La.Object(Op.Seed.fuel(n), ds, Nt.Home.def{s, k}), eo), (Con{Nt.Home.def{s, k}, as}, (es,
        (%Equal.sym(En.Engine, st, Op.run(Con{Op.Op.made{s, k}, Op.asks(as, h)}, n), es) : Its(qs, _); i))))

def asks.same(+as: List<&2, Nt.Home>, +h: Op.Ops(), +ds: List<&2, Bk.Def>, same: Op.Same(ds, h)) -> Op.Same(ds, Op.asks(as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(Op.asks(as, h)), Op.book(h), Op.asks.book(as, h)) :
    Sp.Books.agree(Sp.Book.names(ds, Sp.Book.names(_, [])), ds, _)
  same

def known.of(+f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, -o: Ob.Obj, e: {La.Object(f, ds, h) == Some{o} : G.Obj()}) -> Boo.True(Bp.Home.is_known(h, Bd.Defs.of(ds))):
  match h:
    case Nt.Home.def{+s, +k}:
      By.maybe(Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), m => @e2: {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(m, Op.Fresh(f, ds), s), Op.Fresh.book(f, ds)}) == Some{o} : G.Obj()} -> Boo.True(Maybe.is_some(&2, Bk.Def, m)), e2 => Empty.absurd(Boo.True(Maybe.is_some(&2, Bk.Def, None{})), {(%e2 : {\{None: Unit; \{Some: f0 => Empty; \{}}} : G.Obj() -> Type}(_); Unit{}) : Empty}), _ => e2 => {==})(e)
    case Nt.Home.rt{}:
      W.no.obj(Boo.True(Bp.Home.is_known(h, Bd.Defs.of(ds))), o, e)

def engine.known(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, same: Op.Same(ds, h), i: Nt.Home, k: Boo.True(Bp.Home.is_known(i, Bd.Defs.of(ds)))) -> Boo.True(Bp.Home.is_known(i, En.Engine.defs(Op.run(h, n)))):
  match i:
    case Nt.Home.def{_, k1}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k1, En.Engine.defs(Op.run(h, n))), Nm.Trie.get(Bk.Def, k1, Bd.Defs.of(ds)), La.the_defs(n, h, ds, same, k1)) :
        {Maybe.is_some(&2, Bk.Def, _) == True{} : Bool}
      k
    case Nt.Home.rt{}:
      k

def its.at(qs: List<&2, H.Item>, +h: Nt.Home, +v: Bui.Seen, +st: En.Engine, i: Its(qs, st), e: {H.Items.find(qs, h) == Some{v} : Maybe<&2, Bui.Seen>}) -> {En.Engine.object(h, st) == Some{S.Seen.obj(v)} : G.Obj()}:
  match qs:
    case Nil{}:
      S.none.some({En.Engine.object(h, st) == Some{S.Seen.obj(v)} : G.Obj()}, v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, b) = i
      By.bool.of(Nt.Home.is_eq(Nt.Home.def{s, k}, h), hit => @e2: {H.Items.find.if(hit, u, x => H.Items.find(rest, h)) == Some{v} : Maybe<&2, Bui.Seen>} -> {En.Engine.object(h, st) == Some{S.Seen.obj(v)} : G.Obj()}, eh => e2 => (%H.home.eq(Nt.Home.def{s, k}, h, eh) : {En.Engine.object(_, st) == Some{S.Seen.obj(v)} : G.Obj()}; %W.seen.inj(u, v, e2) : {En.Engine.object(Nt.Home.def{s, k}, st) == Some{S.Seen.obj(_)} : G.Obj()}; a), eh => e2 => its.at(rest, h, v, st, b, e2))(e)

def had.all(gs: G.Reg(), +qs: List<&2, H.Item>, +st: En.Engine, +i: Its(qs, st), x: I.Gets(gs, I.Reg(qs))) -> La.Had(gs, st):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+h, +o}, +rest}:
      (a, b) = x
      (By.maybe.of(Bui.Seen, H.Items.find(qs, h), m => @eo: {Bui.Seen.obj(m) == Some{o} : G.Obj()} -> {En.Engine.object(h, st) == Some{o} : G.Obj()}, em => eo => W.no.obj({En.Engine.object(h, st) == Some{o} : G.Obj()}, o, eo), +v => em => eo => (%W.obj.inj(S.Seen.obj(v), o, Equal.trans(G.Obj(), Some{S.Seen.obj(v)}, Bui.Seen.obj(Some{v}), Some{o}, I.obj.some(v), eo)) : {En.Engine.object(h, st) == Some{_} : G.Obj()}; its.at(qs, h, v, st, i, em)))(Equal.trans(G.Obj(), Bui.Seen.obj(H.Items.find(qs, h)), G.Get(I.Reg(qs), h), Some{o}, Equal.sym(G.Obj(), G.Get(I.Reg(qs), h), Bui.Seen.obj(H.Items.find(qs, h)), I.get(qs, h)), a)),
        had.all(rest, qs, st, i, b))

# The law
# -------

# FACT: the engine gives the object of each home, and what it keeps of it stays
def get.right(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, same: Op.Same(ds, h), +st: En.Engine, +g: Nt.Home, +p: Maybe<&2, Nt.Home>, +qs: List<&2, H.Item>, i: Asked(n, h, st, qs)) ->
  Go.Right(En.Engine, En.Engine.get(st, g), g, p, qs, a => La.Object(Op.Seed.fuel(n), ds, a), y => q => Asked(n, h, y, q)):
  match g:
    case Nt.Home.def{+s, +k}:
      (+as, (e, a)) = i
      +e0 = {e : {st == Op.run(Op.asks(as, h), n) : En.Engine}}
      +h1 = Op.asks(as, h)
      %Equal.sym(En.Engine, st, Op.run(Op.asks(as, h), n), e0) :
        Go.Right(En.Engine, En.Engine.get(_, g), g, p, qs, a => La.Object(Op.Seed.fuel(n), ds, a), y => q => Asked(n, h, y, q))
      got.right(En.Engine.get(Op.run(h1, n), g), n, h, ds, as, s, k, p, qs, La.an_object(n, h1, ds, asks.same(as, h, ds, same), g), {==}, La.an_object_is_kept(n, h1, s, k),
        its.keep(qs, n, h1, s, k, (%e0 : Its(qs, _); a)))
    case Nt.Home.rt{}:
      ({==}, i)

# an engine after some operations, and a book that is the same as its book
def Case() -> Data:
  Sigma<&2, &2, Op.Seed, n => Sigma<&2, &2, Op.Ops(), h => Sigma<&2, &2, List<&2, Bk.Def>, ds => Op.Same(ds, h)>>>

def Case.seed(x: Case()) -> Op.Seed:
  (n, _) = x
  n

def Case.ops(x: Case()) -> Op.Ops():
  (_, (h, _)) = x
  h

def Case.book(x: Case()) -> List<&2, Bk.Def>:
  (_, (_, (ds, _))) = x
  ds

def Case.same(x: Case()) -> Op.Same(Case.book(x), Case.ops(x)):
  match x:
    case Tuple{_, snd}:
      match snd:
        case Tuple{_, snd1}:
          match snd1:
            case Tuple{_, snd}:
              snd

def walked.of(+w: Bui.Walk<En.Engine>, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, x: O.Walked(En.Engine, w, ss, g => La.Object(Op.Seed.fuel(n), ds, g), y => q => Asked(n, h, y, q))) ->
  Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, h, ds, ss)>:
  (+qs, e) = x
  +e0 = {e : O.Ended(En.Engine, w, ss, g => La.Object(Op.Seed.fuel(n), ds, g), y => q => Asked(n, h, y, q), qs)}
  {\{Tuple: +as2 => \{Tuple: e2 => i => \{Tuple: fr => \{Tuple: eg => pr => (+e02 = {e2 : {La.Walk.state(En.Engine, w) == Op.run(Op.asks(as2, h), n) : En.Engine}}; +g0 = {eg : {G.Reg.edits(La.Walk.edits(En.Engine, w), Nil{}) == I.Reg(qs) : G.Reg()}}; (as2, (e02, (fr, ((%Equal.sym(G.Reg(), G.Reg.edits(La.Walk.edits(En.Engine, w), Nil{}), I.Reg(qs), g0) : La.Program(_, La.Walk.table(En.Engine, w), ss, Op.Seed.fuel(n), ds); pr), (%Equal.sym(G.Reg(), G.Reg.edits(La.Walk.edits(En.Engine, w), Nil{}), I.Reg(qs), g0) : La.Had(_, Op.run(Op.asks(as2, h), n)); had.all(I.Reg(qs), qs, Op.run(Op.asks(as2, h), n), (%e02 : Its(qs, _); i), I.gets(qs)))))))); \{}}; \{}}; \{}}; \{}} : @a2: Asked(n, h, La.Walk.state(En.Engine, w), qs) -> @f2: K.P2(E.Fair(La.Walk.edits(En.Engine, w), Nil{}), K.P2({G.Reg.edits(La.Walk.edits(En.Engine, w), Nil{}) == I.Reg(qs) : G.Reg()}, La.Program(I.Reg(qs), La.Walk.table(En.Engine, w), ss, Op.Seed.fuel(n), ds))) -> Sigma<&2, &2, List<&2, Nt.Home>, as3 => La.Walked(w, as3, n, h, ds, ss)>}({\{Bui.Walk: _ => _ => _ => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}}; \{}}; \{}}; \{}} : @w2: Bui.Walk<En.Engine> -> @x2: O.Ended(En.Engine, w2, ss, g => La.Object(Op.Seed.fuel(n), ds, g), y2 => q2 => Asked(n, h, y2, q2), qs) -> Asked(n, h, La.Walk.state(En.Engine, w2), qs)}(w, e0), W.found(En.Engine, w, ss, Op.Seed.fuel(n), ds, y => q => Asked(n, h, y, q), qs, e0))

# FACT: what the walk of the engine gives (walk_ok.bend)
def walk.of(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, h), +ss: List<&2, Nt.Home>) -> O.Walked(En.Engine, La.Engine.walk(n, h, ss), ss, g => La.Object(Op.Seed.fuel(n), ds, g), y => q => Asked(n, h, y, q)):
  O.walk.ok(~Case(), ~En.Engine, ~En.Engine.get, ~(x => st => q => Asked(Case.seed(x), Case.ops(x), st, q)), ~(x => g => La.Object(Op.Seed.fuel(Case.seed(x)), Case.book(x), g)), ~(x => En.Engine.defs(Op.run(Case.ops(x), Case.seed(x)))),
    ~(+x => +st => +g => +p => +qs => i => get.right(Case.seed(x), Case.ops(x), Case.book(x), Case.same(x), st, g, p, qs, i)),
    ~(+x => +g => S.known.or(La.Object(Op.Seed.fuel(Case.seed(x)), Case.book(x), g), Bp.Home.is_known(g, En.Engine.defs(Op.run(Case.ops(x), Case.seed(x)))),
      +o => e => engine.known(Case.seed(x), Case.ops(x), Case.book(x), Case.same(x), g, known.of(Op.Seed.fuel(Case.seed(x)), Case.book(x), g, o, e)))),
    (n, (h, (ds, same))), ss, Op.run(h, n), (Nil{}, ({==}, Unit{})))

def La.the_walked_program(n, h, ds, same, ss):
  walked.of(La.Engine.walk(n, h, ss), n, h, ds, ss, walk.of(n, h, ds, same, ss))
