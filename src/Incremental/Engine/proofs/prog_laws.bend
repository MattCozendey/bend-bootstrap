# The engine: the program that its walk finds
# ===========================================
#
# The law the_walked_program of laws.bend. The engine only keeps the objects that the walk asks
# it for. So its state is always the one after some questions more, and it has an object for
# each home that came.
#
# tab_laws.bend is imported since it proves the laws of part D that are used here.

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/shared/proofs/walk_homes.bend as H
import ../../../Targets/shared/proofs/walk_step.bend as S
import ../../../Targets/shared/proofs/walk_go.bend as Go
import ../../../Targets/shared/proofs/walk_ok.bend as O
import ../spec.bend as Sp
import ../core.bend as Co
import ../impl.bend as En
import ./ops.bend as Op
import ./laws.bend as La
import ./tab_laws.bend as Ta
import ./prog_items.bend as I
import ./prog_walk.bend as W
import ../../../Shared/proofs/bools.bend as Boo
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

# What the engine is asked for
# ----------------------------

# the engine st has the object of each item
def Its(qs: List<&2, H.Item<Ob.Obj>>, +st: En.Engine) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, v}, rest}:
      K.P2({En.Engine.object(Nt.Home.def{s, k}, st) == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}, Its(rest, st))

# st is the engine after the operations h, and then it was asked for some homes
def Asked(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +st: En.Engine, +qs: List<&2, H.Item<Ob.Obj>>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => K.P2({st == Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n) : En.Engine}, Its(qs, st))>

def its.keep(qs: List<&2, H.Item<Ob.Obj>>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +s: Nt.Side, +k: List<&2, Word(8n)>, i: Its(qs, Op.run(h, n))) -> Its(qs, Op.run(Con{Op.Op.made{s, k}, h}, n)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+t, +j, +v}, +rest}:
      (a, b) = i
      (La.an_object_stays(n, h, s, k, Nt.Home.def{t, j}, S.Seen.obj(Ob.Obj, v), a), its.keep(rest, n, h, s, k, b))

def got.right(g: Wk.Got<En.Engine, Ob.Obj>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +as: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +p: Maybe<&2, Nt.Home>, +qs: List<&2, H.Item<Ob.Obj>>,
  eo: {La.Got.obj(En.Engine, g) == La.Object(Op.Seed.fuel(Ob.Obj, n), ds, Nt.Home.def{s, k}) : Maybe<&2, Ob.Obj>}, +es: {Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, g) == Op.run(Con{Op.Op.made{s, k}, Op.asks(Ob.Obj, Lk.Linked, as, h)}, n) : En.Engine},
  new: {En.Engine.object(Nt.Home.def{s, k}, Op.run(Con{Op.Op.made{s, k}, Op.asks(Ob.Obj, Lk.Linked, as, h)}, n)) == La.Got.obj(En.Engine, g) : Maybe<&2, Ob.Obj>}, i: Its(qs, Op.run(Con{Op.Op.made{s, k}, Op.asks(Ob.Obj, Lk.Linked, as, h)}, n))) ->
  Go.Right(Ob.Obj, En.Engine, g, Nt.Home.def{s, k}, p, qs, a => La.Object(Op.Seed.fuel(Ob.Obj, n), ds, a), y => q => Asked(n, h, y, q)):
  match g:
    case Wk.Got{Some{Wk.Out{+ob, +lg, +ks}}, +st}:
      (Equal.sym(Maybe<&2, Ob.Obj>, Some{ob}, La.Object(Op.Seed.fuel(Ob.Obj, n), ds, Nt.Home.def{s, k}), eo), (Con{Nt.Home.def{s, k}, as}, (es,
        (%Equal.sym(En.Engine, st, Op.run(Con{Op.Op.made{s, k}, Op.asks(Ob.Obj, Lk.Linked, as, h)}, n), es) : Its(Con{H.Item{s, k, Wk.Seen{ob, List.length(&2, H.Item<Ob.Obj>, qs), p}}, qs}, _); (new, i)))))
    case Wk.Got{None{}, +st}:
      (Equal.sym(Maybe<&2, Ob.Obj>, None{}, La.Object(Op.Seed.fuel(Ob.Obj, n), ds, Nt.Home.def{s, k}), eo), (Con{Nt.Home.def{s, k}, as}, (es,
        (%Equal.sym(En.Engine, st, Op.run(Con{Op.Op.made{s, k}, Op.asks(Ob.Obj, Lk.Linked, as, h)}, n), es) : Its(qs, _); i))))

def asks.same(-TO: Data, -L: Data, +as: List<&2, Nt.Home>, +h: Op.Ops(TO, L), +ds: List<&2, Bk.Def>, same: Op.Same(TO, L, ds, h)) -> Op.Same(TO, L, ds, Op.asks(TO, L, as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(TO, L, Op.asks(TO, L, as, h)), Op.book(TO, L, h), Op.asks.book(TO, L, as, h)) :
    Sp.Books.agree(Sp.Book.names(ds, Sp.Book.names(_, [])), ds, _)
  same

# Homes with an object
# --------------------

def known.if(m: Maybe<&2, Bk.Def>, -kn: Bd.Known, -s: Nt.Side, -b: Bd.Book, -o: Ob.Obj, e: {La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(m, kn, s), b}) == Some{o} : Maybe<&2, Ob.Obj>}) -> Boo.True(Maybe.is_some(&2, Bk.Def, m)):
  match m:
    case None{}:
      Empty.absurd(Boo.True(Maybe.is_some(&2, Bk.Def, None{})), {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, Ob.Obj> -> Type}(_); Unit{}) : Empty})
    case Some{value}:
      {==}

def known.of(+f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, -o: Ob.Obj, e: {La.Object(f, ds, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> Boo.True(Bp.Home.is_known(h, Bd.Defs.of(ds))):
  match h:
    case Nt.Home.def{+s, +k}:
      known.if(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(f, ds), s, Op.Fresh.book(f, ds), o, e)
    case Nt.Home.rt{}:
      W.no.obj(Ob.Obj, Boo.True(Bp.Home.is_known(Nt.Home.rt{}, Bd.Defs.of(ds))), o, e)

def engine.known(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, same: Op.Same(Ob.Obj, Lk.Linked, ds, h), i: Nt.Home, k: Boo.True(Bp.Home.is_known(i, Bd.Defs.of(ds)))) -> Boo.True(Bp.Home.is_known(i, En.Engine.defs(Op.run(h, n)))):
  match i:
    case Nt.Home.def{s, k1}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k1, En.Engine.defs(Op.run(h, n))), Nm.Trie.get(Bk.Def, k1, Bd.Defs.of(ds)), La.the_defs(n, h, ds, same, k1)) :
        {Maybe.is_some(&2, Bk.Def, _) == True{} : Bool}
      k
    case Nt.Home.rt{}:
      k

# Objects of the program
# ----------------------

def its.if(hit: Bool, +i: Nt.Home, +h: Nt.Home, +u: Wk.Seen<Ob.Obj>, +v: Wk.Seen<Ob.Obj>, -m: Maybe<&2, Wk.Seen<Ob.Obj>>, +st: En.Engine, eh: {Nt.Home.is_eq(i, h) == hit : Bool}, a: {En.Engine.object(i, st) == Some{S.Seen.obj(Ob.Obj, u)} : Maybe<&2, Ob.Obj>},
  e: {H.Items.find.if(Ob.Obj, hit, u, x => m) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>}, next: {m == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>} -> {En.Engine.object(h, st) == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}) -> {En.Engine.object(h, st) == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}:
  match hit:
    case True{}:
      %Same.home.eq(i, h, eh) : {En.Engine.object(_, st) == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}
      %W.seen.inj(Ob.Obj, u, v, e) : {En.Engine.object(i, st) == Some{S.Seen.obj(Ob.Obj, _)} : Maybe<&2, Ob.Obj>}
      a
    case False{}:
      next(e)

def its.at(qs: List<&2, H.Item<Ob.Obj>>, +h: Nt.Home, +v: Wk.Seen<Ob.Obj>, +st: En.Engine, i: Its(qs, st), e: {H.Items.find(Ob.Obj, qs, h) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> {En.Engine.object(h, st) == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}:
  match qs:
    case Nil{}:
      S.none.some(Ob.Obj, {En.Engine.object(h, st) == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}, v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, b) = i
      its.if(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Nt.Home.def{s, k}, h, u, v, H.Items.find(Ob.Obj, rest, h), st, {==}, a, e, x => its.at(rest, h, v, st, b, x))

def had.one(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, +o: Ob.Obj, +qs: List<&2, H.Item<Ob.Obj>>, +st: En.Engine, i: Its(qs, st), em: {H.Items.find(Ob.Obj, qs, h) == m : Maybe<&2, Wk.Seen<Ob.Obj>>}, eo: {Wk.Seen.obj(Ob.Obj, m) == Some{o} : Maybe<&2, Ob.Obj>}) -> {En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>}:
  match m:
    case Some{+v}:
      %W.obj.inj(Ob.Obj, S.Seen.obj(Ob.Obj, v), o, Equal.trans(Maybe<&2, Ob.Obj>, Some{S.Seen.obj(Ob.Obj, v)}, Wk.Seen.obj(Ob.Obj, Some{v}), Some{o}, I.obj.some(v), eo)) : {En.Engine.object(h, st) == Some{_} : Maybe<&2, Ob.Obj>}
      its.at(qs, h, v, st, i, em)
    case None{}:
      W.no.obj(Ob.Obj, {En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>}, o, eo)

def had.all(gs: G.Reg(Ob.Obj), +qs: List<&2, H.Item<Ob.Obj>>, +st: En.Engine, +i: Its(qs, st), x: I.Gets(gs, I.Reg(qs))) -> La.Had(gs, st):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      (a, b) = x
      (had.one(H.Items.find(Ob.Obj, qs, h), h, o, qs, st, i, {==}, Equal.trans(Maybe<&2, Ob.Obj>, Wk.Seen.obj(Ob.Obj, H.Items.find(Ob.Obj, qs, h)), G.Get(Ob.Obj, I.Reg(qs), h), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, I.Reg(qs), h), Wk.Seen.obj(Ob.Obj, H.Items.find(Ob.Obj, qs, h)), I.get(qs, h)), a)),
        had.all(rest, qs, st, i, b))

# The law
# -------

# FACT: the engine gives the object of each home, and what it keeps of it stays
def get.right(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +st: En.Engine, g: Nt.Home, +p: Maybe<&2, Nt.Home>, +qs: List<&2, H.Item<Ob.Obj>>, i: Asked(n, h, st, qs)) ->
  Go.Right(Ob.Obj, En.Engine, En.Engine.get(st, g), g, p, qs, a => La.Object(Op.Seed.fuel(Ob.Obj, n), ds, a), y => q => Asked(n, h, y, q)):
  match g:
    case Nt.Home.def{+s, +k}:
      (+as, (e, a)) = i
      +e0 = {e : {st == Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n) : En.Engine}}
      +h1 = Op.asks(Ob.Obj, Lk.Linked, as, h)
      %Equal.sym(En.Engine, st, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), e0) :
        Go.Right(Ob.Obj, En.Engine, En.Engine.get(_, Nt.Home.def{s, k}), Nt.Home.def{s, k}, p, qs, a => La.Object(Op.Seed.fuel(Ob.Obj, n), ds, a), y => q => Asked(n, h, y, q))
      got.right(En.Engine.get(Op.run(h1, n), Nt.Home.def{s, k}), n, h, ds, as, s, k, p, qs, La.an_object(n, h1, ds, asks.same(Ob.Obj, Lk.Linked, as, h, ds, same), Nt.Home.def{s, k}), {==}, La.an_object_is_kept(n, h1, s, k),
        its.keep(qs, n, h1, s, k, (%e0 : Its(qs, _); a)))
    case Nt.Home.rt{}:
      ({==}, i)

# an engine after some operations, and a book that is the same as its book
def Case(-R: Data, -TO: Data, -L: Data) -> Data:
  Sigma<&2, &2, Op.Seed<R>, n => Sigma<&2, &2, Op.Ops(TO, L), h => Sigma<&2, &2, List<&2, Bk.Def>, ds => Op.Same(TO, L, ds, h)>>>

def Case.seed(-R: Data, -TO: Data, -L: Data, x: Case(R, TO, L)) -> Op.Seed<R>:
  (n, _) = x
  n

def Case.ops(-R: Data, -TO: Data, -L: Data, x: Case(R, TO, L)) -> Op.Ops(TO, L):
  (_, (h, _)) = x
  h

def Case.book(-R: Data, -TO: Data, -L: Data, x: Case(R, TO, L)) -> List<&2, Bk.Def>:
  (_, (_, (ds, _))) = x
  ds

def Case.same(-R: Data, -TO: Data, -L: Data, x: Case(R, TO, L)) -> Op.Same(TO, L, Case.book(R, TO, L, x), Case.ops(R, TO, L, x)):
  match x:
    case Tuple{fst, snd}:
      match snd:
        case Tuple{fst1, snd1}:
          match snd1:
            case Tuple{fst2, snd}:
              snd

def asked.of(w: Wk.Walk<En.Engine, Ob.Obj>, -n: Op.Seed<Ob.Obj>, -h: Op.Ops(Ob.Obj, Lk.Linked), -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -qs: List<&2, H.Item<Ob.Obj>>, x: O.Ended(Ob.Obj, Bui.Obj.homes, En.Engine, w, ss, obj, y => q => Asked(n, h, y, q), qs)) -> Asked(n, h, La.Walk.state(Ob.Obj, En.Engine, w), qs):
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      (_, (_, (_, (a, _)))) = x
      a

def walked.with(+w: Wk.Walk<En.Engine, Ob.Obj>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, +qs: List<&2, H.Item<Ob.Obj>>, a: Asked(n, h, La.Walk.state(Ob.Obj, En.Engine, w), qs),
  f: K.P2(Tu.Fair(Ob.Obj, La.Walk.edits(En.Engine, w), Nil{}), K.P2({G.Reg.edits(Ob.Obj, La.Walk.edits(En.Engine, w), Nil{}) == I.Reg(qs) : G.Reg(Ob.Obj)}, La.Program(I.Reg(qs), La.Walk.table(Ob.Obj, En.Engine, w), ss, Op.Seed.fuel(Ob.Obj, n), ds)))) ->
  Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, h, ds, ss)>:
  (+as, (e, i)) = a
  (fr, (eg, pr)) = f
  +e0 = {e : {La.Walk.state(Ob.Obj, En.Engine, w) == Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n) : En.Engine}}
  +g0 = {eg : {G.Reg.edits(Ob.Obj, La.Walk.edits(En.Engine, w), Nil{}) == I.Reg(qs) : G.Reg(Ob.Obj)}}
  (as, (e0, (fr, ((%Equal.sym(G.Reg(Ob.Obj), G.Reg.edits(Ob.Obj, La.Walk.edits(En.Engine, w), Nil{}), I.Reg(qs), g0) : La.Program(_, La.Walk.table(Ob.Obj, En.Engine, w), ss, Op.Seed.fuel(Ob.Obj, n), ds); pr),
    (%Equal.sym(G.Reg(Ob.Obj), G.Reg.edits(Ob.Obj, La.Walk.edits(En.Engine, w), Nil{}), I.Reg(qs), g0) : La.Had(_, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n)); had.all(I.Reg(qs), qs, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), (%e0 : Its(qs, _); i), I.gets(qs)))))))

def walked.of(+w: Wk.Walk<En.Engine, Ob.Obj>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, x: O.Walked(Ob.Obj, Bui.Obj.homes, En.Engine, w, ss, g => La.Object(Op.Seed.fuel(Ob.Obj, n), ds, g), y => q => Asked(n, h, y, q))) ->
  Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, h, ds, ss)>:
  (+qs, e) = x
  +e0 = {e : O.Ended(Ob.Obj, Bui.Obj.homes, En.Engine, w, ss, g => La.Object(Op.Seed.fuel(Ob.Obj, n), ds, g), y => q => Asked(n, h, y, q), qs)}
  walked.with(w, n, h, ds, ss, qs, asked.of(w, n, h, ss, g => La.Object(Op.Seed.fuel(Ob.Obj, n), ds, g), qs, e0), W.found(En.Engine, w, ss, Op.Seed.fuel(Ob.Obj, n), ds, y => q => Asked(n, h, y, q), qs, e0))

# FACT: what the walk of the engine gives (walk_ok.bend)
def walk.of(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +ss: List<&2, Nt.Home>) -> O.Walked(Ob.Obj, Bui.Obj.homes, En.Engine, La.Engine.walk(n, h, ss), ss, g => La.Object(Op.Seed.fuel(Ob.Obj, n), ds, g), y => q => Asked(n, h, y, q)):
  O.walk.ok(~Ob.Obj, ~Bui.Obj.homes, ~Case(Ob.Obj, Ob.Obj, Lk.Linked), ~En.Engine, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), ~(x => st => q => Asked(Case.seed(Ob.Obj, Ob.Obj, Lk.Linked, x), Case.ops(Ob.Obj, Ob.Obj, Lk.Linked, x), st, q)), ~(x => g => La.Object(Op.Seed.fuel(Ob.Obj, Case.seed(Ob.Obj, Ob.Obj, Lk.Linked, x)), Case.book(Ob.Obj, Ob.Obj, Lk.Linked, x), g)), ~(x => En.Engine.defs(Op.run(Case.ops(Ob.Obj, Ob.Obj, Lk.Linked, x), Case.seed(Ob.Obj, Ob.Obj, Lk.Linked, x)))),
    ~(+x => +st => +g => +p => +qs => i => get.right(Case.seed(Ob.Obj, Ob.Obj, Lk.Linked, x), Case.ops(Ob.Obj, Ob.Obj, Lk.Linked, x), Case.book(Ob.Obj, Ob.Obj, Lk.Linked, x), Case.same(Ob.Obj, Ob.Obj, Lk.Linked, x), st, g, p, qs, i)),
    ~(+x => +g => S.known.or(Ob.Obj, La.Object(Op.Seed.fuel(Ob.Obj, Case.seed(Ob.Obj, Ob.Obj, Lk.Linked, x)), Case.book(Ob.Obj, Ob.Obj, Lk.Linked, x), g), Bp.Home.is_known(g, En.Engine.defs(Op.run(Case.ops(Ob.Obj, Ob.Obj, Lk.Linked, x), Case.seed(Ob.Obj, Ob.Obj, Lk.Linked, x)))),
      +o => e => engine.known(Case.seed(Ob.Obj, Ob.Obj, Lk.Linked, x), Case.ops(Ob.Obj, Ob.Obj, Lk.Linked, x), Case.book(Ob.Obj, Ob.Obj, Lk.Linked, x), Case.same(Ob.Obj, Ob.Obj, Lk.Linked, x), g, known.of(Op.Seed.fuel(Ob.Obj, Case.seed(Ob.Obj, Ob.Obj, Lk.Linked, x)), Case.book(Ob.Obj, Ob.Obj, Lk.Linked, x), g, o, e)))),
    (n, (h, (ds, same))), ss, Op.run(h, n), (Nil{}, ({==}, Unit{})))

def La.the_walked_program(n, h, ds, same, ss):
  walked.of(La.Engine.walk(n, h, ss), n, h, ds, ss, walk.of(n, h, ds, same, ss))
