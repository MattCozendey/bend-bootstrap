# The engine: what a compile asks the optimizer for
# =================================================
#
# A compile only adds objects (compile.after). It puts each side that it makes into a list, and
# a side that the engine has already is not made (in that list there is no such side: the proof
# is in Session/Server, where the law is).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_reg.bend as G
import ../../../Targets/Wasm/Link/proofs/num_order.bend as O
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../core.bend as Co
import ./sets.bend as St
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./again.bend as Ag
import ./tab_history.bend as Hi
import ./group.bend as Gr
import ./group_move.bend as Gm
import ./session.bend as Se
import ./law_compile.bend as Lc
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk

# Sides that are there
# --------------------

# the engine st has an object for the side s of the def k
def Present(+st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Ob.Obj, o => {En.Engine.object(Nt.Home.def{s, k}, st) == Some{o} : G.Obj()}>

def present.made(+as: List<&2, Nt.Home>, +h: Op.Ops(), +n: Op.Seed, +r: Nt.Side, +j: List<&2, Word(8n)>, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(Op.run(Op.asks(as, h), n), s, k)) -> Present(Op.run(Op.asks(Con{Nt.Home.def{r, j}, as}, h), n), s, k):
  (+o, e) = p
  (o, La.an_object_stays(n, Op.asks(as, h), r, j, Nt.Home.def{s, k}, o, e))

# requests for objects keep it
def present.asks(as: List<&2, Nt.Home>, +h: Op.Ops(), +n: Op.Seed, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(Op.run(h, n), s, k)) -> Present(Op.run(Op.asks(as, h), n), s, k):
  match as:
    case Nil{}:
      p
    case Con{Nt.Home.rt{}, +rest}:
      present.asks(rest, h, n, s, k, p)
    case Con{Nt.Home.def{+r, +j}, +rest}:
      present.made(rest, h, n, r, j, s, k, present.asks(rest, h, n, s, k, p))

def map.some(x: Maybe<&2, Wk.Out<Ob.Obj>>, -y: Maybe<&2, Wk.Out<Ob.Obj>>, +ob: Ob.Obj, ex: {y == x : Maybe<&2, Wk.Out<Ob.Obj>>}, e: {Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, o => Wk.Out.obj(Ob.Obj, o), x) == Some{ob} : G.Obj()}) -> Sigma<&2, &2, Wk.Out<Ob.Obj>, o => {y == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}>:
  match x:
    case Some{+o}:
      (o, ex)
    case None{}:
      K.none.some(Ob.Obj, Sigma<&2, &2, Wk.Out<Ob.Obj>, o => {y == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}>, ob, e)

def move.with(+h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +ks: List<&2, List<&2, Word(8n)>>, +cl: Gr.Closed(ks, ks, En.Engine.defs(Op.run(h, n))), +u: Gm.Stay(ks, En.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))), +sq: {Ag.Same(m, Op.run(h, n)) == True{} : Bool}, +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +ob: Ob.Obj,
  +e: {En.Engine.object(Nt.Home.def{s, k}, Op.run(h, n)) == Some{ob} : G.Obj()}, q: Sigma<&2, &2, Wk.Out<Ob.Obj>, o => {En.Entry.out(Ag.Entry.at(Op.run(h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}>) -> Present(Mv.Move.run(m, Op.run(h, n)), s, k):
  (+o, +eo) = q
  (ob, (%Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k), Ag.Entry.at(Op.run(h, n), k), Gm.entry.stays(h, n, m, ks, cl, u, sq, k, i, s, o, eo)) : {Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, x => Wk.Out.obj(Ob.Obj, x), En.Entry.out(_, s)) == Some{ob} : G.Obj()}; e))

# FACT: and so does a move that leaves its group as it is, and what our solver says
def present.move(+h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +ks: List<&2, List<&2, Word(8n)>>, +cl: Gr.Closed(ks, ks, En.Engine.defs(Op.run(h, n))), +u: Gm.Stay(ks, En.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))), +sq: {Ag.Same(m, Op.run(h, n)) == True{} : Bool}, +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, p: Present(Op.run(h, n), s, k)) ->
  Present(Mv.Move.run(m, Op.run(h, n)), s, k):
  (+ob, +e) = p
  move.with(h, n, m, ks, cl, u, sq, k, i, s, ob, e, map.some(En.Entry.out(Ag.Entry.at(Op.run(h, n), k), s), En.Entry.out(Ag.Entry.at(Op.run(h, n), k), s), ob, {==}, e))

# a side without an entry is not there
def absent(-G: Type, +st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {En.Entry.out(Ag.Entry.at(st, k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}, p: Present(st, s, k)) -> G:
  (+o, f) = p
  K.none.some(Ob.Obj, G, o, (%e : {Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, x => Wk.Out.obj(Ob.Obj, x), _) == Some{o} : G.Obj()}; f))

# The end of a compile
# --------------------

def Ended(+st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, pl: Bool) -> En.Engine:
  En.Engine.linked(En.Engine.with(st, la), pl)

def object.ended(i: Nt.Home, st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>, -pl: Bool) -> {En.Engine.object(i, Ended(st, la, pl)) == En.Engine.object(i, st) : G.Obj()}:
  match i st:
    case Nt.Home.def{_, _} En.Engine{_, _, _, _, _, _, _, _, _}:
      {==}
    case Nt.Home.rt{} En.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def present.ended(+st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, +pl: Bool, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(st, s, k)) -> Present(Ended(st, la, pl), s, k):
  (+o, e) = p
  (o, Equal.trans(G.Obj(), En.Engine.object(Nt.Home.def{s, k}, Ended(st, la, pl)), En.Engine.object(Nt.Home.def{s, k}, st), Some{o}, object.ended(Nt.Home.def{s, k}, st, la, pl), e))

def had.ended(g: G.Reg(), +st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, +pl: Bool, h: La.Had(g, st)) -> La.Had(g, Ended(st, la, pl)):
  match g:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (a, b) = h
      (Equal.trans(G.Obj(), En.Engine.object(i, Ended(st, la, pl)), En.Engine.object(i, st), Some{o}, object.ended(i, st, la, pl), a), had.ended(rest, st, la, pl, b))

# the engine st1 after a compile of the engine of the operations h, whose book is ds
def After(+st1: En.Engine, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => Sigma<&2, &2, Co.Last<Ob.Obj, Lk.Linked>, la => Sigma<&2, &2, Bool, pl =>
    K.P2({st1 == Ended(Op.run(Op.asks(as, h), n), la, pl) : En.Engine}, La.Had(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), Op.run(Op.asks(as, h), n)))>>>

def Compiled.engine(c: En.Compiled) -> En.Engine:
  match c:
    case En.Compiled{_, st, _}:
      st

def plain.engine(b: Bool, +s: Lk.Step, +st: En.Engine) -> {Compiled.engine(En.Compiled.plain(b, s, st)) == Ended(st, En.Last.none(), True{}) : En.Engine}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def after.if(ok: Bool, +qs: List<&2, Lk.Patch>, +st: En.Engine, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +g: Op.Ops(), +la: Co.Last<Ob.Obj, Lk.Linked>, +e1: {st == En.Engine.with(Op.run(g, n), la) : En.Engine}, a: La.Asked(n, h, ds, g)) -> After(Compiled.engine(En.Compiled.end(En.Compiled{qs, st, ok})), n, h, ds):
  match ok:
    case True{}:
      (q, d) = a
      (+as, eg0) = q
      +eg = {eg0 : {g == Op.asks(as, h) : Op.Ops()}}
      %Lc.end.true(qs, st) : After(Compiled.engine(_), n, h, ds)
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(g, n), la), e1) : After(En.Engine.linked(_, False{}), n, h, ds)
      (as, (la, (False{}, ((%eg : {Ended(Op.run(g, n), la, False{}) == Ended(Op.run(_, n), la, False{}) : En.Engine}; {==}), (%eg : La.Had(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), Op.run(_, n)); d)))))
    case False{}:
      (q, d) = a
      (+as, eg0) = q
      +eg = {eg0 : {g == Op.asks(as, h) : Op.Ops()}}
      %Lc.end.false(qs, st) : After(Compiled.engine(_), n, h, ds)
      %Equal.sym(En.Engine, Compiled.engine(En.Compiled.plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), Se.Bare(st), st)), Ended(st, En.Last.none(), True{}), plain.engine(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), Se.Bare(st), st)) : After(_, n, h, ds)
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(g, n), la), e1) : After(En.Engine.linked(En.Engine.with(_, En.Last.none()), True{}), n, h, ds)
      %Equal.sym(En.Engine, En.Engine.with(En.Engine.with(Op.run(g, n), la), En.Last.none()), En.Engine.with(Op.run(g, n), En.Last.none()), Se.with.with(Op.run(g, n), la, En.Last.none())) : After(En.Engine.linked(_, True{}), n, h, ds)
      (as, (En.Last.none(), (True{}, ((%eg : {Ended(Op.run(g, n), En.Last.none(), True{}) == Ended(Op.run(_, n), En.Last.none(), True{}) : En.Engine}; {==}), (%eg : La.Had(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), Op.run(_, n)); d)))))

def after.ends(c: En.Compiled, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), e: La.Ends(c, n, h, ds, ts)) -> After(Compiled.engine(En.Compiled.end(c)), n, h, ds):
  match c:
    case En.Compiled{+qs, +st, +ok}:
      (+g, x1) = e
      (+la, x2) = x1
      (_, x3) = x2
      (_, x4) = x3
      (+e1, y1) = x4
      (_, y2) = y1
      (_, y3) = y2
      (_, y4) = y3
      (_, y5) = y4
      (_, y6) = y5
      (_, y7) = y6
      (_, y8) = y7
      (_, y9) = y8
      (_, z0) = y9
      (a, _) = z0
      after.if(ok, qs, st, n, h, ds, g, la, e1, a)

# FACT: a compile asks for objects, and ends with those of the whole program
def compile.after(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +same: Op.Same(ds, h), kept: La.Kept(n, h, ts)) -> After(Compiled.engine(En.Engine.compile(Op.run(h, n))), n, h, ds):
  %Lc.compile.is(Op.run(h, n)) : After(Compiled.engine(_), n, h, ds)
  after.ends(En.Engine.try(Op.run(h, n)), n, h, ds, ts, La.a_compile_is_a_turn(n, h, ds, same, ts, kept))

# Programs
# --------

def had.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, -m: Maybe<&2, Nb.Part>, +st: En.Engine, ec: {Lk.Home.cmp(h, i) == c : Cmp}, e: {G.Its(Lb.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => m)) == Some{o} : G.Obj()}, a: {En.Engine.object(i, st) == Some{q} : G.Obj()},
  more: ({G.Its(m) == Some{o} : G.Obj()} -> {En.Engine.object(h, st) == Some{o} : G.Obj()})) -> {En.Engine.object(h, st) == Some{o} : G.Obj()}:
  match c:
    case LT{}:
      K.none.some(Ob.Obj, {En.Engine.object(h, st) == Some{o} : G.Obj()}, o, e)
    case EQ{}:
      %K.some.inj(Ob.Obj, q, o, e) : {En.Engine.object(h, st) == Some{_} : G.Obj()}
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : {En.Engine.object(_, st) == Some{q} : G.Obj()}
      a
    case GT{}:
      more(e)

# FACT: an engine that has the objects of a program has the one of each of its homes
def had.at(gs: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(gs, h) == Some{o} : G.Obj()}, +st: En.Engine, d: La.Had(gs, st)) -> {En.Engine.object(h, st) == Some{o} : G.Obj()}:
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, {En.Engine.object(h, st) == Some{o} : G.Obj()}, o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, b) = d
      had.if(Lk.Home.cmp(h, i), h, i, q, o, Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)), st, {==}, e, a, x => had.at(rest, h, o, x, st, b))

# The sides that are made
# -----------------------

def Notes.now(nt: Co.Notes) -> List<&2, Nt.Home>:
  match nt:
    case Co.Notes{_, _, now, _}:
      now

def Now(st: En.Engine) -> List<&2, Nt.Home>:
  Notes.now(En.Engine.notes(st))

def Was(st: En.Engine) -> List<&2, Nt.Home>:
  En.Notes.was(En.Engine.notes(st))

def was.ended(st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>, -pl: Bool) -> {Was(Ended(st, la, pl)) == Now(st) : List<&2, Nt.Home>}:
  match st:
    case En.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

def now.ended(st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>, -pl: Bool) -> {Now(Ended(st, la, pl)) == Nil{} : List<&2, Nt.Home>}:
  match st:
    case En.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

def now.move(+m: Mv.Move, +st: En.Engine) -> {Now(Mv.Move.run(m, st)) == Now(st) : List<&2, Nt.Home>}:
  {==}

def notes.made(nt: Co.Notes, +w: Bool, +h: Nt.Home) -> {Notes.now(En.Notes.made(nt, w, h)) == Con{h, Notes.now(nt)} : List<&2, Nt.Home>}:
  match nt:
    case Co.Notes{_, _, _, _}:
      {==}

# a side that is made comes into the list
def now.of(+new: Co.Picked, +w: Bool, +o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: En.Engine) -> {Now(En.Engine.keep.of(new, w, o, s, j, st)) == Con{Nt.Home.def{s, j}, Now(st)} : List<&2, Nt.Home>}:
  notes.made(En.Engine.notes(st), w, Nt.Home.def{s, j})

def now.keep(+o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: En.Engine) -> {Now(En.Engine.keep(o, s, j, st)) == Con{Nt.Home.def{s, j}, Now(st)} : List<&2, Nt.Home>}:
  %Equal.sym(En.Engine, En.Engine.keep(o, s, j, st), En.Engine.keep.of(Hi.New(o, j, st), Hi.Wide(Hi.Fits(o, j, st)), o, s, j, st), Hi.keep.is(o, s, j, st)) : {Now(_) == Con{Nt.Home.def{s, j}, Now(st)} : List<&2, Nt.Home>}
  now.of(Hi.New(o, j, st), Hi.Wide(Hi.Fits(o, j, st)), o, s, j, st)
