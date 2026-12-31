# The engine: what a compile asks the optimizer for
# =================================================
#
# A compile only adds objects (compile.after). It puts each side that it makes into a list, and
# a side that the engine has already is not made (in that list there is no such side: the proof
# is in Session/Server, where the law is).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/shared/proofs/home_order.bend as O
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
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/homes.bend as Hm

# Sides that are there
# --------------------

# the engine st has an object for the side s of the def k
def Present(+st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Ob.Obj, o => {En.Engine.object(Nt.Home.def{s, k}, st) == Some{o} : Maybe<&2, Ob.Obj>}>

def present.made(+as: List<&2, Nt.Home>, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +r: Nt.Side, +j: List<&2, Word(8n)>, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), s, k)) -> Present(Op.run(Op.asks(Ob.Obj, Lk.Linked, Con{Nt.Home.def{r, j}, as}, h), n), s, k):
  (+o, e) = p
  (o, La.an_object_stays(n, Op.asks(Ob.Obj, Lk.Linked, as, h), r, j, Nt.Home.def{s, k}, o, e))

# requests for objects keep it
def present.asks(as: List<&2, Nt.Home>, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(Op.run(h, n), s, k)) -> Present(Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), s, k):
  match as:
    case Nil{}:
      p
    case Con{Nt.Home.rt{}, +rest}:
      present.asks(rest, h, n, s, k, p)
    case Con{Nt.Home.def{+r, +j}, +rest}:
      present.made(rest, h, n, r, j, s, k, present.asks(rest, h, n, s, k, p))

def map.some(x: Maybe<&2, Wk.Out<Ob.Obj>>, -y: Maybe<&2, Wk.Out<Ob.Obj>>, +ob: Ob.Obj, ex: {y == x : Maybe<&2, Wk.Out<Ob.Obj>>}, e: {Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, o => Wk.Out.obj(Ob.Obj, o), x) == Some{ob} : Maybe<&2, Ob.Obj>}) -> Sigma<&2, &2, Wk.Out<Ob.Obj>, o => {y == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}>:
  match x:
    case Some{+o}:
      (o, ex)
    case None{}:
      K.none.some(Ob.Obj, Sigma<&2, &2, Wk.Out<Ob.Obj>, o => {y == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}>, ob, e)

def move.with(+h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +ks: List<&2, List<&2, Word(8n)>>, +cl: Gr.Closed(ks, ks, En.Engine.defs(Op.run(h, n))), +u: Gm.Stay(ks, En.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n))), +sq: {Ag.Same(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)) == True{} : Bool}, +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +ob: Ob.Obj,
  +e: {En.Engine.object(Nt.Home.def{s, k}, Op.run(h, n)) == Some{ob} : Maybe<&2, Ob.Obj>}, q: Sigma<&2, &2, Wk.Out<Ob.Obj>, o => {En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}>) -> Present(Mv.Move.run(m, Op.run(h, n)), s, k):
  (+o, +eo) = q
  (ob, (%Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, Op.run(h, n)), k), Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Gm.entry.stays(h, n, m, ks, cl, u, sq, k, i, s, o, eo)) : {Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, x => Wk.Out.obj(Ob.Obj, x), En.Entry.out(_, s)) == Some{ob} : Maybe<&2, Ob.Obj>}; e))

# FACT: and so does a move that leaves its group as it is, and what our solver says
def present.move(+h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +ks: List<&2, List<&2, Word(8n)>>, +cl: Gr.Closed(ks, ks, En.Engine.defs(Op.run(h, n))), +u: Gm.Stay(ks, En.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n))), +sq: {Ag.Same(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)) == True{} : Bool}, +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, p: Present(Op.run(h, n), s, k)) ->
  Present(Mv.Move.run(m, Op.run(h, n)), s, k):
  (+ob, +e) = p
  move.with(h, n, m, ks, cl, u, sq, k, i, s, ob, e, map.some(En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), s), En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), s), ob, {==}, e))

# a side without an entry is not there
def absent(-G: Type, +st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}, p: Present(st, s, k)) -> G:
  (+o, f) = p
  K.none.some(Ob.Obj, G, o, (%e : {Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, x => Wk.Out.obj(Ob.Obj, x), _) == Some{o} : Maybe<&2, Ob.Obj>}; f))

# The end of a compile
# --------------------

def Ended(-R: Data, -TO: Data, -L: Data, +st: Co.Engine<R, TO, L>, +la: Co.Last<TO, L>, pl: Bool) -> Co.Engine<R, TO, L>:
  Co.Engine.linked(R, TO, L, Co.Engine.with(R, TO, L, st, la), pl)

def object.ended(i: Nt.Home, st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>, -pl: Bool) -> {En.Engine.object(i, Ended(Ob.Obj, Ob.Obj, Lk.Linked, st, la, pl)) == En.Engine.object(i, st) : Maybe<&2, Ob.Obj>}:
  match i st:
    case Nt.Home.def{_, _} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}
    case Nt.Home.rt{} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def present.ended(+st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, +pl: Bool, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(st, s, k)) -> Present(Ended(Ob.Obj, Ob.Obj, Lk.Linked, st, la, pl), s, k):
  (+o, e) = p
  (o, Equal.trans(Maybe<&2, Ob.Obj>, En.Engine.object(Nt.Home.def{s, k}, Ended(Ob.Obj, Ob.Obj, Lk.Linked, st, la, pl)), En.Engine.object(Nt.Home.def{s, k}, st), Some{o}, object.ended(Nt.Home.def{s, k}, st, la, pl), e))

def had.ended(g: G.Reg(Ob.Obj), +st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, +pl: Bool, h: La.Had(g, st)) -> La.Had(g, Ended(Ob.Obj, Ob.Obj, Lk.Linked, st, la, pl)):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (a, b) = h
      (Equal.trans(Maybe<&2, Ob.Obj>, En.Engine.object(i, Ended(Ob.Obj, Ob.Obj, Lk.Linked, st, la, pl)), En.Engine.object(i, st), Some{o}, object.ended(i, st, la, pl), a), had.ended(rest, st, la, pl, b))

# the engine st1 after a compile of the engine of the operations h, whose book is ds
def After(+st1: En.Engine, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => Sigma<&2, &2, Co.Last<Ob.Obj, Lk.Linked>, la => Sigma<&2, &2, Bool, pl =>
    K.P2({st1 == Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl) : En.Engine}, La.Had(La.Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n)))>>>

def after.if(ok: Bool, +qs: List<&2, Lk.Patch>, +st: En.Engine, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +e1: {st == En.Engine.with(Op.run(g, n), la) : En.Engine}, a: La.Asked(n, h, ds, g)) -> After(La.Compiled.engine(En.Compiled.end(Co.Compiled{qs, st, ok})), n, h, ds):
  match ok:
    case True{}:
      (q, d) = a
      (+as, eg0) = q
      +eg = {eg0 : {g == Op.asks(Ob.Obj, Lk.Linked, as, h) : Op.Ops(Ob.Obj, Lk.Linked)}}
      %Lc.end.true(qs, st) : After(La.Compiled.engine(_), n, h, ds)
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(g, n), la), e1) : After(En.Engine.linked(_, False{}), n, h, ds)
      (as, (la, (False{}, ((%eg : {Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(g, n), la, False{}) == Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(_, n), la, False{}) : En.Engine}; {==}), (%eg : La.Had(La.Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Op.run(_, n)); d)))))
    case False{}:
      (q, d) = a
      (+as, eg0) = q
      +eg = {eg0 : {g == Op.asks(Ob.Obj, Lk.Linked, as, h) : Op.Ops(Ob.Obj, Lk.Linked)}}
      %Lc.end.false(qs, st) : After(La.Compiled.engine(_), n, h, ds)
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(g, n), la), e1) : After(En.Engine.linked(En.Engine.with(_, En.Last.none()), True{}), n, h, ds)
      %Equal.sym(En.Engine, En.Engine.with(En.Engine.with(Op.run(g, n), la), En.Last.none()), En.Engine.with(Op.run(g, n), En.Last.none()), Se.with.with(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(g, n), la, En.Last.none())) : After(En.Engine.linked(_, True{}), n, h, ds)
      (as, (En.Last.none(), (True{}, ((%eg : {Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(g, n), En.Last.none(), True{}) == Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(_, n), En.Last.none(), True{}) : En.Engine}; {==}), (%eg : La.Had(La.Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Op.run(_, n)); d)))))

def after.ends(c: La.Tried(), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), e: La.Ends(c, n, h, ds, ts)) -> After(La.Compiled.engine(En.Compiled.end(c)), n, h, ds):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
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
def compile.after(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), kept: La.Kept(n, h, ts)) -> After(La.Compiled.engine(En.Engine.compile(Op.run(h, n))), n, h, ds):
  %Lc.compile.is(Op.run(h, n)) : After(La.Compiled.engine(_), n, h, ds)
  after.ends(En.Engine.try(Op.run(h, n)), n, h, ds, ts, La.a_compile_is_a_turn(n, h, ds, same, ts, kept))

# Programs
# --------

def had.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, -m: Maybe<&2, Nb.Part>, +st: En.Engine, ec: {Hm.Home.cmp(h, i) == c : Cmp}, e: {G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, q}, u => m)) == Some{o} : Maybe<&2, Ob.Obj>}, a: {En.Engine.object(i, st) == Some{q} : Maybe<&2, Ob.Obj>},
  more: ({G.Its(Ob.Obj, m) == Some{o} : Maybe<&2, Ob.Obj>} -> {En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>})) -> {En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>}:
  match c:
    case LT{}:
      K.none.some(Ob.Obj, {En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>}, o, e)
    case EQ{}:
      %K.some.inj(Ob.Obj, q, o, e) : {En.Engine.object(h, st) == Some{_} : Maybe<&2, Ob.Obj>}
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : {En.Engine.object(_, st) == Some{q} : Maybe<&2, Ob.Obj>}
      a
    case GT{}:
      more(e)

# FACT: an engine that has the objects of a program has the one of each of its homes
def had.at(gs: G.Reg(Ob.Obj), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(Ob.Obj, gs, h) == Some{o} : Maybe<&2, Ob.Obj>}, +st: En.Engine, d: La.Had(gs, st)) -> {En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>}:
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, {En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>}, o, e)
    case Con{Pt.Part{+i, +q}, +rest}:
      (a, b) = d
      had.if(Hm.Home.cmp(h, i), h, i, q, o, G.Find(Ob.Obj, rest, h), st, {==}, e, a, x => had.at(rest, h, o, x, st, b))

# The sides that are made
# -----------------------

def Notes.now(nt: Co.Notes) -> List<&2, Nt.Home>:
  match nt:
    case Co.Notes{_, _, now, _}:
      now

def Now(-R: Data, -TO: Data, -L: Data, st: Co.Engine<R, TO, L>) -> List<&2, Nt.Home>:
  Notes.now(Co.Engine.notes(R, TO, L, st))

def Was(-R: Data, -TO: Data, -L: Data, st: Co.Engine<R, TO, L>) -> List<&2, Nt.Home>:
  Co.Notes.was(Co.Engine.notes(R, TO, L, st))

def was.ended(-R: Data, -TO: Data, -L: Data, st: Co.Engine<R, TO, L>, -la: Co.Last<TO, L>, -pl: Bool) -> {Was(R, TO, L, Ended(R, TO, L, st, la, pl)) == Now(R, TO, L, st) : List<&2, Nt.Home>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

def now.ended(-R: Data, -TO: Data, -L: Data, st: Co.Engine<R, TO, L>, -la: Co.Last<TO, L>, -pl: Bool) -> {Now(R, TO, L, Ended(R, TO, L, st, la, pl)) == Nil{} : List<&2, Nt.Home>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

def now.move(+m: Mv.Move, +st: En.Engine) -> {Now(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, st)) == Now(Ob.Obj, Ob.Obj, Lk.Linked, st) : List<&2, Nt.Home>}:
  {==}

def notes.made(nt: Co.Notes, +w: Bool, +h: Nt.Home) -> {Notes.now(Co.Notes.made(nt, w, h)) == Con{h, Notes.now(nt)} : List<&2, Nt.Home>}:
  match nt:
    case Co.Notes{_, _, _, _}:
      {==}

# a side that is made comes into the list
def now.of(-R: Data, -TO: Data, -L: Data, +new: Co.Picked, +w: Bool, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<R, TO, L>) -> {Now(R, TO, L, Co.Engine.keep.of(R, TO, L, new, w, o, s, j, st)) == Con{Nt.Home.def{s, j}, Now(R, TO, L, st)} : List<&2, Nt.Home>}:
  notes.made(Co.Engine.notes(R, TO, L, st), w, Nt.Home.def{s, j})

def now.keep(+o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: En.Engine) -> {Now(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.keep(o, s, j, st)) == Con{Nt.Home.def{s, j}, Now(Ob.Obj, Ob.Obj, Lk.Linked, st)} : List<&2, Nt.Home>}:
  %Equal.sym(En.Engine, En.Engine.keep(o, s, j, st), En.Engine.keep.of(Hi.New(o, j, st), Hi.Wide(Hi.Fits(o, j, st)), o, s, j, st), Hi.keep.is(o, s, j, st)) : {Now(Ob.Obj, Ob.Obj, Lk.Linked, _) == Con{Nt.Home.def{s, j}, Now(Ob.Obj, Ob.Obj, Lk.Linked, st)} : List<&2, Nt.Home>}
  now.of(Ob.Obj, Ob.Obj, Lk.Linked, Hi.New(o, j, st), Hi.Wide(Hi.Fits(o, j, st)), o, s, j, st)
