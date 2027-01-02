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
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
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
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ./entries.bend as Ent
import ./picks.bend as Pic
import ../../../Shared/shared.bend as Sha
import ./tab_objects.bend as Tab
import ./group_users.bend as Gro
import ../../../Compiler/Names/proof.bend as Pro

# Sides that are there
# --------------------

# the engine st has an object for the side s of the def k
def Present(+st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Ob.Obj, o => {En.Engine.object(Nt.Home.def{s, k}, st) == Some{o} : G.Obj()}>

# requests for objects keep it
def present.asks(as: List<&2, Nt.Home>, +h: Op.Ops(), +n: Op.Seed, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(Op.run(h, n), s, k)) -> Present(Op.run(Op.asks(as, h), n), s, k):
  match as:
    case Nil{}:
      p
    case Con{Nt.Home.rt{}, +rest}:
      present.asks(rest, h, n, s, k, p)
    case Con{Nt.Home.def{+r, +j}, +rest}:
      {\{Tuple: +o => e => (o, La.an_object_stays(n, Op.asks(rest, h), r, j, Nt.Home.def{s, k}, o, e)); \{}} : @p2: Present(Op.run(Op.asks(rest, h), n), s, k) -> Present(Op.run(Op.asks(Con{Nt.Home.def{r, j}, rest}, h), n), s, k)}(present.asks(rest, h, n, s, k, p))

# FACT: and so does a move that leaves its group as it is, and what our solver says
def present.move(+h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +ks: List<&2, List<&2, Word(8n)>>, +cl: Gr.Closed(ks, ks, En.Engine.defs(Op.run(h, n))), +u: Gm.Stay(ks, En.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))), +sq: K.Yes(Ag.Same(m, Op.run(h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, p: Present(Op.run(h, n), s, k)) ->
  Present(Mv.Move.run(m, Op.run(h, n)), s, k):
  (+ob, +e) = p
  +t4 = En.Engine.users(Op.run(h, n))
  +t1 = Ag.Entry.at(Op.run(h, n), k)
  +t5 = En.Entry.out(t1, s)
  {\{Tuple: o2 => eo => (ob, (%Equal.sym(Maybe<&2, En.Entry>, Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k), t1, (+st = Op.run(h, n); +t2 = Ag.changed.Redone(m, st); +t3 = En.Picked.names(En.Users.all(t2, t4, En.Picked.empty())); +fa = {Gm.again.far(ks, m, st, ks, cl, Gm.defs.far(ks, m, st, u), Gm.sigs.far(ks, m, st, u), sq, St.sub.refl(ks)) : Gr.Far(ks, Ag.Again(m, st))}; %Ent.drop.out(Ag.Dropped(m, st), En.Engine.entries(st), k, By.bool(En.Engine.is_wide(st), wide => @w: {En.Engine.is_wide(Op.run(h, n)) == wide : Bool} -> St.Out(En.Names.dropped(wide, t3, t2, En.Engine.entries(Op.run(h, n))), k), w => Pic.hit.miss(t3, En.Picked.of(t2), En.Engine.entries(Op.run(h, n)), k, Gm.entry.miss(t1, h, n, ks, cl, k, i, En.Picked.of(t2), St.of.good(t2), Gm.far.of(ks, t2, Gm.changed.far(ks, m, st, fa)), {==})), w => By.bool.of(Sha.Names.has(t3, k), b => K.No(b), e => {\{Inl: a => K.ff(K.No(True{}), a); \{Inr: \{Tuple: +x => \{Tuple: a => b3 => (+st2 = Op.run(h, n); +e3 = {(%Tab.used.names(Ag.Entry.at(st2, k), s, o2, eo) : St.In(_, x); Gro.exact.ok(h, n, k, x, b3)) : St.In(Ag.used.at(st2, k), x)}; K.no.both(K.No(True{}), Sha.Names.has(t2, x), a, Gr.far.at(ks, t2, x, Gm.changed.far(ks, m, st, fa), By.bool.of(Sha.Name.is_eq(k, x), b2 => St.In(ks, x), eb => (%Pro.name.eq(k, x, eb) : St.In(ks, _); i), eb => {\{None: ee2 => y3 => K.ff(St.In(ks, x), y3); \{Some: \{En.Entry: js => +c => +v => +t => +ee2 => y3 => (+en = {Some{En.Entry{js, c, v, t}} : Maybe<&2, En.Entry>}; {\{True: _ => h2 => x2 => y2 => x2({==}); \{False: \{True: h2 => x2 => y2 => y2({==}); \{False: h2 => x2 => y2 => Gm.has.sub(t, h, n, ks, cl, k, i, Nt.Side.tree{}, x, (%Equal.sym(Maybe<&2, En.Entry>, t1, en, ee2) : {En.Entry.out(_, Nt.Side.tree{}) == t : Maybe<&2, Bui.Out>}; {==}), h2); \{}}}; \{}}} : @a2: Bool -> @b22: Bool -> @h2: K.Yes(Bool.or(a2, Bool.or(b22, Gro.Has(t, x)))) -> @x2: (K.Yes(a2) -> St.In(ks, x)) -> @y2: (K.Yes(b22) -> St.In(ks, x)) -> St.In(ks, x)}(Gro.Has(c, x), Gro.Has(v, x), y3, a3 => Gm.has.sub(c, h, n, ks, cl, k, i, Nt.Side.call{}, x, (%Equal.sym(Maybe<&2, En.Entry>, t1, en, ee2) : {En.Entry.out(_, Nt.Side.call{}) == c : Maybe<&2, Bui.Out>}; {==}), a3), a3 => Gm.has.sub(v, h, n, ks, cl, k, i, Nt.Side.value{}, x, (%Equal.sym(Maybe<&2, En.Entry>, t1, en, ee2) : {En.Entry.out(_, Nt.Side.value{}) == v : Maybe<&2, Bui.Out>}; {==}), a3))); \{}}; \{}}} : @e2: Maybe<&2, En.Entry> -> @+ee2: {t1 == e2 : Maybe<&2, En.Entry>} -> @y3: K.Yes(Gro.Comes(e2, x)) -> St.In(ks, x)}(t1, {==}, Gro.narrow.ok(h, n, k, x, eb, w, e3)))))); \{}}; \{}}; \{}}} : @u2: Either<&2, &2, St.In(Nil{}, k), Gm.User(t2, t4, k)> -> K.No(True{})}(Gm.all.inv(t2, t4, En.Picked.empty(), k, e)), e => {==}))({==})) : {Ag.Entry.at(Mv.Move.run(m, st), k) == _ : Maybe<&2, En.Entry>}; Hi.entry.stays(m, st, k, Gr.far.at(ks, Ag.Again(m, st), k, fa, i)))) : {Maybe.map(&2, Bui.Out, Ob.Obj, x2 => Bui.Out.obj(x2), En.Entry.out(_, s)) == Some{ob} : G.Obj()}; e)); \{}} : @q2: Sigma<&2, &2, Bui.Out, o3 => {t5 == Some{o3} : Maybe<&2, Bui.Out>}> -> Present(Mv.Move.run(m, Op.run(h, n)), s, k)}(By.maybe.of(Bui.Out, t5, x => @e2: {Maybe.map(&2, Bui.Out, Ob.Obj, o => Bui.Out.obj(o), x) == Some{ob} : G.Obj()} -> Sigma<&2, &2, Bui.Out, o => {t5 == Some{o} : Maybe<&2, Bui.Out>}>, ex => e2 => K.none.some(Ob.Obj, Sigma<&2, &2, Bui.Out, o => {t5 == Some{o} : Maybe<&2, Bui.Out>}>, ob, e2), o => ex => e2 => (o, ex))(e))

# a side without an entry is not there
def absent(-G: Type, +st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {En.Entry.out(Ag.Entry.at(st, k), s) == None{} : Maybe<&2, Bui.Out>}, p: Present(st, s, k)) -> G:
  (+o, f) = p
  K.none.some(Ob.Obj, G, o, (%e : {Maybe.map(&2, Bui.Out, Ob.Obj, x => Bui.Out.obj(x), _) == Some{o} : G.Obj()}; f))

# The end of a compile
# --------------------

def Ended(+st: En.Engine, +la: En.Last, pl: Bool) -> En.Engine:
  En.Engine.linked(En.Engine.with(st, la), pl)

def object.ended(i: Nt.Home, st: En.Engine, -la: En.Last, -pl: Bool) -> {En.Engine.object(i, Ended(st, la, pl)) == En.Engine.object(i, st) : G.Obj()}:
  match i st:
    case Nt.Home.def{_, _} En.Engine{_, _, _, _, _, _, _, _, _}:
      {==}
    case Nt.Home.rt{} En.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def present.ended(+st: En.Engine, +la: En.Last, +pl: Bool, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(st, s, k)) -> Present(Ended(st, la, pl), s, k):
  (+o, e) = p
  (o, (%e : {En.Engine.object(Nt.Home.def{s, k}, Ended(st, la, pl)) == _ : G.Obj()}; object.ended(Nt.Home.def{s, k}, st, la, pl)))

def had.ended(g: G.Reg(), +st: En.Engine, +la: En.Last, +pl: Bool, h: La.Had(g, st)) -> La.Had(g, Ended(st, la, pl)):
  match g:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (a, b) = h
      (Equal.trans(G.Obj(), En.Engine.object(i, Ended(st, la, pl)), En.Engine.object(i, st), Some{o}, object.ended(i, st, la, pl), a), had.ended(rest, st, la, pl, b))

# the engine st1 after a compile of the engine of the operations h, whose book is ds
def After(+st1: En.Engine, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => Sigma<&2, &2, En.Last, la => Sigma<&2, &2, Bool, pl =>
    K.P2({st1 == Ended(Op.run(Op.asks(as, h), n), la, pl) : En.Engine}, La.Had(La.homes.runtime(n, ds), Op.run(Op.asks(as, h), n)))>>>

def Compiled.engine(c: En.Compiled) -> En.Engine:
  match c:
    case En.Compiled{_, st, _}:
      st

def after.if(ok: Bool, +qs: List<&2, Lk.Patch>, +st: En.Engine, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +g: Op.Ops(), +la: En.Last, +e1: {st == Op.with.run(g, n, la) : En.Engine}, a: La.Asked(n, h, ds, g)) -> After(Compiled.engine(En.Compiled.end(En.Compiled{qs, st, ok})), n, h, ds):
  match ok:
    case True{}:
      (q, d) = a
      (+as, eg0) = q
      +eg = {eg0 : {g == Op.asks(as, h) : Op.Ops()}}
      %Lc.end.true(qs, st) : After(Compiled.engine(_), n, h, ds)
      %Equal.sym(En.Engine, st, Op.with.run(g, n, la), e1) : After(En.Engine.linked(_, False{}), n, h, ds)
      (as, (la, (False{}, ((%eg : {Ended(Op.run(g, n), la, False{}) == Ended(Op.run(_, n), la, False{}) : En.Engine}; {==}), (%eg : La.Had(La.homes.runtime(n, ds), Op.run(_, n)); d)))))
    case False{}:
      (q, d) = a
      (+as, eg0) = q
      +t1 = En.Last.none()
      +eg = {eg0 : {g == Op.asks(as, h) : Op.Ops()}}
      %Lc.end.false(qs, st) : After(Compiled.engine(_), n, h, ds)
      %Equal.sym(En.Engine, Compiled.engine(En.Compiled.plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), Se.Bare(st), st)), Ended(st, t1, True{}), By.bool(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), b => {Compiled.engine(En.Compiled.plain(b, Se.Bare(st), st)) == Ended(st, t1, True{}) : En.Engine}, {==}, {==})) : After(_, n, h, ds)
      %Equal.sym(En.Engine, st, Op.with.run(g, n, la), e1) : After(En.Engine.linked(En.Engine.with(_, t1), True{}), n, h, ds)
      %Equal.sym(En.Engine, En.Engine.with(Op.with.run(g, n, la), t1), En.Engine.with(Op.run(g, n), t1), Se.with.with(Op.run(g, n), la, t1)) : After(En.Engine.linked(_, True{}), n, h, ds)
      (as, (t1, (True{}, ((%eg : {Ended(Op.run(g, n), t1, True{}) == Ended(Op.run(_, n), t1, True{}) : En.Engine}; {==}), (%eg : La.Had(La.homes.runtime(n, ds), Op.run(_, n)); d)))))

# FACT: a compile asks for objects, and ends with those of the whole program
def compile.after(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +same: Op.Same(ds, h), kept: La.Kept(n, h, ts)) -> After(Compiled.engine(Op.compile.run(h, n)), n, h, ds):
  %Lc.compile.is(Op.run(h, n)) : After(Compiled.engine(_), n, h, ds)
  {\{En.Compiled: qs => st => ok => \{Tuple: g => \{Tuple: la => \{Tuple: _ => \{Tuple: _ => \{Tuple: e1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: a => _ => after.if(ok, qs, st, n, h, ds, g, la, e1, a); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @c2: En.Compiled -> @e2: La.Ends(c2, n, h, ds, ts) -> After(Compiled.engine(En.Compiled.end(c2)), n, h, ds)}(En.Engine.try(Op.run(h, n)), La.a_compile_is_a_turn(n, h, ds, same, ts, kept))

# FACT: an engine that has the objects of a program has the one of each of its homes
def had.at(gs: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(gs, h) == Some{o} : G.Obj()}, +st: En.Engine, d: La.Had(gs, st)) -> {En.Engine.object(h, st) == Some{o} : G.Obj()}:
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, {En.Engine.object(h, st) == Some{o} : G.Obj()}, o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, b) = d
      -t1 = En.Engine.object(h, st)
      By.cmp.of(Lk.Home.cmp(h, i), c => @e2: {G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))) == Some{o} : G.Obj()} -> {t1 == Some{o} : G.Obj()}, ec => e2 => K.none.some(Ob.Obj, {t1 == Some{o} : G.Obj()}, o, e2), ec => e2 => (%K.some.inj(Ob.Obj, q, o, e2) : {t1 == Some{_} : G.Obj()}; %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : {En.Engine.object(_, st) == Some{q} : G.Obj()}; a), ec => e2 => had.at(rest, h, o, e2, st, b))(e)

# The sides that are made
# -----------------------

def Notes.now(nt: En.Notes) -> List<&2, Nt.Home>:
  match nt:
    case En.Notes{_, _, now, _}:
      now

def Now(st: En.Engine) -> List<&2, Nt.Home>:
  Notes.now(En.Engine.notes(st))

def Was(st: En.Engine) -> List<&2, Nt.Home>:
  En.Notes.was(En.Engine.notes(st))

def was.ended(st: En.Engine, -la: En.Last, -pl: Bool) -> {Was(Ended(st, la, pl)) == Now(st) : List<&2, Nt.Home>}:
  match st:
    case En.Engine{_, _, _, _, _, _, En.Notes{_, _, _, _}, _, _}:
      {==}

def now.ended(st: En.Engine, -la: En.Last, -pl: Bool) -> {Now(Ended(st, la, pl)) == Nil{} : List<&2, Nt.Home>}:
  match st:
    case En.Engine{_, _, _, _, _, _, En.Notes{_, _, _, _}, _, _}:
      {==}

def notes.made(nt: En.Notes, +w: Bool, +h: Nt.Home) -> {Notes.now(En.Notes.made(nt, w, h)) == Con{h, Notes.now(nt)} : List<&2, Nt.Home>}:
  match nt:
    case En.Notes{_, _, _, _}:
      {==}

# a side that is made comes into the list
def now.of(+new: En.Picked, +w: Bool, +o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: En.Engine) -> {Now(En.Engine.keep.of(new, w, o, s, j, st)) == Con{Nt.Home.def{s, j}, Now(st)} : List<&2, Nt.Home>}:
  notes.made(En.Engine.notes(st), w, Nt.Home.def{s, j})

def now.keep(+o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: En.Engine) -> {Now(En.Engine.keep(o, s, j, st)) == Con{Nt.Home.def{s, j}, Now(st)} : List<&2, Nt.Home>}:
  %Equal.sym(En.Engine, En.Engine.keep(o, s, j, st), En.Engine.keep.of(Hi.New(o, j, st), Hi.Wide(Hi.Fits(o, j, st)), o, s, j, st), Hi.keep.is(o, s, j, st)) : {Now(_) == Con{Nt.Home.def{s, j}, Now(st)} : List<&2, Nt.Home>}
  now.of(Hi.New(o, j, st), Hi.Wide(Hi.Fits(o, j, st)), o, s, j, st)
