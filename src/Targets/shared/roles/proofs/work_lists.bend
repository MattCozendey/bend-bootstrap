# roles: the calls that those of a talk can stand for
# ===================================================
#
# Work.state of state.bend speaks of a list of all us with Works.same. FACTS likes.in, likes.same: these are the ones of the list. FACT pull: when a row
# makes the talk u of the talk t, each us for u comes from one for t, which has the calls of us and, for the tickets that are gone, calls that the
# run has itself.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ./queue_facts.bend as Qf
import ./state.bend as Sa
import ./work_real.bend as Re

def Tab() -> Data:
  Ro.Table(Pa.Offer)

# All levels
# ----------

def In.vals(+u: Fl.Val, vss: List<&2, Fl.Val>) -> Data:
  match vss:
    case Nil{}: Empty
    case Con{v, rest}: Gc.Alt({v == u : Fl.Val}, In.vals(u, rest))

def vals.tail(+u: Fl.Val, +x: Fl.Val, vss: List<&2, Fl.Val>, +tail: List<&2, Fl.Val>, h: In.vals(u, tail)) -> In.vals(u, Sa.Levels.with(x, vss, tail)):
  match vss:
    case Nil{}: h
    case Con{_, +rest}: Inr{vals.tail(u, x, rest, tail, h)}

def vals.with(+ys: Fl.Val, +x: Fl.Val, vss: List<&2, Fl.Val>, +tail: List<&2, Fl.Val>, h: In.vals(ys, vss)) -> In.vals(Fl.Val.con{x, ys}, Sa.Levels.with(x, vss, tail)):
  match vss h:
    case Nil{} h1: Empty.absurd(In.vals(Fl.Val.con{x, ys}, tail), h1)
    case Con{+v, +rest} Inl{+e}: Inl{Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{x, z}, v, ys, e)}
    case Con{+v, +rest} Inr{h1}: Inr{vals.with(ys, x, rest, tail, h1)}

def levels.in(vs: Fl.Val, us: Fl.Val, h: Sa.Levels.same(vs, us)) -> In.vals(us, Sa.Levels.likes(vs)):
  match vs us h:
    case Fl.Val.con{+x, +xs} Fl.Val.con{+y, +ys} Tuple{Inl{+e}, b}:
      %e : In.vals(Fl.Val.con{_, ys}, Sa.Levels.likes(Fl.Val.con{x, xs}))
      vals.with(ys, x, Sa.Levels.likes(xs), Sa.Levels.with(Fl.Val.con{x, Fl.Val.nil{}}, Sa.Levels.likes(xs), Nil{}), levels.in(xs, ys, b))
    case Fl.Val.con{+x, +xs} Fl.Val.con{+y, +ys} Tuple{Inr{+e}, b}:
      %e : In.vals(Fl.Val.con{_, ys}, Sa.Levels.likes(Fl.Val.con{x, xs}))
      vals.tail(Fl.Val.con{Fl.Val.con{x, Fl.Val.nil{}}, ys}, x, Sa.Levels.likes(xs), Sa.Levels.with(Fl.Val.con{x, Fl.Val.nil{}}, Sa.Levels.likes(xs), Nil{}), vals.with(ys, Fl.Val.con{x, Fl.Val.nil{}}, Sa.Levels.likes(xs), Nil{}, levels.in(xs, ys, b)))
    case Fl.Val.nil{} Fl.Val.nil{} _: Inl{{==}}
    case Fl.Val.lab{+x0} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.lab{x0})), h1)
    case Fl.Val.rfl{} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.rfl{})), h1)
    case Fl.Val.opq{} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.opq{})), h1)
    case Fl.Val.tup{+x0, +x1, +x2} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.tup{x0, x1, x2})), h1)
    case Fl.Val.ctor{+x0, +x1} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.ctor{x0, x1})), h1)
    case Fl.Val.nat{+x0} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.nat{x0})), h1)
    case Fl.Val.u32{+x0} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.u32{x0})), h1)
    case Fl.Val.word{+x0, +x1} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.word{x0, x1})), h1)
    case Fl.Val.odd{+x0} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.odd{x0})), h1)
    case Fl.Val.fun{+x0, +x1} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.fun{x0, x1})), h1)
    case Fl.Val.exp{+x0, +x1} +us1 h1: Empty.absurd(In.vals(us1, Sa.Levels.likes(Fl.Val.exp{x0, x1})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.lab{+x0} h1: Empty.absurd(In.vals(Fl.Val.lab{x0}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.rfl{} h1: Empty.absurd(In.vals(Fl.Val.rfl{}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.opq{} h1: Empty.absurd(In.vals(Fl.Val.opq{}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.tup{+x0, +x1, +x2} h1: Empty.absurd(In.vals(Fl.Val.tup{x0, x1, x2}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.ctor{+x0, +x1} h1: Empty.absurd(In.vals(Fl.Val.ctor{x0, x1}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.nat{+x0} h1: Empty.absurd(In.vals(Fl.Val.nat{x0}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.u32{+x0} h1: Empty.absurd(In.vals(Fl.Val.u32{x0}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.word{+x0, +x1} h1: Empty.absurd(In.vals(Fl.Val.word{x0, x1}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.odd{+x0} h1: Empty.absurd(In.vals(Fl.Val.odd{x0}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.fun{+x0, +x1} h1: Empty.absurd(In.vals(Fl.Val.fun{x0, x1}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.exp{+x0, +x1} h1: Empty.absurd(In.vals(Fl.Val.exp{x0, x1}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.nil{} h1: Empty.absurd(In.vals(Fl.Val.nil{}, Sa.Levels.likes(Fl.Val.con{y, ys})), h1)
    case Fl.Val.nil{} Fl.Val.lab{+x0} h1: Empty.absurd(In.vals(Fl.Val.lab{x0}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.rfl{} h1: Empty.absurd(In.vals(Fl.Val.rfl{}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.opq{} h1: Empty.absurd(In.vals(Fl.Val.opq{}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.tup{+x0, +x1, +x2} h1: Empty.absurd(In.vals(Fl.Val.tup{x0, x1, x2}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.ctor{+x0, +x1} h1: Empty.absurd(In.vals(Fl.Val.ctor{x0, x1}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.nat{+x0} h1: Empty.absurd(In.vals(Fl.Val.nat{x0}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.u32{+x0} h1: Empty.absurd(In.vals(Fl.Val.u32{x0}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.word{+x0, +x1} h1: Empty.absurd(In.vals(Fl.Val.word{x0, x1}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.odd{+x0} h1: Empty.absurd(In.vals(Fl.Val.odd{x0}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.fun{+x0, +x1} h1: Empty.absurd(In.vals(Fl.Val.fun{x0, x1}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.exp{+x0, +x1} h1: Empty.absurd(In.vals(Fl.Val.exp{x0, x1}, Sa.Levels.likes(Fl.Val.nil{})), h1)
    case Fl.Val.nil{} Fl.Val.con{+x0, +x1} h1: Empty.absurd(In.vals(Fl.Val.con{x0, x1}, Sa.Levels.likes(Fl.Val.nil{})), h1)

# each of vss is as vs
def Vals.same(+vs: Fl.Val, vss: List<&2, Fl.Val>) -> Data:
  match vss:
    case Nil{}: Unit
    case Con{v, rest}: Gc.And(Sa.Levels.same(vs, v), Vals.same(vs, rest))

def same.with(+x: Fl.Val, +xs: Fl.Val, +y: Fl.Val, +l: Sa.Level.same(x, y), vss: List<&2, Fl.Val>, +tail: List<&2, Fl.Val>, a: Vals.same(xs, vss), b: Vals.same(Fl.Val.con{x, xs}, tail)) -> Vals.same(Fl.Val.con{x, xs}, Sa.Levels.with(y, vss, tail)):
  match vss a:
    case Nil{} _: b
    case Con{+v, +rest} Tuple{a1, a2}: ((l, a1), same.with(x, xs, y, l, rest, tail, a2, b))

def levels.same(vs: Fl.Val) -> Vals.same(vs, Sa.Levels.likes(vs)):
  match vs:
    case Fl.Val.con{+x, +xs}:
      +rest = Sa.Levels.likes(xs)
      +a = {levels.same(xs) : Vals.same(xs, rest)}
      +y = {Fl.Val.con{x, Fl.Val.nil{}} : Fl.Val}
      same.with(x, xs, x, Inl{{==}}, rest, Sa.Levels.with(y, rest, Nil{}), a, same.with(x, xs, y, Inr{{==}}, rest, Nil{}, a, Unit{}))
    case Fl.Val.nil{}: (Unit{}, Unit{})
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.tup{_, _, _}: Unit{}
    case Fl.Val.ctor{_, _}: Unit{}
    case Fl.Val.nat{_}: Unit{}
    case Fl.Val.u32{_}: Unit{}
    case Fl.Val.word{_, _}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}

# All calls
# ---------

def In(+us: Tab(), uss: List<&2, Tab()>) -> Data:
  match uss:
    case Nil{}: Empty
    case Con{v, rest}: Gc.Alt({v == us : Tab()}, In(us, rest))

def works.tail(+us: Tab(), +k: U32, +o: Pa.Offer, uss: List<&2, Tab()>, +tail: List<&2, Tab()>, h: In(us, tail)) -> In(us, Sa.Works.with(k, o, uss, tail)):
  match uss:
    case Nil{}: h
    case Con{_, +rest}: Inr{works.tail(us, k, o, rest, tail, h)}

def works.with(+us: Tab(), +k: U32, +o: Pa.Offer, uss: List<&2, Tab()>, +tail: List<&2, Tab()>, h: In(us, uss)) -> In(Con{Ro.Row{k, o}, us}, Sa.Works.with(k, o, uss, tail)):
  match uss h:
    case Nil{} h1: Empty.absurd(In(Con{Ro.Row{k, o}, us}, tail), h1)
    case Con{+v, +rest} Inl{+e}: Inl{Equal.cong(Tab(), Tab(), z => Con{Ro.Row{k, o}, z}, v, us, e)}
    case Con{+v, +rest} Inr{h1}: Inr{works.with(us, k, o, rest, tail, h1)}

def works.each(+k: U32, +f: Nt.Fn, +hs: Nc.Holes(), vss: List<&2, Fl.Val>, +uss: List<&2, Tab()>, +ws: Fl.Val, +us: Tab(), hv: In.vals(ws, vss), +hu: In(us, uss)) -> In(Con{Ro.Row{k, Pa.Offer{f, ws, hs}}, us}, Sa.Works.each(k, f, hs, vss, uss)):
  match vss hv:
    case Nil{} h1: Empty.absurd(In(Con{Ro.Row{k, Pa.Offer{f, ws, hs}}, us}, Nil{}), h1)
    case Con{+v, +rest} Inl{+e}:
      %e : In(Con{Ro.Row{k, Pa.Offer{f, _, hs}}, us}, Sa.Works.each(k, f, hs, Con{v, rest}, uss))
      works.with(us, k, Pa.Offer{f, v, hs}, uss, Sa.Works.each(k, f, hs, rest, uss), hu)
    case Con{+v, +rest} Inr{h1}: works.tail(Con{Ro.Row{k, Pa.Offer{f, ws, hs}}, us}, k, Pa.Offer{f, v, hs}, uss, Sa.Works.each(k, f, hs, rest, uss), works.each(k, f, hs, rest, uss, ws, us, h1, hu))

# FACT: all us that are as work are in the list
def likes.in(work: Tab(), us: Tab(), h: Sa.Works.same(work, us)) -> In(us, Sa.Works.likes(work)):
  match work us h:
    case Nil{} Nil{} _: Inl{{==}}
    case Con{Ro.Row{+k, Pa.Offer{+f, +vs, +hs}}, +rest} Con{Ro.Row{+j, Pa.Offer{+g, +ws, +ks}}, +more} Tuple{+ek, Tuple{Tuple{+ef, Tuple{+eh, lv}}, h1}}:
      %ek : In(Con{Ro.Row{_, Pa.Offer{g, ws, ks}}, more}, Sa.Works.likes(Con{Ro.Row{k, Pa.Offer{f, vs, hs}}, rest}))
      %ef : In(Con{Ro.Row{k, Pa.Offer{_, ws, ks}}, more}, Sa.Works.likes(Con{Ro.Row{k, Pa.Offer{f, vs, hs}}, rest}))
      %eh : In(Con{Ro.Row{k, Pa.Offer{f, ws, _}}, more}, Sa.Works.likes(Con{Ro.Row{k, Pa.Offer{f, vs, hs}}, rest}))
      works.each(k, f, hs, Sa.Levels.likes(vs), Sa.Works.likes(rest), ws, more, levels.in(vs, ws, lv), likes.in(rest, more, h1))
    case Nil{} Con{+x, +more} h1: Empty.absurd(In(Con{x, more}, [Nil{}]), h1)
    case Con{Ro.Row{+k, +o}, +rest} Nil{} h1: Empty.absurd(In(Nil{}, Sa.Works.likes(Con{Ro.Row{k, o}, rest})), h1)

# FACT: what holds for the list holds for each of them
def all.at(uss: List<&2, Tab()>, +us: Tab(), +r: Sa.Role, +t: Ro.Talk, +st: Nt.State, h: In(us, uss), a: Sa.Work.all(uss, r, t, st)) -> Gc.Alt(Sa.Works.wrong(r, us), Sa.Work.is_at(r, t, st, us)):
  match uss h a:
    case Nil{} h1 _: Empty.absurd(Gc.Alt(Sa.Works.wrong(r, us), Sa.Work.is_at(r, t, st, us)), h1)
    case Con{+v, +rest} Inl{+e} Tuple{a1, _}: (%e : Gc.Alt(Sa.Works.wrong(r, _), Sa.Work.is_at(r, t, st, _)); a1)
    case Con{+v, +rest} Inr{h1} Tuple{_, a2}: all.at(rest, us, r, t, st, h1, a2)

# each of uss is as work
def Sames(+work: Tab(), uss: List<&2, Tab()>) -> Data:
  match uss:
    case Nil{}: Unit
    case Con{us, rest}: Gc.And(Sa.Works.same(work, us), Sames(work, rest))

def sames.with(+k: U32, +o: Pa.Offer, +u: Pa.Offer, +rest: Tab(), +l: Sa.Offer.same(o, u), uss: List<&2, Tab()>, +tail: List<&2, Tab()>, a: Sames(rest, uss), b: Sames(Con{Ro.Row{k, o}, rest}, tail)) -> Sames(Con{Ro.Row{k, o}, rest}, Sa.Works.with(k, u, uss, tail)):
  match uss a:
    case Nil{} _: b
    case Con{+v, +more} Tuple{a1, a2}: (({==}, (l, a1)), sames.with(k, o, u, rest, l, more, tail, a2, b))

def sames.each(+k: U32, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +rest: Tab(), vss: List<&2, Fl.Val>, +uss: List<&2, Tab()>, v: Vals.same(vs, vss), +a: Sames(rest, uss)) -> Sames(Con{Ro.Row{k, Pa.Offer{f, vs, hs}}, rest}, Sa.Works.each(k, f, hs, vss, uss)):
  match vss v:
    case Nil{} _: Unit{}
    case Con{+w, +more} Tuple{+v1, v2}: sames.with(k, Pa.Offer{f, vs, hs}, Pa.Offer{f, w, hs}, rest, ({==}, ({==}, v1)), uss, Sa.Works.each(k, f, hs, more, uss), a, sames.each(k, f, vs, hs, rest, more, uss, v2, a))

# FACT: only such ones are in the list
def likes.same(work: Tab()) -> Sames(work, Sa.Works.likes(work)):
  match work:
    case Nil{}: (Unit{}, Unit{})
    case Con{Ro.Row{+k, Pa.Offer{+f, +vs, +hs}}, +rest}: sames.each(k, f, vs, hs, rest, Sa.Levels.likes(vs), Sa.Works.likes(rest), levels.same(vs), likes.same(rest))

# Where the calls come from
# -------------------------

# u is a call that the run has itself
def Own(+run: Ro.Run, +u: Pa.Offer) -> Data:
  Hp.Ex(Pa.Offer, o => Sa.Offer.stands(run, o, u))

# what one list has for a ticket, the other one has too, or the run has it itself
def Got(+run: Ro.Run, m: Maybe<&2, Pa.Offer>, +n: Maybe<&2, Pa.Offer>) -> Data:
  match m:
    case None{}: Unit
    case Some{+o}: Gc.Alt({n == Some{o} : Maybe<&2, Pa.Offer>}, Own(run, o))

def Get(+us: Tab(), +k: U32) -> Maybe<&2, Pa.Offer>:
  Ro.Table.get(~Pa.Offer, us, k)

def At(+run: Ro.Run, +us: Tab(), +ws: Tab(), +k: U32) -> Data:
  Got(run, Get(us, k), Get(ws, k))

# for the tickets of the rows
def From.on(rows: Tab(), +run: Ro.Run, +us: Tab(), +ws: Tab()) -> Data:
  match rows:
    case Nil{}: Unit
    case Con{Ro.Row{+k, _}, rest}: Gc.And(At(run, us, ws, k), From.on(rest, run, us, ws))

# each call of us is one of ws, or one that the run has itself
def From(+run: Ro.Run, +us: Tab(), +ws: Tab()) -> Data:
  From.on(us, run, us, ws)

def got.none(+run: Ro.Run, +m: Maybe<&2, Pa.Offer>, +n: Maybe<&2, Pa.Offer>, +e: {m == None{} : Maybe<&2, Pa.Offer>}) -> Got(run, m, n):
  %Equal.sym(Maybe<&2, Pa.Offer>, m, None{}, e) : Got(run, _, n)
  Unit{}

def find.if(b: Bool, +i: U32, +k: U32, +e: {U32.is_eq(i, k) == b : Bool}, +o: Pa.Offer, +rest: Tab(), +run: Ro.Run, +us: Tab(), +ws: Tab(), +m: Maybe<&2, Pa.Offer>, +em: {m == Bool.pick(Maybe<&2, Pa.Offer>, b, Some{o}, Get(rest, k)) : Maybe<&2, Pa.Offer>}, +a: At(run, us, ws, i), more: {m == Get(rest, k) : Maybe<&2, Pa.Offer>} -> At(run, us, ws, k)) -> At(run, us, ws, k):
  match b e em:
    case True{} +e1 _: (%Np.eq.of(i, k, e1) : At(run, us, ws, _); a)
    case False{} _ em1: more(em1)

def find(rows: Tab(), +k: U32, +run: Ro.Run, +us: Tab(), +ws: Tab(), h: From.on(rows, run, us, ws), +e: {Get(us, k) == Get(rows, k) : Maybe<&2, Pa.Offer>}) -> At(run, us, ws, k):
  match rows h e:
    case Nil{} _ e1: got.none(run, Get(us, k), Get(ws, k), e1)
    case Con{Ro.Row{+i, +o}, +rest} Tuple{+a, +h1} +e1: find.if(U32.is_eq(i, k), i, k, {==}, o, rest, run, us, ws, Get(us, k), e1, a, e2 => find(rest, k, run, us, ws, h1, e2))

# FACT: so it is for each ticket
def from.at(+run: Ro.Run, +us: Tab(), +ws: Tab(), +k: U32, h: From(run, us, ws)) -> At(run, us, ws, k):
  find(us, k, run, us, ws, h, {==})

def got.refl(+run: Ro.Run, m: Maybe<&2, Pa.Offer>) -> Got(run, m, m):
  match m:
    case None{}: Unit{}
    case Some{+o}: Inl{{==}}

def from.refl(rows: Tab(), +run: Ro.Run, +us: Tab()) -> From.on(rows, run, us, us):
  match rows:
    case Nil{}: Unit{}
    case Con{Ro.Row{+k, _}, +rest}: (got.refl(run, Get(us, k)), from.refl(rest, run, us))

# A ticket that goes
# ------------------

def Del(+us: Tab(), +k: U32) -> Tab():
  Ro.Table.del(~Pa.Offer, us, k)

# the call for the ticket is one that the run has itself
def Mine(+run: Ro.Run, m: Maybe<&2, Pa.Offer>) -> Data:
  match m:
    case None{}: Unit
    case Some{o}: Own(run, o)

# a list for work that is us without the ticket k
def Back(+run: Ro.Run, +work: Tab(), +k: U32, +us: Tab()) -> Data:
  Hp.Ex(Tab(), v => Gc.And(Sa.Works.same(work, v), Gc.And({Del(v, k) == us : Tab()}, Mine(run, Get(v, k)))))

def gone(+run: Ro.Run, +j: U32, +o: Pa.Offer, +u: Pa.Offer, +rest: Tab(), +k: U32, +us: Tab(), +e: {U32.is_eq(j, k) == True{} : Bool}, +s: Sa.Offer.stands(run, o, u), h: Back(run, rest, k, us)) -> Back(run, Con{Ro.Row{j, o}, rest}, k, us):
  (+v, (+a, (+d, _))) = h
  (Con{Ro.Row{j, u}, v}, (({==}, (Re.stands.like(run, o, u, s), a)), ((%Equal.sym(Bool, U32.is_eq(j, k), True{}, e) : {Ro.Row.unless(Pa.Offer, _, Ro.Row{j, u}, Del(v, k)) == us : Tab()}; d), (%Equal.sym(Bool, U32.is_eq(j, k), True{}, e) : Mine(run, Bool.pick(Maybe<&2, Pa.Offer>, _, Some{u}, Get(v, k))); (o, s)))))

def stays(+run: Ro.Run, +j: U32, +i: U32, +ei: {j == i : U32}, +o: Pa.Offer, +u: Pa.Offer, +l: Sa.Offer.same(o, u), +rest: Tab(), +k: U32, +us: Tab(), +e: {U32.is_eq(j, k) == False{} : Bool}, h: Back(run, rest, k, us)) -> Back(run, Con{Ro.Row{j, o}, rest}, k, Con{Ro.Row{i, u}, us}):
  (+v, (+a, (+d, +m))) = h
  %ei : Back(run, Con{Ro.Row{j, o}, rest}, k, Con{Ro.Row{_, u}, us})
  (Con{Ro.Row{j, u}, v}, (({==}, (l, a)), ((%Equal.sym(Bool, U32.is_eq(j, k), False{}, e) : {Ro.Row.unless(Pa.Offer, _, Ro.Row{j, u}, Del(v, k)) == Con{Ro.Row{j, u}, us} : Tab()}; Equal.cong(Tab(), Tab(), z => Con{Ro.Row{j, u}, z}, Del(v, k), us, d)),
    (%Equal.sym(Bool, U32.is_eq(j, k), False{}, e) : Mine(run, Bool.pick(Maybe<&2, Pa.Offer>, _, Some{u}, Get(v, k))); m))))

def back.nil(+run: Ro.Run, +k: U32, us: Tab(), h: Sa.Works.same(Nil{}, us)) -> Gc.And({Del(us, k) == us : Tab()}, Mine(run, Get(us, k))):
  match us h:
    case Nil{} _: ({==}, Unit{})
    case Con{+x, +more} h1: Empty.absurd(Gc.And({Del(Con{x, more}, k) == Con{x, more} : Tab()}, Mine(run, Get(Con{x, more}, k))), h1)

def back.if(b: Bool, +run: Ro.Run, +j: U32, +o: Pa.Offer, +rest: Tab(), +k: U32, us: Tab(), +e: {U32.is_eq(j, k) == b : Bool}, own: Hp.Ex(Pa.Offer, u => Sa.Offer.stands(run, o, u)),
  h: Sa.Works.same(Ro.Row.unless(Pa.Offer, b, Ro.Row{j, o}, Del(rest, k)), us), more: @+v: Tab() -> Sa.Works.same(Del(rest, k), v) -> Back(run, rest, k, v)) -> Back(run, Con{Ro.Row{j, o}, rest}, k, us):
  match b us e own h:
    case True{} +us1 +e1 Tuple{+u, +s} h1: gone(run, j, o, u, rest, k, us1, e1, s, more(us1)(h1))
    case False{} Nil{} _ _ h1: Empty.absurd(Back(run, Con{Ro.Row{j, o}, rest}, k, Nil{}), h1)
    case False{} Con{Ro.Row{+i, +u}, +us1} +e1 _ Tuple{+ei, Tuple{+l, h1}}: stays(run, j, i, ei, o, u, l, rest, k, us1, e1, more(us1)(h1))

# FACT: there is one
def back(work: Tab(), +run: Ro.Run, +k: U32, +us: Tab(), st: Sa.Works.stand(run, work), h: Sa.Works.same(Del(work, k), us)) -> Back(run, work, k, us):
  match work st h:
    case Nil{} _ +h1: (us, (h1, back.nil(run, k, us, h1)))
    case Con{Ro.Row{+j, +o}, +rest} Tuple{own, +st1} h1: back.if(U32.is_eq(j, k), run, j, o, rest, k, us, {==}, own, h1, v => h2 => back(rest, run, k, v, st1, h2))

# What a command does
# -------------------

def Claims() -> Data:
  List<&2, Ro.Claim>

def Put(+us: Tab(), +k: U32, +o: Pa.Offer) -> Tab():
  Ro.Table.put(~Pa.Offer, us, k, o)

# w: the calls before it, w2: those after it, cs: what it claims
def Moved(+w: Tab(), +w2: Tab(), +cs: Claims()) -> Data:
  Gc.Alt({w2 == w : Tab()}, Gc.Alt(Hp.Ex(U32, k => {w2 == Del(w, k) : Tab()}), Hp.Ex(U32, k => Hp.Ex(Pa.Offer, o => Gc.And({w2 == Put(w, k, o) : Tab()}, {cs == [Ro.Claim.real{o}] : Claims()})))))
