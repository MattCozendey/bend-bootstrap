# What a lane shows, by what the state says of it
# ==============================================
#
# The lane l has a task, or it is free, or it is gone. In each case Report shows offers of its task, and it says that the lane is free only when no task has it.

import Base
import ./lanes_sees.bend as Se
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_boards.bend as Bo
import ./lanes_still_lane.bend as L0
import ./lanes_end_lead.bend as Le
import ./lanes_end_ids.bend as Id
import ./lanes_end_offers.bend as Of
import ./lanes_end_step.bend as St
import ./lanes_end_report.bend as Er

def Tasks() -> Data:
  List<&2, S.Task>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# The words that the lane saved
# -----------------------------

# the values that Report has: as in Er.Rep
type Sees is Data:
  Sees{me: U32, as: U32, rp: U32, k: Nat, sp: U32, w: Y.Recs, wk: U32, fl: U32, ep: U32, p: U32}

# they are the words of the slice v. k: the first entry that can be an offer
def Has(+v: Mm.Buffers, +two: Nat, z: Sees) -> Data:
  match z:
    case Sees{_, _, +rp, +k, +sp, +w, +wk, +fl, +ep, _}:
      Gc.And(Gc.And(Gc.Le(k, 9n), Id.Eight(v, two, w)), Gc.And(Gc.And(S.Link.is(v, two, 17, wk), Gc.And(S.Link.is(v, two, G.At.full(), fl), S.Link.is(v, two, G.At.epoch(), ep))),
        Gc.And(S.Link.is(v, two, G.At.made(), Y.Rec(w, 11n)), Gc.And(S.Link.is(v, two, 44, U32.from_nat(k)), Gc.And(S.Link.is(v, two, 45, rp), S.Link.is(v, two, 22, sp))))))

def Rep.sees(r: Er.Rep) -> Sees:
  match r:
    case Er.Rep{_, +me, +as, +rp, +k, +sp, _, +w, +wk, +fl, +ep, _, _, _, _, _, _, +p}:
      Sees{me, as, rp, Y.Skip(w, k, rp), sp, w, wk, fl, ep, p}

def Rep.k(r: Er.Rep) -> Nat:
  match r:
    case Er.Rep{_, _, _, _, k, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      k

def skip.few(b: Bool, +k: Nat, +h: Gc.Le(k, 8n)) -> Gc.Le(Bool.pick(Nat, b, 1n+k, k), 9n):
  match b:
    case True{}:
      h
    case False{}:
      K.le.succ(k, 8n, h)

# the own words of the lane, as its variables say them
def Rep.own(r: Er.Rep, +en: U32, +jo: U32, +rd: U32) -> St.Own:
  match r:
    case Er.Rep{_, _, _, +rp, +k, +sp, _, +w, _, _, _, _, _, _, _, _, _, _}:
      St.Own{rp, en, jo, sp, U32.from_nat(Y.Skip(w, k, rp)), rd}

# LEMMA: every view of the slice has them
def sees(r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(yb, l, two, v), +hk: Gc.Le(Rep.k(r), 8n), +al: V.All(Er.Rep.cells(r), Areas(two), Ln.Start(l, two), yb), +ow: V.All(St.Own.cells(Rep.own(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb)) -> Has(v, two, Rep.sees(r)):
  match r hk al ow:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, Y.Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11}, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +hk +al +ow:
      +w = {Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11} : Y.Recs}
      +q = {Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4) : V.Cells()}
      +f = {U32.from_nat(Y.Skip(w, k, rp)) : U32}
      +j = {St.Own.cells(St.Own{rp, en, jo, sp, f, rd}, Nil{}) : V.Cells()}
      +h = Ln.Halves(two)
      +e = Ln.halves(two)
      ((skip.few((U32.is_lt(U32.from_nat(k), rp) && U32.is_lt(U32.from_nat(k), 8)) && U32.is_eq(Y.Rec(w, k), 0), k, hk), (Ln.link(q, yb, two, l, h, v, 64n, w0, e, sm, vw, {==}, al, {==}), (Ln.link(q, yb, two, l, h, v, 66n, w1, e, sm, vw, {==}, al, {==}), (Ln.link(q, yb, two, l, h, v, 68n, w2, e, sm, vw, {==}, al, {==}), (Ln.link(q, yb, two, l, h, v, 70n, w3, e, sm, vw, {==}, al, {==}), (Ln.link(q, yb, two, l, h, v, 72n, w4, e, sm, vw, {==}, al, {==}), (Ln.link(q, yb, two, l, h, v, 74n, w5, e, sm, vw, {==}, al, {==}), (Ln.link(q, yb, two, l, h, v, 76n, w6, e, sm, vw, {==}, al, {==}), Ln.link(q, yb, two, l, h, v, 78n, w7, e, sm, vw, {==}, al, {==}))))))))),
        ((Ln.link(q, yb, two, l, h, v, 17n, wk, e, sm, vw, {==}, al, {==}), (Ln.link(q, yb, two, l, h, v, 87n, fl, e, sm, vw, {==}, al, {==}), Ln.link(q, yb, two, l, h, v, 47n, ep, e, sm, vw, {==}, al, {==}))), (Ln.link(q, yb, two, l, h, v, 86n, w11, e, sm, vw, {==}, al, {==}), (Ln.link(j, yb, two, l, h, v, 44n, f, e, sm, vw, {==}, ow, {==}), (Ln.link(j, yb, two, l, h, v, 45n, rp, e, sm, vw, {==}, ow, {==}), Ln.link(j, yb, two, l, h, v, 22n, sp, e, sm, vw, {==}, ow, {==}))))))

# What the board says
# -------------------

def Is.free(z: Sees) -> Bool:
  match z:
    case Sees{+me, +as, _, _, _, _, +wk, +fl, _, +p}:
      Y.Free(me, as, wk, fl, p)

# the offers ids are the first ones of xs
def Gives(z: Sees, +xs: Le.Ids()) -> Data:
  match z:
    case Sees{_, _, +rp, +k, +sp, +w, _, _, _, _}:
      Hp.Ex(Le.Ids(), ids => Gc.And(Of.Shows(w, k, rp, sp, ids), S.Nats.start(ids, xs)))

# as S.Board.ids.fine says it
def Tells(+z: Sees, +ts: Tasks(), +l: Nat) -> Data:
  Gc.And(Gives(z, S.Tasks.offers(ts, l)), Gc.Alt({Is.free(z) == False{} : Bool}, S.Yes(Bool.not(S.Nats.has(S.Tasks.lanes(ts), l)))))

def start.app(+ids: Le.Ids(), +xs: Le.Ids(), +ys: Le.Ids(), h: S.Nats.start(ids, xs)) -> S.Nats.start(ids, List.append(&2, Nat, xs, ys)):
  match h:
    case (+zs, +e):
      (List.append(&2, Nat, zs, ys), (%Equal.sym(Le.Ids(), xs, List.append(&2, Nat, ids, zs), e) : {List.append(&2, Nat, _, ys) == List.append(&2, Nat, ids, List.append(&2, Nat, zs, ys)) : Le.Ids()}; K.app.assoc(Nat, ids, zs, ys)))

def gives.app(z: Sees, +xs: Le.Ids(), +ys: Le.Ids(), h: Gives(z, xs)) -> Gives(z, List.append(&2, Nat, xs, ys)):
  match z h:
    case Sees{_, _, _, _, _, _, _, _, _, _} Tuple{+ids, Tuple{a, s}}:
      (ids, (a, start.app(ids, xs, ys, s)))

# a lane that offers nothing
def gives.none(z: Sees, +v: Mm.Buffers, +two: Nat, +xs: Le.Ids(), h: Has(v, two, z), no: N.Offers.none(two, v)) -> Gives(z, xs):
  match z h:
    case Sees{+me, +as, +rp, +k, +sp, +w, +wk, +fl, +ep, +p} Tuple{Tuple{+hk, _}, Tuple{_, Tuple{_, Tuple{+a, Tuple{+b, _}}}}}:
      (Nil{}, (Of.none(w, k, rp, sp, v, two, hk, a, b, no), (xs, {==})))

# a lane with the entries es, behind its own work
def gives.some(z: Sees, +v: Mm.Buffers, +two: Nat, +o: Nat, +es: Le.Es(), +c: S.Cells, +so: Id.Notes.some(N.Cells.notes(c)), h: Has(v, two, z), re: S.Records.at(es, c), +ct: N.Entries.count(v, two, o, es), ho: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(o))))) -> Gives(z, S.Entries.open(es)):
  match z h ct:
    case Sees{+me, +as, +rp, +k, +sp, +w, +wk, +fl, +ep, +p} Tuple{Tuple{+hk, +e}, Tuple{_, Tuple{_, Tuple{+a, Tuple{+b, _}}}}} Tuple{+ds, Tuple{+os, Tuple{+x1, Tuple{+x2, Tuple{+x3, Tuple{+x4, +x5}}}}}}:
      Of.entries(w, k, rp, sp, v, two, o, es, hk, a, b, Id.reads(es, o, c, v, two, w, x4, so, e, re, ho), (ds, (os, (x1, (x2, (x3, (x4, x5)))))))

# Whether it is free
# ------------------

# it works, or it waits
def busy(z: Sees, +v: Mm.Buffers, +two: Nat, +x: U32, +ne: {U32.is_eq(x, 0) == False{} : Bool}, h: Has(v, two, z), a: S.Link.is(v, two, 17, x)) -> {Is.free(z) == False{} : Bool}:
  match z h:
    case Sees{+me, +as, +rp, +k, +sp, +w, +wk, +fl, +ep, +p} Tuple{_, Tuple{Tuple{b, _}, _}}:
      +i = U32.is_ne(U32.or(me, as), 0)
      %Equal.sym(U32, wk, x, Id.link.one(v, two, 17, wk, x, b, a)) : {Y.Free(me, as, _, fl, p) == False{} : Bool}
      %Equal.sym(Bool, U32.is_eq(x, 0), False{}, ne) : {i && ((_ && (U32.is_eq(me, 0) || U32.is_eq(fl, 0))) && U32.is_lt(me, U32.add(U32.and(O.Right(p, 16n), 255), 1))) == False{} : Bool}
      K.and.f(i)

def Sees.me(z: Sees) -> U32:
  match z:
    case Sees{me, _, _, _, _, _, _, _, _, _}:
      me

def Sees.as(z: Sees) -> U32:
  match z:
    case Sees{_, as, _, _, _, _, _, _, _, _}:
      as

# the first lane is at its place
def home(z: Sees, e: {Sees.me(z) == 0 : U32}, f: {Sees.as(z) == 0 : U32}) -> {Is.free(z) == False{} : Bool}:
  match z e f:
    case Sees{+me, +as, +rp, +k, +sp, +w, +wk, +fl, +ep, +p} e f:
      %Equal.sym(U32, me, 0, e) : {Y.Free(_, as, wk, fl, p) == False{} : Bool}
      %Equal.sym(U32, as, 0, f) : {Y.Free(0, _, wk, fl, p) == False{} : Bool}
      {==}

# A lane with a task
# ------------------

# the word 119 is the variable of the lane: the first lane has parked its place there
def Place(+l: Nat, +v: Mm.Buffers, +two: Nat, +z: Sees) -> Data:
  Gc.And({Sees.me(z) == Gr.U(l) : U32}, Gc.Alt(Gc.Le(1n, l), S.Link.is(v, two, G.At.park(), Sees.as(z))))

# only the first lane has the task of the program
def Rooted(u: S.Task) -> Data:
  match u:
    case S.Task{None{}, S.Hand.runs{l}, _, _}:
      {l == 0n : Nat}
    case _:
      Unit

def root.free(+l: Nat, +v: Mm.Buffers, +two: Nat, +z: Sees, h: Place(l, v, two, z), +e: {l == 0n : Nat}, a: S.Link.is(v, two, G.At.park(), 0)) -> {Is.free(z) == False{} : Bool}:
  match h:
    case (m, Inl{x}):
      K.ff({Is.free(z) == False{} : Bool}, (%e : Gc.Le(1n, _); x))
    case (m, Inr{x}):
      home(z, (%e : {Sees.me(z) == Gr.U(_) : U32}; m), Id.link.one(v, two, G.At.park(), Sees.as(z), 0, x, a))

def runs.free(own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Le.Es(), +v: Mm.Buffers, +two: Nat, +z: Sees, h: Has(v, two, z), hp: Place(l, v, two, z), ro: Rooted(S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}), a: S.Link.is(v, two, 17, S.Doing(l, own)), b: N.Own.place(own, v, two)) -> {Is.free(z) == False{} : Bool}:
  match own ro a b:
    case None{} ro _ b:
      root.free(l, v, two, z, hp, ro, b)
    case Some{+o} _ a _:
      busy(z, v, two, 1, {==}, h, a)

def words.of(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: Le.Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, cs: S.Cells, +s: S.Space, h: N.Task.words(own, c, w, es, xs, ys, v, two, cs, s)) -> Gc.And(N.Entries.count(v, two, S.Own.count(own), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{_, Tuple{_, Tuple{b, _}}}}:
      (a, b)

def goes.words(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.goes(g, l, own, c, es, cs, p, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match g h:
    case N.Prog{_, _, _, _, +two, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, b3}}}}}}}}}}}}}}}}}}}}}}:
      words.of(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p, b3)

def comes.words(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.comes(g, l, own, c, es, cs, p, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match g h:
    case N.Prog{_, _, _, _, +two, _} Tuple{Tuple{_, Tuple{+e1, +e2}}, Tuple{+x, Tuple{+o, Tuple{+j, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, a7}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(_))))))
      %Equal.sym(Le.Es(), es, Nil{}, e2) : Gc.And(N.Entries.count(v, two, 0n, _), S.Offers.at(_, v, two, Gr.U(64n)))
      words.of(None{}, c, k, Nil{}, Nil{}, Nil{}, v, two, cs, p, a7)

def gathers.words(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(None{}, g, l, own, c, es, cs, p, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match g h:
    case N.Prog{_, _, _, _, +two, _} Tuple{Tuple{_, +e1}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(_))))))
      words.of(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), p, a)

def either.words(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: Gc.Alt(N.Lane.goes(g, l, own, c, es, cs, p, v), Gc.Alt(N.Lane.comes(g, l, own, c, es, cs, p, v), N.Lane.gathers.far(None{}, g, l, own, c, es, cs, p, v)))) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match h:
    case Inl{a}:
      goes.words(g, l, own, c, es, cs, p, v, a)
    case Inr{Inl{a}}:
      comes.words(g, l, own, c, es, cs, p, v, a)
    case Inr{Inr{a}}:
      gathers.words(g, l, own, c, es, cs, p, v, a)

# the board of the lane l, for this one task
def One(+z: Sees, +u: S.Task, +l: Nat) -> Data:
  Gc.And(Gives(z, S.Task.offers(u, l)), {Is.free(z) == False{} : Bool})

def All.see(+l: Nat, +two: Nat, +yb: Mm.Buffers, +z: Sees) -> Type:
  @+v: Mm.Buffers -> S.View.of(yb, l, two, v) -> Gc.And(Has(v, two, z), Place(l, v, two, z))

def runs.more(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +v: Mm.Buffers, +z: Sees, +so: Id.Notes.some(N.Cells.notes(cs)), re: S.Records.at(es, cs), ro: Rooted(S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}), a: S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), b: N.Own.place(own, v, N.Prog.two(g)),
  s: Gc.And(Has(v, N.Prog.two(g), z), Place(l, v, N.Prog.two(g), z)), w: Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))))) -> Gc.And(Gives(z, S.Entries.open(es)), {Is.free(z) == False{} : Bool}):
  match s w:
    case Tuple{+h, hp} Tuple{+ct, ho}:
      (gives.some(z, v, N.Prog.two(g), S.Own.count(own), es, cs, so, h, re, ct, ho), runs.free(own, l, c, es, v, N.Prog.two(g), z, h, hp, ro, a, b))

def runs.at(+g: N.Prog, +e: U32, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +z: Sees, +so: Id.Notes.some(N.Cells.notes(cs)), see: All.see(l, N.Prog.two(g), yb, z), ro: Rooted(S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}), h: N.Task.goes(g, e, said, cs, yb, S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es})) -> Gc.And(Gives(z, S.Entries.open(es)), {Is.free(z) == False{} : Bool}):
  match h:
    case (re, (+v, (vw, (_, ((a, (b, _)), (+p, (_, w))))))):
      runs.more(g, l, own, c, es, cs, v, z, so, re, ro, a, b, see(v)(vw), either.words(g, l, own, c, es, cs, p, v, w))

def none.of(+k: Nat, +v: Mm.Buffers, +two: Nat, +h: Gc.Le(k, 8n), a: S.Link.is(v, two, 44, Gr.U(k)), b: S.Link.is(v, two, 45, Gr.U(k))) -> N.Offers.none(two, v):
  (Gr.U(k), (Gr.U(k), (a, (b, (K.le.refl(U32.to_nat(Gr.U(k))), (%Nu.u32.from(k) : Gc.Le(U32.to_nat(_), 8n); %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, Of.back(k, K.le.succ(k, 8n, h))) : Gc.Le(_, 8n); h))))))

def leaves.more(+two: Nat, +l: Nat, +v: Mm.Buffers, +z: Sees, +no: N.Offers.none(two, v), a: S.Link.is(v, two, 17, 4), s: Gc.And(Has(v, two, z), Place(l, v, two, z))) -> Gc.And(Gives(z, Nil{}), {Is.free(z) == False{} : Bool}):
  match s:
    case (+h, _):
      (gives.none(z, v, two, Nil{}, h, no), busy(z, v, two, 4, {==}, h, a))

def leaves.none(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Le.Es(), +q: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.leaves(g, l, own, es, q, fs, id, cs, p, v)) -> Gc.And(S.Link.is(v, N.Prog.two(g), 17, 4), N.Offers.none(N.Prog.two(g), v)):
  match h:
    case Tuple{_, Tuple{_, Tuple{+x, Tuple{+o, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{Tuple{a5, _}, Tuple{a6, Tuple{Tuple{a7, Tuple{+a8, +a9}}, Tuple{Tuple{Tuple{+le, _}, _}, _}}}}}}}}}}}}:
      +k = {Nat.add(S.Own.count(own), 1n+L0.Len(es)) : Nat}
      (a5, none.of(k, v, N.Prog.two(g), (%Equal.sym(Nat, k, 1n+Nat.add(S.Own.count(own), L0.Len(es)), K.add.succ(S.Own.count(own), L0.Len(es))) : Gc.Le(_, 8n); le), a8, a9))

def leaves.then(+two: Nat, +l: Nat, +v: Mm.Buffers, +z: Sees, s: Gc.And(Has(v, two, z), Place(l, v, two, z)), h: Gc.And(S.Link.is(v, two, 17, 4), N.Offers.none(two, v))) -> Gc.And(Gives(z, Nil{}), {Is.free(z) == False{} : Bool}):
  match h:
    case (a, +no):
      leaves.more(two, l, v, z, no, a, s)

def leaves.at(+g: N.Prog, +b: U32, +e: U32, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +z: Sees, see: All.see(l, N.Prog.two(g), yb, z), h: N.Task.leaves(g, b, e, said, cs, yb, S.Task{own, S.Hand.leaves{l}, pt, es})) -> Gc.And(Gives(z, Nil{}), {Is.free(z) == False{} : Bool}):
  match pt h:
    case S.Point.waits{+id, +o, +r, +fs} Tuple{_, Tuple{_, Tuple{+v, Tuple{vw, Tuple{_, Tuple{_, Tuple{+p, Tuple{_, w}}}}}}}}:
      leaves.then(N.Prog.two(g), l, v, z, see(v)(vw), leaves.none(g, l, own, es, r, fs, id, cs, p, v, w))
    case S.Point.call{+c} x:
      Empty.absurd(Gc.And(Gives(z, Nil{}), {Is.free(z) == False{} : Bool}), x)
