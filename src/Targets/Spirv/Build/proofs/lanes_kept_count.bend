# The entries that the lane has in its variables, from the words that it saves
# ============================================================================
#
# The save may pass over one entry: the first one that waits, when it has no record. LEMMA counted: so the variables say of the entries what the saved words say (Counted of ./lanes_jumps.bend). Own.real: the own offer has a place, so the save does not pass over it.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_end_offers.bend as Eo
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_now.bend as N
import ./lanes_pops_turn.bend as Pt
import ./lanes_run_sizes.bend as Ra
import ./lanes_save_counts.bend as Sc
import ./lanes_save_plain.bend as Sp
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_tracks_on.bend as To

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Len(+es: Es()) -> Nat:
  List.length(&2, S.Entry, es)

def On(+xs: Es(), +ys: Es()) -> Es():
  List.append(&2, S.Entry, xs, ys)

# the offer that the lane works for has a place
def Own.real(own: Maybe<&2, S.Own>) -> Data:
  match own:
    case None{}:
      Unit
    case Some{S.Own{+id, _, _}}:
      {U32.is_eq(S.Bytes(id), 0) == False{} : Bool}

# Lists
# -----

def Ends(+ds: Es()) -> Data:
  Gc.Alt({ds == Nil{} : Es()}, Hp.Ex(Es(), i => Hp.Ex(S.Entry, e => {ds == On(i, [e]) : Es()})))

def ends.con(+d: S.Entry, +ds: Es(), h: Ends(ds)) -> Ends(Con{d, ds}):
  match h:
    case Inl{+e}:
      Inr{(Nil{}, (d, Equal.cong(Es(), Es(), xs => Con{d, xs}, ds, Nil{}, e)))}
    case Inr{Tuple{+i, Tuple{+x, +e}}}:
      Inr{(Con{d, i}, (x, Equal.cong(Es(), Es(), xs => Con{d, xs}, ds, On(i, [x]), e)))}

def ends(ds: Es()) -> Ends(ds):
  match ds:
    case Nil{}:
      Inl{{==}}
    case Con{+d, +rest}:
      ends.con(d, rest, ends(rest))

def none(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def open.left(i: Es(), +os: Es(), h: {S.Entries.open(On(i, os)) == Nil{} : List<&2, Nat>}) -> {S.Entries.open(i) == Nil{} : List<&2, Nat>}:
  match i h:
    case Nil{} _:
      {==}
    case Con{S.Entry.closed{_, _}, +rest} h:
      open.left(rest, os, h)
    case Con{S.Entry{+id, _, S.Phase.open{}, _}, +rest} h:
      K.ff({Con{id, S.Entries.open(rest)} == Nil{} : List<&2, Nat>}, (%h : {False{} == none(_) : Bool}; {==}))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +rest} h:
      open.left(rest, os, h)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest} h:
      open.left(rest, os, h)

# One entry back
# --------------

# an entry without a record waits
def waits(e: S.Entry, +os: Es(), +v: Mm.Buffers, +two: Nat, +j: U32, +ids: Sc.Ids(Con{e, os}), +wt: N.Entries.wait(os), +z: S.Link.is(v, two, j, 0), +at: S.Offers.at(Con{e, os}, v, two, j)) -> N.Entries.wait(Con{e, os}):
  match e ids at:
    case S.Entry.closed{_, _} _ _:
      wt
    case S.Entry{+id, +o, +p, +fs} Tuple{+nz, _} Tuple{Tuple{+a, _}, _}:
      +e0 = {To.both(S.Link(v, two, j), S.Bytes(id), 0, a, z) : {S.Bytes(id) == 0 : U32}}
      K.ft(N.Entries.wait(Con{S.Entry{id, o, p, fs}, os}), Equal.trans(Bool, True{}, U32.is_eq(S.Bytes(id), 0), False{}, (%Equal.sym(U32, S.Bytes(id), 0, e0) : {True{} == U32.is_eq(_, 0) : Bool}; {==}), nz))

def own.no(own: Maybe<&2, S.Own>, +f: Nat, +v: Mm.Buffers, +two: Nat, +re: Own.real(own), +ow: S.Own.at(own, v, two), +e: {1n+f == S.Own.count(own) : Nat}, +z: S.Link.is(v, two, Sc.At(f), 0)) -> {False{} == True{} : Bool}:
  match own re ow e:
    case None{} _ _ +e:
      %e : {False{} == Nat.is_eq(_, 0n) : Bool}
      {==}
    case Some{S.Own{+id, _, _}} +nz Tuple{+a, _} +e:
      +f0 = {K.succ.inj(f, 0n, e) : {f == 0n : Nat}}
      +z0 = {(%f0 : S.Link.is(v, two, Sc.At(_), 0); z) : S.Link.is(v, two, Sc.At(0n), 0)}
      +e0 = {To.both(S.Link(v, two, 64), S.Bytes(id), 0, a, z0) : {S.Bytes(id) == 0 : U32}}
      Equal.trans(Bool, False{}, U32.is_eq(S.Bytes(id), 0), True{}, Equal.sym(Bool, U32.is_eq(S.Bytes(id), 0), False{}, nz), (%Equal.sym(U32, S.Bytes(id), 0, e0) : {U32.is_eq(_, 0) == True{} : Bool}; {==}))

# ds: the entries that the saved words count. The last of them has no record
def moved(+own: Maybe<&2, S.Own>, +es: Es(), +ds: Es(), +os: Es(), +f: Nat, +v: Mm.Buffers, +two: Nat, +re: Own.real(own), +ids: Sc.Ids(es), +ow: S.Own.at(own, v, two), +at: S.Offers.at(es, v, two, Sc.At(S.Own.count(own))), +e: {es == On(ds, os) : Es()}, +op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, +wt: N.Entries.wait(os), +a: {1n+f == Nat.add(S.Own.count(own), Len(ds)) : Nat}, +z: S.Link.is(v, two, Sc.At(f), 0), h: Ends(ds)) -> J.Split(own, es, f):
  match h:
    case Inl{+n}:
      +a0 = {(%n : {1n+f == Nat.add(S.Own.count(own), Len(_)) : Nat}; a) : {1n+f == Nat.add(S.Own.count(own), 0n) : Nat}}
      K.ff(J.Split(own, es, f), own.no(own, f, v, two, re, ow, Equal.trans(Nat, 1n+f, Nat.add(S.Own.count(own), 0n), S.Own.count(own), a0, K.add.zero(S.Own.count(own))), z))
    case Inr{Tuple{+i, Tuple{+x, +n}}}:
      +o = S.Own.count(own)
      +e1 = {Equal.trans(Es(), es, On(On(i, [x]), os), On(i, Con{x, os}), (%n : {es == On(_, os) : Es()}; e), Equal.sym(Es(), On(i, Con{x, os}), On(On(i, [x]), os), Sc.snoc(i, x, os))) : {es == On(i, Con{x, os}) : Es()}}
      +a1 = {(%n : {1n+f == Nat.add(o, Len(_)) : Nat}; a) : {1n+f == Nat.add(o, Len(On(i, [x]))) : Nat}}
      +a2 = {(%Sc.snoc.len(i, x) : {1n+f == Nat.add(o, _) : Nat}; a1) : {1n+f == Nat.add(o, 1n+Len(i)) : Nat}}
      +a3 = {K.succ.inj(f, Nat.add(o, Len(i)), Equal.trans(Nat, 1n+f, Nat.add(o, 1n+Len(i)), 1n+Nat.add(o, Len(i)), a2, K.add.succ(o, Len(i)))) : {f == Nat.add(o, Len(i)) : Nat}}
      +at1 = {Sc.back(i, o, Con{x, os}, v, two, (%e1 : S.Offers.at(_, v, two, Sc.At(o)); at)) : S.Offers.at(Con{x, os}, v, two, Sc.At(Nat.add(o, Len(i))))}
      +id1 = {Sc.ids.back(i, Con{x, os}, (%e1 : Sc.Ids(_); ids)) : Sc.Ids(Con{x, os})}
      (i, (Con{x, os}, (e1, (open.left(i, [x], (%n : {S.Entries.open(_) == Nil{} : List<&2, Nat>}; op)), (waits(x, os, v, two, Sc.At(Nat.add(o, Len(i))), id1, wt, (%a3 : S.Link.is(v, two, Sc.At(_), 0); z), at1), a3)))))

# The counts
# ----------

def up(+f: U32, +n: Nat, +e: {f == Gr.U(n) : U32}) -> {U32.add(f, 1) == Gr.U(1n+n) : U32}:
  Equal.trans(U32, U32.add(f, 1), U32.add(Gr.U(n), 1), Gr.U(1n+n), Equal.cong(U32, U32, x => U32.add(x, 1), f, Gr.U(n), e), Pt.next(n))

# the word that the save looked at
def rec(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +f: Nat, +f8: Gc.Le(f, 8n), +sz: So.Sized(two, v), +ef: {T.D(vs, G.Fc()) == Gr.U(f) : U32}, +yes: {So.Over(two, vs, v) == True{} : Bool}) -> S.Link.is(v, two, Sc.At(f), 0):
  +z = {Q.eq.of(So.Rec(two, vs, v), 0, Sc.and.snd(So.Asks(vs), U32.is_eq(So.Rec(two, vs, v), 0), yes)) : {So.Rec(two, vs, v) == 0 : U32}}
  +z1 = {(%ef : {Pw.Val(Me.Read(v, 0, So.At.rec(two, _))) == 0 : U32}; z) : {Pw.Val(Me.Read(v, 0, So.At.rec(two, Gr.U(f)))) == 0 : U32}}
  %Equal.sym(U32, U32.add(Ko.Rel(two), Sc.At(f)), So.At.rec(two, Gr.U(f)), So.rec.link(two, f, f8)) : {Me.Read(v, 0, _) == Some{0} : Mu()}
  %z1 : {Me.Read(v, 0, So.At.rec(two, Gr.U(f))) == Some{_} : Mu()}
  Pw.read.some(v, 0, So.At.rec(two, Gr.U(f)), So.rec.in(two, v, f, f8, sz))

def wide(+n: Nat, +h: Gc.Le(n, 8n)) -> Gc.Le(1n+n, 25n):
  K.le.trans(1n+n, 9n, 25n, h, {==})

def split.by(b: Bool, +own: Maybe<&2, S.Own>, +es: Es(), +ds: Es(), +os: Es(), +f: Nat, +vs: Vs(), +v: Mm.Buffers, +two: Nat, +sz: So.Sized(two, v), +f8: Gc.Le(f, 8n), +d8: Gc.Le(Nat.add(S.Own.count(own), Len(ds)), 8n), +re: Own.real(own), +ids: Sc.Ids(es), +ow: S.Own.at(own, v, two), +at: S.Offers.at(es, v, two, Sc.At(S.Own.count(own))), +e: {es == On(ds, os) : Es()}, +op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, +wt: N.Entries.wait(os),
  +ef: {T.D(vs, G.Fc()) == Gr.U(f) : U32}, +eb: {So.Over(two, vs, v) == b : Bool}, +w8: Gc.Le(f, 25n), +wa: Gc.Le(Nat.add(S.Own.count(own), Len(ds)), 25n), +hb: {Sp.Fc.now(b, T.D(vs, G.Fc())) == Gr.U(Nat.add(S.Own.count(own), Len(ds))) : U32}) -> J.Split(own, es, f):
  match b eb hb:
    case False{} _ +hb:
      (ds, (os, (e, (op, (wt, To.same(f, Nat.add(S.Own.count(own), Len(ds)), w8, wa, Equal.trans(U32, Gr.U(f), T.D(vs, G.Fc()), Gr.U(Nat.add(S.Own.count(own), Len(ds))), Equal.sym(U32, T.D(vs, G.Fc()), Gr.U(f), ef), hb)))))))
    case True{} +eb +hb:
      moved(own, es, ds, os, f, v, two, re, ids, ow, at, e, op, wt, To.same(1n+f, Nat.add(S.Own.count(own), Len(ds)), wide(f, f8), wa, Equal.trans(U32, Gr.U(1n+f), U32.add(T.D(vs, G.Fc()), 1), Gr.U(Nat.add(S.Own.count(own), Len(ds))), Equal.sym(U32, U32.add(T.D(vs, G.Fc()), 1), Gr.U(1n+f), up(T.D(vs, G.Fc()), f, ef)), hb)), rec(two, vs, v, f, f8, sz, ef, eb), ends(ds))

def split(+b: Bool, +own: Maybe<&2, S.Own>, +es: Es(), +ds: Es(), +os: Es(), +f: Nat, +vs: Vs(), +v: Mm.Buffers, +two: Nat, +sz: So.Sized(two, v), +f8: Gc.Le(f, 8n), +d8: Gc.Le(Nat.add(S.Own.count(own), Len(ds)), 8n), +re: Own.real(own), +ids: Sc.Ids(es), +ow: S.Own.at(own, v, two), +at: S.Offers.at(es, v, two, Sc.At(S.Own.count(own))), +e: {es == On(ds, os) : Es()}, +op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, +wt: N.Entries.wait(os),
  +ef: {T.D(vs, G.Fc()) == Gr.U(f) : U32}, +eb: {So.Over(two, vs, v) == b : Bool}, +h: {So.Fc.on(two, vs, v) == Gr.U(Nat.add(S.Own.count(own), Len(ds))) : U32}) -> J.Split(own, es, f):
  +a = Nat.add(S.Own.count(own), Len(ds))
  +w8 = {K.le.trans(f, 8n, 25n, f8, {==}) : Gc.Le(f, 25n)}
  +wa = {K.le.trans(a, 8n, 25n, d8, {==}) : Gc.Le(a, 25n)}
  +hb = {(%eb : {Sp.Fc.now(_, T.D(vs, G.Fc())) == Gr.U(a) : U32}; h) : {Sp.Fc.now(b, T.D(vs, G.Fc())) == Gr.U(a) : U32}}
  split.by(b, own, es, ds, os, f, vs, v, two, sz, f8, d8, re, ids, ow, at, e, op, wt, ef, eb, w8, wa, hb)

# how many of them the lane may offer. o: the offers, c: all entries
def ripe(+o: Nat, +c: Nat, +x: U32, +two: Nat, +u: Mm.Buffers, +c24: Gc.Le(c, 24n), +l20: S.Link.is(u, two, 20, Gr.U(c)), h: Gc.Alt({x == Gr.U(o) : U32}, Gc.And({o == 8n : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(u, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y)))))))) ->
  Hp.Ex(Nat, n => Gc.And({x == Gr.U(n) : U32}, J.Ripe.is(o, c, n))):
  match h:
    case Inl{+e}:
      (o, (e, Inl{{==}}))
    case Inr{Tuple{+e, Tuple{+y, Tuple{+l, Tuple{+a, +b}}}}}:
      +ey = {To.both(S.Link(u, two, 20), y, Gr.U(c), l, l20) : {y == Gr.U(c) : U32}}
      +b1 = {(%ey : S.Yes(U32.is_le(x, _)); b) : S.Yes(U32.is_le(x, Gr.U(c)))}
      (U32.to_nat(x), (Equal.sym(U32, Gr.U(U32.to_nat(x)), x, Ra.as.nat(x)), Inr{(e, (Q.le.nat(8, x, a), (%Fn.to(c, To.low(c, K.le.trans(c, 24n, 25n, c24, {==}))) : Gc.Le(U32.to_nat(x), _); Q.le.nat(x, Gr.U(c), b1))))}))

def counted.at(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +f: Nat, +x: Nat, +xu: U32, +vs: Vs(), +r: Le.Room(vs), +sp: J.Split(own, es, f), +ef: {T.D(vs, G.Fc()) == Gr.U(f) : U32}, +ex: {T.D(vs, G.Ripe()) == xu : U32}, +eu: {xu == Gr.U(x) : U32}, +ri: J.Ripe.is(J.Offered(own, es), c, x)) -> J.Counted(own, es, c, f, vs):
  (sp, (To.has(vs, G.Fc(), Gr.U(f), r, {==}, ef), (x, (To.has(vs, G.Ripe(), Gr.U(x), r, {==}, Equal.trans(U32, T.D(vs, G.Ripe()), xu, Gr.U(x), ex, eu)), ri))))

def Kept(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, k => Gc.And(Gc.And(S.Vars.has(vs, G.Ent(), Gr.U(c)), J.Counted(own, es, c, k, vs)), Gc.And(S.Own.at(own, v, two), S.Offers.at(es, v, two, Sc.At(S.Own.count(own))))))

def kept.of(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +f: Nat, +xu: U32, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +r: Le.Room(vs), +sp: J.Split(own, es, f), +en: {T.D(vs, G.Ent()) == Gr.U(c) : U32}, +ef: {T.D(vs, G.Fc()) == Gr.U(f) : U32}, +ex: {T.D(vs, G.Ripe()) == xu : U32}, +ow: S.Own.at(own, v, two), +at: S.Offers.at(es, v, two, Sc.At(S.Own.count(own))), h: Hp.Ex(Nat, n => Gc.And({xu == Gr.U(n) : U32}, J.Ripe.is(J.Offered(own, es), c, n)))) -> Kept(own, es, c, two, vs, v):
  match h:
    case Tuple{+x, Tuple{+eu, +ri}}:
      (f, ((To.has(vs, G.Ent(), Gr.U(c), r, {==}, en), counted.at(own, es, c, f, x, xu, vs, r, sp, ef, ex, eu, ri)), (ow, at)))

# LEMMA. vu: the slice behind the save, in the buffers bs. c: all entries and frames that the lane watches
def counted(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +r: Le.Room(vs), +w: To.Views(two, vs, v, vu, bs, start), +c24: Gc.Le(c, 24n), +re: Own.real(own), +ids: Sc.Ids(es), +f8: Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n), ct: N.Entries.count(vu, two, S.Own.count(own), es), +l20: S.Link.is(vu, two, 20, Gr.U(c)), +ow: S.Own.at(own, vu, two), +at: S.Offers.at(es, vu, two, Sc.At(S.Own.count(own)))) -> Kept(own, es, c, two, vs, v):
  match ct:
    case Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{+op, Tuple{+wt, Tuple{+h8, Tuple{+l44, Tuple{+x, Tuple{+l45, +rp}}}}}}}}}:
      +o = S.Own.count(own)
      +f = U32.to_nat(T.D(vs, G.Fc()))
      +ef = {Equal.sym(U32, Gr.U(f), T.D(vs, G.Fc()), Ra.as.nat(T.D(vs, G.Fc()))) : {T.D(vs, G.Fc()) == Gr.U(f) : U32}}
      +ow2 = {To.own.back(own, two, vs, v, vu, bs, start, w, ow) : S.Own.at(own, v, two)}
      +at2 = {To.offers.back(es, o, two, vs, v, vu, bs, start, w, h8, at) : S.Offers.at(es, v, two, Sc.At(o))}
      +d8 = {K.le.trans(Nat.add(o, Len(ds)), J.Offered(own, es), 8n, To.most(own, es, Nat.add(o, Len(ds)), (ds, (os, (e, (op, (wt, {==})))))), h8) : Gc.Le(Nat.add(o, Len(ds)), 8n)}
      +sz = {K.p2.fst(So.Sized(two, v), Gc.And(Sl.View(vu, bs, start, Ko.Size(two)), Sl.View(So.Out(two, vs, v), bs, start, Ko.Size(two))), w) : So.Sized(two, v)}
      kept.of(own, es, c, f, x, two, vs, v, r, split(So.Over(two, vs, v), own, es, ds, os, f, vs, v, two, sz, f8, d8, re, ids, ow2, at2, e, op, wt, ef, {==}, To.fc(two, vs, v, vu, bs, start, Gr.U(Nat.add(o, Len(ds))), w, l44)),
        To.ent(two, vs, v, vu, bs, start, Gr.U(c), w, l20), ef, To.ripe(two, vs, v, vu, bs, start, x, w, l45), ow2, at2, ripe(J.Offered(own, es), c, x, two, vu, c24, l20, rp))
