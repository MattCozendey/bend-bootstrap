# lanes: the run of a turn that shows
# ===================================
#
# What Jumps of ../../Machine/group.bend does when the lane is to offer and has room: Record of all entries, Show, and all entries are ripe. One run on the slice of the lane, from the words that it needs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_clean_code.bend as Cc
import ./lanes_steps_known.bend as Kn
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_show_code.bend as Sc
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_show_space.bend as Ss

# The registers under the records
# -------------------------------

def links0(+rel: U32, +i: U32, +j: U32, +x: {U32.is_le(64, Rc.Rec.at(rel, i)) == True{} : Bool}, +y: {U32.is_le(64, Rc.Phase.at(rel, i)) == True{} : Bool}, +l: {U32.is_le(64, j) == False{} : Bool}) -> {Bool.and(Bool.not(U32.is_eq(Rc.Phase.at(rel, i), j)), Bool.and(Bool.not(U32.is_eq(Rc.Rec.at(rel, i), j)), True{})) == True{} : Bool}:
  K.and.i(Bool.not(U32.is_eq(Rc.Phase.at(rel, i), j)), Bool.and(Bool.not(U32.is_eq(Rc.Rec.at(rel, i), j)), True{}), Rl.no(U32.is_eq(Rc.Phase.at(rel, i), j), Cc.far(Rc.Phase.at(rel, i), j, y, l)),
    K.and.i(Bool.not(U32.is_eq(Rc.Rec.at(rel, i), j)), True{}, Rl.no(U32.is_eq(Rc.Rec.at(rel, i), j), Cc.far(Rc.Rec.at(rel, i), j, x, l)), {==}))

def one.reg(e: Rs.One, +rel: U32, +i: U32, +a: Nat, +j: U32, o: Rc.Off(rel, i), +l: {U32.is_le(64, j) == False{} : Bool}, +ne: {U32.is_eq(16, j) == False{} : Bool}) -> {St.Not(Rs.One.recs(e, rel, i, a), 0, j) == True{} : Bool}:
  match e o:
    case Rs.One{False{}, _, _, _, _, _, _} _:
      {==}
    case Rs.One{True{}, False{}, _, _, _, _, _} Tuple{+x, +y}:
      links0(rel, i, j, x, y, l)
    case Rs.One{True{}, True{}, _, _, _, _, _} Tuple{+x, +y}:
      +p = Bool.not(U32.is_eq(Rc.Phase.at(rel, i), j))
      +r = Bool.not(U32.is_eq(Rc.Rec.at(rel, i), j))
      +w = Bool.and(p, Bool.and(r, True{}))
      K.and.i(Bool.not(U32.is_eq(16, j)), Bool.and(p, Bool.and(r, w)), Rl.no(U32.is_eq(16, j), ne), K.and.i(p, Bool.and(r, w), Rl.no(U32.is_eq(Rc.Phase.at(rel, i), j), Cc.far(Rc.Phase.at(rel, i), j, y, l)), K.and.i(r, w, Rl.no(U32.is_eq(Rc.Rec.at(rel, i), j), Cc.far(Rc.Rec.at(rel, i), j, x, l)), links0(rel, i, j, x, y, l))))

# LEMMA: a register but the one with the free memory stays
def reg(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +j: U32, +x: U32, +l: {U32.is_le(64, j) == False{} : Bool}, +ne: {U32.is_eq(16, j) == False{} : Bool}, s: Rs.Slots(es, i, rel, bs, a, sz), h: Sc.Now(cs, bs, j, x)) -> Sc.Now(Rs.All(es, rel, i, a, cs), bs, j, x):
  match es s:
    case Nil{} _:
      h
    case Con{+e, +rest} Tuple{Tuple{+o, _}, t}:
      +ps = Rs.One.recs(e, rel, i, a)
      reg(rest, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(ps, cs), bs, sz, j, x, l, ne, t, Equal.trans(Maybe<&2, U32>, St.Get(Kn.Over(ps, cs), bs, 0, j), St.Get(cs, bs, 0, j), Some{x}, Kn.not.over(ps, cs, bs, 0, j, one.reg(e, rel, i, a, j, o, l, ne)), h))

def hp(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, s: Rs.Slots(es, i, rel, bs, a, sz), h: Sc.Now(cs, bs, 16, S.Bytes(a))) -> Sc.Now(Rs.All(es, rel, i, a, cs), bs, 16, S.Bytes(Rs.All.end(es, a))):
  match es s:
    case Nil{} _:
      h
    case Con{+e, +rest} Tuple{Tuple{+o, _}, t}:
      hp(rest, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(Rs.One.recs(e, rel, i, a), cs), bs, sz, t, Rs.hp.kept(e, rel, i, a, cs, bs, o, h))

def regs(+es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, +s: Rs.Slots(es, i, rel, bs, a, sz), h: Sc.Regs(cs, bs, S.Bytes(a), x, tp, en, us, al, st, lm)) ->
  Sc.Regs(Rs.All(es, rel, i, a, cs), bs, S.Bytes(Rs.All.end(es, a)), x, tp, en, us, al, st, lm):
  ((h16, (h18, (h24, h28))), ((h32, h34), (h40, h50))) = h
  ((hp(es, rel, i, a, cs, bs, sz, s, h16), (reg(es, rel, i, a, cs, bs, sz, 18, x, {==}, {==}, s, h18), (reg(es, rel, i, a, cs, bs, sz, 24, tp, {==}, {==}, s, h24), reg(es, rel, i, a, cs, bs, sz, 28, en, {==}, {==}, s, h28)))),
    ((reg(es, rel, i, a, cs, bs, sz, 32, us, {==}, {==}, s, h32), reg(es, rel, i, a, cs, bs, sz, 34, al, {==}, {==}, s, h34)), (reg(es, rel, i, a, cs, bs, sz, 40, st, {==}, {==}, s, h40), reg(es, rel, i, a, cs, bs, sz, 50, lm, {==}, {==}, s, h50))))

# The variables under the records
# -------------------------------

def var(es: Rs.Ones(), +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +ds: St.Stores(), +bs: Mm.Buffers, +ba: U32, +i: U32, +j: U32, +x: U32, +ne: {U32.is_eq(G.U0(), j) == False{} : Bool}, h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(j), x)) -> Kn.Ev(Kn.At{n, Rs.All.vars(es, ba, i, us), vs, ds, bs}, G.V(j), x):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      var(rest, n, Rs.One.vars(e, ba, i, us), vs, cs, ds, bs, ba, U32.inc(i), j, x, ne, Rs.var.kept(e, n, us, vs, cs, cs, bs, ba, i, j, x, ne, h))

def ok(es: Rs.Ones(), +ba: U32, +i: U32, +us: Le.Sets(), h: Le.Yes(Le.Sets.ok(us))) -> Le.Yes(Le.Sets.ok(Rs.All.vars(es, ba, i, us))):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      ok(rest, ba, U32.inc(i), Rs.One.vars(e, ba, i, us), Rs.one.ok(e, ba, i, us, h))

def there(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +g: Rs.Big(bs, sz), +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +i16: W.In(bs, 0, 16), s: Rs.Slots(es, i, rel, bs, a, sz), h: St.There(cs, bs)) -> St.There(Rs.All(es, rel, i, a, cs), bs):
  match es s:
    case Nil{} _:
      h
    case Con{+e, +rest} Tuple{Tuple{_, Tuple{Tuple{+ia, +ib}, +r}}, t}:
      +ps = Rs.One.recs(e, rel, i, a)
      there(rest, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(ps, cs), bs, sz, g, f, i16, t, Sc.there.over(ps, cs, bs, Rs.one.there(e, bs, rel, i, a, Rs.rooms(bs, rel, i, a, sz, g, f, i16, ia, ib, r)), h))

# The links that Show reads
# -------------------------

def link(+es: Rs.Ones(), +lk: Nat, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +q: Nat, +x: U32, +h: Rl.Links(lk), +l: Gc.Le(Rl.Count(es), 8n), +o: Gc.And(Gc.Le(80n, q), Gc.Le(1n+q, 128n)), g: Sc.Now(cs, bs, U32.add(Gr.U(lk), Gr.U(q)), x)) -> Sc.Now(Rs.All(es, Gr.U(lk), 0, a, cs), bs, U32.add(Gr.U(lk), Gr.U(q)), x):
  %Gr.nat(lk, q) : Sc.Now(Rs.All(es, Gr.U(lk), 0, a, cs), bs, _, x)
  Equal.trans(Maybe<&2, U32>, St.Get(Rs.All(es, Gr.U(lk), Gr.U(0n), a, cs), bs, 0, Rl.Link(lk, q)), St.Get(cs, bs, 0, Rl.Link(lk, q)), Some{x}, Rl.kept(es, lk, 0n, a, cs, bs, q, h, l, Inr{o}), (%Equal.sym(U32, Gr.U(Nat.add(lk, q)), U32.add(Gr.U(lk), Gr.U(q)), Gr.nat(lk, q)) : Sc.Now(cs, bs, _, x); g))

def links(+es: Rs.Ones(), +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +ba: U32, +me: U32, +lk: Nat, +a: Nat, +cl: U32, +nd: U32, +sh: U32, +k: Rl.Links(lk), +l: Gc.Le(Rl.Count(es), 8n), h: Sc.Links(Kn.At{n, us, vs, cs, bs}, me, Gr.U(lk), cl, nd, sh)) ->
  Sc.Links(Kn.At{n, Rs.All.vars(es, ba, 0, us), vs, Rs.All(es, Gr.U(lk), 0, a, cs), bs}, me, Gr.U(lk), cl, nd, sh):
  (em, (er, (h1, (h2, h3)))) = h
  +ds = Rs.All(es, Gr.U(lk), 0, a, cs)
  (var(es, n, us, vs, cs, ds, bs, ba, 0, G.Me(), me, {==}, em), (var(es, n, us, vs, cs, ds, bs, ba, 0, G.Rel(), Gr.U(lk), {==}, er),
    (link(es, lk, a, cs, bs, 100n, cl, k, l, ({==}, {==}), h1), (link(es, lk, a, cs, bs, 101n, nd, k, l, ({==}, {==}), h2), link(es, lk, a, cs, bs, 89n, sh, k, l, ({==}, {==}), h3)))))

# The run
# -------

def Last.code() -> Sh.Code:
  Ma.Let(G.Ripe(), G.V(G.Ent()), G.Tops())

# what Jumps runs
def Shows.code() -> Sh.Code:
  G.Seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Seq(G.Show(), Last.code()))

def last(+n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +en: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ent()), en)) -> Kn.Does(Last.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Con{Le.Known{G.Again(), 1}, Con{Le.Known{G.Ripe(), en}, us}}, vs, cs, bs}):
  +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +c1 = Kn.Setted(c, G.Ripe(), en)
  +z = Kn.Setted(c1, G.Again(), 1)
  Kn.set(c, G.Ripe(), G.V(G.Ent()), G.Tops(), en, z, f, h, Kn.set(c1, G.Again(), G.K(1), Ma.End(), 1, z, Kn.fine.set(c, G.Ripe(), en, f, {==}), {==}, Kn.end(z)))

# the variables and the words after it. p: where the records end; nb: the bytes of a nursery; ripe: how many entries there are
def Vars(+es: Rs.Ones(), +b: Bool, +q: Bool, +ba: U32, +p: U32, +tp: U32, +nb: U32, +ripe: U32, +us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Again(), 1}, Con{Le.Known{G.Ripe(), ripe}, Sc.Shown.vars(b, q, p, tp, nb, Rs.All.vars(es, ba, 0, us))}}

def Words(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores()) -> St.Stores():
  Sc.Shown(b, q, g, t, m, b3, b0, rel, S.Bytes(Rs.All.end(es, a)), tp, st, lm, nb, Rs.All(es, rel, 0, a, cs))

def Eight(+e0: Rs.One, +e1: Rs.One, +e2: Rs.One, +e3: Rs.One, +e4: Rs.One, +e5: Rs.One, +e6: Rs.One, +e7: Rs.One) -> Rs.Ones():
  [e0, e1, e2, e3, e4, e5, e6, e7]

def ripe(+b: Bool, +q: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +ds: St.Stores(), +bs: Mm.Buffers, +p: U32, +tp: U32, +nb: U32, +x: U32, h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ent()), x)) -> Kn.Ev(Kn.At{n, Sc.Shown.vars(b, q, p, tp, nb, us), vs, ds, bs}, G.V(G.Ent()), x):
  +o = Sc.Free(b, tp, p)
  Sc.nexts.var(q, n, Cc.Frozen.vars(o, us), vs, ds, bs, U32.add(o, nb), G.Ent(), x, {==}, {==}, h)

def shown.ok(+b: Bool, +q: Bool, +p: U32, +tp: U32, +nb: U32, +us: Le.Sets(), h: Le.Yes(Le.Sets.ok(us))) -> Le.Yes(Le.Sets.ok(Sc.Shown.vars(b, q, p, tp, nb, us))):
  +o = Sc.Free(b, tp, p)
  Sc.nexts.ok(q, U32.add(o, nb), Cc.Frozen.vars(o, us), h)

def place16(+bs: Mm.Buffers, +rel: U32, h: Sc.Places(bs, rel)) -> W.In(bs, 0, 16):
  ((a, _), _) = h
  a

def rel.of(+n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, h: Sc.Links(Kn.At{n, us, vs, cs, bs}, me, rel, cl, nd, sh)) -> Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel):
  (_, (a, _)) = h
  a

def h16.of(+cs: St.Stores(), +bs: Mm.Buffers, +a: U32, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, h: Sc.Regs(cs, bs, a, x, tp, en, us, al, st, lm)) -> Sc.Now(cs, bs, 16, a):
  ((r, _), _) = h
  r

# LAW: the turn that shows, from the words that the lane has before it
def shows(+e0: Rs.One, +e1: Rs.One, +e2: Rs.One, +e3: Rs.One, +e4: Rs.One, +e5: Rs.One, +e6: Rs.One, +e7: Rs.One, +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +lk: Nat, +cl: U32, +nd: U32, +sh: U32, +z: U32,
  +a: Nat, +a0: Nat, +x: U32, +tp: U32, +en: U32, +ud: U32, +al: U32, +st: U32, +lm: U32, +ba: U32, +ri: U32, +ent: U32, +sz: Nat, +big: Rs.Big(bs, sz), +f30: {N.fits(Nu.n30(), sz) == True{} : Bool}, +le: Gc.Le(a0, a), +l3: Gc.Le(Rs.All.end(Eight(e0, e1, e2, e3, e4, e5, e6, e7), a), Nat.add(48n, a0)), +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Sc.Places(bs, Gr.U(lk)), +fa: Sc.Far(Gr.U(lk)), +lks: Rl.Links(lk),
  +hl: Sc.Links(Kn.At{n, us, vs, cs, bs}, me, Gr.U(lk), cl, nd, sh), +hz: Sc.Sized(cl, z), +e1r: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ripe()), ri), +e2r: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ent()), ent), +h54: Sc.Now(cs, bs, 54, ba), +hr: Sc.Regs(cs, bs, S.Bytes(a), x, tp, en, ud, al, st, lm),
  +sl: Rs.Slots(Eight(e0, e1, e2, e3, e4, e5, e6, e7), 0, Gr.U(lk), bs, a, sz), fo: Rs.Found(Eight(e0, e1, e2, e3, e4, e5, e6, e7), 0, ri, ent, ba, cs, bs, a0),
  an: Sc.Answers(b, q, g, t, m, b3, b0, me, nd, sh, S.Bytes(Rs.All.end(Eight(e0, e1, e2, e3, e4, e5, e6, e7), a)), x, tp, en, al, st, lm, Sc.Bytes(me, z))) ->
  Kn.Does(Shows.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Vars(Eight(e0, e1, e2, e3, e4, e5, e6, e7), b, q, ba, S.Bytes(Rs.All.end(Eight(e0, e1, e2, e3, e4, e5, e6, e7), a)), tp, Sc.Bytes(me, z), ent, us), vs, Words(Eight(e0, e1, e2, e3, e4, e5, e6, e7), b, q, g, t, m, b3, b0, Gr.U(lk), a, tp, st, lm, Sc.Bytes(me, z), cs), bs}):
  (+rm, (+okv, +th)) = f
  +es = Eight(e0, e1, e2, e3, e4, e5, e6, e7)
  +rel = Gr.U(lk)
  +p = S.Bytes(Rs.All.end(es, a))
  +nb = Sc.Bytes(me, z)
  +cs1 = Rs.All(es, rel, 0, a, cs)
  +us1 = Rs.All.vars(es, ba, 0, us)
  +us2 = Sc.Shown.vars(b, q, p, tp, nb, us1)
  +cs2 = Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs)
  +end = {Kn.At{n, Vars(es, b, q, ba, p, tp, nb, ent, us), vs, cs2, bs} : Kn.At}
  +i16 = place16(bs, rel, pl)
  +t1 = there(es, rel, 0, a, cs, bs, sz, big, f30, i16, sl, th)
  +ok1 = ok(es, ba, 0, us, okv)
  Kn.seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Seq(G.Show(), Last.code()), n, vs, bs, us, cs, us1, cs1, end, Rs.all(es, n, us, vs, cs, bs, rel, 0, ri, ent, ba, a, a0, sz, big, f30, i16, le, l3, (rm, (okv, th)), rel.of(n, us, vs, cs, bs, me, rel, cl, nd, sh, hl), e1r, e2r, h16.of(cs, bs, S.Bytes(a), x, tp, en, ud, al, st, lm, hr), h54, sl, fo),
    Kn.seq(G.Show(), Last.code(), n, vs, bs, us1, cs1, us2, cs2, end,
      Sc.show(b, q, g, t, m, b3, b0, n, us1, vs, cs1, bs, me, rel, cl, nd, sh, z, p, x, tp, en, ud, al, st, lm, (rm, (ok1, t1)), pl, fa, links(es, n, us, vs, cs, bs, ba, me, lk, a, cl, nd, sh, lks, {==}, hl), hz, regs(es, rel, 0, a, cs, bs, sz, x, tp, en, ud, al, st, lm, sl, hr), an),
      last(n, us2, vs, cs2, bs, ent, (rm, (shown.ok(b, q, p, tp, nb, us1, ok1), Ss.shown.there(b, q, g, t, m, b3, b0, rel, p, tp, st, lm, nb, cs1, bs, pl, t1))), ripe(b, q, n, us1, vs, cs1, cs2, bs, p, tp, nb, ent, var(es, n, us, vs, cs, cs1, bs, ba, 0, G.Ent(), ent, {==}, e2r)))))
