# lanes: the first lane shows, and a helper does
# ==============================================
#
# ./lanes_shows_after.bend for each of them. The first lane may take pages that the host gave: the new nursery is in them. A helper stays in its piece, and counts no page.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_holds.bend as H
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss
import ./lanes_show_room.bend as Rm
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_records_all.bend as Ra
import ./lanes_shows_run.bend as Sr
import ./lanes_shows_state.bend as Sm
import ./lanes_shows_call.bend as Ca
import ./lanes_shows_regs.bend as Re
import ./lanes_shows_space.bend as Sp
import ./lanes_shows_tight.bend as Ti
import ./lanes_shows_join.bend as Jo
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/double.bend as Dou
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/state.bend as Ls
import ./lanes_shows_pages.bend as Pg
import ./lanes_shows_arrays.bend as Sa
import ./lanes_shows_words.bend as Sw
import ./lanes_shows_holds.bend as Sh
import ./lanes_shows_after.bend as Af
import ./lanes_shows_call.bend as Cal

# the registers that a state speaks of, one by one
def same(+u: Mm.Buffers, +v: Mm.Buffers, h: Sw.Sames(Sw.Regs(), u, v)) -> K.P2(K.P2(Sw.Same(u, v, 33), K.P2(Sw.Same(u, v, 34), Sw.Same(u, v, 35))), K.P2(K.P2(Sw.Same(u, v, 36), Sw.Same(u, v, 37)), K.P2(Sw.Same(u, v, 38), Sw.Same(u, v, 39)))):
  (_, (_, (_, (_, (_, (_, (_, (_, (e33, (e34, (e35, (e36, (e37, (e38, (e39, _))))))))))))))) = h
  ((e33, (e34, e35)), ((e36, e37), (e38, e39)))

# the new nursery is in 4 GB when it is in the pages pa
def far.in(+u: Nat, +pa: Nat, +ha: Gc.Le(pa, U32.to_nat(65535)), h: Gc.Le(u, Mn.W(pa))) -> Mn.Near(u):
  K.le.trans(u, Mn.W(pa), Mn.T(13n, U32.to_nat(65535)), h, (%Equal.sym(Nat, Mn.W(pa), Mn.T(13n, pa), Fm.mul.times2(13n, pa)) : Gc.Le(_, Mn.T(13n, U32.to_nat(65535))); Dou.times2.le(13n, pa, U32.to_nat(65535), ha)))

def far.first(q: Bool, +me: U32, +p: U32, +lm: U32, +o: Nat, +en: U32, +nd: U32, +pa: Nat, +nb: U32, +np: Nat, +nu: Rm.Nursery(nb, np), +ho: Mn.Near(o), +ha: Gc.Le(pa, U32.to_nat(65535)), +m: {U32.is_ne(me, 0) == False{} : Bool}, h: {Sc.Takes(me, p, lm, S.Bytes(o), en, nd, Gr.U(pa), nb) == q : Bool}) -> Ss.Need(q, Ss.Far(np, o)):
  match q:
    case True{}:
      far.in(Ss.Far(np, o), pa, ha, Rm.first(me, p, lm, o, en, nd, pa, nb, np, nu, ho, ha, h, m))
    case False{}:
      Unit{}

def far.other(q: Bool, +me: U32, +p: U32, +lm: U32, +o: Nat, +en: Nat, +nd: U32, +al: U32, +nb: U32, +np: Nat, +nu: Rm.Nursery(nb, np), +oe: Gc.Le(o, en), +he: Mn.Near(en), +m: {U32.is_ne(me, 0) == True{} : Bool}, h: {Sc.Takes(me, p, lm, S.Bytes(o), S.Bytes(en), nd, al, nb) == q : Bool}) -> Ss.Need(q, Ss.Far(np, o)):
  match q:
    case True{}:
      K.le.trans(Ss.Far(np, o), en, Mn.T(13n, U32.to_nat(65535)), Rm.other(me, p, lm, o, en, nd, al, nb, np, nu, oe, he, h, m), he)
    case False{}:
      Unit{}

# a helper never needs more pages
def none(g: Bool, +a: Nat, +b: Nat, +h: Gc.Le(a, b), e: {Nat.is_lt(b, a) == g : Bool}) -> {g == False{} : Bool}:
  match g:
    case True{}:
      K.ff({True{} == False{} : Bool}, Li.le([a, b], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.k{0n}, (K.lt.le(b, a, e), (h, Unit{})), {==}))
    case False{}:
      {==}

def stays(q: Bool, +g: Bool, +me: U32, +p: U32, +lm: U32, +o: Nat, +en: Nat, +nd: U32, +al: U32, +nb: U32, +np: Nat, +nu: Rm.Nursery(nb, np), +oe: Gc.Le(o, en), +he: Mn.Near(en), +m: {U32.is_ne(me, 0) == True{} : Bool},
  h: {Sc.Takes(me, p, lm, S.Bytes(o), S.Bytes(en), nd, al, nb) == q : Bool}, e: {U32.is_lt(S.Bytes(en), S.Bytes(Ss.Far(np, o))) == g : Bool}) -> {Bool.and(q, g) == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      +l = Rm.other(me, p, lm, o, en, nd, al, nb, np, nu, oe, he, h, m)
      none(g, Ss.Far(np, o), en, l, Rm.bytes.lt(en, Ss.Far(np, o), he, K.le.trans(Ss.Far(np, o), en, Mn.T(13n, U32.to_nat(65535)), l, he), g, e))

# the answer to whether the memory gets longer, in words
def longer(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +me: U32, +nd: U32, +sh: U32, +e: Nat, +l: Nat, +tp: Nat, +en: Nat, +al: U32, +st: Nat, +lm: Nat, +nb: U32, +np: Nat, nu: Rm.Nursery(nb, np), an: Af.Answers(b, q, g, t, mb, b3, b0, me, nd, sh, e, l, tp, en, al, st, lm, nb)) ->
  {U32.is_lt(S.Bytes(en), S.Bytes(Ss.Far(np, Ss.At(b, tp, e)))) == g : Bool}:
  (+enb, _) = nu
  ((_, (_, z)), _) = an
  +o = Ss.At(b, tp, e)
  %Ss.top.is(b, np, e, tp, nb, enb) : {U32.is_lt(S.Bytes(en), _) == g : Bool}
  %Ss.bytes.at(b, tp, e) : {U32.is_lt(S.Bytes(en), U32.add(_, nb)) == g : Bool}
  z

def near.at(b: Bool, +x: Nat, +y: Nat, h: Mn.Near(x), g: Mn.Near(y)) -> Mn.Near(Ss.At(b, x, y)):
  match b:
    case True{}:
      h
    case False{}:
      g

def counted(+b: Bool, +q: Bool, +g: Bool, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), +t9: Nat, +hp: Nat, +st: Nat, +lm: Nat, +tp: Nat, +base: Nat, +np: Nat, +next: Nt.Wd, +pu: Nat, +pa: Nat,
  +ef: {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, +e: Sa.Same2(v, u), sm: K.P2(K.P2(Sw.Same(u, v, 33), K.P2(Sw.Same(u, v, 34), Sw.Same(u, v, 35))), K.P2(K.P2(Sw.Same(u, v, 36), Sw.Same(u, v, 37)), K.P2(Sw.Same(u, v, 38), Sw.Same(u, v, 39)))),
  +us: Gc.Le(Ss.Used(b, q, g, hp, tp, pu, np), pa), +ha: Gc.Le(pa, U32.to_nat(65535)), +sz: Pg.Size(u, pa), +r32: S.Control.is(u, 32, Gr.U(Ss.Used(b, q, g, hp, tp, pu, np))), +h33: S.Control.is(v, 33, 0), +h34: S.Control.is(v, 34, Gr.U(pa)), +h35: S.Control.is(v, 35, 0),
  ar: Gc.And(Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, v), S.Arrays.zero(v, Nt.Mem.get(m, Nt.Flat.at())))) -> S.Arrays.at(0n, n, u, k, Ss.Showed(b, q, g, t9, hp, st, lm, tp, Mn.W(pu), base, np, next)):
  ((e33, (e34, e35)), ((e36, e37), (e38, e39))) = sm
  Pg.owner(b, q, g, n, u, v, m, k, t9, hp, st, lm, tp, base, np, next, pu, pa, ef, e, e33, e34, e35, e36, e37, e38, e39, us, ha, sz, r32, h33, h34, h35, ar)

# LAW: the first lane shows. pu: the pages in use; pa: those that there are
def owner(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +qq: Nat, +ba: Nat, +j: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu,
  +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +hp: Nat, +lr: Nat, +old: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +next: Nt.Wd, +st: Nat, +lm: Nat, +base: Nat, +y: S.Lay, +pu: Nat, +pa: Nat, +nd: U32, +sh: U32, +np: Nat, +nb: U32,
  +fq: Wa.Fits16(qq), +pg: Wa.Pages(bs, qq), +pl: Sc.Places(bs, Gr.U(lk)), +sl: Rs.Slots(es, 0, Gr.U(lk), bs, hp, Ra.Halves(qq)), +th: St.There(cs, bs), +k: Rl.Links(lk), +by: Sc.Beyond(Gr.U(lk)), +ct: Gc.Le(Rl.Count(es), 8n), +ps: Ra.Pointers(es, n, ms, ba, m),
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +el: Gc.Le(Nat.add(64n, j), lk), +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +a4: Gc.Le(4n, hp), +f: H.Flat.none(m),
  +keeps: H.Keeps(m, y, shown, Ra.All.mem(es, hp, ba, m, m), y, shown), +nu: Rm.Nursery(nb, np), +qu: Ti.Quarter(nb, np),
  +ne: Re.Nears(hp, lr, old, fr, tp, Mn.W(pu), st, lm, base), +nr: Mn.Near(Rs.All.end(es, hp)), +a6: Gc.Le(64n, hp), +nl: Mn.Near(lm), +inn: Ti.Inn(b, hp, st, lm), +le: Gc.Le(Rs.All.end(es, hp), Nat.add(48n, hp)),
  +h32: S.Control.is(St.After(cs, bs), 32, Gr.U(pu)), +h34: S.Control.is(St.After(cs, bs), 34, Gr.U(pa)),
  +rm: {Bool.or(Bool.not(Sc.Tight(S.Bytes(lm), Sc.Free(b, S.Bytes(hp), S.Bytes(st)), nb)), Sc.Fits(0, S.Bytes(tp), S.Bytes(Mn.W(pu)), nd, Gr.U(pa), nb)) == True{} : Bool}, +an: Af.Answers(b, q, g, t, mb, b3, b0, 0, nd, sh, Rs.All.end(es, hp), lr, tp, Mn.W(pu), Gr.U(pa), st, lm, nb),
  +hpa: Gc.Le(pa, U32.to_nat(65535)), +hup: Gc.Le(pu, pa), +z33: S.Control.is(St.After(cs, bs), 33, 0), +z35: S.Control.is(St.After(cs, bs), 35, 0), +sz: Pg.Size(bs, pa), +af: Gc.And(Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, St.After(cs, bs)), S.Arrays.zero(St.After(cs, bs), Nt.Mem.get(m, Nt.Flat.at()))), +s2: Sa.Same2(bs, St.After(cs, bs)),
  +h: N.Call.at(n, ms, top, 0n, c, w, x, St.After(cs, bs), S.Cells{m, shown, notes, ss}, S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, Mn.W(pu), next}, y})) ->
  N.Call.at(n, ms, top, 0n, c, w, x, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), S.Cells{Ra.All.mem(es, hp, ba, m, m), H.Show.of(y, shown), notes2, ss2},
    Ss.Showed(b, q, g, Sp.Tn(b, q, Rs.All.end(es, hp), tp, np), Rs.All.end(es, hp), st, lm, tp, Mn.W(pu), base, np, next)):
  ((_, (_, (_, (_, +nt)))), (+nn, _)) = ne
  +e = Rs.All.end(es, hp)
  +o = Ss.At(b, tp, e)
  +v = St.After(cs, bs)
  +u = St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs)
  +no = near.at(b, tp, e, nt, nr)
  +hq = K.p2.snd({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Sc.Takes(0, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(o), S.Bytes(Mn.W(pu)), nd, Gr.U(pa), nb) == q : Bool}, Af.in.room(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, Mn.W(pu), Gr.U(pa), st, lm, nb, an))
  +tu = Jo.there(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, qq, fq, pg, pl, sl, th)
  +far = far.first(q, 0, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), o, S.Bytes(Mn.W(pu)), nd, pa, nb, np, nu, no, hpa, {==}, hq)
  +e2 = Sa.stays(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, tu, s2)
  +sa = K.p2.fst(S.Space.at(n, v, S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, Mn.W(pu), next}, y}), N.Highs.zero(v), Af.parts(m, n, ms, top, 0n, c, w, x, v, shown, notes, ss, S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, Mn.W(pu), next}, y}, h))
  +r32 = Sp.count(es, b, q, g, t, mb, b3, b0, Gr.U(lk), cs, bs, Ra.Halves(qq), hp, lr, tp, Mn.W(pu), pu, Gr.U(pa), st, lm, np, nb, nu, K.p2.fst({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Sc.Takes(0, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(o), S.Bytes(Mn.W(pu)), nd, Gr.U(pa), nb) == q : Bool}, Af.in.room(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, Mn.W(pu), Gr.U(pa), st, lm, nb, an)), by, sl, tu, far,
    Re.regs(n, cs, bs, hp, lr, old, fr, to, tp, full, Mn.W(pu), next, st, lm, base, y, Gr.U(pu), Gr.U(pa), th, h32, h34, sa))
  +sm = same(u, v, Sw.lows(Sw.Regs(), es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, Ra.Halves(qq), by, sl, th, tu, Sw.regs.low()))
  Af.shows(es, b, q, g, t, mb, b3, b0, lk, cs, bs, qq, ba, j, n, ms, top, two, 0n, c, w, x, m, shown, notes, notes2, ss, ss2, hp, lr, old, fr, to, tp, full, Mn.W(pu), next, st, lm, base, y, pu, Gr.U(pa), 0, nd, sh, np, nb, fq, pg, pl, sl, th, k, by, ct, ps, et, ej, el, j2, wide, a4, f, keeps, nu, qu, ne, nr, a6, nl, inn, le, far, h32, h34, rm, an, Unit{}, counted(b, q, g, n, u, v, m, Ra.All.mem(es, hp, ba, m, m), Sp.Tn(b, q, e, tp, np), e, st, lm, tp, base, np, next, pu, pa, Sh.flat(es, hp, ba, m, a4), e2, sm, Pg.used(q, g, b, 0, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), e, tp, S.Bytes(Mn.W(pu)), nd, pa, pu, nb, np, nu, no, hpa, hup, {==}, hq), hpa, Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(bs, 1), Some{U32.mul(U32.from_nat(pa), 16384)}, St.after.size(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs, 1, tu), sz), r32, z33, h34, z35, af), Unit{}, h)

# a count of no page
def zero(c: Bool, +u: Mm.Buffers, +v: Mm.Buffers, +x: Nat, e: {c == False{} : Bool}, h: S.Control.is(u, 32, Gr.U(Ss.At(c, x, 0n))), z: S.Control.is(v, 32, 0)) -> Sw.Same(u, v, 32):
  match c:
    case True{}:
      K.ft(Sw.Same(u, v, 32), e)
    case False{}:
      Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 32), Some{0}, Me.Read(v, 0, 32), h, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 32), Some{0}, z))

# the arrays of a lane at its call
def arrays.of(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) -> S.Arrays.at(l, n, v, m, s):
  match x h:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}}}}:
      a

# those of a helper after the turn
def helped(+i: Nat, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), +s: S.Space, +s2: S.Space, +ef: {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, +e: Sa.Same2(v, u), e32: Sw.Same(u, v, 32),
  sm: K.P2(K.P2(Sw.Same(u, v, 33), K.P2(Sw.Same(u, v, 34), Sw.Same(u, v, 35))), K.P2(K.P2(Sw.Same(u, v, 36), Sw.Same(u, v, 37)), K.P2(Sw.Same(u, v, 38), Sw.Same(u, v, 39)))), +z: {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, h: S.Arrays.at(1n+i, n, v, m, s)) -> S.Arrays.at(1n+i, n, u, k, s2):
  ((e33, (e34, e35)), ((e36, e37), (e38, e39))) = sm
  Pg.helper(i, n, u, v, m, k, s, s2, ef, e, (e32, e33), (e34, e35), (e36, e37), (e38, e39), z, h)

# its room stays low. The old space ends in its memory, which gets no longer
def less(+t: Nat, +s: Nat, +e: Nat, +z: Nat, +le: Gc.Le(t, e)) -> Gc.Le(1n+Nat.add(s, t), 1n+Nat.add(s, Nat.add(e, z))):
  Li.le([t, s, e, z], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, (le, Unit{}), {==})

def more(+t: Nat, +s: Nat) -> Gc.Le(1n+t, 1n+Nat.add(s, t)):
  Li.le([t, s], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==})

def low.of(+t: Nat, +en: Nat, +base: Nat, +le: Gc.Le(t, en), +h: Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), Nat.add(en, Nat.sub(en, base))), N.Words.low())) -> Gc.And(Gc.And(Gc.Le(1n+t, N.Words.low()), Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), t), N.Words.low())), Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), Nat.add(en, Nat.sub(en, base))), N.Words.low())):
  +a = {K.le.trans(1n+Nat.add(U32.to_nat(G.Slack()), t), 1n+Nat.add(U32.to_nat(G.Slack()), Nat.add(en, Nat.sub(en, base))), N.Words.low(), less(t, U32.to_nat(G.Slack()), en, Nat.sub(en, base), le), h) : Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), t), N.Words.low())}
  ((K.le.trans(1n+t, 1n+Nat.add(U32.to_nat(G.Slack()), t), N.Words.low(), more(t, U32.to_nat(G.Slack())), a), a), h)

def low.at(q: Bool, +g: Bool, +o: Nat, +en: Nat, +base: Nat, +np: Nat, n0: {Bool.and(q, g) == False{} : Bool}, +oe: Gc.Le(o, en), fe: Bool.pick(Data, q, Gc.Le(Ss.Far(np, o), en), Unit), +h: Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), Nat.add(en, Nat.sub(en, base))), N.Words.low())) ->
  Gc.And(Gc.And(Gc.Le(1n+Ss.At(q, Ss.Far(np, o), o), N.Words.low()), Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), Ss.At(q, Ss.Far(np, o), o)), N.Words.low())), Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), Nat.add(Ss.At(Bool.and(q, g), Mn.W(Mn.Pages(Ss.Far(np, o))), en), Nat.sub(Ss.At(Bool.and(q, g), Mn.W(Mn.Pages(Ss.Far(np, o))), en), base))), N.Words.low())):
  match q n0 fe:
    case True{} n0 +fe:
      %Equal.sym(Bool, g, False{}, n0) : Gc.And(Gc.And(Gc.Le(1n+Ss.Far(np, o), N.Words.low()), Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), Ss.Far(np, o)), N.Words.low())), Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), Nat.add(Ss.At(_, Mn.W(Mn.Pages(Ss.Far(np, o))), en), Nat.sub(Ss.At(_, Mn.W(Mn.Pages(Ss.Far(np, o))), en), base))), N.Words.low()))
      low.of(Ss.Far(np, o), en, base, fe, h)
    case False{} _ _:
      low.of(o, en, base, oe, h)

def far.end(q: Bool, +me: U32, +p: U32, +lm: U32, +o: Nat, +en: Nat, +nd: U32, +al: U32, +nb: U32, +np: Nat, +nu: Rm.Nursery(nb, np), +oe: Gc.Le(o, en), +he: Mn.Near(en), +m: {U32.is_ne(me, 0) == True{} : Bool}, h: {Sc.Takes(me, p, lm, S.Bytes(o), S.Bytes(en), nd, al, nb) == q : Bool}) -> Bool.pick(Data, q, Gc.Le(Ss.Far(np, o), en), Unit):
  match q:
    case True{}:
      Rm.other(me, p, lm, o, en, nd, al, nb, np, nu, oe, he, h, m)
    case False{}:
      Unit{}

# LAW: the lane 1 + i shows. oe: its old space ends in its memory
def helper(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +qq: Nat, +ba: Nat, +j: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +i: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu,
  +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +hp: Nat, +lr: Nat, +old: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +st: Nat, +lm: Nat, +base: Nat, +y: S.Lay, +me: U32, +nd: U32, +sh: U32, +np: Nat, +nb: U32,
  +fq: Wa.Fits16(qq), +pg: Wa.Pages(bs, qq), +pl: Sc.Places(bs, Gr.U(lk)), +sl: Rs.Slots(es, 0, Gr.U(lk), bs, hp, Ra.Halves(qq)), +th: St.There(cs, bs), +k: Rl.Links(lk), +by: Sc.Beyond(Gr.U(lk)), +ct: Gc.Le(Rl.Count(es), 8n), +ps: Ra.Pointers(es, n, ms, ba, m),
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +el: Gc.Le(Nat.add(64n, j), lk), +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +a4: Gc.Le(4n, hp), +f: H.Flat.none(m),
  +keeps: H.Keeps(m, y, shown, Ra.All.mem(es, hp, ba, m, m), y, shown), +nu: Rm.Nursery(nb, np), +qu: Ti.Quarter(nb, np),
  +ne: Re.Nears(hp, lr, old, fr, tp, en, st, lm, base), +nr: Mn.Near(Rs.All.end(es, hp)), +a6: Gc.Le(64n, hp), +nl: Mn.Near(lm), +inn: Ti.Inn(b, hp, st, lm), +le: Gc.Le(Rs.All.end(es, hp), Nat.add(48n, hp)),
  +h32: S.Control.is(St.After(cs, bs), 32, 0), +h34: S.Control.is(St.After(cs, bs), 34, 0),
  +rm: {Bool.or(Bool.not(Sc.Tight(S.Bytes(lm), Sc.Free(b, S.Bytes(hp), S.Bytes(st)), nb)), Sc.Fits(me, S.Bytes(tp), S.Bytes(en), nd, 0, nb)) == True{} : Bool}, +an: Af.Answers(b, q, g, t, mb, b3, b0, me, nd, sh, Rs.All.end(es, hp), lr, tp, en, 0, st, lm, nb),
  +mm: {U32.is_ne(me, 0) == True{} : Bool}, +oe: Gc.Le(Ss.At(b, tp, Rs.All.end(es, hp)), en), +az: S.Words.zero(17n, St.After(cs, bs), 2), +s2: Sa.Same2(bs, St.After(cs, bs)),
  +h: N.Call.at(n, ms, top, 1n+i, c, w, x, St.After(cs, bs), S.Cells{m, shown, notes, ss}, S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, y})) ->
  N.Call.at(n, ms, top, 1n+i, c, w, x, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), S.Cells{Ra.All.mem(es, hp, ba, m, m), H.Show.of(y, shown), notes2, ss2},
    Ss.Showed(b, q, g, Sp.Tn(b, q, Rs.All.end(es, hp), tp, np), Rs.All.end(es, hp), st, lm, tp, en, base, np, next)):
  ((_, (_, (_, (_, +nt)))), (+nn, _)) = ne
  +e = Rs.All.end(es, hp)
  +o = Ss.At(b, tp, e)
  +v = St.After(cs, bs)
  +u = St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs)
  +no = near.at(b, tp, e, nt, nr)
  +hq = K.p2.snd({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Sc.Takes(me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(o), S.Bytes(en), nd, 0, nb) == q : Bool}, Af.in.room(b, q, g, t, mb, b3, b0, me, nd, sh, e, lr, tp, en, 0, st, lm, nb, an))
  +tu = Jo.there(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, qq, fq, pg, pl, sl, th)
  +far = far.other(q, me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), o, en, nd, 0, nb, np, nu, oe, nn, mm, hq)
  +e2 = Sa.stays(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, tu, s2)
  +sa = K.p2.fst(S.Space.at(n, v, S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, y}), N.Highs.zero(v), Af.parts(m, n, ms, top, 1n+i, c, w, x, v, shown, notes, ss, S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, y}, h))
  +r32 = Sp.count(es, b, q, g, t, mb, b3, b0, Gr.U(lk), cs, bs, Ra.Halves(qq), hp, lr, tp, en, 0n, 0, st, lm, np, nb, nu, K.p2.fst({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Sc.Takes(me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(o), S.Bytes(en), nd, 0, nb) == q : Bool}, Af.in.room(b, q, g, t, mb, b3, b0, me, nd, sh, e, lr, tp, en, 0, st, lm, nb, an)), by, sl, tu, far,
    Re.regs(n, cs, bs, hp, lr, old, fr, to, tp, full, en, next, st, lm, base, y, Gr.U(0n), 0, th, h32, h34, sa))
  +n0 = {stays(q, g, me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), o, en, nd, 0, nb, np, nu, oe, nn, mm, hq, longer(b, q, g, t, mb, b3, b0, me, nd, sh, e, lr, tp, en, 0, st, lm, nb, np, nu, an)) : {Bool.and(q, g) == False{} : Bool}}
  +e32 = {zero(Bool.and(q, g), u, v, Mn.Pages(Ss.Far(np, o)), n0, r32, h32) : Sw.Same(u, v, 32)}
  Af.shows(es, b, q, g, t, mb, b3, b0, lk, cs, bs, qq, ba, j, n, ms, top, two, 1n+i, c, w, x, m, shown, notes, notes2, ss, ss2, hp, lr, old, fr, to, tp, full, en, next, st, lm, base, y, 0n, 0, me, nd, sh, np, nb, fq, pg, pl, sl, th, k, by, ct, ps, et, ej, el, j2, wide, a4, f, keeps, nu, qu, ne, nr, a6, nl, inn, le, far, h32, h34, rm, an, e32, helped(i, n, u, v, m, Ra.All.mem(es, hp, ba, m, m), S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, y}, Ss.Showed(b, q, g, Sp.Tn(b, q, e, tp, np), e, st, lm, tp, en, base, np, next), Sh.flat(es, hp, ba, m, a4), e2, e32, same(u, v, Sw.lows(Sw.Regs(), es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, Ra.Halves(qq), by, sl, th, tu, Sw.regs.low())),
    Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(bs, 1), W.Size(v, 1), St.after.size(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs, 1, tu), Equal.sym(Maybe<&2, U32>, W.Size(v, 1), W.Size(bs, 1), St.after.size(cs, bs, 1, th))),
    arrays.of(n, ms, top, 1n+i, c, w, x, v, m, shown, notes, ss, S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, y}, h)), low.at(q, g, o, en, base, np, n0, oe, far.end(q, me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), o, en, nd, 0, nb, np, nu, oe, nn, mm, hq), K.p2.snd(Gc.And(Gc.Le(1n+fr, N.Words.low()), Gc.Le(1n+Gc.Wd.place(to), N.Words.low())), Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), Nat.add(en, Nat.sub(en, base))), N.Words.low()), Cal.helped(n, ms, top, 1n+i, c, w, x, v, S.Cells{m, shown, notes, ss}, S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, y}, h))), h)
