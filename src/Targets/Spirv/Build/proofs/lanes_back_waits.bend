# After the way back the lane waits
# =================================
#
# The last pass of the way back (Ended of ./lanes_back_top.bend) leaves the lane at its call beside: Waiting of ./lanes_waiting.bend, for the variables and the buffers of now, and for the memory that ./lanes_back_memory.bend gives.
# es: the offers before the last entry, which has the record id; gs: the frames that the last one watches; u: the buffers of the lane as it left its place.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_away.bend as Aw
import ../../Machine/proofs/park_back.bend as Bk
import ../../Machine/proofs/park_home.bend as Ho
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_show.bend as Sw
import ../../Machine/proofs/park_top.bend as Tq
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/park_twin.bend as Tw
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_stack.bend as Sk
import ./lanes_clean_code.bend as Cc
import ./lanes_atop.bend as At
import ./lanes_back_last.bend as La
import ./lanes_back_clean.bend as Cn
import ./lanes_back_place.bend as Bp
import ./lanes_enter_control.bend as Ec
import ./lanes_top.bend as Tp
import ./lanes_steps.bend as T
import ./lanes_now.bend as Nw
import ./lanes_places.bend as Pl
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_sees.bend as Se
import ./lanes_topped.bend as Td2
import ./lanes_back_memory.bend as Bm
import ./lanes_waiting.bend as Wt
import ./lanes_back_top.bend as Tb
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Link/proofs/state.bend as Ls

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

def Len(es: List<&2, S.Entry>) -> Nat:
  List.length(&2, S.Entry, es)

# The words of the entries
# ------------------------

def Same(+two: Nat, +u: Mm.Buffers, +c: Mm.Buffers) -> Data:
  Am.Both(16n, c, 0, Pr.Ent0(two), u, 0, Pr.Ent0(two))

def link(+two: Nat, +i: Nat, +x: U32, +u: Mm.Buffers, +c: Mm.Buffers, +li: Gc.Le(1n+i, 16n), en: Same(two, u, c), h: S.Link.is(u, two, Gr.U(Nat.add(64n, i)), x)) -> S.Link.is(c, two, Gr.U(Nat.add(64n, i)), x):
  +k = Nat.add(64n, i)
  +es = {Li.lineq([two, i], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{64n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{64n}, Li.Ex.v{1n}}}, {==}) : {Nat.add(Pr.Ent0(two), i) == Po.L(two, k) : Nat}}
  +y = {(%es : {Me.Read(c, 0, Gr.U(_)) == Me.Read(u, 0, Gr.U(_)) : MU()}; Am.both.at(16n, i, c, 0, Pr.Ent0(two), u, 0, Pr.Ent0(two), en, li)) : {Me.Read(c, 0, Gr.U(Po.L(two, k))) == Me.Read(u, 0, Gr.U(Po.L(two, k))) : MU()}}
  %Equal.sym(U32, U32.add(Cn.Rel(two), Gr.U(k)), Gr.U(Po.L(two, k)), Cn.link(two, k)) : {Me.Read(c, 0, _) == Some{x} : MU()}
  Equal.trans(MU(), Me.Read(c, 0, Gr.U(Po.L(two, k))), Me.Read(u, 0, Gr.U(Po.L(two, k))), Some{x}, y, (%Cn.link(two, k) : {Me.Read(u, 0, _) == Some{x} : MU()}; h))

def pair(+two: Nat, +i: Nat, +x: U32, +y: U32, +u: Mm.Buffers, +c: Mm.Buffers, +li: Gc.Le(2n+i, 16n), +en: Same(two, u, c), h: Gc.And(S.Link.is(u, two, Gr.U(Nat.add(64n, i)), x), S.Link.is(u, two, U32.inc(Gr.U(Nat.add(64n, i))), y))) ->
  Gc.And(S.Link.is(c, two, Gr.U(Nat.add(64n, i)), x), S.Link.is(c, two, U32.inc(Gr.U(Nat.add(64n, i))), y)):
  match h:
    case (a, b):
      (link(two, i, x, u, c, Wa.before(1n+i, 16n, li), en, a),
        (%Equal.sym(U32, U32.inc(Gr.U(Nat.add(64n, i))), Gr.U(Nat.add(65n, i)), Pl.inc(Nat.add(64n, i))) : S.Link.is(c, two, _, y);
          %K.add.succ(64n, i) : S.Link.is(c, two, Gr.U(_), y);
          link(two, 1n+i, y, u, c, li, en, (%Equal.sym(Nat, Nat.add(64n, 1n+i), Nat.add(65n, i), K.add.succ(64n, i)) : S.Link.is(u, two, Gr.U(_), y); (%Pl.inc(Nat.add(64n, i)) : S.Link.is(u, two, _, y); b)))))

def few(+n: Nat, +i: Nat, h: Gc.Le(Nat.add(Nat.double(1n+n), i), 16n)) -> Gc.Le(2n+i, 16n):
  K.le.trans(2n+i, Nat.add(Nat.double(1n+n), i), 16n, Li.le([n, i], [], Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Unit{}, {==}), h)

def less(+n: Nat, +i: Nat, h: Gc.Le(Nat.add(Nat.double(1n+n), i), 16n)) -> Gc.Le(Nat.add(Nat.double(n), 2n+i), 16n):
  K.le.trans(Nat.add(Nat.double(n), 2n+i), Nat.add(Nat.double(1n+n), i), 16n, Li.le([n, i], [], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Unit{}, {==}), h)

def next(+rest: List<&2, S.Entry>, +v: Mm.Buffers, +two: Nat, +i: Nat, h: S.Offers.at(rest, v, two, U32.add(Gr.U(Nat.add(64n, i)), 2))) -> S.Offers.at(rest, v, two, Gr.U(Nat.add(64n, 2n+i))):
  %Pl.twice(Nat.add(64n, i)) : S.Offers.at(rest, v, two, _)
  h

def back(+rest: List<&2, S.Entry>, +v: Mm.Buffers, +two: Nat, +i: Nat, h: S.Offers.at(rest, v, two, Gr.U(Nat.add(64n, 2n+i)))) -> S.Offers.at(rest, v, two, U32.add(Gr.U(Nat.add(64n, i)), 2)):
  %Equal.sym(U32, U32.add(Gr.U(Nat.add(64n, i)), 2), Gr.U(Nat.add(66n, i)), Pl.twice(Nat.add(64n, i))) : S.Offers.at(rest, v, two, _)
  h

def offers(es: List<&2, S.Entry>, +two: Nat, +i: Nat, +u: Mm.Buffers, +c: Mm.Buffers, +le: Gc.Le(Nat.add(Nat.double(Len(es)), i), 16n), +en: Same(two, u, c), h: S.Offers.at(es, u, two, Gr.U(Nat.add(64n, i)))) -> S.Offers.at(es, c, two, Gr.U(Nat.add(64n, i))):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{a, more}:
      (pair(two, i, 0, 4, u, c, few(Len(rest), i, le), en, a), back(rest, c, two, i, offers(rest, two, 2n+i, u, c, less(Len(rest), i, le), en, next(rest, u, two, i, more))))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{a, more}:
      (pair(two, i, S.Bytes(id), S.Phase.number(p), u, c, few(Len(rest), i, le), en, a), back(rest, c, two, i, offers(rest, two, 2n+i, u, c, less(Len(rest), i, le), en, next(rest, u, two, i, more))))

def all.few(+j: Nat, +l: Gc.Le(1n+j, 8n)) -> Gc.Le(Nat.add(Nat.double(j), 0n), 16n):
  %Equal.sym(Nat, Nat.add(Nat.double(j), 0n), Nat.double(j), K.add.zero(Nat.double(j))) : Gc.Le(_, 16n)
  Li.le([j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.d{Li.E.v{0n}}, Li.E.k{16n}, (l, (l, Unit{})), {==})

def last.few(+j: Nat, +l: Gc.Le(1n+j, 8n)) -> Gc.Le(1n+Nat.double(j), 16n):
  Li.le([j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{16n}, (l, (l, Unit{})), {==})

# LEMMA: the entries are those that the lane had
def waits(+es: List<&2, S.Entry>, +id: Nat, +two: Nat, +u: Mm.Buffers, +c: Mm.Buffers, +en: Same(two, u, c), h: Nw.Waits.at(u, two, None{}, es, id)) -> Nw.Waits.at(c, two, None{}, es, id):
  ((+l, o), (_, (a, (b, d)))) = h
  +j = Len(es)
  ((l, o), (Unit{}, (offers(es, two, 0n, u, c, all.few(j, l), en, a), (link(two, Nat.double(j), S.Bytes(id), u, c, last.few(j, l), en, b), Tb.phase(two, j, u, c, l, en, d)))))

# The last entry
# --------------

def five(+v: Mm.Buffers, +two: Nat, +i: U32, +f: U32, +a: S.Link.is(v, two, i, 5), +b: S.Link.is(v, two, i, f)) -> {f == 5 : U32}:
  K.some.inj(U32, f, 5, Equal.trans(MU(), Some{f}, S.Link(v, two, i), Some{5}, Equal.sym(MU(), S.Link(v, two, i), Some{f}, b), a))

def Lasts(+j: Nat, +vs: Vals(), +v: Mm.Buffers, +s: S.Space) -> Data:
  Hp.Ex(U32, w => Gc.And({Me.Read(v, 1, J.Root(s, j)) == Some{w} : MU()}, Gc.And(S.Vars.has(vs, G.Watch(), w), S.Vars.has(vs, G.Phase(), 5))))

def last(+j: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +s: S.Space, +p5: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(j))), 5), h: J.Last(1n+j, 1n+j, vs, v, two, s)) -> Lasts(j, vs, v, s):
  match h:
    case Tuple{+w, Tuple{r, Tuple{x, Inl{Tuple{_, Tuple{+f, Tuple{+l, +g}}}}}}}:
      (w, (r, (x, (%five(v, two, Gr.U(Nat.add(65n, Nat.double(j))), f, p5, l) : S.Vars.has(vs, G.Phase(), _); g))))
    case Tuple{+w, Tuple{r, Tuple{x, Inr{Tuple{e, _}}}}}:
      K.ft(Lasts(j, vs, v, s), Equal.trans(Bool, True{}, Nat.is_eq(1n+j, 1n+j), False{}, Equal.sym(Bool, Nat.is_eq(1n+j, 1n+j), True{}, K.eq.refl(1n+j)), e))

# Top writes nothing in control
def waits.on(+es: List<&2, S.Entry>, +id: Nat, +two: Nat, +c: Mm.Buffers, +w: Mm.Buffers, +e: Wa.Same0(c, w), h: Nw.Waits.at(c, two, None{}, es, id)) -> Nw.Waits.at(w, two, None{}, es, id):
  ((l, o), (_, (a, (b, d)))) = h
  +j = Len(es)
  ((l, o), (Unit{}, (Wa.offers0(es, c, w, e, two, Gr.U(64n), a), (Wa.link0(c, w, e, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id), b), Wa.link0(c, w, e, two, Gr.U(Nat.add(65n, Nat.double(j))), 5, d)))))

def phase5(+es: List<&2, S.Entry>, +id: Nat, +two: Nat, +w: Mm.Buffers, h: Nw.Waits.at(w, two, None{}, es, id)) -> S.Link.is(w, two, Gr.U(Nat.add(65n, Nat.double(Len(es)))), 5):
  (_, (_, (_, (_, d)))) = h
  d

def joined(+m2: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +w: Mm.Buffers, +xs: List<&2, S.Frames()>, +k: Nat, +ks: H.Spots(), +s: S.Space, sp: S.Space.at(n, w, s), h: Bm.After(m2, n, ms, w, xs, k, ks, s)) ->
  Gc.And(Nw.Room.now(m2, s, k), Gc.And(S.Watched.at(xs, m2, Bm.Empty.lay(), ks, S.Space.watch(s, 0n)), Gc.And(S.Space.at(n, w, s), Lw.Words(m2, n, ms, w, 1, 0n)))):
  (a, (b, c)) = h
  (a, (b, (sp, c)))

# LEMMA waiting
# -------------
# b: the base of the lane is 960 + b; c: the buffers behind Clean; xs: the variables then, us: what Top sets; ks: the shown cells that the lane may see; m1: a memory of now that has its words there

def Mid(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs) -> S.Space:
  S.Space{start, lim, Nat.add(960n, b), old, r, Bm.Empty.lay()}

def Frames(+es: List<&2, S.Entry>, +gs: S.Frames()) -> List<&2, S.Frames()>:
  List.append(&2, S.Frames(), S.Watched.entries(es, Nil{}), [gs])

def frames.len(es: List<&2, S.Entry>, +gs: S.Frames()) -> {List.length(&2, S.Frames(), Frames(es, gs)) == 1n+Len(es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, S.Frames(), Frames(rest, gs)), 1n+Len(rest), frames.len(rest, gs))

# what the variables say before Top, and how Top leaves them
def Knew(+j: Nat, +two: Nat, +xs: Vals()) -> Data:
  Gc.And(Le.Room(xs), Gc.And(S.Vars.has(xs, G.Rel(), Cn.Rel(two)), Gc.And(S.Vars.has(xs, G.On(), 1), Gc.And(S.Vars.has(xs, G.Ent(), Gr.U(1n+j)), Gc.And(S.Vars.has(xs, G.Join(), 1), S.Vars.has(xs, G.Ripe(), Gr.U(1n+j)))))))

def ripe(+j: Nat, +xs: Vals(), +ys: Vals(), +l: Gc.Le(1n+j, 8n), hr: S.Vars.has(xs, G.Ripe(), Gr.U(1n+j)), h: S.Vars.has(ys, G.Ripe(), Tp.Min(Gr.U(1n+j), T.D(xs, G.Ripe())))) -> S.Vars.has(ys, G.Ripe(), Gr.U(1n+j)):
  +e = {Equal.cong(MU(), U32, z => Maybe.default(&2, U32, z, 0), Me.At(U32, xs, G.Ripe(), 0), Some{Gr.U(1n+j)}, hr) : {T.D(xs, G.Ripe()) == Gr.U(1n+j) : U32}}
  %At.ripe.min(1n+j, 1n+j, 1n+j, T.D(xs, G.Ripe()), K.le.trans(2n+j, 9n, 25n, l, {==}), e, Inl{({==}, K.le.refl(1n+j))}) : S.Vars.has(ys, G.Ripe(), _)
  h

def waiting(+es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +us: Le.Sets(), +xs: Vals(), +c: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +q: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +ew: {w == St.After(Td2.Cs(b, 1n+Len(es), At.Keep(xs)), c) : Mm.Buffers}, kn: Knew(Len(es), two, xs), +ok: Le.Yes(Le.Sets.ok(us)), +of: Le.Yes(Le.Sets.of(us, J.Top.vars())), +fc: S.Vars.has(Le.Puts(us, xs), G.Fc(), Gr.U(1n+Len(es))), +rp: S.Vars.has(Le.Puts(us, xs), G.Ripe(), Tp.Min(Gr.U(1n+Len(es)), T.D(xs, G.Ripe()))),
  +la: J.Last(1n+Len(es), 1n+Len(es), Le.Puts(us, xs), w, two, Mid(start, lim, b, old, r)), +sp: S.Space.at(n, c, Mid(start, lim, b, old, r)), +en: Same(two, u, c), +wa: Nw.Waits.at(u, two, None{}, es, id), +lj: Gc.Le(1n+Len(es), 8n),
  +fq: Wa.Fits16(q), +pg: Wa.Pages(c, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +e: Bm.High(c, b), +f: Bm.High(c, Td2.Late(b)), +t: Se.Spots.told(Bm.Places(b, 1n+Len(es), ks), n, ms, m1, c), +ends: Bm.Ends(q, ks), +ap: A.Apart(ks, Wa.Area(Mid(start, lim, b, old, r))),
  +wt: S.Watched.at(Frames(es, gs), m1, Bm.Empty.lay(), ks, 1n+b)) ->
  Wt.Waiting(None{}, es, id, gs, Le.Puts(us, xs), w, n, ms, two, S.Cells{Bm.Now(q, b, 1n+Len(es), At.Keep(xs), ks, m1), ks, notes, ss}, Mid(start, lim, b, old, r)):
  (+rv, (+hr, (+ho, (+he, (+hj, +hp))))) = kn
  +j = Len(es)
  +k = {1n+j : Nat}
  +ds = {Td2.Cs(b, k, At.Keep(xs)) : St.Stores()}
  +s = Mid(start, lim, b, old, r)
  +ys = Le.Puts(us, xs)
  +m2 = {Bm.Now(q, b, k, At.Keep(xs), ks, m1) : H.Mem()}
  +th = {Td2.there(b, k, At.Keep(xs), c, q, fq, pg, At.long(b, q, le)) : St.There(ds, c)}
  +sm = {(%Equal.sym(Mm.Buffers, w, St.After(ds, c), ew) : Wa.Same0(c, _); Wa.same0(ds, c, th, {==})) : Wa.Same0(c, w)}
  +wc = {waits(es, id, two, u, c, en, wa) : Nw.Waits.at(c, two, None{}, es, id)}
  +ww = {waits.on(es, id, two, c, w, sm, wc) : Nw.Waits.at(w, two, None{}, es, id)}
  +af = {(%Equal.sym(Mm.Buffers, w, St.After(ds, c), ew) : Bm.After(m2, n, ms, _, Frames(es, gs), k, ks, s); Bm.after(q, b, k, At.Keep(xs), ks, m1, n, ms, c, Frames(es, gs), start, lim, old, r, fq, pg, le, hb, K.le.trans(k, 8n, 24n, lj, {==}), Td2.keep.few(Td2.Alone(T.D(xs, G.Me()), T.D(xs, G.Mode()))), frames.len(es, gs), e, f, t, ends, ap, wt)) : Bm.After(m2, n, ms, w, Frames(es, gs), k, ks, s)}
  (((At.stays(us, xs, G.Rel(), Cn.Rel(two), rv, ok, of, {==}, hr), At.stays(us, xs, G.On(), 1, rv, ok, of, {==}, ho)), (At.stays(us, xs, G.Ent(), Gr.U(k), rv, ok, of, {==}, he), (fc, (ripe(j, xs, ys, lj, hp, rp), At.stays(us, xs, G.Join(), 1, rv, ok, of, {==}, hj))))),
    (last(j, ys, w, two, s, phase5(es, id, two, w, ww), la), (ww, joined(m2, n, ms, w, Frames(es, gs), k, ks, s, Wa.space0(n, c, w, sm, s, sp), af))))
