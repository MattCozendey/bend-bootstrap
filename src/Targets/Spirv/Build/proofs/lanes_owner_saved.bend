# The first lane has decided, and saves its words
# ===============================================
#
# The run of the pass (./lanes_owner_done.bend) and the run of Save.code after it (./lanes_first_saves.bend) in one: what the words are that it saves, and which words it wrote since it decided (./lanes_owner_writes.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/known_writes.bend as Kw
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_lane.bend as L
import ./lanes_save_plain.bend as Sp
import ./lanes_first_saves.bend as Fs
import ./lanes_first_ends.bend as Fe
import ./lanes_owner_keeps.bend as Ke
import ./lanes_owner_writes.bend as Lw
import ./lanes_owner_steps.bend as Os

def Xs() -> Data:
  List<&2, U32>

# what the pass does not change: the machine, and Join
type Rests is Data:
  Rests{pc: U32, fp: U32, alt: U32, sp: U32, acc: U32, join: U32}

def Has(z: Rests, +vs: Xs()) -> Data:
  match z:
    case Rests{+pc, +fp, +alt, +sp, +acc, +join}:
      Gc.And(Bt.Vars.has(vs, Ma.Pc(), pc), Gc.And(Bt.Vars.has(vs, Ma.Fp(), fp), Gc.And(Bt.Vars.has(vs, Ma.Alt(), alt), Gc.And(Bt.Vars.has(vs, Ma.Sp(), sp), Gc.And(Bt.Vars.has(vs, Ma.Acc(), acc), Bt.Vars.has(vs, G.Join(), join))))))

# what it saves. ru: whether it has turns
def Kept(z: Rests, +ru: Bool, +k: Nat, +rv: U32, +rp: U32, +sp: U32) -> Fs.Kept:
  match z:
    case Rests{pc, fp, alt, s, acc, join}:
      Fs.Kept{pc, fp, alt, s, acc, Fe.Fc.end(ru, k, rp), U32.from_nat(k), join, Fe.Spec.end(ru, k, sp), Fe.Ready.end(ru, k, rv)}

# STATEMENT. es: after the pass, y: when the words are saved. v: what the lane sees after the pass. o: whether it goes on over an entry without a record. n: how many entries are offered
def Saved(+two: Nat, +a: Nat, +h: Fs.Kept, +n: Nat, +ws2: Xs(), +bs: Mm.Buffers, +es: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(Bool, o => Hp.Ex(Xs(), ws3 => Hp.Ex(Mm.Buffers, y => Gc.And(S.View.of(es, 0n, two, v), Gc.And({T.Code(L.Save.code(), 0, ws2, es) == Some{Me.St{ws3, y}} : Maybe<&2, Me.St>}, Gc.And(S.View.of(y, 0n, two, St.After(Sp.Saved(Fs.Has.of(h, two, n), o, Nil{}), v)), Gc.And(Fs.Over(o, h, n, v, two), Lw.Wrote(Lw.Places(), two, a, bs, y)))))))))

# Its parts
# ---------

# the variables stay in the pass
def keeps(z: Rests, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +run: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +hs: Bt.Vars.has(vs, G.Stage(), 9), +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0), h: Has(z, vs)) -> Has(z, ws):
  match z h:
    case Rests{+pc, +fp, +alt, +sp, +acc, +jo} Tuple{+a, (+b, (+c, (+d, (+e, +f))))}:
      (Ke.keeps(Ma.Pc(), pc, 0, vs, bs, ws, cs, {==}, run, hs, hm, ha, a), (Ke.keeps(Ma.Fp(), fp, 0, vs, bs, ws, cs, {==}, run, hs, hm, ha, b), (Ke.keeps(Ma.Alt(), alt, 0, vs, bs, ws, cs, {==}, run, hs, hm, ha, c),
        (Ke.keeps(Ma.Sp(), sp, 0, vs, bs, ws, cs, {==}, run, hs, hm, ha, d), (Ke.keeps(Ma.Acc(), acc, 0, vs, bs, ws, cs, {==}, run, hs, hm, ha, e), Ke.keeps(G.Join(), jo, 0, vs, bs, ws, cs, {==}, run, hs, hm, ha, f))))))

def vars(z: Rests, +ru: Bool, +k: Nat, +rv: U32, +rp: U32, +sp: U32, +ws: Xs(), h: Has(z, ws), +he: Bt.Vars.has(ws, G.Ent(), U32.from_nat(k)), +hr: Bt.Vars.has(ws, G.Ripe(), Fe.Fc.end(ru, k, rp)), +hs: Bt.Vars.has(ws, G.Spec(), Fe.Spec.end(ru, k, sp)), +hy: Bt.Vars.has(ws, G.Ready(), Fe.Ready.end(ru, k, rv))) -> Fs.Vars(Kept(z, ru, k, rv, rp, sp), ws):
  match z h:
    case Rests{_, _, _, _, _, _} Tuple{a, (b, (c, (d, (e, f))))}:
      ((a, (b, (c, (d, e)))), (hr, (he, (f, (hs, hy)))))

# the entries that are offered are some of those that there are
def less.pick(q: Bool, +k: Nat, +n: Nat, +e: {U32.is_lt(U32.from_nat(k), Gr.U(n)) == q : Bool}, h: {q == False{} : Bool}) -> {To.Less(k, Gr.U(n)) == Gr.U(n) : U32}:
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(k), Gr.U(n)), False{}, Equal.trans(Bool, U32.is_lt(U32.from_nat(k), Gr.U(n)), q, False{}, e, h)) : {Me.Pick(Me.Bit(_), U32.from_nat(k), Gr.U(n)) == Gr.U(n) : U32}
  {==}

def not.lt(n: Nat, k: Nat, h: Li.Le(n, k)) -> {Nat.is_lt(k, n) == False{} : Bool}:
  match n k:
    case 0n _:
      K.lt.none(k)
    case 1n+p 0n:
      K.ff(({Nat.is_lt(0n, 1n+p) == False{} : Bool}), h)
    case 1n+p 1n+q:
      not.lt(p, q, h)

def not.less(+k: Nat, +n: Nat, +h: Li.Le(n, k), +h8: Li.Le(k, 8n)) -> {U32.is_lt(U32.from_nat(k), Gr.U(n)) == False{} : Bool}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), Nu.u32.from(k)) : {U32.is_lt(_, Gr.U(n)) == False{} : Bool}
  Equal.trans(Bool, U32.is_lt(Gr.U(k), Gr.U(n)), Nat.is_lt(k, n), False{}, Wi.lt.word(k, n, Nu.fits.le(Nm.n32(), k, 8n, h8, {==}), Nu.fits.le(Nm.n32(), n, 8n, K.le.trans(n, k, 8n, h, h8), {==})), not.lt(n, k, h))

def fc.end(ru: Bool, +k: Nat, +n: Nat, +h: Li.Le(n, k), +h8: Li.Le(k, 8n)) -> {Fe.Fc.end(ru, k, Gr.U(n)) == Gr.U(n) : U32}:
  match ru:
    case True{}:
      less.pick(U32.is_lt(U32.from_nat(k), Gr.U(n)), k, n, {==}, not.less(k, n, h, h8))
    case False{}:
      {==}

# the run on the buffers gives its words
def last.of(+two: Nat, +a: Nat, +h: Fs.Kept, +f: Nat, +g: Nat, +ws2: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +es: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(es, 0n, two, v), +ha: Bt.Vars.has(ws2, G.Aside(), 0), +hm: Bt.Vars.has(ws2, G.Me(), 0), +hr: Bt.Vars.has(ws2, G.Rel(), Lw.Rel(two)), +hb: Bt.Vars.has(ws2, G.Base(), 0),
    +h8: Gc.Le(Nat.add(g, f), 8n), +w1: Lw.Wrote(Lw.Start.places(), two, a, bs, ds), +mk: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, +w3: Lw.Wrote(Lw.Last.places(), two, a, cs, es), q: Fs.Goal(h, Nat.add(f, g), two, ws2, es, v)) -> Saved(two, a, h, Nat.add(f, g), ws2, bs, es):
  match q:
    case (+o, (+ws3, (+y, (+run, (+vy, +ov))))):
      (v, (o, (ws3, (y, (vw, (run, (vy, (ov, Lw.all(two, a, f, g, bs, ds, cs, es, y, h8, w1, mk, w3, Lw.save(two, Lw.Space.end(two, a), 0, ws2, es, ws3, y, ha, hm, hr, hb, run))))))))))

def status.of(+es: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +s: U32, +sm: Sw.Small(two), h: {Me.Read(es, 0, 0) == Some{s} : Maybe<&2, U32>}, vw: S.View.of(es, 0n, two, v)) -> S.Control.is(v, 0, s):
  match vw:
    case (w, _):
      Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(es, 0, 0), Some{s}, Sc.words.at(Sl.Slice.size(two), v, es, 0, 0n, {==}, w), h)

def with.view(+z: Rests, +ru: Bool, +two: Nat, +a: Nat, +f: Nat, +g: Nat, +k: Nat, +rv: U32, +rp: U32, +sp: U32, +ws2: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +es: Mm.Buffers, +s: U32, +sm: Sw.Small(two), +ha: Bt.Vars.has(ws2, G.Aside(), 0), +hl: Bt.Vars.has(ws2, G.Fail(), 0), +hz: Has(z, ws2), +hs: S.Control.is(ds, 0, s), +ne: {U32.is_eq(s, 6) == False{} : Bool},
    +hk: Li.Le(Nat.add(f, g), k), +k8: Li.Le(k, 8n), +w1: Lw.Wrote(Lw.Start.places(), two, a, bs, ds), +mk: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, +w3: Lw.Wrote(Lw.Last.places(), two, a, cs, es), +rm: Le.Room(ws2), +hm: Bt.Vars.has(ws2, G.Me(), 0), +hr: Bt.Vars.has(ws2, G.Rel(), Lw.Rel(two)), +hb: Bt.Vars.has(ws2, G.Base(), 0),
      +he: Bt.Vars.has(ws2, G.Ent(), U32.from_nat(k)), +c0: Bt.Vars.has(ws2, G.Fc(), Gr.U(Nat.add(f, g))), +vv: Fs.Vars(Kept(z, ru, k, rv, rp, sp), ws2), x: Sigma<&2, &2, Mm.Buffers, u => Sw.View.of(es, 0n, two, u)>) -> Saved(two, a, Kept(z, ru, k, rv, rp, sp), Nat.add(f, g), ws2, bs, es):
  match x:
    case (+v, +vw):
      +n8 = {K.le.trans(Nat.add(f, g), k, 8n, hk, k8) : Li.Le(Nat.add(f, g), 8n)}
      +g8 = {(%K.add.comm(f, g) : Gc.Le(_, 8n); n8) : Gc.Le(Nat.add(g, f), 8n)}
      last.of(two, a, Kept(z, ru, k, rv, rp, sp), f, g, ws2, bs, ds, cs, es, v, vw, ha, hm, hr, hb, g8, w1, mk, w3, Fs.saves(Kept(z, ru, k, rv, rp, sp), Nat.add(f, g), two, ws2, es, v, s, rm, sm, vw,
        status.of(es, v, two, s, sm, Equal.trans(Maybe<&2, U32>, Me.Read(es, 0, 0), Me.Read(ds, 0, 0), Some{s}, Os.status.stays(two, Lw.Space.end(two, a), ds, es, sm, Lw.marked(two, a, f, g, ds, cs, es, g8, mk, w3)), hs), vw), ne, K.le.trans(Nat.add(f, g), 8n, 31n, n8, {==}), hb, hm, ha, hl, hr, c0, vv))

def rel(+two: Nat, +vs: Xs(), h: Bt.Vars.has(vs, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0))) -> Bt.Vars.has(vs, G.Rel(), Lw.Rel(two)):
  %Ln.halves(two) : Bt.Vars.has(vs, G.Rel(), Gr.U(_))
  %Gr.zero(Gr.U(Nat.double(Ln.Halves(two)))) : Bt.Vars.has(vs, G.Rel(), _)
  h

def sizes(+two: Nat, +a: Nat, +f: Nat, +g: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +es: Mm.Buffers, +g8: Gc.Le(Nat.add(g, f), 8n), +w1: Lw.Wrote(Lw.Start.places(), two, a, bs, ds), +mk: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, +w3: Lw.Wrote(Lw.Last.places(), two, a, cs, es)) -> {W.Size(es, 0) == W.Size(bs, 0) : Maybe<&2, U32>}:
  +ss = Lw.Symbols(Lw.Rel(two), Lw.Space.end(two, a))
  Equal.trans(Maybe<&2, U32>, W.Size(es, 0), W.Size(ds, 0), W.Size(bs, 0), Kw.wrote.size(Lw.Three(), ss, ds, es, 0, Lw.marked(two, a, f, g, ds, cs, es, g8, mk, w3)), Kw.wrote.size(Lw.Start.places(), ss, bs, ds, 0, w1))

# LAW. s: the status after Owner.start
def saved(+z: Rests, +ru: Bool, +two: Nat, +a: Nat, +f: Nat, +g: Nat, +k: Nat, +md: U32, +b: Bool, +rv: U32, +rp: U32, +sp: U32, +ws2: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +es: Mm.Buffers, +s: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +ha: Bt.Vars.has(ws2, G.Aside(), 0), +hl: Bt.Vars.has(ws2, G.Fail(), 0), +hz: Has(z, ws2),
    +hs: S.Control.is(ds, 0, s), +ne: {U32.is_eq(s, 6) == False{} : Bool}, +hk: Li.Le(Nat.add(f, g), k), +k8: Li.Le(k, 8n), +w1: Lw.Wrote(Lw.Start.places(), two, a, bs, ds), +mk: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, +w3: Lw.Wrote(Lw.Last.places(), two, a, cs, es), en: Fe.Ends(ws2, two, k, md, ru, b, Gr.U(Nat.add(f, g)), rv, rp, sp)) ->
    Saved(two, a, Kept(z, ru, k, rv, rp, sp), Nat.add(f, g), ws2, bs, es):
  match en:
    case (+rm, ((_, (_, (+hm, (_, (+hr, (+hb, (_, (+he, _)))))))), (+c0, (+c1, (+c2, (+c3, _)))))):
      +g8 = {(%K.add.comm(f, g) : Gc.Le(_, 8n); K.le.trans(Nat.add(f, g), k, 8n, hk, k8)) : Gc.Le(Nat.add(g, f), 8n)}
      with.view(z, ru, two, a, f, g, k, rv, rp, sp, ws2, bs, ds, cs, es, s, sm, ha, hl, hz, hs, ne, hk, k8, w1, mk, w3, rm, hm, rel(two, ws2, hr), hb, he, (%fc.end(ru, k, Nat.add(f, g), hk, k8) : Bt.Vars.has(ws2, G.Fc(), _); c0), vars(z, ru, k, rv, rp, sp, ws2, hz, he, c1, c2, c3),
        Sw.view.move(0n, two, v, bs, es, sm, vw, sizes(two, a, f, g, bs, ds, cs, es, g8, w1, mk, w3)))
