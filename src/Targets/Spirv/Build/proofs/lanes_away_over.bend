# The first lane away without work: where its pass lands
# ======================================================
#
# It waits on (Ll.Rest of ./lanes_left_law.bend), or it goes home (Homes: Home of ./lanes_away_law.bend without the clause of the phase, for which see handover/away/phase_false.txt).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/park_look_text.bend as Lk
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_away.bend as Wa
import ../../Machine/proofs/work_away_end.bend as Ae
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_ends.bend as En
import ./lanes_away_front.bend as Af
import ./lanes_away_idle.bend as Ai
import ./lanes_away_kept.bend as Ak
import ./lanes_away_look.bend as Al
import ./lanes_away_middle.bend as Am
import ./lanes_away_rests.bend as Ar
import ./lanes_away_wants.bend as Aw
import ./lanes_lane.bend as La
import ./lanes_left_law.bend as Ll
import ./lanes_owner_start.bend as Lo
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

# what stays through the look: all but Run, CH, Stage and T
def Keep(+ea: U32) -> L.Sets():
  [L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Late.var(), 0}, L.Known{G.Mode(), G.Mode.many()}]

def keep.of(+two: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +us: Xs(), h: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> Gc.And(L.Room(us), L.Has.all(Keep(ea), us)):
  match h:
    case Tuple{+r, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+lt, Tuple{_, Tuple{+fa, Tuple{+go, Tuple{+ag, _}}}}}}}}}}}}, Tuple{_, Tuple{_, Tuple{+mo, _}}}}}:
      (r, (fa, (go, (ag, (lt, (mo, Unit{}))))))

def keep.sets(go: Bool, +ea: U32, +t: U32, +links: Nat, +rec: Nat, +ws: Xs(), +r: L.Room(ws), +h: L.Has.all(Keep(ea), ws)) -> L.Has.all(Keep(ea), L.Puts(V.Un(Lk.Sets(go, t), Lk.Areas(links, rec)), ws)):
  match go:
    case True{}:
      L.keep(Keep(ea), V.Un(Lk.Sets(True{}, t), Lk.Areas(links, rec)), [Ma.Run(), G.CH(), G.Stage(), G.T()], ws, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))
    case False{}:
      L.keep(Keep(ea), V.Un(Lk.Sets(False{}, t), Lk.Areas(links, rec)), [G.T()], ws, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

def keeps(+ea: U32, +two: Nat, +id: Nat, +x: U32, +wish: U32, +idle: U32, +us: Xs(), h: Gc.And(L.Room(us), L.Has.all(Keep(ea), us))) -> L.Has.all(Keep(ea), En.Vars(x, wish, idle, Ar.Rs(two, id), L.Puts(Wa.Off(), us))):
  match h:
    case Tuple{+r, +a}:
      keep.sets(Ae.Go(x, wish, idle), ea, Lk.Tired(wish, U32.add(idle, 1)), Ar.Half(two), id, L.Puts(Wa.Off(), us), L.room.puts(Wa.Off(), us, r), L.keep(Keep(ea), Wa.Off(), [Ma.Run()], us, r, {==}, {==}, a, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

# THE WAY HOME
def Rows() -> L.Sets():
  [L.Known{G.Stage(), 11}, L.Known{Ma.Run(), 1}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}]

def Homes(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +ds: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{Me.St{ys, ds}} : Maybe<&2, Me.St>}, Bt.Vars.has(vs, Ma.Run(), 1)), Gc.And(L.Has.all(Rows(), ys), Gc.And(Bt.Vars.has(ys, G.Late.var(), 0), Gc.And(La.Wants(0n, two, Me.St{ys, ds}), Bt.Vars.has(ys, G.CH(), 0)))))

def Lands(+two: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.Alt(Ll.Rest(0, vs, bs), Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, ds => Homes(two, vs, bs, ys, ds))))

def lands.of(go: Bool, +two: Nat, +ea: U32, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +ds: Mm.Buffers, +run: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{Me.St{ys, ds}} : Maybe<&2, Me.St>}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +wa: La.Wants(0n, two, Me.St{ys, ds}), h: Ae.Lands(go, ys), k: L.Has.all(Keep(ea), ys)) -> Lands(two, vs, bs):
  match go h k:
    case True{} Tuple{+st, Tuple{+ch, +rn}} Tuple{+fa, Tuple{+gs, Tuple{+ag, Tuple{+lt, _}}}}:
      Inr{(ys, (ds, ((run, ru), ((st, (rn, (fa, (gs, (ag, Unit{}))))), (lt, (wa, ch))))))}
    case False{} Tuple{_, +rn} _:
      Inl{(ru, (ys, (ds, (run, rn))))}

def mode(+ea: U32, +ys: Xs(), h: L.Has.all(Keep(ea), ys)) -> Bt.Vars.has(ys, G.Mode(), G.Mode.many()):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, _}}}}}:
      m

# what the pass up to Work.start gives
def Came(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +ws: Xs()) -> Data:
  Gc.And({Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Rest(), 0, ws, cs) : Maybe<&2, Me.St>}, Gc.And({Am.Many(e) == True{} : Bool}, Ak.Near(e, kk, two, bs, cs)))

def came(+two: Nat, +b: Bool, +pk: U32, +pc: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), h: Af.Front(two, b, pk, pc, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws)) -> Came(two, vs, bs, e, kk, cs, ws):
  match h:
    case Tuple{Tuple{+run, Tuple{Tuple{+en, _}, +n}}, _}:
      (run, (en, n))

def lands.at(+two: Nat, +b: Bool, +pk: U32, +ea: U32, +gr: U32, +vs: Xs(), +bs: Mm.Buffers, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +ws: Xs(), +us: Xs(), +id: Nat, +x: U32, +idle: U32, +solo: U32, +ds: Mm.Buffers, +sm: Sw.Small(two), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +l: S.Link.is(bs, two, G.At.ground(), gr), +ha: Aw.Has(bs, gr), +kp: Gc.And(L.Room(us), L.Has.all(Keep(ea), us)), +lk: Al.Look(two, cs, b, id, x, idle, solo, pk), c: Came(two, vs, bs, e, kk, cs, ws), h: En.Ends(ws, cs, L.Puts(Wa.Off(), us), cs, Ar.Half(two), id, b, x, Me.Bit(q), idle, solo, pk, ds)) -> Lands(two, vs, bs):
  match c h:
    case Tuple{+run, Tuple{+en, +n}} Tuple{+end, Tuple{+ld, Tuple{+o, _}}}:
      +ys = {En.Vars(x, Me.Bit(q), idle, Ar.Rs(two, id), L.Puts(Wa.Off(), us)) : Xs()}
      +ks = {keeps(ea, two, id, x, Me.Bit(q), idle, us, kp) : L.Has.all(Keep(ea), ys)}
      lands.of(Ae.Go(x, Me.Bit(q), idle), two, ea, vs, bs, ys, ds, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs), T.Code(De.Rest(), 0, ws, cs), Some{Me.St{ys, ds}}, run, end), ru,
        Aw.wants(two, id, e, kk, gr, ys, bs, cs, ds, sm, Ar.fits(two, cs, b, id, x, idle, solo, pk, sm, lk), en, n, o, l, mode(ea, ys, ks), ha), ld, ks)

# LEMMA
def lands(+two: Nat, +b: Bool, +pk: U32, +pc: U32, +k: Nat, +ea: U32, +rv: U32, +gr: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +sm: Sw.Small(two), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +l: S.Link.is(bs, two, G.At.ground(), gr), +ha: Aw.Has(bs, gr), h: Ai.Idles(two, b, pk, pc, k, ea, rv, vs, bs, xs, ep, w)) -> Lands(two, vs, bs):
  match h:
    case Tuple{+e, Tuple{+kk, Tuple{+cs, Tuple{+q, Tuple{+fr, Tuple{+ws, Tuple{+fo, Tuple{+us, Tuple{+rd, Tuple{+id, Tuple{+x, Tuple{+idle, Tuple{+solo, Tuple{+lk, Tuple{+ds, +en}}}}}}}}}}}}}}}:
      lands.at(two, b, pk, ea, gr, vs, bs, e, kk, cs, q, ws, us, id, x, idle, solo, ds, sm, ru, l, ha, keep.of(two, b, pk, k, ea, rv, q, fr, pc, us, rd), lk, came(two, b, pk, pc, k, 0n, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, fo), en)
