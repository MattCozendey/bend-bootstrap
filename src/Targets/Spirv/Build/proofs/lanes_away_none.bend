# The first lane away has no task: how its pass runs
# ==================================================
#
# From what the lane has (lanes_away_known.bend), when the state says that it has no task (Idle of ./lanes_away_task.bend): the pass is the one of ./lanes_away_idle.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as Aq
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_begin.bend as Ab
import ./lanes_away_deal.bend as Ae
import ./lanes_away_front.bend as Af
import ./lanes_away_goes.bend as Ag
import ./lanes_away_idle.bend as Ai
import ./lanes_away_known.bend as Ak
import ./lanes_away_look.bend as Al
import ./lanes_away_opened.bend as Ao
import ./lanes_away_saves.bend as As
import ./lanes_away_state.bend as Ap
import ./lanes_away_task.bend as At
import ./lanes_away_went.bend as An
import ./lanes_away_words.bend as Aw
import ./lanes_home_kept.bend as Hk
import ./lanes_lane_sets.bend as Ls
import ./lanes_left_given.bend as Lg
import ./lanes_now.bend as N
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def one(+two: Nat, +us: Mm.Buffers, +i: U32, +x: U32, +y: U32, +a: S.Link.is(us, two, i, x), +b: S.Link.is(us, two, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(us, two, i), Some{y}, Equal.sym(Maybe<&2, U32>, S.Link(us, two, i), Some{x}, a), b))

# no entry is offered
def offers(+two: Nat, +us: Mm.Buffers, +m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +l: S.Link.is(us, two, 44, 0), h: As.Same(two, us, m, jo, se, rd, fc, rp)) -> {fc == 0 : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{+a, _}}}:
      one(two, us, 44, fc, 0, a, l)

def vars(+m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +vs: Xs(), +z: {fc == 0 : U32}, h: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs)) -> L.Has.all(Ab.Vars(m, 0n, rd), vs):
  match h:
    case Tuple{+a, Tuple{_, Tuple{_, Tuple{+d, Tuple{+e, _}}}}}:
      (a, ((%z : Bt.Vars.has(vs, G.Fc(), _); e), (d, Unit{})))

def Seens(+two: Nat, +bs: Mm.Buffers, +b: Bool) -> Data:
  Hp.Ex(List<&2, D.Seen>, sn => Sn.Seens(8n, 0n, sn, bs, two, 0n, b, Gr.U(0n)))

def seens.of(+two: Nat, +bs: Mm.Buffers, +b: Bool, h: Sn.Some.seen(Nil{}, 8n, 0n, bs, two, 0n, b, Gr.U(0n), Nil{})) -> Seens(two, bs, b):
  match h:
    case Tuple{+sn, Tuple{+a, _}}:
      (sn, a)

def seens(+two: Nat, +w: Nat, +bs: Mm.Buffers, +b: Bool, +gv: Lg.Given(two, w, bs)) -> Seens(two, bs, b):
  seens.of(two, bs, b, Sn.seens(8n, Nil{}, 0n, 0n, bs, two, 0n, b, Nil{}, {==}, {==}, {==}, Ab.theres(two, w, bs, gv), Unit{}, Unit{}))

# The pass
# --------

def Runs(+two: Nat, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat) -> Data:
  Hp.Ex(U32, rv => Hp.Ex(U32, w => Ai.Idles(two, Ao.Reads(r), pk, Pt.Piece.of(cl), m, gr, rv, vs, bs, xs, e, w)))

def wides(+two: Nat, +w: Nat, +bs: Mm.Buffers, h: Lg.Given(two, w, bs)) -> Gc.Le(w, 64n):
  match h:
    case Tuple{_, Tuple{+a, _}}:
      a

def runs.on(+two: Nat, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +pk: U32, +cl: U32, +gr: U32, +rv: U32, +xs: Xs(), +m: Nat, +sm: Sw.Small(two), +lg: Hk.Long(two, bs), +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +n64: Gc.Le(List.length(&2, U32, xs), 64n), +o: {Aq.Open(Gr.Nth(0n, xs)) == 0n : Nat}, +g: Ag.NoGoes(xs, pk), +l17: S.Link.is(bs, two, 17, 0), +l: Al.Looks(two, bs, Ao.Reads(r), pk), h: An.Fronts(two, Ao.Reads(r), pk, cl, m, 0n, gr, rv, vs, bs, xs, e)) -> Runs(two, r, e, vs, bs, pk, cl, gr, xs, m):
  match h:
    case Tuple{+w, +fo}:
      (rv, (w, Ai.idles(two, Ao.Reads(r), pk, Pt.Piece.of(cl), m, gr, rv, vs, bs, xs, e, w, sm, lg, pz, n64, o, g, l17, l, fo)))

def Had(+two: Nat, +w: Nat, +bs: Mm.Buffers, +pk: U32) -> Data:
  Gc.And(Lg.Given(two, w, bs), Gc.And({U32.is_ne(pk, 0) == True{} : Bool}, S.Link.is(bs, two, G.At.park(), pk)))

def had(+two: Nat, +w: Nat, +tn: U32, +b: Bool, +pk: U32, +cl: U32, +gr: U32, +vs: Xs(), +bs: Mm.Buffers, h: Ao.Mine(two, w, tn, b, pk, cl, gr, vs, bs)) -> Had(two, w, bs, pk):
  match h:
    case Tuple{Tuple{_, Tuple{+gv, +n}}, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+lp, _}}}}, _}, _}}:
      (gv, (n, lp))

def runs.go(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +rd: U32, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), +en: An.Entries(m, 0n, rd, vs), +bf: Ak.Before(N.Prog.two(g), w, w0, r, e, vs, bs, xs),
    +no: {S.Nats.has(S.Tasks.lanes(N.All.tasks(a)), 0n) == False{} : Bool}, +l17: S.Link.is(us, N.Prog.two(g), 17, 0), h: Had(N.Prog.two(g), w, bs, pk), b: Ak.Before(N.Prog.two(g), w, w0, r, e, vs, bs, xs), p: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), se: Seens(N.Prog.two(g), bs, Ao.Reads(r))) -> Runs(N.Prog.two(g), r, e, vs, bs, pk, cl, gr, xs, m):
  match h b p se:
    case Tuple{+gv, Tuple{+pz, +lp}} Tuple{Tuple{Tuple{+lg, _}, _}, Tuple{_, Tuple{+sh, Tuple{+ln, _}}}} Tuple{+cs, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+rn, Tuple{+dl, _}}, _}}}}}}}} Tuple{+sn, +sq}:
      +two = N.Prog.two(g)
      +sm = {Ab.small(two, w, bs, gv) : Sw.Small(two)}
      +hw = {wides(two, w, bs, gv) : Gc.Le(w, 64n)}
      +ls = {Ae.len(xs, w, w0, ln, hw) : Gc.And(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0))}
      +l6 = {K.p2.fst(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0), ls) : Gc.Le(List.length(&2, U32, xs), 64n)}
      +su = {Ae.shown(xs, two, r, e, bs, us, sm, Af.fit(two, bs, lg), wr, l6, sh) : N.Shows(xs, us, two, N.Other(r), e)}
      runs.on(two, r, e, vs, bs, pk, cl, gr, D.Readies(8n, 0n, sn, Gr.U(0n), rd), xs, m, sm, lg, pz, l6,
        Ae.none(g, q, s, r, e, w, w0, xs, us, N.All.tasks(a), sm, h1, K.p2.snd(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0), ls), eb, su, no, rn),
        Ag.not(g, q, s, r, e, w, cs, us, sm, N.All.tasks(a), xs, pk, Inl{no}, Ae.taker(g, q, s, r, e, w, w0, xs, cs, us, N.All.tasks(a), h1, ln, su, dl)),
        Aw.link(two, bs, us, 17, 0, sm, {==}, wr, l17), Al.looks(i, g, q, s, r, e, w, w0, a, us, bs, pk, gv, sm, wr, lp, pa),
        An.went(two, w, w0, tn, r, e, pk, cl, gr, m, 0n, rd, vs, bs, xs, sn, hw, mi, en, sq, bf))

# LEMMA
def runs(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us),
    t: At.Idle(N.All.tasks(a), N.Prog.two(g), us), h: Ak.Words(N.Prog.two(g), w, w0, r, e, vs, bs, us, xs, m, jo, se, rd, fc, rp)) -> Runs(N.Prog.two(g), r, e, vs, bs, pk, cl, gr, xs, m):
  match t h:
    case Tuple{+no, Tuple{+l17, Tuple{+l44, _}}} Tuple{Tuple{Tuple{+lo, _}, +sa}, +bf}:
      +two = N.Prog.two(g)
      +hd = {had(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi) : Had(two, w, bs, pk)}
      runs.go(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, rd, h1, mi, eb, wr, pa, vars(m, jo, se, rd, fc, rp, vs, offers(two, us, U32.from_nat(m), jo, se, rd, fc, rp, l44, sa), lo), bf, no, l17, hd, bf, pa,
        seens(two, w, bs, Ao.Reads(r), K.p2.fst(Lg.Given(two, w, bs), Gc.And({U32.is_ne(pk, 0) == True{} : Bool}, S.Link.is(bs, two, G.At.park(), pk)), hd)))
