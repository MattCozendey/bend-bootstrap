# The board of a lane from 1 on
# =============================
#
# From N.Lanes.now and the tasks: what the numbers of Report say of the lane 1 + i, in each mode.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../../../Compiler/Native/impl.bend as Wd
import ./lanes_fresh_code.bend as Fc
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_boards.bend as Bo
import ./lanes_end_ids.bend as Id
import ../../Machine/proofs/report_text.bend as Y
import ./lanes_end_lead.bend as Le
import ./lanes_end_lanes.bend as La
import ./lanes_end_pages.bend as Pg
import ./lanes_end_report.bend as Er
import ./lanes_end_says.bend as Sa
import ./lanes_end_shown.bend as Sh
import ./lanes_end_step.bend as St
import ./lanes_end_tasks.bend as Ta

# One lane of N.Lanes.now
# -----------------------

def Lane.one(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(Gc.And(S.View.of(bs, 1n+l, N.Prog.two(g), v), Gc.And(N.Status.right(v), Fc.Blank(N.Prog.nums(g), v, Wd.Wd.raw{Nil{}}))), Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(l, cs, p, n, c))),
    Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(t, g, e, o, ts, said, cs, bs, v, p, n, c, l)))))

def at.if(q: Bool, +j: Nat, +l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +eq: {Nat.is_eq(l, j) == q : Bool}, +h: {Nat.is_lt(l, 1n+j) == True{} : Bool}, a: Lane.one(t, g, e, o, ts, said, cs, bs, p, n, c, j), next: {Nat.is_lt(l, j) == True{} : Bool} -> Lane.one(t, g, e, o, ts, said, cs, bs, p, n, c, l)) -> Lane.one(t, g, e, o, ts, said, cs, bs, p, n, c, l):
  match q:
    case True{}:
      %Equal.sym(Nat, l, j, K.eq.nat(l, j, eq)) : Lane.one(t, g, e, o, ts, said, cs, bs, p, n, c, _)
      a
    case False{}:
      next(K.lt.before(l, j, h, eq))

def at(k: Nat, +l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +h: {Nat.is_lt(l, k) == True{} : Bool}, a: N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Lane.one(t, g, e, o, ts, said, cs, bs, p, n, c, l):
  match k a:
    case 0n _:
      K.lt.zero(Lane.one(t, g, e, o, ts, said, cs, bs, p, n, c, l), l, h)
    case 1n++j Tuple{a, +more}:
      at.if(Nat.is_eq(l, j), j, l, t, g, e, o, ts, said, cs, bs, p, n, c, {==}, h, a, g1 => at(j, l, t, g, e, o, ts, said, cs, bs, p, n, c, g1, more))

# The lane knows the epoch
# ------------------------

def lt.same(+e: U32) -> {U32.is_lt(e, e) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(e, e), Nat.is_lt(U32.to_nat(e), U32.to_nat(e)), Nt.lt.to(e, e)) : {_ == False{} : Bool}
  Ut.lt.no(U32.to_nat(e), U32.to_nat(e), K.le.refl(U32.to_nat(e)))

# a link in one view of a slice is there in each
def link.move(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +x: U32, +sm: Sw.Small(two), +hi: Gc.Le(1n+i, 128n), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(bs, l, two, u), h: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(u, two, Gr.U(i), x):
  Sw.slot.link(bs, l, two, u, i, x, Ln.fits(two, sm), hi, uw, Sw.link.slot(bs, l, two, v, i, x, Ln.fits(two, sm), vw, h))

# what the state has of a lane of this epoch
def Now(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 1n+l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(t, g, e, o, ts, said, cs, bs, v, p, n, c, l))))

def now.of(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +l: Nat, +sm: Sw.Small(N.Prog.two(g)), a: Lane.one(t, g, e, o, ts, said, cs, bs, p, n, c, l), h: N.Lane.link(bs, N.Prog.two(g), 1n+l, G.At.epoch(), e)) -> Now(t, g, e, o, ts, said, cs, bs, p, n, c, l):
  match a h:
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inr{x}}} _:
      (v, (vw, x))
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inl{Tuple{Tuple{+x, Tuple{a, b}}, _}}}} Tuple{+u, Tuple{+uw, i}}:
      +eq = {Id.link.one(v, N.Prog.two(g), G.At.epoch(), x, e, a, link.move(bs, 1n+l, N.Prog.two(g), u, v, 47n, e, sm, {==}, uw, vw, i)) : {x == e : U32}}
      K.ft(Now(t, g, e, o, ts, said, cs, bs, p, n, c, l), Equal.trans(Bool, True{}, U32.is_lt(e, e), False{}, Equal.sym(Bool, U32.is_lt(e, e), True{}, (%eq : {U32.is_lt(_, e) == True{} : Bool}; b)), lt.same(e)))

# The numbers of the lane
# -----------------------

# what is known of r for the lane 1 + i before the state is asked: its variables, and the word of the pieces that it read
def Reads(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +two: Nat, +yb: Mm.Buffers) -> Data:
  Gc.And(La.Saved(r, en, jo, rd, 1n+i, two, yb), Gc.And({La.Rep.me(r) == Gr.U(1n+i) : U32}, Gc.And({La.Rep.lo(r) == Pg.Lo.of(La.Rep.p(r), i) : U32}, S.Link.is(yb, two, U32.add(G.At.pieces(), Me.Bit(Er.Rep.bank(r))), La.Rep.p(r)))))

# the bit for a full piece, the pages, and whether it may be free
def Fits(+r: Er.Rep, +i: Nat, +ks: S.Cells, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(Hp.Ex(Bool, b => {Sa.Rep.full(r) == Me.Bit(b) : U32}), Gc.And(Pg.Right(Sa.Rep.pages(r), ks, i, p, c), La.Placed(r, i, k)))

def Lane.idle(+r: Er.Rep, +i: Nat, +two: Nat, +yb: Mm.Buffers, +ts: Sh.Tasks()) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(yb, 1n+i, two, v), Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+i)), Gc.And(N.Offers.none(two, v), Gc.Alt({Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}, Gc.And(S.Link.is(v, two, 17, 0), Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0))))))))

def nonzero(+i: Nat, +h: {U32.to_nat(Gr.U(1n+i)) == 1n+i : Nat}) -> {U32.is_eq(Gr.U(1n+i), 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(Gr.U(1n+i), 0), Nat.is_eq(U32.to_nat(Gr.U(1n+i)), 0n), Nt.eq.to(Gr.U(1n+i), 0)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(Gr.U(1n+i)), 1n+i, h) : {Nat.is_eq(_, 0n) == False{} : Bool}
  {==}

def not.zero(+m: U32, +i: Nat, +hi: Gc.Le(2n+i, 64n), +e: {m == Gr.U(1n+i) : U32}) -> {U32.is_ne(m, 0) == True{} : Bool}:
  %Equal.sym(U32, m, Gr.U(1n+i), e) : {U32.is_ne(_, 0) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(1n+i), 0), False{}, nonzero(i, La.number(i, hi))) : {Bool.not(_) == True{} : Bool}
  {==}

def epoch.of(r: Er.Rep, +v: Mm.Buffers, +two: Nat, +e: U32, +h: Sh.Has(v, two, Sh.Rep.sees(r)), +a: S.Link.is(v, two, G.At.epoch(), e)) -> {Sa.Rep.epoch(r) == e : U32}:
  match r h:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +h:
      La.epoch.is(Sh.Rep.sees(Er.Rep{b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), v, two, e, h, a)

def no.and(a: Bool) -> {a && False{} == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a lane that left is not free
def gone.busy(r: Er.Rep, +v: Mm.Buffers, +two: Nat, h: Sh.Has(v, two, Sh.Rep.sees(r)), a: S.Link.is(v, two, 17, 4)) -> {Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}:
  match r h:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{_, Tuple{Tuple{c, _}, _}}:
      %Equal.sym(U32, wk, 4, Id.link.one(v, two, 17, wk, 4, c, a)) : {Y.Free(me, as, _, fl, p) == False{} : Bool}
      no.and(U32.is_ne(U32.or(me, as), 0))

def idle.free(+r: Er.Rep, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: Id.Spots(), +owns: Le.Ids(), +wants: Le.Ids(), +said: Le.Ids(), +has: Sh.Has(v, two, Sh.Rep.sees(r)), h: N.Lane.free(two, v, bs, notes, owns, wants, said)) -> Gc.Alt({Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}, Gc.And(S.Link.is(v, two, 17, 0), Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0)))):
  match h:
    case Inl{a}:
      Inr{a}
    case Inr{Tuple{a, _}}:
      Inl{gone.busy(r, v, two, has, a)}

def idle.of(+r: Er.Rep, +i: Nat, +two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +ts: Sh.Tasks(), +vw: S.View.of(yb, 1n+i, two, v), +bs: Mm.Buffers, +notes: Id.Spots(), +owns: Le.Ids(), +wants: Le.Ids(), +said: Le.Ids(), +has: Sh.Has(v, two, Sh.Rep.sees(r)), h: Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+i)), N.Lane.free(two, v, bs, notes, owns, wants, said))) -> Lane.idle(r, i, two, yb, ts):
  match h:
    case Inl{a}:
      (v, (vw, Inl{a}))
    case Inr{+a}:
      (v, (vw, Inr{(Ta.free.none(two, v, bs, notes, owns, wants, said, a), idle.free(r, two, v, bs, notes, owns, wants, said, has, a))}))

def fits.of(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Sh.Tasks(), +said: Le.Ids(), +ks: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +sm: Sw.Small(N.Prog.two(g)), +hi: Gc.Le(2n+i, 64n), +wh: M.Whole(yb, 1), +re: N.Cells.real(N.Prog.layout(g), yb, ks), +w: La.Where(r, i, p, k, c, ks), +sv: La.Saved(r, en, jo, rd, 1n+i, N.Prog.two(g), yb), +me: {La.Rep.me(r) == Gr.U(1n+i) : U32},
  h: Now(t, g, e, o, ts, said, ks, yb, p, k, c, i)) -> Gc.And(Fits(r, i, ks, p, k, c), Gc.And({Sa.Rep.epoch(r) == e : U32}, Lane.idle(r, i, N.Prog.two(g), yb, ts))):
  match h:
    case (+v, (+vw, (+ep, (fu, (_, (fr, +pn)))))):
      +two = {N.Prog.two(g) : Nat}
      +has = {La.see.of(r, en, jo, rd, 1n+i, two, yb, v, sm, vw, sv) : Sh.Has(v, two, Sh.Rep.sees(r))}
      +al = {K.p2.fst(V.All(Er.Rep.cells(r), La.Areas(two), Ln.Start(1n+i, two), yb), V.All(St.Own.cells(Sh.Rep.own(r, en, jo, rd), Nil{}), La.Areas(two), Ln.Start(1n+i, two), yb), K.p2.snd(Gc.Le(Sh.Rep.k(r), 8n), Gc.And(V.All(Er.Rep.cells(r), La.Areas(two), Ln.Start(1n+i, two), yb), V.All(St.Own.cells(Sh.Rep.own(r, en, jo, rd), Nil{}), La.Areas(two), Ln.Start(1n+i, two), yb)), sv)) : V.All(Er.Rep.cells(r), La.Areas(two), Ln.Start(1n+i, two), yb)}
      +ee = {epoch.of(r, v, two, e, has, ep) : {Sa.Rep.epoch(r) == e : U32}}
      ((La.full.is(r, v, two, has, fu), (La.pages(g, e, i, ks, yb, v, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i), r, sm, not.zero(La.Rep.me(r), i, hi, me), ee, wh, re, vw, al, has, w, pn), La.placed(r, i, k, La.free(r, i, p, k, c, ks, me, hi, w), La.few(g, e, i, ks, yb, v, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i), r, ee, has, pn)))),
        (ee, idle.of(r, i, two, yb, v, ts, vw, yb, N.Cells.notes(ks), S.Tasks.owns(ts), S.Tasks.wants(ts), said, has, fr)))
