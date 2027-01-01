# An offer that a lane takes when a dispatch begins has no lost work
# ==================================================================
#
# FACT free: each offer that lanes_open.bend deals is one that ./lanes_went.bend calls free: nobody has it, nobody said it, and its work was not lost. The flags of its record are 0. If a lane still owed the record a flag, its own echo would say that the offer is not open, or said, or not wanted
# (N.Echo.now of ./lanes_now.bend). FACT begun: so the start of a dispatch is a step as ./lanes_went.bend counts it, or none.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Link/proofs/state.bend as Lk
import ./lanes_state.bend as S
import ./lanes_all_lists.bend as L
import ./lanes_links.bend as Ln
import ./lanes_taken.bend as T
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_owners.bend as O
import ./lanes_open.bend as Op
import ./lanes_given_tasks.bend as V
import ./lanes_first_back.bend as Fb
import ./lanes_fewer.bend as Fw
import ./lanes_left_which.bend as Lw
import ./lanes_lists.bend as Ls
import ./lanes_make_numbers.bend as Mn
import ./lanes_reads.bend as Rd
import ./lanes_fold.bend as Fo
import ./lanes_lost.bend as Lo
import ./lanes_went.bend as W
import ./lanes_counted_proof.bend as Cp
import ./lanes_went_deal.bend as De

# What a lane owes
# ----------------

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Echo.now of the lane l, on the words of the whole buffer
def Owes(+t: N.Turn, +o: Nat, +two: Nat, +bs: Mm.Buffers, +l: Nat, +notes: List<&2, Gc.Spot>, +ts: T.Tasks(), +said: T.Nats()) -> Data:
  Gc.Alt(Bt.Slot.is(bs, two, l, 104n, 0), Hp.Ex(Nat, id => Hp.Ex(U32, i => Hp.Ex(U32, x => Gc.And(Bt.Slot.is(bs, two, l, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n))),
    Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), Gc.And(Gc.Spots.has(notes, id, S.Record.words()),
      Gc.Alt(Gc.And(Gc.And({x == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.Alt(S.Yes(Bool.not(S.Nats.has(N.Tasks.open(ts), id))), N.Taken(t, o, bs, id))),
        Gc.And({x == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id)))))))))))))

def owes.first(+t: N.Turn, +o: Nat, +two: Nat, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: T.Tasks(), +said: T.Nats(), h: N.Echo.now(t, o, two, bs, bs, notes, ts, said)) -> Owes(t, o, two, bs, 0n, notes, ts, said):
  match h:
    case Inl{a}:
      Inl{Fb.to.slot(bs, two, 104n, G.At.echo(), 0, {==}, a)}
    case Inr{(+id, (+i, (+x, (a, (_, ((b, _), (c, (_, d))))))))}:
      Inr{(id, (i, (x, (Fb.to.slot(bs, two, 104n, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n)), {==}, a), (b, (c, d))))))}

def owes.view(+t: N.Turn, +o: Nat, +two: Nat, +bs: Mm.Buffers, +l: Nat, +v: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: T.Tasks(), +said: T.Nats(), +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: N.Echo.now(t, o, two, v, bs, notes, ts, said)) -> Owes(t, o, two, bs, l, notes, ts, said):
  match h:
    case Inl{a}:
      Inl{Sw.link.slot(bs, l, two, v, 104n, 0, Ln.fits(two, sm), vw, a)}
    case Inr{(+id, (+i, (+x, (a, (_, ((b, _), (c, (_, d))))))))}:
      Inr{(id, (i, (x, (Sw.link.slot(bs, l, two, v, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), Ln.fits(two, sm), vw, a), (b, (c, d))))))}

def owes.one(+l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: T.Tasks(), +said: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), h: Rd.One(l, t, g, e, o, ts, said, cs, bs, p, n, c), ep: N.Lane.link(bs, N.Prog.two(g), 1n+l, G.At.epoch(), e)) ->
  Owes(t, o, N.Prog.two(g), bs, 1n+l, N.Cells.notes(cs), ts, said):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inl{Tuple{Tuple{+x, Tuple{+lx, +lt}}, _}}}}:
      Empty.absurd(Owes(t, o, N.Prog.two(g), bs, 1n+l, N.Cells.notes(cs), ts, said), Lw.epochs(bs, N.Prog.two(g), 1n+l, e, x, v, sm, vw, lx, lt, ep))
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inr{Tuple{_, Tuple{_, Tuple{+ec, _}}}}}}:
      owes.view(t, o, N.Prog.two(g), bs, 1n+l, v, N.Cells.notes(cs), ts, said, sm, vw, ec)

# the lane 1 + l, if it works in the epoch e
def owes.at(k: Nat, +l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: T.Tasks(), +said: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +lt: Gc.Le(1n+l, k), h: N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+l, G.At.epoch(), e)) -> Owes(t, o, N.Prog.two(g), bs, 1n+l, N.Cells.notes(cs), ts, said):
  owes.one(l, t, g, e, o, ts, said, cs, bs, p, n, c, sm, Rd.lane.at(k, l, t, g, e, o, ts, said, cs, bs, p, n, c, h, lt), ep)

def owes.lane(l: Nat, +k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: T.Tasks(), +said: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), lt: Gc.Le(1n+l, 1n+k), f: N.Echo.now(t, o, N.Prog.two(g), bs, bs, N.Cells.notes(cs), ts, said), h: N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c), ep: N.Lane.link(bs, N.Prog.two(g), l, G.At.epoch(), e)) -> Owes(t, o, N.Prog.two(g), bs, l, N.Cells.notes(cs), ts, said):
  match l:
    case 0n:
      owes.first(t, o, N.Prog.two(g), bs, N.Cells.notes(cs), ts, said, f)
    case 1n++j:
      owes.at(k, j, t, g, e, o, ts, said, cs, bs, p, n, c, sm, lt, h, ep)

# Two words that are one
# ----------------------

def Two(+i: U32) -> Data:
  Gc.Alt({i == 2 : U32}, {i == 3 : U32})

def Same(+id: Nat, +i: U32, +jd: Nat, +j: U32) -> Data:
  {U32.add(S.Bytes(id), U32.shln(i, 2n)) == U32.add(S.Bytes(jd), U32.shln(j, 2n)) : U32}

def bytes.same(+id: Nat, +jd: Nat, +c: U32, +ni: Mn.Near(1n+id), +nj: Mn.Near(1n+jd), +e: {U32.add(S.Bytes(id), c) == U32.add(S.Bytes(jd), c) : U32}) -> {id == jd : Nat}:
  Ls.bytes.one(id, jd, Cp.less.near(id, ni), Cp.less.near(jd, nj), Ce.near.eq(c, S.Bytes(id), S.Bytes(jd), Equal.trans(U32, U32.add(c, S.Bytes(id)), U32.add(S.Bytes(id), c), U32.add(c, S.Bytes(jd)), Gr.comm(c, S.Bytes(id)),
    Equal.trans(U32, U32.add(S.Bytes(id), c), U32.add(S.Bytes(jd), c), U32.add(c, S.Bytes(jd)), e, Gr.comm(S.Bytes(jd), c)))))

def bits(-G: Type, +z: Bool, +y: Bool, +id: Nat, +jd: Nat, e: {Cp.Owed(id, Me.Bit(z)) == Cp.Owed(jd, Me.Bit(y)) : U32}) -> {z == y : Bool}:
  Equal.trans(Bool, z, As.Bit(2n, Cp.Owed(id, Me.Bit(z))), y, Equal.sym(Bool, As.Bit(2n, Cp.Owed(id, Me.Bit(z))), z, Cp.owed.bit(z, id)),
    Equal.trans(Bool, As.Bit(2n, Cp.Owed(id, Me.Bit(z))), As.Bit(2n, Cp.Owed(jd, Me.Bit(y))), y, Equal.cong(U32, Bool, x => As.Bit(2n, x), Cp.Owed(id, Me.Bit(z)), Cp.Owed(jd, Me.Bit(y)), e), Cp.owed.bit(y, jd)))

def same.ids(+id: Nat, +i: U32, +jd: Nat, +j: U32, +ni: Mn.Near(1n+id), +nj: Mn.Near(1n+jd), a: Two(i), b: Two(j), +e: Same(id, i, jd, j)) -> {id == jd : Nat}:
  match a b:
    case Inl{+x} Inl{+y}:
      bytes.same(id, jd, 8, ni, nj, (%x : {U32.add(S.Bytes(id), U32.shln(_, 2n)) == U32.add(S.Bytes(jd), 8) : U32}; (%y : {U32.add(S.Bytes(id), U32.shln(i, 2n)) == U32.add(S.Bytes(jd), U32.shln(_, 2n)) : U32}; e)))
    case Inr{+x} Inr{+y}:
      bytes.same(id, jd, 12, ni, nj, (%x : {U32.add(S.Bytes(id), U32.shln(_, 2n)) == U32.add(S.Bytes(jd), 12) : U32}; (%y : {U32.add(S.Bytes(id), U32.shln(i, 2n)) == U32.add(S.Bytes(jd), U32.shln(_, 2n)) : U32}; e)))
    case Inl{+x} Inr{+y}:
      K.ft({id == jd : Nat}, Equal.sym(Bool, False{}, True{}, bits(Unit, False{}, True{}, id, jd, (%x : {U32.add(S.Bytes(id), U32.shln(_, 2n)) == U32.add(S.Bytes(jd), 12) : U32}; (%y : {U32.add(S.Bytes(id), U32.shln(i, 2n)) == U32.add(S.Bytes(jd), U32.shln(_, 2n)) : U32}; e)))))
    case Inr{+x} Inl{+y}:
      K.ft({id == jd : Nat}, bits(Unit, True{}, False{}, id, jd, (%x : {U32.add(S.Bytes(id), U32.shln(_, 2n)) == U32.add(S.Bytes(jd), 8) : U32}; (%y : {U32.add(S.Bytes(id), U32.shln(i, 2n)) == U32.add(S.Bytes(jd), U32.shln(_, 2n)) : U32}; e))))

def same.none(+id: Nat, +i: U32, +ni: Mn.Near(1n+id), a: Two(i), +e: {0 == U32.add(S.Bytes(id), U32.shln(i, 2n)) : U32}) -> Empty:
  match a:
    case Inl{+x}:
      Cp.owed.some(False{}, id, ni, (%x : {0 == U32.add(S.Bytes(id), U32.shln(_, 2n)) : U32}; e))
    case Inr{+x}:
      Cp.owed.some(True{}, id, ni, (%x : {0 == U32.add(S.Bytes(id), U32.shln(_, 2n)) : U32}; e))

# No lane owes an offer that is open and that nobody said
# -------------------------------------------------------

# the records of the state, and the offer id in it: open, and nobody said it
def Open(+ts: T.Tasks(), +said: T.Nats(), +id: Nat) -> Data:
  Gc.And(S.Yes(S.Nats.has(N.Tasks.open(ts), id)), Gc.And(S.Yes(S.Nats.has(S.Tasks.wants(ts), id)), No(S.Nats.has(said, id))))

def clash(-G: Type, b: Bool, h: S.Yes(b), k: No(b)) -> G:
  match b:
    case True{}:
      K.ft(G, k)
    case False{}:
      K.ff(G, h)

def says.not(-G: Type, b: Bool, h: S.Yes(b), k: S.Yes(Bool.not(b))) -> G:
  match b:
    case True{}:
      K.ff(G, k)
    case False{}:
      K.ff(G, h)

def owes.why(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +id: Nat, +x: U32, +ts: T.Tasks(), +said: T.Nats(), o: Open(ts, said, id), h: Gc.Alt(Gc.And(Gc.And({x == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.Alt(S.Yes(Bool.not(S.Nats.has(N.Tasks.open(ts), id))), N.Taken(N.Turn{g, q, s, r, e, w}, w, bs, id))),
  Gc.And({x == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))))) -> Empty:
  match o h:
    case Tuple{op, _} Inl{Tuple{_, Inl{n}}}:
      says.not(Empty, S.Nats.has(N.Tasks.open(ts), id), op, n)
    case _ Inl{Tuple{_, Inr{k}}}:
      T.taken.none(g, q, s, r, e, w, bs, id, k)
    case Tuple{_, Tuple{_, no}} Inr{Tuple{_, Inl{y}}}:
      clash(Empty, S.Nats.has(said, id), y, no)
    case Tuple{_, Tuple{wa, _}} Inr{Tuple{_, Inr{n}}}:
      says.not(Empty, S.Nats.has(S.Tasks.wants(ts), id), wa, n)

def near.note(cs: S.Cells, +y: Rt.Layout, +bs: Mm.Buffers, +id: Nat, rl: N.Cells.real(y, bs, cs), wh: M.Whole(bs, 1), h: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words())) -> Mn.Near(1n+id):
  match cs rl wh h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{_, Tuple{+n, Tuple{+e, w}}} Tuple{+m, Tuple{+f, wh}} h:
      Cp.near.size(id, n, m, bs, notes, e, f, wh, Cp.middle(shown, notes, S.Spaces.spans(ss, y), U32.to_nat(U32.shrn(n, 1n)), Ls.within.app(shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), 0n, U32.to_nat(U32.shrn(n, 1n)), w)), h)

def owes.none(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +id: Nat, +i: U32, +l: Nat, +cs: S.Cells, +ts: T.Tasks(), +said: T.Nats(), +y: Rt.Layout, +rl: N.Cells.real(y, bs, cs), +wh: M.Whole(bs, 1), +ni: Mn.Near(1n+id), +a: Two(i),
  +sl: Bt.Slot.is(bs, N.Prog.two(g), l, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n))), o: Open(ts, said, id), h: Owes(N.Turn{g, q, s, r, e, w}, w, N.Prog.two(g), bs, l, N.Cells.notes(cs), ts, said)) -> Empty:
  match o h:
    case _ Inl{z}:
      same.none(id, i, ni, a, Ls.word(bs, N.Prog.two(g), l, 104n, 0, U32.add(S.Bytes(id), U32.shln(i, 2n)), z, sl))
    case Tuple{+op, Tuple{+wa, +sa}} Inr{Tuple{+jd, Tuple{+j, Tuple{+x, Tuple{+sk, Tuple{+b, Tuple{+nt, d}}}}}}}:
      +eq = {same.ids(id, i, jd, j, ni, near.note(cs, y, bs, jd, rl, wh, nt), a, b, Ls.word(bs, N.Prog.two(g), l, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), U32.add(S.Bytes(jd), U32.shln(j, 2n)), sl, sk)) : {id == jd : Nat}}
      owes.why(g, q, s, r, e, w, bs, jd, x, ts, said, (%eq : Open(ts, said, _); (op, (wa, sa))), d)

# what is known of the lanes: Others.now of ./lanes_now.bend, in parts
def Lanes(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: T.Tasks(), +said: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(N.Echo.now(t, o, N.Prog.two(g), bs, bs, N.Cells.notes(cs), ts, said), N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, o, ts, said, cs, bs, p, k, c))

def waits.none(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +id: Nat, +i: U32, +x: U32, +cs: S.Cells, +ts: T.Tasks(), +said: T.Nats(), +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +rl: N.Cells.real(N.Prog.layout(g), bs, cs), +wh: M.Whole(bs, 1), +ni: Mn.Near(1n+id),
  +a: Two(i), o: Open(ts, said, id), ln: Lanes(N.Turn{g, q, s, r, e, w}, g, e, w, ts, said, cs, bs, p, k, c), h: N.Echo.waits(bs, N.Prog.two(g), e, 0n, id, i, x)) -> Empty:
  match ln h:
    case Tuple{+ec, +la} Tuple{+l, Tuple{_, Tuple{+lt, Tuple{+ep, Tuple{Tuple{+v, Tuple{+vw, +lk}}, _}}}}}:
      owes.none(g, q, s, r, e, w, bs, id, i, l, cs, ts, said, N.Prog.layout(g), rl, wh, ni, a, Sw.link.slot(bs, l, N.Prog.two(g), v, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), Ln.fits(N.Prog.two(g), sm), vw, lk), o,
        owes.lane(l, Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, w}, g, e, w, ts, said, cs, bs, p, k, c, sm, lt, ec, la, ep))

def flag.zero(+bs: Mm.Buffers, +id: Nat, +i: U32, h: S.Note.is(bs, id, i, 0)) -> {W.Note.at(bs, id, i) == 0n : Nat}:
  Equal.cong(Maybe<&2, U32>, Nat, m => U32.to_nat(Maybe.default(&2, U32, m, 0)), Me.Read(bs, 1, U32.add(Lk.At(id), i)), Some{0}, h)

def zero.flags(+bs: Mm.Buffers, +id: Nat, h: Gc.And(S.Note.is(bs, id, 2, 0), S.Note.is(bs, id, 3, 0))) -> {W.Is.lost(bs, id) == False{} : Bool}:
  match h:
    case Tuple{a, b}:
      %Equal.sym(Nat, W.Note.at(bs, id, 2), 0n, flag.zero(bs, id, 2, a)) : {Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(W.Note.at(bs, id, 3), 3n)) == False{} : Bool}
      %Equal.sym(Nat, W.Note.at(bs, id, 3), 0n, flag.zero(bs, id, 3, b)) : {Bool.or(Nat.is_eq(0n, 3n), Nat.is_eq(_, 3n)) == False{} : Bool}
      {==}

def fresh.flags(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +id: Nat, +owns: T.Nats(), +cs: S.Cells, +ts: T.Tasks(), +said: T.Nats(), +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +rl: N.Cells.real(N.Prog.layout(g), bs, cs), +wh: M.Whole(bs, 1), +ni: Mn.Near(1n+id),
  o: Open(ts, said, id), ln: Lanes(N.Turn{g, q, s, r, e, w}, g, e, w, ts, said, cs, bs, p, k, c), h: N.Fresh.one(N.Turn{g, q, s, r, e, w}, w, owns, bs, id)) -> {W.Is.lost(bs, id) == False{} : Bool}:
  match h:
    case Inl{a}:
      zero.flags(bs, id, a)
    case Inr{Inl{Tuple{_, a}}}:
      Empty.absurd({W.Is.lost(bs, id) == False{} : Bool}, T.taken.none(g, q, s, r, e, w, bs, id, a))
    case Inr{Inr{Tuple{+i, Tuple{+x, Tuple{+a, b}}}}}:
      Empty.absurd({W.Is.lost(bs, id) == False{} : Bool}, waits.none(g, q, s, r, e, w, bs, id, i, x, cs, ts, said, p, k, c, sm, rl, wh, ni, a, o, ln, b))

# the same from the state before the dispatch
def not.lost(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(bs, 1), h: N.Body.far(fr, N.Turn{g, q, s, r, e, w}, w, a, cs, bs, m, p, k, c), +id: Nat,
  +op: S.Yes(S.Nats.has(N.Tasks.open(N.All.tasks(a)), id)), +sa: No(S.Nats.has(S.Said.ids(N.All.said(a)), id))) -> {W.Is.lost(bs, id) == False{} : Bool}:
  match h:
    case Tuple{Tuple{Tuple{Tuple{_, Tuple{+rl, _}}, _}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, +nt}, Tuple{_, Tuple{_, +fh}}}, Tuple{Tuple{+ec, _}, +la}}}}}, _}:
      fresh.flags(g, q, s, r, e, w, bs, id, S.Tasks.owns(N.All.tasks(a)), cs, N.All.tasks(a), S.Said.ids(N.All.said(a)), p, k, c, sm, rl, wh, Cp.near.open(a, cs, N.Prog.layout(g), bs, id, (nt, (rl, wh)), op),
        (op, (Cp.wants.if(S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id), N.All.tasks(a), id, {==}, op), sa)), (ec, la),
        Fw.fresh.at(L.On(S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Turn{g, q, s, r, e, w}, w, S.Tasks.owns(N.All.tasks(a)), bs, id, fh, Cp.has.right(S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a)), id, op)))

# Each offer that is dealt
# ------------------------

def open.entries(as: List<&2, S.Entry>, +more: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames()) -> S.Yes(S.Nats.has(S.Entries.open(List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})), id)):
  match as:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : {Bool.or(_, S.Nats.has(S.Entries.open(more), id)) == True{} : Bool}
      {==}
    case Con{S.Entry{+i, _, S.Phase.open{}, _}, +r}:
      Cp.or.right(Nat.is_eq(id, i), S.Nats.has(S.Entries.open(List.append(&2, S.Entry, r, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})), id), open.entries(r, more, id, o, fs))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +r}:
      open.entries(r, more, id, o, fs)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +r}:
      open.entries(r, more, id, o, fs)
    case Con{S.Entry.closed{_, _}, +r}:
      open.entries(r, more, id, o, fs)

def open.tasks(ts: T.Tasks(), +own: Maybe<&2, S.Own>, +hd: S.Hand, +pt: S.Point, +es: List<&2, S.Entry>, +id: Nat, i: O.Has(ts, S.Task{own, hd, pt, es}), +h: S.Yes(S.Nats.has(S.Entries.open(es), id))) -> S.Yes(S.Nats.has(N.Tasks.open(ts), id)):
  match ts i:
    case Nil{} i:
      Empty.absurd(S.Yes(S.Nats.has(N.Tasks.open(Nil{}), id)), i)
    case Con{+x, +r} Inl{e}:
      %Equal.sym(S.Task, x, S.Task{own, hd, pt, es}, e) : S.Yes(S.Nats.has(N.Tasks.open(Con{_, r}), id))
      Cp.has.left(S.Entries.open(es), N.Tasks.open(r), id, h)
    case Con{S.Task{_, _, _, +ys}, +r} Inr{i}:
      Cp.has.right(S.Entries.open(ys), N.Tasks.open(r), id, open.tasks(r, own, hd, pt, es, id, i, h))

def no.cat(+xs: T.Nats(), +ys: T.Nats(), +i: Nat, +a: No(S.Nats.has(xs, i)), +b: No(S.Nats.has(ys, i))) -> No(S.Nats.has(L.On(xs, ys), i)):
  %Equal.sym(Bool, S.Nats.has(L.On(xs, ys), i), Bool.or(S.Nats.has(xs, i), S.Nats.has(ys, i)), De.has.on(xs, ys, i)) : {_ == False{} : Bool}
  Fo.no.join(S.Nats.has(xs, i), S.Nats.has(ys, i), a, b)

# the state before the dispatch, on a turn that we do not name
def Was(+ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Maybe<&2, N.Far>, fr => Hp.Ex(N.Prog, g => Hp.Ex(Ss.Fix, q => Hp.Ex(Fl.Step, s => Hp.Ex(U32, r => Hp.Ex(U32, e => Hp.Ex(Nat, w => Hp.Ex(S.Cells, cs => Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
    Gc.And(Sw.Small(N.Prog.two(g)), Gc.And(M.Whole(bs, 1), N.Body.far(fr, N.Turn{g, q, s, r, e, w}, w, S.All{ts, ss, ck}, cs, bs, m, p, k, c)))))))))))))))

def was.not(+ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +id: Nat, y: Was(ts, ss, ck, bs), +op: S.Yes(S.Nats.has(N.Tasks.open(ts), id)), +sa: No(S.Nats.has(S.Said.ids(ss), id))) -> {W.Is.lost(bs, id) == False{} : Bool}:
  match y:
    case Tuple{+fr, Tuple{+g, Tuple{+q, Tuple{+s, Tuple{+r, Tuple{+e, Tuple{+w, Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+sm, Tuple{+wh, h}}}}}}}}}}}}}}:
      not.lost(fr, g, q, s, r, e, w, S.All{ts, ss, ck}, cs, bs, m, p, k, c, sm, wh, h, id, op, sa)

def free(+ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +y: Was(ts, ss, ck, bs),
  h: T.Fact(T.See{xs, ts, cs, bs, two, b, S.Said.ids(ss)}, l, id, o, fs)) -> W.In(W.Free(S.All{ts, ss, ck}, W.Lost(S.All{ts, ss, ck}, bs)), S.Named{id, o}):
  match h:
    case Tuple{Tuple{+j, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{+own, Tuple{+p, Tuple{+as, Tuple{+more, +i}}}}}}}}}, Tuple{_, Tuple{_, +n}}}:
      +hd = {W.Had(S.All{ts, ss, ck}, W.Lost(S.All{ts, ss, ck}, bs)) : W.Nats()}
      +es = {List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}) : List<&2, S.Entry>}
      +no = {K.p2.fst(No(S.Nats.has(S.Tasks.owns(ts), id)), No(S.Nats.has(S.Said.ids(ss), id)), Fo.no.on(S.Tasks.owns(ts), S.Said.ids(ss), id, n)) : No(S.Nats.has(S.Tasks.owns(ts), id))}
      +ns = {K.p2.snd(No(S.Nats.has(S.Tasks.owns(ts), id)), No(S.Nats.has(S.Said.ids(ss), id)), Fo.no.on(S.Tasks.owns(ts), S.Said.ids(ss), id, n)) : No(S.Nats.has(S.Said.ids(ss), id))}
      De.in.tasks(ts, S.Task{own, S.Hand.runs{j}, p, es}, hd, S.Named{id, o}, i, De.in.entries(as, more, id, o, fs, hd, no.cat(S.Tasks.owns(ts), L.On(S.Said.ids(ss), W.Lost(S.All{ts, ss, ck}, bs)), id, no,
        no.cat(S.Said.ids(ss), W.Lost(S.All{ts, ss, ck}, bs), id, ns, Lo.lost.no(S.Tasks.wants(ts), bs, id, was.not(ts, ss, ck, bs, id, y, open.tasks(ts, own, S.Hand.runs{j}, p, es, id, i, open.entries(as, more, id, o, fs)), ns))))))

def ins(gs: T.Gots(), +ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +lo: Nat, +hi: Nat, +y: Was(ts, ss, ck, bs),
  h: T.Facts(gs, T.See{xs, ts, cs, bs, two, b, S.Said.ids(ss)}, lo, hi)) -> De.Ins(gs, W.Free(S.All{ts, ss, ck}, W.Lost(S.All{ts, ss, ck}, bs))):
  match gs h:
    case Nil{} _:
      Unit{}
    case Con{T.Got{+l, +id, +o, +fs}, +rest} Tuple{_, Tuple{a, k}}:
      (free(ts, ss, ck, xs, cs, bs, two, b, l, id, o, fs, y, a), ins(rest, ts, ss, ck, xs, cs, bs, two, b, 1n+l, hi, y, k))

# the first lane takes one only when it had no task
def lanes.rest(+t: S.Task, +rest: T.Tasks(), h: No(S.Nats.has(S.Tasks.lanes(Con{t, rest}), 0n))) -> No(S.Nats.has(S.Tasks.lanes(rest), 0n)):
  match t h:
    case S.Task{_, S.Hand.runs{+l}, _, _} h:
      K.p2.snd(No(S.Nats.has([l], 0n)), No(S.Nats.has(S.Tasks.lanes(rest), 0n)), Fo.no.on([l], S.Tasks.lanes(rest), 0n, h))
    case S.Task{_, S.Hand.leaves{+l}, _, _} h:
      K.p2.snd(No(S.Nats.has([l], 0n)), No(S.Nats.has(S.Tasks.lanes(rest), 0n)), Fo.no.on([l], S.Tasks.lanes(rest), 0n, h))
    case S.Task{_, S.Hand.left{}, _, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h

def idle(gs: T.Gots(), +t: S.Task, +rest: T.Tasks(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: T.Nats(), +lo: Nat, +hi: Nat, h: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, lo, hi)) -> Gc.Alt(De.Past(gs), No(S.Nats.has(S.Tasks.lanes(rest), 0n))):
  match gs h:
    case Nil{} _:
      Inl{Unit{}}
    case Con{T.Got{0n, _, _, _}, _} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{n, _}}}, _}}:
      Inr{lanes.rest(t, rest, n)}
    case Con{T.Got{1n++l, _, _, _}, +more} Tuple{_, Tuple{_, k}}:
      Inl{De.past(more, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 1n+l, hi, k)}

# FACT begun: from the state a0 to the state a of the dispatch is one step, or none
def begun(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +a0: S.All, +a: S.All, +r: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +n: Nat, h: Op.Comes(a0, a, bs, two, b, n),
  y: @+ts: T.Tasks() -> @+ss: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> {a0 == S.All{ts, ss, ck} : S.All} -> Was(ts, ss, ck, bs)) -> Gc.Alt({a == a0 : S.All}, Hp.Ex(Bool, m => W.Moved(m, N.Turn{g, x, s, r0, e, w}, a0, r, bs, a, r, bs))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+t, Tuple{+rest, Tuple{+ss, Tuple{+ck, Tuple{+gs, Tuple{+xs, Tuple{+cs, Tuple{+ea, Tuple{+eb, Tuple{+o, +f}}}}}}}}}}}:
      +v = {T.See{xs, Con{t, rest}, cs, bs, two, U32.is_eq(N.Other(b), 1), S.Said.ids(ss)} : T.See}
      Inr{(%Equal.sym(S.All, a0, S.All{Con{t, rest}, ss, ck}, ea) : Hp.Ex(Bool, m => W.Moved(m, N.Turn{g, x, s, r0, e, w}, _, r, bs, a, r, bs)); (%Equal.sym(S.All, a, S.All{V.With(t, gs, rest), ss, ck}, eb) : Hp.Ex(Bool, m => W.Moved(m, N.Turn{g, x, s, r0, e, w}, S.All{Con{t, rest}, ss, ck}, r, bs, _, r, bs));
        De.deal(g, x, s, r0, e, w, t, gs, rest, ss, ck, r, bs, o, ins(gs, Con{t, rest}, ss, ck, xs, cs, bs, two, U32.is_eq(N.Other(b), 1), 0n, n, y(Con{t, rest})(ss)(ck)(ea), f), idle(gs, t, rest, xs, cs, bs, two, U32.is_eq(N.Other(b), 1), S.Said.ids(ss), 0n, n, f), De.takes(gs, v, 0n, n, f))))}

def checks(+a0: S.All, +a: S.All, +bs: Mm.Buffers, +two: Nat, +b: U32, +n: Nat, h: Op.Comes(a0, a, bs, two, b, n)) -> {N.All.check(a0) == N.All.check(a) : Maybe<&2, Ss.Call>}:
  match h:
    case Inl{+e}:
      %Equal.sym(S.All, a, a0, e) : {N.All.check(a0) == N.All.check(_) : Maybe<&2, Ss.Call>}
      {==}
    case Inr{Tuple{+t, Tuple{+rest, Tuple{+ss, Tuple{+ck, Tuple{+gs, Tuple{_, Tuple{_, Tuple{+ea, Tuple{+eb, _}}}}}}}}}}:
      %Equal.sym(S.All, a0, S.All{Con{t, rest}, ss, ck}, ea) : {N.All.check(_) == N.All.check(a) : Maybe<&2, Ss.Call>}
      %Equal.sym(S.All, a, S.All{V.With(t, gs, rest), ss, ck}, eb) : {ck == N.All.check(_) : Maybe<&2, Ss.Call>}
      {==}
