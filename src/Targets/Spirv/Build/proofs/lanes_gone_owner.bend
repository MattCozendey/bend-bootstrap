# A lane that hears of its offer: nobody has the offer
# ====================================================
#
# The lane waits for the offer id, and its record says 2 or 3 in the last dispatch. LEMMA not.owned: no task has the offer id. For the record of an offer that a task has is new (Fresh.one of ./lanes_now.bend), or a lane still owes it a word, and a lane owes no word to an offer that a task has.
# LEMMA not.open: and no task offers it, as each offer is wanted once.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/state.bend as Lk
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_all.bend as Ta
import ./lanes_all_lists.bend as Tl
import ./lanes_all_proof.bend as Tp
import ./lanes_counted_proof.bend as Cp
import ./lanes_deal_free.bend as Df
import ./lanes_fewer.bend as Fw
import ./lanes_first_back.bend as Fb
import ./lanes_left_which.bend as Lw
import ./lanes_links.bend as Ln
import ./lanes_lists.bend as Ls
import ./lanes_main.bend as M
import ./lanes_make_numbers.bend as Mn
import ./lanes_now.bend as N
import ./lanes_reads.bend as Rd
import ./lanes_rest.bend as Re
import ./lanes_state.bend as S

# What a lane owes
# ----------------

# of Echo.now, on the words of the whole buffer
def Owes(+two: Nat, +bs: Mm.Buffers, +l: Nat, +notes: List<&2, Gc.Spot>, +ts: Re.Tasks()) -> Data:
  Gc.Alt(Bt.Slot.is(bs, two, l, 104n, 0), Hp.Ex(Nat, id => Hp.Ex(U32, i => Gc.And(Bt.Slot.is(bs, two, l, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n))), Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), Gc.And(Gc.Spots.has(notes, id, S.Record.words()), S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id)))))))))

def owes.first(+t: N.Turn, +o: Nat, +two: Nat, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: Re.Tasks(), +said: Re.Nats(), h: N.Echo.now(t, o, two, bs, bs, notes, ts, said)) -> Owes(two, bs, 0n, notes, ts):
  match h:
    case Inl{a}:
      Inl{Fb.to.slot(bs, two, 104n, G.At.echo(), 0, {==}, a)}
    case Inr{(+id, (+i, (+x, (a, (_, ((b, _), (c, (d, _))))))))}:
      Inr{(id, (i, (Fb.to.slot(bs, two, 104n, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n)), {==}, a), (b, (c, d)))))}

def owes.view(+t: N.Turn, +o: Nat, +two: Nat, +bs: Mm.Buffers, +l: Nat, +v: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: Re.Tasks(), +said: Re.Nats(), +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: N.Echo.now(t, o, two, v, bs, notes, ts, said)) -> Owes(two, bs, l, notes, ts):
  match h:
    case Inl{a}:
      Inl{Sw.link.slot(bs, l, two, v, 104n, 0, Ln.fits(two, sm), vw, a)}
    case Inr{(+id, (+i, (+x, (a, (_, ((b, _), (c, (d, _))))))))}:
      Inr{(id, (i, (Sw.link.slot(bs, l, two, v, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), Ln.fits(two, sm), vw, a), (b, (c, d)))))}

def owes.one(+l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), h: Rd.One(l, t, g, e, o, ts, said, cs, bs, p, n, c), ep: N.Lane.link(bs, N.Prog.two(g), 1n+l, G.At.epoch(), e)) ->
  Owes(N.Prog.two(g), bs, 1n+l, N.Cells.notes(cs), ts):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inl{Tuple{Tuple{+x, Tuple{+lx, +lt}}, _}}}}:
      Empty.absurd(Owes(N.Prog.two(g), bs, 1n+l, N.Cells.notes(cs), ts), Lw.epochs(bs, N.Prog.two(g), 1n+l, e, x, v, sm, vw, lx, lt, ep))
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inr{Tuple{_, Tuple{_, Tuple{+ec, _}}}}}}:
      owes.view(t, o, N.Prog.two(g), bs, 1n+l, v, N.Cells.notes(cs), ts, said, sm, vw, ec)

def owes.at(k: Nat, +l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +lt: Gc.Le(1n+l, k), h: N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+l, G.At.epoch(), e)) -> Owes(N.Prog.two(g), bs, 1n+l, N.Cells.notes(cs), ts):
  owes.one(l, t, g, e, o, ts, said, cs, bs, p, n, c, sm, Rd.lane.at(k, l, t, g, e, o, ts, said, cs, bs, p, n, c, h, lt), ep)

def owes.lane(l: Nat, +k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), lt: Gc.Le(1n+l, 1n+k), f: N.Echo.now(t, o, N.Prog.two(g), bs, bs, N.Cells.notes(cs), ts, said), h: N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c), ep: N.Lane.link(bs, N.Prog.two(g), l, G.At.epoch(), e)) -> Owes(N.Prog.two(g), bs, l, N.Cells.notes(cs), ts):
  match l:
    case 0n:
      owes.first(t, o, N.Prog.two(g), bs, N.Cells.notes(cs), ts, said, f)
    case 1n++j:
      owes.at(k, j, t, g, e, o, ts, said, cs, bs, p, n, c, sm, lt, h, ep)

def owes.no(+two: Nat, +bs: Mm.Buffers, +id: Nat, +i: U32, +l: Nat, +cs: S.Cells, +ts: Re.Tasks(), +y: Rt.Layout, +rl: N.Cells.real(y, bs, cs), +wh: M.Whole(bs, 1), +ni: Mn.Near(1n+id), +a: Df.Two(i), +sl: Bt.Slot.is(bs, two, l, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n))), h: Owes(two, bs, l, N.Cells.notes(cs), ts)) -> S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))):
  match h:
    case Inl{z}:
      Empty.absurd(S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))), Df.same.none(id, i, ni, a, Ls.word(bs, two, l, 104n, 0, U32.add(S.Bytes(id), U32.shln(i, 2n)), z, sl)))
    case Inr{Tuple{+jd, Tuple{+j, Tuple{+sk, Tuple{+b, Tuple{+nt, +d}}}}}}:
      %Equal.sym(Nat, id, jd, Df.same.ids(id, i, jd, j, ni, Df.near.note(cs, y, bs, jd, rl, wh, nt), a, b, Ls.word(bs, two, l, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), U32.add(S.Bytes(jd), U32.shln(j, 2n)), sl, sk))) : S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), _)))
      d

# The offer that is heard
# -----------------------

def zero(+x: U32, +nx: {U32.is_eq(x, 0) == False{} : Bool}, +e: {Some{x} == Some{0} : Maybe<&2, U32>}) -> Empty:
  K.ft(Empty, (%K.some.inj(U32, x, 0, e) : {U32.is_eq(_, 0) == False{} : Bool}; nx))

def heard(b: Bool, +bs: Mm.Buffers, +id: Nat, +x: U32, +hw: S.Note.is(bs, id, U32.add(2, Me.Bit(b)), x), +nx: {U32.is_eq(x, 0) == False{} : Bool}, h: Gc.And(S.Note.is(bs, id, 2, 0), S.Note.is(bs, id, 3, 0))) -> Empty:
  match b h:
    case True{} Tuple{_, +z}:
      zero(x, nx, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(bs, 1, U32.add(Lk.At(id), 3)), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 1, U32.add(Lk.At(id), 3)), Some{x}, hw), z))
    case False{} Tuple{+z, _}:
      zero(x, nx, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(bs, 1, U32.add(Lk.At(id), 2)), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 1, U32.add(Lk.At(id), 2)), Some{x}, hw), z))

def not.owned.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +bs: Mm.Buffers, +id: Nat, +b: Bool, +x: U32, +cs: S.Cells, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +rl: N.Cells.real(N.Prog.layout(g), bs, cs), +wh: M.Whole(bs, 1), +ni: Mn.Near(1n+id),
  +hw: S.Note.is(bs, id, U32.add(2, Me.Bit(b)), x), +nx: {U32.is_eq(x, 0) == False{} : Bool}, ec: N.Echo.now(N.Turn{g, q, s, r, e, w}, o, N.Prog.two(g), bs, bs, N.Cells.notes(cs), ts, said), la: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, w}, g, e, o, ts, said, cs, bs, p, k, c), h: N.Fresh.one(N.Turn{g, q, s, r, e, w}, o, S.Tasks.owns(ts), bs, id)) -> S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))):
  match h:
    case Inl{a}:
      Empty.absurd(S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))), heard(b, bs, id, x, hw, nx, a))
    case Inr{Inl{Tuple{a, _}}}:
      a
    case Inr{Inr{Tuple{+i, Tuple{+x1, Tuple{+a, Tuple{+l, Tuple{_, Tuple{+lt, Tuple{+ep, Tuple{Tuple{+v, Tuple{+vw, +lk}}, _}}}}}}}}}}:
      owes.no(N.Prog.two(g), bs, id, i, l, cs, ts, N.Prog.layout(g), rl, wh, ni, a, Sw.link.slot(bs, l, N.Prog.two(g), v, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), Ln.fits(N.Prog.two(g), sm), vw, lk), owes.lane(l, Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, w}, g, e, o, ts, said, cs, bs, p, k, c, sm, lt, ec, la, ep))

def not.if(q: Bool, +ys: Re.Nats(), +t: N.Turn, +o: Nat, +owns: Re.Nats(), +bs: Mm.Buffers, +id: Nat, +e: {S.Nats.has(owns, id) == q : Bool}, k: N.Fresh.one(t, o, owns, bs, id) -> S.Yes(Bool.not(S.Nats.has(owns, id))), h: N.Fresh.now(List.append(&2, Nat, owns, ys), t, o, owns, bs)) -> {S.Nats.has(owns, id) == False{} : Bool}:
  match q:
    case False{}:
      e
    case True{}:
      K.ff({S.Nats.has(owns, id) == False{} : Bool}, (%e : S.Yes(Bool.not(_)); k(Fw.fresh.at(List.append(&2, Nat, owns, ys), t, o, owns, bs, id, h, Cp.has.left(owns, ys, id, e)))))

# LEMMA. hw: the word that the lane hears
def not.owned(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +bs: Mm.Buffers, +id: Nat, +b: Bool, +x: U32, +cs: S.Cells, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +rl: N.Cells.real(N.Prog.layout(g), bs, cs), +wh: M.Whole(bs, 1), +ni: Mn.Near(1n+id),
  +hw: S.Note.is(bs, id, U32.add(2, Me.Bit(b)), x), +nx: {U32.is_eq(x, 0) == False{} : Bool}, ec: N.Echo.now(N.Turn{g, q, s, r, e, w}, o, N.Prog.two(g), bs, bs, N.Cells.notes(cs), ts, said), la: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, w}, g, e, o, ts, said, cs, bs, p, k, c), h: N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), N.Turn{g, q, s, r, e, w}, o, S.Tasks.owns(ts), bs)) -> {S.Nats.has(S.Tasks.owns(ts), id) == False{} : Bool}:
  not.if(S.Nats.has(S.Tasks.owns(ts), id), N.Tasks.open(ts), N.Turn{g, q, s, r, e, w}, o, S.Tasks.owns(ts), bs, id, {==}, z => not.owned.of(g, q, s, r, e, w, o, bs, id, b, x, cs, ts, said, p, k, c, sm, rl, wh, ni, hw, nx, ec, la, z), h)

# The offers
# ----------

def open.con(x: S.Task, +r: Re.Tasks(), +q: Re.Tasks(), e: {N.Tasks.open(r) == N.Tasks.open(q) : Re.Nats()}) -> {N.Tasks.open(Con{x, r}) == N.Tasks.open(Con{x, q}) : Re.Nats()}:
  match x:
    case S.Task{_, _, _, +es}:
      Equal.cong(Re.Nats(), Re.Nats(), k => List.append(&2, Nat, S.Entries.open(es), k), N.Tasks.open(r), N.Tasks.open(q), e)

# the point of a task is no offer
def open.same(zs: Re.Tasks(), +own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +p2: S.Point, +es: List<&2, S.Entry>, +ys: Re.Tasks()) -> {N.Tasks.open(Ta.Tasks.at(zs, S.Task{own, h, p, es}, ys)) == N.Tasks.open(Ta.Tasks.at(zs, S.Task{own, h, p2, es}, ys)) : Re.Nats()}:
  match zs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      open.con(x, Ta.Tasks.at(r, S.Task{own, h, p, es}, ys), Ta.Tasks.at(r, S.Task{own, h, p2, es}, ys), open.same(r, own, h, p, p2, es, ys))

def not.open.if(q: Bool, +ts: Re.Tasks(), +id: Nat, +e: {S.Nats.has(N.Tasks.open(ts), id) == q : Bool}, +n: {S.Nats.has(S.Tasks.wants(ts), id) == False{} : Bool}) -> {S.Nats.has(N.Tasks.open(ts), id) == False{} : Bool}:
  match q:
    case False{}:
      e
    case True{}:
      K.ft({S.Nats.has(N.Tasks.open(ts), id) == False{} : Bool}, Equal.trans(Bool, True{}, S.Nats.has(S.Tasks.wants(ts), id), False{}, Equal.sym(Bool, S.Nats.has(S.Tasks.wants(ts), id), True{}, Cp.wants.if(S.Nats.has(S.Tasks.wants(ts), id), ts, id, {==}, e)), n))

# LEMMA. The offer that a task waits for
def not.open(+zs: Re.Tasks(), +own: Maybe<&2, S.Own>, +h: S.Hand, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), +k: S.Yes(S.Nats.once(S.Tasks.wants(Ta.Tasks.at(zs, S.Task{own, h, S.Point.waits{id, o, r, fs}, es}, ys))))) -> {S.Nats.has(N.Tasks.open(Ta.Tasks.at(zs, S.Task{own, h, S.Point.waits{id, o, r, fs}, es}, ys)), id) == False{} : Bool}:
  +w = {S.Task{own, h, S.Point.waits{id, o, r, fs}, es} : S.Task}
  +u = {S.Task{own, h, S.Point.call{cx}, es} : S.Task}
  +b = {Tl.On(S.Entries.ids(es), S.Tasks.wants(ys)) : Re.Nats()}
  %Equal.sym(Re.Nats(), N.Tasks.open(Ta.Tasks.at(zs, w, ys)), N.Tasks.open(Ta.Tasks.at(zs, u, ys)), open.same(zs, own, h, S.Point.waits{id, o, r, fs}, S.Point.call{cx}, es, ys)) : {S.Nats.has(_, id) == False{} : Bool}
  not.open.if(S.Nats.has(N.Tasks.open(Ta.Tasks.at(zs, u, ys)), id), Ta.Tasks.at(zs, u, ys), id, {==},
    (%Equal.sym(Re.Nats(), S.Tasks.wants(Ta.Tasks.at(zs, u, ys)), Tl.On(S.Tasks.wants(zs), b), Tp.wants.at(zs, u, ys)) : {S.Nats.has(_, id) == False{} : Bool};
      Tl.none.has(Tl.On(S.Tasks.wants(zs), b), id, Tl.rest.none(S.Tasks.wants(zs), id, b, (%Tp.wants.at(zs, w, ys) : Tl.Once(_); k)))))

def not.both(+xs: Re.Nats(), +ys: Re.Nats(), +id: Nat, +a: {S.Nats.has(xs, id) == False{} : Bool}, +b: {S.Nats.has(ys, id) == False{} : Bool}) -> {S.Nats.has(List.append(&2, Nat, xs, ys), id) == False{} : Bool}:
  Tl.none.has(Tl.On(xs, ys), id, (%Equal.sym(Nat, Ta.Count(Tl.On(xs, ys), id), Nat.add(Ta.Count(xs, id), Ta.Count(ys, id)), Tl.count.app(xs, ys, id)) : {_ == 0n : Nat}; %Equal.sym(Nat, Ta.Count(xs, id), 0n, Tl.has.none(xs, id, a)) : {Nat.add(_, Ta.Count(ys, id)) == 0n : Nat}; Tl.has.none(ys, id, b)))
