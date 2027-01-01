# The word that a lane owes is in its zones
# =========================================
#
# From the state before the first lane (On of ./lanes_stay_places.bend) and its deal. LEMMA owed: a lane that knows the epoch and owes a word of the bank that this dispatch does not read, has this word in its zones. The premise Sole (./lanes_touch_record.bend) says
# that no two lanes owe the same offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_counted_proof.bend as Cp
import ./lanes_deal.bend as Ld
import ./lanes_deal_free.bend as Df
import ./lanes_gone_owner.bend as Go
import ./lanes_echo_touched.bend as Et
import ./lanes_stay_deal.bend as De
import ./lanes_stay_places.bend as Pl
import ./lanes_sole.bend as Ec
import ./lanes_touch_record.bend as Re

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# the record is one of the places
def among(cs: S.Cells, +y: Rt.Layout, +b: Bool, +x: Pl.Notes, +n: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, h: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words())) -> Re.Placed(Pl.Places.cells(y, b, x, cs, n, p, k, c), Gc.Spot{id, 6n}, Pl.Record(x, b, id)):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} h:
      +s = {Gc.Spot{id, 6n} : Gc.Spot}
      +ps = {Pl.Record(x, b, id) : C.Parts()}
      Re.front(Ld.Places(y, shown, Pl.Noted(notes, x, b), ss), Pl.Free(n, Con{S.Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)))}, U32.to_nat(k), p, c), s, ps,
        Inr{Re.back(Ld.Whole(shown, 0n), Ld.And(Pl.Noted(notes, x, b), Ld.Lanes(ss, y)), s, ps, Re.front(Pl.Noted(notes, x, b), Ld.Lanes(ss, y), s, ps, Re.noted(notes, x, b, id, h)))})

# and the zones of the deal have what its parts have
def dealt(+t: N.Turn, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +s: Gc.Spot, +ps: C.Parts(), +l: Nat, +u: T.Touch, f: De.Shaped(t, code, arr, xs, ds), i: Re.Placed(xs, s, ps), +h: Yes(Zo.Zones.have(D.Zones(l, C.Row(ps, 1, Nat.double(Pl.Spot.start(s)))), u))) -> Yes(Zo.Zones.have(D.Zones(l, ds), u)):
  match f:
    case Tuple{+e, _}:
      %Equal.sym(D.Deals(), ds, Cu.Dealt(De.Cuts(t, code, arr, xs)), e) : Yes(Zo.Zones.have(D.Zones(l, _), u))
      +two = M.Turn.two(t)
      De.behind(C.Row(C.Control(two, De.Bank(t), Gr.U(M.Turn.w(t))), 0, 0n), Con{D.Deal{3, 0n, code, 0n}, Con{D.Deal{2, 0n, arr, 1n}, Cu.Dealt(Dd.Mem(xs))}}, l, u,
        De.behind([D.Deal{3, 0n, code, 0n}, D.Deal{2, 0n, arr, 1n}], Cu.Dealt(Dd.Mem(xs)), l, u, Re.memory(xs, s, ps, l, u, i, h)))

def twice(+n: Nat) -> Gc.Le(n, Nat.double(n)):
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Q.twice(n)) : Gc.Le(n, _)
  K.le.add(n, n)

def up(+id: Nat) -> Gc.Le(Nat.double(id), Mn.T(3n, id)):
  K.le.trans(Nat.double(id), Nat.double(Nat.double(id)), Mn.T(3n, id), twice(Nat.double(id)), twice(Nat.double(Nat.double(id))))

def three(+id: Nat, +h: Mn.Near(1n+id)) -> Yes(Nu.fits(Nm.n32(), Nat.add(Nat.double(id), 3n))):
  Nu.fits.le(Nm.n32(), Nat.add(Nat.double(id), 3n), Nat.add(3n, Mn.T(3n, id)), (%K.add.comm(3n, Nat.double(id)) : Gc.Le(_, Nat.add(3n, Mn.T(3n, id))); K.le.mono(3n, Nat.double(id), Mn.T(3n, id), up(id))), Re.fits.more(3n, id, h, {==}))

def said(+t: N.Turn, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +code: Nat, +arr: Nat, +ds: D.Deals(), +l: Nat, +id: Nat, +z: Bool, +f: De.Shaped(t, code, arr, Pl.Places.on(t, a, cs, bs, p, k, c), ds), +hl: Yes(Nat.is_lt(l, 64n)),
  +ec: Yes(Ec.Echo.is(bs, M.Turn.two(t), Pl.Turn.e(t), l)), +pl: {Ec.Place(U32.sub(Ec.Link(bs, M.Turn.two(t), l, G.At.echo()), 8)) == id : Nat}, +o: Re.Sole(bs, M.Turn.two(t), Pl.Turn.e(t)), +nt: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()),
  +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == False{} : Bool}, +nr: Mn.Near(1n+id), +x: Yes(Bool.xor(z, De.Bank(t)))) -> Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, Et.Aims(id, z)})):
  +ts = N.All.tasks(a)
  +sd = S.Said.ids(N.All.said(a))
  +two = M.Turn.two(t)
  +es = Ec.Echoes(N.Lanes.most(), bs, two, Pl.Turn.e(t))
  +gs = Pl.Gones(N.Lanes.most(), bs, two, Pl.Turn.e(t))
  +u = {T.Touch{True{}, 1, Et.Aims(id, z)} : T.Touch}
  +v = Pl.Else(Pl.Leaves.of(Pl.Waits.of(ts, id)), Pl.Find(gs, id))
  +q = Pl.Waiter.of(Pl.Waits.of(ts, id), ts, sd)
  dealt(t, code, arr, Pl.Places.on(t, a, cs, bs, p, k, c), ds, Gc.Spot{id, 6n}, Pl.Record(Pl.Late.notes(t, a, bs, p, k, c), De.Bank(t), id), l, u, f, among(cs, Pl.Turn.y(t), De.Bank(t), Pl.Late.notes(t, a, bs, p, k, c), Pl.Memory(bs), p, k, c, id, nt),
    (%Equal.sym(Nat, Pl.Worker(ts, sd, id), 0n, Re.nobody(ts, sd, id, ow)) : Yes(Zo.Zones.have(D.Zones(l, C.Row(Cu.Record(De.Bank(t), Pl.Else(_, Pl.Find(es, id)), _, v, q), 1, Nat.double(id))), u));
     %Equal.sym(Nat, Pl.Find(es, id), 1n+l, Re.find(es, id, l, Re.listed(N.Lanes.most(), bs, two, Pl.Turn.e(t), id, l, hl, ec, pl), o)) : Yes(Zo.Zones.have(D.Zones(l, C.Row(Cu.Record(De.Bank(t), _, 0n, v, q), 1, Nat.double(id))), u));
     Et.record(z, De.Bank(t), id, l, 0n, v, q, three(id, nr), x)))

def two.of(+i: U32, h: Gc.Alt({i == 2 : U32}, {i == 3 : U32})) -> Hp.Ex(Bool, z => {i == U32.add(2, Me.Bit(z)) : U32}):
  match h:
    case Inl{e}:
      (False{}, e)
    case Inr{e}:
      (True{}, e)

# a word that the board tells
def told(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: U32, +x: U32, +h: Bt.Slot.is(bs, two, l, U32.to_nat(i), x)) -> {Ec.Link(bs, two, l, i) == x : U32}:
  Equal.cong(Mu(), U32, m => Maybe.default(&2, U32, m, 0), Bt.Slot(bs, two, l, U32.to_nat(i)), Some{x}, h)

def echo.is(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +x: U32, +he: Bt.Slot.is(bs, two, l, 47n, e), +hx: Bt.Slot.is(bs, two, l, 104n, x), +nz: Yes(U32.is_ne(x, 0))) -> Yes(Ec.Echo.is(bs, two, e, l)):
  %Equal.sym(U32, Ec.Link(bs, two, l, 47), e, told(bs, two, l, 47, e, he)) : Yes(Bool.and(U32.is_eq(_, e), U32.is_ne(Ec.Link(bs, two, l, 104), 0)))
  %Equal.sym(U32, Ec.Link(bs, two, l, 104), x, told(bs, two, l, 104, x, hx)) : Yes(Bool.and(U32.is_eq(e, e), U32.is_ne(_, 0)))
  K.and.i(U32.is_eq(e, e), U32.is_ne(x, 0), Q.eq.same(e), nz)

def slot.same(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +y: U32, +a: Bt.Slot.is(bs, two, l, i, x), +b: Bt.Slot.is(bs, two, l, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Bt.Slot(bs, two, l, i), Some{y}, Equal.sym(Mu(), Bt.Slot(bs, two, l, i), Some{x}, a), b))

def owed.at(+t: N.Turn, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +code: Nat, +arr: Nat, +ds: D.Deals(), +l: Nat, +x: U32, +j: U32, +id: Nat, +i: U32, +f: De.Shaped(t, code, arr, Pl.Places.on(t, a, cs, bs, p, k, c), ds),
  +o: Re.Sole(bs, M.Turn.two(t), Pl.Turn.e(t)), +hl: Yes(Nat.is_lt(l, 64n)), +he: Bt.Slot.is(bs, M.Turn.two(t), l, 47n, Pl.Turn.e(t)), +hx: Bt.Slot.is(bs, M.Turn.two(t), l, 104n, x), +nz: Yes(U32.is_ne(x, 0)),
  +hj: {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{j} : Mu()}, +hb: Yes(U32.is_ne(U32.and(j, 1), Me.Bit(De.Bank(t)))), +h: Bt.Slot.is(bs, M.Turn.two(t), l, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n))), +nt: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()),
  +ow: Yes(Bool.not(S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id))), +nr: Mn.Near(1n+id), zi: Hp.Ex(Bool, z => {i == U32.add(2, Me.Bit(z)) : U32})) -> Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, j})):
  match zi:
    case Tuple{+z, +ei}:
      +ex = {Equal.trans(U32, x, U32.add(S.Bytes(id), U32.shln(i, 2n)), Cp.Owed(id, Me.Bit(z)), slot.same(bs, M.Turn.two(t), l, 104n, x, U32.add(S.Bytes(id), U32.shln(i, 2n)), hx, h), Equal.cong(U32, U32, n => U32.add(S.Bytes(id), U32.shln(n, 2n)), i, U32.add(2, Me.Bit(z)), ei)) : {x == Cp.Owed(id, Me.Bit(z)) : U32}}
      +ej = {Re.word(z, id, j, nr, (%ex : {Me.Bin.eval(Sh.Bin.shr{}, _, 2) == Some{j} : Mu()}; hj)) : {j == Gr.U(Re.Is(id, z)) : U32}}
      %Equal.sym(U32, j, Gr.U(Re.Is(id, z)), ej) : Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, _}))
      %Equal.sym(U32, Gr.U(Re.Is(id, z)), Et.Aims(id, z), Re.aims(z, id)) : Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, _}))
      said(t, a, cs, bs, p, k, c, code, arr, ds, l, id, z, f, hl, echo.is(bs, M.Turn.two(t), Pl.Turn.e(t), l, x, he, hx, nz),
        (%Equal.sym(U32, Ec.Link(bs, M.Turn.two(t), l, 104), x, told(bs, M.Turn.two(t), l, 104, x, hx)) : {Ec.Place(U32.sub(_, 8)) == id : Nat}; (%Equal.sym(U32, x, Cp.Owed(id, Me.Bit(z)), ex) : {Ec.Place(U32.sub(_, 8)) == id : Nat}; Re.place(z, id, nr))),
        o, nt, K.not.t(S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id), ow), nr,
        Re.other(z, De.Bank(t), (%Re.bank(z, id) : Yes(U32.is_ne(_, Me.Bit(De.Bank(t)))); (%ej : Yes(U32.is_ne(U32.and(_, 1), Me.Bit(De.Bank(t)))); hb))))

def owed.of(+t: N.Turn, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +code: Nat, +arr: Nat, +ds: D.Deals(), +l: Nat, +x: U32, +j: U32, +wh: M.Whole(bs, 1), +f: De.Shaped(t, code, arr, Pl.Places.on(t, a, cs, bs, p, k, c), ds), +rl: N.Cells.real(Pl.Turn.y(t), bs, cs),
  +o: Re.Sole(bs, M.Turn.two(t), Pl.Turn.e(t)), +hl: Yes(Nat.is_lt(l, 64n)), +he: Bt.Slot.is(bs, M.Turn.two(t), l, 47n, Pl.Turn.e(t)), +hx: Bt.Slot.is(bs, M.Turn.two(t), l, 104n, x), +nz: Yes(U32.is_ne(x, 0)),
  +hj: {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{j} : Mu()}, +hb: Yes(U32.is_ne(U32.and(j, 1), Me.Bit(De.Bank(t)))), h: Go.Owes(M.Turn.two(t), bs, l, N.Cells.notes(cs), N.All.tasks(a))) -> Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, j})):
  match h:
    case Inl{+h}:
      K.ff(Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, j})), (%slot.same(bs, M.Turn.two(t), l, 104n, x, 0, hx, h) : Yes(U32.is_ne(_, 0)); nz))
    case Inr{Tuple{+id, Tuple{+i, Tuple{+h, Tuple{+i2, Tuple{+nt, +ow}}}}}}:
      owed.at(t, a, cs, bs, p, k, c, code, arr, ds, l, x, j, id, i, f, o, hl, he, hx, nz, hj, hb, h, nt, ow, Df.near.note(cs, Pl.Turn.y(t), bs, id, rl, wh, nt), two.of(i, i2))

# LEMMA: the word that the lane owes is in its zones
def owed(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +code: Nat, +arr: Nat, +ds: D.Deals(), +l: Nat, +x: U32, +j: U32, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(bs, 1),
  +f: De.Shaped(N.Turn{g, q, s, r, e, w}, code, arr, Pl.Places.on(N.Turn{g, q, s, r, e, w}, a, cs, bs, p, k, c), ds), +rl: N.Cells.real(N.Prog.layout(g), bs, cs),
  +ec: N.Echo.now(N.Turn{g, q, s, r, e, w}, 0n, N.Prog.two(g), bs, bs, N.Cells.notes(cs), N.All.tasks(a), S.Said.ids(N.All.said(a))), +la: N.Lanes.now(63n, N.Turn{g, q, s, r, e, w}, g, e, 0n, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, bs, p, k, c),
  +o: Re.Sole(bs, N.Prog.two(g), e), +hl: Yes(Nat.is_lt(l, 64n)), +le: Gc.Le(1n+l, 64n), +ep: N.Lane.link(bs, N.Prog.two(g), l, 47, e), +he: Bt.Slot.is(bs, N.Prog.two(g), l, 47n, e), +hx: Bt.Slot.is(bs, N.Prog.two(g), l, 104n, x), +nz: Yes(U32.is_ne(x, 0)),
  +hj: {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{j} : Mu()}, +hb: Yes(U32.is_ne(U32.and(j, 1), Me.Bit(De.Bank(N.Turn{g, q, s, r, e, w}))))) -> Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, j})):
  owed.of(N.Turn{g, q, s, r, e, w}, a, cs, bs, p, k, c, code, arr, ds, l, x, j, wh, f, rl, o, hl, he, hx, nz, hj, hb, Go.owes.lane(l, 63n, N.Turn{g, q, s, r, e, w}, g, e, 0n, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, bs, p, k, c, sm, le, ec, la, ep))
