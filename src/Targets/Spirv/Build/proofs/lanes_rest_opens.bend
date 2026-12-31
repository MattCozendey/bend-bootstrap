# The offers that nobody has
# ==========================
#
# Opens.law of ./lanes_rest_records.bend, from the boards of ./lanes_rest_slots.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/assign.bend as As
import ./lanes_still_state.bend as St
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_slots.bend as Sl2
import ./lanes_rest_echo.bend as E
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/group.bend as G

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def back(b: Bool, +p: Nat, h: Gc.Le(p, 8n)) -> Gc.Le(1n+Bt.Place(b, p), 128n):
  match b:
    case False{}:
      K.le.trans(p, 8n, 18n, h, {==})
    case True{}:
      K.le.trans(p, 8n, 13n, h, {==})

# LEMMA: somebody gets the offer id, and the lane that made it has not had its turn
def off82() -> E.Offs(82n):
  (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Inl{{==}}))))))

def off83() -> E.Offs(83n):
  (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Inl{{==}}))))))

# how wide the last dispatch was: the turn does not write it
def not.one(b: Bool, +i: U32, +p: Nat, e: {U32.is_eq(i, Gr.U(p)) == b : Bool}, n: No(Re.Told.has(Re.Bank.links(), i)), +y: S.Yes(Re.Told.has(Re.Bank.links(), Gr.U(p)))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      %y : {_ == False{} : Bool}
      %Uu.u32.eq(i, Gr.U(p), e) : No(Re.Told.has(Re.Bank.links(), _))
      n

def not.told(ls: List<&2, U32>, +p: Nat, +y: S.Yes(Re.Told.has(Re.Bank.links(), Gr.U(p))), h: Re.Links.apart(ls, Re.Bank.links())) -> No(Re.Told.has(ls, Gr.U(p))):
  match ls h:
    case Nil{} _:
      {==}
    case Con{+i, +rest} Tuple{n, h}:
      Me2.or.no(U32.is_eq(i, Gr.U(p)), Re.Told.has(rest, Gr.U(p)), not.one(U32.is_eq(i, Gr.U(p)), i, p, {==}, n, y), not.told(rest, p, y, h))

def first(+two: Nat, +p: Nat) -> {U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(p)) == E.Place(0n, two, p) : U32}:
  %Gr.nat(Sl.Slice.links(two), p) : {_ == E.Place(0n, two, p) : U32}
  Equal.sym(U32, E.Place(0n, two, p), Gr.U(Nat.add(Sl.Slice.links(two), p)), Gr.zero.l(Gr.U(Nat.add(Sl.Slice.links(two), p))))

def wide.at(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +n: Nat, +p: Nat, +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hp: Gc.Le(1n+p, 128n), of: E.Offs(p), +y: S.Yes(Re.Told.has(Re.Bank.links(), Gr.U(p))), bo: Re.Links.boards(ls), k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  h: Hp.Ex(U32, x => Gc.And(S.Link.is(u, N.Prog.two(g), Gr.U(p), x), Gc.Le(n, U32.to_nat(x))))) -> Hp.Ex(U32, x => Gc.And(S.Link.is(w, N.Prog.two(g), Gr.U(p), x), Gc.Le(n, U32.to_nat(x)))):
  match h:
    case Tuple{+x, Tuple{+a, b}}:
      +two = N.Prog.two(g)
      +i = U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(p))
      (x, (Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, i), Me.Read(u, 0, i), Some{x}, V.same.read(u, w, 0, i, (%Equal.sym(U32, i, E.Place(0n, two, p), first(two, p)) : Sp.Same(u, w, 0, _);
        E.same(Nat.is_eq(0n, l), g, l, rs, ls, gone, cs, u, w, 0n, p, {==}, fine, room, {==}, hp, Inr{(of, not.told(ls, p, y, bo))}, k))), a), b))

def wide(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +n: Nat, +b: U32, +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +bo: Re.Links.boards(ls), or: Gc.Alt({b == 0 : U32}, {b == 1 : U32}), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  h: Hp.Ex(U32, x => Gc.And(S.Link.is(u, N.Prog.two(g), U32.add(G.At.width(), b), x), Gc.Le(n, U32.to_nat(x))))) -> Hp.Ex(U32, x => Gc.And(S.Link.is(w, N.Prog.two(g), U32.add(G.At.width(), b), x), Gc.Le(n, U32.to_nat(x)))):
  match or:
    case Inl{+e}:
      %Equal.sym(U32, b, 0, e) : Hp.Ex(U32, x => Gc.And(S.Link.is(w, N.Prog.two(g), U32.add(G.At.width(), _), x), Gc.Le(n, U32.to_nat(x))))
      wide.at(g, l, rs, ls, gone, cs, u, w, n, 82n, fine, room, {==}, off82(), {==}, bo, k, (%e : Hp.Ex(U32, x => Gc.And(S.Link.is(u, N.Prog.two(g), U32.add(G.At.width(), _), x), Gc.Le(n, U32.to_nat(x)))); h))
    case Inr{+e}:
      %Equal.sym(U32, b, 1, e) : Hp.Ex(U32, x => Gc.And(S.Link.is(w, N.Prog.two(g), U32.add(G.At.width(), _), x), Gc.Le(n, U32.to_nat(x))))
      wide.at(g, l, rs, ls, gone, cs, u, w, n, 83n, fine, room, {==}, off83(), {==}, bo, k, (%e : Hp.Ex(U32, x => Gc.And(S.Link.is(u, N.Prog.two(g), U32.add(G.At.width(), _), x), Gc.Le(n, U32.to_nat(x)))); h))

def taken(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +id: Nat, +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +bo: Re.Links.boards(ls), +or: Gc.Alt({N.Other(r) == 0 : U32}, {N.Other(r) == 1 : U32}), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  h: N.Taken(N.Turn{g, q, s, r, e, wd}, o, u, id)) -> N.Taken(N.Turn{g, q, s, r, e, wd}, o, w, id):
  match h:
    case Tuple{+xs, Tuple{+m, Tuple{+j, Tuple{+i, Tuple{Tuple{+a1, +a2}, Tuple{a3, Tuple{Tuple{+a4, wx}, Tuple{+a5, a6}}}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      +p = Bt.Place(b, 1n+i)
      (xs, (m, (j, (i, ((a1, a2), (Sl2.shown(xs, 0n, g, l, rs, ls, gone, cs, u, w, b, e, fine, room, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Gc.Le(_, 64n); K.le.trans(List.length(&2, U32, xs), wd, 64n, a4, hw)), k, a3),
        ((a4, wide(g, l, rs, ls, gone, cs, u, w, List.length(&2, U32, xs), N.Other(r), fine, room, bo, or, k, wx)), (a5, Sl2.slot(g, l, rs, ls, gone, cs, u, w, j, p, S.Bytes(id), fine, room, K.le.trans(1n+j, wd, 64n, a2, hw), back(b, 1n+i, St.few.word(Gr.Nth(j, xs), i, St.takes.last(xs, m, j, i, a5))), Inr{St.later(l, j, o, ho, a1)}, k, a6)))))))))

def opens(ids: Re.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +owns: Re.Nats(), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +bo: Re.Links.boards(ls), +or: Gc.Alt({N.Other(r) == 0 : U32}, {N.Other(r) == 1 : U32}), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  h: N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{Inl{a}, h}:
      (Inl{a}, opens(rest, g, q, s, r, e, wd, l, rs, ls, gone, cs, u, w, o, owns, fine, room, ho, hw, bo, or, k, h))
    case Con{+id, +rest} Tuple{Inr{a}, h}:
      (Inr{taken(g, q, s, r, e, wd, l, rs, ls, gone, cs, u, w, o, id, fine, room, ho, hw, bo, or, k, a)}, opens(rest, g, q, s, r, e, wd, l, rs, ls, gone, cs, u, w, o, owns, fine, room, ho, hw, bo, or, k, h))

def opens.of(+ids: Re.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +owns: Re.Nats(), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +bo: Re.Links.boards(ls), +or: Gc.Alt({N.Other(r) == 0 : U32}, {N.Other(r) == 1 : U32}), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w),
  h: N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match st:
    case Tuple{Tuple{_, +room}, Tuple{+k, Tuple{_, Tuple{_, Tuple{+fine, _}}}}}:
      opens(ids, g, q, s, r, e, wd, l, rs, ls, gone, cs, u, w, o, owns, fine, room, ho, hw, bo, or, k, h)

# LAW: the offers that nobody has
def opens.law() -> Rr.Opens.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +ids => +owns => +o => +ho => +hw => +bo => hr => h =>
    opens.of(ids, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, o, owns, ho, hw, bo, E.bank.other(r, E.bit(r, hr)), st, h)
