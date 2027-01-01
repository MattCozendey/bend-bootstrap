# A lane says that it gave its task up: the other lanes
# =====================================================
#
# As ./lanes_rest_others.bend, for the turn of ./lanes_flag.bend. There each record that the turn writes is one of a task or of a value. A lane that waits for nothing may write one that nobody speaks of but another such lane, and that one
# asks for no more than that it is 0 or 1.
#
#   lanes    LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_clean_code.bend as Cc
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_held.bend as He
import ./lanes_rest_slots.bend as So
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_record.bend as Rd
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_lanes.bend as La
import ./lanes_rest_lines.bend as Ln
import ./lanes_rest_room.bend as Rm
import ./lanes_fresh_code.bend as Fc
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_records.bend as Rr
import ./lanes_flag.bend as Fw

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# what the turn is, for the halves
def Xt(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Re.Step(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Fw.Six(i0)))

def low(+j: U32, +i: U32, h: Fw.Six(i), +a: No(U32.is_eq(j, 6)), +b: No(U32.is_eq(j, 7))) -> No(U32.is_eq(j, i)):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 6, e) : No(U32.is_eq(j, _))
      a
    case Inr{+e}:
      %Equal.sym(U32, i, 7, e) : No(U32.is_eq(j, _))
      b

def works(+id0: Nat, +i: U32, +owns: Re.Nats(), h: Fw.Six(i)) -> Rr.Works(Fw.Rs(id0, i), owns):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 6, e) : Rr.Works(Fw.Rs(id0, _), owns)
      (Inr{({==}, {==})}, Unit{})
    case Inr{+e}:
      %Equal.sym(U32, i, 7, e) : Rr.Works(Fw.Rs(id0, _), owns)
      (Inr{({==}, {==})}, Unit{})

def st.of(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w)) -> Re.Step(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w):
  match h:
    case Tuple{a, _}:
      a

def rl.of(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w)) -> N.Cells.real(N.Prog.layout(g), u, cs):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def wk.of(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +owns: Re.Nats(), h: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w)) -> Rr.Works(Fw.Rs(id0, i0), owns):
  match h:
    case Tuple{_, Tuple{_, a}}:
      works(id0, i0, owns, a)

def leaves.of(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +k: Ot.Pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0]), xt: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w), +id: Nat, +n: Nat, +q: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +q2: Gc.Spots.has(N.Cells.notes(cs2), id, 6n), a: S.Link.is(v, two, 17, 4), z: N.Offers.none(two, v), hn: Gc.Le(1n+n, N.Offers.most()), b: S.Link.is(v, two, 20, Gr.U(1n+n)), c: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(n))), S.Bytes(id)), w1: S.Yes(Bool.not(S.Nats.has(wants, id))), s1: S.Yes(Bool.not(S.Nats.has(said, id))),
  h2: S.Note.is(u, id, 2, 0), h3: S.Note.is(u, id, 3, 0), o1: S.Yes(Bool.not(S.Nats.has(owns, id))), h6: N.Flag.right(u, id, 6), h7: N.Flag.right(u, id, 7), y1: S.Link.is(v, two, 44, Gr.U(1n+n)), y2: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(n))), 5), en: N.Entries.noted(1n+n, 0n, v, two, N.Cells.notes(cs))) -> N.Lane.gone(two, x, w, N.Cells.notes(cs2), owns, wants, said):
  match xt:
    case Tuple{+st, Tuple{+rl, +h9}}:
      (Ln.link(v, x, two, 17, 4, e, a), (Ln.none(v, x, two, e, z), (id, (n, (hn, (Ln.link(v, x, two, 20, Gr.U(1n+n), e, b), (Ln.link(v, x, two, Gr.U(Nat.add(64n, Nat.double(n))), S.Bytes(id), e, c), (q2, (w1, (s1,
        ((Fw.calm(g, l, id0, i0, ls, gone, cs, cs2, u, w, id, 2, 0, {==}, rl, q, q2, st, Inr{low(2, i0, h9, {==}, {==})}, h2), Fw.calm(g, l, id0, i0, ls, gone, cs, cs2, u, w, id, 3, 0, {==}, rl, q, q2, st, Inr{low(3, i0, h9, {==}, {==})}, h3)), (o1, ((Fw.flag(g, l, id0, i0, ls, gone, cs, cs2, u, w, id, 6, {==}, rl, q, q2, st, h6), Fw.flag(g, l, id0, i0, ls, gone, cs, cs2, u, w, id, 7, {==}, rl, q, q2, st, h7)),
          ((Ln.link(v, x, two, 44, Gr.U(1n+n), e, y1), Ln.link(v, x, two, Gr.U(Nat.add(65n, Nat.double(n))), 5, e, y2)), Ot.noted(1n+n, 0n, g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0], two, v, x, e, k, en)))))))))))))))

def leaves(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +k: Ot.Pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0]), +xt: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w), h: N.Lane.gone(two, v, u, N.Cells.notes(cs), owns, wants, said)) -> N.Lane.gone(two, x, w, N.Cells.notes(cs2), owns, wants, said):
  match h:
    case Tuple{a, Tuple{z, Tuple{+id, Tuple{+n, Tuple{hn, Tuple{b, Tuple{c, Tuple{+q, Tuple{+w1, Tuple{+s1, Tuple{Tuple{h2, h3}, Tuple{+o1, Tuple{Tuple{h6, h7}, Tuple{Tuple{y1, y2}, en}}}}}}}}}}}}}}:
      leaves.of(g, l, id0, i0, ls, gone, cs, cs2, u, w, two, v, x, e, owns, wants, said, k, xt, id, n, q, Ot.record(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0], id, q, k), a, z, hn, b, c, w1, s1, h2, h3, o1, h6, h7, y1, y2, en)

def free(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +k: Ot.Pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0]), +xt: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w), h: N.Lane.free(two, v, u, N.Cells.notes(cs), owns, wants, said)) -> N.Lane.free(two, x, w, N.Cells.notes(cs2), owns, wants, said):
  match h:
    case Inl{Tuple{a, Tuple{b, c}}}:
      Inl{(Ln.link(v, x, two, 17, 0, e, a), (Ln.link(v, x, two, 44, 0, e, b), Ln.link(v, x, two, 45, 0, e, c)))}
    case Inr{a}:
      Inr{leaves(g, l, id0, i0, ls, gone, cs, cs2, u, w, two, v, x, e, owns, wants, said, k, xt, a)}

def free.if(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +k: Ot.Pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0]), +xt: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w), +b: Bool, h: Gc.Alt(S.Yes(b), N.Lane.free(two, v, u, N.Cells.notes(cs), owns, wants, said))) -> Gc.Alt(S.Yes(b), N.Lane.free(two, x, w, N.Cells.notes(cs2), owns, wants, said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{free(g, l, id0, i0, ls, gone, cs, cs2, u, w, two, v, x, e, owns, wants, said, k, xt, a)}

def Of(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32) -> Data:
  Gc.And(Ot.Pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0]), Gc.And(Ot.Many(g, cs, u, m, p, n, c), Gc.And(Gc.Le(1n+l, o), Gc.And(Gc.Le(wd, 64n), S.Yes(U32.is_lt(r, 2))))))

def see(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +ne: Ot.No(Nat.is_eq(1n+i, l)), of: Of(g, l, id0, i0, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), +xt: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w), +v: Mm.Buffers, +x: Mm.Buffers, +ex: Sc.Buffer.same(x, v, 0), +sv: Sc.Shared.same(v, u), +sx: Sc.Shared.same(x, w), h: Ot.See(v, g, q, s, r, e, wd, o, ts, said, cs, u, p, n, c, i)) ->
  Ot.See(x, g, q, s, r, e, wd, o, ts, said, cs2, w, p, n, c, i):
  match of h:
    case Tuple{+pr, Tuple{+a, _}} Inl{Tuple{Tuple{+y, Tuple{b, d}}, Tuple{f, z}}}:
      Inl{((y, (Ln.link(v, x, N.Prog.two(g), G.At.epoch(), y, ex, b), d)), (Ot.made(v, x, ex, N.Prog.two(g), e, f), Bo.free.out(cs2, i, p, n, c, Ot.room(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0], i, ne, m, p, n, c, pr, a, Bo.free.in(cs, i, p, n, c, z)))))}
    case Tuple{+pr, Tuple{+a, Tuple{+ho, Tuple{+hw, +hr}}}} Inr{Tuple{b, Tuple{d, Tuple{f, Tuple{y, z}}}}}:
      +busy = S.Nats.has(S.Tasks.lanes(ts), 1n+i)
      Inr{(Ln.link(v, x, N.Prog.two(g), G.At.epoch(), e, ex, b), (Ot.full(v, x, ex, N.Prog.two(g), d), (Ot.echo(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0], q, s, r, e, wd, o, ho, hw, hr, pr, ts, said, N.Prog.two(g), v, x, ex, st.of(g, l, id0, i0, ls, gone, cs, cs2, u, w, xt), rl.of(g, l, id0, i0, ls, gone, cs, cs2, u, w, xt), wk.of(g, l, id0, i0, ls, gone, cs, cs2, u, w, S.Tasks.owns(ts), xt), f), (free.if(g, l, id0, i0, ls, gone, cs, cs2, u, w, N.Prog.two(g), v, x, ex, S.Tasks.owns(ts), S.Tasks.wants(ts), said, pr, xt, busy, y),
        Ot.now.out(cs2, g, e, i, w, x, p, n, c, busy, Ot.piece(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0], i, ne, m, p, n, c, pr, a, e, v, x, ex, sv, sx, busy, Ot.now.in(cs, g, e, i, u, v, p, n, c, busy, z)))))))}

def seen(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +ne: Ot.No(Nat.is_eq(1n+i, l)), of: Of(g, l, id0, i0, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), +xt: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w), +v: Mm.Buffers, +sv: Sc.Shared.same(v, u), st: Gc.And(N.Status.right(v), Fc.Blank(N.Prog.nums(g), v, Nt.Wd.raw{Nil{}})), h: Ot.See(v, g, q, s, r, e, wd, o, ts, said, cs, u, p, n, c, i),
  y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, 1n+i, N.Prog.two(g), x)))) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c, i):
  match st y:
    case Tuple{sr, bl} Tuple{+x, Tuple{Tuple{+ex, +sx}, y}}:
      (x, ((y, (Ot.status(v, x, ex, sr), Ot.blank(v, x, ex, N.Prog.nums(g), Nt.Wd.raw{Nil{}}, bl))), see(g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, ne, of, xt, v, x, ex, sv, sx, h)))

def lane.if(b: Bool, +g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +eq: {Nat.is_eq(1n+i, l) == b : Bool}, +hi: Gc.Le(2n+i, 64n), of: Of(g, l, id0, i0, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), +xt: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w), h: Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c, i)) ->
  Gc.Alt({1n+i == l : Nat}, Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c, i)):
  match b of h:
    case True{} _ _:
      Inl{K.eq.nat(1n+i, l, eq)}
    case False{} Tuple{+pr, +more} Tuple{+v, Tuple{Tuple{+y, st}, h}}:
      Inr{seen(g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, eq, (pr, more), xt, v, Ot.shared(u, 1n+i, N.Prog.two(g), v, y), st, h, Ot.new.view(i, g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0], eq, hi, pr, v, y))}

def lane.or(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +hi: Gc.Le(2n+i, 64n), of: Of(g, l, id0, i0, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), +xt: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w),
  h: Gc.Alt({1n+i == l : Nat}, Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c, i))) -> Gc.Alt({1n+i == l : Nat}, Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c, i)):
  match h:
    case Inl{e1}:
      Inl{e1}
    case Inr{a}:
      lane.if(Nat.is_eq(1n+i, l), g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, {==}, hi, of, xt, a)

def all(k: Nat, +g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +hk: Gc.Le(1n+k, 64n), +pr: Ot.Pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, [id0]), +mo: Ot.Many(g, cs, u, m, p, n, c), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +xt: Xt(g, l, id0, i0, ls, gone, cs, cs2, u, w), h: Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c)) -> Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++i +hk Tuple{a, more}:
      (lane.or(g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, hk, (pr, (mo, (ho, (hw, hr)))), xt, a), all(i, g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), pr, mo, ho, hw, hr, xt, more))

# LEMMA
def lanes(k: Nat, +g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +hk: Gc.Le(1n+k, 64n), +st: Re.Step(g, l, Fw.Rs(id, i), ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), +h6: Fw.Six(i), +mb: Re.Links.boards(ls), +mo: Ot.Many(g, cs, u, m, p, n, c), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), h: Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c)) ->
  Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c):
  all(k, g, l, id, i, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, hk, Ot.pre(g, l, Fw.Rs(id, i), ls, gone, cs, cs2, u, w, [id], st, re, (Inl{(%Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : S.Yes(Bool.or(_, False{})); {==})}, Unit{}), mb), mo, ho, hw, hr, (st, (re, h6)), h)
