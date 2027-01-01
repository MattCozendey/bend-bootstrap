# What stays of the state: the other lanes, the proof
# ===================================================
#
# Lanes.law of ./lanes_rest_lanes.bend: u and cs are before the turn of the lane l, w and cs2 after it. x sees the lane m, which is not l, in w: its control is that of v, which saw the lane in u. So all that is said of the links stays. Of the cells the
# lane says that a record of 6 words is there, what space it has and which piece it can take. Of the memory it says only that a record that nobody wants has no value.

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
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_view.bend as V
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_records.bend as Rr
import ./lanes_echo_half.bend as Eh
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

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# what the turn is
def Pre(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats()) -> Data:
  Gc.And(Gc.And(Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), Sn.Parts(g, cs)), Gc.And(Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), Gc.And(Re.Gone.right(l, g, gone, cs, u), Gc.And(Re.Recs.known(rs, ids), Re.Links.boards(ls)))))

# what it does to the memory
def Buf(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Re.Links.fine(ls), Re.Links.boards(ls))))

def buf.keeps(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Buf(g, l, rs, ls, gone, cs, cs2, u, w)) -> Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w):
  match h:
    case Tuple{k, _}:
      k

def buf(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), k: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids)) -> Buf(g, l, rs, ls, gone, cs, cs2, u, w):
  match k:
    case Tuple{Tuple{Tuple{kp, Tuple{rm, Tuple{fi, _}}}, _}, Tuple{_, Tuple{_, Tuple{_, mb}}}}:
      (kp, (rm, (fi, mb)))

def pre(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), kn: Re.Recs.known(rs, ids), mb: Re.Links.boards(ls)) -> Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids):
  match st:
    case Tuple{_, Tuple{_, Tuple{+c, Tuple{Tuple{+gr, _}, _}}}}:
      (He.known(g, l, rs, ls, gone, cs, cs2, u, w, st, re), (c, (gr, (kn, mb))))

# Of truth values
# ---------------

def or.l(a: Bool, +b: Bool, h: No(a || b)) -> No(a):
  match a h:
    case False{} _:
      {==}
    case True{} h:
      h

def or.r(a: Bool, +b: Bool, h: No(a || b)) -> No(b):
  match a h:
    case False{} h:
      h
    case True{} h:
      K.ft(No(b), h)

def not.no(b: Bool, h: S.Yes(Bool.not(b))) -> No(b):
  match b h:
    case False{} _:
      {==}
    case True{} h:
      K.ff(No(True{}), h)

def app.no(xs: Re.Nats(), +ys: Re.Nats(), +a: Nat, +h: No(S.Nats.has(xs, a)), +g: No(S.Nats.has(ys, a))) -> No(S.Nats.has(List.append(&2, Nat, xs, ys), a)):
  match xs h:
    case Nil{} _:
      g
    case Con{+x, +rest} +h:
      Me2.or.no(Nat.is_eq(a, x), S.Nats.has(List.append(&2, Nat, rest, ys), a), or.l(Nat.is_eq(a, x), S.Nats.has(rest, a), h), app.no(rest, ys, a, or.r(Nat.is_eq(a, x), S.Nats.has(rest, a), h), g))

# Links and control
# -----------------

def idle.regs(+v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, h: Cc.Idle(n, v, start, lim, base, old, end, next)) -> Cc.Idle(n, x, start, lim, base, old, end, next):
  ((a1, (a2, (a3, (a4, a5)))), (b1, (b2, (c1, (c2, (c3, c5)))))) = h
  ((Fi.adr(v, x, 20n, start, V.at.read(v, x, 0, Ls.At(20n), e), V.at.read(v, x, 0, U32.add(Ls.At(20n), 1), e), a1), (Fi.adr(v, x, 25n, lim, V.at.read(v, x, 0, Ls.At(25n), e), V.at.read(v, x, 0, U32.add(Ls.At(25n), 1), e), a2), (Fi.adr(v, x, 27n, base, V.at.read(v, x, 0, Ls.At(27n), e), V.at.read(v, x, 0, U32.add(Ls.At(27n), 1), e), a3), (Fi.adr(v, x, 21n, old, V.at.read(v, x, 0, Ls.At(21n), e), V.at.read(v, x, 0, U32.add(Ls.At(21n), 1), e), a4), Fi.adr(v, x, 14n, end, V.at.read(v, x, 0, Ls.At(14n), e), V.at.read(v, x, 0, U32.add(Ls.At(14n), 1), e), a5))))),
    (Cc.has.kept(n, next, v, x, 15n, V.at.read(v, x, 0, Ls.At(15n), e), V.at.read(v, x, 0, U32.add(Ls.At(15n), 1), e), b1), (Cc.has.kept(n, Nt.Wd.num{0n}, v, x, 22n, V.at.read(v, x, 0, Ls.At(22n), e), V.at.read(v, x, 0, U32.add(Ls.At(22n), 1), e), b2), (Fi.as.was(v, x, 17, 0, V.at.read(v, x, 0, 17, e), c1), (Fi.as.was(v, x, 19, 0, V.at.read(v, x, 0, 19, e), c2), (Fi.as.was(v, x, 21, 0, V.at.read(v, x, 0, 21, e), c3), Fi.as.was(v, x, 25, 0, V.at.read(v, x, 0, 25, e), c5)))))))

def idle(+v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +n: Lr.Nums, s: S.Space, h: N.Space.idle(n, v, s)) -> N.Space.idle(n, x, s):
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _}:
      idle.regs(v, x, e, n, start, lim, base, old, end, next, h)

def zero(+v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +i: U32, h: Cc.Read(v, i, 0)) -> Cc.Read(x, i, 0):
  Fi.as.was(v, x, i, 0, V.at.read(v, x, 0, i, e), h)

def reg(+v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +n: Lr.Nums, +z: Nt.Wd, +i: Nat, h: Ls.Has(n, z, v, 0, i)) -> Ls.Has(n, z, x, 0, i):
  Cc.has.kept(n, z, v, x, i, V.at.read(v, x, 0, Ls.At(i), e), V.at.read(v, x, 0, U32.add(Ls.At(i), 1), e), h)

# the registers of a lane that has nothing
def blank(+v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +n: Lr.Nums, +next: Nt.Wd, h: Fc.Blank(n, v, next)) -> Fc.Blank(n, x, next):
  (a, (b, ((c1, (c2, (c3, (c4, (c5, c6))))), (d1, (d2, (d3, (d4, d5))))))) = h
  (reg(v, x, e, n, next, 15n, a), (reg(v, x, e, n, Nt.Wd.num{0n}, 22n, b), ((zero(v, x, e, 17, c1), (zero(v, x, e, 19, c2), (zero(v, x, e, 21, c3), (zero(v, x, e, 23, c4), (zero(v, x, e, 25, c5), zero(v, x, e, 27, c6)))))),
    (zero(v, x, e, 29, d1), (zero(v, x, e, 41, d2), (zero(v, x, e, 43, d3), (zero(v, x, e, 51, d4), zero(v, x, e, 55, d5))))))))

def helper(+v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +n: Lr.Nums, h: Fc.Helper(n, v)) -> Fc.Helper(n, x):
  (b, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10))))))))))) = h
  (blank(v, x, e, n, Nt.Wd.raw{Nil{}}, b), (zero(v, x, e, 57, k0), (zero(v, x, e, 64, k1), (zero(v, x, e, 65, k2), (zero(v, x, e, 32, k3), (zero(v, x, e, 33, k4), (zero(v, x, e, 34, k5), (zero(v, x, e, 35, k6), (zero(v, x, e, 36, k7), (zero(v, x, e, 37, k8), (zero(v, x, e, 38, k9), zero(v, x, e, 39, k10))))))))))))

def rests.if(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +i: Nat, +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(1n+i, l)), +ei: {S.Spaces.of(N.Cells.lanes(cs), 1n+i) == Some{t} : Maybe<&2, S.Space>}, +sv: Sc.Shared.same(v, u), new: V.New(v, w, x), +busy: Bool, pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), h: Gc.Alt(S.Yes(busy), N.Room.rests(N.Prog.nums(g), cs, v, t))) -> Gc.Alt(S.Yes(busy), N.Room.rests(N.Prog.nums(g), cs2, x, t)):
  match new pr h:
    case _ _ Inl{b}:
      Inl{b}
    case Tuple{+e, +sx} Tuple{Tuple{+kn, +pa}, _} Inr{+a}:
      Inr{Rm.rests(g, l, rs, ls, gone, cs, cs2, u, w, 1n+i, t, v, x, Fi.eq.flip(1n+i, l, ne), ei, kn, pa, He.one(v, u, sv), He.one(x, w, sx), idle(v, x, e, N.Prog.nums(g), t, Fi.idle.in(g, cs, v, t, Rm.rests.in(cs, N.Prog.nums(g), v, t, a))), a)}

def full(+v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +two: Nat, h: N.Full.right(two, v)) -> N.Full.right(two, x):
  match h:
    case Inl{a}:
      Inl{Ln.link(v, x, two, G.At.full(), 0, e, a)}
    case Inr{a}:
      Inr{Ln.link(v, x, two, G.At.full(), 1, e, a)}

def made(+v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +two: Nat, +k: U32, h: N.Made.before(v, two, k)) -> N.Made.before(x, two, k):
  match h:
    case Tuple{+y, Tuple{a, b}}:
      (y, (Ln.link(v, x, two, G.At.made(), y, e, a), b))

def status(+v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), h: N.Status.right(v)) -> N.Status.right(x):
  Equal.trans(Mu(), Me.Read(x, 0, 0), Me.Read(v, 0, 0), Some{0}, V.at.read(v, x, 0, 0, e), h)

# The records
# -----------

# a record is still there
def record(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +q: Gc.Spots.has(N.Cells.notes(cs), a, 6n), k: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids)) -> Gc.Spots.has(N.Cells.notes(cs2), a, 6n):
  match k:
    case Tuple{_, Tuple{+c, Tuple{+gr, _}}}:
      Rd.still(cs2, gone, a, Rd.sizes(l, g, gone, cs, u, gr), Pi.note(N.Prog.layout(g), l, rs, gone, cs, cs2, a, 6n, c, q))

def nine(+d: Nat, +p: Nat, +hp: Gc.Le(1n+p, 8n), +i: U32, h: Re.Half.unread(i)) -> Gc.Le(1n+Nat.add(d, p), Nat.add(d, U32.to_nat(i))):
  match h:
    case Inl{e}:
      %Equal.sym(U32, i, 9, e) : Gc.Le(1n+Nat.add(d, p), Nat.add(d, U32.to_nat(_)))
      %K.add.succ(d, p) : Gc.Le(_, Nat.add(d, 9n))
      K.le.mono(d, 1n+p, 9n, K.le.trans(1n+p, 8n, 9n, hp, {==}))
    case Inr{e}:
      %Equal.sym(U32, i, 10, e) : Gc.Le(1n+Nat.add(d, p), Nat.add(d, U32.to_nat(_)))
      %K.add.succ(d, p) : Gc.Le(_, Nat.add(d, 10n))
      K.le.mono(d, 1n+p, 10n, K.le.trans(1n+p, 8n, 10n, hp, {==}))

def skip.if(b: Bool, +cs: S.Cells, +ids: Re.Nats(), +a: Nat, +id: Nat, +i: U32, +p: Nat, +e: {Nat.is_eq(a, id) == b : Bool}, +hp: Gc.Le(1n+p, 8n), +hi: Gc.Le(1n+U32.to_nat(i), 12n), +no: No(S.Nats.has(ids, a)), h: Gc.Alt(S.Yes(S.Nats.has(ids, id)), Re.Half.unread(i)),
  +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +j: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) ->
  Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(id), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p))):
  match b h:
    case True{} Inl{y}:
      K.ft((Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(id), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p)))),
        Equal.trans(Bool, True{}, S.Nats.has(ids, a), False{}, Equal.sym(Bool, S.Nats.has(ids, a), True{}, (%Equal.sym(Nat, a, id, K.eq.nat(a, id, e)) : S.Yes(S.Nats.has(ids, _)); y)), no))
    case True{} Inr{r}:
      %K.eq.nat(a, id, e) : Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(_), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(_), U32.to_nat(i)), Nat.add(Nat.double(a), p)))
      Inl{nine(Nat.double(a), p, hp, i, r)}
    case False{} _:
      Pl.skip.one(a, 6n, p, id, U32.to_nat(i), K.le.trans(1n+p, 8n, 12n, hp, {==}), hi, Cl.has.other(N.Cells.notes(cs), a, 6n, id, 6n, e, are, g, j))

# the turn writes no half before the ninth in a record that nobody wants
def skip(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +p: Nat, +hp: Gc.Le(1n+p, 8n), +no: No(S.Nats.has(ids, a)), h: Re.Recs.known(rs, ids), r: Re.Recs.now(rs, cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) ->
  Pl.Skip(rs, Nat.add(Nat.double(a), p)):
  match rs h r:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, +x}, rest} Tuple{h0, h1} Tuple{Tuple{j, hi}, Tuple{_, r1}}:
      (skip.if(Nat.is_eq(a, id), cs, ids, a, id, i, p, {==}, hp, hi, no, h0, are, g, j), skip(rest, cs, u, w, ids, a, p, hp, no, h1, r1, are, g))

def place(+a: Nat, +p: Nat) -> {U32.add(Ls.At(a), Gr.U(p)) == Gr.U(Nat.add(Nat.double(a), p)) : U32}:
  %Equal.sym(U32, Ls.At(a), Gr.U(Nat.double(a)), Ls.at.u(a)) : {U32.add(_, Gr.U(p)) == Gr.U(Nat.add(Nat.double(a), p)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(a), p)), U32.add(Gr.U(Nat.double(a)), Gr.U(p)), Gr.nat(Nat.double(a), p))

def half(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +p: Nat, +z: U32, +hp: Gc.Le(1n+p, 8n), +no: No(S.Nats.has(ids, a)), +q: Gc.Spots.has(N.Cells.notes(cs), a, 6n), k: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), h: S.Note.is(u, a, Gr.U(p), z)) -> S.Note.is(w, a, Gr.U(p), z):
  match k:
    case Tuple{Tuple{Tuple{+kp, Tuple{_, Tuple{_, Tuple{+r, Tuple{+rf, Tuple{+had, _}}}}}}, Tuple{Tuple{+are, +ap}, Tuple{+p1, Tuple{+p2, Tuple{Tuple{+p3, +he}, +p4}}}}}, Tuple{_, Tuple{+gr, Tuple{+kn, _}}}}:
      +f = Nm.fits.le(Nu.n32(), Nat.add(Nat.double(a), p), Nat.add(Nat.double(a), 12n), K.le.mono(Nat.double(a), p, 12n, K.le.trans(p, 1n+p, 12n, K.le.succ(p, p, K.le.refl(p)), K.le.trans(1n+p, 8n, 12n, hp, {==}))), Cl.fit.at(N.Cells.notes(cs), a, 6n, He.notes.fit(g, cs, ((are, ap), (p1, (p2, ((p3, he), p4))))), q))
      Equal.trans(Mu(), Me.Read(w, 1, U32.add(Ls.At(a), Gr.U(p))), Me.Read(u, 1, U32.add(Ls.At(a), Gr.U(p))), Some{z},
        (%Equal.sym(U32, U32.add(Ls.At(a), Gr.U(p)), Gr.U(Nat.add(Nat.double(a), p)), place(a, p)) : {Me.Read(w, 1, _) == Me.Read(u, 1, _) : Mu()};
          V.same.read(u, w, 1, Gr.U(Nat.add(Nat.double(a), p)), Pl.word(g, l, rs, ls, gone, cs, u, w, a, 6n, p, f, K.le.trans(1n+p, 8n, 12n, hp, {==}), rf,
            Wh.join(N.Cells.lanes(cs), l, N.Prog.layout(g), a, 6n, Cl.own(N.Cells.lanes(cs), l, N.Prog.layout(g), a, 6n, Cl.apart.at(N.Cells.notes(cs), Sn.Spans(g, cs), a, 6n, ap, q)), Cl.apart.at(N.Cells.notes(cs), Wh.Of(N.Cells.lanes(cs), l), a, 6n, Wh.notes(N.Prog.layout(g), cs, l, he), q)),
            Cl.note.gone(gone, N.Cells.notes(cs), a, 6n, had, Rd.sizes(l, g, gone, cs, u, gr), are, q), skip(rs, cs, u, w, ids, a, p, hp, no, kn, r, are, q), kp))), h)

# What the lane still says to the lane before it
# ----------------------------------------------

def flag(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +p: Nat, +hp: Gc.Le(1n+p, 8n), +no: No(S.Nats.has(ids, a)), +q: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +k: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), h: N.Flag.right(u, a, Gr.U(p))) -> N.Flag.right(w, a, Gr.U(p)):
  match h:
    case Inl{x}:
      Inl{half(g, l, rs, ls, gone, cs, cs2, u, w, ids, a, p, 0, hp, no, q, k, x)}
    case Inr{x}:
      Inr{half(g, l, rs, ls, gone, cs, cs2, u, w, ids, a, p, 1, hp, no, q, k, x)}

def noted(n: Nat, +i: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +k: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), h: N.Entries.noted(n, i, v, two, N.Cells.notes(cs))) -> N.Entries.noted(n, i, x, two, N.Cells.notes(cs2)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Inl{a}, r}:
      (Inl{Ln.link(v, x, two, Gr.U(Nat.add(64n, Nat.double(i))), 0, e, a)}, noted(p, 1n+i, g, l, rs, ls, gone, cs, cs2, u, w, ids, two, v, x, e, k, r))
    case 1n+p Tuple{Inr{Inl{a}}, r}:
      (Inr{Inl{Ln.link(v, x, two, Gr.U(Nat.add(65n, Nat.double(i))), 3, e, a)}}, noted(p, 1n+i, g, l, rs, ls, gone, cs, cs2, u, w, ids, two, v, x, e, k, r))
    case 1n+p Tuple{Inr{Inr{Tuple{+id, Tuple{a, +b}}}}, r}:
      (Inr{Inr{(id, (Ln.link(v, x, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id), e, a), record(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, b, k)))}}, noted(p, 1n+i, g, l, rs, ls, gone, cs, cs2, u, w, ids, two, v, x, e, k, r))

def leaves(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +k: Pre(g, l, rs, ls, gone, cs, cs2, u, w, List.append(&2, Nat, owns, List.append(&2, Nat, wants, said))), h: N.Lane.gone(two, v, u, N.Cells.notes(cs), owns, wants, said)) -> N.Lane.gone(two, x, w, N.Cells.notes(cs2), owns, wants, said):
  match h:
    case Tuple{a, Tuple{z, Tuple{+id, Tuple{+n, Tuple{hn, Tuple{b, Tuple{c, Tuple{+q, Tuple{+w1, Tuple{+s1, Tuple{Tuple{h2, h3}, Tuple{+o1, Tuple{Tuple{h6, h7}, Tuple{Tuple{y1, y2}, en}}}}}}}}}}}}}}:
      +ids = List.append(&2, Nat, owns, List.append(&2, Nat, wants, said))
      +no = app.no(owns, List.append(&2, Nat, wants, said), id, not.no(S.Nats.has(owns, id), o1), app.no(wants, said, id, not.no(S.Nats.has(wants, id), w1), not.no(S.Nats.has(said, id), s1)))
      (Ln.link(v, x, two, 17, 4, e, a), (Ln.none(v, x, two, e, z), (id, (n, (hn, (Ln.link(v, x, two, 20, Gr.U(1n+n), e, b), (Ln.link(v, x, two, Gr.U(Nat.add(64n, Nat.double(n))), S.Bytes(id), e, c), (record(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, q, k), (w1, (s1,
        ((half(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, 2n, 0, {==}, no, q, k, h2), half(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, 3n, 0, {==}, no, q, k, h3)), (o1, ((flag(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, 6n, {==}, no, q, k, h6), flag(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, 7n, {==}, no, q, k, h7)),
          ((Ln.link(v, x, two, 44, Gr.U(1n+n), e, y1), Ln.link(v, x, two, Gr.U(Nat.add(65n, Nat.double(n))), 5, e, y2)), noted(1n+n, 0n, g, l, rs, ls, gone, cs, cs2, u, w, ids, two, v, x, e, k, en)))))))))))))))

def free(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +k: Pre(g, l, rs, ls, gone, cs, cs2, u, w, List.append(&2, Nat, owns, List.append(&2, Nat, wants, said))), h: N.Lane.free(two, v, u, N.Cells.notes(cs), owns, wants, said)) -> N.Lane.free(two, x, w, N.Cells.notes(cs2), owns, wants, said):
  match h:
    case Inl{Tuple{a, Tuple{b, c}}}:
      Inl{(Ln.link(v, x, two, 17, 0, e, a), (Ln.link(v, x, two, 44, 0, e, b), Ln.link(v, x, two, 45, 0, e, c)))}
    case Inr{a}:
      Inr{leaves(g, l, rs, ls, gone, cs, cs2, u, w, two, v, x, e, owns, wants, said, k, a)}

def free.if(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +k: Pre(g, l, rs, ls, gone, cs, cs2, u, w, List.append(&2, Nat, owns, List.append(&2, Nat, wants, said))), +b: Bool, h: Gc.Alt(S.Yes(b), N.Lane.free(two, v, u, N.Cells.notes(cs), owns, wants, said))) -> Gc.Alt(S.Yes(b), N.Lane.free(two, x, w, N.Cells.notes(cs2), owns, wants, said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{free(g, l, rs, ls, gone, cs, cs2, u, w, two, v, x, e, owns, wants, said, k, a)}

# What the lane says a second time
# --------------------------------

def bits(a: Bool, b: Bool, c: Bool) -> Gc.Le(Nat.add(As.One(a), Nat.add(Nat.double(As.One(b)), Nat.double(Nat.double(As.One(c))))), 7n):
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def offer.if(b: Bool, +k: Nat, +m: Gc.Le(1n+k, 7n)) -> Gc.Le(1n+Bt.Place(b, 1n+k), 128n):
  match b:
    case False{}:
      K.le.trans(k, 6n, 17n, m, {==})
    case True{}:
      K.le.trans(k, 6n, 12n, m, {==})

# an offer is a link: also one that no board can have
def offer(+b: Bool, +k: Nat, +y: U32, h: S.Yes(Nat.is_lt(k, As.Open(y)))) -> Gc.Le(1n+Bt.Place(b, 1n+k), 128n):
  offer.if(b, k, K.le.trans(1n+k, As.Open(y), 7n, K.lt.le(k, As.Open(y), h), bits(As.Bit(2n, y), As.Bit(3n, y), As.Bit(4n, y))))

def takes.offer(+xs: List<&2, U32>, +i: Nat, +j: Nat, +k: Nat, +b: Bool, h: As.Takes(xs, i, j, k)) -> Gc.Le(1n+Bt.Place(b, 1n+k), 128n):
  match h:
    case Tuple{_, Tuple{_, c}}:
      offer(b, k, Gr.Nth(j, xs), c)

def behind(+l: Nat, +o: Nat, +j: Nat, +ho: Gc.Le(1n+l, o), +hj: Gc.Le(o, j)) -> No(Nat.is_eq(j, l)):
  Fi.eq.flip(l, j, Bo.before(l, j, K.le.trans(1n+l, o, j, ho, hj)))

def taken(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +id: Nat, k: Buf(g, l, rs, ls, gone, cs, cs2, u, w), h: N.Taken(N.Turn{g, q, s, r, e, wd}, o, u, id)) -> N.Taken(N.Turn{g, q, s, r, e, wd}, o, w, id):
  match k h:
    case Tuple{+kp, Tuple{+rm, Tuple{+fi, +mb}}} Tuple{+xs, Tuple{+i, Tuple{+j, Tuple{+k, Tuple{Tuple{+hj, +hj1}, Tuple{sh, Tuple{Tuple{+len, wi}, Tuple{+tk, sl}}}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      (xs, (i, (j, (k, ((hj, hj1), (So.shown(xs, 0n, g, l, rs, ls, gone, cs, u, w, b, e, fi, rm, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Gc.Le(_, 64n); K.le.trans(List.length(&2, U32, xs), wd, 64n, len, hw)), kp, sh), (Ln.wide(xs, g, l, rs, ls, gone, cs, u, w, N.Other(r), wd, Ln.other(r, hr), (rm, (kp, (mb, fi))), (len, wi)), (tk,
        So.slot(g, l, rs, ls, gone, cs, u, w, j, Bt.Place(b, 1n+k), S.Bytes(id), fi, rm, K.le.trans(1n+j, wd, 64n, hj1, hw), takes.offer(xs, i, j, k, b, tk), Inr{behind(l, o, j, ho, hj)}, kp, sl)))))))))

def Open(+ts: Re.Tasks(), +id: Nat) -> Data:
  S.Yes(Bool.not(S.Nats.has(N.Tasks.open(ts), id)))

def last(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +id: Nat, +k: Buf(g, l, rs, ls, gone, cs, cs2, u, w), +ts: Re.Tasks(), -A: Data, -B: Data, h: Gc.Alt(Gc.And(A, Gc.Alt(Open(ts, id), N.Taken(N.Turn{g, q, s, r, e, wd}, o, u, id))), B)) -> Gc.Alt(Gc.And(A, Gc.Alt(Open(ts, id), N.Taken(N.Turn{g, q, s, r, e, wd}, o, w, id))), B):
  match h:
    case Inl{Tuple{a, Inl{b}}}:
      Inl{(a, Inl{b})}
    case Inl{Tuple{a, Inr{b}}}:
      Inl{(a, Inr{taken(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, id, k, b)})}
    case Inr{b}:
      Inr{b}

def echo(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +k: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), +ts: Re.Tasks(), +said: Re.Nats(), +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +ex: Sc.Buffer.same(x, v, 0), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +wk: Rr.Works(rs, S.Tasks.owns(ts)), h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, two, v, u, N.Cells.notes(cs), ts, said)) ->
  N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, two, x, w, N.Cells.notes(cs2), ts, said):
  match h:
    case Inl{a}:
      Inl{Ln.link(v, x, two, G.At.echo(), 0, ex, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{a, Tuple{b, Tuple{c, Tuple{+n, Tuple{+d, z}}}}}}}}}:
      Inr{(id, (i, (y, (Ln.link(v, x, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n)), ex, a), (Ln.link(v, x, two, U32.inc(G.At.echo()), y, ex, b), (Eh.stay(g, l, rs, ls, gone, cs, cs2, u, w, S.Tasks.owns(ts), id, i, y, st, rl, wk, n, record(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, n, k), d, c), (record(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, n, k), (d,
        last(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, id, buf(g, l, rs, ls, gone, cs, cs2, u, w, ids, k), ts, Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))), z)))))))))}

# The piece of the lane
# ---------------------

def other.if(+i: Nat, +j: Nat, +p: U32, +c: U32, +n: Nat, +hc: S.Yes(U32.is_lt(c, 4)), o: Gc.Alt(Gc.Le(1n+i, j), Gc.Le(1n+j, i)), g: Gc.Spots.has([N.Piece.spot(j, p, c)], Pi.At(i, p, c), n)) -> Empty:
  match o g:
    case Inl{+h} g:
      Pi.one.not(i, j, p, c, n, h, hc, g)
    case Inr{+h} Inl{Tuple{e, _}}:
      Pi.self.no(Pi.At(i, p, c), (%e : Gc.Le(1n+_, Pi.At(i, p, c)); Pi.start.lt(j, i, U32.to_nat(p), N.Piece.pages(c), N.Page.words(), h, Pi.some(c, hc), {==})))
    case Inr{_} Inr{no}:
      no

# what the lane l takes is no piece of another lane
def gone.not(l: Nat, +g: N.Prog, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +i: Nat, +p: U32, +c: U32, +n: Nat, +ne: No(Nat.is_eq(1n+i, l)), +hc: S.Yes(U32.is_lt(c, 4)), +hp: S.Link.is(u, N.Prog.two(g), G.At.base(), p), +hk: S.Link.is(u, N.Prog.two(g), G.At.class(), c), r: Re.Gone.right(l, g, gone, cs, u), q: Gc.Spots.has(gone, Pi.At(i, p, c), n)) -> Empty:
  match l ne r:
    case _ _ Inl{+e}:
      %e : Gc.Spots.has(_, Pi.At(i, p, c), n)
      q
    case 0n _ Inr{no}:
      no
    case 1n++j +ne Inr{Tuple{+p2, Tuple{+c2, Tuple{Tuple{+a, +b}, Tuple{+e, _}}}}}:
      other.if(i, j, p, c, n, hc, V.order(i, j, ne), (%Pi.same.word(u, N.Prog.two(g), G.At.base(), p2, p, a, hp) : Gc.Spots.has([N.Piece.spot(j, _, c)], Pi.At(i, p, c), n); %Pi.same.word(u, N.Prog.two(g), G.At.class(), c2, c, b, hk) : Gc.Spots.has([N.Piece.spot(j, p2, _)], Pi.At(i, p, c), n); %e : Gc.Spots.has(_, Pi.At(i, p, c), n); q))

def Many(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32) -> Data:
  Gc.And(N.Pieces.are(u, N.Prog.two(g), m, p, n, c, cs), N.Class.now(u, N.Prog.two(g)))

def note(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +m: U32, +p: U32, +n: U32, +c: U32, pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), a: Many(g, cs, u, m, p, n, c), h: Bo.Note(cs, i, p, n, c)) -> Bo.Note(cs2, i, p, n, c):
  match pr a h:
    case _ _ Inl{e}:
      Inl{e}
    case _ Tuple{Inr{Tuple{_, Tuple{e, _}}}, _} Inr{_}:
      Inl{(%Equal.sym(U32, n, 0, e) : Gc.Le(1n+U32.to_nat(_), 1n+i); K.le.of_zero(i))}
    case Tuple{_, Tuple{+cst, Tuple{+gr, _}}} Tuple{Inl{Tuple{_, Tuple{+hp, Tuple{_, Tuple{+hk, _}}}}}, +cl} Inr{x}:
      Inr{Bo.note.if(cs2, gone, i, p, c, Pi.note(N.Prog.layout(g), l, rs, gone, cs, cs2, Pi.At(i, p, c), Pi.Size(c), cst, Pi.have.has(N.Cells.notes(cs), Pi.At(i, p, c), Pi.Size(c), x)), q => gone.not(l, g, gone, cs, u, i, p, c, Pi.Size(c), ne, Bo.few.pages(u, N.Prog.two(g), c, cl, hk), hp, hk, gr, q))}

def space.is(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +y: Maybe<&2, S.Space>, pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), h: {S.Spaces.of(N.Cells.lanes(cs), 1n+i) == y : Maybe<&2, S.Space>}) -> {S.Spaces.of(N.Cells.lanes(cs2), 1n+i) == y : Maybe<&2, S.Space>}:
  match pr:
    case Tuple{_, Tuple{+cst, _}}:
      %Pi.space(N.Prog.layout(g), l, rs, gone, cs, cs2, 1n+i, Fi.eq.flip(1n+i, l, ne), cst) : {_ == y : Maybe<&2, S.Space>}
      h

def room(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +m: U32, +p: U32, +n: U32, +c: U32, +pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), +a: Many(g, cs, u, m, p, n, c), h: Bo.Free(i, cs, p, n, c)) -> Bo.Free(i, cs2, p, n, c):
  match h:
    case Tuple{b, z}:
      (space.is(g, l, rs, ls, gone, cs, cs2, u, w, ids, i, ne, None{}, pr, b), note(g, l, rs, ls, gone, cs, cs2, u, w, ids, i, ne, m, p, n, c, pr, a, z))

# N.Piece.now, of the notes and the lanes
def Now(+g: N.Prog, +e: U32, +i: Nat, +cs: S.Cells, +v: Mm.Buffers, +p: U32, +n: U32, +c: U32, +busy: Bool) -> Data:
  Gc.Alt(Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), G.At.made(), U32.inc(e)), Gc.Le(1n+i, U32.to_nat(n))), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), 1n+i) == Some{s} : Maybe<&2, S.Space>}, Gc.And(N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(N.Prog.layout(g), s), N.Space.last(s)), Gc.And(Gc.And(S.Control.is(v, G.Reg.old(), S.Bytes(N.Space.old(s))), Gc.Le(N.Space.old(s), N.Space.last(s))), Gc.Alt(S.Yes(busy), N.Room.rests(N.Prog.nums(g), cs, v, s))))))),
    Gc.And(N.Made.before(v, N.Prog.two(g), e), Bo.Free(i, cs, p, n, c)))

def now.in(cs: S.Cells, +g: N.Prog, +e: U32, +i: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +p: U32, +n: U32, +c: U32, +busy: Bool, h: N.Piece.now(g, e, i, cs, u, v, p, n, c, busy)) -> Now(g, e, i, cs, v, p, n, c, busy):
  match cs:
    case S.Cells{_, _, _, _}:
      h

def now.out(cs: S.Cells, +g: N.Prog, +e: U32, +i: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +p: U32, +n: U32, +c: U32, +busy: Bool, h: Now(g, e, i, cs, v, p, n, c, busy)) -> N.Piece.now(g, e, i, cs, u, v, p, n, c, busy):
  match cs:
    case S.Cells{_, _, _, _}:
      h

def piece(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +m: U32, +p: U32, +n: U32, +c: U32, +pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), +a: Many(g, cs, u, m, p, n, c), +e: U32, +v: Mm.Buffers, +x: Mm.Buffers, +ex: Sc.Buffer.same(x, v, 0), +sv: Sc.Shared.same(v, u), +sx: Sc.Shared.same(x, w), +busy: Bool, h: Now(g, e, i, cs, v, p, n, c, busy)) -> Now(g, e, i, cs2, x, p, n, c, busy):
  match h:
    case Inl{Tuple{Tuple{b, le}, Tuple{+s, Tuple{+d, Tuple{f, Tuple{Tuple{o, o1}, z}}}}}}:
      Inl{((Ln.link(v, x, N.Prog.two(g), G.At.made(), U32.inc(e), ex, b), le), (s, (space.is(g, l, rs, ls, gone, cs, cs2, u, w, ids, i, ne, Some{s}, pr, d), (f, ((Fi.as.was(v, x, G.Reg.old(), S.Bytes(N.Space.old(s)), V.at.read(v, x, 0, G.Reg.old(), ex), o), o1), rests.if(g, l, rs, ls, gone, cs, cs2, u, w, ids, i, s, v, x, ne, d, sv, (ex, sx), busy, pr, z))))))}
    case Inr{Tuple{b, d}}:
      Inr{(made(v, x, ex, N.Prog.two(g), e, b), room(g, l, rs, ls, gone, cs, cs2, u, w, ids, i, ne, m, p, n, c, pr, a, d))}

# The lanes
# ---------

def Ids(+ts: Re.Tasks(), +said: Re.Nats()) -> Re.Nats():
  List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(ts), said))

def Of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32) -> Data:
  Gc.And(Pre(g, l, rs, ls, gone, cs, cs2, u, w, Ids(ts, said)), Gc.And(Many(g, cs, u, m, p, n, c), Gc.And(Gc.Le(1n+l, o), Gc.And(Gc.Le(wd, 64n), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Rr.Works(rs, S.Tasks.owns(ts)))))))))

# what the lane with the number 1+i sees
def See(+v: Mm.Buffers, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, +p: U32, +n: U32, +c: U32, +i: Nat) -> Data:
  Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(i, cs, p, n, c))),
    Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, v, p, n, c, i)))

def see(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), of: Of(g, l, rs, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), +v: Mm.Buffers, +x: Mm.Buffers, +ex: Sc.Buffer.same(x, v, 0), +sv: Sc.Shared.same(v, u), +sx: Sc.Shared.same(x, w), h: See(v, g, q, s, r, e, wd, o, ts, said, cs, u, p, n, c, i)) ->
  See(x, g, q, s, r, e, wd, o, ts, said, cs2, w, p, n, c, i):
  match of h:
    case Tuple{+pr, Tuple{+a, _}} Inl{Tuple{Tuple{+y, Tuple{b, d}}, Tuple{f, z}}}:
      Inl{((y, (Ln.link(v, x, N.Prog.two(g), G.At.epoch(), y, ex, b), d)), (made(v, x, ex, N.Prog.two(g), e, f), Bo.free.out(cs2, i, p, n, c, room(g, l, rs, ls, gone, cs, cs2, u, w, Ids(ts, said), i, ne, m, p, n, c, pr, a, Bo.free.in(cs, i, p, n, c, z)))))}
    case Tuple{+pr, Tuple{+a, Tuple{+ho, Tuple{+hw, Tuple{+hr, Tuple{+st, Tuple{+rl, +wk}}}}}}} Inr{Tuple{b, Tuple{d, Tuple{f, Tuple{y, z}}}}}:
      +busy = S.Nats.has(S.Tasks.lanes(ts), 1n+i)
      Inr{(Ln.link(v, x, N.Prog.two(g), G.At.epoch(), e, ex, b), (full(v, x, ex, N.Prog.two(g), d), (echo(g, l, rs, ls, gone, cs, cs2, u, w, Ids(ts, said), q, s, r, e, wd, o, ho, hw, hr, pr, ts, said, N.Prog.two(g), v, x, ex, st, rl, wk, f), (free.if(g, l, rs, ls, gone, cs, cs2, u, w, N.Prog.two(g), v, x, ex, S.Tasks.owns(ts), S.Tasks.wants(ts), said, pr, busy, y),
        now.out(cs2, g, e, i, w, x, p, n, c, busy, piece(g, l, rs, ls, gone, cs, cs2, u, w, Ids(ts, said), i, ne, m, p, n, c, pr, a, e, v, x, ex, sv, sx, busy, now.in(cs, g, e, i, u, v, p, n, c, busy, z)))))))}

def shared(+u: Mm.Buffers, +j: Nat, +two: Nat, +v: Mm.Buffers, y: S.View.of(u, j, two, v)) -> Sc.Shared.same(v, u):
  (_, (_, a)) = y
  a

def new.view(+i: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +ne: No(Nat.is_eq(1n+i, l)), +hi: Gc.Le(2n+i, 64n), pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), +v: Mm.Buffers, y: S.View.of(u, 1n+i, N.Prog.two(g), v)) -> Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, 1n+i, N.Prog.two(g), x))):
  match pr:
    case Tuple{Tuple{Tuple{+kp, Tuple{+rm, Tuple{+fi, _}}}, _}, _}:
      V.view(g, l, rs, ls, gone, cs, u, w, 1n+i, v, fi, rm, hi, ne, kp, y)

def seen(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), of: Of(g, l, rs, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), +v: Mm.Buffers, +sv: Sc.Shared.same(v, u), st: Gc.And(N.Status.right(v), Fc.Helper(N.Prog.nums(g), v)), h: See(v, g, q, s, r, e, wd, o, ts, said, cs, u, p, n, c, i),
  y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, 1n+i, N.Prog.two(g), x)))) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c, i):
  match st y:
    case Tuple{sr, bl} Tuple{+x, Tuple{Tuple{+ex, +sx}, y}}:
      (x, ((y, (status(v, x, ex, sr), helper(v, x, ex, N.Prog.nums(g), bl))), see(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, ne, of, v, x, ex, sv, sx, h)))

def lane.if(b: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +eq: {Nat.is_eq(1n+i, l) == b : Bool}, +hi: Gc.Le(2n+i, 64n), of: Of(g, l, rs, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), h: Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c, i)) ->
  Gc.Alt({1n+i == l : Nat}, Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c, i)):
  match b of h:
    case True{} _ _:
      Inl{K.eq.nat(1n+i, l, eq)}
    case False{} Tuple{+pr, +more} Tuple{+v, Tuple{Tuple{+y, st}, h}}:
      Inr{seen(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, eq, (pr, more), v, shared(u, 1n+i, N.Prog.two(g), v, y), st, h, new.view(i, g, l, rs, ls, gone, cs, cs2, u, w, Ids(ts, said), eq, hi, pr, v, y))}

def lane.or(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +hi: Gc.Le(2n+i, 64n), of: Of(g, l, rs, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c),
  h: Gc.Alt({1n+i == l : Nat}, Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c, i))) -> Gc.Alt({1n+i == l : Nat}, Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c, i)):
  match h:
    case Inl{e1}:
      Inl{e1}
    case Inr{a}:
      lane.if(Nat.is_eq(1n+i, l), g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, {==}, hi, of, a)

def all(k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +hk: Gc.Le(1n+k, 64n), +pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w, Ids(ts, said)), +mo: Many(g, cs, u, m, p, n, c), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Rr.Works(rs, S.Tasks.owns(ts))))), h: Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c)) -> Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++i +hk Tuple{a, more}:
      (lane.or(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, hk, (pr, (mo, (ho, (hw, hr)))), a), all(i, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), pr, mo, ho, hw, hr, more))

# what is known of the lane l is left out
def forget(k: Nat, +l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Re.Lanes.but(k, l, t, g, e, o, ts, said, cs, bs, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, more}:
      (Inr{a}, forget(i, l, t, g, e, o, ts, said, cs, bs, p, n, c, more))

# LAW: Lanes.law
def lanes() -> La.Lanes.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +k => +ts => +said => +o => +p => +n => +c => +m => pi => cl => hk => ho => hw => +re => kn => wk => _ => hr => mb => h =>
    all(k, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, hk, pre(g, l, rs, ls, gone, cs, cs2, u, w, Ids(ts, said), st, re, kn, mb), (pi, cl), ho, hw, (hr, (st, (re, wk))), forget(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c, h))

# LAW: Buts.law
def buts() -> La.Buts.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +k => +ts => +said => +o => +p => +n => +c => +m => pi => cl => hk => ho => hw => +re => kn => wk => _ => hr => mb => h =>
    all(k, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, hk, pre(g, l, rs, ls, gone, cs, cs2, u, w, Ids(ts, said), st, re, kn, mb), (pi, cl), ho, hw, (hr, (st, (re, wk))), h)

# The first lane, when another one has the turn
# ---------------------------------------------

# a link of the first lane is as before
def first(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ne: No(Nat.is_eq(l, 0n)), +p: Nat, +z: U32, +hp: Gc.Le(1n+p, 128n), b: Buf(g, l, rs, ls, gone, cs, cs2, u, w), h: S.Link.is(u, N.Prog.two(g), Gr.U(p), z)) -> S.Link.is(w, N.Prog.two(g), Gr.U(p), z):
  match b:
    case Tuple{+kp, Tuple{+rm, Tuple{+fi, _}}}:
      +e = Gr.nat(Sl.Slice.links(N.Prog.two(g)), p)
      %e : {Me.Read(w, 0, _) == Some{z} : Mu()}
      So.slot(g, l, rs, ls, gone, cs, u, w, 0n, p, z, fi, rm, {==}, hp, Inr{Fi.eq.flip(l, 0n, ne)}, kp, (%Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(N.Prog.two(g)), p)), U32.add(Gr.U(Sl.Slice.links(N.Prog.two(g))), Gr.U(p)), e) : {Me.Read(u, 0, _) == Some{z} : Mu()}; h))

def still(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +gr: Re.Gone.right(l, g, gone, cs, u), +cst: Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), +a: Nat, q: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) -> Gc.Spots.has(N.Cells.notes(cs2), a, 6n):
  Rd.still(cs2, gone, a, Rd.sizes(l, g, gone, cs, u, gr), Pi.note(N.Prog.layout(g), l, rs, gone, cs, cs2, a, 6n, cst, q))

def echo.first(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +o: Nat, +ne: No(Nat.is_eq(l, 0n)), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +wk: Rr.Works(rs, S.Tasks.owns(ts)), +sq: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said)) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), w, w, N.Cells.notes(cs2), ts, said):
  match st h:
    case Tuple{Tuple{_, +rm}, Tuple{+kp, Tuple{_, Tuple{_, Tuple{+fi, _}}}}} Inl{a}:
      Inl{first(g, l, rs, ls, gone, cs, cs2, u, w, ne, 104n, 0, {==}, (kp, (rm, (fi, mb))), a)}
    case Tuple{Tuple{_, +rm}, Tuple{+kp, Tuple{+cst, Tuple{Tuple{+gr, _}, Tuple{+fi, _}}}}} Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{a, Tuple{b, Tuple{d, Tuple{+n, Tuple{+f, z}}}}}}}}}:
      Inr{(id, (i, (y, (first(g, l, rs, ls, gone, cs, cs2, u, w, ne, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), {==}, (kp, (rm, (fi, mb))), a), (first(g, l, rs, ls, gone, cs, cs2, u, w, ne, 105n, y, {==}, (kp, (rm, (fi, mb))), b), (Eh.stay(g, l, rs, ls, gone, cs, cs2, u, w, S.Tasks.owns(ts), id, i, y, sq, rl, wk, n, still(g, l, rs, ls, gone, cs, cs2, u, w, gr, cst, id, n), f, d), (still(g, l, rs, ls, gone, cs, cs2, u, w, gr, cst, id, n), (f,
        last(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, id, (kp, (rm, (fi, mb))), ts, Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))), z)))))))))}

# LAW: Echo.law
def echoes() -> La.Echo.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +ts => +said => +o => ne => ho => hw => hr => mb => rl => wk => h => echo.first(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, ts, said, o, ne, ho, hw, hr, mb, rl, wk, st, st, h)

# The hole is filled
# ------------------

def fill.if(+t: N.Turn, +g: N.Prog, +e: U32, +l: Nat, +i: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +o: Nat, +cs: S.Cells, +w: Mm.Buffers, +p: U32, +n: U32, +c: U32, own: Re.Own.lane(t, g, e, o, ts, said, cs, w, p, n, c, l), h: Gc.Alt({1n+i == 1n+l : Nat}, Re.Own.lane(t, g, e, o, ts, said, cs, w, p, n, c, i))) -> Re.Own.lane(t, g, e, o, ts, said, cs, w, p, n, c, i):
  match h:
    case Inl{q}:
      %Equal.sym(Nat, i, l, K.eq.nat(i, l, (%Equal.sym(Nat, 1n+i, 1n+l, q) : S.Yes(Nat.is_eq(_, 1n+l)); K.eq.refl(l)))) : Re.Own.lane(t, g, e, o, ts, said, cs, w, p, n, c, _)
      own
    case Inr{x}:
      x

def fill(k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +l: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +o: Nat, +cs: S.Cells, +w: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Re.Lanes.but(k, 1n+l, t, g, e, o, ts, said, cs, w, p, n, c), +own: Re.Own.lane(t, g, e, o, ts, said, cs, w, p, n, c, l)) -> N.Lanes.now(k, t, g, e, o, ts, said, cs, w, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, more}:
      (fill.if(t, g, e, l, i, ts, said, o, cs, w, p, n, c, own, a), fill(i, t, g, e, l, ts, said, o, cs, w, p, n, c, more, own))

# LAW: Fill.law
def fills() -> La.Fill.law():
  +t => +g => +e => +k => +l => +ts => +said => +o => +cs => +w => +p => +n => +c => h => own => fill(k, t, g, e, l, ts, said, o, cs, w, p, n, c, h, own)
