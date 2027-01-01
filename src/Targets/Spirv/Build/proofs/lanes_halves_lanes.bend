# The other lanes, when a lane pays the half that it owes
# ========================================================
#
# The half i0 of the record id0 becomes x0, and nothing else changes. Debt of ./lanes_halves.bend: a lane owed it. LEMMA lanes: N.Lanes.now stays. LEMMA first: what the first lane owes stays. It is ./lanes_rest_others.bend for a record that nobody works for: who owes a half of another record reads another word, and who owes this one reads the other half.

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
import ../../../../Shared/proofs/numop.bend as Qo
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
import ./lanes_sole_words.bend as Os
import ./lanes_sole_start.bend as Oo
import ./lanes_sole_law.bend as Ol
import ./lanes_rest_saids.bend as Sd
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_echo.bend as Ec
import ./lanes_sole_rest.bend as Lr2
import ./lanes_halves.bend as Hv

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Rs(+id: Nat, +i: U32, +x: U32) -> Re.Recs():
  [Re.Rec{id, i, x}]

# as half of ./lanes_rest_others.bend, for any word that is not written
def half.at(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +p: Nat, +z: U32, +hp: Gc.Le(1n+p, 8n), +sk: Pl.Skip(rs, Nat.add(Nat.double(a), p)), +q: Gc.Spots.has(N.Cells.notes(cs), a, 6n), k: Ot.Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids), h: S.Note.is(u, a, Gr.U(p), z)) -> S.Note.is(w, a, Gr.U(p), z):
  match k:
    case Tuple{Tuple{Tuple{+kp, Tuple{_, Tuple{_, Tuple{+r, Tuple{+rf, Tuple{+had, _}}}}}}, Tuple{Tuple{+are, +ap}, Tuple{+p1, Tuple{+p2, Tuple{Tuple{+p3, +he}, +p4}}}}}, Tuple{_, Tuple{+gr, Tuple{+kn, _}}}}:
      +f = Nm.fits.le(Nu.n32(), Nat.add(Nat.double(a), p), Nat.add(Nat.double(a), 12n), K.le.mono(Nat.double(a), p, 12n, K.le.trans(p, 1n+p, 12n, K.le.succ(p, p, K.le.refl(p)), K.le.trans(1n+p, 8n, 12n, hp, {==}))), Cl.fit.at(N.Cells.notes(cs), a, 6n, He.notes.fit(g, cs, ((are, ap), (p1, (p2, ((p3, he), p4))))), q))
      Equal.trans(Mu(), Me.Read(w, 1, U32.add(Ls.At(a), Gr.U(p))), Me.Read(u, 1, U32.add(Ls.At(a), Gr.U(p))), Some{z},
        (%Equal.sym(U32, U32.add(Ls.At(a), Gr.U(p)), Gr.U(Nat.add(Nat.double(a), p)), Ot.place(a, p)) : {Me.Read(w, 1, _) == Me.Read(u, 1, _) : Mu()};
          V.same.read(u, w, 1, Gr.U(Nat.add(Nat.double(a), p)), Pl.word(g, l, rs, ls, gone, cs, u, w, a, 6n, p, f, K.le.trans(1n+p, 8n, 12n, hp, {==}), rf,
            Wh.join(N.Cells.lanes(cs), l, N.Prog.layout(g), a, 6n, Cl.own(N.Cells.lanes(cs), l, N.Prog.layout(g), a, 6n, Cl.apart.at(N.Cells.notes(cs), Sn.Spans(g, cs), a, 6n, ap, q)), Cl.apart.at(N.Cells.notes(cs), Wh.Of(N.Cells.lanes(cs), l), a, 6n, Wh.notes(N.Prog.layout(g), cs, l, he), q)),
            Cl.note.gone(gone, N.Cells.notes(cs), a, 6n, had, Rd.sizes(l, g, gone, cs, u, gr), are, q), sk, kp))), h)


# one of the two halves
def Value(+x: U32) -> Data:
  Gc.Alt({x == 2 : U32}, {x == 3 : U32})

# THE PAYMENT
def Of(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e: U32, +l0: Nat) -> Data:
  Gc.And(Ot.Pre(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0]), Gc.And(Hv.Debt(u, N.Prog.two(g), e, l0, id0, i0), Gc.And(Gc.And(Value(x0), S.Note.is(u, id0, U32.sub(5, i0), x0)), Sd.Small(g, cs))))

def not.in(+a: Nat, +id0: Nat, +n: No(Nat.is_eq(a, id0))) -> No(S.Nats.has([id0], a)):
  %Equal.sym(Bool, Nat.is_eq(a, id0), False{}, n) : No(Bool.or(_, False{}))
  {==}

def beside.of(+id: Nat, +i: U32, +x: U32, h: Os.Two(i)) -> Pl.Skip(Rs(id, i, x), Nat.add(Nat.double(id), U32.to_nat(U32.sub(5, i)))):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 2, e) : Pl.Skip(Rs(id, _, x), Nat.add(Nat.double(id), U32.to_nat(U32.sub(5, _))))
      (Cl.side(Nat.double(id), 3n, 2n, Inr{{==}}), Unit{})
    case Inr{+e}:
      %Equal.sym(U32, i, 3, e) : Pl.Skip(Rs(id, _, x), Nat.add(Nat.double(id), U32.to_nat(U32.sub(5, _))))
      (Cl.side(Nat.double(id), 2n, 3n, Inl{{==}}), Unit{})

def few(+i: U32, h: Os.Two(i)) -> Gc.Le(1n+U32.to_nat(U32.sub(5, i)), 8n):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 2, e) : Gc.Le(1n+U32.to_nat(U32.sub(5, _)), 8n)
      {==}
    case Inr{+e}:
      %Equal.sym(U32, i, 3, e) : Gc.Le(1n+U32.to_nat(U32.sub(5, _)), 8n)
      {==}

def number(+i: U32, h: Os.Two(i)) -> {Gr.U(U32.to_nat(U32.sub(5, i))) == U32.sub(5, i) : U32}:
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 2, e) : {Gr.U(U32.to_nat(U32.sub(5, _))) == U32.sub(5, _) : U32}
      {==}
    case Inr{+e}:
      %Equal.sym(U32, i, 3, e) : {Gr.U(U32.to_nat(U32.sub(5, _))) == U32.sub(5, _) : U32}
      {==}

# the other half of the record stays
def same(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +t: Os.Two(i0), +z: U32, +q: Gc.Spots.has(N.Cells.notes(cs), id0, 6n), k: Ot.Pre(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0]), h: S.Note.is(u, id0, U32.sub(5, i0), z)) -> S.Note.is(w, id0, U32.sub(5, i0), z):
  %number(i0, t) : S.Note.is(w, id0, _, z)
  half.at(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], id0, U32.to_nat(U32.sub(5, i0)), z, few(i0, t), beside.of(id0, i0, x0, t), q, k, (%Equal.sym(U32, Gr.U(U32.to_nat(U32.sub(5, i0))), U32.sub(5, i0), number(i0, t)) : S.Note.is(u, id0, _, z); h))

# a half of another record stays
def other(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +a: Nat, +i: U32, +t: Os.Two(i), +z: U32, +n: No(Nat.is_eq(a, id0)), +q: Gc.Spots.has(N.Cells.notes(cs), a, 6n), k: Ot.Pre(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0]), h: S.Note.is(u, a, U32.sub(5, i), z)) -> S.Note.is(w, a, U32.sub(5, i), z):
  %number(i, t) : S.Note.is(w, a, _, z)
  Ot.half(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], a, U32.to_nat(U32.sub(5, i)), z, few(i, t), not.in(a, id0, n), q, k, (%Equal.sym(U32, Gr.U(U32.to_nat(U32.sub(5, i))), U32.sub(5, i), number(i, t)) : S.Note.is(u, a, _, z); h))

def owed(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +id: Nat, +i: U32, +t: Os.Two(i), +z: U32, +q: Gc.Spots.has(N.Cells.notes(cs), id, 6n), k: Ot.Pre(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0]), ap: Hv.Apart(id0, i0, id, i), h: S.Note.is(u, id, U32.sub(5, i), z)) -> S.Note.is(w, id, U32.sub(5, i), z):
  match ap:
    case Inl{Tuple{+e1, +e2}}:
      %Equal.sym(Nat, id, id0, e1) : S.Note.is(w, _, U32.sub(5, i), z)
      %Equal.sym(U32, i, i0, e2) : S.Note.is(w, id0, U32.sub(5, _), z)
      same(g, cs, u, w, id0, i0, x0, (%e2 : Os.Two(_); t), z, (%e1 : Gc.Spots.has(N.Cells.notes(cs), _, 6n); q), k, (%e2 : S.Note.is(u, id0, U32.sub(5, _), z); %e1 : S.Note.is(u, _, U32.sub(5, i), z); h))
    case Inr{+n}:
      other(g, cs, u, w, id0, i0, x0, id, i, t, z, n, q, k, h)

# What a lane owes
# ----------------

def echo.in(+b: Bool, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e: U32, +l0: Nat, +q: Ss.Fix, +s: Fl.Step, +r: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ts: Re.Tasks(), +said: Re.Nats(), +v: Mm.Buffers, +x: Mm.Buffers, +m: Nat, +hm: {Nat.is_lt(m, 64n) == True{} : Bool}, +kn: Bt.Slot.is(u, N.Prog.two(g), m, 47n, e),
  +id: Nat, +i: U32, +y: U32, +eq: {U32.is_eq(Os.At(id, i), 0) == b : Bool}, +at: S.Link.is(v, N.Prog.two(g), G.At.echo(), Os.At(id, i)), +sl: Bt.Slot.is(u, N.Prog.two(g), m, 104n, Os.At(id, i)), +ex: Sc.Buffer.same(x, v, 0), b1: S.Link.is(v, N.Prog.two(g), U32.inc(G.At.echo()), y), c: S.Note.is(u, id, U32.sub(5, i), y), +t: Os.Two(i), +n: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +d: S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))),
  z: Gc.Alt(Gc.And(Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.Alt(Ot.Open(ts, id), N.Taken(N.Turn{g, q, s, r, e, wd}, o, u, id))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id)))))), k: Of(g, cs, u, w, id0, i0, x0, e, l0)) ->
  N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, N.Cells.notes(cs), ts, said):
  match b k:
    case True{} _:
      Inl{Ln.link(v, x, N.Prog.two(g), G.At.echo(), 0, ex, (%Qo.eq.of(Os.At(id, i), 0, eq) : S.Link.is(v, N.Prog.two(g), G.At.echo(), _); at))}
    case False{} Tuple{+pr, Tuple{+db, Tuple{_, +sm}}}:
      +ap = {Hv.apart(u, N.Prog.two(g), e, l0, id0, i0, m, id, i, hm, Sd.far.small(g, cs, id, n, sm), t, eq, kn, sl, db) : Hv.Apart(id0, i0, id, i)}
      Inr{(id, (i, (y, (Ln.link(v, x, N.Prog.two(g), G.At.echo(), Os.At(id, i), ex, at), (Ln.link(v, x, N.Prog.two(g), U32.inc(G.At.echo()), y, ex, b1), ((t, owed(g, cs, u, w, id0, i0, x0, id, i, t, y, n, pr, ap, c)), (n, (d,
        Ot.last(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, q, s, r, e, wd, o, ho, hw, hr, id, Ot.buf(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], pr), ts, Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))), z)))))))))}

# v: what the lane m sees before, and x after
def echo(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e: U32, +l0: Nat, +q: Ss.Fix, +s: Fl.Step, +r: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ts: Re.Tasks(), +said: Re.Nats(), +v: Mm.Buffers, +x: Mm.Buffers, +m: Nat, +hm: {Nat.is_lt(m, 64n) == True{} : Bool}, +kn: Bt.Slot.is(u, N.Prog.two(g), m, 47n, e),
  sl: (@+z: U32 -> S.Link.is(v, N.Prog.two(g), G.At.echo(), z) -> Bt.Slot.is(u, N.Prog.two(g), m, 104n, z)), +ex: Sc.Buffer.same(x, v, 0), k: Of(g, cs, u, w, id0, i0, x0, e, l0), h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), v, u, N.Cells.notes(cs), ts, said)) ->
  N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, N.Cells.notes(cs), ts, said):
  match h:
    case Inl{a}:
      Inl{Ln.link(v, x, N.Prog.two(g), G.At.echo(), 0, ex, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{+a, Tuple{b1, Tuple{Tuple{+t, c}, Tuple{+n, Tuple{+d, z}}}}}}}}}:
      echo.in(U32.is_eq(Os.At(id, i), 0), g, cs, u, w, id0, i0, x0, e, l0, q, s, r, wd, o, ho, hw, hr, ts, said, v, x, m, hm, kn, id, i, y, {==}, a, sl(Os.At(id, i))(a), ex, b1, c, t, n, d, z, k)

# A lane without a task
# ---------------------

def zero.not(+x0: U32, v: Value(x0), +e: {0 == x0 : U32}) -> Empty:
  match v:
    case Inl{+a}:
      K.ft(Empty, (%(Equal.trans(U32, 0, x0, 2, e, a)) : {True{} == U32.is_eq(0, _) : Bool}; {==}))
    case Inr{+a}:
      K.ft(Empty, (%(Equal.trans(U32, 0, x0, 3, e, a)) : {True{} == U32.is_eq(0, _) : Bool}; {==}))

def one.word(+u: Mm.Buffers, +id: Nat, +i: U32, +x: U32, +y: U32, +a: S.Note.is(u, id, i, x), b: S.Note.is(u, id, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Me.Read(u, 1, U32.add(Ls.At(id), i)), Some{y}, Equal.sym(Mu(), Me.Read(u, 1, U32.add(Ls.At(id), i)), Some{x}, a), b))

def no.value(+u: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, t: Os.Two(i0), v: Value(x0), h: S.Note.is(u, id0, U32.sub(5, i0), x0), +h2: S.Note.is(u, id0, 2, 0), +h3: S.Note.is(u, id0, 3, 0)) -> Empty:
  match t:
    case Inl{+e}:
      zero.not(x0, v, one.word(u, id0, 3, 0, x0, h3, (%e : S.Note.is(u, id0, U32.sub(5, _), x0); h)))
    case Inr{+e}:
      zero.not(x0, v, one.word(u, id0, 2, 0, x0, h2, (%e : S.Note.is(u, id0, U32.sub(5, _), x0); h)))

def not.this(+u: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +id: Nat, +t: Os.Two(i0), +v: Value(x0), +h: S.Note.is(u, id0, U32.sub(5, i0), x0), +h2: S.Note.is(u, id, 2, 0), +h3: S.Note.is(u, id, 3, 0)) -> No(Nat.is_eq(id, id0)):
  Ol.no.of(Nat.is_eq(id, id0), +q => no.value(u, id0, i0, x0, t, v, h, (%K.eq.nat(id, id0, q) : S.Note.is(u, _, 2, 0); h2), (%K.eq.nat(id, id0, q) : S.Note.is(u, _, 3, 0); h3)))

def leaves(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e0: U32, +l0: Nat, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), kk: Of(g, cs, u, w, id0, i0, x0, e0, l0), h: N.Lane.gone(two, v, u, N.Cells.notes(cs), owns, wants, said)) -> N.Lane.gone(two, x, w, N.Cells.notes(cs), owns, wants, said):
  match kk h:
    case Tuple{+k, Tuple{Tuple{Tuple{_, +t0}, _}, Tuple{Tuple{+v0, +n0}, _}}} Tuple{a, Tuple{z, Tuple{+id, Tuple{+n, Tuple{hn, Tuple{b, Tuple{c, Tuple{+q, Tuple{+w1, Tuple{+s1, Tuple{Tuple{+h2, +h3}, Tuple{+o1, Tuple{Tuple{h6, h7}, Tuple{Tuple{y1, y2}, en}}}}}}}}}}}}}}:
      +no = {not.in(id, id0, not.this(u, id0, i0, x0, id, t0, v0, n0, h2, h3)) : No(S.Nats.has([id0], id))}
      (Ln.link(v, x, two, 17, 4, e, a), (Ln.none(v, x, two, e, z), (id, (n, (hn, (Ln.link(v, x, two, 20, Gr.U(1n+n), e, b), (Ln.link(v, x, two, Gr.U(Nat.add(64n, Nat.double(n))), S.Bytes(id), e, c), (q, (w1, (s1,
        ((Ot.half(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], id, 2n, 0, {==}, no, q, k, h2), Ot.half(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], id, 3n, 0, {==}, no, q, k, h3)), (o1, ((Ot.flag(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], id, 6n, {==}, no, q, k, h6), Ot.flag(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], id, 7n, {==}, no, q, k, h7)),
          ((Ln.link(v, x, two, 44, Gr.U(1n+n), e, y1), Ln.link(v, x, two, Gr.U(Nat.add(65n, Nat.double(n))), 5, e, y2)), Ot.noted(1n+n, 0n, g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], two, v, x, e, k, en)))))))))))))))

def free.if(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e0: U32, +l0: Nat, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), k: Of(g, cs, u, w, id0, i0, x0, e0, l0), +b: Bool, h: Gc.Alt(S.Yes(b), N.Lane.free(two, v, u, N.Cells.notes(cs), owns, wants, said))) -> Gc.Alt(S.Yes(b), N.Lane.free(two, x, w, N.Cells.notes(cs), owns, wants, said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{Tuple{a, Tuple{b, c}}}}:
      Inr{Inl{(Ln.link(v, x, two, 17, 0, e, a), (Ln.link(v, x, two, 44, 0, e, b), Ln.link(v, x, two, 45, 0, e, c)))}}
    case Inr{Inr{a}}:
      Inr{Inr{leaves(g, cs, u, w, id0, i0, x0, e0, l0, two, v, x, e, owns, wants, said, k, a)}}

# The lanes
# ---------

def pre(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e: U32, +l0: Nat, h: Of(g, cs, u, w, id0, i0, x0, e, l0)) -> Ot.Pre(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0]):
  match h:
    case Tuple{a, _}:
      a

def see(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e: U32, +l0: Nat, +q: Ss.Fix, +s: Fl.Step, +r: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +hi: {Nat.is_lt(1n+i, 64n) == True{} : Bool}, +kk: Of(g, cs, u, w, id0, i0, x0, e, l0), +a: Ot.Many(g, cs, u, m, p, n, c), +v: Mm.Buffers, +x: Mm.Buffers, +vw: S.View.of(u, 1n+i, N.Prog.two(g), v), +ex: Sc.Buffer.same(x, v, 0), +sv: Sc.Shared.same(v, u), +sx: Sc.Shared.same(x, w),
  h: Ot.See(v, g, q, s, r, e, wd, o, ts, said, cs, u, p, n, c, i)) -> Ot.See(x, g, q, s, r, e, wd, o, ts, said, cs, w, p, n, c, i):
  match h:
    case Inl{Tuple{Tuple{+y, Tuple{b, d}}, Tuple{f, z}}}:
      Inl{((y, (Ln.link(v, x, N.Prog.two(g), G.At.epoch(), y, ex, b), d)), (Ot.made(v, x, ex, N.Prog.two(g), e, f), z))}
    case Inr{Tuple{+b, Tuple{d, Tuple{f, Tuple{y, z}}}}}:
      +busy = S.Nats.has(S.Tasks.lanes(ts), 1n+i)
      Inr{(Ln.link(v, x, N.Prog.two(g), G.At.epoch(), e, ex, b), (Ot.full(v, x, ex, N.Prog.two(g), d), (echo(g, cs, u, w, id0, i0, x0, e, l0, q, s, r, wd, o, ho, hw, hr, ts, said, v, x, 1n+i, hi, Oo.slot(u, 1n+i, N.Prog.two(g), v, 47n, e, {==}, vw, b), +t => t0 => Oo.slot(u, 1n+i, N.Prog.two(g), v, 104n, t, {==}, vw, t0), ex, kk, f), (free.if(g, cs, u, w, id0, i0, x0, e, l0, N.Prog.two(g), v, x, ex, S.Tasks.owns(ts), S.Tasks.wants(ts), said, kk, busy, y),
        Ot.now.out(cs, g, e, i, w, x, p, n, c, busy, Ot.piece(g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], i, {==}, m, p, n, c, pre(g, cs, u, w, id0, i0, x0, e, l0, kk), a, e, v, x, ex, sv, sx, busy, Ot.now.in(cs, g, e, i, u, v, p, n, c, busy, z)))))))}

def seen(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e: U32, +l0: Nat, +q: Ss.Fix, +s: Fl.Step, +r: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +hi: {Nat.is_lt(1n+i, 64n) == True{} : Bool}, +kk: Of(g, cs, u, w, id0, i0, x0, e, l0), +a: Ot.Many(g, cs, u, m, p, n, c), +v: Mm.Buffers, +vw: S.View.of(u, 1n+i, N.Prog.two(g), v), st: Gc.And(N.Status.right(v), Fc.Helper(N.Prog.nums(g), v)),
  h: Ot.See(v, g, q, s, r, e, wd, o, ts, said, cs, u, p, n, c, i), y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, 1n+i, N.Prog.two(g), x)))) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, w, p, n, c, i):
  match st y:
    case Tuple{sr, bl} Tuple{+x, Tuple{Tuple{+ex, +sx}, y}}:
      (x, ((y, (Ot.status(v, x, ex, sr), Ot.helper(v, x, ex, N.Prog.nums(g), bl))), see(g, cs, u, w, id0, i0, x0, e, l0, q, s, r, wd, o, ho, hw, hr, ts, said, m, p, n, c, i, hi, kk, a, v, x, vw, ex, Ot.shared(u, 1n+i, N.Prog.two(g), v, vw), sx, h)))

def lane(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e: U32, +l0: Nat, +q: Ss.Fix, +s: Fl.Step, +r: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +hi: Gc.Le(2n+i, 64n), +kk: Of(g, cs, u, w, id0, i0, x0, e, l0), +a: Ot.Many(g, cs, u, m, p, n, c), h: Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c, i)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, w, p, n, c, i):
  match h:
    case Tuple{+v, Tuple{Tuple{+y, st}, h}}:
      seen(g, cs, u, w, id0, i0, x0, e, l0, q, s, r, wd, o, ho, hw, hr, ts, said, m, p, n, c, i, K.le.lt(1n+i, 64n, hi), kk, a, v, y, st, h, Ot.new.view(i, g, 0n, Rs(id0, i0, x0), Nil{}, Nil{}, cs, cs, u, w, [id0], {==}, hi, pre(g, cs, u, w, id0, i0, x0, e, l0, kk), v, y))

# LEMMA: the lanes from 1 to k
def lanes(k: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e: U32, +l0: Nat, +q: Ss.Fix, +s: Fl.Step, +r: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +hk: Gc.Le(1n+k, 64n), +kk: Of(g, cs, u, w, id0, i0, x0, e, l0), +a: Ot.Many(g, cs, u, m, p, n, c), h: N.Lanes.now(k, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c)) -> N.Lanes.now(k, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, w, p, n, c):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++i +hk Tuple{b, more}:
      (lane(g, cs, u, w, id0, i0, x0, e, l0, q, s, r, wd, o, ho, hw, hr, ts, said, m, p, n, c, i, hk, kk, a, b), lanes(i, g, cs, u, w, id0, i0, x0, e, l0, q, s, r, wd, o, ho, hw, hr, ts, said, m, p, n, c, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), kk, a, more))

# LEMMA: what the first lane owes
def first(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id0: Nat, +i0: U32, +x0: U32, +e: U32, +l0: Nat, +q: Ss.Fix, +s: Fl.Step, +r: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ts: Re.Tasks(), +said: Re.Nats(), +same: Sc.Buffer.same(w, u, 0), +kn: S.Link.is(u, N.Prog.two(g), G.At.epoch(), e), +kk: Of(g, cs, u, w, id0, i0, x0, e, l0), h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said)) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), w, w, N.Cells.notes(cs), ts, said):
  echo(g, cs, u, w, id0, i0, x0, e, l0, q, s, r, wd, o, ho, hw, hr, ts, said, u, w, 0n, {==}, Lr2.root(u, N.Prog.two(g), 47n, e, kn), +z => a => Lr2.root(u, N.Prog.two(g), 104n, z, a), same, kk, h)
