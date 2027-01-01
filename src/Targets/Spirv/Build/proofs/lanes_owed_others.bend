import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_records.bend as Rr
import ./lanes_echo_half.bend as Eh
import ./lanes_rest_slots.bend as So
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_lines.bend as Ln
import ./lanes_fresh_code.bend as Fc
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_rest_others.bend as Ot
import ./lanes_sole.bend as Ol
import ./lanes_sole_words.bend as Os
import ./lanes_sole_start.bend as Oz
import ./lanes_sole_rest.bend as Lr2
import ./lanes_rest_saids.bend as Sd
import ./lanes_owed_rival.bend as Ri

# The first lane says what it owes: what each other lane has stays
# ================================================================
#
# As ./lanes_rest_others.bend, for a turn of the first lane before which the lanes still have all of theirs. No other lane owes a half of the record (So.Sole).

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# the same turn is one of another lane too
def Two(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Nat, k => Gc.And(No(Nat.is_eq(l, k)), Ot.Buf(g, k, rs, ls, gone, cs, cs2, u, w)))

# the lane l owes the half oi of the record oi, which says ox, as the other half does
def Owing(+rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +u: Mm.Buffers, +two: Nat, +e: U32, +l: Nat) -> Data:
  Gc.And(Gc.And(Rr.Works(rs, [oi]), Gc.Le(1n+l, 64n)), Gc.And(Gc.And(Ol.Sole(u, two, e), Gc.And(S.Yes(Ol.Owes(u, two, e, l)), {Ol.Record(u, two, l) == oi : Nat})), Gc.And(Gc.And(Eh.Two(ow), S.Note.is(u, oi, U32.sub(5, ow), ox)), No(U32.is_eq(ox, 0)))))

def works(+rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +u: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, h: Owing(rs, oi, ow, ox, u, two, e, l)) -> Rr.Works(rs, [oi]):
  match h:
    case Tuple{Tuple{a, _}, _}:
      a

# a record whose halves 2 and 3 are 0 is another one
def other.if(b: Bool, +oi: Nat, +ow: U32, +ox: U32, +u: Mm.Buffers, +id: Nat, +q: {Nat.is_eq(id, oi) == b : Bool}, +nz: No(U32.is_eq(ox, 0)), a: S.Note.is(u, id, 2, 0), c: S.Note.is(u, id, 3, 0), t: Eh.Two(ow), h: S.Note.is(u, oi, U32.sub(5, ow), ox)) -> No(Bool.or(b, False{})):
  match b t:
    case False{} _:
      {==}
    case True{} Inl{+e}:
      +z = {K.some.inj(U32, 0, ox, Equal.trans(Mu(), Some{0}, Me.Read(u, 1, U32.add(Ls.At(oi), 3)), Some{ox}, Equal.sym(Mu(), Me.Read(u, 1, U32.add(Ls.At(oi), 3)), Some{0}, (%K.eq.nat(id, oi, q) : S.Note.is(u, _, 3, 0); c)), (%e : S.Note.is(u, oi, U32.sub(5, _), ox); h))) : {0 == ox : U32}}
      K.ft(No(True{}), (%Equal.sym(U32, 0, ox, z) : No(U32.is_eq(_, 0)); nz))
    case True{} Inr{+e}:
      +z = {K.some.inj(U32, 0, ox, Equal.trans(Mu(), Some{0}, Me.Read(u, 1, U32.add(Ls.At(oi), 2)), Some{ox}, Equal.sym(Mu(), Me.Read(u, 1, U32.add(Ls.At(oi), 2)), Some{0}, (%K.eq.nat(id, oi, q) : S.Note.is(u, _, 2, 0); a)), (%e : S.Note.is(u, oi, U32.sub(5, _), ox); h))) : {0 == ox : U32}}
      K.ft(No(True{}), (%Equal.sym(U32, 0, ox, z) : No(U32.is_eq(_, 0)); nz))

def other(+rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +u: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +id: Nat, h: Owing(rs, oi, ow, ox, u, two, e, l), a: S.Note.is(u, id, 2, 0), c: S.Note.is(u, id, 3, 0)) -> No(S.Nats.has([oi], id)):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{t, n}, +z}}}:
      other.if(Nat.is_eq(id, oi), oi, ow, ox, u, id, {==}, z, a, c, t, n)

def far(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +id: Nat, +n: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) -> Os.Far(id):
  Sd.far.small(g, cs, id, n, Lr2.small(g, l, rs, ls, gone, cs, cs2, u, w, rl, st))

def ne.of(+y: U32, h: No(U32.is_eq(y, 0))) -> S.Yes(U32.is_ne(y, 0)):
  %Equal.sym(Bool, U32.is_eq(y, 0), False{}, h) : S.Yes(Bool.not(_))
  {==}

def owes.of(+bs: Mm.Buffers, +two: Nat, +e: U32, +m: Nat, +y: U32, a: Bt.Slot.is(bs, two, m, 47n, e), b: Bt.Slot.is(bs, two, m, 104n, y), n: No(U32.is_eq(y, 0))) -> S.Yes(Ol.Owes(bs, two, e, m)):
  %Equal.sym(U32, Ol.Link(bs, two, m, G.At.epoch()), e, Os.link(bs, two, m, G.At.epoch(), e, a)) : S.Yes(Bool.and(U32.is_eq(_, e), U32.is_ne(Ol.Link(bs, two, m, G.At.echo()), 0)))
  %Equal.sym(U32, Ol.Link(bs, two, m, G.At.echo()), y, Os.link(bs, two, m, G.At.echo(), y, b)) : S.Yes(Bool.and(U32.is_eq(e, e), U32.is_ne(_, 0)))
  K.and.i(U32.is_eq(e, e), U32.is_ne(y, 0), Q.eq.same(e), ne.of(y, n))

def not.in(+oi: Nat, +id: Nat, h: No(Nat.is_eq(id, oi))) -> S.Yes(Bool.not(S.Nats.has([oi], id))):
  %Equal.sym(Bool, Nat.is_eq(id, oi), False{}, h) : S.Yes(Bool.not(Bool.or(_, False{})))
  {==}

# the word is 0, or the record is another one than that of the lane l
def echo.zero(b: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +cs: S.Cells, +u: Mm.Buffers, +e: U32, +m: Nat, +ne: No(Nat.is_eq(m, l)), +hm: Gc.Le(1n+m, 64n), +v: Mm.Buffers, +x: Mm.Buffers, +ex: Sc.Buffer.same(x, v, 0), +vw: S.View.of(u, m, N.Prog.two(g), v), +ep: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), wk: Owing(rs, oi, ow, ox, u, N.Prog.two(g), e, l),
  +id: Nat, +i: U32, +y0: U32, +q: {U32.is_eq(Os.At(id, i), 0) == b : Bool}, +a: S.Link.is(v, N.Prog.two(g), G.At.echo(), Os.At(id, i)), c: Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), S.Note.is(u, id, U32.sub(5, i), y0)), +fr: Os.Far(id), -G: Data, z: @l0: S.Link.is(x, N.Prog.two(g), G.At.echo(), 0) -> G, go: @nr: S.Yes(Bool.not(S.Nats.has([oi], id))) -> G) -> G:
  match b wk c:
    case True{} _ _:
      z(Ln.link(v, x, N.Prog.two(g), G.At.echo(), 0, ex, (%Q.eq.of(Os.At(id, i), 0, q) : S.Link.is(v, N.Prog.two(g), G.At.echo(), _); a)))
    case False{} Tuple{Tuple{_, +hl}, Tuple{Tuple{+so, Tuple{+ol, +rc}}, _}} Tuple{t, _}:
      +two = N.Prog.two(g)
      +sl = {Oz.slot(u, m, two, v, 104n, Os.At(id, i), {==}, vw, a) : Bt.Slot.is(u, two, m, 104n, Os.At(id, i))}
      +om = {owes.of(u, two, e, m, Os.At(id, i), Oz.slot(u, m, two, v, 47n, e, {==}, vw, ep), sl, q) : S.Yes(Ol.Owes(u, two, e, m))}
      go(not.in(oi, id, (%Os.record(u, two, m, id, i, fr, t, sl) : No(Nat.is_eq(_, oi)); (%rc : No(Nat.is_eq(Ol.Record(u, two, m), _)); Ri.rival(64n, l, m, u, two, e, hl, hm, ne, ol, om, so)))))

# a slot of any lane
def slot(b: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +p: Nat, +x: U32, +q: {Nat.is_eq(m, l) == b : Bool}, +hm: Gc.Le(1n+m, 64n), +hp: Gc.Le(1n+p, 128n), t: Two(g, l, rs, ls, gone, cs, cs2, u, w), k: Ot.Buf(g, l, rs, ls, gone, cs, cs2, u, w), s: Bt.Slot.is(u, N.Prog.two(g), m, p, x)) -> Bt.Slot.is(w, N.Prog.two(g), m, p, x):
  match b t k:
    case False{} _ Tuple{+kp, Tuple{+rm, Tuple{+fi, _}}}:
      So.slot(g, l, rs, ls, gone, cs, u, w, m, p, x, fi, rm, hm, hp, Inr{q}, kp, s)
    case True{} Tuple{+j, Tuple{+n, Tuple{+kp, Tuple{+rm, Tuple{+fi, _}}}}} _:
      So.slot(g, j, rs, ls, gone, cs, u, w, m, p, x, fi, rm, hm, hp, Inr{(%Equal.sym(Nat, m, l, K.eq.nat(m, l, q)) : No(Nat.is_eq(_, j)); n)}, kp, s)

def taken(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +id: Nat, k: Ot.Buf(g, l, rs, ls, gone, cs, cs2, u, w), h: N.Taken(N.Turn{g, q, s, r, e, wd}, o, u, id)) -> N.Taken(N.Turn{g, q, s, r, e, wd}, o, w, id):
  match k h:
    case Tuple{+kp, Tuple{+rm, Tuple{+fi, +mb}}} Tuple{+xs, Tuple{+i, Tuple{+j, Tuple{+k, Tuple{Tuple{+hj, +hj1}, Tuple{sh, Tuple{Tuple{+len, wi}, Tuple{+tk, sl}}}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      (xs, (i, (j, (k, ((hj, hj1), (So.shown(xs, 0n, g, l, rs, ls, gone, cs, u, w, b, e, fi, rm, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Gc.Le(_, 64n); K.le.trans(List.length(&2, U32, xs), wd, 64n, len, hw)), kp, sh), (Ln.wide(xs, g, l, rs, ls, gone, cs, u, w, N.Other(r), wd, Ln.other(r, hr), (rm, (kp, (mb, fi))), (len, wi)), (tk,
        slot(Nat.is_eq(j, l), g, l, rs, ls, gone, cs, cs2, u, w, j, Bt.Place(b, 1n+k), S.Bytes(id), {==}, K.le.trans(1n+j, wd, 64n, hj1, hw), Ot.takes.offer(xs, i, j, k, b, tk), ho, (kp, (rm, (fi, mb))), sl)))))))))

def last(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +id: Nat, +k: Ot.Buf(g, l, rs, ls, gone, cs, cs2, u, w), +ts: Re.Tasks(), -A: Data, -B: Data, h: Gc.Alt(Gc.And(A, Gc.Alt(Ot.Open(ts, id), N.Taken(N.Turn{g, q, s, r, e, wd}, o, u, id))), B)) -> Gc.Alt(Gc.And(A, Gc.Alt(Ot.Open(ts, id), N.Taken(N.Turn{g, q, s, r, e, wd}, o, w, id))), B):
  match h:
    case Inl{Tuple{a, Inl{b}}}:
      Inl{(a, Inl{b})}
    case Inl{Tuple{a, Inr{b}}}:
      Inl{(a, Inr{taken(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, id, k, b)})}
    case Inr{b}:
      Inr{b}

def echo.on(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +k: Ot.Pre(g, l, rs, ls, gone, cs, cs2, u, w, [oi]), +ts: Re.Tasks(), +said: Re.Nats(), +v: Mm.Buffers, +x: Mm.Buffers, +ex: Sc.Buffer.same(x, v, 0), +m: Nat, +ne: No(Nat.is_eq(m, l)), +hm: Gc.Le(1n+m, 64n), +vw: S.View.of(u, m, N.Prog.two(g), v), +ep: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +wk: Owing(rs, oi, ow, ox, u, N.Prog.two(g), e, l), +id: Nat, +i: U32, +y: U32, +a: S.Link.is(v, N.Prog.two(g), G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n))), +b: S.Link.is(v, N.Prog.two(g), U32.inc(G.At.echo()), y), +c: Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), S.Note.is(u, id, U32.sub(5, i), y)), +n: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), +d: S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))),
  +z: Gc.Alt(Gc.And(Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.Alt(S.Yes(Bool.not(S.Nats.has(N.Tasks.open(ts), id))), N.Taken(N.Turn{g, q, s, r, e, wd}, o, u, id))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id)))))), +nr: S.Yes(Bool.not(S.Nats.has([oi], id)))) ->
  N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, N.Cells.notes(cs2), ts, said):
  Inr{(id, (i, (y, (Ln.link(v, x, N.Prog.two(g), G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n)), ex, a), (Ln.link(v, x, N.Prog.two(g), U32.inc(G.At.echo()), y, ex, b), (Eh.stay(g, l, rs, ls, gone, cs, cs2, u, w, [oi], id, i, y, st, rl, works(rs, oi, ow, ox, u, N.Prog.two(g), e, l, wk), n, Ot.record(g, l, rs, ls, gone, cs, cs2, u, w, [oi], id, n, k), nr, c), (Ot.record(g, l, rs, ls, gone, cs, cs2, u, w, [oi], id, n, k), (d,
        last(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, id, Ot.buf(g, l, rs, ls, gone, cs, cs2, u, w, [oi], k), ts, Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))), z)))))))))}

def echo(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +k: Ot.Pre(g, l, rs, ls, gone, cs, cs2, u, w, [oi]), +ts: Re.Tasks(), +said: Re.Nats(), +v: Mm.Buffers, +x: Mm.Buffers, +ex: Sc.Buffer.same(x, v, 0), +m: Nat, +ne: No(Nat.is_eq(m, l)), +hm: Gc.Le(1n+m, 64n), +vw: S.View.of(u, m, N.Prog.two(g), v), +ep: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +wk: Owing(rs, oi, ow, ox, u, N.Prog.two(g), e, l), h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), v, u, N.Cells.notes(cs), ts, said)) ->
  N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, N.Cells.notes(cs2), ts, said):
  match h:
    case Inl{a}:
      Inl{Ln.link(v, x, N.Prog.two(g), G.At.echo(), 0, ex, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+n, Tuple{+d, +z}}}}}}}}}:
      echo.zero(U32.is_eq(Os.At(id, i), 0), g, l, rs, oi, ow, ox, cs, u, e, m, ne, hm, v, x, ex, vw, ep, wk, id, i, y, {==}, a, c, far(g, l, rs, ls, gone, cs, cs2, u, w, st, rl, id, n), N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, N.Cells.notes(cs2), ts, said), l0 => Inl{l0},
        nr => echo.on(g, l, rs, oi, ow, ox, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, k, ts, said, v, x, ex, m, ne, hm, vw, ep, st, rl, wk, id, i, y, a, b, c, n, d, z, nr))

def leaves(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +e: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +es: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +wk: Owing(rs, oi, ow, ox, u, two, e, l), +k: Ot.Pre(g, l, rs, ls, gone, cs, cs2, u, w, [oi]), h: N.Lane.gone(two, v, u, N.Cells.notes(cs), owns, wants, said)) -> N.Lane.gone(two, x, w, N.Cells.notes(cs2), owns, wants, said):
  match h:
    case Tuple{a, Tuple{z, Tuple{+id, Tuple{+n, Tuple{hn, Tuple{b, Tuple{c, Tuple{+q, Tuple{+w1, Tuple{+s1, Tuple{Tuple{+h2, +h3}, Tuple{+o1, Tuple{Tuple{h6, h7}, Tuple{Tuple{y1, y2}, en}}}}}}}}}}}}}}:
      +no = {other(rs, oi, ow, ox, u, two, e, l, id, wk, h2, h3) : No(S.Nats.has([oi], id))}
      (Ln.link(v, x, two, 17, 4, es, a), (Ln.none(v, x, two, es, z), (id, (n, (hn, (Ln.link(v, x, two, 20, Gr.U(1n+n), es, b), (Ln.link(v, x, two, Gr.U(Nat.add(64n, Nat.double(n))), S.Bytes(id), es, c), (Ot.record(g, l, rs, ls, gone, cs, cs2, u, w, [oi], id, q, k), (w1, (s1,
        ((Ot.half(g, l, rs, ls, gone, cs, cs2, u, w, [oi], id, 2n, 0, {==}, no, q, k, h2), Ot.half(g, l, rs, ls, gone, cs, cs2, u, w, [oi], id, 3n, 0, {==}, no, q, k, h3)), (o1, ((Ot.flag(g, l, rs, ls, gone, cs, cs2, u, w, [oi], id, 6n, {==}, no, q, k, h6), Ot.flag(g, l, rs, ls, gone, cs, cs2, u, w, [oi], id, 7n, {==}, no, q, k, h7)),
          ((Ln.link(v, x, two, 44, Gr.U(1n+n), es, y1), Ln.link(v, x, two, Gr.U(Nat.add(65n, Nat.double(n))), 5, es, y2)), Ot.noted(1n+n, 0n, g, l, rs, ls, gone, cs, cs2, u, w, [oi], two, v, x, es, k, en)))))))))))))))

def free(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +e: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +es: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +wk: Owing(rs, oi, ow, ox, u, two, e, l), +k: Ot.Pre(g, l, rs, ls, gone, cs, cs2, u, w, [oi]), h: N.Lane.free(two, v, u, N.Cells.notes(cs), owns, wants, said)) -> N.Lane.free(two, x, w, N.Cells.notes(cs2), owns, wants, said):
  match h:
    case Inl{Tuple{a, Tuple{b, c}}}:
      Inl{(Ln.link(v, x, two, 17, 0, es, a), (Ln.link(v, x, two, 44, 0, es, b), Ln.link(v, x, two, 45, 0, es, c)))}
    case Inr{a}:
      Inr{leaves(g, l, rs, oi, ow, ox, e, ls, gone, cs, cs2, u, w, two, v, x, es, owns, wants, said, wk, k, a)}

def free.if(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +e: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +es: Sc.Buffer.same(x, v, 0), +owns: Re.Nats(), +wants: Re.Nats(), +said: Re.Nats(), +wk: Owing(rs, oi, ow, ox, u, two, e, l), +k: Ot.Pre(g, l, rs, ls, gone, cs, cs2, u, w, [oi]), +b: Bool, h: Gc.Alt(S.Yes(b), N.Lane.free(two, v, u, N.Cells.notes(cs), owns, wants, said))) -> Gc.Alt(S.Yes(b), N.Lane.free(two, x, w, N.Cells.notes(cs2), owns, wants, said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{free(g, l, rs, oi, ow, ox, e, ls, gone, cs, cs2, u, w, two, v, x, es, owns, wants, said, wk, k, a)}

def Of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +e: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32) -> Data:
  Gc.And(Ot.Pre(g, l, rs, ls, gone, cs, cs2, u, w, [oi]), Gc.And(Ot.Many(g, cs, u, m, p, n, c), Gc.And(Two(g, l, rs, ls, gone, cs, cs2, u, w), Gc.And(Gc.Le(wd, 64n), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Owing(rs, oi, ow, ox, u, N.Prog.two(g), e, l))))))))

def see(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +ne: Ot.No(Nat.is_eq(1n+i, l)), of: Of(g, l, rs, oi, ow, ox, e, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), +v: Mm.Buffers, +x: Mm.Buffers, +ex: Sc.Buffer.same(x, v, 0), +hi: Gc.Le(2n+i, 64n), +vw: S.View.of(u, 1n+i, N.Prog.two(g), v), +sv: Sc.Shared.same(v, u), +sx: Sc.Shared.same(x, w), h: Ot.See(v, g, q, s, r, e, wd, o, ts, said, cs, u, p, n, c, i)) ->
  Ot.See(x, g, q, s, r, e, wd, o, ts, said, cs2, w, p, n, c, i):
  match of h:
    case Tuple{+pr, Tuple{+a, _}} Inl{Tuple{Tuple{+y, Tuple{b, d}}, Tuple{f, z}}}:
      Inl{((y, (Ln.link(v, x, N.Prog.two(g), G.At.epoch(), y, ex, b), d)), (Ot.made(v, x, ex, N.Prog.two(g), e, f), Bo.free.out(cs2, i, p, n, c, Ot.room(g, l, rs, ls, gone, cs, cs2, u, w, [oi], i, ne, m, p, n, c, pr, a, Bo.free.in(cs, i, p, n, c, z)))))}
    case Tuple{+pr, Tuple{+a, Tuple{+ho, Tuple{+hw, Tuple{+hr, Tuple{+st, Tuple{+rl, +wk}}}}}}} Inr{Tuple{+b, Tuple{d, Tuple{f, Tuple{y, z}}}}}:
      +busy = S.Nats.has(S.Tasks.lanes(ts), 1n+i)
      Inr{(Ln.link(v, x, N.Prog.two(g), G.At.epoch(), e, ex, b), (Ot.full(v, x, ex, N.Prog.two(g), d), (echo(g, l, rs, oi, ow, ox, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, pr, ts, said, v, x, ex, 1n+i, ne, hi, vw, b, st, rl, wk, f), (free.if(g, l, rs, oi, ow, ox, e, ls, gone, cs, cs2, u, w, N.Prog.two(g), v, x, ex, S.Tasks.owns(ts), S.Tasks.wants(ts), said, wk, pr, busy, y),
        Ot.now.out(cs2, g, e, i, w, x, p, n, c, busy, Ot.piece(g, l, rs, ls, gone, cs, cs2, u, w, [oi], i, ne, m, p, n, c, pr, a, e, v, x, ex, sv, sx, busy, Ot.now.in(cs, g, e, i, u, v, p, n, c, busy, z)))))))}

def seen(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +ne: Ot.No(Nat.is_eq(1n+i, l)), of: Of(g, l, rs, oi, ow, ox, e, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), +v: Mm.Buffers, +sv: Sc.Shared.same(v, u), +hi: Gc.Le(2n+i, 64n), +vw: S.View.of(u, 1n+i, N.Prog.two(g), v), st: Gc.And(N.Status.right(v), Fc.Helper(N.Prog.nums(g), v)), h: Ot.See(v, g, q, s, r, e, wd, o, ts, said, cs, u, p, n, c, i),
  y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, 1n+i, N.Prog.two(g), x)))) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c, i):
  match st y:
    case Tuple{sr, bl} Tuple{+x, Tuple{Tuple{+ex, +sx}, y}}:
      (x, ((y, (Ot.status(v, x, ex, sr), Ot.helper(v, x, ex, N.Prog.nums(g), bl))), see(g, l, rs, oi, ow, ox, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, ne, of, v, x, ex, hi, vw, sv, sx, h)))

def lane.if(b: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +eq: {Nat.is_eq(1n+i, l) == b : Bool}, +hi: Gc.Le(2n+i, 64n), of: Of(g, l, rs, oi, ow, ox, e, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c), h: Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c, i)) ->
  Gc.Alt({1n+i == l : Nat}, Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c, i)):
  match b of h:
    case True{} _ _:
      Inl{K.eq.nat(1n+i, l, eq)}
    case False{} Tuple{+pr, +more} Tuple{+v, Tuple{Tuple{+y, st}, h}}:
      Inr{seen(g, l, rs, oi, ow, ox, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, eq, (pr, more), v, Ot.shared(u, 1n+i, N.Prog.two(g), v, y), hi, y, st, h, Ot.new.view(i, g, l, rs, ls, gone, cs, cs2, u, w, [oi], eq, hi, pr, v, y))}

def lane.or(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +i: Nat, +hi: Gc.Le(2n+i, 64n), of: Of(g, l, rs, oi, ow, ox, e, ls, gone, cs, cs2, u, w, r, wd, o, ts, said, m, p, n, c),
  h: Gc.Alt({1n+i == l : Nat}, Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c, i))) -> Gc.Alt({1n+i == l : Nat}, Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c, i)):
  match h:
    case Inl{e1}:
      Inl{e1}
    case Inr{a}:
      lane.if(Nat.is_eq(1n+i, l), g, l, rs, oi, ow, ox, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, {==}, hi, of, a)

def all(k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +oi: Nat, +ow: U32, +ox: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +m: U32, +p: U32, +n: U32, +c: U32, +hk: Gc.Le(1n+k, 64n), +pr: Ot.Pre(g, l, rs, ls, gone, cs, cs2, u, w, [oi]), +mo: Ot.Many(g, cs, u, m, p, n, c), +ho: Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Owing(rs, oi, ow, ox, u, N.Prog.two(g), e, l)))), h: Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c)) -> Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++i +hk Tuple{a, more}:
      (lane.or(g, l, rs, oi, ow, ox, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, i, hk, (pr, (mo, (ho, (hw, hr)))), a), all(i, g, l, rs, oi, ow, ox, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), pr, mo, ho, hw, hr, more))
