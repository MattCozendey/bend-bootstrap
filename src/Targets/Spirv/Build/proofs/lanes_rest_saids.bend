# The values that are there, after a turn
# =======================================
#
# Saids.law of ./lanes_rest_records.bend. Each half of a value is said, or a lane waits to say it (./lanes_rest_echo.bend), and what is shown of it stays (./lanes_rest_shown.bend): the turn writes no word of the value, as
# Values forbids the halves 4 and 5.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/boot.bend as Bo
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as Ho
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_apart.bend as Ap
import ./lanes_marked.bend as Ml
import ./lanes_rest.bend as Re
import ./lanes_pieces.bend as P
import ./lanes_rest_view.bend as V
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_held.bend as He
import ./lanes_rest_shown.bend as Sh
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_half.bend as H
import ./lanes_rest_flags.bend as F
import ./lanes_rest_echo.bend as E

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The memory has at most 2^30 words
# ---------------------------------

def far.le(+id: Nat, +h: Nat, +n: Nat, +k: Nat, +a: Gc.Le(Nat.add(6n, id), h), +b: Gc.Le(Nat.double(h), n), +c: Gc.Le(n, 1n+k)) -> Gc.Le(Nat.double(Nat.add(2n, id)), k):
  +e = {K.le.trans(Nat.double(Nat.add(6n, id)), Nat.double(h), 1n+k, Ml.double.le(Nat.add(6n, id), h, a), K.le.trans(Nat.double(h), n, 1n+k, b, c)) : Gc.Le(Nat.double(Nat.add(6n, id)), 1n+k)}
  K.le.trans(Nat.double(Nat.add(2n, id)), 7n+Nat.double(Nat.add(2n, id)), k, K.le.right(7n, Nat.double(Nat.add(2n, id))), e)

def far(+id: Nat, +n: U32, +a: Gc.Le(Nat.add(6n, id), U32.to_nat(U32.shrn(n, 1n))), +c: Gc.Le(U32.to_nat(n), 1073741824n)) -> E.Far(id):
  +x = Nat.double(Nat.add(2n, id))
  +f = Bo.fits30.of.le(x, 1073741823, {==}, far.le(id, U32.to_nat(U32.shrn(n, 1n)), U32.to_nat(n), 1073741823n, a, Pl.half.le(n), c))
  Q.fits.double(Nat.double(x), Nu.n31(), Q.fits.double(x, Nu.n30(), f))

def far.of(+g: N.Prog, +cs: S.Cells, +id: Nat, +n: U32, +a: Ap.Within(List.append(&2, Gc.Spot, Se.Cells.shown(cs), List.append(&2, Gc.Spot, N.Cells.notes(cs), S.Spaces.spans(N.Cells.lanes(cs), N.Prog.layout(g)))), 0n, U32.to_nat(U32.shrn(n, 1n))),
  +h: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +c: Gc.Le(U32.to_nat(n), 1073741824n)) -> E.Far(id):
  +sp = S.Spaces.spans(N.Cells.lanes(cs), N.Prog.layout(g))
  far(id, n, H.within.at(List.append(&2, Gc.Spot, Se.Cells.shown(cs), List.append(&2, Gc.Spot, N.Cells.notes(cs), sp)), id, U32.to_nat(U32.shrn(n, 1n)), a, H.has.right(Se.Cells.shown(cs), List.append(&2, Gc.Spot, N.Cells.notes(cs), sp), id, 6n, H.has.left(N.Cells.notes(cs), sp, id, 6n, h))), c)

# all the spots are in a memory that is small enough
def Small(+g: N.Prog, +cs: S.Cells) -> Data:
  Hp.Ex(U32, n => Gc.And(Ap.Within(List.append(&2, Gc.Spot, Se.Cells.shown(cs), List.append(&2, Gc.Spot, N.Cells.notes(cs), S.Spaces.spans(N.Cells.lanes(cs), N.Prog.layout(g)))), 0n, U32.to_nat(U32.shrn(n, 1n))), Gc.Le(U32.to_nat(n), 1073741824n)))

def small(+g: N.Prog, cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ew: {W.Size(u, 1) == W.Size(w, 1) : Mu()}, r: N.Cells.real(N.Prog.layout(g), u, cs), m: Re.Memory.fits(w)) -> Small(g, cs):
  match cs r m:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{+n, Tuple{+e, a}}} Tuple{+k, Tuple{+f, c}}:
      +nk = {K.some.inj(U32, n, k, Equal.trans(Mu(), Some{n}, W.Size(u, 1), Some{k}, Equal.sym(Mu(), W.Size(u, 1), Some{n}, e), Equal.trans(Mu(), W.Size(u, 1), W.Size(w, 1), Some{k}, ew, f))) : {n == k : U32}}
      (n, (a, (%Equal.sym(U32, n, k, nk) : Gc.Le(U32.to_nat(_), 1073741824n); c)))

# The two halves
# --------------

def Two(x: U32) -> Data:
  {x == 2 : U32}

def goods.right(+ids: Re.Nats(), +k: Nat, +j: U32, +x: U32, v: Gc.Alt(No(S.Nats.has(ids, k)), Gc.And(Gc.And(No(U32.is_eq(j, 4)), No(U32.is_eq(j, 5))), Gc.Alt(Gc.And(No(U32.is_eq(j, 2)), No(U32.is_eq(j, 3))), {x == 2 : U32})))) -> F.Right(ids, 2, 3, k, j, z => Two(z), x):
  match v:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{_, b}}:
      Inr{b}

def goods(rs: Re.Recs(), +ids: Re.Nats(), +id: Nat, +i: U32, +h: S.Yes(S.Nats.has(ids, id)), +p: F.Either.half(2, 3, i), v: Rr.Values(rs, ids)) -> H.Goods(rs, id, i, x => Two(x)):
  match rs v:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+k, +j, +x}, +rest} Tuple{a, v}:
      (F.one(ids, 2, 3, id, i, k, j, z => Two(z), x, h, p, goods.right(ids, k, j, x, a)), goods(rest, ids, id, i, h, p, v))

def comes.on(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +o: Nat, +id: Nat, +i: U32, h: H.Half(u, w, id, i, x => Two(x)), c: N.Word.comes(u, two, e, o, id, i, 2), k: N.Echo.waits(u, two, e, o, id, i, 2) -> N.Echo.waits(w, two, e, o, id, i, 2)) -> N.Word.comes(w, two, e, o, id, i, 2):
  match h c:
    case Inl{+e1} Inl{+a}:
      Inl{Equal.trans(Mu(), Me.Read(w, 1, U32.add(Ls.At(id), i)), Me.Read(u, 1, U32.add(Ls.At(id), i)), Some{2}, e1, a)}
    case Inl{_} Inr{a}:
      Inr{k(a)}
    case Inr{Tuple{+x, Tuple{a, b}}} _:
      Inl{(%b : S.Note.is(w, id, i, _); a)}

# The word of the value
# ---------------------

def spot.at(ps: Re.Spots(), +id: Nat, h: Hp.Spots.apart(ps, id, 6n)) -> Hp.Spots.apart(ps, Nat.add(2n, id), 1n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +k}, +rest} Tuple{a, r}:
      (Cl.far.swap(b, k, Nat.add(2n, id), 1n, Pl.one.of(b, k, id, 2n, {==}, Cl.far.swap(id, 6n, b, k, a))), spot.at(rest, id, r))

def half.of(+x: U32) -> {U32.to_nat(U32.shrn(x, 1n)) == Q.half(U32.to_nat(x)) : Nat}:
  +n = U32.to_nat(x)
  +f = Na.to.fits(x)
  %Na.from.to(x) : {U32.to_nat(U32.shrn(_, 1n)) == Q.half(n) : Nat}
  %Equal.sym(U32, U32.shrn(U32.from_nat(n), 1n), U32.from_nat(Q.half(n)), Uu.shr.half(n, f)) : {U32.to_nat(_) == Q.half(n) : Nat}
  Uu.to.from(Q.half(n), Q.half.fits(n, Nu.n31(), f))

def not.two(n: Nat, a: No(Nat.is_eq(n, 4n)), b: No(Nat.is_eq(n, 5n))) -> No(Nat.is_eq(Q.half(n), 2n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      K.ft(No(True{}), a)
    case 5n:
      K.ft(No(True{}), b)
    case 6n+_:
      {==}

def nat.of(q: Bool, +j: U32, +k: U32, +e: {Nat.is_eq(U32.to_nat(j), U32.to_nat(k)) == q : Bool}, n: No(U32.is_eq(j, k))) -> No(q):
  match q:
    case False{}:
      {==}
    case True{}:
      Empty.absurd(No(True{}), H.u32.self(j, k, H.u32.same(j, k, K.eq.nat(U32.to_nat(j), U32.to_nat(k), e)), n))

def beside(+id: Nat, +h: Nat, a: Gc.Alt(Gc.Le(1n+h, 2n), Gc.Le(3n, h))) -> Pl.Far(Nat.add(2n, id), 1n, Nat.add(h, id), 1n):
  match a:
    case Inl{+l}:
      Inr{Li.le([id, h], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, (l, Unit{}), {==})}
    case Inr{+l}:
      Inl{Li.le([id, h], [Li.Two{Li.E.k{3n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, (l, Unit{}), {==})}

def away.same(+id: Nat, +j: U32, a: No(U32.is_eq(j, 4)), b: No(U32.is_eq(j, 5))) -> Pl.Far(Nat.add(2n, id), 1n, Nat.add(U32.to_nat(U32.shrn(j, 1n)), id), 1n):
  +n = U32.to_nat(j)
  beside(id, U32.to_nat(U32.shrn(j, 1n)), (%Equal.sym(Nat, U32.to_nat(U32.shrn(j, 1n)), Q.half(n), half.of(j)) : Gc.Alt(Gc.Le(1n+_, 2n), Gc.Le(3n, _));
    V.order(Q.half(n), 2n, not.two(n, nat.of(Nat.is_eq(n, 4n), j, 4, {==}, a), nat.of(Nat.is_eq(n, 5n), j, 5, {==}, b)))))

def away.one(q: Bool, +cs: S.Cells, +ids: Re.Nats(), +id: Nat, +k: Nat, +j: U32, -G: Data, +e: {Nat.is_eq(id, k) == q : Bool}, +h: S.Yes(S.Nats.has(ids, id)), +hj: Gc.Le(1n+U32.to_nat(j), 12n), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +hi: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +hk: Gc.Spots.has(N.Cells.notes(cs), k, 6n),
  v: Gc.Alt(No(S.Nats.has(ids, k)), Gc.And(Gc.And(No(U32.is_eq(j, 4)), No(U32.is_eq(j, 5))), G))) -> Pl.Far(Nat.add(2n, id), 1n, Nat.add(U32.to_nat(U32.shrn(j, 1n)), k), 1n):
  match q v:
    case False{} _:
      Pl.one.of(Nat.add(2n, id), 1n, k, U32.to_nat(U32.shrn(j, 1n)), Pl.half.six(j, hj), Cl.far.swap(k, 6n, Nat.add(2n, id), 1n, Pl.one.of(k, 6n, id, 2n, {==}, Cl.far.swap(id, 6n, k, 6n, Cl.has.other(N.Cells.notes(cs), id, 6n, k, 6n, e, are, hi, hk)))))
    case True{} Inl{n}:
      K.ft(Pl.Far(Nat.add(2n, id), 1n, Nat.add(U32.to_nat(U32.shrn(j, 1n)), k), 1n), F.ne(True{}, ids, id, k, e, h, n))
    case True{} Inr{Tuple{Tuple{a, b}, _}}:
      %K.eq.nat(id, k, e) : Pl.Far(Nat.add(2n, id), 1n, Nat.add(U32.to_nat(U32.shrn(j, 1n)), _), 1n)
      away.same(id, j, a, b)

def away(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +id: Nat, +h: S.Yes(S.Nats.has(ids, id)), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +hi: Gc.Spots.has(N.Cells.notes(cs), id, 6n), v: Rr.Values(rs, ids), r: Re.Recs.now(rs, cs, u, w)) -> Hp.Spots.apart(Re.Rec.spots(rs), Nat.add(2n, id), 1n):
  match rs v r:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+k, +j, +x}, +rest} Tuple{a, v} Tuple{Tuple{hk, hj}, Tuple{_, r}}:
      (away.one(Nat.is_eq(id, k), cs, ids, id, k, j, Gc.Alt(Gc.And(No(U32.is_eq(j, 2)), No(U32.is_eq(j, 3))), {x == 2 : U32}), {==}, h, hj, are, hi, hk, a), away(rest, cs, u, w, ids, id, h, are, hi, v, r))

def Head(xs: List<&2, Nt.Wd>, d: Nt.Wd) -> Nt.Wd:
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

def word(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +m: Ho.Mem(), +n: Ho.Mem(), +id: Nat, c: H.Clear(y, l, gone, cs, id), a: Hp.Spots.apart(Re.Rec.spots(rs), Nat.add(2n, id), 1n), wr: S.Wrote(m, n, Pl.Wrote.at(y, l, N.Cells.lanes(cs), rs, gone))) ->
  {Nt.Mem.get(n, Nat.add(2n, id)) == Nt.Mem.get(m, Nat.add(2n, id)) : Nt.Wd}:
  match c:
    case Tuple{_, Tuple{b, d}}:
      +at = Nat.add(2n, id)
      Equal.cong(Ho.Mem(), Nt.Wd, xs => Head(xs, Nt.Mem.get(m, at)), Hp.Mem.words(1n, n, at), Hp.Mem.words(1n, m, at), Pl.wrote.words(m, n, Pl.Wrote.at(y, l, N.Cells.lanes(cs), rs, gone), at, 1n,
        P.apart.join(Re.Own.spans(N.Cells.lanes(cs), l, y), List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)), at, 1n, spot.at(Re.Own.spans(N.Cells.lanes(cs), l, y), id, d), P.apart.join(gone, Re.Rec.spots(rs), at, 1n, spot.at(gone, id, b), a)), wr))

# The law
# -------

# a half that is 2 or 3
def Ok(+i: U32) -> Data:
  Gc.And(Gc.Le(1n+U32.to_nat(i), 12n), Gc.And(F.Either.half(2, 3, i), E.Shift(i)))

def shown(+m: Ho.Mem(), +n: Ho.Mem(), +ps: Ho.Spots(), +qs: Ho.Spots(), +z: Gc.Tree, +a: Nat, more: Hp.Spots.more(ps, qs), e: {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}, s: Hp.Spots.same(Con{Se.Bottom(), ps}, m, n), h: S.Holds.shown(m, ps, z, a)) -> S.Holds.shown(n, qs, z, a):
  match s:
    case Tuple{low, same}:
      Sh.shown(m, n, ps, qs, z, a, same, low, more, e, h)

def comes(+g: N.Prog, +e: U32, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +o: Nat, +id: Nat, +i: U32, ok: Ok(i), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +v: Rr.Values(rs, ids),
  +over: Re.Echo.over(g, l, ls, u), +h: S.Yes(S.Nats.has(ids, id)), +hm: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), id, 6n), +f: E.Far(id), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  c: N.Word.comes(u, N.Prog.two(g), e, o, id, i, 2)) -> N.Word.comes(w, N.Prog.two(g), e, o, id, i, 2):
  match ok:
    case Tuple{+hi, Tuple{+p, sh}}:
      comes.on(u, w, N.Prog.two(g), e, o, id, i, H.half(g, l, rs, ls, gone, cs, cs2, u, w, id, i, x => Two(x), hi, rl, hm, hn, goods(rs, ids, id, i, h, p, v), st), c,
        a => E.waits(g, l, rs, ls, gone, cs, u, w, e, o, id, i, 2, f, sh, fine, room, Qu.sizes(Re.Zones(g, l, cs, rs, ls, gone), u, w, 0, k, {==}), k, over, a))

# what the step says of the cells
def Told(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), Gc.And(Sn.Parts(g, cs), Gc.And(Small(g, cs), Gc.And(Hp.Spots.more(Se.Cells.shown(cs), Se.Cells.shown(cs2)), Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2)))))

def more(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, h: Re.Cells.step(y, l, rs, gone, cs, cs2)) -> Hp.Spots.more(Se.Cells.shown(cs), Se.Cells.shown(cs2)):
  match cs cs2 h:
    case S.Cells{_, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{Tuple{Tuple{+js, Tuple{e, _}}, _}, _}}:
      (js, e)

def told.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +rl: N.Cells.real(N.Prog.layout(g), u, cs), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), k: Gc.And(Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), Sn.Parts(g, cs))) -> Told(g, l, rs, ls, gone, cs, cs2, u, w):
  match st k:
    case Tuple{_, Tuple{+kp, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, f}}}}}} Tuple{a, b}:
      (a, (b, (small(g, cs, u, w, Qu.sizes(Re.Zones(g, l, cs, rs, ls, gone), u, w, 1, kp, {==}), rl, f), (more(N.Prog.layout(g), l, rs, gone, cs, cs2, c), c))))

def far.small(+g: N.Prog, +cs: S.Cells, +id: Nat, +h: Gc.Spots.has(N.Cells.notes(cs), id, 6n), s: Small(g, cs)) -> E.Far(id):
  match s:
    case Tuple{+n, Tuple{a, c}}:
      far.of(g, cs, id, n, a, h, c)

def value.word(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +id: Nat, +h: S.Yes(S.Nats.has(ids, id)), +hm: Gc.Spots.has(N.Cells.notes(cs), id, 6n), v: Rr.Values(rs, ids),
  k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), +c: H.Clear(N.Prog.layout(g), l, gone, cs, id)) -> {Nt.Mem.get(S.Cells.mem(cs2), Nat.add(2n, id)) == Nt.Mem.get(S.Cells.mem(cs), Nat.add(2n, id)) : Nt.Wd}:
  match k c:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{r, Tuple{_, Tuple{_, wr}}}}}} Tuple{Tuple{+n, +are}, +d}:
      word(N.Prog.layout(g), l, rs, gone, cs, S.Cells.mem(cs), S.Cells.mem(cs2), id, ((n, are), d), away(rs, cs, u, w, ids, id, h, are, hm, v, r), wr)

def value(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +id: Nat, +z: Gc.Tree, +h: S.Yes(S.Nats.has(ids, id)), +hm: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), id, 6n), +v: Rr.Values(rs, ids),
  t: Told(g, l, rs, ls, gone, cs, cs2, u, w), a: S.Holds.shown(S.Cells.mem(cs), Se.Cells.shown(cs), z, Nat.add(2n, id))) -> S.Holds.shown(S.Cells.mem(cs2), Se.Cells.shown(cs2), z, Nat.add(2n, id)):
  match t:
    case Tuple{+k, Tuple{+p, Tuple{_, Tuple{mo, c}}}}:
      shown(S.Cells.mem(cs), S.Cells.mem(cs2), Se.Cells.shown(cs), Se.Cells.shown(cs2), z, Nat.add(2n, id), mo, value.word(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, h, hm, v, k, H.clear(N.Prog.layout(g), l, rs, gone, cs, cs2, id, hm, hn, c)),
        H.fst(Hp.Spots.same(Con{Se.Bottom(), Se.Cells.shown(cs)}, S.Cells.mem(cs), S.Cells.mem(cs2)), Se.Spots.both(Con{Se.Bottom(), Se.Cells.shown(cs)}, u, w), Sn.seen(g, l, rs, ls, gone, cs, cs2, u, w, k, p)), a)

def Id(x: S.Said) -> Nat:
  match x:
    case S.Said{id, _, _}:
      id

# N.Said.now, with the cells read from outside
def Now(+r: U32, +e: U32, +g: N.Prog, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers, x: S.Said) -> Data:
  match x:
    case S.Said{+id, _, +y}:
      Gc.And(N.Word.comes(bs, N.Prog.two(g), e, o, id, U32.add(2, r), 2), Gc.And(N.Word.comes(bs, N.Prog.two(g), e, 0n, id, U32.add(2, N.Other(r)), 2), S.Holds.shown(S.Cells.mem(cs), Se.Cells.shown(cs), Rl.Tree.of(y), Nat.add(2n, id))))

def now.to(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, cs: S.Cells, +bs: Mm.Buffers, x: S.Said, h: Now(r, e, g, o, cs, bs, x)) -> N.Said.now(N.Turn{g, q, s, r, e, wd}, o, cs, bs, x):
  match cs x:
    case S.Cells{_, _, _, _} S.Said{_, _, _}:
      h

def now.from(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, cs: S.Cells, +bs: Mm.Buffers, x: S.Said, h: N.Said.now(N.Turn{g, q, s, r, e, wd}, o, cs, bs, x)) -> Now(r, e, g, o, cs, bs, x):
  match cs x:
    case S.Cells{_, _, _, _} S.Said{_, _, _}:
      h

def said(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +o: Nat, +ok1: Ok(U32.add(2, r)), +ok2: Ok(U32.add(2, N.Other(r))), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +v: Rr.Values(rs, ids),
  +over: Re.Echo.over(g, l, ls, u), +t: Told(g, l, rs, ls, gone, cs, cs2, u, w), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +f: Small(g, cs), x: S.Said, h: S.Yes(S.Nats.has(ids, Id(x))), m: Gc.Spots.has(N.Cells.notes(cs), Id(x), 6n), n: Gc.Spots.has(N.Cells.notes(cs2), Id(x), 6n),
  a: Now(r, e, g, o, cs, u, x)) -> Now(r, e, g, o, cs2, w, x):
  match x h m n a:
    case S.Said{+id, _, +y} +h +hm +hn Tuple{a, Tuple{b, c}}:
      +fr = {far.small(g, cs, id, hm, f) : E.Far(id)}
      (comes(g, e, l, rs, ls, gone, cs, cs2, u, w, ids, o, id, U32.add(2, r), ok1, st, rl, v, over, h, hm, hn, fr, fine, room, k, a),
        (comes(g, e, l, rs, ls, gone, cs, cs2, u, w, ids, 0n, id, U32.add(2, N.Other(r)), ok2, st, rl, v, over, h, hm, hn, fr, fine, room, k, b), value(g, l, rs, ls, gone, cs, cs2, u, w, ids, id, Rl.Tree.of(y), h, hm, hn, v, t, c)))

def saids(ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +o: Nat, +ok1: Ok(U32.add(2, r)), +ok2: Ok(U32.add(2, N.Other(r))), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +v: Rr.Values(rs, ids),
  +over: Re.Echo.over(g, l, ls, u), +t: Told(g, l, rs, ls, gone, cs, cs2, u, w), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +f: Small(g, cs), b: F.Subs(S.Said.ids(ss), ids), m: Rr.Noted(S.Said.ids(ss), cs), n: Rr.Noted(S.Said.ids(ss), cs2),
  h: N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, o, cs, u)) -> N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, o, cs2, w):
  match ss b m n h:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{S.Said{+id, +of, +y}, +rest} Tuple{b0, b} Tuple{m0, m} Tuple{n0, n} Tuple{h0, h}:
      +x = {S.Said{id, of, y} : S.Said}
      (now.to(g, q, s, r, e, wd, o, cs2, w, x, said(g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, ids, o, ok1, ok2, st, rl, v, over, t, fine, room, k, f, x, b0, m0, n0, now.from(g, q, s, r, e, wd, o, cs, u, x, h0))),
        saids(rest, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, ids, o, ok1, ok2, st, rl, v, over, t, fine, room, k, f, b, m, n, h))

def all(+ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +v: Rr.Values(rs, S.Said.ids(ss)),
  +over: Re.Echo.over(g, l, ls, u), m: Rr.Noted(S.Said.ids(ss), cs), n: Rr.Noted(S.Said.ids(ss), cs2), h: N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, o, cs, u), ok1: Ok(U32.add(2, r)), ok2: Ok(U32.add(2, N.Other(r))), +t: Told(g, l, rs, ls, gone, cs, cs2, u, w)) -> N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, o, cs2, w):
  match t:
    case Tuple{Tuple{+k, Tuple{+room, Tuple{+fine, +kr}}}, Tuple{+p, Tuple{+f, +mo}}}:
      saids(ss, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, S.Said.ids(ss), o, ok1, ok2, st, rl, v, over, ((k, (room, (fine, kr))), (p, (f, mo))), fine, room, k, f, F.subs.all(S.Said.ids(ss)), m, n, h)

def split(+ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +v: Rr.Values(rs, S.Said.ids(ss)),
  +over: Re.Echo.over(g, l, ls, u), m: Rr.Noted(S.Said.ids(ss), cs), n: Rr.Noted(S.Said.ids(ss), cs2), h: N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, o, cs, u), ok: Gc.And(Ok(U32.add(2, r)), Ok(U32.add(2, N.Other(r)))), +t: Told(g, l, rs, ls, gone, cs, cs2, u, w)) -> N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, o, cs2, w):
  match ok:
    case Tuple{a, b}:
      all(ss, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, o, st, rl, v, over, m, n, h, a, b, t)

def bit.of(n: Nat, +r: U32, e: {U32.to_nat(r) == n : Nat}, l: {Nat.is_lt(n, 2n) == True{} : Bool}) -> Gc.Alt({r == 0 : U32}, {r == 1 : U32}):
  match n e l:
    case 0n e _:
      Inl{H.u32.same(r, 0, e)}
    case 1n e _:
      Inr{H.u32.same(r, 1, e)}
    case 2n++m _ l:
      K.lt.zero(Gc.Alt({r == 0 : U32}, {r == 1 : U32}), m, l)

def bit(+r: U32, h: S.Yes(U32.is_lt(r, 2))) -> Gc.Alt({r == 0 : U32}, {r == 1 : U32}):
  bit.of(U32.to_nat(r), r, {==}, Q.lt.nat(r, 2, h))

def oks(+r: U32, h: Gc.Alt({r == 0 : U32}, {r == 1 : U32})) -> Gc.And(Ok(U32.add(2, r)), Ok(U32.add(2, N.Other(r)))):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, r, 0, e) : Gc.And(Ok(U32.add(2, _)), Ok(U32.add(2, N.Other(_))))
      (({==}, (Inl{{==}}, (7n, ({==}, {==})))), ({==}, (Inr{{==}}, (11n, ({==}, {==})))))
    case Inr{+e}:
      %Equal.sym(U32, r, 1, e) : Gc.And(Ok(U32.add(2, _)), Ok(U32.add(2, N.Other(_))))
      (({==}, (Inr{{==}}, (11n, ({==}, {==})))), ({==}, (Inl{{==}}, (7n, ({==}, {==})))))

# LAW: the values that are there
def saids.law() -> Rr.Saids.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +ss => +o => ho => hr => +rl => m => n => +v => +over => h =>
    split(ss, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, o, st, rl, v, over, m, n, h, oks(r, bit(r, hr)), told.of(g, l, rs, ls, gone, cs, cs2, u, w, rl, st, He.known(g, l, rs, ls, gone, cs, cs2, u, w, st, rl)))
