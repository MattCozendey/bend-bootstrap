# What stays of the state: the first lane, the proofs
# ===================================================
#
# The laws of ./lanes_rest_root.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_clean_code.bend as Cc
import ./lanes_rest.bend as Re
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_alone.bend as Al
import ./lanes_rest_room.bend as Rm
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_held.bend as He
import ./lanes_boots_act.bend as Ac
import ./lanes_used.bend as Us

# LAW: Word.law
def word() -> Ro.Word.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +i => +x => +t => h => Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, i, x, t, h)

# LAW: Root.law
def root.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), h: N.Root.now(u, N.Prog.two(g))) -> N.Root.now(w, N.Prog.two(g)):
  match h:
    case Tuple{Tuple{+x, Tuple{a, b}}, Tuple{Tuple{+c, Tuple{d, e}}, Tuple{lx, us}}}:
      ((x, (Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.asks(), x, {==}, a), b)), ((c, (Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.class(), c, {==}, d), e)), (Us.less(N.Prog.two(g), u, w, +z => z0 => Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.less(), z, {==}, z0), lx), Us.used(N.Prog.two(g), u, w, +z => z0 => Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.mode(), z, {==}, z0), +z => z0 => Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.used(), z, {==}, z0), +z => z0 => Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.away.now(), z, {==}, z0), us))))

def root() -> Ro.Root.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => h => root.of(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, h)

# The first lane, when another one has the turn
# ---------------------------------------------

def eq.flip(m: Nat, l: Nat, h: V.No(Nat.is_eq(m, l))) -> V.No(Nat.is_eq(l, m)):
  match m l h:
    case 0n 0n h:
      h
    case 0n 1n+_ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n+a 1n+b h:
      eq.flip(a, b, h)

# its word p
def Kept(+u: Mm.Buffers, +w: Mm.Buffers, +p: Nat) -> Data:
  {Me.Read(w, 0, Gr.U(p)) == Me.Read(u, 0, Gr.U(p)) : Maybe<&2, U32>}

def other(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: V.No(Nat.is_eq(l, 0n)), +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(N.Prog.two(g))), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Kept(u, w, p):
  match st:
    case Tuple{Tuple{_, room}, Tuple{keep, Tuple{_, Tuple{_, Tuple{fine, _}}}}}:
      %Gr.zero.l(Gr.U(p)) : {Me.Read(w, 0, _) == Me.Read(u, 0, _) : Maybe<&2, U32>}
      V.same.read(u, w, 0, U32.add(Gr.U(0n), Gr.U(p)), V.word(g, l, rs, ls, gone, cs, u, w, 0n, p, fine, room, {==}, eq.flip(l, 0n, o), hp, keep))

def low(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +o: V.No(Nat.is_eq(l, 0n)), +p: Nat, h: Gc.Le(1n+p, 64n)) -> Kept(u, w, p):
  other(g, l, rs, ls, gone, cs, cs2, u, w, o, p, K.le.trans(1n+p, 64n, Sl.Slice.size(N.Prog.two(g)), h, {==}), st)

def as.was(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +x: U32, e: {Me.Read(w, 0, j) == Me.Read(u, 0, j) : Maybe<&2, U32>}, h: {Me.Read(u, 0, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(w, 0, j) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, j), Me.Read(u, 0, j), Some{x}, e, h)

def adr(+u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +a: Nat, +e: {Me.Read(w, 0, Ls.At(i)) == Me.Read(u, 0, Ls.At(i)) : Maybe<&2, U32>}, +f: {Me.Read(w, 0, U32.add(Ls.At(i), 1)) == Me.Read(u, 0, U32.add(Ls.At(i), 1)) : Maybe<&2, U32>}, h: Cc.Adr(u, i, a)) -> Cc.Adr(w, i, a):
  match h:
    case Tuple{a1, a2}:
      (as.was(u, w, Ls.At(i), Cd.Low8(a), e, a1), as.was(u, w, U32.add(Ls.At(i), 1), 0, f, a2))

# LEMMA: the places of a lane without a task are as before
def idle.regs(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +o: V.No(Nat.is_eq(l, 0n)), +n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, h: Cc.Idle(n, u, start, lim, base, old, end, next)) -> Cc.Idle(n, w, start, lim, base, old, end, next):
  ((a1, (a2, (a3, (a4, a5)))), (b1, (b2, (c1, (c2, (c3, c5)))))) = h
  ((adr(u, w, 20n, start, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 40n, {==}), low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 41n, {==}), a1), (adr(u, w, 25n, lim, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 50n, {==}), low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 51n, {==}), a2), (adr(u, w, 27n, base, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 54n, {==}), low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 55n, {==}), a3), (adr(u, w, 21n, old, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 42n, {==}), low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 43n, {==}), a4), adr(u, w, 14n, end, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 28n, {==}), low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 29n, {==}), a5))))),
    (Cc.has.kept(n, next, u, w, 15n, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 30n, {==}), low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 31n, {==}), b1), (Cc.has.kept(n, Nt.Wd.num{0n}, u, w, 22n, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 44n, {==}), low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 45n, {==}), b2),
      (as.was(u, w, 17, 0, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 17n, {==}), c1), (as.was(u, w, 19, 0, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 19n, {==}), c2), (as.was(u, w, 21, 0, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 21n, {==}), c3), as.was(u, w, 25, 0, low(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 25n, {==}), c5)))))))

def idle.space(s: S.Space, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +o: V.No(Nat.is_eq(l, 0n)), +n: Lr.Nums, h: N.Space.idle(n, u, s)) -> N.Space.idle(n, w, s):
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _}:
      idle.regs(g, l, rs, ls, gone, cs, cs2, u, w, st, o, n, start, lim, base, old, end, next, h)

# Another lane keeps its memory
def of.if(b: Bool, +k: Nat, +s: S.Space, +rest: List<&2, S.Lane>, +l: Nat, +m: Nat, +ne: V.No(Nat.is_eq(m, l)), +e: {Nat.is_eq(k, l) == b : Bool}, +ih: {S.Spaces.of(P.Lanes.less(rest, l), m) == S.Spaces.of(rest, m) : Maybe<&2, S.Space>}) ->
  {S.Spaces.of(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s}, P.Lanes.less(rest, l)}), m) == Bool.pick(Maybe<&2, S.Space>, Nat.is_eq(k, m), Some{s}, S.Spaces.of(rest, m)) : Maybe<&2, S.Space>}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(k, m), False{}, (%Equal.sym(Nat, k, l, K.eq.nat(k, l, e)) : V.No(Nat.is_eq(_, m)); eq.flip(m, l, ne))) : {S.Spaces.of(rest, m) == Bool.pick(Maybe<&2, S.Space>, _, Some{s}, S.Spaces.of(rest, m)) : Maybe<&2, S.Space>}
      {==}
    case False{}:
      Equal.cong(Maybe<&2, S.Space>, Maybe<&2, S.Space>, r => Bool.pick(Maybe<&2, S.Space>, Nat.is_eq(k, m), Some{s}, r), S.Spaces.of(P.Lanes.less(rest, l), m), S.Spaces.of(rest, m), ih)

def of.less(ss: List<&2, S.Lane>, +l: Nat, +m: Nat, +ne: V.No(Nat.is_eq(m, l))) -> {S.Spaces.of(P.Lanes.less(ss, l), m) == S.Spaces.of(ss, m) : Maybe<&2, S.Space>}:
  match ss:
    case Nil{}:
      {==}
    case Con{S.Lane{+k, +s}, +rest}:
      of.if(Nat.is_eq(k, l), k, s, rest, l, m, ne, {==}, of.less(rest, l, m, ne))

def cells.less(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, h: Re.Cells.step(y, l, rs, gone, cs, cs2)) -> {P.Lanes.less(N.Cells.lanes(cs), l) == P.Lanes.less(N.Cells.lanes(cs2), l) : List<&2, S.Lane>}:
  match cs cs2:
    case S.Cells{+m, +shown, +notes, +ss} S.Cells{+m2, +shown2, +notes2, +ss2}:
      (_, ((_, e), _)) = h
      e

def step.less(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> {P.Lanes.less(N.Cells.lanes(cs), l) == P.Lanes.less(N.Cells.lanes(cs2), l) : List<&2, S.Lane>}:
  match st:
    case Tuple{_, Tuple{_, Tuple{c, _}}}:
      cells.less(N.Prog.layout(g), l, rs, gone, cs, cs2, c)

# LEMMA: each lane but l has the memory that it had
def spaces.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +ne: V.No(Nat.is_eq(m, l)), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> {S.Spaces.of(N.Cells.lanes(cs2), m) == S.Spaces.of(N.Cells.lanes(cs), m) : Maybe<&2, S.Space>}:
  +a = N.Cells.lanes(cs)
  +b = N.Cells.lanes(cs2)
  %of.less(b, l, m, ne) : {_ == S.Spaces.of(a, m) : Maybe<&2, S.Space>}
  %step.less(g, l, rs, ls, gone, cs, cs2, u, w, st) : {S.Spaces.of(_, m) == S.Spaces.of(a, m) : Maybe<&2, S.Space>}
  of.less(a, l, m, ne)

def first.link(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, k: Kept(u, w, Nat.add(Sl.Slice.links(two), U32.to_nat(i))), h: S.Link.is(u, two, i, x)) -> S.Link.is(w, two, i, x):
  as.was(u, w, U32.add(Gr.U(Sl.Slice.links(two)), i), x, (%Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), i), Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))), Wo.link.nat(two, i)) : {Me.Read(w, 0, _) == Me.Read(u, 0, _) : Maybe<&2, U32>}; k), h)

# another word of the first lane, below 128
def kept(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +o: V.No(Nat.is_eq(l, 0n)), +i: U32, +x: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  first.link(N.Prog.two(g), u, w, i, x, other(g, l, rs, ls, gone, cs, cs2, u, w, o, Nat.add(Sl.Slice.links(N.Prog.two(g)), U32.to_nat(i)), Sl.link.word(N.Prog.two(g), U32.to_nat(i), hi), st), h)

# In the mode new the first lane has no checkpoint and no offers
def new(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +o: V.No(Nat.is_eq(l, 0n)), +m: U32, h: N.New.now(u, N.Prog.two(g), m)) -> N.New.now(w, N.Prog.two(g), m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Tuple{Tuple{b, c}, Tuple{d, e}}}}:
      Inr{(kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, G.At.ground(), 0, {==}, a), ((kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 20, 0, {==}, b), kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 21, 0, {==}, c)), (kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 44, 0, {==}, d), kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 45, 0, {==}, e))))}

# What it says a second time, the bank in it
def echo(+n: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +o: V.No(Nat.is_eq(l, 0n)), +r: U32, h: N.Echo.first(n, u, N.Prog.two(g), r)) -> N.Echo.first(n, w, N.Prog.two(g), r):
  match h:
    case Inl{a}:
      Inl{kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, G.At.echo(), 0, {==}, a)}
    case Inr{Tuple{+id, a}}:
      Inr{(id, kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, Bool.pick(U32, Nat.is_eq(n, 0n), r, N.Other(r))), 2n)), {==}, a))}

def idle.in(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +s: S.Space, h: Rm.Rests(N.Prog.nums(g), S.Cells.mem(cs), u, s)) -> N.Space.idle(N.Prog.nums(g), u, s):
  (a, _) = h
  a

def idle.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ts: Re.Tasks(), +o: V.No(Nat.is_eq(l, 0n)), kn: Gc.And(Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), Sn.Parts(g, cs)), h: N.Root.idle(g, ts, cs, u)) -> N.Root.idle(g, ts, cs2, w):
  match kn h:
    case _ Inl{a}:
      Inl{a}
    case Tuple{+kn, +pa} Inr{Tuple{Tuple{a, Tuple{b, c}}, Tuple{+s, Tuple{+e, +i}}}}:
      Inr{((kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 17, 0, {==}, a), (kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 44, 0, {==}, b), kept(g, l, rs, ls, gone, cs, cs2, u, w, st, o, 45, 0, {==}, c))),
        (s, (Equal.trans(Maybe<&2, S.Space>, S.Spaces.of(N.Cells.lanes(cs2), 0n), S.Spaces.of(N.Cells.lanes(cs), 0n), Some{s}, spaces.of(g, l, rs, ls, gone, cs, cs2, u, w, 0n, eq.flip(l, 0n, o), st), e),
          Rm.rests(g, l, rs, ls, gone, cs, cs2, u, w, 0n, s, u, w, o, e, kn, pa, {==}, {==}, idle.space(s, g, l, rs, ls, gone, cs, cs2, u, w, st, o, N.Prog.nums(g), idle.in(g, cs, u, s, Rm.rests.in(cs, N.Prog.nums(g), u, s, i))), i))))}

# LAW: Idle.law
def idle() -> Ro.Idle.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +re => +ts => +o => h => idle.of(g, l, rs, ls, gone, cs, cs2, u, w, st, ts, o, He.known(g, l, rs, ls, gone, cs, cs2, u, w, st, re), h)

# The clauses of each lane that has the turn
# ------------------------------------------

# LAW: Pieces.law, with ./lanes_rest_alone.bend
def pieces.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +r: U32, +gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +bf: Re.Back.fine(l, g, rs, gone, cs, u), +m: U32, +p: U32, +k: U32, +c: U32, +lm: S.Link.is(u, N.Prog.two(g), G.At.mode(), m), h: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs)) -> N.Pieces.are(w, N.Prog.two(g), m, p, k, c, cs2):
  match h:
    case Inl{Tuple{a, Tuple{b, Tuple{d, Tuple{e, o}}}}}:
      Inl{(a, (Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.base(), p, {==}, b), (Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.many(), k, {==}, d), (Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.class(), c, {==}, e), o))))}
    case Inr{Tuple{+a, Tuple{b, o}}}:
      Inr{(a, (b, Al.alone(l, g, q, gone, cs, cs2, ck, step.less(g, l, rs, ls, gone, cs, cs2, u, w, st), Al.fits.mode(l, g, r, rs, gone, cs, cs2, u, m, a, lm, bf, ar), gr, o)))}

def pieces() -> Ro.Pieces.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +q => +ck => +r => +gr => +ar => +bf => +m => +p => +k => +c => +lm => h => pieces.of(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, ck, r, gr, ar, bf, m, p, k, c, lm, h)

# LAW: Read.law
def read.at(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +r: U32, +told: S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.pieces(), N.Other(r)))), +gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +p: U32, +k: U32, +c: U32, h: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs)) -> N.Read.pieces(w, N.Prog.two(g), N.Other(r), p, k, c, cs2):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, U32.add(G.At.pieces(), N.Other(r)), N.Pieces.word(G.Mode.many(), p, k, c), told, a), b)}
    case Inr{Tuple{+a, o}}:
      Inr{(Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, U32.add(G.At.pieces(), N.Other(r)), 0, told, a), Al.alone(l, g, q, gone, cs, cs2, ck, step.less(g, l, rs, ls, gone, cs, cs2, u, w, st), Al.fits.read(l, g, r, gone, cs, cs2, u, a, ar), gr, o))}

def read.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +r: U32, +hr: S.Yes(U32.is_lt(r, 2)), +gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +p: U32, +k: U32, +c: U32, h: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs)) -> N.Read.pieces(w, N.Prog.two(g), N.Other(r), p, k, c, cs2):
  +told = {Ac.bit(r, q => S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.pieces(), N.Other(q)))), hr, {==}, {==}) : S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.pieces(), N.Other(r))))}
  read.at(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, ck, r, told, gr, ar, p, k, c, h)

def read() -> Ro.Read.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +q => +ck => +r => +hr => +gr => +ar => +p => +k => +c => h => read.of(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, ck, r, hr, gr, ar, p, k, c, h)

# The numbers that the first lane asks for
def asked(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +m: U32, h: N.Asked.now(u, N.Prog.two(g), m)) -> N.Asked.now(w, N.Prog.two(g), m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{+x, Tuple{+n, Tuple{+k, Tuple{Tuple{a, b}, r}}}}}:
      Inr{(x, (n, (k, ((Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.many(), x, {==}, a), Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.less(), n, {==}, b)), r))))}
