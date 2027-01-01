# What stays of the state: the room of a lane that rests
# ======================================================
#
# For ./lanes_rest_first.bend, ./lanes_rest_others.bend and N.Lane.waits. LEMMA rests: a turn of the lane l keeps N.Room.rests of another lane. The two words of memory that it names are in the frame of 960 words that is watched, and that is the first of the places of the lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_told_words.bend as Tw
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_notes.bend as No2

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The two places
# --------------

# i is one of the 960 words before the base, q is the base less 959
def Watched(+q: Nat, +i: Nat) -> Data:
  Hp.Ex(Nat, j => Gc.And(Gc.Le(1n+j, 960n), {i == Nat.add(j, Nat.sub(q, 1n)) : Nat}))

def low(q: Nat) -> Watched(q, Nat.sub(Nat.add(q, 0n), 1n)):
  match q:
    case 0n:
      (0n, ({==}, {==}))
    case 1n++p:
      (0n, ({==}, Equal.cong(Nat, Nat, x => Nat.sub(x, 0n), Nat.add(p, 0n), p, K.add.zero(p))))

def high(q: Nat) -> Watched(q, Nat.add(q, 958n)):
  match q:
    case 0n:
      (958n, ({==}, {==}))
    case 1n++p:
      (959n, ({==}, (%Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : {1n+Nat.add(p, 958n) == 1n+Nat.add(958n, _) : Nat}; Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 958n), Nat.add(958n, p), K.add.comm(p, 958n)))))

def sub.one(a: Nat, n: Nat) -> {Nat.sub(a, 1n+n) == Nat.sub(Nat.sub(a, n), 1n) : Nat}:
  match a n:
    case +a 0n:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, K.sub.zero(a)) : {Nat.sub(a, 1n) == Nat.sub(_, 1n) : Nat}
      {==}
    case 0n 1n+_:
      {==}
    case 1n+a 1n+n:
      sub.one(a, n)

# The words there
# ---------------

# what stays of the frame: a is where it begins
def Frame(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat) -> Data:
  Gc.And({Hp.Mem.words(960n, k, a) == Hp.Mem.words(960n, m, a) : H.Mem()}, S.Words.both(Nat.double(960n), v, 1, Nat.double(a), x, 1, Nat.double(a)))

def word(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +q: Nat, +i: Nat, +z: Nt.Wd, w: Watched(q, i), f: Frame(m, k, v, x, Nat.sub(q, 1n)), h: {Nt.Mem.get(m, i) == z : Nt.Wd}) -> {Nt.Mem.get(k, i) == z : Nt.Wd}:
  match w f:
    case Tuple{+j, Tuple{+l, +e}} Tuple{g, _}:
      Equal.trans(Nt.Wd, Nt.Mem.get(k, i), Nt.Mem.get(m, i), z, (%Equal.sym(Nat, i, Nat.add(j, Nat.sub(q, 1n)), e) : {Nt.Mem.get(k, _) == Nt.Mem.get(m, _) : Nt.Wd}; No2.get(960n, j, m, k, Nat.sub(q, 1n), l, g)), h)

def back(+x: Mm.Buffers, +v: Mm.Buffers, +j: U32, +y: U32, e: {Me.Read(v, 1, j) == Me.Read(x, 1, j) : Mu()}, h: {Me.Read(v, 1, j) == Some{y} : Mu()}) -> {Me.Read(x, 1, j) == Some{y} : Mu()}:
  Equal.trans(Mu(), Me.Read(x, 1, j), Me.Read(v, 1, j), Some{y}, Equal.sym(Mu(), Me.Read(v, 1, j), Me.Read(x, 1, j), e), h)

def has(+n: Lr.Nums, +z: Nt.Wd, +m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +q: Nat, +i: Nat, w: Watched(q, i), f: Frame(m, k, v, x, Nat.sub(q, 1n)), h: Ls.Has(n, z, v, 1, i)) -> Ls.Has(n, z, x, 1, i):
  match w f h:
    case Tuple{+j, Tuple{+l, +e}} Tuple{_, +g} Tuple{+lo, Tuple{+hi, Tuple{r, Tuple{a, b}}}}:
      +s = Nat.sub(q, 1n)
      (lo, (hi, (r, (back(x, v, Ls.At(i), lo, (%Equal.sym(Nat, i, Nat.add(j, s), e) : {Me.Read(v, 1, Ls.At(_)) == Me.Read(x, 1, Ls.At(_)) : Mu()}; Tw.half(j, 960n, s, v, x, l, g)), a),
        back(x, v, U32.add(Ls.At(i), 1), hi, (%Equal.sym(Nat, i, Nat.add(j, s), e) : {Me.Read(v, 1, U32.add(Ls.At(_), 1)) == Me.Read(x, 1, U32.add(Ls.At(_), 1)) : Mu()}; Tw.other(j, 960n, s, v, x, l, g)), b)))))

# The clause
# ----------

# N.Room.rests, of the memory of the cells
def Rests(+n: Lr.Nums, +m: H.Mem(), +v: Mm.Buffers, +s: S.Space) -> Data:
  Gc.And(N.Space.idle(n, v, s), Gc.And(Hp.Ex(Nat, k => N.Room.now(m, s, k)),
    Hp.Ex(Nat, a => Hp.Ex(Nat, x => Gc.And(Ls.Has(n, Nt.Wd.num{a}, v, 1, Nat.sub(S.Space.watch(s, 0n), 1n)), Ls.Has(n, Nt.Wd.num{x}, v, 1, S.Space.watch(s, 958n)))))))

def rests.in(cs: S.Cells, +n: Lr.Nums, +v: Mm.Buffers, +s: S.Space, h: N.Room.rests(n, cs, v, s)) -> Rests(n, S.Cells.mem(cs), v, s):
  match cs:
    case S.Cells{_, _, _, _}:
      h

def rests.out(cs: S.Cells, +n: Lr.Nums, +v: Mm.Buffers, +s: S.Space, h: Rests(n, S.Cells.mem(cs), v, s)) -> N.Room.rests(n, cs, v, s):
  match cs:
    case S.Cells{_, _, _, _}:
      h

def moved(+n: Lr.Nums, +m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, s: S.Space, id: N.Space.idle(n, x, s), f: Frame(m, k, v, x, Nat.sub(S.Space.watch(s, 0n), 1n)), h: Rests(n, m, v, s)) -> Rests(n, k, x, s):
  match s id f h:
    case S.Space{_, _, +base, _, _, _} id +f Tuple{_, Tuple{Tuple{+c, Tuple{a, Tuple{+y, Tuple{b, d}}}}, Tuple{+p, Tuple{+o, Tuple{e, g}}}}}:
      +q = Nat.sub(base, 959n)
      +fr = {(%Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(q, 0n), q, K.add.zero(q)) : Frame(m, k, v, x, _); f) : Frame(m, k, v, x, Nat.sub(q, 1n))}
      (id, ((c, (word(m, k, v, x, q, Nat.sub(Nat.add(q, 0n), 1n), Nt.Wd.num{c}, low(q), fr, a), (y, (word(m, k, v, x, q, Nat.add(q, 958n), Nt.Wd.num{y}, high(q), fr, b), d)))),
        (p, (o, (has(n, Nt.Wd.num{p}, m, k, v, x, q, Nat.sub(Nat.add(q, 0n), 1n), low(q), fr, e), has(n, Nt.Wd.num{o}, m, k, v, x, q, Nat.add(q, 958n), high(q), fr, g))))))

# The turn of another lane
# ------------------------

def spans.mem(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +t: S.Space, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(N.Cells.lanes(cs), i, t), +k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), p: Sn.Parts(g, cs)) ->
  Hp.Spots.same(S.Space.spans(N.Prog.layout(g), t), S.Cells.mem(cs), S.Cells.mem(cs2)):
  match p:
    case Tuple{Tuple{_, +na}, Tuple{_, Tuple{+are, Tuple{Tuple{_, +he}, _}}}}:
      +y = N.Prog.layout(g)
      Sn.sames(S.Space.spans(y, t), g, l, rs, ls, gone, cs, cs2, u, w, k, Sn.clears(S.Space.spans(y, t), g, l, rs, ls, gone, cs, cs2, u, w, k, Wh.joins(S.Space.spans(y, t), N.Cells.lanes(cs), l, y, Cl.other(N.Cells.lanes(cs), y, l, i, t, ne, ei, are), Wh.other(y, cs, l, i, t, ne, ei, he)),
        Ap.apart.sym(N.Cells.notes(cs), S.Space.spans(y, t), Ap.spans.of(N.Cells.lanes(cs), y, i, t, N.Cells.notes(cs), ei, na))))

def frame.at(+base: Nat) -> {Nat.sub(base, 960n) == Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n) : Nat}:
  +q = Nat.sub(base, 959n)
  %Equal.sym(Nat, Nat.add(q, 0n), q, K.add.zero(q)) : {Nat.sub(base, 960n) == Nat.sub(_, 1n) : Nat}
  sub.one(base, 959n)

def frame.of(+y: Rt.Layout, t: S.Space, +m: H.Mem(), +k: H.Mem(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), a: Hp.Spots.same(S.Space.spans(y, t), m, k), b: Se.Spots.both(S.Space.spans(y, t), u, w)) -> Frame(m, k, v, x, Nat.sub(S.Space.watch(t, 0n), 1n)):
  match t a b:
    case S.Space{_, _, +base, _, _, _} Tuple{a, _} Tuple{b, _}:
      %frame.at(base) : Frame(m, k, v, x, _)
      (a, Sn.move(Nat.double(960n), u, w, v, x, 1, Nat.double(Nat.sub(base, 960n)), ev, ex, b))

# LEMMA. v is what the lane i saw before the turn, x is what it sees after it
def rests(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(N.Cells.lanes(cs), i, t), +k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), +p: Sn.Parts(g, cs),
  +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), id: N.Space.idle(N.Prog.nums(g), x, t), h: N.Room.rests(N.Prog.nums(g), cs, v, t)) -> N.Room.rests(N.Prog.nums(g), cs2, x, t):
  +y = N.Prog.layout(g)
  rests.out(cs2, N.Prog.nums(g), x, t, moved(N.Prog.nums(g), S.Cells.mem(cs), S.Cells.mem(cs2), v, x, t, id,
    frame.of(y, t, S.Cells.mem(cs), S.Cells.mem(cs2), u, w, v, x, ev, ex, spans.mem(g, l, rs, ls, gone, cs, cs2, u, w, i, t, ne, ei, k, p), Sn.spans(g, l, rs, ls, gone, cs, cs2, u, w, i, t, ne, ei, k, p)), rests.in(cs, N.Prog.nums(g), v, t, h)))
