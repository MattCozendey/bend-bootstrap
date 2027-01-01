# The turns end before the walk does
# ==================================
#
# Then the lane has no entries, and some words of its list are pointers that nobody reads. LEMMA cut: the buffer still has the words of the memory, with 24 blank words in the list: any two halves are a blank word
# (S.Watch says what the lane reads there, and it watches nothing).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/learn_step.bend as Lt
import ../../Machine/proofs/learn_walk.bend as Lk
import ../../Machine/proofs/learn_pass.bend as Lp
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_watch.bend as Wa
import ./lanes_copies.bend as Co
import ./lanes_note_law.bend as Nl
import ./lanes_topped.bend as Td2
import ./lanes_stack.bend as Sk
import ./lanes_learned.bend as Ld
import ./lanes_few_forks.bend as Fw

# What notes leave
# ----------------

# u is as v outside of the entries: control is the same, and the cells are as many
def Alike(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2({Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>})

def alike.then(+v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, h: Alike(v, u), g: Alike(u, w)) -> Alike(v, w):
  (a, b) = h
  (c, d) = g
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 0), Mm.Buffers.at(u, 0), Mm.Buffers.at(v, 0), c, a), Equal.trans(Maybe<&2, U32>, W.Size(w, 1), W.Size(u, 1), W.Size(v, 1), d, b))

def alike.back(+v: Mm.Buffers, +u: Mm.Buffers, h: Alike(v, u)) -> Alike(u, v):
  (a, b) = h
  (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 0), Mm.Buffers.at(v, 0), a), Equal.sym(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), b))

def note.alike(low: Bool, +b: Nat, +r: Nat, +c: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, +g: Lt.Ground(b, r, v), +el: {Nat.is_lt(c, 24n) == low : Bool}) -> Alike(v, Lk.Note(low, r, c, p, h, v)):
  match low:
    case True{}:
      +lt = {K.lt.le(c, 24n, el) : Gc.Le(1n+c, 24n)}
      +ro = Lt.ground.room(b, r, v, g)
      +cs = {[St.Store{1, Gr.U(1n+Lt.Slot(r, c)), h}, St.Store{1, Gr.U(Lt.Slot(r, c)), Lt.Byte(p)}] : St.Stores()}
      +l1 = {Li.lin([r, c], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{24n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{48n}}, {==}, (lt, {==})) : Li.Le(2n+Lt.Slot(r, c), Nat.add(r, 48n))}
      +t = {(Pw.room.in(v, 1, Nat.add(r, 48n), ro, 1n+Lt.Slot(r, c), l1), (Pw.room.in(v, 1, Nat.add(r, 48n), ro, Lt.Slot(r, c), Wa.before(1n+Lt.Slot(r, c), Nat.add(r, 48n), l1)), Unit{})) : St.There(cs, v)}
      (Wa.same0(cs, v, t, {==}), St.after.size(cs, v, 1, t))
    case False{}:
      ({==}, {==})

def next.alike(fork: Bool, +b: Nat, +r: Nat, +c: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, +g: Lt.Ground(b, r, v)) -> K.P2(Lt.Ground(b, r, Lk.Next.noted(fork, r, c, p, h, v)), Alike(v, Lk.Next.noted(fork, r, c, p, h, v))):
  match fork:
    case True{}:
      (Lp.note.ground(Nat.is_lt(c, 24n), b, r, c, p, h, v, g, {==}), note.alike(Nat.is_lt(c, 24n), b, r, c, p, h, v, g, {==}))
    case False{}:
      (g, ({==}, {==}))

def all.alike(gs: Lt.Frames(), +b: Nat, +r: Nat, +v: Mm.Buffers, +g: Lt.Ground(b, r, v)) -> Alike(v, Lk.All.noted(gs, r, v)):
  match gs:
    case Nil{}:
      ({==}, {==})
    case Con{Lt.Frame{+p, +h, +fork}, +rest}:
      +u = Lk.Next.noted(fork, r, Lt.Forks(rest), p, h, v)
      +x = {next.alike(fork, b, r, Lt.Forks(rest), p, h, v, g) : K.P2(Lt.Ground(b, r, u), Alike(v, u))}
      alike.then(v, u, Lk.All.noted(rest, r, u), K.p2.snd(Lt.Ground(b, r, u), Alike(v, u), x), all.alike(rest, b, r, u, K.p2.fst(Lt.Ground(b, r, u), Alike(v, u), x)))

def few.if(q: Bool, +c: Nat, +e: {Nat.is_lt(c, 24n) == q : Bool}) -> Gc.Le(Bool.pick(Nat, q, c, 24n), 24n):
  match q:
    case True{}:
      K.lt.weak(c, 24n, e)
    case False{}:
      {==}

def few.le(+c: Nat) -> Li.Le(Lk.Few(c), 24n):
  few.if(Nat.is_lt(c, 24n), c, {==})

# u with some more notes is y, and y with some more is w, as v with all
def Way(+r: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  {Lk.All.noted(hs, r, Lk.All.noted(gs, r, u)) == Lk.All.noted(fs, r, v) : Mm.Buffers}

def noted.ground(+gs: Lt.Frames(), +b: Nat, +r: Nat, +v: Mm.Buffers, +g: Lt.Ground(b, r, v)) -> Lt.Ground(b, r, Lk.All.noted(gs, r, v)):
  K.p2.fst(Lt.Ground(b, r, Lk.All.noted(gs, r, v)), {Me.Read(Lk.All.noted(gs, r, v), 0, 0) == Me.Read(v, 0, 0) : Maybe<&2, U32>}, Lp.all.stays(gs, b, r, 24n, v, g, few.le(Lt.Forks(gs)), 0, 0, Inl{{==}}))

def noted.read(+gs: Lt.Frames(), +b: Nat, +r: Nat, +v: Mm.Buffers, +g: Lt.Ground(b, r, v), +y: U32, +i: U32, +o: Lp.Outside(r, 24n, y, i)) -> {Me.Read(Lk.All.noted(gs, r, v), y, i) == Me.Read(v, y, i) : Maybe<&2, U32>}:
  K.p2.snd(Lt.Ground(b, r, Lk.All.noted(gs, r, v)), {Me.Read(Lk.All.noted(gs, r, v), y, i) == Me.Read(v, y, i) : Maybe<&2, U32>}, Lp.all.stays(gs, b, r, 24n, v, g, few.le(Lt.Forks(gs)), y, i, o))

def way.read(+b: Nat, +r: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +u: Mm.Buffers, +v: Mm.Buffers, +gu: Lt.Ground(b, r, u), +gv: Lt.Ground(b, r, v), +e: Way(r, gs, hs, fs, u, v), +y: U32, +i: U32, +o: Lp.Outside(r, 24n, y, i)) -> {Me.Read(u, y, i) == Me.Read(v, y, i) : Maybe<&2, U32>}:
  +a = Lk.All.noted(gs, r, u)
  +w = Lk.All.noted(hs, r, a)
  Equal.trans(Maybe<&2, U32>, Me.Read(u, y, i), Me.Read(a, y, i), Me.Read(v, y, i), Equal.sym(Maybe<&2, U32>, Me.Read(a, y, i), Me.Read(u, y, i), noted.read(gs, b, r, u, gu, y, i, o)),
    Equal.trans(Maybe<&2, U32>, Me.Read(a, y, i), Me.Read(w, y, i), Me.Read(v, y, i), Equal.sym(Maybe<&2, U32>, Me.Read(w, y, i), Me.Read(a, y, i), noted.read(hs, b, r, a, noted.ground(gs, b, r, u, gu), y, i, o)),
      (%Equal.sym(Mm.Buffers, w, Lk.All.noted(fs, r, v), e) : {Me.Read(_, y, i) == Me.Read(v, y, i) : Maybe<&2, U32>}; noted.read(fs, b, r, v, gv, y, i, o))))

def way.alike(+b: Nat, +r: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +u: Mm.Buffers, +v: Mm.Buffers, +gu: Lt.Ground(b, r, u), +gv: Lt.Ground(b, r, v), +e: Way(r, gs, hs, fs, u, v)) -> Alike(v, u):
  +a = Lk.All.noted(gs, r, u)
  +w = Lk.All.noted(hs, r, a)
  alike.back(u, v, alike.then(u, w, v, alike.then(u, a, w, all.alike(gs, b, r, u, gu), all.alike(hs, b, r, a, noted.ground(gs, b, r, u, gu))),
    (%Equal.sym(Mm.Buffers, w, Lk.All.noted(fs, r, v), e) : Alike(_, v); alike.back(v, Lk.All.noted(fs, r, v), all.alike(fs, b, r, v, gv)))))

# The blank words
# ---------------

def Blank() -> Nt.Wd:
  Nt.Wd.raw{Nil{}}

def Blanks(j: Nat, +b: Nat) -> List<&2, S.Put>:
  match j:
    case 0n:
      Nil{}
    case 1n+(+p):
      Con{S.Put{Nl.Spot(b, p), Blank()}, Blanks(p, b)}

def Mem(+m: H.Mem(), +b: Nat) -> H.Mem():
  S.Puts.on(Blanks(24n, b), m)

def blanks.below(j: Nat, +b: Nat, +hj: Gc.Le(j, 24n)) -> Ld.Below(Blanks(j, b), b, 24n):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      ((p, ({==}, (hj, hj))), blanks.below(p, b, Wa.before(p, 24n, hj)))

def set.blank(b: Bool, +m: H.Mem(), +a: Nat, +x: Nat, +e: {Nat.is_eq(a, x) == b : Bool}, h: {Nt.Mem.get(m, x) == Blank() : Nt.Wd}) -> {Nt.Mem.get(Nt.Wds.set(m, a, Blank()), x) == Blank() : Nt.Wd}:
  match b:
    case True{}:
      %K.eq.nat(a, x, e) : {Nt.Mem.get(Nt.Wds.set(m, a, Blank()), _) == Blank() : Nt.Wd}
      M.get.same(m, a, Blank())
    case False{}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, a, Blank()), x), Nt.Mem.get(m, x), Blank(), M.get.other(m, a, x, Blank(), e), h)

def blank.stays(j: Nat, +b: Nat, +m: H.Mem(), +x: Nat, h: {Nt.Mem.get(m, x) == Blank() : Nt.Wd}) -> {Nt.Mem.get(S.Puts.on(Blanks(j, b), m), x) == Blank() : Nt.Wd}:
  match j:
    case 0n:
      h
    case 1n+(+p):
      blank.stays(p, b, Nt.Wds.set(m, Nl.Spot(b, p), Blank()), x, set.blank(Nat.is_eq(Nl.Spot(b, p), x), m, Nl.Spot(b, p), x, {==}, h))

def blank.if(q: Bool, +p: Nat, +b: Nat, +m: H.Mem(), +c: Nat, +l: Gc.Le(c, p), +e: {Nat.is_eq(c, p) == q : Bool}, ih: Gc.Le(1n+c, p) -> {Nt.Mem.get(S.Puts.on(Blanks(p, b), Nt.Wds.set(m, Nl.Spot(b, p), Blank())), Nl.Spot(b, c)) == Blank() : Nt.Wd}) -> {Nt.Mem.get(S.Puts.on(Blanks(p, b), Nt.Wds.set(m, Nl.Spot(b, p), Blank())), Nl.Spot(b, c)) == Blank() : Nt.Wd}:
  match q:
    case True{}:
      %Equal.sym(Nat, c, p, K.eq.nat(c, p, e)) : {Nt.Mem.get(S.Puts.on(Blanks(p, b), Nt.Wds.set(m, Nl.Spot(b, p), Blank())), Nl.Spot(b, _)) == Blank() : Nt.Wd}
      blank.stays(p, b, Nt.Wds.set(m, Nl.Spot(b, p), Blank()), Nl.Spot(b, p), M.get.same(m, Nl.Spot(b, p), Blank()))
    case False{}:
      ih(Fw.step.under(c, p, e, l, Fw.split(c, p)))

def blank.comes(j: Nat, +b: Nat, +m: H.Mem(), +c: Nat, +lc: Gc.Le(1n+c, j)) -> {Nt.Mem.get(S.Puts.on(Blanks(j, b), m), Nl.Spot(b, c)) == Blank() : Nt.Wd}:
  match j lc:
    case 0n l:
      K.ff({Nt.Mem.get(m, Nl.Spot(b, c)) == Blank() : Nt.Wd}, l)
    case 1n+(+p) +l:
      blank.if(Nat.is_eq(c, p), p, b, m, c, l, {==}, l2 => blank.comes(p, b, Nt.Wds.set(m, Nl.Spot(b, p), Blank()), c, l2))

# The words of the buffer
# -----------------------

# what the lemmas share: u and v are the same outside of the entries
def Both(+b: Nat, +q: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  K.P2(K.P2(Lt.Ground(Nat.add(960n, b), Sk.Slots(b), u), Lt.Ground(Nat.add(960n, b), Sk.Slots(b), v)), K.P2(Way(Sk.Slots(b), gs, hs, fs, u, v), K.P2(K.P2(Wa.Pages(v, q), Wa.Pages(u, q)), Lw.Words(m, n, ms, v, 1, 0n))))

def Away(+b: Nat, +i: Nat) -> Data:
  Gc.Alt(Gc.Le(i, b), Gc.Le(Nl.Spot(b, 24n), i))

def double.fits(+i: Nat, +q: Nat, +fq: Wa.Fits16(q), +l: Gc.Le(1n+i, Q.times2(13n, q))) -> Pc.Fits(1n+Nat.double(i)):
  +f29 = {N.fits.le(Nu.n29(), 1n+i, Q.times2(13n, q), l, D.fits.times2(13n, Nu.n16(), q, fq)) : {N.fits(Nu.n29(), 1n+i) == True{} : Bool}}
  N.fits.le(Nu.n32(), 1n+Nat.double(i), Nat.double(1n+i), K.le.succ(Nat.double(i), Nat.double(i), K.le.refl(Nat.double(i))), N.fits.more(Nu.n30(), 2n, Q.times2(1n, 1n+i), D.fits.times2(1n, Nu.n29(), 1n+i, f29)))

def dbl(+i: Nat) -> {Nat.double(i) == Nat.mul(2n, i) : Nat}:
  +e = {Li.E.d{Li.E.v{0n}} : Li.E}
  %Li.ev.ex(e, [i]) : {_ == Nat.mul(2n, i) : Nat}
  Li.lineq([i], Li.E.ex(e), Li.Ex.mul{2n, Li.Ex.v{0n}}, {==})

# the half k of such a word is none of the entries
def outside(+b: Nat, +i: Nat, +k: Nat, +hk: Gc.Le(k, 1n), +f: Pc.Fits(Nat.add(k, Nat.double(i))), a: Away(b, i)) -> Lp.Outside(Sk.Slots(b), 24n, 1, Gr.U(Nat.add(k, Nat.double(i)))):
  match a:
    case Inl{l}:
      Inr{(Nat.add(k, Nat.double(i)), ({==}, (f, Inl{(%Equal.sym(Nat, Nat.double(i), Nat.mul(2n, i), dbl(i)) : Li.Le(1n+Nat.add(k, _), Sk.Slots(b)); Li.lin([i, b, k], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (l, (hk, {==}))))})))}
    case Inr{l}:
      Inr{(Nat.add(k, Nat.double(i)), ({==}, (f, Inr{(%Equal.sym(Nat, Nat.double(i), Nat.mul(2n, i), dbl(i)) : Li.Le(Lt.Slot(Sk.Slots(b), 24n), Nat.add(k, _)); Li.lin([i, b, k], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{24n}}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.k{48n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, (l, {==})))})))}

def half.two(+i: Nat) -> {U32.add(Ls.At(i), 1) == Gr.U(1n+Nat.double(i)) : U32}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {U32.add(_, 1) == Gr.U(1n+Nat.double(i)) : U32}
  Ld.inc.at(Nat.double(i))

def has.away(+b: Nat, +q: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +w: Nt.Wd, +u: Mm.Buffers, +v: Mm.Buffers, +gu: Lt.Ground(Nat.add(960n, b), Sk.Slots(b), u), +gv: Lt.Ground(Nat.add(960n, b), Sk.Slots(b), v), +e: Way(Sk.Slots(b), gs, hs, fs, u, v), +fq: Wa.Fits16(q), +i: Nat, +l: Gc.Le(1n+i, Q.times2(13n, q)), +a: Away(b, i), h: Lw.Has(n, ms, w, v, 1, i)) -> Lw.Has(n, ms, w, u, 1, i):
  (+lo, (+hi, (r, (x, y)))) = h
  +f = {double.fits(i, q, fq, l) : Pc.Fits(1n+Nat.double(i))}
  +c = Nat.add(960n, b)
  +s = Sk.Slots(b)
  (lo, (hi, (r, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, Ls.At(i)), Me.Read(v, 1, Ls.At(i)), Some{lo}, (%Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {Me.Read(u, 1, _) == Me.Read(v, 1, _) : Maybe<&2, U32>};
      way.read(c, s, gs, hs, fs, u, v, gu, gv, e, 1, Gr.U(Nat.double(i)), outside(b, i, 0n, {==}, N.fits.le(Nu.n32(), Nat.double(i), 1n+Nat.double(i), K.le.succ(Nat.double(i), Nat.double(i), K.le.refl(Nat.double(i))), f), a))), x),
    Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, U32.add(Ls.At(i), 1)), Me.Read(v, 1, U32.add(Ls.At(i), 1)), Some{hi}, (%Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), half.two(i)) : {Me.Read(u, 1, _) == Me.Read(v, 1, _) : Maybe<&2, U32>};
      way.read(c, s, gs, hs, fs, u, v, gu, gv, e, 1, Gr.U(1n+Nat.double(i)), outside(b, i, 1n, {==}, f, a))), y)))))

def past.of(+b: Nat, +i: Nat, a: Away(b, i)) -> Ld.Past(b, 24n, i):
  match a:
    case Inl{l}:
      Inl{l}
    case Inr{l}:
      Inr{Inl{l}}

def one.away(+b: Nat, +q: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +fq: Wa.Fits16(q), h: Both(b, q, gs, hs, fs, n, ms, m, u, v), +i: Nat, +l: Gc.Le(1n+i, Q.times2(13n, q)), +a: Away(b, i)) -> Lw.Has(n, ms, Nt.Mem.get(Mem(m, b), i), u, 1, i):
  ((+gu, +gv), (+e, ((+pv, _), +ws))) = h
  %Equal.sym(Nt.Wd, Nt.Mem.get(Mem(m, b), i), Nt.Mem.get(m, i), Wa.get.other(Blanks(24n, b), m, i, Ld.misses(Blanks(24n, b), b, 24n, i, blanks.below(24n, b, {==}), past.of(b, i, a)))) : Lw.Has(n, ms, _, u, 1, i)
  has.away(b, q, gs, hs, fs, n, ms, Nt.Mem.get(m, i), u, v, gu, gv, e, fq, i, l, a, Co.word.at(m, n, ms, v, q, i, fq, pv, l, ws))

def one.blank(+b: Nat, +q: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +fq: Wa.Fits16(q), h: Both(b, q, gs, hs, fs, n, ms, m, u, v), +c: Nat, +lc: Gc.Le(1n+c, 24n), +l: Gc.Le(1n+Nl.Spot(b, c), Q.times2(13n, q))) -> Lw.Has(n, ms, Nt.Mem.get(Mem(m, b), Nl.Spot(b, c)), u, 1, Nl.Spot(b, c)):
  (_, (_, ((_, +pu), _))) = h
  %Equal.sym(Nt.Wd, Nt.Mem.get(Mem(m, b), Nl.Spot(b, c)), Blank(), blank.comes(24n, b, m, c, lc)) : Lw.Has(n, ms, _, u, 1, Nl.Spot(b, c))
  Wa.blank(n, ms, u, q, Nl.Spot(b, c), fq, pu, l)

# where the word i is
def Spotted(+b: Nat, +i: Nat) -> Data:
  Gc.Alt(Away(b, i), Hp.Ex(Nat, c => Gc.And({i == Nl.Spot(b, c) : Nat}, Gc.Le(1n+c, 24n))))

def spotted.at(+b: Nat, +c: Nat, h: Gc.Alt(Gc.Le(1n+c, 24n), Gc.Le(24n, c))) -> Spotted(b, Nl.Spot(b, c)):
  match h:
    case Inl{l}:
      Inr{(c, ({==}, l))}
    case Inr{l}:
      Inl{Inr{Li.le([b, c], [Li.Two{Li.E.k{24n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{24n}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (l, Unit{}), {==})}}

def spotted.if(+b: Nat, +i: Nat, h: Gc.Alt(Gc.Le(1n+b, i), Gc.Le(i, b))) -> Spotted(b, i):
  match h:
    case Inl{+l}:
      +c = Nat.sub(i, 1n+b)
      +e = {K.le.sub(1n+b, i, l) : {Nl.Spot(b, c) == i : Nat}}
      %e : Spotted(b, _)
      spotted.at(b, c, Fw.split(c, 24n))
    case Inr{l}:
      Inl{Inl{l}}

def one.if(+b: Nat, +q: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +fq: Wa.Fits16(q), h: Both(b, q, gs, hs, fs, n, ms, m, u, v), +i: Nat, +l: Gc.Le(1n+i, Q.times2(13n, q)), s: Spotted(b, i)) -> Lw.Has(n, ms, Nt.Mem.get(Mem(m, b), i), u, 1, i):
  match s:
    case Inl{+a}:
      one.away(b, q, gs, hs, fs, n, ms, m, u, v, fq, h, i, l, a)
    case Inr{(+c, (+e, +lc))}:
      %Equal.sym(Nat, i, Nl.Spot(b, c), e) : Lw.Has(n, ms, Nt.Mem.get(Mem(m, b), _), u, 1, _)
      one.blank(b, q, gs, hs, fs, n, ms, m, u, v, fq, h, c, lc, (%e : Gc.Le(1n+_, Q.times2(13n, q)); l))

def one(+b: Nat, +q: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +fq: Wa.Fits16(q), +h: Both(b, q, gs, hs, fs, n, ms, m, u, v), +i: Nat, +l: Gc.Le(1n+i, Q.times2(13n, q))) -> Lw.Has(n, ms, Nt.Mem.get(Mem(m, b), i), u, 1, i):
  one.if(b, q, gs, hs, fs, n, ms, m, u, v, fq, h, i, l, spotted.if(b, i, Fw.split(b, i)))

# A memory word by word
# ---------------------

def Rest(i: Nat, m: H.Mem()) -> H.Mem():
  match i m:
    case 0n m0:
      m0
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{_, r}:
      Rest(p, r)

def Head.or(m: H.Mem(), +x: Nt.Wd) -> Nt.Wd:
  match m:
    case Nil{}:
      x
    case Con{y, _}:
      y

def Tail(m: H.Mem()) -> H.Mem():
  match m:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def Some.first(m: H.Mem()) -> Bool:
  match m:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def con.nil(-G: Type, +x: Nt.Wd, +r: H.Mem(), e: {Con{x, r} == Nil{} : H.Mem()}) -> G:
  K.ft(G, Equal.cong(H.Mem(), Bool, z => Some.first(z), Con{x, r}, Nil{}, e))

def rest.next(i: Nat, m: H.Mem(), +x: Nt.Wd, +r: H.Mem(), h: {Con{x, r} == Rest(i, m) : H.Mem()}) -> K.P2({x == Nt.Mem.get(m, i) : Nt.Wd}, K.P2({r == Rest(1n+i, m) : H.Mem()}, Gc.Le(1n+i, Nv.Wds.length(m)))):
  match i m h:
    case 0n Nil{} e:
      con.nil(K.P2({x == Blank() : Nt.Wd}, K.P2({r == Nil{} : H.Mem()}, Gc.Le(1n, 0n))), x, r, e)
    case 0n Con{+y, +s} +e:
      (Equal.cong(H.Mem(), Nt.Wd, z => Head.or(z, x), Con{x, r}, Con{y, s}, e), (Equal.cong(H.Mem(), H.Mem(), z => Tail(z), Con{x, r}, Con{y, s}, e), K.le.of_zero(Nv.Wds.length(s))))
    case 1n+(+p) Nil{} e:
      con.nil(K.P2({x == Blank() : Nt.Wd}, K.P2({r == Nil{} : H.Mem()}, Gc.Le(2n+p, 0n))), x, r, e)
    case 1n+(+p) Con{_, +s} e:
      rest.next(p, s, x, r, e)

def all(ws: H.Mem(), +b: Nat, +q: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +fq: Wa.Fits16(q), +h: Both(b, q, gs, hs, fs, n, ms, m, u, v), +ln: Gc.Le(Nv.Wds.length(Mem(m, b)), Q.times2(13n, q)), +i: Nat, e: {ws == Rest(i, Mem(m, b)) : H.Mem()}) -> Lw.Words(ws, n, ms, u, 1, i):
  match ws e:
    case Nil{} _:
      Unit{}
    case Con{+x, +r} e0:
      +y = {rest.next(i, Mem(m, b), x, r, e0) : K.P2({x == Nt.Mem.get(Mem(m, b), i) : Nt.Wd}, K.P2({r == Rest(1n+i, Mem(m, b)) : H.Mem()}, Gc.Le(1n+i, Nv.Wds.length(Mem(m, b)))))}
      +y2 = K.p2.snd({x == Nt.Mem.get(Mem(m, b), i) : Nt.Wd}, K.P2({r == Rest(1n+i, Mem(m, b)) : H.Mem()}, Gc.Le(1n+i, Nv.Wds.length(Mem(m, b)))), y)
      ((%Equal.sym(Nt.Wd, x, Nt.Mem.get(Mem(m, b), i), K.p2.fst({x == Nt.Mem.get(Mem(m, b), i) : Nt.Wd}, K.P2({r == Rest(1n+i, Mem(m, b)) : H.Mem()}, Gc.Le(1n+i, Nv.Wds.length(Mem(m, b)))), y)) : Lw.Has(n, ms, _, u, 1, i);
          one(b, q, gs, hs, fs, n, ms, m, u, v, fq, h, i, K.le.trans(1n+i, Nv.Wds.length(Mem(m, b)), Q.times2(13n, q), K.p2.snd({r == Rest(1n+i, Mem(m, b)) : H.Mem()}, Gc.Le(1n+i, Nv.Wds.length(Mem(m, b))), y2), ln))),
        all(r, b, q, gs, hs, fs, n, ms, m, u, v, fq, h, ln, 1n+i, K.p2.fst({r == Rest(1n+i, Mem(m, b)) : H.Mem()}, Gc.Le(1n+i, Nv.Wds.length(Mem(m, b))), y2)))

def blanks.len(j: Nat, +b: Nat, +m: H.Mem(), +p: Nat, +hj: Gc.Le(j, 24n), +hb: Gc.Le(1n+Nl.Spot(b, 23n), p), h: Gc.Le(Nv.Wds.length(m), p)) -> Gc.Le(Nv.Wds.length(S.Puts.on(Blanks(j, b), m)), p):
  match j hj:
    case 0n _:
      h
    case 1n+(+k) +l:
      blanks.len(k, b, Nt.Wds.set(m, Nl.Spot(b, k), Blank()), p, Wa.before(k, 24n, l), hb, Co.set.fits(m, Nl.Spot(b, k), Blank(), p, h, Li.le([b, k, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{23n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}, (l, (hb, Unit{})), {==})))

# LEMMA
def cut(+b: Nat, +q: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +fq: Wa.Fits16(q), +le: Nl.Long(b, q), +h: Both(b, q, gs, hs, fs, n, ms, m, u, v), +pv: Wa.Pages(v, q), +ws: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(Mem(m, b), n, ms, u, 1, 0n):
  all(Mem(m, b), b, q, gs, hs, fs, n, ms, m, u, v, fq, h, blanks.len(24n, b, m, Q.times2(13n, q), {==}, Nl.long.spot(b, 23n, q, {==}, le), Wa.long(m, n, ms, v, q, fq, pv, ws)), 0n, {==})

def pages(+b: Nat, +r: Nat, +q: Nat, +gs: Lt.Frames(), +hs: Lt.Frames(), +fs: Lt.Frames(), +u: Mm.Buffers, +v: Mm.Buffers, +gu: Lt.Ground(b, r, u), +gv: Lt.Ground(b, r, v), +e: Way(r, gs, hs, fs, u, v), +pv: Wa.Pages(v, q)) -> Wa.Pages(u, q):
  Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, K.p2.snd({Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, way.alike(b, r, gs, hs, fs, u, v, gu, gv, e)), pv)
