# LAW: the host goes on with a program that is behind a call
# ==========================================================
#
# As host of lanes_solo_host.bend, which is for the time before the first call. The first lane ended a dispatch behind a call (Halts of lanes_solo_on.bend), and asks for nothing or for pages. Then the host goes on, and the next dispatch,
# of 1 + n turns, begins behind the call (Waits). The words of control behind the machine of the first lane stay in all slices, and the program too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/proofs/pages.bend as Pg
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_first_rest.bend as Fr
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_on.bend as On
import ./lanes_solo_answer.bend as An
import ./lanes_solo_serve.bend as Sr
import ./lanes_solo_grown.bend as Gn
import ../../Link/proofs/boot.bend as Bt

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# The state for the next dispatch
# -------------------------------

# cs: all buffers after the dispatch, us: when the next one starts, without marks. t: the turns after the first one
def Goes(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +t: U32, +cs: Mm.Buffers, +us: Mm.Buffers) -> Data:
  Gc.And(On.Waits(g, fx, s, us), Gc.And(S.Control.is(us, 2, t), Gc.And(Fr.Tail(N.Prog.two(g), cs, us), {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(us, 3) : MB()})))

def Keeps(h: B.Served.to, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +t: U32, +cs: Mm.Buffers) -> Data:
  match h:
    case B.Served.on{_, _, +us}:
      Goes(g, fx, s, t, cs, Mm.Buffers.settle(us))
    case B.Served.end{}:
      Empty
    case B.Served.bad{}:
      Empty

# What no act changes, in all slices
# ----------------------------------

def stay(as: Bh.Acts(), +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +j: U32, +l: {U32.is_lt(j, 5) == False{} : Bool}, i: Bh.All(as), +h: S.View.of(cs, 0n, two, v)) -> {Me.Read(cs, 0, j) == Me.Read(Bh.Acts.do(as, cs), 0, j) : Mu()}:
  match as i:
    case Nil{} _:
      {==}
    case Con{+a, +rest} Tuple{+x, y}:
      +fb = {Bh.fine.root(a, v, cs, two, f, h, x) : A.Act.fine(a, cs)}
      +u = A.Act.do(a, cs)
      Equal.trans(Mu(), Me.Read(cs, 0, j), Me.Read(u, 0, j), Me.Read(Bh.Acts.do(rest, u), 0, j), Equal.sym(Mu(), Me.Read(u, 0, j), Me.Read(cs, 0, j), A.same(a, cs, j, fb, l)),
        stay(rest, A.Act.do(a, v), u, two, f, j, l, y, A.first(a, cs, v, two, fb, A.fine.view(a, cs, v, two, f, h, fb), h)))

def words(n: Nat, +as: Bh.Acts(), +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +i: Nat, +hi: Gc.Le(5n, i), +fi: S.Yes(Nm.fits(Nu.n32(), Nat.add(i, n))), +a: Bh.All(as), +h: S.View.of(cs, 0n, two, v)) -> S.Words.both(n, cs, 0, i, Bh.Acts.do(as, cs), 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +j = Nat.add(i, p)
      +fp : S.Yes(Nm.fits(Nu.n32(), j)) = Nm.fits.le(Nu.n32(), j, Nat.add(i, 1n+p), Ft.less(i, p, Nat.add(i, 1n+p), K.le.refl(Nat.add(i, 1n+p))), fi)
      (stay(as, v, cs, two, f, Gr.U(j), A.num.far(j, fp, K.le.trans(5n, i, j, hi, K.le.add(i, p))), a, h), words(p, as, v, cs, two, f, i, hi, fp, a, h))

def tail(+as: Bh.Acts(), +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +a: Bh.All(as), +h: S.View.of(cs, 0n, two, v)) -> Fr.Tail(two, cs, Bh.Acts.do(as, cs)):
  +o = Sl.Slice.links(two)
  +q = Nat.mul(N.Lanes.most(), Sl.Slice.size(two))
  words(Nat.sub(q, o), as, v, cs, two, f, o, {==}, (%Equal.sym(Nat, Nat.add(o, Nat.sub(q, o)), q, K.le.sub(o, q, K.le.trans(o, Sl.Slice.size(two), q, A.link.all(two), K.le.trans(Sl.Slice.size(two), Nat.mul(1n, Sl.Slice.size(two)), q, K.le.add(Sl.Slice.size(two), 0n), A.le.times(1n, 64n, Sl.Slice.size(two), {==}))))) : S.Yes(Nm.fits(Nu.n32(), _)); Nm.fits.more(Nu.n30(), 2n, q, f)), a, h)

# The answer, before the marks go
# -------------------------------

# as Keeps, before the host writes how many turns there are, without marks
def Answer(h: B.Served.to, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +t: U32, +cs: Mm.Buffers) -> Data:
  match h:
    case B.Served.on{_, _, +us}:
      Goes(g, fx, s, t, cs, Sv.Spirv.with_control(us, 2, t))
    case B.Served.end{}:
      Empty
    case B.Served.bad{}:
      Empty

def keeps.of(h: B.Served.to, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +n: Nat, +cs: Mm.Buffers, a: Answer(Bh.Plain(h), g, fx, s, U32.from_nat(n), cs)) -> Keeps(Bh.Again(h, n), g, fx, s, U32.from_nat(n), cs):
  match h a:
    case B.Served.on{_, _, +us} b:
      %Se.with_control(us, 2, U32.from_nat(n)) : Goes(g, fx, s, U32.from_nat(n), cs, _)
      b
    case B.Served.end{} no:
      no
    case B.Served.bad{} no:
      no

def two(+v: Mm.Buffers, +cs: Mm.Buffers, +tw: Nat, +f: A.Fits(tw), +t: U32, +h: S.View.of(cs, 0n, tw, v)) -> S.Control.is(Sr.Last(cs, t), 2, t):
  +h1 = {An.view([Bh.Zero()], v, cs, tw, f, ({==}, Unit{}), h) : S.View.of(B.Served(cs), 0n, tw, B.Served(v))}
  W.there(B.Served(cs), 0, 2, t, Sr.Last(cs, t), Wh.puts(B.Served(cs), 2, t, A.in.root(B.Served(v), B.Served(cs), tw, 2, {==}, f, h1)))

# the arrays as grow.root has the memory
def grow.arrays(+cs: Mm.Buffers, +b: Mm.Buffer, +n: U32, +x: Maybe<&2, Nat>, +most: U32, e: {Mm.Buffers.at(cs, 2) == Some{b} : MB()}) -> {Sv.Spirv.grow(cs, 2, n, x, most) == Some{Bh.Acts.do(Bh.More(2, b, Bh.Grown(x, n, most, b)), cs)} : MS()}:
  Equal.trans(MS(), Sv.Spirv.grow(cs, 2, n, x, most), Some{Sv.Spirv.with_pages(cs, 2, b, Bh.Grown(x, n, most, b))}, Some{Bh.Acts.do(Bh.More(2, b, Bh.Grown(x, n, most, b)), cs)}, Equal.cong(MB(), MS(), m => Bh.Grow(cs, 2, n, x, most, m), Mm.Buffers.at(cs, 2), Some{b}, e),
    Equal.cong(Mm.Buffers, MS(), y => Some{y}, Sv.Spirv.with_pages(cs, 2, b, Bh.Grown(x, n, most, b)), Bh.Acts.do(Bh.More(2, b, Bh.Grown(x, n, most, b)), cs), Bh.pages.acts(b, cs, 2, Bh.Grown(x, n, most, b))))

# the buffer b of the view and of all buffers is that of w
def from.root(+z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, e: {Mm.Buffers.at(Fs.Saves(z, w), b) == Mm.Buffers.at(cs, b) : MB()}) -> {Mm.Buffers.at(w, b) == Mm.Buffers.at(cs, b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(w, b), Mm.Buffers.at(Fs.Saves(z, w), b), Mm.Buffers.at(cs, b), Fs.beside(z, w, b, o), e)

def size.root(+w: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +n: U32, e: {Mm.Buffers.at(w, b) == Mm.Buffers.at(cs, b) : MB()}, s: {W.Size(cs, b) == Some{n} : Mu()}) -> {W.Size(w, b) == Some{n} : Mu()}:
  Equal.trans(Mu(), W.Size(w, b), W.Size(cs, b), Some{n}, Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(w, b), Mm.Buffers.at(cs, b), e), s)

def none(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32, +t: U32, +f: A.Fits(N.Prog.two(g)), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, N.Prog.two(g), Fs.Saves(z, w)), +st: S.Control.is(w, 0, 0), +n1: U32, +n2: U32,
  +s1: {W.Size(w, 1) == Some{n1} : Mu()}, +s2: {W.Size(w, 2) == Some{n2} : Mu()}, n: Ca.Stands(g, fx, s, z, w)) -> Answer(Bh.Host.does(0n, cs, o, xs, x, most), g, fx, s, t, cs):
  (Sr.none(g, fx, s, z, w, cs, t, f, g5, h, st, n1, n2, s1, s2, n), (two(Fs.Saves(z, w), cs, N.Prog.two(g), f, t, h), (tail(Sr.End(t), Fs.Saves(z, w), cs, N.Prog.two(g), f, ({==}, ({==}, Unit{})), h),
    Equal.sym(MB(), Mm.Buffers.at(Sr.Last(cs, t), 3), Mm.Buffers.at(cs, 3), Sr.last.other(cs, t, 3, {==})))))

# the answer with p pages for the buffer a
def more.on(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +v: Mm.Buffers, +cs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +t: U32, +f: A.Fits(N.Prog.two(g)), +h: S.View.of(cs, 0n, N.Prog.two(g), v), +a: U32, +o1: {U32.is_eq(0, a) == False{} : Bool}, +o3: {U32.is_eq(3, a) == False{} : Bool}, +d: Mm.Buffer, +p: U32,
  w: On.Waits(g, fx, s, Sr.Last(Bh.Acts.do(Bh.More(a, d, p), cs), t))) -> Answer(Bh.Host.on(Some{Bh.Acts.do(Bh.More(a, d, p), cs)}, o, xs), g, fx, s, t, cs):
  +tw = N.Prog.two(g)
  +cs1 = Mm.Buffers.with(cs, a, Bh.Page(d, p))
  +c2 = Bh.Acts.do(Bh.More(a, d, p), cs)
  +h2 = {An.view(Bh.More(a, d, p), v, cs, tw, f, (o1, ({==}, Unit{})), h) : S.View.of(c2, 0n, tw, Bh.Acts.do(Bh.More(a, d, p), v))}
  (w, (two(Bh.Acts.do(Bh.More(a, d, p), v), c2, tw, f, t, h2), (tail(Sr.Pages(a, d, p, t), v, cs, tw, f, (o1, ({==}, ({==}, ({==}, Unit{})))), h),
    Equal.sym(MB(), Mm.Buffers.at(Sr.Last(c2, t), 3), Mm.Buffers.at(cs, 3), Equal.trans(MB(), Mm.Buffers.at(Sr.Last(c2, t), 3), Mm.Buffers.at(c2, 3), Mm.Buffers.at(cs, 3), Sr.last.other(c2, t, 3, {==}),
      Equal.trans(MB(), Mm.Buffers.at(c2, 3), Mm.Buffers.at(cs1, 3), Mm.Buffers.at(cs, 3), Bh.other(cs1, 4, p, 3, {==}), W.with.other(cs, a, Bh.Page(d, p), 3, o3)))))))

# the buffer c, which is not a, stays
def beside(+z: S.Cpu, +w: Mm.Buffers, +a: U32, +d: Mm.Buffer, +p: U32, +t: U32, +c: U32, +o: {U32.is_eq(c, 0) == False{} : Bool}, +n: {U32.is_eq(c, a) == False{} : Bool}) -> {Mm.Buffers.at(w, c) == Mm.Buffers.at(Sr.Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), c) : MB()}:
  +v = Fs.Saves(z, w)
  +v1 = Mm.Buffers.with(v, a, Bh.Page(d, p))
  +v2 = Bh.Acts.do(Bh.More(a, d, p), v)
  Equal.trans(MB(), Mm.Buffers.at(w, c), Mm.Buffers.at(v, c), Mm.Buffers.at(Sr.Last(v2, t), c), Fs.beside(z, w, c, o), Equal.sym(MB(), Mm.Buffers.at(Sr.Last(v2, t), c), Mm.Buffers.at(v, c), Equal.trans(MB(), Mm.Buffers.at(Sr.Last(v2, t), c), Mm.Buffers.at(v2, c), Mm.Buffers.at(v, c), Sr.last.other(v2, t, c, o),
    Equal.trans(MB(), Mm.Buffers.at(v2, c), Mm.Buffers.at(v1, c), Mm.Buffers.at(v, c), Bh.other(v1, 4, p, c, o), W.with.other(v, a, Bh.Page(d, p), c, n)))))

def asked(+z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +tw: Nat, +f: A.Fits(tw), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, tw, Fs.Saves(z, w)), +a: U32, c3: S.Control.is(w, 3, a)) -> {Sv.Spirv.control(cs, 3) == a : U32}:
  Bh.control(cs, 3, a, A.view.read(Fs.Saves(z, w), cs, tw, 3, a, f, h, Fs.moved(z, w, 3, a, Fs.near(z, w, 3, {==}, {==}, {==}, {==}, {==}, g5), c3)))

# how many pages the program asked for
def many.of(+z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +tw: Nat, +f: A.Fits(tw), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, tw, Fs.Saves(z, w)), r: Sigma<&2, &2, U32, x => {Me.Read(Fs.Saves(z, w), 0, 4) == Some{x} : Mu()}>) -> S.Control.is(w, 4, Sv.Spirv.control(cs, 4)):
  (+x, +e) = r
  %Equal.sym(U32, Sv.Spirv.control(cs, 4), x, Bh.control(cs, 4, x, A.view.read(Fs.Saves(z, w), cs, tw, 4, x, f, h, e))) : S.Control.is(w, 4, _)
  Equal.trans(Mu(), Me.Read(w, 0, 4), Me.Read(Fs.Saves(z, w), 0, 4), Some{x}, Fs.near(z, w, 4, {==}, {==}, {==}, {==}, {==}, g5), e)

def many(+z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +tw: Nat, +f: A.Fits(tw), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, tw, Fs.Saves(z, w))) -> S.Control.is(w, 4, Sv.Spirv.control(cs, 4)):
  many.of(z, w, cs, tw, f, g5, h, A.some.in(Mm.Buffers.at(Fs.Saves(z, w), 0), 4, A.in.view(Fs.Saves(z, w), cs, tw, 4, {==}, f, h)))

def few(+d: Mm.Buffer, +x: Maybe<&2, Nat>, +n: U32, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), hp: Up.Paged(Mm.Buffer.size(d))) -> S.Yes(U32.is_lt(Bh.Grown(x, n, most, d), 65536)):
  (l, _) = hp
  K.p2.snd({U32.is_le(Sv.Spirv.pages(d), Bh.Grown(x, n, most, d)) == True{} : Bool}, S.Yes(U32.is_lt(Bh.Grown(x, n, most, d), 65536)), Bt.grown.ge.lt(x, Sv.Spirv.pages(d), n, most, l, hm))

def no.less(+d: Mm.Buffer, +x: Maybe<&2, Nat>, +n: U32, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), hp: Up.Paged(Mm.Buffer.size(d))) -> S.Yes(U32.is_le(Sv.Spirv.pages(d), Bh.Grown(x, n, most, d))):
  (l, _) = hp
  K.p2.fst({U32.is_le(Sv.Spirv.pages(d), Bh.Grown(x, n, most, d)) == True{} : Bool}, S.Yes(U32.is_lt(Bh.Grown(x, n, most, d), 65536)), Bt.grown.ge.lt(x, Sv.Spirv.pages(d), n, most, l, hm))

# the arrays got longer, and the memory did not
def same.memory(+w: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffer, +p: U32, +ed: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : MB()}, +hp: Up.Paged(Mm.Buffer.size(d))) -> N.Pages.known(w, u):
  (Sv.Spirv.pages(d), (Sv.Spirv.pages(d), ((Sr.pages.of(w, 1, d, ed, hp), Sr.pages.of(u, 1, d, Equal.trans(MB(), Mm.Buffers.at(u, 1), Mm.Buffers.at(w, 1), Some{d}, Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), e), ed), hp)), (Bt.u32.le.refl(Sv.Spirv.pages(d)), Inl{{==}}))))

def same.served(+w: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : MB()}, +hp: Up.Paged(Mm.Buffer.size(d)), +pw: {Me.Read(u, 0, 34) == Me.Read(w, 0, 34) : Mu()}) -> N.Served.memory(w, u):
  (Sv.Spirv.pages(d), (Sv.Spirv.pages(d), ((Sr.pages.of(w, 1, d, ed, hp), Sr.pages.of(u, 1, d, Equal.trans(MB(), Mm.Buffers.at(u, 1), Mm.Buffers.at(w, 1), Some{d}, Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), e), ed), hp)), Inl{({==}, Inl{pw})})))

def le(+d: Mm.Buffer, +x: Maybe<&2, Nat>, +n: U32, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +hp: Up.Paged(Mm.Buffer.size(d))) -> Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(Bh.Grown(x, n, most, d), 16384))):
  K.p2.fst(Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(Bh.Grown(x, n, most, d), 16384))), Up.Paged(U32.mul(Bh.Grown(x, n, most, d), 16384)), Pg.grown(x, Mm.Buffer.size(d), n, most, hp, hm))

def Four(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +cs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32, +t: U32) -> Data:
  Answer(Bh.Host.does(4n, cs, o, xs, x, most), g, fx, s, t, cs)

def memory(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32, +t: U32, +f: A.Fits(N.Prog.two(g)), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, N.Prog.two(g), Fs.Saves(z, w)), +st: S.Control.is(w, 0, 4), +c5: S.Control.is(w, 5, 0), +c3: S.Control.is(w, 3, 1),
  +hm: S.Yes(U32.is_lt(most, 65536)), +n1: U32, +n2: U32, +s1: {W.Size(w, 1) == Some{n1} : Mu()}, +s2: {W.Size(w, 2) == Some{n2} : Mu()}, +e1: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(cs, 1) : MB()}, +d: Mm.Buffer, +ed: {Mm.Buffers.at(cs, 1) == Some{d} : MB()}, +hp: Up.Paged(Mm.Buffer.size(d)), n: Ca.Stands(g, fx, s, z, w)) -> Four(g, fx, s, cs, o, xs, x, most, t):
  +q = Sv.Spirv.control(cs, 4)
  +p = Bh.Grown(x, q, most, d)
  %Equal.sym(U32, Sv.Spirv.control(cs, 3), 1, asked(z, w, cs, N.Prog.two(g), f, g5, h, 1, c3)) : Answer(Bh.Host.on(Sv.Spirv.grow(cs, _, q, x, most), o, xs), g, fx, s, t, cs)
  %Equal.sym(MS(), Sv.Spirv.grow(cs, 1, q, x, most), Some{Bh.Acts.do(Bh.More(1, d, p), cs)}, Bh.grow.root(cs, d, q, x, most, ed)) : Answer(Bh.Host.on(_, o, xs), g, fx, s, t, cs)
  more.on(g, fx, s, Fs.Saves(z, w), cs, o, xs, t, f, h, 1, {==}, {==}, d, p, Sr.more(g, fx, s, z, w, cs, t, f, g5, h, 1, {==}, {==}, {==}, Inl{{==}}, d, p, Equal.trans(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(cs, 1), Some{d}, e1, ed), le(d, x, q, most, hm, hp), hp, q, many(z, w, cs, N.Prog.two(g), f, g5, h), few(d, x, q, most, hm, hp), Gn.grown(x, Sv.Spirv.pages(d), q, most), +pa => +pw => ((Sv.Spirv.pages(d), (p, ((Sr.pages.of(w, 1, d, Equal.trans(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(cs, 1), Some{d}, e1, ed), hp), pa), (no.less(d, x, q, most, hm, hp), Inr{Inr{Inr{((st, c3), pw)}}})))), (Sv.Spirv.pages(d), (p, ((Sr.pages.of(w, 1, d, Equal.trans(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(cs, 1), Some{d}, e1, ed), hp), pa), Inr{(no.less(d, x, q, most, hm, hp), Inr{((st, c3), pw)})})))), st, c5, c3, n1, n2, s1, s2, y => (y, Inl{beside(z, w, 1, d, p, t, 2, {==}, {==})}), Inr{beside(z, w, 1, d, p, t, 2, {==}, {==})}, n))

def arrays(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32, +t: U32, +f: A.Fits(N.Prog.two(g)), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, N.Prog.two(g), Fs.Saves(z, w)), +st: S.Control.is(w, 0, 4), +c5: S.Control.is(w, 5, 0), +c3: S.Control.is(w, 3, 2),
  +hm: S.Yes(U32.is_lt(most, 65536)), +n1: U32, +n2: U32, +s1: {W.Size(w, 1) == Some{n1} : Mu()}, +s2: {W.Size(w, 2) == Some{n2} : Mu()}, +e2: {Mm.Buffers.at(w, 2) == Mm.Buffers.at(cs, 2) : MB()}, +d: Mm.Buffer, +ed: {Mm.Buffers.at(cs, 2) == Some{d} : MB()}, +hp: Up.Paged(Mm.Buffer.size(d)), +dm: Mm.Buffer, +em: {Mm.Buffers.at(w, 1) == Some{dm} : MB()}, +hm1: Up.Paged(Mm.Buffer.size(dm)), n: Ca.Stands(g, fx, s, z, w)) -> Four(g, fx, s, cs, o, xs, x, most, t):
  +q = Sv.Spirv.control(cs, 4)
  +p = Bh.Grown(x, q, most, d)
  %Equal.sym(U32, Sv.Spirv.control(cs, 3), 2, asked(z, w, cs, N.Prog.two(g), f, g5, h, 2, c3)) : Answer(Bh.Host.on(Sv.Spirv.grow(cs, _, q, x, most), o, xs), g, fx, s, t, cs)
  %Equal.sym(MS(), Sv.Spirv.grow(cs, 2, q, x, most), Some{Bh.Acts.do(Bh.More(2, d, p), cs)}, grow.arrays(cs, d, q, x, most, ed)) : Answer(Bh.Host.on(_, o, xs), g, fx, s, t, cs)
  more.on(g, fx, s, Fs.Saves(z, w), cs, o, xs, t, f, h, 2, {==}, {==}, d, p, Sr.more(g, fx, s, z, w, cs, t, f, g5, h, 2, {==}, {==}, {==}, Inr{{==}}, d, p, Equal.trans(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(cs, 2), Some{d}, e2, ed), le(d, x, q, most, hm, hp), hp, q, many(z, w, cs, N.Prog.two(g), f, g5, h), few(d, x, q, most, hm, hp), Gn.grown(x, Sv.Spirv.pages(d), q, most), pa => +pw => (same.memory(w, Sr.Last(Bh.Acts.do(Bh.More(2, d, p), Fs.Saves(z, w)), t), dm, p, em, beside(z, w, 2, d, p, t, 1, {==}, {==}), hm1), same.served(w, Sr.Last(Bh.Acts.do(Bh.More(2, d, p), Fs.Saves(z, w)), t), dm, em, beside(z, w, 2, d, p, t, 1, {==}, {==}), hm1, pw)), st, c5, c3, n1, n2, s1, s2, y => (Inl{beside(z, w, 2, d, p, t, 1, {==}, {==})}, y), Inl{{==}}, n))

# The law
# -------

# a buffer of whole pages is there
def There(+cs: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(Mm.Buffer, d => Gc.And({Mm.Buffers.at(cs, b) == Some{d} : MB()}, Up.Paged(Mm.Buffer.size(d))))

def there.of(m: MB(), +n: U32, h: {W.Size.of(m) == Some{n} : Mu()}, p: Up.Paged(n)) -> Hp.Ex(Mm.Buffer, d => Gc.And({m == Some{d} : MB()}, Up.Paged(Mm.Buffer.size(d)))):
  match m h:
    case None{} e:
      K.none.some(U32, Hp.Ex(Mm.Buffer, d => Gc.And({None{} == Some{d} : MB()}, Up.Paged(Mm.Buffer.size(d)))), n, e)
    case Some{+d} e:
      (d, ({==}, (%Equal.sym(U32, Mm.Buffer.size(d), n, K.some.inj(U32, Mm.Buffer.size(d), n, e)) : Up.Paged(_); p)))

def there(+cs: Mm.Buffers, +b: U32, h: M.Whole(cs, b)) -> There(cs, b):
  (+n, (s, p)) = h
  there.of(Mm.Buffers.at(cs, b), n, s, p)

def pages.of(+q: U32, +w: Mm.Buffers, h: Ca.Pages(q, w)) -> Ca.Grows(q, w):
  (_, a) = h
  a

def four(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32, +t: U32, +f: A.Fits(N.Prog.two(g)), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, N.Prog.two(g), Fs.Saves(z, w)), +st: S.Control.is(w, 0, 4), pg: Ca.Grows(4, w),
  +hm: S.Yes(U32.is_lt(most, 65536)), +n1: U32, +n2: U32, +s1: {W.Size(w, 1) == Some{n1} : Mu()}, +s2: {W.Size(w, 2) == Some{n2} : Mu()}, +e1: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(cs, 1) : MB()}, +e2: {Mm.Buffers.at(w, 2) == Mm.Buffers.at(cs, 2) : MB()}, m1: There(cs, 1), m2: There(cs, 2), n: Ca.Stands(g, fx, s, z, w)) -> Four(g, fx, s, cs, o, xs, x, most, t):
  match pg m1 m2:
    case Inl{e} _ _:
      K.ft(Four(g, fx, s, cs, o, xs, x, most, t), e)
    case Inr{Tuple{+c5, Tuple{+b, Tuple{+c3, Inl{+e}}}}} Tuple{+d, Tuple{+ed, +hp}} _:
      memory(g, fx, s, z, w, cs, o, xs, x, most, t, f, g5, h, st, c5, (%e : S.Control.is(w, 3, _); c3), hm, n1, n2, s1, s2, e1, d, ed, hp, n)
    case Inr{Tuple{+c5, Tuple{+b, Tuple{+c3, Inr{+e}}}}} Tuple{+dm, Tuple{+em, +hq}} Tuple{+d, Tuple{+ed, +hp}}:
      arrays(g, fx, s, z, w, cs, o, xs, x, most, t, f, g5, h, st, c5, (%e : S.Control.is(w, 3, _); c3), hm, n1, n2, s1, s2, e2, d, ed, hp, dm, Equal.trans(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(cs, 1), Some{dm}, e1, em), hq, n)

def status(+cs: Mm.Buffers, +q: U32, h: S.Control.is(cs, 0, q)) -> {B.Status(cs) == U32.to_nat(q) : Nat}:
  Equal.cong(U32, Nat, y => U32.to_nat(y), Sv.Spirv.control(cs, 0), q, Bh.control(cs, 0, q, h))

# the status that the host reads is that of w
def is.status(+z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +tw: Nat, +f: A.Fits(tw), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, tw, Fs.Saves(z, w)), +q: U32, +n: Nat, st: S.Control.is(w, 0, q), e: {B.Status(cs) == n : Nat}) -> {q == U32.from_nat(n) : U32}:
  +c = A.view.read(Fs.Saves(z, w), cs, tw, 0, q, f, h, Fs.moved(z, w, 0, q, Fs.near(z, w, 0, {==}, {==}, {==}, {==}, {==}, g5), st))
  Equal.trans(U32, q, U32.from_nat(U32.to_nat(q)), U32.from_nat(n), Equal.sym(U32, U32.from_nat(U32.to_nat(q)), q, Na.from.to(q)), Equal.cong(Nat, U32, y => U32.from_nat(y), U32.to_nat(q), n, Equal.trans(Nat, U32.to_nat(q), B.Status(cs), n, Equal.sym(Nat, B.Status(cs), U32.to_nat(q), status(cs, q, c)), e)))

# the status is 0 or 4
def Asks(+n: Nat) -> Data:
  Gc.Alt({n == 0n : Nat}, {n == 4n : Nat})

def of.status(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32, +t: U32, +f: A.Fits(N.Prog.two(g)), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, N.Prog.two(g), Fs.Saves(z, w)), +q: U32, +st: S.Control.is(w, 0, q), pg: Ca.Pages(q, w), +hm: S.Yes(U32.is_lt(most, 65536)), +n1: U32, +n2: U32, +s1: {W.Size(w, 1) == Some{n1} : Mu()}, +s2: {W.Size(w, 2) == Some{n2} : Mu()},
  +e1: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(cs, 1) : MB()}, +e2: {Mm.Buffers.at(w, 2) == Mm.Buffers.at(cs, 2) : MB()}, m1: There(cs, 1), m2: There(cs, 2), n: Ca.Stands(g, fx, s, z, w), a: Asks(B.Status(cs))) -> Answer(Bh.Host.does(B.Status(cs), cs, o, xs, x, most), g, fx, s, t, cs):
  match a:
    case Inl{+e}:
      %Equal.sym(Nat, B.Status(cs), 0n, e) : Answer(Bh.Host.does(_, cs, o, xs, x, most), g, fx, s, t, cs)
      none(g, fx, s, z, w, cs, o, xs, x, most, t, f, g5, h, (%is.status(z, w, cs, N.Prog.two(g), f, g5, h, q, 0n, st, e) : S.Control.is(w, 0, _); st), n1, n2, s1, s2, n)
    case Inr{+e}:
      +eq = {is.status(z, w, cs, N.Prog.two(g), f, g5, h, q, 4n, st, e) : {q == 4 : U32}}
      %Equal.sym(Nat, B.Status(cs), 4n, e) : Answer(Bh.Host.does(_, cs, o, xs, x, most), g, fx, s, t, cs)
      four(g, fx, s, z, w, cs, o, xs, x, most, t, f, g5, h, (%eq : S.Control.is(w, 0, _); st), pages.of(4, w, (%eq : Ca.Pages(_, w); pg)), hm, n1, n2, s1, s2, e1, e2, m1, m2, n)

def view.at(+v: Mm.Buffers, +cs: Mm.Buffers, +tw: Nat, h: S.View.of(cs, 0n, tw, v)) -> {Mm.Buffers.at(v, 1) == Mm.Buffers.at(cs, 1) : MB()}:
  (_, (_, (x, _))) = h
  x

def view.at2(+v: Mm.Buffers, +cs: Mm.Buffers, +tw: Nat, h: S.View.of(cs, 0n, tw, v)) -> {Mm.Buffers.at(v, 2) == Mm.Buffers.at(cs, 2) : MB()}:
  (_, (_, (_, (x, _)))) = h
  x

def halts(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c0: Mm.Buffers, +cs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32, +t: U32, +f: A.Fits(N.Prog.two(g)), +hm: S.Yes(U32.is_lt(most, 65536)), +m1: M.Whole(cs, 1), +m2: M.Whole(cs, 2), h: On.Halts(g, fx, s, c0, cs), a: Asks(B.Status(cs))) -> Answer(Bh.Host.does(B.Status(cs), cs, o, xs, x, most), g, fx, s, t, cs):
  (+n1, (+s1, _)) = m1
  (+n2, (+s2, _)) = m2
  (+z, (+w, (n, (+g5, (+vw, (_, (+q, (+st, pg)))))))) = h
  +e1 = {from.root(z, w, cs, 1, {==}, view.at(Fs.Saves(z, w), cs, N.Prog.two(g), vw)) : {Mm.Buffers.at(w, 1) == Mm.Buffers.at(cs, 1) : MB()}}
  +e2 = {from.root(z, w, cs, 2, {==}, view.at2(Fs.Saves(z, w), cs, N.Prog.two(g), vw)) : {Mm.Buffers.at(w, 2) == Mm.Buffers.at(cs, 2) : MB()}}
  of.status(g, fx, s, z, w, cs, o, xs, x, most, t, f, g5, vw, q, st, pg, hm, n1, n2, size.root(w, cs, 1, n1, e1, s1), size.root(w, cs, 2, n2, e2, s2), e1, e2, there(cs, 1, m1), there(cs, 2, m2), n, a)

# THE ANSWER OF THE HOST BEHIND A CALL. c0: the buffers before the dispatch, bs: after it. most: the most pages
def Serve.law() -> Type:
  @+g: N.Prog -> @+fx: Ss.Fix -> @+s: Fl.Step -> @+c0: Mm.Buffers -> @+bs: Mm.Buffers -> @+o: B.Says -> @+xs: Md.Bytes() -> @+x: Maybe<&2, Nat> -> @+most: U32 -> @+n: Nat -> A.Fits(N.Prog.two(g)) -> S.Yes(U32.is_lt(most, 65536)) -> M.Whole(Mm.Buffers.settle(bs), 1) -> M.Whole(Mm.Buffers.settle(bs), 2) ->
    On.Halts(g, fx, s, c0, Mm.Buffers.settle(bs)) -> Asks(B.Status(bs)) -> Keeps(B.Host.does(B.Status(bs), bs, o, xs, x, most, n), g, fx, s, U32.from_nat(n), Mm.Buffers.settle(bs))

# LAW
def serve() -> Serve.law():
  +g => +fx => +s => +c0 => +bs => +o => +xs => +x => +most => +n => +f => +hm => +m1 => +m2 => h => a =>
    (%Bh.does.again(B.Status(bs), bs, o, xs, x, most, n) : Keeps(_, g, fx, s, U32.from_nat(n), Mm.Buffers.settle(bs));
      keeps.of(Bh.Host.does(B.Status(bs), bs, o, xs, x, most), g, fx, s, n, Mm.Buffers.settle(bs), (%Bh.does.plain(B.Status(bs), bs, o, xs, x, most) : Answer(_, g, fx, s, U32.from_nat(n), Mm.Buffers.settle(bs));
        (%Bh.status.plain(bs) : Answer(Bh.Host.does(_, Mm.Buffers.settle(bs), o, xs, x, most), g, fx, s, U32.from_nat(n), Mm.Buffers.settle(bs));
          halts(g, fx, s, c0, Mm.Buffers.settle(bs), o, xs, x, most, U32.from_nat(n), f, hm, m1, m2, h, (%Equal.sym(Nat, B.Status(Mm.Buffers.settle(bs)), B.Status(bs), Bh.status.plain(bs)) : Asks(_); a))))))
