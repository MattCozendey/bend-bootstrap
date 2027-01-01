# X2: one dispatch of the first module, by the place of the program
# ================================================================
#
# LEMMA way: control has the slices of all lanes, and the program is before its first call (lanes_solo_first.bend). LEMMA behind: it is behind a call (lanes_solo_on.bend). Out: the first lane ends the dispatch, and the program is at fewer steps
# before its call, or behind it. ./lanes_x2_early.bend is for a control without these slices.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_first_rest.bend as Fr
import ../../Machine/proofs/sizes_kept.bend as Sk
import ../../Machine/proofs/together_marks.bend as Mz
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_first.bend as Fi
import ./lanes_boots.bend as Br
import ./lanes_boots_act.bend as A
import ./lanes_main.bend as Mn
import ./lanes_solo_host.bend as Sh
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_on.bend as Son
import ./lanes_solo_state.bend as Sst
import ./lanes_x2.bend as X
import ./lanes_x2_over.bend as Ov

def MU() -> Data:
  Maybe<&2, U32>

# what a dispatch says of itself does not need the buffers before it
def tail(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +cs: Mm.Buffers, +u: Mm.Buffers, h: Son.Halts(g, q, s, cs, u)) -> Fr.Tail(N.Prog.two(g), cs, u):
  (_, (_, (_, (_, (_, (t, _)))))) = h
  t

def halts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +cs: Mm.Buffers, +u: Mm.Buffers, h: Son.Halts(g, q, s, cs, u)) -> Son.Halts(g, q, s, u, u):
  (y, (w, (a, (b, (c, (_, r)))))) = h
  (y, (w, (a, (b, (c, (Son.tail.refl(N.Prog.two(g), u), r))))))

def gives(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +has: {o == Br.Says.has{} : Br.Says}, +wd: Ov.Wide(N.Prog.two(X.Fixed.g(z)), cs), +u0: Mm.Buffers, +five: S.Control.is(u0, 5, 0), h: Son.Stood(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, u0)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  (+ws, (+u, (+e, (+a, +wi)))) = h
  +t = {tail(X.Fixed.g(z), X.Fixed.x(z), s, cs, u, a) : Fr.Tail(N.Prog.two(X.Fixed.g(z)), cs, u)}
  (ws, (u, (e, Inr{Inl{(has, (halts(X.Fixed.g(z), X.Fixed.x(z), s, cs, u, a), (Son.five(u0, u, wi, five), Inl{Ov.wide(N.Prog.two(X.Fixed.g(z)), cs, u, Ov.sizes(m, cs, ws, u, e), t, wd)})))}})))

def came.has(+o: Br.Says, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, h: Fs.Comes(o, g, q, s, 0, 1n, m, cs)) -> {o == Br.Says.has{} : Br.Says} & Fs.Comes(o, g, q, s, 0, 1n, m, cs):
  (+ws, (+y, (+v, (+u, (+i, (+n, ((e, (a, (c, (d, (f, (+has, p)))))), x))))))) = h
  (has, (ws, (y, (v, (u, (i, (n, ((e, (a, (c, (d, (f, (has, p)))))), x))))))))

def arrays(+z: X.Fixed, +cs: Mm.Buffers, h: Ov.Sized(z, cs)) -> Mn.Whole(cs, 2):
  ((_, a), _) = h
  a

# the call is open at the end of the dispatch, or the turn ended
def lasts(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +u: Mm.Buffers, +sz: Ov.Sized(z, cs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +wd: Ov.Wide(N.Prog.two(X.Fixed.g(z)), cs), +has: {o == Br.Says.has{} : Br.Says}, lw: Ov.Ends.way(z, s, xs), +five: S.Control.is(u, 5, 0), h: Son.Lasts(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, u)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match h:
    case Inl{x}:
      gives(z, b, k, o, s, xs, m, cs, has, wd, u, five, x)
    case Inr{p}:
      Ov.past.way(z, b, k, o, s, xs, m, cs, u, fw, has, wd, five, sz, lw, p)

def lasts.of(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +sz: Ov.Sized(z, cs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +wd: Ov.Wide(N.Prog.two(X.Fixed.g(z)), cs), +has: {o == Br.Says.has{} : Br.Says}, lw: Ov.Ends(z, s, xs), h: Sigma<Mm.Buffers, u => S.Control.is(u, 5, 0) & Son.Lasts(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, u)>) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  (w, _) = lw
  (+u, (+five, x)) = h
  lasts(z, b, k, o, s, xs, m, cs, u, sz, fw, wd, has, w, five, x)

def came(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: Br.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +wd: Ov.Wide(N.Prog.two(X.Fixed.g(z)), cs),
  h: {o == Br.Says.has{} : Br.Says} & Fs.Comes(o, X.Fixed.g(z), X.Fixed.x(z), s, 0, 1n, m, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  (+has, r) = h
  lasts.of(z, b, k, o, s, xs, m, cs, sz, fw, wd, has, lw(has), Son.comes(o, X.Fixed.g(z), X.Fixed.x(z), s, 0, 1n, m, cs, uses, co, arrays(z, cs, sz), fw, r))

def way.of(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, uses: @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s), +co: Br.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +wd: Ov.Wide(N.Prog.two(X.Fixed.g(z)), cs),
  h: Either<Fs.Ends(k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, 0, 1n, xs, m, cs), Fs.Comes(o, X.Fixed.g(z), X.Fixed.x(z), s, 0, 1n, m, cs)>) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match h:
    case Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+e, +t}, Tuple{+j, Tuple{le, x}}}}}}:
      (ws, (u, (e, Inl{(j, (le, Inl{(Ov.wide(N.Prog.two(X.Fixed.g(z)), cs, u, Ov.sizes(m, cs, ws, u, e), t, wd), x)}))})))
    case Inr{c}:
      came(z, b, k, o, s, xs, m, cs, uses, co, sz, lw, fw, wd, came.has(o, X.Fixed.g(z), X.Fixed.x(z), s, m, cs, c))

# LEMMA. n: the turns after the first one, as the host wrote them
def way(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +n: U32, uses: @+i: Nat -> Ca.Uses(i, X.Fixed.g(z), X.Fixed.x(z), s), +co: Br.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +le: Gc.Le(1n+U32.to_nat(n), m), r2: S.Control.is(cs, 2, n),
  r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(X.Fixed.g(z)))} : MU()}, +wd: Ov.Wide(N.Prog.two(X.Fixed.g(z)), cs), h: Sh.Body(k, o, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, xs, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  way.of(z, b, k, o, s, xs, m, cs, uses, co, sz, lw, fw, wd, Fs.first()(k)(X.Fixed.driver(z))(o)(X.Fixed.g(z))(X.Fixed.x(z))(s)(0)(1n)(xs)(cs)(n)(m)(le)(r2)(r4)(h))

# control is as before the dispatch, for the module of many lanes, when u0 is from some time in it, and its word Ca.Wide was the one of cs
def unused(+b: Bool, +g: N.Prog, +cs: Mm.Buffers, +u: Mm.Buffers, +e: {W.Size(u, 0) == W.Size(cs, 0) : MU()}, +t: Fr.Tail(N.Prog.two(g), cs, u), +wi: Ca.Wide(cs, u), h: X.Unused(b, g, cs)) -> X.Unused(b, g, u):
  match h:
    case Tuple{five, Inl{w}}:
      (Son.five(cs, u, wi, five), Inl{Ov.wide(N.Prog.two(g), cs, u, e, t, w)})
    case Tuple{five, Inr{Tuple{Tuple{z, f}, bl}}}:
      (Son.five(cs, u, wi, five), Inr{((Son.wide.zero(cs, u, wi, z), f), Ov.blanks(g, False{}, cs, u, e, bl))})

def stood(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +has: {o == Br.Says.has{} : Br.Says}, +un: X.Unused(b, X.Fixed.g(z), cs), h: Son.Stood(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  (+ws, (+u, (+e, (+a, +wi)))) = h
  +t = {tail(X.Fixed.g(z), X.Fixed.x(z), s, cs, u, a) : Fr.Tail(N.Prog.two(X.Fixed.g(z)), cs, u)}
  (ws, (u, (e, Inr{Inl{(has, (halts(X.Fixed.g(z), X.Fixed.x(z), s, cs, u, a), unused(b, X.Fixed.g(z), cs, u, Ov.sizes(m, cs, ws, u, e), t, wi, un)))}})))

def over(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +has: {o == Br.Says.has{} : Br.Says}, +sz: Ov.Sized(z, cs), lw: Ov.Ends(z, s, xs), un: X.Unused(b, X.Fixed.g(z), cs), h: Son.Passes(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match lw un:
    case Tuple{w, _} Tuple{five, Inl{wd}}:
      Ov.past.way(z, b, k, o, s, xs, m, cs, cs, fw, has, wd, five, sz, w, h)
    case Tuple{_, e} Tuple{five, Inr{Tuple{Tuple{wi, f}, bl}}}:
      Ov.past.early(z, b, k, o, s, xs, m, cs, cs, fw, has, False{}, bl, f, wi, five, {==}, sz, e, h)

def behind.of(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +has: {o == Br.Says.has{} : Br.Says}, +sz: Ov.Sized(z, cs), lw: Ov.Ends(z, s, xs), +un: X.Unused(b, X.Fixed.g(z), cs), h: Son.Lasts(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  match h:
    case Inl{x}:
      stood(z, b, k, o, s, xs, m, cs, has, un, x)
    case Inr{p}:
      over(z, b, k, o, s, xs, m, cs, fw, has, sz, lw, un, p)

# LEMMA
def behind(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +n: U32, uses: @+i: Nat -> Ca.Uses(i, X.Fixed.g(z), X.Fixed.x(z), s), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +le: Gc.Le(1n+U32.to_nat(n), m), r2: S.Control.is(cs, 2, n),
  r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(X.Fixed.g(z)))} : MU()}, +has: {o == Br.Says.has{} : Br.Says}, h: X.Behind(True{}, b, X.Fixed.g(z), X.Fixed.x(z), s, cs)) -> Ov.Out(z, b, k, o, s, xs, m, cs):
  (w, +un) = h
  behind.of(z, b, k, o, s, xs, m, cs, fw, has, sz, lw(has), un, Son.starts(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, n, uses, fw, le, r2, r4, w))
