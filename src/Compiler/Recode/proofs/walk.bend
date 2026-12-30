# recode: the walk along both codes
# ================================
#
# When Same.code takes d for c, d goes as c.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./twin.bend as Js
import ./know.bend as Kn
import ./eq.bend as Q
import ./run.bend as Rn
import ./step.bend as St
import ./ins.bend as In
import ./is.bend as Is
import ./state.bend as Sa
import ./next.bend as Nx
import ../../Select/proofs/join_got.bend as G
import ./near.bend as Nr
import ./wrap.bend as Wr
import ./write.bend as Wt
import ./pick.bend as Pk
import ./end.bend as En
import ./last.bend as La
import ../../Names/proof.bend as Np
import ../../Native/proofs/same.bend as Sam

# Instructions
# ------------

def sp2(+a: Bool, -b: Bool, -R: Type, +h: Q.T(a && b), k: @+ha: Q.T(a) -> @+hb: Q.T(b) -> R) -> R:
  k(K.and.l(a, b, h), K.and.r(a, b, h))

def sp3(+a: Bool, +b: Bool, -c: Bool, -R: Type, +h: Q.T(a && (b && c)), k: @+ha: Q.T(a) -> @+hb: Q.T(b) -> @+hc: Q.T(c) -> R) -> R:
  sp2(b, c, R, K.and.r(a, b && c, h), +hb => +hc => k(K.and.l(a, b && c, h), hb, hc))

def sp4(+a: Bool, +b: Bool, +c: Bool, -d: Bool, -R: Type, +h: Q.T(a && (b && (c && d))), k: @+ha: Q.T(a) -> @+hb: Q.T(b) -> @+hc: Q.T(c) -> @+hd: Q.T(d) -> R) -> R:
  sp3(b, c, d, R, K.and.r(a, b && (c && d), h), +hb => +hc => +hd => k(K.and.l(a, b && (c && d), h), hb, hc, hd))

def kh(+ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +h: Q.T(Rc.Atom.is(ls, a, a1))) -> Kn.Held(e, a, g, a1):
  Kn.held(ls, a, a1, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), h)

def i.push(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +f: Nt.Fn, +l: Y.Atms(), +c: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), +h: Q.T(Rc.Is.push(ls, f, l, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.push{f, l, c}, e, F), St.At(d0, g, F)):
  sp2(Rc.Is.push(ls, f, l, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.push{f, l, c}, e, F), St.At(d0, g, F)), h, +hp => +hc0 =>
    Is.push(d0, ls, f, l, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.push{f, l, c}, e, F), St.At(D, g, F))), hp, +f1 => +l1 => +c2 => +t0 => hc =>
      sp2(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), Rn.Seg(p, St.At(Fl.Code.push{f, l, c}, e, F), St.At(Fl.Code.push{f1, l1, c2}, g, F)), t0, +tf => +tl =>
        %Sam.fn.eq(f, f1, tf) : Rn.Seg(p, St.At(Fl.Code.push{f, l, c}, e, F), St.At(Fl.Code.push{_, l1, c2}, g, F))
        In.push(p, ls, m, ks, e, g, F, inv, f, l, l1, c, c2, Kn.atoms(ls, l, l1, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), tl), Sa.go(p, c, c2, ls, m, ks, ihc, hc))))(hc0))

def i.open(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +c: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), +h: Q.T(Rc.Is.open(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.open{a, c}, e, F), St.At(d0, g, F)):
  sp2(Rc.Is.open(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), Rn.Seg(p, St.At(Fl.Code.open{a, c}, e, F), St.At(d0, g, F)), h, +hp => +hc0 =>
    Is.open(d0, ls, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.more(ls, 2n, m), 2n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.open{a, c}, e, F), St.At(D, g, F))), hp, +a1 => +c2 => +t0 => hc =>
      In.open(p, ls, m, ks, e, g, F, inv, a, a1, c, c2, kh(ls, m, ks, e, g, inv, a, a1, t0), Sa.go(p, c, c2, Rc.Levels.more(ls, 2n, m), 2n+m, ks, ihc, hc)))(hc0))

def i.split(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +q: Bool, +a: Fl.Atom, +c: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), +h: Q.T(Rc.Is.split(ls, q, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.split{q, a, c}, e, F), St.At(d0, g, F)):
  sp2(Rc.Is.split(ls, q, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), Rn.Seg(p, St.At(Fl.Code.split{q, a, c}, e, F), St.At(d0, g, F)), h, +hp => +hc0 =>
    Is.split(d0, ls, q, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.more(ls, 2n, m), 2n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.split{q, a, c}, e, F), St.At(D, g, F))), hp, +q1 => +a1 => +c2 => +t0 => hc =>
      sp2(Nt.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a1), Rn.Seg(p, St.At(Fl.Code.split{q, a, c}, e, F), St.At(Fl.Code.split{q1, a1, c2}, g, F)), t0, +tq => +ta =>
        %Q.bool.eq(q, q1, tq) : Rn.Seg(p, St.At(Fl.Code.split{q, a, c}, e, F), St.At(Fl.Code.split{_, a1, c2}, g, F))
        In.split(p, ls, m, ks, e, g, F, inv, q, a, a1, c, c2, kh(ls, m, ks, e, g, inv, a, a1, ta), Sa.go(p, c, c2, Rc.Levels.more(ls, 2n, m), 2n+m, ks, ihc, hc))))(hc0))

def i.unpair(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +c: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), +h: Q.T(Rc.Is.unpair(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.unpair{a, c}, e, F), St.At(d0, g, F)):
  sp2(Rc.Is.unpair(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks), Rn.Seg(p, St.At(Fl.Code.unpair{a, c}, e, F), St.At(d0, g, F)), h, +hp => +hc0 =>
    Is.unpair(d0, ls, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.more(ls, 3n, m), 3n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.unpair{a, c}, e, F), St.At(D, g, F))), hp, +a1 => +c2 => +t0 => hc =>
      In.unpair(p, ls, m, ks, e, g, F, inv, a, a1, c, c2, kh(ls, m, ks, e, g, inv, a, a1, t0), Sa.go(p, c, c2, Rc.Levels.more(ls, 3n, m), 3n+m, ks, ihc, hc)))(hc0))

def i.pair(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +q: Bool, +a: Fl.Atom, +c: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), +h: Q.T(Rc.Is.pair(ls, q, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.pair{q, a, c}, e, F), St.At(d0, g, F)):
  sp2(Rc.Is.pair(ls, q, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), Rn.Seg(p, St.At(Fl.Code.pair{q, a, c}, e, F), St.At(d0, g, F)), h, +hp => +hc0 =>
    Is.pair(d0, ls, q, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.more(ls, 2n, m), 2n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.pair{q, a, c}, e, F), St.At(D, g, F))), hp, +q1 => +a1 => +c2 => +t0 => hc =>
      sp2(Nt.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a1), Rn.Seg(p, St.At(Fl.Code.pair{q, a, c}, e, F), St.At(Fl.Code.pair{q1, a1, c2}, g, F)), t0, +tq => +ta =>
        %Q.bool.eq(q, q1, tq) : Rn.Seg(p, St.At(Fl.Code.pair{q, a, c}, e, F), St.At(Fl.Code.pair{_, a1, c2}, g, F))
        In.pair(p, ls, m, ks, e, g, F, inv, q, a, a1, c, c2, kh(ls, m, ks, e, g, inv, a, a1, ta), Sa.go(p, c, c2, Rc.Levels.more(ls, 2n, m), 2n+m, ks, ihc, hc))))(hc0))

def i.data(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +c: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), +h: Q.T(Rc.Is.data(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.data{a, c}, e, F), St.At(d0, g, F)):
  sp2(Rc.Is.data(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.data{a, c}, e, F), St.At(d0, g, F)), h, +hp => +hc0 =>
    Is.data(d0, ls, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.data{a, c}, e, F), St.At(D, g, F))), hp, +a1 => +c2 => +t0 => hc =>
      In.data(p, ls, m, ks, e, g, F, inv, a, a1, c, c2, kh(ls, m, ks, e, g, inv, a, a1, t0), Sa.go(p, c, c2, ls, m, ks, ihc, hc)))(hc0))

def i.rfl(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +c: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), +h: Q.T(Rc.Is.rfl(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.rfl{a, c}, e, F), St.At(d0, g, F)):
  sp2(Rc.Is.rfl(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.rfl{a, c}, e, F), St.At(d0, g, F)), h, +hp => +hc0 =>
    Is.rfl(d0, ls, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.rfl{a, c}, e, F), St.At(D, g, F))), hp, +a1 => +c2 => +t0 => hc =>
      In.rfl(p, ls, m, ks, e, g, F, inv, a, a1, c, c2, kh(ls, m, ks, e, g, inv, a, a1, t0), Sa.go(p, c, c2, ls, m, ks, ihc, hc)))(hc0))

def i.mat(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +k: List<&2, Word(8n)>, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, d), +h: Q.T(Rc.Is.mat(ls, a, k, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks))))) -> Rn.Seg(p, St.At(Fl.Code.mat{a, k, c, d}, e, F), St.At(d0, g, F)):
  sp3(Rc.Is.mat(ls, a, k, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.mat{a, k, c, d}, e, F), St.At(d0, g, F)), h, +hp => +hc0 => +hd0 =>
    Is.mat(d0, ls, a, k, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), ls, m, ks)) -> @hd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.mat{a, k, c, d}, e, F), St.At(D, g, F))), hp, +a1 => +k1 => +c2 => +d2 => +t0 => hc => hd =>
      sp2(Rc.Atom.is(ls, a, a1), Sd.Name.is_eq(k, k1), Rn.Seg(p, St.At(Fl.Code.mat{a, k, c, d}, e, F), St.At(Fl.Code.mat{a1, k1, c2, d2}, g, F)), t0, +ta => +tk =>
        %Np.name.eq(k, k1, tk) : Rn.Seg(p, St.At(Fl.Code.mat{a, k, c, d}, e, F), St.At(Fl.Code.mat{a1, _, c2, d2}, g, F))
        In.mat(p, ls, m, ks, e, g, F, inv, a, a1, k, c, c2, d, d2, kh(ls, m, ks, e, g, inv, a, a1, ta), Sa.go(p, c, c2, ls, m, ks, ihc, hc), Sa.go(p, d, d2, ls, m, ks, ihd, hd))))(hc0)(hd0))

def i.norm(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +c: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), +h: Q.T(Rc.Is.norm(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.norm{a, c}, e, F), St.At(d0, g, F)):
  sp2(Rc.Is.norm(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rn.Seg(p, St.At(Fl.Code.norm{a, c}, e, F), St.At(d0, g, F)), h, +hp => +hc0 =>
    Is.norm(d0, ls, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.more(ls, 1n, m), 1n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.norm{a, c}, e, F), St.At(D, g, F))), hp, +a1 => +c2 => +t0 => hc =>
      In.norm(p, ls, m, ks, e, g, F, inv, a, a1, c, c2, kh(ls, m, ks, e, g, inv, a, a1, t0), Sa.go(p, c, c2, Rc.Levels.more(ls, 1n, m), 1n+m, ks, ihc, hc)))(hc0))

def i.arm(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +k: List<&2, Word(8n)>, +n0: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), iho: Sa.Ih(p, o), ihd: Sa.Ih(p, d), +h: Q.T(Rc.Is.arm(ls, a, k, n0, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks) && (Rc.Same.code(o, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.three(d0), ls, m, ks)))))) -> Rn.Seg(p, St.At(Fl.Code.arm{a, k, n0, c, o, d}, e, F), St.At(d0, g, F)):
  sp4(Rc.Is.arm(ls, a, k, n0, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks), Rc.Same.code(o, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.three(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.arm{a, k, n0, c, o, d}, e, F), St.At(d0, g, F)), h, +hp => +hc0 => +ho0 => +hd0 =>
    Is.arm(d0, ls, a, k, n0, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks)) -> @ho: Q.T(Rc.Same.code(o, Rc.Mode.same{}, Rc.Code.two(D), ls, m, ks)) -> @hd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.three(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.arm{a, k, n0, c, o, d}, e, F), St.At(D, g, F))), hp, +a1 => +k1 => +n01 => +c2 => +o2 => +d2 => +t0 => hc => ho => hd =>
      sp3(Rc.Atom.is(ls, a, a1), Sd.Name.is_eq(k, k1), Nat.is_eq(n0, n01), Rn.Seg(p, St.At(Fl.Code.arm{a, k, n0, c, o, d}, e, F), St.At(Fl.Code.arm{a1, k1, n01, c2, o2, d2}, g, F)), t0, +ta => +tk => +tn =>
        %Np.name.eq(k, k1, tk) : Rn.Seg(p, St.At(Fl.Code.arm{a, k, n0, c, o, d}, e, F), St.At(Fl.Code.arm{a1, _, n01, c2, o2, d2}, g, F))
        %K.eq.nat(n0, n01, tn) : Rn.Seg(p, St.At(Fl.Code.arm{a, k, n0, c, o, d}, e, F), St.At(Fl.Code.arm{a1, k, _, c2, o2, d2}, g, F))
        In.arm(p, ls, m, ks, e, g, F, inv, a, a1, k, n0, c, c2, o, o2, d, d2, kh(ls, m, ks, e, g, inv, a, a1, ta), Sa.go(p, c, c2, Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks, ihc, hc), Sa.go(p, o, o2, ls, m, ks, iho, ho), Sa.go(p, d, d2, ls, m, ks, ihd, hd))))(hc0)(ho0)(hd0))

def i.more(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, d), +h: Q.T(Rc.Is.more(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks))))) -> Rn.Seg(p, St.At(Fl.Code.more{a, c, d}, e, F), St.At(d0, g, F)):
  sp3(Rc.Is.more(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.more{a, c, d}, e, F), St.At(d0, g, F)), h, +hp => +hc0 => +hd0 =>
    Is.more(d0, ls, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), ls, m, ks)) -> @hd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.more{a, c, d}, e, F), St.At(D, g, F))), hp, +a1 => +c2 => +d2 => +t0 => hc => hd =>
      In.more(p, ls, m, ks, e, g, F, inv, a, a1, c, c2, d, d2, kh(ls, m, ks, e, g, inv, a, a1, t0), Sa.go(p, c, c2, ls, m, ks, ihc, hc), Sa.go(p, d, d2, ls, m, ks, ihd, hd)))(hc0)(hd0))

def i.num(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +t: Nt.Num, +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, d), +h: Q.T(Rc.Is.num(ls, t, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks))))) -> Rn.Seg(p, St.At(Fl.Code.num{t, a, c, d}, e, F), St.At(d0, g, F)):
  sp3(Rc.Is.num(ls, t, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.num{t, a, c, d}, e, F), St.At(d0, g, F)), h, +hp => +hc0 => +hd0 =>
    Is.num(d0, ls, t, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), ls, m, ks)) -> @hd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.num{t, a, c, d}, e, F), St.At(D, g, F))), hp, +t1 => +a1 => +c2 => +d2 => +t0 => hc => hd =>
      sp2(Nt.Num.is_eq(t, t1), Rc.Atom.is(ls, a, a1), Rn.Seg(p, St.At(Fl.Code.num{t, a, c, d}, e, F), St.At(Fl.Code.num{t1, a1, c2, d2}, g, F)), t0, +tt => +ta =>
        %Q.num.eq(t, t1, tt) : Rn.Seg(p, St.At(Fl.Code.num{t, a, c, d}, e, F), St.At(Fl.Code.num{_, a1, c2, d2}, g, F))
        In.num(p, ls, m, ks, e, g, F, inv, t, a, a1, c, c2, d, d2, kh(ls, m, ks, e, g, inv, a, a1, ta), Sa.go(p, c, c2, ls, m, ks, ihc, hc), Sa.go(p, d, d2, ls, m, ks, ihd, hd))))(hc0)(hd0))

def i.test(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, d), +h: Q.T(Rc.Is.test(ls, r, a, b, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks))))) -> Rn.Seg(p, St.At(Fl.Code.test{r, a, b, c, d}, e, F), St.At(d0, g, F)):
  sp3(Rc.Is.test(ls, r, a, b, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.test{r, a, b, c, d}, e, F), St.At(d0, g, F)), h, +hp => +hc0 => +hd0 =>
    Is.test(d0, ls, r, a, b, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), ls, m, ks)) -> @hd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.test{r, a, b, c, d}, e, F), St.At(D, g, F))), hp, +r1 => +a1 => +b1 => +c2 => +d2 => +t0 => hc => hd =>
      sp3(Rc.Rel.same(r, r1), Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), Rn.Seg(p, St.At(Fl.Code.test{r, a, b, c, d}, e, F), St.At(Fl.Code.test{r1, a1, b1, c2, d2}, g, F)), t0, +tr => +ta => +tb =>
        %Q.rel.eq(r, r1, tr) : Rn.Seg(p, St.At(Fl.Code.test{r, a, b, c, d}, e, F), St.At(Fl.Code.test{_, a1, b1, c2, d2}, g, F))
        In.test(p, ls, m, ks, e, g, F, inv, r, a, a1, b, b1, c, c2, d, d2, kh(ls, m, ks, e, g, inv, a, a1, ta), kh(ls, m, ks, e, g, inv, b, b1, tb), Sa.go(p, c, c2, ls, m, ks, ihc, hc), Sa.go(p, d, d2, ls, m, ks, ihd, hd))))(hc0)(hd0))

def i.at(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, d), +h: Q.T(Rc.Is.at(ls, a, b, b2, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks))))) -> Rn.Seg(p, St.At(Fl.Code.at{a, b, b2, c, d}, e, F), St.At(d0, g, F)):
  sp3(Rc.Is.at(ls, a, b, b2, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.at{a, b, b2, c, d}, e, F), St.At(d0, g, F)), h, +hp => +hc0 => +hd0 =>
    Is.at(d0, ls, a, b, b2, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.more(ls, 1n, m), 1n+m, ks)) -> @hd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.at{a, b, b2, c, d}, e, F), St.At(D, g, F))), hp, +a1 => +b1 => +b21 => +c2 => +d2 => +t0 => hc => hd =>
      sp3(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), Rc.Atom.is(ls, b2, b21), Rn.Seg(p, St.At(Fl.Code.at{a, b, b2, c, d}, e, F), St.At(Fl.Code.at{a1, b1, b21, c2, d2}, g, F)), t0, +ta => +tb => +tb2 =>
        In.at(p, ls, m, ks, e, g, F, inv, a, a1, b, b1, b2, b21, c, c2, d, d2, kh(ls, m, ks, e, g, inv, a, a1, ta), kh(ls, m, ks, e, g, inv, b, b1, tb), kh(ls, m, ks, e, g, inv, b2, b21, tb2), Sa.go(p, c, c2, Rc.Levels.more(ls, 1n, m), 1n+m, ks, ihc, hc), Sa.go(p, d, d2, ls, m, ks, ihd, hd))))(hc0)(hd0))

def i.put(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, d), +h: Q.T(Rc.Is.put(ls, a, b, b2, x, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks))))) -> Rn.Seg(p, St.At(Fl.Code.put{a, b, b2, x, c, d}, e, F), St.At(d0, g, F)):
  sp3(Rc.Is.put(ls, a, b, b2, x, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.put{a, b, b2, x, c, d}, e, F), St.At(d0, g, F)), h, +hp => +hc0 => +hd0 =>
    Is.put(d0, ls, a, b, b2, x, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.more(ls, 1n, m), 1n+m, ks)) -> @hd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.put{a, b, b2, x, c, d}, e, F), St.At(D, g, F))), hp, +a1 => +b1 => +b21 => +x1 => +c2 => +d2 => +t0 => hc => hd =>
      sp4(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), Rc.Atom.is(ls, b2, b21), Rc.Atom.is(ls, x, x1), Rn.Seg(p, St.At(Fl.Code.put{a, b, b2, x, c, d}, e, F), St.At(Fl.Code.put{a1, b1, b21, x1, c2, d2}, g, F)), t0, +ta => +tb => +tb2 => +tx =>
        In.put(p, ls, m, ks, e, g, F, inv, a, a1, b, b1, b2, b21, x, x1, c, c2, d, d2, kh(ls, m, ks, e, g, inv, a, a1, ta), kh(ls, m, ks, e, g, inv, b, b1, tb), kh(ls, m, ks, e, g, inv, b2, b21, tb2), kh(ls, m, ks, e, g, inv, x, x1, tx), Sa.go(p, c, c2, Rc.Levels.more(ls, 1n, m), 1n+m, ks, ihc, hc), Sa.go(p, d, d2, ls, m, ks, ihd, hd))))(hc0)(hd0))

def i.ret(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +ok: En.Ok(p), +a: Fl.Atom, +d0: Fl.Code, +h: Q.T(Rc.Is.ret(ls, a, d0))) -> Rn.Seg(p, St.At(Fl.Code.ret{a}, e, F), St.At(d0, g, F)):
  Is.ret(d0, ls, a, D => (Rn.Seg(p, St.At(Fl.Code.ret{a}, e, F), St.At(D, g, F))), h, +a1 => +t0 =>
    La.ret(p, ok, e, g, F, a, a1, In.hold(e, a, g, a1, kh(ls, m, ks, e, g, inv, a, a1, t0))))

def i.eval(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +ok: En.Ok(p), +a: Fl.Atom, +d0: Fl.Code, +h: Q.T(Rc.Is.eval(ls, a, d0))) -> Rn.Seg(p, St.At(Fl.Code.eval{a}, e, F), St.At(d0, g, F)):
  Is.eval(d0, ls, a, D => (Rn.Seg(p, St.At(Fl.Code.eval{a}, e, F), St.At(D, g, F))), h, +a1 => +t0 =>
    La.eval(p, ok, e, g, F, a, a1, In.hold(e, a, g, a1, kh(ls, m, ks, e, g, inv, a, a1, t0))))

def i.app(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +ok: En.Ok(p), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, +d0: Fl.Code, +h: Q.T(Rc.Is.app(ls, q, a, b, d0))) -> Rn.Seg(p, St.At(Fl.Code.app{q, a, b}, e, F), St.At(d0, g, F)):
  Is.app(d0, ls, q, a, b, D => (Rn.Seg(p, St.At(Fl.Code.app{q, a, b}, e, F), St.At(D, g, F))), h, +q1 => +a1 => +b1 => +t0 =>
    sp3(Nt.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), Rn.Seg(p, St.At(Fl.Code.app{q, a, b}, e, F), St.At(Fl.Code.app{q1, a1, b1}, g, F)), t0, +tq => +ta => +tb =>
      %Q.bool.eq(q, q1, tq) : Rn.Seg(p, St.At(Fl.Code.app{q, a, b}, e, F), St.At(Fl.Code.app{_, a1, b1}, g, F))
      La.app(p, ok, q, e, g, F, a, a1, b, b1, In.hold(e, a, g, a1, kh(ls, m, ks, e, g, inv, a, a1, ta)), In.hold(e, b, g, b1, kh(ls, m, ks, e, g, inv, b, b1, tb)))))

def i.apply(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +ok: En.Ok(p), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, +d0: Fl.Code, +h: Q.T(Rc.Is.apply(ls, q, a, b, d0))) -> Rn.Seg(p, St.At(Fl.Code.apply{q, a, b}, e, F), St.At(d0, g, F)):
  Is.apply(d0, ls, q, a, b, D => (Rn.Seg(p, St.At(Fl.Code.apply{q, a, b}, e, F), St.At(D, g, F))), h, +q1 => +a1 => +b1 => +t0 =>
    sp3(Nt.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), Rn.Seg(p, St.At(Fl.Code.apply{q, a, b}, e, F), St.At(Fl.Code.apply{q1, a1, b1}, g, F)), t0, +tq => +ta => +tb =>
      %Q.bool.eq(q, q1, tq) : Rn.Seg(p, St.At(Fl.Code.apply{q, a, b}, e, F), St.At(Fl.Code.apply{_, a1, b1}, g, F))
      La.apply(p, ok, q, e, g, F, a, a1, b, b1, In.hold(e, a, g, a1, kh(ls, m, ks, e, g, inv, a, a1, ta)), In.hold(e, b, g, b1, kh(ls, m, ks, e, g, inv, b, b1, tb)))))

def i.jump(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +d0: Fl.Code, +h: Q.T(Rc.Is.jump(ls, f, l, d0))) -> Rn.Seg(p, St.At(Fl.Code.jump{f, l}, e, F), St.At(d0, g, F)):
  Is.jump(d0, ls, f, l, D => (Rn.Seg(p, St.At(Fl.Code.jump{f, l}, e, F), St.At(D, g, F))), h, +f1 => +l1 => +t0 =>
    sp2(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), Rn.Seg(p, St.At(Fl.Code.jump{f, l}, e, F), St.At(Fl.Code.jump{f1, l1}, g, F)), t0, +tf => +tl =>
      %Sam.fn.eq(f, f1, tf) : Rn.Seg(p, St.At(Fl.Code.jump{f, l}, e, F), St.At(Fl.Code.jump{_, l1}, g, F))
      La.jump(p, ok, f, e, g, F, l, l1, Kn.atoms(ls, l, l1, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), tl))))

def i.min(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +ok: En.Ok(p), +a: Fl.Atom, +b: Fl.Atom, +d0: Fl.Code, +h: Q.T(Rc.Is.min(ls, a, b, d0))) -> Rn.Seg(p, St.At(Fl.Code.min{a, b}, e, F), St.At(d0, g, F)):
  Is.min(d0, ls, a, b, D => (Rn.Seg(p, St.At(Fl.Code.min{a, b}, e, F), St.At(D, g, F))), h, +a1 => +b1 => +t0 =>
    sp2(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), Rn.Seg(p, St.At(Fl.Code.min{a, b}, e, F), St.At(Fl.Code.min{a1, b1}, g, F)), t0, +ta => +tb =>
      La.min(p, ok, e, g, F, a, a1, b, b1, In.hold(e, a, g, a1, kh(ls, m, ks, e, g, inv, a, a1, ta)), In.hold(e, b, g, b1, kh(ls, m, ks, e, g, inv, b, b1, tb)))))

def i.stuck(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +d0: Fl.Code, +h: Q.T(Rc.Is.stuck(d0))) -> Rn.Seg(p, St.At(Fl.Code.stuck{}, e, F), St.At(d0, g, F)):
  Is.stuck(d0, D => (Rn.Seg(p, St.At(Fl.Code.stuck{}, e, F), St.At(D, g, F))), h, +t0 =>
    La.stuck(p, e, g, F))

def inv.op(+o1: Fl.Op, +x: Fl.Val, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +inv: Kn.Inv(ls, m, ks, e, g), +r: {Fl.Op.run(o1, g) == Some{x} : E.Mv()}) -> Kn.Inv(Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.more(ks, o1, m), Fl.Val.snoc(e, x), Fl.Val.snoc(g, x)):
  +j = {Kn.inv.one(x, ls, m, ks, e, g, inv) : Kn.Inv(Rc.Levels.add(ls, Some{m}), 1n+m, ks, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x))}
  (Kn.inv.len(Rc.Levels.add(ls, Some{m}), 1n+m, ks, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), j), (Kn.inv.ls(Rc.Levels.add(ls, Some{m}), 1n+m, ks, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), j),
    Kn.sees.more(o1, ks, m, Fl.Val.snoc(g, x), x, Y.op.ext(o1, g, Fl.Val.snoc(g, x), x, E.ext.snoc(g, x), r), G.at.level(g, x, m, Kn.inv.len(ls, m, ks, e, g, inv)), Kn.inv.ks(Rc.Levels.add(ls, Some{m}), 1n+m, ks, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), j))))

def i.op(z: Bool, +p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +o: Fl.Op, +c: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), +q: {Rc.Is.op(ls, o, d0) == z : Bool}, +h: Q.T(Rc.Bool.if(z, u => Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m)), u => Rc.Op.is_plain(o) && Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), St.At(d0, g, F)):
  match z:
    case True{}:
      Is.op(d0, ls, o, D => (@h1: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, D, m))) -> Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), St.At(D, g, F))), q, +o1 => +c2 => +t0 => +h1 =>
        In.op.both(p, o, o1, c, c2, e, g, F, Kn.op(ls, o, o1, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), t0), +x => +r => +r2 =>
          ihc(Rc.Mode.same{}, c2, Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.more(ks, o1, m), Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), F, St.At(c2, Fl.Val.snoc(g, x), F), h1, ({==}, inv.op(o1, x, ls, m, ks, e, g, inv, r2)))))(h)
    case False{}:
      In.op.old(p, o, c, e, F, St.At(d0, g, F), +x => +r =>
        ihc(Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks, Fl.Val.snoc(e, x), g, F, St.At(d0, g, F), K.and.r(Rc.Op.is_plain(o), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks), h), ({==}, Kn.inv.old(Rc.Seens.find(ks, ls, o), x, ls, m, ks, e, g, inv, Kn.find(ks, ls, o, e, g, x, Kn.inv.ls(ls, m, ks, e, g, inv), r, Kn.inv.ks(ls, m, ks, e, g, inv))))))

def i.len(mo: Maybe<&2, Rc.Wrap>, +p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, d), q: {Rc.Mode.near(ls, a, d0, m) == mo : Maybe<&2, Rc.Wrap>}, +h: Q.T(Rc.Near.if(mo, u => Rc.Is.len(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), w => Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks)))) -> Rn.Seg(p, St.At(Fl.Code.len{a, c, d}, e, F), St.At(d0, g, F)):
  match mo:
    case Some{+w}:
      sp2(Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.len{a, c, d}, e, F), St.At(d0, g, F)), h, +hc => +hd =>
        Pk.near(d0, p, c, d, a, w, ls, m, ks, e, g, F, inv, q)(ihc)(ihd)(hc)(hd))
    case None{}:
      sp3(Rc.Is.len(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rn.Seg(p, St.At(Fl.Code.len{a, c, d}, e, F), St.At(d0, g, F)), h, +hl => +hc0 => +hd0 =>
        Is.len(d0, ls, a, D => (@hc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(D), Rc.Levels.more(ls, 1n, m), 1n+m, ks)) -> @hd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(D), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.len{a, c, d}, e, F), St.At(D, g, F))), hl, +a1 => +c2 => +d2 => +t0 => hc => hd =>
          In.len(p, ls, m, ks, e, g, F, inv, a, a1, c, c2, d, d2, kh(ls, m, ks, e, g, inv, a, a1, t0), Sa.go(p, c, c2, Rc.Levels.more(ls, 1n, m), 1n+m, ks, ihc, hc), Sa.go(p, d, d2, ls, m, ks, ihd, hd)))(hc0)(hd0))

# The walk
# --------

def rel.same(+p: Js.Twin, +c0: Fl.Code, +d0: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +s0: Fl.Step, r: Sa.Rel(Rc.Mode.same{}, d0, ls, m, ks, e, g, F, s0), k: @+inv: Kn.Inv(ls, m, ks, e, g) -> Rn.Seg(p, St.At(c0, e, F), St.At(d0, g, F))) -> Rn.Seg(p, St.At(c0, e, F), s0):
  match r:
    case Tuple{u, +inv}:
      %Equal.sym(Fl.Step, s0, St.At(d0, g, F), u) : Rn.Seg(p, St.At(c0, e, F), _)
      k(inv)

def w.s(t: Rc.Mode, +p: Js.Twin, +c0: Fl.Code, +d0: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +s0: Fl.Step, +h: Q.T(Rc.Same.code(c0, t, d0, ls, m, ks)), +rr: Sa.Rel(t, d0, ls, m, ks, e, g, F, s0), k: @+inv: Kn.Inv(ls, m, ks, e, g) -> @+hs: Q.T(Rc.Same.code(c0, Rc.Mode.same{}, d0, ls, m, ks)) -> Rn.Seg(p, St.At(c0, e, F), St.At(d0, g, F)), ef: @+w8: Rc.Wrap -> {Rc.Same.code(c0, Rc.Mode.wrap{w8}, d0, ls, m, ks) == False{} : Bool}) -> Rn.Seg(p, St.At(c0, e, F), s0):
  match t:
    case Rc.Mode.same{}:
      rel.same(p, c0, d0, ls, m, ks, e, g, F, s0, rr, +inv => k(inv, h))
    case Rc.Mode.wrap{+w8}:
      K.ff(Rn.Seg(p, St.At(c0, e, F), s0), (%ef(w8) : Q.T(_); h))

def walk(c0: Fl.Code, t: Rc.Mode, +p: Js.Twin, +ok: En.Ok(p), +d0: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +s0: Fl.Step, +h: Q.T(Rc.Same.code(c0, t, d0, ls, m, ks)), +rr: Sa.Rel(t, d0, ls, m, ks, e, g, F, s0)) -> Rn.Seg(p, St.At(c0, e, F), s0):
  match c0 t:
    case Fl.Code.op{+o0, +c} Rc.Mode.same{}:
      rel.same(p, Fl.Code.op{o0, c}, d0, ls, m, ks, e, g, F, s0, rr, +inv => i.op(Rc.Is.op(ls, o0, d0), p, ls, m, ks, e, g, F, inv, o0, c, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), {==}, h))
    case Fl.Code.op{+o0, +c} Rc.Mode.wrap{Rc.Wrap{+v9, +got, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      Wr.op(p, o0, c, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), v9, got, a9, x9, n9, s9, i9, l9, f9, zs, z, d0, ls, m, ks, e, g, F, s0, h, rr)
    case Fl.Code.push{+f, +l, +c} t0:
      w.s(t0, p, Fl.Code.push{f, l, c}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.push(p, ls, m, ks, e, g, F, inv, f, l, c, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.open{+a, +c} t0:
      w.s(t0, p, Fl.Code.open{a, c}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.open(p, ls, m, ks, e, g, F, inv, a, c, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.split{+q, +a, +c} t0:
      w.s(t0, p, Fl.Code.split{q, a, c}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.split(p, ls, m, ks, e, g, F, inv, q, a, c, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.unpair{+a, +c} t0:
      w.s(t0, p, Fl.Code.unpair{a, c}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.unpair(p, ls, m, ks, e, g, F, inv, a, c, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.pair{+q, +a, +c} t0:
      w.s(t0, p, Fl.Code.pair{q, a, c}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.pair(p, ls, m, ks, e, g, F, inv, q, a, c, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.data{+a, +c} t0:
      w.s(t0, p, Fl.Code.data{a, c}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.data(p, ls, m, ks, e, g, F, inv, a, c, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.rfl{+a, +c} t0:
      w.s(t0, p, Fl.Code.rfl{a, c}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.rfl(p, ls, m, ks, e, g, F, inv, a, c, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.mat{+a, +k, +c, +d} t0:
      w.s(t0, p, Fl.Code.mat{a, k, c, d}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.mat(p, ls, m, ks, e, g, F, inv, a, k, c, d, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.norm{+a, +c} t0:
      w.s(t0, p, Fl.Code.norm{a, c}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.norm(p, ls, m, ks, e, g, F, inv, a, c, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.arm{+a, +k, +n0, +c, +o, +d} t0:
      w.s(t0, p, Fl.Code.arm{a, k, n0, c, o, d}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.arm(p, ls, m, ks, e, g, F, inv, a, k, n0, c, o, d, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(o, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.more{+a, +c, +d} t0:
      w.s(t0, p, Fl.Code.more{a, c, d}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.more(p, ls, m, ks, e, g, F, inv, a, c, d, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.num{+t, +a, +c, +d} t0:
      w.s(t0, p, Fl.Code.num{t, a, c, d}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.num(p, ls, m, ks, e, g, F, inv, t, a, c, d, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.test{+r, +a, +b, +c, +d} t0:
      w.s(t0, p, Fl.Code.test{r, a, b, c, d}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.test(p, ls, m, ks, e, g, F, inv, r, a, b, c, d, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), hs), +w8 => {==})
    case Fl.Code.len{+a, +c, +d} t0:
      w.s(t0, p, Fl.Code.len{a, c, d}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.len(Rc.Mode.near(ls, a, d0, m), p, ls, m, ks, e, g, F, inv, a, c, d, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), {==}, hs), +w8 => {==})
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.same{}:
      rel.same(p, Fl.Code.at{a, b, b2, c, d}, d0, ls, m, ks, e, g, F, s0, rr, +inv => i.at(p, ls, m, ks, e, g, F, inv, a, b, b2, c, d, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), h))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, +got, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      Wr.read(p, c, d, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), a, b, b2, got, a9, x9, n9, s9, i9, l9, f9, zs, z, d0, ls, m, ks, e, g, F, s0, h, rr)
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      Wt.look(p, c, d, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), a, b, b2, v9, a9, x9, n9, s9, i9, l9, f9, zs, z, d0, ls, m, ks, e, g, F, s0, h, rr)
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Rn.Seg(p, St.At(Fl.Code.at{a, b, b2, c, d}, e, F), s0), h)
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.same{}:
      rel.same(p, Fl.Code.put{a, b, b2, x, c, d}, d0, ls, m, ks, e, g, F, s0, rr, +inv => i.put(p, ls, m, ks, e, g, F, inv, a, b, b2, x, c, d, d0, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), h))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      Wt.put(p, c, d, (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(c, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), (+t1 => +d1 => +l1 => +m1 => +k1 => +e1 => +g1 => +F1 => +s1 => +h1 => +r1 => walk(d, t1, p, ok, d1, l1, m1, k1, e1, g1, F1, s1, h1, r1)), a, b, b2, x, v9, a9, x9, n9, s9, i9, l9, f9, zs, z, d0, ls, m, ks, e, g, F, s0, h, rr)
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      sp3(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), False{}, Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), Rn.Seg(p, St.At(Fl.Code.put{a, b, b2, x, c, d}, e, F), s0), h, _ => +hf => _ => K.ff(Rn.Seg(p, St.At(Fl.Code.put{a, b, b2, x, c, d}, e, F), s0), hf))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{+v9, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Rn.Seg(p, St.At(Fl.Code.put{a, b, b2, x, c, d}, e, F), s0), h)
    case Fl.Code.ret{+a} t0:
      w.s(t0, p, Fl.Code.ret{a}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.ret(p, ls, m, ks, e, g, F, inv, ok, a, d0, hs), +w8 => {==})
    case Fl.Code.eval{+a} t0:
      w.s(t0, p, Fl.Code.eval{a}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.eval(p, ls, m, ks, e, g, F, inv, ok, a, d0, hs), +w8 => {==})
    case Fl.Code.app{+q, +a, +b} t0:
      w.s(t0, p, Fl.Code.app{q, a, b}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.app(p, ls, m, ks, e, g, F, inv, ok, q, a, b, d0, hs), +w8 => {==})
    case Fl.Code.apply{+q, +a, +b} t0:
      w.s(t0, p, Fl.Code.apply{q, a, b}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.apply(p, ls, m, ks, e, g, F, inv, ok, q, a, b, d0, hs), +w8 => {==})
    case Fl.Code.jump{+f, +l} t0:
      w.s(t0, p, Fl.Code.jump{f, l}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.jump(p, ls, m, ks, e, g, F, inv, ok, f, l, d0, hs), +w8 => {==})
    case Fl.Code.min{+a, +b} t0:
      w.s(t0, p, Fl.Code.min{a, b}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.min(p, ls, m, ks, e, g, F, inv, ok, a, b, d0, hs), +w8 => {==})
    case Fl.Code.stuck{} t0:
      w.s(t0, p, Fl.Code.stuck{}, d0, ls, m, ks, e, g, F, s0, h, rr, +inv => +hs => i.stuck(p, ls, m, ks, e, g, F, inv, d0, hs), +w8 => {==})

# a better block from the same values
def block(+p: Js.Twin, +ok: En.Ok(p), +c: Fl.Code, +d: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), +h: Js.Good(c, d, Fl.Val.length(vs))) -> Rn.Seg(p, St.At(c, vs, F), St.At(d, vs, F)):
  walk(c, Rc.Mode.same{}, p, ok, d, Rc.Levels.from(Fl.Val.length(vs), 0n), Fl.Val.length(vs), Nil{}, vs, vs, F, St.At(d, vs, F), h, ({==}, ({==}, (Kn.levs.from(Fl.Val.length(vs), vs, Fl.Val.nil{}, Fl.Val.nil{}, 0n, {==}, {==}), Unit{}))))
