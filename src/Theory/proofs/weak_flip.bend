import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../../Shared/shared.bend as Sd
import ./meta_par.bend as MP
import ./meta_fits.bend as MF
import ./part_book.bend as Pb
import ./par.bend as P
import ./pars.bend as Ps
import ./weak_rel.bend as W
import ./weak_hide.bend as Hi
import ./weak_view.bend as V

# A step in the part is some steps in the book
# ============================================
#
# flip: when U relates t and w, t unfolds in some steps to a term of the form of w. back: a step of w in
# the part is some steps of t in the book, and U holds after them. The cases are made by a script.

type F1<-ds: W.Defs(), -A: Bk.Term -> Data, -C: Bk.Term -> Bk.Term, -t: Bk.Term> is Type:
  F1{a: Bk.Term, p: Th.Pars<ds, t, C(a)>, ra: A(a)}

type F2<-ds: W.Defs(), -A: Bk.Term -> Data, -B: Bk.Term -> Data, -C: Bk.Term -> Bk.Term -> Bk.Term, -t: Bk.Term> is Type:
  F2{a: Bk.Term, b: Bk.Term, p: Th.Pars<ds, t, C(a, b)>, ra: A(a), rb: B(b)}

type F3<-ds: W.Defs(), -A: Bk.Term -> Data, -B: Bk.Term -> Data, -D: Bk.Term -> Data, -C: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, -t: Bk.Term> is Type:
  F3{a: Bk.Term, b: Bk.Term, c: Bk.Term, p: Th.Pars<ds, t, C(a, b, c)>, ra: A(a), rb: B(b), rc: D(c)}

type FRef<-ds: W.Defs(), -ks: W.Names(), -k: W.Name(), -t: Bk.Term> is Type:
  FRef.old{hk: {Th.Names.has(ks, k) == True{} : Bool}, p: Th.Pars<ds, t, Bk.Term.Ref{k}>}
  FRef.hid{hk: {Th.Names.has(ks, k) == False{} : Bool}}

def Flip(+ds: W.Defs(), +ks: W.Names(), +t: Bk.Term, w: Bk.Term) -> Type:
  match w:
    case Bk.Term.Ref{k}:
      FRef<ds, ks, k, t>
    case Bk.Term.Efq{}:
      Unit
    case Bk.Term.Var{i}:
      Th.Pars<ds, t, Bk.Term.Var{i}>
    case Bk.Term.Enu{ns}:
      Th.Pars<ds, t, Bk.Term.Enu{ns}>
    case Bk.Term.Lab{k}:
      Th.Pars<ds, t, Bk.Term.Lab{k}>
    case Bk.Term.Rfl{}:
      Th.Pars<ds, t, Bk.Term.Rfl{}>
    case Bk.Term.Ann{x, T}:
      F2<ds, (y => W.U<ds, ks, 0n, y, x>), (z => W.U<ds, ks, 0n, z, T>), (y => z => Bk.Term.Ann{y, z}), t>
    case Bk.Term.Let{q, v, f}:
      F2<ds, (y => W.U<ds, ks, 0n, y, v>), (z => W.U<ds, ks, 0n, z, f>), (y => z => Bk.Term.Let{q, y, z}), t>
    case Bk.Term.Typ{g}:
      F1<ds, (y => W.U<ds, ks, 0n, y, g>), (y => Bk.Term.Typ{y}), t>
    case Bk.Term.Min{a, b}:
      F2<ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (y => z => Bk.Term.Min{y, z}), t>
    case Bk.Term.All{q, A, B}:
      F2<ds, (y => W.U<ds, ks, 0n, y, A>), (z => W.U<ds, ks, 0n, z, B>), (y => z => Bk.Term.All{q, y, z}), t>
    case Bk.Term.Lam{q, f}:
      F1<ds, (y => W.U<ds, ks, 0n, y, f>), (y => Bk.Term.Lam{q, y}), t>
    case Bk.Term.App{q, f, x}:
      F2<ds, (y => W.U<ds, ks, 0n, y, f>), (z => W.U<ds, ks, 0n, z, x>), (y => z => Bk.Term.App{q, y, z}), t>
    case Bk.Term.Sig{q, A, B}:
      F2<ds, (y => W.U<ds, ks, 0n, y, A>), (z => W.U<ds, ks, 0n, z, B>), (y => z => Bk.Term.Sig{q, y, z}), t>
    case Bk.Term.Tup{q, a, b}:
      F2<ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (y => z => Bk.Term.Tup{q, y, z}), t>
    case Bk.Term.Prj{h}:
      F1<ds, (y => W.U<ds, ks, 0n, y, h>), (y => Bk.Term.Prj{y}), t>
    case Bk.Term.Mat{k, h, m}:
      F2<ds, (y => W.U<ds, ks, 0n, y, h>), (z => W.U<ds, ks, 0n, z, m>), (y => z => Bk.Term.Mat{k, y, z}), t>
    case Bk.Term.Eql{a, b, T}:
      F3<ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (o => W.U<ds, ks, 0n, o, T>), (y => z => o => Bk.Term.Eql{y, z, o}), t>
    case Bk.Term.Rwt{e, P, f}:
      F3<ds, (y => W.U<ds, ks, 0n, y, e>), (z => W.U<ds, ks, 0n, z, P>), (o => W.U<ds, ks, 0n, o, f>), (y => z => o => Bk.Term.Rwt{y, z, o}), t>

def pre1(-ds: W.Defs(), -A: Bk.Term -> Data, -G: Bk.Term -> Bk.Term, -t: Bk.Term, +v: Bk.Term, s: Th.Par<ds, t, v>, f: F1<ds, A, G, v>) -> F1<ds, A, G, t>:
  match f:
    case F1{a, p, ra}:
      F1{a, Th.Pars.step{v, s, p}, ra}

def pre2(-ds: W.Defs(), -A: Bk.Term -> Data, -B: Bk.Term -> Data, -G: Bk.Term -> Bk.Term -> Bk.Term, -t: Bk.Term, +v: Bk.Term, s: Th.Par<ds, t, v>, f: F2<ds, A, B, G, v>) -> F2<ds, A, B, G, t>:
  match f:
    case F2{a, b, p, ra, rb}:
      F2{a, b, Th.Pars.step{v, s, p}, ra, rb}

def pre3(-ds: W.Defs(), -A: Bk.Term -> Data, -B: Bk.Term -> Data, -E: Bk.Term -> Data, -G: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, -t: Bk.Term, +v: Bk.Term, s: Th.Par<ds, t, v>, f: F3<ds, A, B, E, G, v>) -> F3<ds, A, B, E, G, t>:
  match f:
    case F3{a, b, c, p, ra, rb, rc}:
      F3{a, b, c, Th.Pars.step{v, s, p}, ra, rb, rc}

def pre.ref(-ds: W.Defs(), -ks: W.Names(), -k: W.Name(), -t: Bk.Term, +v: Bk.Term, s: Th.Par<ds, t, v>, f: FRef<ds, ks, k, v>) -> FRef<ds, ks, k, t>:
  match f:
    case FRef.old{hk, p}:
      FRef.old{hk, Th.Pars.step{v, s, p}}
    case FRef.hid{hk}:
      FRef.hid{hk}

# one step before
def pre(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, +v0: Bk.Term, s0: Th.Par<ds, t, v0>, w: Bk.Term, f0: Flip(ds, ks, v0, w)) -> Flip(ds, ks, t, w):
  match w:
    case Bk.Term.Ref{+k}:
      pre.ref(ds, ks, k, t, v0, s0, f0)
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Var{+i}:
      Th.Pars.step{v0, s0, f0}
    case Bk.Term.Enu{+ns}:
      Th.Pars.step{v0, s0, f0}
    case Bk.Term.Lab{+k}:
      Th.Pars.step{v0, s0, f0}
    case Bk.Term.Rfl{}:
      Th.Pars.step{v0, s0, f0}
    case Bk.Term.Ann{+x, +T}:
      pre2(ds, (y => W.U<ds, ks, 0n, y, x>), (z => W.U<ds, ks, 0n, z, T>), (y => z => Bk.Term.Ann{y, z}), t, v0, s0, f0)
    case Bk.Term.Let{+q, +v, +f}:
      pre2(ds, (y => W.U<ds, ks, 0n, y, v>), (z => W.U<ds, ks, 0n, z, f>), (y => z => Bk.Term.Let{q, y, z}), t, v0, s0, f0)
    case Bk.Term.Typ{+g}:
      pre1(ds, (y => W.U<ds, ks, 0n, y, g>), (y => Bk.Term.Typ{y}), t, v0, s0, f0)
    case Bk.Term.Min{+a, +b}:
      pre2(ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (y => z => Bk.Term.Min{y, z}), t, v0, s0, f0)
    case Bk.Term.All{+q, +A, +B}:
      pre2(ds, (y => W.U<ds, ks, 0n, y, A>), (z => W.U<ds, ks, 0n, z, B>), (y => z => Bk.Term.All{q, y, z}), t, v0, s0, f0)
    case Bk.Term.Lam{+q, +f}:
      pre1(ds, (y => W.U<ds, ks, 0n, y, f>), (y => Bk.Term.Lam{q, y}), t, v0, s0, f0)
    case Bk.Term.App{+q, +f, +x}:
      pre2(ds, (y => W.U<ds, ks, 0n, y, f>), (z => W.U<ds, ks, 0n, z, x>), (y => z => Bk.Term.App{q, y, z}), t, v0, s0, f0)
    case Bk.Term.Sig{+q, +A, +B}:
      pre2(ds, (y => W.U<ds, ks, 0n, y, A>), (z => W.U<ds, ks, 0n, z, B>), (y => z => Bk.Term.Sig{q, y, z}), t, v0, s0, f0)
    case Bk.Term.Tup{+q, +a, +b}:
      pre2(ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (y => z => Bk.Term.Tup{q, y, z}), t, v0, s0, f0)
    case Bk.Term.Prj{+h}:
      pre1(ds, (y => W.U<ds, ks, 0n, y, h>), (y => Bk.Term.Prj{y}), t, v0, s0, f0)
    case Bk.Term.Mat{+k, +h, +m}:
      pre2(ds, (y => W.U<ds, ks, 0n, y, h>), (z => W.U<ds, ks, 0n, z, m>), (y => z => Bk.Term.Mat{k, y, z}), t, v0, s0, f0)
    case Bk.Term.Eql{+a, +b, +T}:
      pre3(ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (o => W.U<ds, ks, 0n, o, T>), (y => z => o => Bk.Term.Eql{y, z, o}), t, v0, s0, f0)
    case Bk.Term.Rwt{+e, +P, +f}:
      pre3(ds, (y => W.U<ds, ks, 0n, y, e>), (z => W.U<ds, ks, 0n, z, P>), (o => W.U<ds, ks, 0n, o, f>), (y => z => o => Bk.Term.Rwt{y, z, o}), t, v0, s0, f0)

def flip(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w: Bk.Term, u: W.U<ds, ks, 0n, t, w>) -> Flip(ds, ks, t, w):
  match u:
    case W.U.var{+i, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Var{i}, ew) : Flip(ds, ks, t, _)
      Th.Pars.refl{et}
    case W.U.enu{+ns, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Enu{ns}, ew) : Flip(ds, ks, t, _)
      Th.Pars.refl{et}
    case W.U.lab{+k, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Lab{k}, ew) : Flip(ds, ks, t, _)
      Th.Pars.refl{et}
    case W.U.rfl{et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Rfl{}, ew) : Flip(ds, ks, t, _)
      Th.Pars.refl{et}
    case W.U.ann{+x, +x2, +T, +T2, rx, rT, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Ann{x2, T2}, ew) : Flip(ds, ks, t, _)
      F2{x, T, Th.Pars.refl{et}, rx, rT}
    case W.U.lett{+q, +v, +v2, +f, +f2, rv, rf, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Let{q, v2, f2}, ew) : Flip(ds, ks, t, _)
      F2{v, f, Th.Pars.refl{et}, rv, rf}
    case W.U.typ{+g, +g2, rg, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Typ{g2}, ew) : Flip(ds, ks, t, _)
      F1{g, Th.Pars.refl{et}, rg}
    case W.U.min{+a, +a2, +b, +b2, ra, rb, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Min{a2, b2}, ew) : Flip(ds, ks, t, _)
      F2{a, b, Th.Pars.refl{et}, ra, rb}
    case W.U.all{+q, +A, +A2, +B, +B2, rA, rB, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.All{q, A2, B2}, ew) : Flip(ds, ks, t, _)
      F2{A, B, Th.Pars.refl{et}, rA, rB}
    case W.U.lam{+q, +f, +f2, rf, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Lam{q, f2}, ew) : Flip(ds, ks, t, _)
      F1{f, Th.Pars.refl{et}, rf}
    case W.U.app{+q, +f, +f2, +x, +x2, rf, rx, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.App{q, f2, x2}, ew) : Flip(ds, ks, t, _)
      F2{f, x, Th.Pars.refl{et}, rf, rx}
    case W.U.sig{+q, +A, +A2, +B, +B2, rA, rB, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Sig{q, A2, B2}, ew) : Flip(ds, ks, t, _)
      F2{A, B, Th.Pars.refl{et}, rA, rB}
    case W.U.tup{+q, +a, +a2, +b, +b2, ra, rb, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Tup{q, a2, b2}, ew) : Flip(ds, ks, t, _)
      F2{a, b, Th.Pars.refl{et}, ra, rb}
    case W.U.prj{+h, +h2, rh, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Prj{h2}, ew) : Flip(ds, ks, t, _)
      F1{h, Th.Pars.refl{et}, rh}
    case W.U.mat{+k, +h, +h2, +m, +m2, rh, rm, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Mat{k, h2, m2}, ew) : Flip(ds, ks, t, _)
      F2{h, m, Th.Pars.refl{et}, rh, rm}
    case W.U.eql{+a, +a2, +b, +b2, +T, +T2, ra, rb, rT, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Eql{a2, b2, T2}, ew) : Flip(ds, ks, t, _)
      F3{a, b, T, Th.Pars.refl{et}, ra, rb, rT}
    case W.U.rwt{+e, +e2, +P, +P2, +f, +f2, re, rP, rf, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Rwt{e2, P2, f2}, ew) : Flip(ds, ks, t, _)
      F3{e, P, f, Th.Pars.refl{et}, re, rP, rf}
    case W.U.efq{et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Efq{}, ew) : Flip(ds, ks, t, _)
      Unit{}
    case W.U.hid{+k, hk, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Ref{k}, ew) : Flip(ds, ks, t, _)
      FRef.hid{hk}
    case W.U.old{+k, hk, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Ref{k}, ew) : Flip(ds, ks, t, _)
      FRef.old{hk, Th.Pars.refl{et}}
    case W.U.cut{+k, hk, en, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Efq{}, ew) : Flip(ds, ks, t, _)
      Unit{}
    case W.U.out{+k, hk, eo, et, ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Efq{}, ew) : Flip(ds, ks, t, _)
      Unit{}
    case W.U.new{+k, hk, +nm, +T, +v, +o, +x, eg, ec, cx, r, et, ew}:
      %Equal.sym(Bk.Term, w, x, ew) : Flip(ds, ks, t, _)
      pre(ds, ks, t, v, Th.Par.delta{k, nm, T, o, eg, ec, et}, x, flip(ds, ks, v, x, r))

# After the steps
# ---------------

type Behind<-ds: W.Defs(), -ks: W.Names(), -t: Bk.Term, -w2: Bk.Term> is Type:
  Behind{t2: Bk.Term, p: Th.Pars<ds, t, t2>, r: W.U<ds, ks, 0n, t2, w2>}

