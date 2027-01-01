import Base
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ./meta_subst.bend as MS
import ./meta_par.bend as MP
import ./free.bend as Fr

# A term, and the term in which the names outside a part are unfolded
# ===================================================================
#
# U<ds, ks, n, t, w>: w is t, where each name k outside ks (a new name) has its body in ds in its place,
# again unfolded; or the inert Efq, when k can not unfold, or when it is n names deep or deeper. So n steps
# of t in ds can be made by w in the part D.Defs.keep(ds, ks), which has no def of a new name
# (weak_step.bend). A new name can be in w too, where t has Efq: in the part it is as inert as Efq.
# The cases are made by a script.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Down(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def Unf(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Bk.Def{_, _, v, _}}:
      Th.Term.is_closed(v, 0n)

type U<-ds: Defs(), -ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term> is Data:
  U.var{i: Nat, et: {t == Bk.Term.Var{i} : Bk.Term}, ew: {w == Bk.Term.Var{i} : Bk.Term}}
  U.enu{ns: Names(), et: {t == Bk.Term.Enu{ns} : Bk.Term}, ew: {w == Bk.Term.Enu{ns} : Bk.Term}}
  U.lab{k: Name(), et: {t == Bk.Term.Lab{k} : Bk.Term}, ew: {w == Bk.Term.Lab{k} : Bk.Term}}
  U.rfl{et: {t == Bk.Term.Rfl{} : Bk.Term}, ew: {w == Bk.Term.Rfl{} : Bk.Term}}
  U.ann{x: Bk.Term, x2: Bk.Term, T: Bk.Term, T2: Bk.Term, rx: U<ds, ks, n, x, x2>, rT: U<ds, ks, n, T, T2>, et: {t == Bk.Term.Ann{x, T} : Bk.Term}, ew: {w == Bk.Term.Ann{x2, T2} : Bk.Term}}
  U.lett{q: Bk.Quan, v: Bk.Term, v2: Bk.Term, f: Bk.Term, f2: Bk.Term, rv: U<ds, ks, n, v, v2>, rf: U<ds, ks, n, f, f2>, et: {t == Bk.Term.Let{q, v, f} : Bk.Term}, ew: {w == Bk.Term.Let{q, v2, f2} : Bk.Term}}
  U.typ{g: Bk.Term, g2: Bk.Term, rg: U<ds, ks, n, g, g2>, et: {t == Bk.Term.Typ{g} : Bk.Term}, ew: {w == Bk.Term.Typ{g2} : Bk.Term}}
  U.min{a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, ra: U<ds, ks, n, a, a2>, rb: U<ds, ks, n, b, b2>, et: {t == Bk.Term.Min{a, b} : Bk.Term}, ew: {w == Bk.Term.Min{a2, b2} : Bk.Term}}
  U.all{q: Bk.Quan, A: Bk.Term, A2: Bk.Term, B: Bk.Term, B2: Bk.Term, rA: U<ds, ks, n, A, A2>, rB: U<ds, ks, n, B, B2>, et: {t == Bk.Term.All{q, A, B} : Bk.Term}, ew: {w == Bk.Term.All{q, A2, B2} : Bk.Term}}
  U.lam{q: Bk.Quan, f: Bk.Term, f2: Bk.Term, rf: U<ds, ks, n, f, f2>, et: {t == Bk.Term.Lam{q, f} : Bk.Term}, ew: {w == Bk.Term.Lam{q, f2} : Bk.Term}}
  U.app{q: Bk.Quan, f: Bk.Term, f2: Bk.Term, x: Bk.Term, x2: Bk.Term, rf: U<ds, ks, n, f, f2>, rx: U<ds, ks, n, x, x2>, et: {t == Bk.Term.App{q, f, x} : Bk.Term}, ew: {w == Bk.Term.App{q, f2, x2} : Bk.Term}}
  U.sig{q: Bk.Quan, A: Bk.Term, A2: Bk.Term, B: Bk.Term, B2: Bk.Term, rA: U<ds, ks, n, A, A2>, rB: U<ds, ks, n, B, B2>, et: {t == Bk.Term.Sig{q, A, B} : Bk.Term}, ew: {w == Bk.Term.Sig{q, A2, B2} : Bk.Term}}
  U.tup{q: Bk.Quan, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, ra: U<ds, ks, n, a, a2>, rb: U<ds, ks, n, b, b2>, et: {t == Bk.Term.Tup{q, a, b} : Bk.Term}, ew: {w == Bk.Term.Tup{q, a2, b2} : Bk.Term}}
  U.prj{h: Bk.Term, h2: Bk.Term, rh: U<ds, ks, n, h, h2>, et: {t == Bk.Term.Prj{h} : Bk.Term}, ew: {w == Bk.Term.Prj{h2} : Bk.Term}}
  U.mat{k: Name(), h: Bk.Term, h2: Bk.Term, m: Bk.Term, m2: Bk.Term, rh: U<ds, ks, n, h, h2>, rm: U<ds, ks, n, m, m2>, et: {t == Bk.Term.Mat{k, h, m} : Bk.Term}, ew: {w == Bk.Term.Mat{k, h2, m2} : Bk.Term}}
  U.eql{a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, T: Bk.Term, T2: Bk.Term, ra: U<ds, ks, n, a, a2>, rb: U<ds, ks, n, b, b2>, rT: U<ds, ks, n, T, T2>, et: {t == Bk.Term.Eql{a, b, T} : Bk.Term}, ew: {w == Bk.Term.Eql{a2, b2, T2} : Bk.Term}}
  U.rwt{e: Bk.Term, e2: Bk.Term, P: Bk.Term, P2: Bk.Term, f: Bk.Term, f2: Bk.Term, re: U<ds, ks, n, e, e2>, rP: U<ds, ks, n, P, P2>, rf: U<ds, ks, n, f, f2>, et: {t == Bk.Term.Rwt{e, P, f} : Bk.Term}, ew: {w == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}}
  U.efq{et: {t == Bk.Term.Efq{} : Bk.Term}, ew: {w == Bk.Term.Efq{} : Bk.Term}}
  U.hid{k: Name(), hk: {Th.Names.has(ks, k) == False{} : Bool}, et: {t == Bk.Term.Efq{} : Bk.Term}, ew: {w == Bk.Term.Ref{k} : Bk.Term}}
  U.old{k: Name(), hk: {Th.Names.has(ks, k) == True{} : Bool}, et: {t == Bk.Term.Ref{k} : Bk.Term}, ew: {w == Bk.Term.Ref{k} : Bk.Term}}
  U.cut{k: Name(), hk: {Th.Names.has(ks, k) == False{} : Bool}, en: {n == 0n : Nat}, et: {t == Bk.Term.Ref{k} : Bk.Term}, ew: {w == Bk.Term.Efq{} : Bk.Term}}
  U.out{k: Name(), hk: {Th.Names.has(ks, k) == False{} : Bool}, eo: {Unf(Ev.Book.get(ds, k)) == False{} : Bool}, et: {t == Bk.Term.Ref{k} : Bk.Term}, ew: {w == Bk.Term.Efq{} : Bk.Term}}
  U.new{k: Name(), hk: {Th.Names.has(ks, k) == False{} : Bool}, nm: Name(), T: Bk.Term, v: Bk.Term, o: Bool, x: Bk.Term, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{nm, T, v, o}} : Maybe<Bk.Def>}, ec: {Th.Term.is_closed(v, 0n) == True{} : Bool}, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, r: U<ds, ks, Down(n), v, x>, et: {t == Bk.Term.Ref{k} : Bk.Term}, ew: {w == x : Bk.Term}}

def U.map(
  ~C: Data, ~W: Defs() -> Names() -> Nat -> C -> Data, ~NF: Nat -> Nat,
  ~F1: C -> Nat -> Bk.Term -> Bk.Term, ~F2: C -> Nat -> Bk.Term -> Bk.Term,
  ~fv1: C -> Nat -> Nat -> Bk.Term, ~fv2: C -> Nat -> Nat -> Bk.Term,
  ~hvar: @+ds0: Defs() -> @+ks0: Names() -> @-n0: Nat -> @+c0: C -> @+w0: W(ds0, ks0, n0, c0) -> @+d0: Nat -> @+i: Nat -> U<ds0, ks0, NF(n0), F1(c0, d0, Bk.Term.Var{i}), F2(c0, d0, Bk.Term.Var{i})>,
  ~hcut: @-n0: Nat -> {n0 == 0n : Nat} -> {NF(n0) == 0n : Nat},
  ~hnew_r: @+ds0: Defs() -> @+ks0: Names() -> @-n0: Nat -> @+c0: C -> @+v: Bk.Term -> @+x: Bk.Term -> @+r0: U<ds0, ks0, Down(n0), v, x> -> (@+wt1: W(ds0, ks0, Down(n0), c0) -> U<ds0, ks0, NF(Down(n0)), F1(c0, 0n, v), F2(c0, 0n, x)>) -> U<ds0, ks0, Down(NF(n0)), v, x>,
  ~hnew_w: @+c0: C -> @+d0: Nat -> @+x: Bk.Term -> {Th.Term.is_closed(x, 0n) == True{} : Bool} -> {F2(c0, d0, x) == x : Bk.Term},
  +ds: Defs(), +ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>, +c: C, +wt: W(ds, ks, n, c), +d: Nat,
  +eF1: {Vt.Steps(Nat, Bk.Term, (+z => Vt.term.def_f(Bk.Term, F1(c, z)))) == Vt.Steps(Nat, Bk.Term, (+z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z))) : @+z: Nat -> Bk.Term -> Bk.Term -> Type},
  +eF2: {Vt.Steps(Nat, Bk.Term, (+z => Vt.term.def_f(Bk.Term, F2(c, z)))) == Vt.Steps(Nat, Bk.Term, (+z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z))) : @+z: Nat -> Bk.Term -> Bk.Term -> Type}) -> U<ds, ks, NF(n), F1(c, d, t), F2(c, d, w)>:
  match u:
    case U.var{+i, +et, +ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : U<ds, ks, NF(n), F1(c, d, _), F2(c, d, w)>
      %Equal.sym(Bk.Term, w, Bk.Term.Var{i}, ew) : U<ds, ks, NF(n), F1(c, d, Bk.Term.Var{i}), F2(c, d, _)>
      hvar(ds, ks, n, c, wt, d, i)
    case U.enu{+ns, +et, +ew}: U.enu{ns, MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Enu{ns}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Enu{ns}, ew, eF2)}
    case U.lab{+k, +et, +ew}: U.lab{k, MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Lab{k}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Lab{k}, ew, eF2)}
    case U.rfl{+et, +ew}: U.rfl{MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Rfl{}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Rfl{}, ew, eF2)}
    case U.ann{+x, +x2, +T, +T2, rx, rT, +et, +ew}: U.ann{F1(c, d, x), F2(c, d, x2), F1(c, d, T), F2(c, d, T2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, x, x2, rx, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, T, T2, rT, c, wt, d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Ann{x, T}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Ann{x2, T2}, ew, eF2)}
    case U.lett{+q, +v, +v2, +f, +f2, rv, rf, +et, +ew}: U.lett{q, F1(c, d, v), F2(c, d, v2), F1(c, 1n+d, f), F2(c, 1n+d, f2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, v, v2, rv, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, f, f2, rf, c, wt, 1n+d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Let{q, v, f}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Let{q, v2, f2}, ew, eF2)}
    case U.typ{+g, +g2, rg, +et, +ew}: U.typ{F1(c, d, g), F2(c, d, g2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, g, g2, rg, c, wt, d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Typ{g}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Typ{g2}, ew, eF2)}
    case U.min{+a, +a2, +b, +b2, ra, rb, +et, +ew}: U.min{F1(c, d, a), F2(c, d, a2), F1(c, d, b), F2(c, d, b2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, a, a2, ra, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, b, b2, rb, c, wt, d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Min{a, b}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Min{a2, b2}, ew, eF2)}
    case U.all{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}: U.all{q, F1(c, d, A), F2(c, d, A2), F1(c, 1n+d, B), F2(c, 1n+d, B2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, A, A2, rA, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, B, B2, rB, c, wt, 1n+d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.All{q, A, B}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.All{q, A2, B2}, ew, eF2)}
    case U.lam{+q, +f, +f2, rf, +et, +ew}: U.lam{q, F1(c, 1n+d, f), F2(c, 1n+d, f2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, f, f2, rf, c, wt, 1n+d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Lam{q, f}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Lam{q, f2}, ew, eF2)}
    case U.app{+q, +f, +f2, +x, +x2, rf, rx, +et, +ew}: U.app{q, F1(c, d, f), F2(c, d, f2), F1(c, d, x), F2(c, d, x2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, f, f2, rf, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, x, x2, rx, c, wt, d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.App{q, f, x}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.App{q, f2, x2}, ew, eF2)}
    case U.sig{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}: U.sig{q, F1(c, d, A), F2(c, d, A2), F1(c, 1n+d, B), F2(c, 1n+d, B2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, A, A2, rA, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, B, B2, rB, c, wt, 1n+d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Sig{q, A, B}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Sig{q, A2, B2}, ew, eF2)}
    case U.tup{+q, +a, +a2, +b, +b2, ra, rb, +et, +ew}: U.tup{q, F1(c, d, a), F2(c, d, a2), F1(c, d, b), F2(c, d, b2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, a, a2, ra, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, b, b2, rb, c, wt, d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Tup{q, a, b}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Tup{q, a2, b2}, ew, eF2)}
    case U.prj{+h, +h2, rh, +et, +ew}: U.prj{F1(c, d, h), F2(c, d, h2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, h, h2, rh, c, wt, d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Prj{h}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Prj{h2}, ew, eF2)}
    case U.mat{+k, +h, +h2, +m, +m2, rh, rm, +et, +ew}: U.mat{k, F1(c, d, h), F2(c, d, h2), F1(c, d, m), F2(c, d, m2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, h, h2, rh, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, m, m2, rm, c, wt, d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Mat{k, h, m}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Mat{k, h2, m2}, ew, eF2)}
    case U.eql{+a, +a2, +b, +b2, +T, +T2, ra, rb, rT, +et, +ew}: U.eql{F1(c, d, a), F2(c, d, a2), F1(c, d, b), F2(c, d, b2), F1(c, d, T), F2(c, d, T2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, a, a2, ra, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, b, b2, rb, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, T, T2, rT, c, wt, d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Eql{a, b, T}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Eql{a2, b2, T2}, ew, eF2)}
    case U.rwt{+e, +e2, +P, +P2, +f, +f2, re, rP, rf, +et, +ew}: U.rwt{F1(c, d, e), F2(c, d, e2), F1(c, 2n+d, P), F2(c, 2n+d, P2), F1(c, d, f), F2(c, d, f2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, e, e2, re, c, wt, d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, P, P2, rP, c, wt, 2n+d, eF1, eF2), U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, n, f, f2, rf, c, wt, d, eF1, eF2), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Rwt{e, P, f}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Rwt{e2, P2, f2}, ew, eF2)}
    case U.efq{+et, +ew}: U.efq{MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Efq{}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Efq{}, ew, eF2)}
    case U.hid{+k, +hk, +et, +ew}: U.hid{k, hk, MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Efq{}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Ref{k}, ew, eF2)}
    case U.old{+k, +hk, +et, +ew}: U.old{k, hk, MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Ref{k}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Ref{k}, ew, eF2)}
    case U.cut{+k, +hk, +en, +et, +ew}: U.cut{k, hk, hcut(n, en), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Ref{k}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Efq{}, ew, eF2)}
    case U.out{+k, +hk, +eo, +et, +ew}: U.out{k, hk, eo, MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Ref{k}, et, eF1), MP.eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F2, c, z), d, w, Bk.Term.Efq{}, ew, eF2)}
    case U.new{+k, +hk, +nm, +T, +v, +o, +x, +eg, +ec, +cx, +r, +et, +ew}: U.new{k, hk, nm, T, v, o, x, eg, ec, cx, hnew_r(ds, ks, n, c, v, x, r, +wt1 => U.map(~C, ~W, ~NF, ~F1, ~F2, ~fv1, ~fv2, ~hvar, ~hcut, ~hnew_r, ~hnew_w, ds, ks, Down(n), v, x, r, c, wt1, 0n, eF1, eF2)), MP.eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~(_ => _ => k => Bk.Term.Ref{k}), ~(q => q), ~F1, c, z), d, t, Bk.Term.Ref{k}, et, eF1), Equal.trans(Bk.Term, F2(c, d, w), F2(c, d, x), x, Equal.cong(Bk.Term, Bk.Term, s => F2(c, d, s), w, x, ew), hnew_w(c, d, x, cx))}

# one step fewer
def lower(+ds: Defs(), +ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>) -> U<ds, ks, Down(n), t, w>:
  U.map(~Unit, ~(_ => _ => _ => _ => Unit), ~Down, ~(_ => _ => s => s), ~(_ => _ => s => s),
    ~(_ => _ => i => Bk.Term.Var{i}), ~(_ => _ => i => Bk.Term.Var{i}),
    ~(_ => _ => _ => _ => _ => _ => i => U.var{i, {==}, {==}}),
    ~(n0 => en => Equal.cong(Nat, Nat, m => Down(m), n0, 0n, en)),
    ~(_ => _ => _ => _ => _ => _ => _ => k => k(Unit{})),
    ~(_ => _ => _ => _ => {==}), ds, ks, n, t, w, u, Unit{}, Unit{}, 0n, {==}, {==})

# no step
def ground(+ds: Defs(), +ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>) -> U<ds, ks, 0n, t, w>:
  U.map(~Unit, ~(_ => _ => _ => _ => Unit), ~(_ => 0n), ~(_ => _ => s => s), ~(_ => _ => s => s),
    ~(_ => _ => i => Bk.Term.Var{i}), ~(_ => _ => i => Bk.Term.Var{i}),
    ~(_ => _ => _ => _ => _ => _ => i => U.var{i, {==}, {==}}),
    ~(_ => _ => {==}),
    ~(_ => _ => _ => _ => _ => _ => _ => k => k(Unit{})),
    ~(_ => _ => _ => _ => {==}), ds, ks, n, t, w, u, Unit{}, Unit{}, 0n, {==}, {==})

def and3(+a: Bool, +b: Bool, +c: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  K.and.i(Bool.and(a, b), c, K.and.i(a, b, ha, hb), hc)

# w is closed where t is
def closed(+ds: Defs(), +ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>, +d: Nat, +hc: {Th.Term.is_closed(t, d) == True{} : Bool}) -> {Th.Term.is_closed(w, d) == True{} : Bool}:
  match u:
    case U.var{+i, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Var{i}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; %et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc
    case U.enu{+ns, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Enu{ns}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; {==}
    case U.lab{+k, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Lab{k}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; {==}
    case U.rfl{+et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Rfl{}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; {==}
    case U.ann{+x, +x2, +T, +T2, rx, rT, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Ann{x2, T2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; K.and.i(Th.Term.is_closed(x2, d), Th.Term.is_closed(T2, d), closed(ds, ks, n, x, x2, rx, d, K.and.l(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, T, T2, rT, d, K.and.r(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.lett{+q, +v, +v2, +f, +f2, rv, rf, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Let{q, v2, f2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; K.and.i(Th.Term.is_closed(v2, d), Th.Term.is_closed(f2, 1n+d), closed(ds, ks, n, v, v2, rv, d, K.and.l(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, f, f2, rf, 1n+d, K.and.r(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.typ{+g, +g2, rg, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Typ{g2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; closed(ds, ks, n, g, g2, rg, d, (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))
    case U.min{+a, +a2, +b, +b2, ra, rb, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Min{a2, b2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), closed(ds, ks, n, a, a2, ra, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, b, b2, rb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.all{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.All{q, A2, B2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; K.and.i(Th.Term.is_closed(A2, d), Th.Term.is_closed(B2, 1n+d), closed(ds, ks, n, A, A2, rA, d, K.and.l(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, B, B2, rB, 1n+d, K.and.r(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.lam{+q, +f, +f2, rf, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Lam{q, f2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; closed(ds, ks, n, f, f2, rf, 1n+d, (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))
    case U.app{+q, +f, +f2, +x, +x2, rf, rx, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.App{q, f2, x2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; K.and.i(Th.Term.is_closed(f2, d), Th.Term.is_closed(x2, d), closed(ds, ks, n, f, f2, rf, d, K.and.l(Th.Term.is_closed(f, d), Th.Term.is_closed(x, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, x, x2, rx, d, K.and.r(Th.Term.is_closed(f, d), Th.Term.is_closed(x, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.sig{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Sig{q, A2, B2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; K.and.i(Th.Term.is_closed(A2, d), Th.Term.is_closed(B2, 1n+d), closed(ds, ks, n, A, A2, rA, d, K.and.l(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, B, B2, rB, 1n+d, K.and.r(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.tup{+q, +a, +a2, +b, +b2, ra, rb, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Tup{q, a2, b2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), closed(ds, ks, n, a, a2, ra, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, b, b2, rb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.prj{+h, +h2, rh, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Prj{h2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; closed(ds, ks, n, h, h2, rh, d, (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))
    case U.mat{+k, +h, +h2, +m, +m2, rh, rm, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Mat{k, h2, m2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; K.and.i(Th.Term.is_closed(h2, d), Th.Term.is_closed(m2, d), closed(ds, ks, n, h, h2, rh, d, K.and.l(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, m, m2, rm, d, K.and.r(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.eql{+a, +a2, +b, +b2, +T, +T2, ra, rb, rT, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Eql{a2, b2, T2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; and3(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), Th.Term.is_closed(T2, d), closed(ds, ks, n, a, a2, ra, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), K.and.l(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc)))), closed(ds, ks, n, b, b2, rb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), K.and.l(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc)))), closed(ds, ks, n, T, T2, rT, d, K.and.r(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.rwt{+e, +e2, +P, +P2, +f, +f2, re, rP, rf, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Rwt{e2, P2, f2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; and3(Th.Term.is_closed(e2, d), Th.Term.is_closed(P2, 2n+d), Th.Term.is_closed(f2, d), closed(ds, ks, n, e, e2, re, d, K.and.l(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d), K.and.l(Bool.and(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc)))), closed(ds, ks, n, P, P2, rP, 2n+d, K.and.r(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d), K.and.l(Bool.and(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc)))), closed(ds, ks, n, f, f2, rf, d, K.and.r(Bool.and(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.efq{+et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Efq{}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; {==}
    case U.hid{+k, +hk, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Ref{k}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; {==}
    case U.old{+k, +hk, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Ref{k}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; {==}
    case U.cut{+k, +hk, +en, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Efq{}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; {==}
    case U.out{+k, +hk, +eo, +et, +ew}: %Equal.sym(Bk.Term, w, Bk.Term.Efq{}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; {==}
    case U.new{+k, +hk, +nm, +T, +v, +o, +x, +eg, +ec, +cx, r, +et, +ew}: %Equal.sym(Bk.Term, w, x, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}; Fr.closed_more(x, d, cx)

# Shifts and substitutions
# ------------------------

def shifts(+ds: Defs(), +ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>, +d: Nat, +c: Nat) -> U<ds, ks, n, Ev.Term.shift(t, d, c), Ev.Term.shift(w, d, c)>:
  U.map(~Nat, ~(_ => _ => _ => _ => Unit), ~(m => m),
    ~(d0 => c0 => s => Ev.Term.shift(s, d0, c0)), ~(d0 => c0 => s => Ev.Term.shift(s, d0, c0)),
    ~(d0 => c0 => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, c0), i, d0)}),
    ~(d0 => c0 => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, c0), i, d0)}),
    ~(_ => _ => _ => d0 => _ => c0 => i => U.var{Ev.Term.shift.at(Nat.is_lt(i, c0), i, d0), {==}, {==}}),
    ~(_ => en => en), ~(_ => _ => _ => _ => _ => _ => r => _ => r),
    ~(d0 => c0 => x => cx => Equal.sym(Bk.Term, x, Ev.Term.shift(x, d0, c0), MS.closed_up(x, d0, c0, cx))),
    ds, ks, n, t, w, u, d, Unit{}, c, {==}, {==})

# U at each place of two environments
type Us<-ds: Defs(), -ks: Names(), -n: Nat, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>> is Data:
  Us.nil{ee: {e == Nil{} : List<&2, Bk.Term>}, ee2: {e2 == Nil{} : List<&2, Bk.Term>}}
  Us.con{x: Bk.Term, x2: Bk.Term, r: List<&2, Bk.Term>, r2: List<&2, Bk.Term>, px: U<ds, ks, n, x, x2>, pr: Us<ds, ks, n, r, r2>, ee: {e == Con{x, r} : List<&2, Bk.Term>}, ee2: {e2 == Con{x2, r2} : List<&2, Bk.Term>}}

def Us.get(-ds: Defs(), -ks: Names(), -n: Nat, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>, pe: Us<ds, ks, n, e, e2>, i: Nat) -> U<ds, ks, n, Ev.Env.sub(e, i), Ev.Env.sub(e2, i)>:
  match pe i:
    case Us.nil{ee, ee2} j:
      %Equal.sym(List<&2, Bk.Term>, e, Nil{}, ee) : U<ds, ks, n, Ev.Env.sub(_, j), Ev.Env.sub(e2, j)>
      %Equal.sym(List<&2, Bk.Term>, e2, Nil{}, ee2) : U<ds, ks, n, Ev.Env.sub(Nil{}, j), Ev.Env.sub(_, j)>
      U.var{j, {==}, {==}}
    case Us.con{x, x2, r, r2, px, pr, ee, ee2} 0n:
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : U<ds, ks, n, Ev.Env.sub(_, 0n), Ev.Env.sub(e2, 0n)>
      %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : U<ds, ks, n, Ev.Env.sub(Con{x, r}, 0n), Ev.Env.sub(_, 0n)>
      px
    case Us.con{x, x2, r, r2, px, pr, ee, ee2} 1n+j:
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : U<ds, ks, n, Ev.Env.sub(_, 1n+j), Ev.Env.sub(e2, 1n+j)>
      %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : U<ds, ks, n, Ev.Env.sub(Con{x, r}, 1n+j), Ev.Env.sub(_, 1n+j)>
      Us.get(ds, ks, n, r, r2, pr, j)

def Us.at(lt: Bool, +ds: Defs(), +ks: Names(), -n: Nat, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Us<ds, ks, n, e, e2>, +p: Nat, +i: Nat) -> U<ds, ks, n, Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)), Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e2, Nat.sub(i, 1n+p)), 1n+p, 0n))>:
  match lt:
    case True{}:
      U.var{i, {==}, {==}}
    case False{}:
      shifts(ds, ks, n, Ev.Env.sub(e, Nat.sub(i, 1n+p)), Ev.Env.sub(e2, Nat.sub(i, 1n+p)), Us.get(ds, ks, n, e, e2, pe, Nat.sub(i, 1n+p)), 1n+p, 0n)

def Us.lift(+ds: Defs(), +ks: Names(), -n: Nat, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Us<ds, ks, n, e, e2>, d: Nat, +i: Nat) -> U<ds, ks, n, Ev.Term.lift(e, d, i), Ev.Term.lift(e2, d, i)>:
  match d:
    case 0n:
      Us.get(ds, ks, n, e, e2, pe, i)
    case 1n++p:
      Us.at(Nat.is_lt(i, 1n+p), ds, ks, n, e, e2, pe, p, i)

def substs(+ds: Defs(), +ks: Names(), +n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>, +y1: List<&2, Bk.Term>, +y2: List<&2, Bk.Term>, +pe: Us<ds, ks, n, y1, y2>, +d: Nat) -> U<ds, ks, n, Ev.Term.subst(t, y1, d), Ev.Term.subst(w, y2, d)>:
  U.map(~K.P2(List<&2, Bk.Term>, List<&2, Bk.Term>),
    ~(ds0 => ks0 => n0 => p => Us<ds0, ks0, n0, K.p2.fst(List<&2, Bk.Term>, List<&2, Bk.Term>, p), K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, p)>),
    ~(m => m),
    ~(p => d0 => s => Ev.Term.subst(s, K.p2.fst(List<&2, Bk.Term>, List<&2, Bk.Term>, p), d0)),
    ~(p => d0 => s => Ev.Term.subst(s, K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, p), d0)),
    ~(p => d0 => i => Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, List<&2, Bk.Term>, p), d0, i)),
    ~(p => d0 => i => Ev.Term.lift(K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, p), d0, i)),
    ~(ds0 => ks0 => n0 => p => w0 => d0 => i => Us.lift(ds0, ks0, n0, K.p2.fst(List<&2, Bk.Term>, List<&2, Bk.Term>, p), K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, p), w0, d0, i)),
    ~(_ => en => en), ~(_ => _ => _ => _ => _ => _ => r => _ => r),
    ~(p => d0 => x => cx => Equal.sym(Bk.Term, x, Ev.Term.subst(x, K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, p), d0), MS.closed_any(x, K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, p), d0, cx))),
    ds, ks, n, t, w, u, (y1, y2), pe, d, {==}, {==})

def insts(+ds: Defs(), +ks: Names(), +n: Nat, -f: Bk.Term, -f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, uf: U<ds, ks, n, f, f2>, +ux: U<ds, ks, n, x, x2>) -> U<ds, ks, n, Ev.Term.inst(f, x), Ev.Term.inst(f2, x2)>:
  substs(ds, ks, n, f, f2, uf, Con{x, Nil{}}, Con{x2, Nil{}}, Us.con{x, x2, Nil{}, Nil{}, ux, Us.nil{{==}, {==}}, {==}, {==}}, 0n)
