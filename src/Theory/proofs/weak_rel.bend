import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ./meta_subst.bend as MS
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

# one step fewer
def lower(+ds: Defs(), +ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>) -> U<ds, ks, Down(n), t, w>:
  match u:
    case U.var{+i, +et, +ew}:
      U.var{i, et, ew}
    case U.enu{+ns, +et, +ew}:
      U.enu{ns, et, ew}
    case U.lab{+k, +et, +ew}:
      U.lab{k, et, ew}
    case U.rfl{+et, +ew}:
      U.rfl{et, ew}
    case U.ann{+x, +x2, +T, +T2, rx, rT, +et, +ew}:
      U.ann{x, x2, T, T2, lower(ds, ks, n, x, x2, rx), lower(ds, ks, n, T, T2, rT), et, ew}
    case U.lett{+q, +v, +v2, +f, +f2, rv, rf, +et, +ew}:
      U.lett{q, v, v2, f, f2, lower(ds, ks, n, v, v2, rv), lower(ds, ks, n, f, f2, rf), et, ew}
    case U.typ{+g, +g2, rg, +et, +ew}:
      U.typ{g, g2, lower(ds, ks, n, g, g2, rg), et, ew}
    case U.min{+a, +a2, +b, +b2, ra, rb, +et, +ew}:
      U.min{a, a2, b, b2, lower(ds, ks, n, a, a2, ra), lower(ds, ks, n, b, b2, rb), et, ew}
    case U.all{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      U.all{q, A, A2, B, B2, lower(ds, ks, n, A, A2, rA), lower(ds, ks, n, B, B2, rB), et, ew}
    case U.lam{+q, +f, +f2, rf, +et, +ew}:
      U.lam{q, f, f2, lower(ds, ks, n, f, f2, rf), et, ew}
    case U.app{+q, +f, +f2, +x, +x2, rf, rx, +et, +ew}:
      U.app{q, f, f2, x, x2, lower(ds, ks, n, f, f2, rf), lower(ds, ks, n, x, x2, rx), et, ew}
    case U.sig{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      U.sig{q, A, A2, B, B2, lower(ds, ks, n, A, A2, rA), lower(ds, ks, n, B, B2, rB), et, ew}
    case U.tup{+q, +a, +a2, +b, +b2, ra, rb, +et, +ew}:
      U.tup{q, a, a2, b, b2, lower(ds, ks, n, a, a2, ra), lower(ds, ks, n, b, b2, rb), et, ew}
    case U.prj{+h, +h2, rh, +et, +ew}:
      U.prj{h, h2, lower(ds, ks, n, h, h2, rh), et, ew}
    case U.mat{+k, +h, +h2, +m, +m2, rh, rm, +et, +ew}:
      U.mat{k, h, h2, m, m2, lower(ds, ks, n, h, h2, rh), lower(ds, ks, n, m, m2, rm), et, ew}
    case U.eql{+a, +a2, +b, +b2, +T, +T2, ra, rb, rT, +et, +ew}:
      U.eql{a, a2, b, b2, T, T2, lower(ds, ks, n, a, a2, ra), lower(ds, ks, n, b, b2, rb), lower(ds, ks, n, T, T2, rT), et, ew}
    case U.rwt{+e, +e2, +P, +P2, +f, +f2, re, rP, rf, +et, +ew}:
      U.rwt{e, e2, P, P2, f, f2, lower(ds, ks, n, e, e2, re), lower(ds, ks, n, P, P2, rP), lower(ds, ks, n, f, f2, rf), et, ew}
    case U.efq{+et, +ew}:
      U.efq{et, ew}
    case U.hid{+k, +hk, +et, +ew}:
      U.hid{k, hk, et, ew}
    case U.old{+k, +hk, +et, +ew}:
      U.old{k, hk, et, ew}
    case U.cut{+k, +hk, +en, +et, +ew}:
      U.cut{k, hk, Equal.cong(Nat, Nat, m => Down(m), n, 0n, en), et, ew}
    case U.out{+k, +hk, +eo, +et, +ew}:
      U.out{k, hk, eo, et, ew}
    case U.new{+k, +hk, +nm, +T, +v, +o, +x, +eg, +ec, +cx, r, +et, +ew}:
      U.new{k, hk, nm, T, v, o, x, eg, ec, cx, lower(ds, ks, Down(n), v, x, r), et, ew}

# no step
def ground(+ds: Defs(), +ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>) -> U<ds, ks, 0n, t, w>:
  match u:
    case U.var{+i, +et, +ew}:
      U.var{i, et, ew}
    case U.enu{+ns, +et, +ew}:
      U.enu{ns, et, ew}
    case U.lab{+k, +et, +ew}:
      U.lab{k, et, ew}
    case U.rfl{+et, +ew}:
      U.rfl{et, ew}
    case U.ann{+x, +x2, +T, +T2, rx, rT, +et, +ew}:
      U.ann{x, x2, T, T2, ground(ds, ks, n, x, x2, rx), ground(ds, ks, n, T, T2, rT), et, ew}
    case U.lett{+q, +v, +v2, +f, +f2, rv, rf, +et, +ew}:
      U.lett{q, v, v2, f, f2, ground(ds, ks, n, v, v2, rv), ground(ds, ks, n, f, f2, rf), et, ew}
    case U.typ{+g, +g2, rg, +et, +ew}:
      U.typ{g, g2, ground(ds, ks, n, g, g2, rg), et, ew}
    case U.min{+a, +a2, +b, +b2, ra, rb, +et, +ew}:
      U.min{a, a2, b, b2, ground(ds, ks, n, a, a2, ra), ground(ds, ks, n, b, b2, rb), et, ew}
    case U.all{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      U.all{q, A, A2, B, B2, ground(ds, ks, n, A, A2, rA), ground(ds, ks, n, B, B2, rB), et, ew}
    case U.lam{+q, +f, +f2, rf, +et, +ew}:
      U.lam{q, f, f2, ground(ds, ks, n, f, f2, rf), et, ew}
    case U.app{+q, +f, +f2, +x, +x2, rf, rx, +et, +ew}:
      U.app{q, f, f2, x, x2, ground(ds, ks, n, f, f2, rf), ground(ds, ks, n, x, x2, rx), et, ew}
    case U.sig{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      U.sig{q, A, A2, B, B2, ground(ds, ks, n, A, A2, rA), ground(ds, ks, n, B, B2, rB), et, ew}
    case U.tup{+q, +a, +a2, +b, +b2, ra, rb, +et, +ew}:
      U.tup{q, a, a2, b, b2, ground(ds, ks, n, a, a2, ra), ground(ds, ks, n, b, b2, rb), et, ew}
    case U.prj{+h, +h2, rh, +et, +ew}:
      U.prj{h, h2, ground(ds, ks, n, h, h2, rh), et, ew}
    case U.mat{+k, +h, +h2, +m, +m2, rh, rm, +et, +ew}:
      U.mat{k, h, h2, m, m2, ground(ds, ks, n, h, h2, rh), ground(ds, ks, n, m, m2, rm), et, ew}
    case U.eql{+a, +a2, +b, +b2, +T, +T2, ra, rb, rT, +et, +ew}:
      U.eql{a, a2, b, b2, T, T2, ground(ds, ks, n, a, a2, ra), ground(ds, ks, n, b, b2, rb), ground(ds, ks, n, T, T2, rT), et, ew}
    case U.rwt{+e, +e2, +P, +P2, +f, +f2, re, rP, rf, +et, +ew}:
      U.rwt{e, e2, P, P2, f, f2, ground(ds, ks, n, e, e2, re), ground(ds, ks, n, P, P2, rP), ground(ds, ks, n, f, f2, rf), et, ew}
    case U.efq{+et, +ew}:
      U.efq{et, ew}
    case U.hid{+k, +hk, +et, +ew}:
      U.hid{k, hk, et, ew}
    case U.old{+k, +hk, +et, +ew}:
      U.old{k, hk, et, ew}
    case U.cut{+k, +hk, +en, +et, +ew}:
      U.cut{k, hk, {==}, et, ew}
    case U.out{+k, +hk, +eo, +et, +ew}:
      U.out{k, hk, eo, et, ew}
    case U.new{+k, +hk, +nm, +T, +v, +o, +x, +eg, +ec, +cx, r, +et, +ew}:
      U.new{k, hk, nm, T, v, o, x, eg, ec, cx, ground(ds, ks, Down(n), v, x, r), et, ew}

def and3(+a: Bool, +b: Bool, +c: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  K.and.i(Bool.and(a, b), c, K.and.i(a, b, ha, hb), hc)

# w is closed where t is
def closed(+ds: Defs(), +ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>, +d: Nat, +hc: {Th.Term.is_closed(t, d) == True{} : Bool}) -> {Th.Term.is_closed(w, d) == True{} : Bool}:
  match u:
    case U.var{+i, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Var{i}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      %et : {Th.Term.is_closed(_, d) == True{} : Bool}
      hc
    case U.enu{+ns, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Enu{ns}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case U.lab{+k, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Lab{k}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case U.rfl{+et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Rfl{}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case U.ann{+x, +x2, +T, +T2, rx, rT, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Ann{x2, T2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(x2, d), Th.Term.is_closed(T2, d), closed(ds, ks, n, x, x2, rx, d, K.and.l(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, T, T2, rT, d, K.and.r(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.lett{+q, +v, +v2, +f, +f2, rv, rf, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Let{q, v2, f2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(v2, d), Th.Term.is_closed(f2, 1n+d), closed(ds, ks, n, v, v2, rv, d, K.and.l(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, f, f2, rf, 1n+d, K.and.r(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.typ{+g, +g2, rg, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Typ{g2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      closed(ds, ks, n, g, g2, rg, d, (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))
    case U.min{+a, +a2, +b, +b2, ra, rb, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Min{a2, b2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), closed(ds, ks, n, a, a2, ra, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, b, b2, rb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.all{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.All{q, A2, B2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(A2, d), Th.Term.is_closed(B2, 1n+d), closed(ds, ks, n, A, A2, rA, d, K.and.l(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, B, B2, rB, 1n+d, K.and.r(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.lam{+q, +f, +f2, rf, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Lam{q, f2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      closed(ds, ks, n, f, f2, rf, 1n+d, (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))
    case U.app{+q, +f, +f2, +x, +x2, rf, rx, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.App{q, f2, x2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(f2, d), Th.Term.is_closed(x2, d), closed(ds, ks, n, f, f2, rf, d, K.and.l(Th.Term.is_closed(f, d), Th.Term.is_closed(x, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, x, x2, rx, d, K.and.r(Th.Term.is_closed(f, d), Th.Term.is_closed(x, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.sig{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Sig{q, A2, B2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(A2, d), Th.Term.is_closed(B2, 1n+d), closed(ds, ks, n, A, A2, rA, d, K.and.l(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, B, B2, rB, 1n+d, K.and.r(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.tup{+q, +a, +a2, +b, +b2, ra, rb, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Tup{q, a2, b2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), closed(ds, ks, n, a, a2, ra, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, b, b2, rb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.prj{+h, +h2, rh, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Prj{h2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      closed(ds, ks, n, h, h2, rh, d, (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))
    case U.mat{+k, +h, +h2, +m, +m2, rh, rm, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Mat{k, h2, m2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(h2, d), Th.Term.is_closed(m2, d), closed(ds, ks, n, h, h2, rh, d, K.and.l(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))), closed(ds, ks, n, m, m2, rm, d, K.and.r(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.eql{+a, +a2, +b, +b2, +T, +T2, ra, rb, rT, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Eql{a2, b2, T2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      and3(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), Th.Term.is_closed(T2, d), closed(ds, ks, n, a, a2, ra, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), K.and.l(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc)))), closed(ds, ks, n, b, b2, rb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), K.and.l(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc)))), closed(ds, ks, n, T, T2, rT, d, K.and.r(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), Th.Term.is_closed(T, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.rwt{+e, +e2, +P, +P2, +f, +f2, re, rP, rf, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Rwt{e2, P2, f2}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      and3(Th.Term.is_closed(e2, d), Th.Term.is_closed(P2, 2n+d), Th.Term.is_closed(f2, d), closed(ds, ks, n, e, e2, re, d, K.and.l(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d), K.and.l(Bool.and(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc)))), closed(ds, ks, n, P, P2, rP, 2n+d, K.and.r(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d), K.and.l(Bool.and(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc)))), closed(ds, ks, n, f, f2, rf, d, K.and.r(Bool.and(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), (%et : {Th.Term.is_closed(_, d) == True{} : Bool}; hc))))
    case U.efq{+et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Efq{}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case U.hid{+k, +hk, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Ref{k}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case U.old{+k, +hk, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Ref{k}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case U.cut{+k, +hk, +en, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Efq{}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case U.out{+k, +hk, +eo, +et, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Efq{}, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case U.new{+k, +hk, +nm, +T, +v, +o, +x, +eg, +ec, +cx, r, +et, +ew}:
      %Equal.sym(Bk.Term, w, x, ew) : {Th.Term.is_closed(_, d) == True{} : Bool}
      Fr.closed_more(x, d, cx)

# Shifts and substitutions
# ------------------------

def shifts(+ds: Defs(), +ks: Names(), -n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>, +d: Nat, +c: Nat) -> U<ds, ks, n, Ev.Term.shift(t, d, c), Ev.Term.shift(w, d, c)>:
  match u:
    case U.var{+i, +et, +ew}:
      U.var{Ev.Term.shift.at(Nat.is_lt(i, c), i, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Var{i}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Var{i}, ew)}
    case U.enu{+ns, +et, +ew}:
      U.enu{ns, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Enu{ns}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Enu{ns}, ew)}
    case U.lab{+k, +et, +ew}:
      U.lab{k, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Lab{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Lab{k}, ew)}
    case U.rfl{+et, +ew}:
      U.rfl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Rfl{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Rfl{}, ew)}
    case U.ann{+x, +x2, +T, +T2, rx, rT, +et, +ew}:
      U.ann{Ev.Term.shift(x, d, c), Ev.Term.shift(x2, d, c), Ev.Term.shift(T, d, c), Ev.Term.shift(T2, d, c), shifts(ds, ks, n, x, x2, rx, d, c), shifts(ds, ks, n, T, T2, rT, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Ann{x, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Ann{x2, T2}, ew)}
    case U.lett{+q, +v, +v2, +f, +f2, rv, rf, +et, +ew}:
      U.lett{q, Ev.Term.shift(v, d, c), Ev.Term.shift(v2, d, c), Ev.Term.shift(f, d, 1n+c), Ev.Term.shift(f2, d, 1n+c), shifts(ds, ks, n, v, v2, rv, d, c), shifts(ds, ks, n, f, f2, rf, d, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Let{q, v, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Let{q, v2, f2}, ew)}
    case U.typ{+g, +g2, rg, +et, +ew}:
      U.typ{Ev.Term.shift(g, d, c), Ev.Term.shift(g2, d, c), shifts(ds, ks, n, g, g2, rg, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Typ{g}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Typ{g2}, ew)}
    case U.min{+a, +a2, +b, +b2, ra, rb, +et, +ew}:
      U.min{Ev.Term.shift(a, d, c), Ev.Term.shift(a2, d, c), Ev.Term.shift(b, d, c), Ev.Term.shift(b2, d, c), shifts(ds, ks, n, a, a2, ra, d, c), shifts(ds, ks, n, b, b2, rb, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Min{a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Min{a2, b2}, ew)}
    case U.all{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      U.all{q, Ev.Term.shift(A, d, c), Ev.Term.shift(A2, d, c), Ev.Term.shift(B, d, 1n+c), Ev.Term.shift(B2, d, 1n+c), shifts(ds, ks, n, A, A2, rA, d, c), shifts(ds, ks, n, B, B2, rB, d, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.All{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.All{q, A2, B2}, ew)}
    case U.lam{+q, +f, +f2, rf, +et, +ew}:
      U.lam{q, Ev.Term.shift(f, d, 1n+c), Ev.Term.shift(f2, d, 1n+c), shifts(ds, ks, n, f, f2, rf, d, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Lam{q, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Lam{q, f2}, ew)}
    case U.app{+q, +f, +f2, +x, +x2, rf, rx, +et, +ew}:
      U.app{q, Ev.Term.shift(f, d, c), Ev.Term.shift(f2, d, c), Ev.Term.shift(x, d, c), Ev.Term.shift(x2, d, c), shifts(ds, ks, n, f, f2, rf, d, c), shifts(ds, ks, n, x, x2, rx, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.App{q, f, x}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.App{q, f2, x2}, ew)}
    case U.sig{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      U.sig{q, Ev.Term.shift(A, d, c), Ev.Term.shift(A2, d, c), Ev.Term.shift(B, d, 1n+c), Ev.Term.shift(B2, d, 1n+c), shifts(ds, ks, n, A, A2, rA, d, c), shifts(ds, ks, n, B, B2, rB, d, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Sig{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Sig{q, A2, B2}, ew)}
    case U.tup{+q, +a, +a2, +b, +b2, ra, rb, +et, +ew}:
      U.tup{q, Ev.Term.shift(a, d, c), Ev.Term.shift(a2, d, c), Ev.Term.shift(b, d, c), Ev.Term.shift(b2, d, c), shifts(ds, ks, n, a, a2, ra, d, c), shifts(ds, ks, n, b, b2, rb, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Tup{q, a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Tup{q, a2, b2}, ew)}
    case U.prj{+h, +h2, rh, +et, +ew}:
      U.prj{Ev.Term.shift(h, d, c), Ev.Term.shift(h2, d, c), shifts(ds, ks, n, h, h2, rh, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Prj{h}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Prj{h2}, ew)}
    case U.mat{+k, +h, +h2, +m, +m2, rh, rm, +et, +ew}:
      U.mat{k, Ev.Term.shift(h, d, c), Ev.Term.shift(h2, d, c), Ev.Term.shift(m, d, c), Ev.Term.shift(m2, d, c), shifts(ds, ks, n, h, h2, rh, d, c), shifts(ds, ks, n, m, m2, rm, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Mat{k, h, m}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Mat{k, h2, m2}, ew)}
    case U.eql{+a, +a2, +b, +b2, +T, +T2, ra, rb, rT, +et, +ew}:
      U.eql{Ev.Term.shift(a, d, c), Ev.Term.shift(a2, d, c), Ev.Term.shift(b, d, c), Ev.Term.shift(b2, d, c), Ev.Term.shift(T, d, c), Ev.Term.shift(T2, d, c), shifts(ds, ks, n, a, a2, ra, d, c), shifts(ds, ks, n, b, b2, rb, d, c), shifts(ds, ks, n, T, T2, rT, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Eql{a, b, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Eql{a2, b2, T2}, ew)}
    case U.rwt{+e, +e2, +P, +P2, +f, +f2, re, rP, rf, +et, +ew}:
      U.rwt{Ev.Term.shift(e, d, c), Ev.Term.shift(e2, d, c), Ev.Term.shift(P, d, 2n+c), Ev.Term.shift(P2, d, 2n+c), Ev.Term.shift(f, d, c), Ev.Term.shift(f2, d, c), shifts(ds, ks, n, e, e2, re, d, c), shifts(ds, ks, n, P, P2, rP, d, 2n+c), shifts(ds, ks, n, f, f2, rf, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Rwt{e, P, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Rwt{e2, P2, f2}, ew)}
    case U.efq{+et, +ew}:
      U.efq{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Efq{}, ew)}
    case U.hid{+k, +hk, +et, +ew}:
      U.hid{k, hk, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Ref{k}, ew)}
    case U.old{+k, +hk, +et, +ew}:
      U.old{k, hk, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Ref{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Ref{k}, ew)}
    case U.cut{+k, +hk, +en, +et, +ew}:
      U.cut{k, hk, en, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Ref{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Efq{}, ew)}
    case U.out{+k, +hk, +eo, +et, +ew}:
      U.out{k, hk, eo, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Ref{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, Bk.Term.Efq{}, ew)}
    case U.new{+k, +hk, +nm, +T, +v, +o, +x, +eg, +ec, +cx, r, +et, +ew}:
      U.new{k, hk, nm, T, v, o, x, eg, ec, cx, r, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Ref{k}, et), Equal.trans(Bk.Term, Ev.Term.shift(w, d, c), Ev.Term.shift(x, d, c), x, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), w, x, ew), Equal.sym(Bk.Term, x, Ev.Term.shift(x, d, c), MS.closed_up(x, d, c, cx)))}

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

def Us.at(lt: Bool, +ds: Defs(), +ks: Names(), +n: Nat, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Us<ds, ks, n, e, e2>, +p: Nat, +i: Nat) -> U<ds, ks, n, Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)), Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e2, Nat.sub(i, 1n+p)), 1n+p, 0n))>:
  match lt:
    case True{}:
      U.var{i, {==}, {==}}
    case False{}:
      shifts(ds, ks, n, Ev.Env.sub(e, Nat.sub(i, 1n+p)), Ev.Env.sub(e2, Nat.sub(i, 1n+p)), Us.get(ds, ks, n, e, e2, pe, Nat.sub(i, 1n+p)), 1n+p, 0n)

def Us.lift(+ds: Defs(), +ks: Names(), +n: Nat, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Us<ds, ks, n, e, e2>, d: Nat, +i: Nat) -> U<ds, ks, n, Ev.Term.lift(e, d, i), Ev.Term.lift(e2, d, i)>:
  match d:
    case 0n:
      Us.get(ds, ks, n, e, e2, pe, i)
    case 1n++p:
      Us.at(Nat.is_lt(i, 1n+p), ds, ks, n, e, e2, pe, p, i)

def substs(+ds: Defs(), +ks: Names(), +n: Nat, -t: Bk.Term, -w: Bk.Term, u: U<ds, ks, n, t, w>, +y1: List<&2, Bk.Term>, +y2: List<&2, Bk.Term>, +pe: Us<ds, ks, n, y1, y2>, +d: Nat) -> U<ds, ks, n, Ev.Term.subst(t, y1, d), Ev.Term.subst(w, y2, d)>:
  match u:
    case U.var{+i, +et, +ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : U<ds, ks, n, Ev.Term.subst(_, y1, d), Ev.Term.subst(w, y2, d)>
      %Equal.sym(Bk.Term, w, Bk.Term.Var{i}, ew) : U<ds, ks, n, Ev.Term.subst(Bk.Term.Var{i}, y1, d), Ev.Term.subst(_, y2, d)>
      Us.lift(ds, ks, n, y1, y2, pe, d, i)
    case U.enu{+ns, +et, +ew}:
      U.enu{ns, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Enu{ns}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Enu{ns}, ew)}
    case U.lab{+k, +et, +ew}:
      U.lab{k, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Lab{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Lab{k}, ew)}
    case U.rfl{+et, +ew}:
      U.rfl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Rfl{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Rfl{}, ew)}
    case U.ann{+x, +x2, +T, +T2, rx, rT, +et, +ew}:
      U.ann{Ev.Term.subst(x, y1, d), Ev.Term.subst(x2, y2, d), Ev.Term.subst(T, y1, d), Ev.Term.subst(T2, y2, d), substs(ds, ks, n, x, x2, rx, y1, y2, pe, d), substs(ds, ks, n, T, T2, rT, y1, y2, pe, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Ann{x, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Ann{x2, T2}, ew)}
    case U.lett{+q, +v, +v2, +f, +f2, rv, rf, +et, +ew}:
      U.lett{q, Ev.Term.subst(v, y1, d), Ev.Term.subst(v2, y2, d), Ev.Term.subst(f, y1, 1n+d), Ev.Term.subst(f2, y2, 1n+d), substs(ds, ks, n, v, v2, rv, y1, y2, pe, d), substs(ds, ks, n, f, f2, rf, y1, y2, pe, 1n+d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Let{q, v, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Let{q, v2, f2}, ew)}
    case U.typ{+g, +g2, rg, +et, +ew}:
      U.typ{Ev.Term.subst(g, y1, d), Ev.Term.subst(g2, y2, d), substs(ds, ks, n, g, g2, rg, y1, y2, pe, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Typ{g}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Typ{g2}, ew)}
    case U.min{+a, +a2, +b, +b2, ra, rb, +et, +ew}:
      U.min{Ev.Term.subst(a, y1, d), Ev.Term.subst(a2, y2, d), Ev.Term.subst(b, y1, d), Ev.Term.subst(b2, y2, d), substs(ds, ks, n, a, a2, ra, y1, y2, pe, d), substs(ds, ks, n, b, b2, rb, y1, y2, pe, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Min{a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Min{a2, b2}, ew)}
    case U.all{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      U.all{q, Ev.Term.subst(A, y1, d), Ev.Term.subst(A2, y2, d), Ev.Term.subst(B, y1, 1n+d), Ev.Term.subst(B2, y2, 1n+d), substs(ds, ks, n, A, A2, rA, y1, y2, pe, d), substs(ds, ks, n, B, B2, rB, y1, y2, pe, 1n+d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.All{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.All{q, A2, B2}, ew)}
    case U.lam{+q, +f, +f2, rf, +et, +ew}:
      U.lam{q, Ev.Term.subst(f, y1, 1n+d), Ev.Term.subst(f2, y2, 1n+d), substs(ds, ks, n, f, f2, rf, y1, y2, pe, 1n+d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Lam{q, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Lam{q, f2}, ew)}
    case U.app{+q, +f, +f2, +x, +x2, rf, rx, +et, +ew}:
      U.app{q, Ev.Term.subst(f, y1, d), Ev.Term.subst(f2, y2, d), Ev.Term.subst(x, y1, d), Ev.Term.subst(x2, y2, d), substs(ds, ks, n, f, f2, rf, y1, y2, pe, d), substs(ds, ks, n, x, x2, rx, y1, y2, pe, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.App{q, f, x}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.App{q, f2, x2}, ew)}
    case U.sig{+q, +A, +A2, +B, +B2, rA, rB, +et, +ew}:
      U.sig{q, Ev.Term.subst(A, y1, d), Ev.Term.subst(A2, y2, d), Ev.Term.subst(B, y1, 1n+d), Ev.Term.subst(B2, y2, 1n+d), substs(ds, ks, n, A, A2, rA, y1, y2, pe, d), substs(ds, ks, n, B, B2, rB, y1, y2, pe, 1n+d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Sig{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Sig{q, A2, B2}, ew)}
    case U.tup{+q, +a, +a2, +b, +b2, ra, rb, +et, +ew}:
      U.tup{q, Ev.Term.subst(a, y1, d), Ev.Term.subst(a2, y2, d), Ev.Term.subst(b, y1, d), Ev.Term.subst(b2, y2, d), substs(ds, ks, n, a, a2, ra, y1, y2, pe, d), substs(ds, ks, n, b, b2, rb, y1, y2, pe, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Tup{q, a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Tup{q, a2, b2}, ew)}
    case U.prj{+h, +h2, rh, +et, +ew}:
      U.prj{Ev.Term.subst(h, y1, d), Ev.Term.subst(h2, y2, d), substs(ds, ks, n, h, h2, rh, y1, y2, pe, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Prj{h}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Prj{h2}, ew)}
    case U.mat{+k, +h, +h2, +m, +m2, rh, rm, +et, +ew}:
      U.mat{k, Ev.Term.subst(h, y1, d), Ev.Term.subst(h2, y2, d), Ev.Term.subst(m, y1, d), Ev.Term.subst(m2, y2, d), substs(ds, ks, n, h, h2, rh, y1, y2, pe, d), substs(ds, ks, n, m, m2, rm, y1, y2, pe, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Mat{k, h, m}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Mat{k, h2, m2}, ew)}
    case U.eql{+a, +a2, +b, +b2, +T, +T2, ra, rb, rT, +et, +ew}:
      U.eql{Ev.Term.subst(a, y1, d), Ev.Term.subst(a2, y2, d), Ev.Term.subst(b, y1, d), Ev.Term.subst(b2, y2, d), Ev.Term.subst(T, y1, d), Ev.Term.subst(T2, y2, d), substs(ds, ks, n, a, a2, ra, y1, y2, pe, d), substs(ds, ks, n, b, b2, rb, y1, y2, pe, d), substs(ds, ks, n, T, T2, rT, y1, y2, pe, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Eql{a, b, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Eql{a2, b2, T2}, ew)}
    case U.rwt{+e, +e2, +P, +P2, +f, +f2, re, rP, rf, +et, +ew}:
      U.rwt{Ev.Term.subst(e, y1, d), Ev.Term.subst(e2, y2, d), Ev.Term.subst(P, y1, 2n+d), Ev.Term.subst(P2, y2, 2n+d), Ev.Term.subst(f, y1, d), Ev.Term.subst(f2, y2, d), substs(ds, ks, n, e, e2, re, y1, y2, pe, d), substs(ds, ks, n, P, P2, rP, y1, y2, pe, 2n+d), substs(ds, ks, n, f, f2, rf, y1, y2, pe, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Rwt{e, P, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Rwt{e2, P2, f2}, ew)}
    case U.efq{+et, +ew}:
      U.efq{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Efq{}, ew)}
    case U.hid{+k, +hk, +et, +ew}:
      U.hid{k, hk, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Ref{k}, ew)}
    case U.old{+k, +hk, +et, +ew}:
      U.old{k, hk, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Ref{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Ref{k}, ew)}
    case U.cut{+k, +hk, +en, +et, +ew}:
      U.cut{k, hk, en, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Ref{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Efq{}, ew)}
    case U.out{+k, +hk, +eo, +et, +ew}:
      U.out{k, hk, eo, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Ref{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, Bk.Term.Efq{}, ew)}
    case U.new{+k, +hk, +nm, +T, +v, +o, +x, +eg, +ec, +cx, r, +et, +ew}:
      U.new{k, hk, nm, T, v, o, x, eg, ec, cx, r, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y1, d), t, Bk.Term.Ref{k}, et), Equal.trans(Bk.Term, Ev.Term.subst(w, y2, d), Ev.Term.subst(x, y2, d), x, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, y2, d), w, x, ew), Equal.sym(Bk.Term, x, Ev.Term.subst(x, y2, d), MS.closed_any(x, y2, d, cx)))}

def insts(+ds: Defs(), +ks: Names(), +n: Nat, -f: Bk.Term, -f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, uf: U<ds, ks, n, f, f2>, +ux: U<ds, ks, n, x, x2>) -> U<ds, ks, n, Ev.Term.inst(f, x), Ev.Term.inst(f2, x2)>:
  substs(ds, ks, n, f, f2, uf, Con{x, Nil{}}, Con{x2, Nil{}}, Us.con{x, x2, Nil{}, Nil{}, ux, Us.nil{{==}, {==}}, {==}, {==}}, 0n)
