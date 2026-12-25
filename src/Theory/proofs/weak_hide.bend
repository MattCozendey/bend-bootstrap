import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ./meta_par.bend as MP
import ./meta_subst.bend as MS
import ./part_book.bend as Pb
import ./weak_rel.bend as W

# How to make a term that U relates
# =================================
#
# E(t, ks) has the inert Efq in place of each name outside ks: a term of the part with no undefined name.
# cut gives, for each term and each n, a term that U relates to it at n.

def E.ref(b: Bool, k: W.Name()) -> Bk.Term:
  match b:
    case True{}:
      Bk.Term.Ref{k}
    case False{}:
      Bk.Term.Efq{}

def E(t: Bk.Term, +ks: W.Names()) -> Bk.Term:
  match t:
    case Bk.Term.Ref{+k}:
      E.ref(Th.Names.has(ks, k), k)
    case Bk.Term.Var{+i}:
      Bk.Term.Var{i}
    case Bk.Term.Enu{+ns}:
      Bk.Term.Enu{ns}
    case Bk.Term.Lab{+k}:
      Bk.Term.Lab{k}
    case Bk.Term.Rfl{}:
      Bk.Term.Rfl{}
    case Bk.Term.Efq{}:
      Bk.Term.Efq{}
    case Bk.Term.Ann{+x, +T}:
      Bk.Term.Ann{E(x, ks), E(T, ks)}
    case Bk.Term.Let{+q, +v, +f}:
      Bk.Term.Let{q, E(v, ks), E(f, ks)}
    case Bk.Term.Typ{+g}:
      Bk.Term.Typ{E(g, ks)}
    case Bk.Term.Min{+a, +b}:
      Bk.Term.Min{E(a, ks), E(b, ks)}
    case Bk.Term.All{+q, +A, +B}:
      Bk.Term.All{q, E(A, ks), E(B, ks)}
    case Bk.Term.Lam{+q, +f}:
      Bk.Term.Lam{q, E(f, ks)}
    case Bk.Term.App{+q, +f, +x}:
      Bk.Term.App{q, E(f, ks), E(x, ks)}
    case Bk.Term.Sig{+q, +A, +B}:
      Bk.Term.Sig{q, E(A, ks), E(B, ks)}
    case Bk.Term.Tup{+q, +a, +b}:
      Bk.Term.Tup{q, E(a, ks), E(b, ks)}
    case Bk.Term.Prj{+h}:
      Bk.Term.Prj{E(h, ks)}
    case Bk.Term.Mat{+k, +h, +m}:
      Bk.Term.Mat{k, E(h, ks), E(m, ks)}
    case Bk.Term.Eql{+a, +b, +T}:
      Bk.Term.Eql{E(a, ks), E(b, ks), E(T, ks)}
    case Bk.Term.Rwt{+e, +P, +f}:
      Bk.Term.Rwt{E(e, ks), E(P, ks), E(f, ks)}

def hide.ref(b: Bool, -ds: W.Defs(), +ks: W.Names(), -n: Nat, +k: W.Name(), h: {Th.Names.has(ks, k) == b : Bool}) -> W.U<ds, ks, n, E.ref(b, k), Bk.Term.Ref{k}>:
  match b:
    case True{}:
      W.U.old{k, h, {==}, {==}}
    case False{}:
      W.U.hid{k, h, {==}, {==}}

def hide(t: Bk.Term, -ds: W.Defs(), +ks: W.Names(), -n: Nat) -> W.U<ds, ks, n, E(t, ks), t>:
  match t:
    case Bk.Term.Ref{+k}:
      hide.ref(Th.Names.has(ks, k), ds, ks, n, k, {==})
    case Bk.Term.Var{+i}:
      W.U.var{i, {==}, {==}}
    case Bk.Term.Enu{+ns}:
      W.U.enu{ns, {==}, {==}}
    case Bk.Term.Lab{+k}:
      W.U.lab{k, {==}, {==}}
    case Bk.Term.Rfl{}:
      W.U.rfl{{==}, {==}}
    case Bk.Term.Efq{}:
      W.U.efq{{==}, {==}}
    case Bk.Term.Ann{+x, +T}:
      W.U.ann{E(x, ks), x, E(T, ks), T, hide(x, ds, ks, n), hide(T, ds, ks, n), {==}, {==}}
    case Bk.Term.Let{+q, +v, +f}:
      W.U.lett{q, E(v, ks), v, E(f, ks), f, hide(v, ds, ks, n), hide(f, ds, ks, n), {==}, {==}}
    case Bk.Term.Typ{+g}:
      W.U.typ{E(g, ks), g, hide(g, ds, ks, n), {==}, {==}}
    case Bk.Term.Min{+a, +b}:
      W.U.min{E(a, ks), a, E(b, ks), b, hide(a, ds, ks, n), hide(b, ds, ks, n), {==}, {==}}
    case Bk.Term.All{+q, +A, +B}:
      W.U.all{q, E(A, ks), A, E(B, ks), B, hide(A, ds, ks, n), hide(B, ds, ks, n), {==}, {==}}
    case Bk.Term.Lam{+q, +f}:
      W.U.lam{q, E(f, ks), f, hide(f, ds, ks, n), {==}, {==}}
    case Bk.Term.App{+q, +f, +x}:
      W.U.app{q, E(f, ks), f, E(x, ks), x, hide(f, ds, ks, n), hide(x, ds, ks, n), {==}, {==}}
    case Bk.Term.Sig{+q, +A, +B}:
      W.U.sig{q, E(A, ks), A, E(B, ks), B, hide(A, ds, ks, n), hide(B, ds, ks, n), {==}, {==}}
    case Bk.Term.Tup{+q, +a, +b}:
      W.U.tup{q, E(a, ks), a, E(b, ks), b, hide(a, ds, ks, n), hide(b, ds, ks, n), {==}, {==}}
    case Bk.Term.Prj{+h}:
      W.U.prj{E(h, ks), h, hide(h, ds, ks, n), {==}, {==}}
    case Bk.Term.Mat{+k, +h, +m}:
      W.U.mat{k, E(h, ks), h, E(m, ks), m, hide(h, ds, ks, n), hide(m, ds, ks, n), {==}, {==}}
    case Bk.Term.Eql{+a, +b, +T}:
      W.U.eql{E(a, ks), a, E(b, ks), b, E(T, ks), T, hide(a, ds, ks, n), hide(b, ds, ks, n), hide(T, ds, ks, n), {==}, {==}}
    case Bk.Term.Rwt{+e, +P, +f}:
      W.U.rwt{E(e, ks), e, E(P, ks), P, E(f, ks), f, hide(e, ds, ks, n), hide(P, ds, ks, n), hide(f, ds, ks, n), {==}, {==}}

def E.same(t: Bk.Term, +ks: W.Names(), +hw: {Sl.Term.within(t, ks) == True{} : Bool}) -> {E(t, ks) == t : Bk.Term}:
  match t:
    case Bk.Term.Ref{+k}:
      %Equal.sym(Bool, Th.Names.has(ks, k), True{}, hw) : {E.ref(_, k) == Bk.Term.Ref{k} : Bk.Term}
      {==}
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Enu{+ns}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      MS.Cg.Ann(E(x, ks), x, E(T, ks), T, E.same(x, ks, K.and.l(Sl.Term.within(x, ks), Sl.Term.within(T, ks), hw)), E.same(T, ks, K.and.r(Sl.Term.within(x, ks), Sl.Term.within(T, ks), hw)))
    case Bk.Term.Let{+q, +v, +f}:
      MS.Cg.Let(q, E(v, ks), v, E(f, ks), f, E.same(v, ks, K.and.l(Sl.Term.within(v, ks), Sl.Term.within(f, ks), hw)), E.same(f, ks, K.and.r(Sl.Term.within(v, ks), Sl.Term.within(f, ks), hw)))
    case Bk.Term.Typ{+g}:
      MS.Cg.Typ(E(g, ks), g, E.same(g, ks, hw))
    case Bk.Term.Min{+a, +b}:
      MS.Cg.Min(E(a, ks), a, E(b, ks), b, E.same(a, ks, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw)), E.same(b, ks, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw)))
    case Bk.Term.All{+q, +A, +B}:
      MS.Cg.All(q, E(A, ks), A, E(B, ks), B, E.same(A, ks, K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), hw)), E.same(B, ks, K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), hw)))
    case Bk.Term.Lam{+q, +f}:
      MS.Cg.Lam(q, E(f, ks), f, E.same(f, ks, hw))
    case Bk.Term.App{+q, +f, +x}:
      MS.Cg.App(q, E(f, ks), f, E(x, ks), x, E.same(f, ks, K.and.l(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw)), E.same(x, ks, K.and.r(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw)))
    case Bk.Term.Sig{+q, +A, +B}:
      MS.Cg.Sig(q, E(A, ks), A, E(B, ks), B, E.same(A, ks, K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), hw)), E.same(B, ks, K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), hw)))
    case Bk.Term.Tup{+q, +a, +b}:
      MS.Cg.Tup(q, E(a, ks), a, E(b, ks), b, E.same(a, ks, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw)), E.same(b, ks, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw)))
    case Bk.Term.Prj{+h}:
      MS.Cg.Prj(E(h, ks), h, E.same(h, ks, hw))
    case Bk.Term.Mat{+k, +h, +m}:
      MS.Cg.Mat(k, E(h, ks), h, E(m, ks), m, E.same(h, ks, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw)), E.same(m, ks, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw)))
    case Bk.Term.Eql{+a, +b, +T}:
      MS.Cg.Eql(E(a, ks), a, E(b, ks), b, E(T, ks), T, E.same(a, ks, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), K.and.l(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), hw))), E.same(b, ks, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), K.and.l(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), hw))), E.same(T, ks, K.and.r(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), hw)))
    case Bk.Term.Rwt{+e, +P, +f}:
      MS.Cg.Rwt(E(e, ks), e, E(P, ks), P, E(f, ks), f, E.same(e, ks, K.and.l(Sl.Term.within(e, ks), Sl.Term.within(P, ks), K.and.l(Bool.and(Sl.Term.within(e, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), hw))), E.same(P, ks, K.and.r(Sl.Term.within(e, ks), Sl.Term.within(P, ks), K.and.l(Bool.and(Sl.Term.within(e, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), hw))), E.same(f, ks, K.and.r(Bool.and(Sl.Term.within(e, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), hw)))

# a term that has only names of ks is its own
def same(+t: Bk.Term, -ds: W.Defs(), +ks: W.Names(), -n: Nat, +hw: {Sl.Term.within(t, ks) == True{} : Bool}) -> W.U<ds, ks, n, t, t>:
  %E.same(t, ks, hw) : W.U<ds, ks, n, _, t>
  hide(t, ds, ks, n)

type Cut<-ds: W.Defs(), -ks: W.Names(), -n: Nat, -t: Bk.Term> is Data:
  Cut{w: Bk.Term, r: W.U<ds, ks, n, t, w>}

def cut.new(-ds: W.Defs(), -ks: W.Names(), -m: Nat, +k: W.Name(), +hk: {Th.Names.has(ks, k) == False{} : Bool}, +nm: W.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{nm, T, v, o}} : Maybe<Bk.Def>}, +ec: {Th.Term.is_closed(v, 0n) == True{} : Bool}, +dd: W.Defs(), +kk: W.Names(), +ed: {dd == ds : W.Defs()}, +ek: {kk == ks : W.Names()}, c: Cut<ds, ks, m, v>) -> Cut<ds, ks, 1n+m, Bk.Term.Ref{k}>:
  match c:
    case Cut{+w, +r}:
      Cut{w, W.U.new{k, hk, nm, T, v, o, w, eg, ec, W.closed(dd, kk, m, v, w, (%Equal.sym(W.Defs(), dd, ds, ed) : W.U<_, kk, m, v, w>; %Equal.sym(W.Names(), kk, ks, ek) : W.U<ds, _, m, v, w>; r), 0n, ec), r, {==}, {==}}}

def cut.if(b: Bool, +ds: W.Defs(), +ks: W.Names(), -m: Nat, +k: W.Name(), +hk: {Th.Names.has(ks, k) == False{} : Bool}, +nm: W.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{nm, T, v, o}} : Maybe<Bk.Def>}, +ec: {Th.Term.is_closed(v, 0n) == b : Bool}, go: @y: Bk.Term -> Cut<ds, ks, m, y>) -> Cut<ds, ks, 1n+m, Bk.Term.Ref{k}>:
  match b:
    case True{}:
      cut.new(ds, ks, m, k, hk, nm, T, v, o, eg, ec, ds, ks, {==}, {==}, go(v))
    case False{}:
      Cut{Bk.Term.Efq{}, W.U.out{k, hk, (%Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{Bk.Def{nm, T, v, o}}, eg) : {W.Unf(_) == False{} : Bool}; ec), {==}, {==}}}

def cut.def(g: Maybe<Bk.Def>, +ds: W.Defs(), +ks: W.Names(), -m: Nat, +k: W.Name(), +hk: {Th.Names.has(ks, k) == False{} : Bool}, +eg: {Ev.Book.get(ds, k) == g : Maybe<Bk.Def>}, go: @y: Bk.Term -> Cut<ds, ks, m, y>) -> Cut<ds, ks, 1n+m, Bk.Term.Ref{k}>:
  match g:
    case None{}:
      Cut{Bk.Term.Efq{}, W.U.out{k, hk, (%Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), None{}, eg) : {W.Unf(_) == False{} : Bool}; {==}), {==}, {==}}}
    case Some{Bk.Def{+nm, +T, +v, +o}}:
      cut.if(Th.Term.is_closed(v, 0n), ds, ks, m, k, hk, nm, T, v, o, eg, {==}, go)

def cut.ref(b: Bool, +ds: W.Defs(), +ks: W.Names(), -m: Nat, +k: W.Name(), +hk: {Th.Names.has(ks, k) == b : Bool}, go: @y: Bk.Term -> Cut<ds, ks, m, y>) -> Cut<ds, ks, 1n+m, Bk.Term.Ref{k}>:
  match b:
    case True{}:
      Cut{Bk.Term.Ref{k}, W.U.old{k, hk, {==}, {==}}}
    case False{}:
      cut.def(Ev.Book.get(ds, k), ds, ks, m, k, hk, {==}, go)

def cut.zero(b: Bool, -ds: W.Defs(), -ks: W.Names(), +k: W.Name(), +hk: {Th.Names.has(ks, k) == b : Bool}) -> Cut<ds, ks, 0n, Bk.Term.Ref{k}>:
  match b:
    case True{}:
      Cut{Bk.Term.Ref{k}, W.U.old{k, hk, {==}, {==}}}
    case False{}:
      Cut{Bk.Term.Efq{}, W.U.cut{k, hk, {==}, {==}, {==}}}

def cut.ann(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +x: Bk.Term, +T: Bk.Term, cx: Cut<ds, ks, n, x>, cT: Cut<ds, ks, n, T>) -> Cut<ds, ks, n, Bk.Term.Ann{x, T}>:
  match cx cT:
    case Cut{+x2, rx} Cut{+T2, rT}:
      Cut{Bk.Term.Ann{x2, T2}, W.U.ann{x, x2, T, T2, rx, rT, {==}, {==}}}

def cut.lett(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, cv: Cut<ds, ks, n, v>, cf: Cut<ds, ks, n, f>) -> Cut<ds, ks, n, Bk.Term.Let{q, v, f}>:
  match cv cf:
    case Cut{+v2, rv} Cut{+f2, rf}:
      Cut{Bk.Term.Let{q, v2, f2}, W.U.lett{q, v, v2, f, f2, rv, rf, {==}, {==}}}

def cut.typ(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +g: Bk.Term, cg: Cut<ds, ks, n, g>) -> Cut<ds, ks, n, Bk.Term.Typ{g}>:
  match cg:
    case Cut{+g2, rg}:
      Cut{Bk.Term.Typ{g2}, W.U.typ{g, g2, rg, {==}, {==}}}

def cut.min(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +a: Bk.Term, +b: Bk.Term, ca: Cut<ds, ks, n, a>, cb: Cut<ds, ks, n, b>) -> Cut<ds, ks, n, Bk.Term.Min{a, b}>:
  match ca cb:
    case Cut{+a2, ra} Cut{+b2, rb}:
      Cut{Bk.Term.Min{a2, b2}, W.U.min{a, a2, b, b2, ra, rb, {==}, {==}}}

def cut.all(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, cA: Cut<ds, ks, n, A>, cB: Cut<ds, ks, n, B>) -> Cut<ds, ks, n, Bk.Term.All{q, A, B}>:
  match cA cB:
    case Cut{+A2, rA} Cut{+B2, rB}:
      Cut{Bk.Term.All{q, A2, B2}, W.U.all{q, A, A2, B, B2, rA, rB, {==}, {==}}}

def cut.lam(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +q: Bk.Quan, +f: Bk.Term, cf: Cut<ds, ks, n, f>) -> Cut<ds, ks, n, Bk.Term.Lam{q, f}>:
  match cf:
    case Cut{+f2, rf}:
      Cut{Bk.Term.Lam{q, f2}, W.U.lam{q, f, f2, rf, {==}, {==}}}

def cut.app(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, cf: Cut<ds, ks, n, f>, cx: Cut<ds, ks, n, x>) -> Cut<ds, ks, n, Bk.Term.App{q, f, x}>:
  match cf cx:
    case Cut{+f2, rf} Cut{+x2, rx}:
      Cut{Bk.Term.App{q, f2, x2}, W.U.app{q, f, f2, x, x2, rf, rx, {==}, {==}}}

def cut.sig(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, cA: Cut<ds, ks, n, A>, cB: Cut<ds, ks, n, B>) -> Cut<ds, ks, n, Bk.Term.Sig{q, A, B}>:
  match cA cB:
    case Cut{+A2, rA} Cut{+B2, rB}:
      Cut{Bk.Term.Sig{q, A2, B2}, W.U.sig{q, A, A2, B, B2, rA, rB, {==}, {==}}}

def cut.tup(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, ca: Cut<ds, ks, n, a>, cb: Cut<ds, ks, n, b>) -> Cut<ds, ks, n, Bk.Term.Tup{q, a, b}>:
  match ca cb:
    case Cut{+a2, ra} Cut{+b2, rb}:
      Cut{Bk.Term.Tup{q, a2, b2}, W.U.tup{q, a, a2, b, b2, ra, rb, {==}, {==}}}

def cut.prj(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +h: Bk.Term, ch: Cut<ds, ks, n, h>) -> Cut<ds, ks, n, Bk.Term.Prj{h}>:
  match ch:
    case Cut{+h2, rh}:
      Cut{Bk.Term.Prj{h2}, W.U.prj{h, h2, rh, {==}, {==}}}

def cut.mat(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +k: W.Name(), +h: Bk.Term, +m: Bk.Term, ch: Cut<ds, ks, n, h>, cm: Cut<ds, ks, n, m>) -> Cut<ds, ks, n, Bk.Term.Mat{k, h, m}>:
  match ch cm:
    case Cut{+h2, rh} Cut{+m2, rm}:
      Cut{Bk.Term.Mat{k, h2, m2}, W.U.mat{k, h, h2, m, m2, rh, rm, {==}, {==}}}

def cut.eql(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, ca: Cut<ds, ks, n, a>, cb: Cut<ds, ks, n, b>, cT: Cut<ds, ks, n, T>) -> Cut<ds, ks, n, Bk.Term.Eql{a, b, T}>:
  match ca cb cT:
    case Cut{+a2, ra} Cut{+b2, rb} Cut{+T2, rT}:
      Cut{Bk.Term.Eql{a2, b2, T2}, W.U.eql{a, a2, b, b2, T, T2, ra, rb, rT, {==}, {==}}}

def cut.rwt(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, ce: Cut<ds, ks, n, e>, cP: Cut<ds, ks, n, P>, cf: Cut<ds, ks, n, f>) -> Cut<ds, ks, n, Bk.Term.Rwt{e, P, f}>:
  match ce cP cf:
    case Cut{+e2, re} Cut{+P2, rP} Cut{+f2, rf}:
      Cut{Bk.Term.Rwt{e2, P2, f2}, W.U.rwt{e, e2, P, P2, f, f2, re, rP, rf, {==}, {==}}}

def cut(n: Nat, t: Bk.Term, +ds: W.Defs(), +ks: W.Names()) -> Cut<ds, ks, n, t>:
  match n t:
    case 0n Bk.Term.Ref{+k}:
      cut.zero(Th.Names.has(ks, k), ds, ks, k, {==})
    case 1n++m Bk.Term.Ref{+k}:
      cut.ref(Th.Names.has(ks, k), ds, ks, m, k, {==}, y => cut(m, y, ds, ks))
    case +n Bk.Term.Var{+i}:
      Cut{Bk.Term.Var{i}, W.U.var{i, {==}, {==}}}
    case +n Bk.Term.Enu{+ns}:
      Cut{Bk.Term.Enu{ns}, W.U.enu{ns, {==}, {==}}}
    case +n Bk.Term.Lab{+k}:
      Cut{Bk.Term.Lab{k}, W.U.lab{k, {==}, {==}}}
    case +n Bk.Term.Rfl{}:
      Cut{Bk.Term.Rfl{}, W.U.rfl{{==}, {==}}}
    case +n Bk.Term.Efq{}:
      Cut{Bk.Term.Efq{}, W.U.efq{{==}, {==}}}
    case +n Bk.Term.Ann{+x, +T}:
      cut.ann(ds, ks, n, x, T, cut(n, x, ds, ks), cut(n, T, ds, ks))
    case +n Bk.Term.Let{+q, +v, +f}:
      cut.lett(ds, ks, n, q, v, f, cut(n, v, ds, ks), cut(n, f, ds, ks))
    case +n Bk.Term.Typ{+g}:
      cut.typ(ds, ks, n, g, cut(n, g, ds, ks))
    case +n Bk.Term.Min{+a, +b}:
      cut.min(ds, ks, n, a, b, cut(n, a, ds, ks), cut(n, b, ds, ks))
    case +n Bk.Term.All{+q, +A, +B}:
      cut.all(ds, ks, n, q, A, B, cut(n, A, ds, ks), cut(n, B, ds, ks))
    case +n Bk.Term.Lam{+q, +f}:
      cut.lam(ds, ks, n, q, f, cut(n, f, ds, ks))
    case +n Bk.Term.App{+q, +f, +x}:
      cut.app(ds, ks, n, q, f, x, cut(n, f, ds, ks), cut(n, x, ds, ks))
    case +n Bk.Term.Sig{+q, +A, +B}:
      cut.sig(ds, ks, n, q, A, B, cut(n, A, ds, ks), cut(n, B, ds, ks))
    case +n Bk.Term.Tup{+q, +a, +b}:
      cut.tup(ds, ks, n, q, a, b, cut(n, a, ds, ks), cut(n, b, ds, ks))
    case +n Bk.Term.Prj{+h}:
      cut.prj(ds, ks, n, h, cut(n, h, ds, ks))
    case +n Bk.Term.Mat{+k, +h, +m}:
      cut.mat(ds, ks, n, k, h, m, cut(n, h, ds, ks), cut(n, m, ds, ks))
    case +n Bk.Term.Eql{+a, +b, +T}:
      cut.eql(ds, ks, n, a, b, T, cut(n, a, ds, ks), cut(n, b, ds, ks), cut(n, T, ds, ks))
    case +n Bk.Term.Rwt{+e, +P, +f}:
      cut.rwt(ds, ks, n, e, P, f, cut(n, e, ds, ks), cut(n, P, ds, ks), cut(n, f, ds, ks))

# the same for an environment
type Cuts<-ds: W.Defs(), -ks: W.Names(), -n: Nat, -e: List<&2, Bk.Term>> is Data:
  Cuts{e2: List<&2, Bk.Term>, r: W.Us<ds, ks, n, e, e2>}

def cuts.add(-ds: W.Defs(), -ks: W.Names(), -n: Nat, +x: Bk.Term, +e: List<&2, Bk.Term>, c: Cut<ds, ks, n, x>, m: Cuts<ds, ks, n, e>) -> Cuts<ds, ks, n, Con{x, e}>:
  match c m:
    case Cut{+x2, r} Cuts{+e2, q}:
      Cuts{Con{x2, e2}, W.Us.con{x, x2, e, e2, r, q, {==}, {==}}}

def cuts(e: List<&2, Bk.Term>, +ds: W.Defs(), +ks: W.Names(), +n: Nat) -> Cuts<ds, ks, n, e>:
  match e:
    case Nil{}:
      Cuts{Nil{}, W.Us.nil{{==}, {==}}}
    case Con{+x, +rest}:
      cuts.add(ds, ks, n, x, rest, cut(n, x, ds, ks), cuts(rest, ds, ks, n))
