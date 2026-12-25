import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Shared/shared.bend as Sd
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ./meta_par.bend as MP
import ./part_book.bend as Pb
import ./weak_rel.bend as W

# What U says of w, from t; and the def of a kept name
# ====================================================
#
# The cases are made by a script.

type V1<-A: Bk.Term -> Data, -C: Bk.Term -> Bk.Term, -w: Bk.Term> is Data:
  V1{a: Bk.Term, ra: A(a), e: {w == C(a) : Bk.Term}}

type V2<-A: Bk.Term -> Data, -B: Bk.Term -> Data, -C: Bk.Term -> Bk.Term -> Bk.Term, -w: Bk.Term> is Data:
  V2{a: Bk.Term, b: Bk.Term, ra: A(a), rb: B(b), e: {w == C(a, b) : Bk.Term}}

type V3<-A: Bk.Term -> Data, -B: Bk.Term -> Data, -D: Bk.Term -> Data, -C: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, -w: Bk.Term> is Data:
  V3{a: Bk.Term, b: Bk.Term, c: Bk.Term, ra: A(a), rb: B(b), rc: D(c), e: {w == C(a, b, c) : Bk.Term}}

type VEfq<-ks: W.Names(), -w: Bk.Term> is Data:
  VEfq.same{ew: {w == Bk.Term.Efq{} : Bk.Term}}
  VEfq.hid{k: W.Name(), hk: {Th.Names.has(ks, k) == False{} : Bool}, ew: {w == Bk.Term.Ref{k} : Bk.Term}}

type VRef<-ds: W.Defs(), -ks: W.Names(), -n: Nat, -k: W.Name(), -w: Bk.Term> is Data:
  VRef.old{hk: {Th.Names.has(ks, k) == True{} : Bool}, ew: {w == Bk.Term.Ref{k} : Bk.Term}}
  VRef.cut{en: {n == 0n : Nat}, ew: {w == Bk.Term.Efq{} : Bk.Term}}
  VRef.out{eo: {W.Unf(Ev.Book.get(ds, k)) == False{} : Bool}, ew: {w == Bk.Term.Efq{} : Bk.Term}}
  VRef.new{nm: W.Name(), T: Bk.Term, v: Bk.Term, o: Bool, x: Bk.Term, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{nm, T, v, o}} : Maybe<Bk.Def>}, r: W.U<ds, ks, W.Down(n), v, x>, ew: {w == x : Bk.Term}}

def View(+ds: W.Defs(), +ks: W.Names(), +n: Nat, t: Bk.Term, +w: Bk.Term) -> Data:
  match t:
    case Bk.Term.Ref{k}:
      VRef<ds, ks, n, k, w>
    case Bk.Term.Efq{}:
      VEfq<ks, w>
    case Bk.Term.Var{i}:
      {w == Bk.Term.Var{i} : Bk.Term}
    case Bk.Term.Enu{ns}:
      {w == Bk.Term.Enu{ns} : Bk.Term}
    case Bk.Term.Lab{k}:
      {w == Bk.Term.Lab{k} : Bk.Term}
    case Bk.Term.Rfl{}:
      {w == Bk.Term.Rfl{} : Bk.Term}
    case Bk.Term.Ann{x, T}:
      V2<(y => W.U<ds, ks, n, x, y>), (z => W.U<ds, ks, n, T, z>), (y => z => Bk.Term.Ann{y, z}), w>
    case Bk.Term.Let{q, v, f}:
      V2<(y => W.U<ds, ks, n, v, y>), (z => W.U<ds, ks, n, f, z>), (y => z => Bk.Term.Let{q, y, z}), w>
    case Bk.Term.Typ{g}:
      V1<(y => W.U<ds, ks, n, g, y>), (y => Bk.Term.Typ{y}), w>
    case Bk.Term.Min{a, b}:
      V2<(y => W.U<ds, ks, n, a, y>), (z => W.U<ds, ks, n, b, z>), (y => z => Bk.Term.Min{y, z}), w>
    case Bk.Term.All{q, A, B}:
      V2<(y => W.U<ds, ks, n, A, y>), (z => W.U<ds, ks, n, B, z>), (y => z => Bk.Term.All{q, y, z}), w>
    case Bk.Term.Lam{q, f}:
      V1<(y => W.U<ds, ks, n, f, y>), (y => Bk.Term.Lam{q, y}), w>
    case Bk.Term.App{q, f, x}:
      V2<(y => W.U<ds, ks, n, f, y>), (z => W.U<ds, ks, n, x, z>), (y => z => Bk.Term.App{q, y, z}), w>
    case Bk.Term.Sig{q, A, B}:
      V2<(y => W.U<ds, ks, n, A, y>), (z => W.U<ds, ks, n, B, z>), (y => z => Bk.Term.Sig{q, y, z}), w>
    case Bk.Term.Tup{q, a, b}:
      V2<(y => W.U<ds, ks, n, a, y>), (z => W.U<ds, ks, n, b, z>), (y => z => Bk.Term.Tup{q, y, z}), w>
    case Bk.Term.Prj{h}:
      V1<(y => W.U<ds, ks, n, h, y>), (y => Bk.Term.Prj{y}), w>
    case Bk.Term.Mat{k, h, m}:
      V2<(y => W.U<ds, ks, n, h, y>), (z => W.U<ds, ks, n, m, z>), (y => z => Bk.Term.Mat{k, y, z}), w>
    case Bk.Term.Eql{a, b, T}:
      V3<(y => W.U<ds, ks, n, a, y>), (z => W.U<ds, ks, n, b, z>), (o => W.U<ds, ks, n, T, o>), (y => z => o => Bk.Term.Eql{y, z, o}), w>
    case Bk.Term.Rwt{e, P, f}:
      V3<(y => W.U<ds, ks, n, e, y>), (z => W.U<ds, ks, n, P, z>), (o => W.U<ds, ks, n, f, o>), (y => z => o => Bk.Term.Rwt{y, z, o}), w>

def view(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -t: Bk.Term, -w: Bk.Term, u: W.U<ds, ks, n, t, w>) -> View(ds, ks, n, t, w):
  match u:
    case W.U.var{+i, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : View(ds, ks, n, _, w)
      ew
    case W.U.enu{+ns, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Enu{ns}, et) : View(ds, ks, n, _, w)
      ew
    case W.U.lab{+k, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : View(ds, ks, n, _, w)
      ew
    case W.U.rfl{et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : View(ds, ks, n, _, w)
      ew
    case W.U.ann{+x, +x2, +T, +T2, rx, rT, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : View(ds, ks, n, _, w)
      V2{x2, T2, rx, rT, ew}
    case W.U.lett{+q, +v, +v2, +f, +f2, rv, rf, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : View(ds, ks, n, _, w)
      V2{v2, f2, rv, rf, ew}
    case W.U.typ{+g, +g2, rg, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Typ{g}, et) : View(ds, ks, n, _, w)
      V1{g2, rg, ew}
    case W.U.min{+a, +a2, +b, +b2, ra, rb, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : View(ds, ks, n, _, w)
      V2{a2, b2, ra, rb, ew}
    case W.U.all{+q, +A, +A2, +B, +B2, rA, rB, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.All{q, A, B}, et) : View(ds, ks, n, _, w)
      V2{A2, B2, rA, rB, ew}
    case W.U.lam{+q, +f, +f2, rf, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : View(ds, ks, n, _, w)
      V1{f2, rf, ew}
    case W.U.app{+q, +f, +f2, +x, +x2, rf, rx, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : View(ds, ks, n, _, w)
      V2{f2, x2, rf, rx, ew}
    case W.U.sig{+q, +A, +A2, +B, +B2, rA, rB, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A, B}, et) : View(ds, ks, n, _, w)
      V2{A2, B2, rA, rB, ew}
    case W.U.tup{+q, +a, +a2, +b, +b2, ra, rb, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : View(ds, ks, n, _, w)
      V2{a2, b2, ra, rb, ew}
    case W.U.prj{+h, +h2, rh, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : View(ds, ks, n, _, w)
      V1{h2, rh, ew}
    case W.U.mat{+k, +h, +h2, +m, +m2, rh, rm, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : View(ds, ks, n, _, w)
      V2{h2, m2, rh, rm, ew}
    case W.U.eql{+a, +a2, +b, +b2, +T, +T2, ra, rb, rT, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, T}, et) : View(ds, ks, n, _, w)
      V3{a2, b2, T2, ra, rb, rT, ew}
    case W.U.rwt{+e, +e2, +P, +P2, +f, +f2, re, rP, rf, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : View(ds, ks, n, _, w)
      V3{e2, P2, f2, re, rP, rf, ew}
    case W.U.efq{et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : View(ds, ks, n, _, w)
      VEfq.same{ew}
    case W.U.hid{k, hk, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : View(ds, ks, n, _, w)
      VEfq.hid{k, hk, ew}
    case W.U.old{+k, hk, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : View(ds, ks, n, _, w)
      VRef.old{hk, ew}
    case W.U.cut{+k, hk, en, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : View(ds, ks, n, _, w)
      VRef.cut{en, ew}
    case W.U.out{+k, hk, eo, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : View(ds, ks, n, _, w)
      VRef.out{eo, ew}
    case W.U.new{+k, hk, nm, T, v, o, x, eg, ec, cx, r, et, ew}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : View(ds, ks, n, _, w)
      VRef.new{nm, T, v, o, x, eg, r, ew}

# The def of a name
# -----------------

def Zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def nat_no(-A: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> A:
  K.ff(A, Equal.cong(Nat, Bool, m => Zero(m), 1n+n, 0n, e))

# the def names only defs of ks
def In(m: Maybe<Bk.Def>, +ks: W.Names()) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{Bk.Def{_, T, v, _}}:
      Sl.Term.within(T, ks) && Sl.Term.within(v, ks)

def in_if(b: Bool, +ks: W.Names(), -n: W.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, -m: Maybe<Bk.Def>, h: {Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)) == True{} : Bool}, r: {In(m, ks) == True{} : Bool}) -> {In(Ev.Book.get.if(b, Bk.Def{n, T, v, o}, m), ks) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      r

def in_get(ms: W.Defs(), +ks: W.Names(), +k: W.Name(), +h: {Sl.Defs.within(ms, ks) == True{} : Bool}) -> {In(Ev.Book.get(ms, k), ks) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      in_if(Sd.Name.is_eq(n, k), ks, n, T, v, o, Ev.Book.get(rest, k), K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), h), in_get(rest, ks, k, K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), h)))

# the type and the body of a kept def have only names of ks
def in_def(+ds: W.Defs(), +ks: W.Names(), +k: W.Name(), -nm: W.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, eg: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{Bk.Def{nm, T, v, o}} : Maybe<Bk.Def>}) -> {Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)) == True{} : Bool}:
  %eg : {In(_, ks) == True{} : Bool}
  in_get(D.Defs.keep(ds, ks), ks, k, hw)

# two answers for one name have one body
def one_body(-m: Maybe<Bk.Def>, -n: W.Name(), -T: Bk.Term, +v: Bk.Term, -o: Bool, -n2: W.Name(), -T2: Bk.Term, +v2: Bk.Term, -o2: Bool, e: {m == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, e2: {m == Some{Bk.Def{n2, T2, v2, o2}} : Maybe<Bk.Def>}) -> {v == v2 : Bk.Term}:
  %e2 : {v == MP.Got.body(_) : Bk.Term}
  %Equal.sym(Maybe<Bk.Def>, m, Some{Bk.Def{n, T, v, o}}, e) : {v == MP.Got.body(_) : Bk.Term}
  {==}
