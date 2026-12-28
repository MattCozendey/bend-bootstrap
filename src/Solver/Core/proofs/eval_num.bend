import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/meta_fits.bend as MF
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./eval_runs.bend as R

# The known bodies on runs of successors
# ======================================
#
# Nat.add, Nat.double, Nat.cmp, Nat.sub and Nat.mul with the bodies of known_terms.bend, on k successors, at
# any quantity: the calls that are left have the quantities of the body.

def Zn() -> Mg.Name:
  K.Nm([90, 101, 114, 111])

def Sn() -> Mg.Name:
  K.Nm([83, 117, 99, 99])

def Un() -> Mg.Name:
  K.Nm([40, 41])

def Suc(X: Bk.Term) -> Bk.Term:
  Mg.Suc(Sn(), Un(), X)

def Sucs(n: Nat, X: Bk.Term) -> Bk.Term:
  Mg.Sucs(n, Sn(), Un(), X)

def Zero() -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Zn()}, Bk.Term.Lab{Un()}}

# f on x at p, on y at q
def On(p: Bk.Quan, q: Bk.Quan, f: Bk.Term, x: Bk.Term, y: Bk.Term) -> Bk.Term:
  Bk.Term.App{q, Bk.Term.App{p, f, x}, y}

# the case of a number: z for zero, h on what is before a successor
def Case(z: Bk.Term, h: Bk.Term) -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Zn(), Bk.Term.Mat{Un(), z, Bk.Term.Efq{}}, Bk.Term.Mat{Sn(), Bk.Term.Prj{h}, Bk.Term.Efq{}}}}

# λx. λ{(): f}
def Arm(p: Bk.Quan, f: Bk.Term) -> Bk.Term:
  Bk.Term.Lam{p, Bk.Term.Mat{Un(), f, Bk.Term.Efq{}}}

# One step of a case
# ------------------

def unit(-ds: R.Ds, +q: Bk.Quan, +h: Bk.Term) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Mat{Un(), h, Bk.Term.Efq{}}, Bk.Term.Lab{Un()}}, h):
  R.hit(ds, q, Un(), h, Bk.Term.Efq{})

def case_zero(-ds: R.Ds, +q: Bk.Quan, +z: Bk.Term, +h: Bk.Term) -> R.Run(ds, Bk.Term.App{q, Case(z, h), Zero()}, z):
  +M = {Bk.Term.Mat{Sn(), Bk.Term.Prj{h}, Bk.Term.Efq{}} : Bk.Term}
  +Z = {Bk.Term.Mat{Un(), z, Bk.Term.Efq{}} : Bk.Term}
  R.trans(ds, Bk.Term.App{q, Case(z, h), Zero()}, Bk.Term.App{q, Bk.Term.App{q, Bk.Term.Mat{Zn(), Z, M}, Bk.Term.Lab{Zn()}}, Bk.Term.Lab{Un()}}, z,
    R.split(ds, q, Bk.Quan.Q1{}, Bk.Term.Mat{Zn(), Z, M}, Bk.Term.Lab{Zn()}, Bk.Term.Lab{Un()}),
    R.trans(ds, Bk.Term.App{q, Bk.Term.App{q, Bk.Term.Mat{Zn(), Z, M}, Bk.Term.Lab{Zn()}}, Bk.Term.Lab{Un()}}, Bk.Term.App{q, Z, Bk.Term.Lab{Un()}}, z,
      R.app_f(ds, q, Bk.Term.App{q, Bk.Term.Mat{Zn(), Z, M}, Bk.Term.Lab{Zn()}}, Z, Bk.Term.Lab{Un()}, R.hit(ds, q, Zn(), Z, M)),
      unit(ds, q, z)))

def case_suc(-ds: R.Ds, +q: Bk.Quan, +z: Bk.Term, +p: Bk.Quan, +f: Bk.Term, +x: Bk.Term) -> R.Run(ds, Bk.Term.App{q, Case(z, Arm(p, f)), Suc(x)}, Ev.Term.inst(f, x)):
  +E = {Bk.Term.Efq{} : Bk.Term}
  +H = Arm(p, f)
  +S = {Bk.Term.Mat{Sn(), Bk.Term.Prj{H}, E} : Bk.Term}
  +Z = {Bk.Term.Mat{Un(), z, E} : Bk.Term}
  +N = {Bk.Term.Mat{Zn(), Z, S} : Bk.Term}
  +L = {Bk.Term.Lab{Sn()} : Bk.Term}
  +T = {Bk.Term.Tup{Bk.Quan.Q1{}, x, Bk.Term.Lab{Un()}} : Bk.Term}
  +t0 = {Bk.Term.App{q, Case(z, H), Suc(x)} : Bk.Term}
  +t1 = {Bk.Term.App{q, Bk.Term.App{q, N, L}, T} : Bk.Term}
  +t2 = {Bk.Term.App{q, Bk.Term.App{q, S, L}, T} : Bk.Term}
  +t3 = {Bk.Term.App{q, Bk.Term.Prj{H}, T} : Bk.Term}
  +t4 = {Bk.Term.App{q, Bk.Term.App{q, H, x}, Bk.Term.Lab{Un()}} : Bk.Term}
  +g = Ev.Term.inst(f, x)
  +t5 = {Bk.Term.App{q, Bk.Term.Mat{Un(), g, E}, Bk.Term.Lab{Un()}} : Bk.Term}
  R.trans(ds, t0, t1, g, R.split(ds, q, Bk.Quan.Q1{}, N, L, T),
    R.trans(ds, t1, t2, g, R.app_f(ds, q, Bk.Term.App{q, N, L}, Bk.Term.App{q, S, L}, T, R.miss(ds, q, Sn(), Zn(), Z, S, {==})),
      R.trans(ds, t2, t3, g, R.app_f(ds, q, Bk.Term.App{q, S, L}, Bk.Term.Prj{H}, T, R.hit(ds, q, Sn(), Bk.Term.Prj{H}, E)),
        R.trans(ds, t3, t4, g, R.split(ds, q, Bk.Quan.Q1{}, H, x, Bk.Term.Lab{Un()}),
          R.trans(ds, t4, t5, g, R.app_f(ds, q, Bk.Term.App{q, H, x}, Bk.Term.Mat{Un(), g, E}, Bk.Term.Lab{Un()}, R.beta(ds, q, p, Bk.Term.Mat{Un(), f, E}, x)),
            unit(ds, q, g))))))

# Defs
# ----

# the def k has the body v
type Has<-ds: R.Ds, -k: Mg.Name, -v: Bk.Term> is Data:
  Has{n: Mg.Name, T: Bk.Term, o: Bool, g: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}}

def An() -> Mg.Name:
  K.Nm([78, 97, 116, 46, 97, 100, 100])

def Dn() -> Mg.Name:
  K.Nm([78, 97, 116, 46, 100, 111, 117, 98, 108, 101])

def Cn() -> Mg.Name:
  K.Nm([78, 97, 116, 46, 99, 109, 112])

def Bn() -> Mg.Name:
  K.Nm([78, 97, 116, 46, 115, 117, 98])

def Mn() -> Mg.Name:
  K.Nm([78, 97, 116, 46, 109, 117, 108])

def call(-ds: R.Ds, +k: Mg.Name, +v: Bk.Term, h: Has<ds, k, v>, e: {Th.Term.is_closed(v, 0n) == True{} : Bool}, +q: Bk.Quan, +x: Bk.Term) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}, Bk.Term.App{q, v, x}):
  match h:
    case Has{n, T, o, g}:
      R.app_f(ds, q, Bk.Term.Ref{k}, v, x, R.delta(ds, k, n, T, v, o, g, e))

# Sums
# ----

def Q1() -> Bk.Quan:
  Bk.Quan.Q1{}

# k at x and y, with the quantities of a body
def Rec(k: Mg.Name, q: Bk.Quan, x: Bk.Term, y: Bk.Term) -> Bk.Term:
  On(Q1(), q, Bk.Term.Ref{k}, x, y)

def add_one(-ds: R.Ds, h: Has<ds, An(), K.Kt.add()>, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{An()}, Suc(x), y), Suc(Rec(An(), Q1(), x, y))):
  +f = {Bk.Term.Lam{Q1(), Suc(Rec(An(), Q1(), Bk.Term.Var{1n}, Bk.Term.Var{0n}))} : Bk.Term}
  +g = {Bk.Term.Lam{Q1(), Suc(Rec(An(), Q1(), Ev.Term.shift(x, 1n, 0n), Bk.Term.Var{0n}))} : Bk.Term}
  +t = {Bk.Term.App{p, Bk.Term.Ref{An()}, Suc(x)} : Bk.Term}
  R.trans(ds, On(p, q, Bk.Term.Ref{An()}, Suc(x), y), Bk.Term.App{q, g, y}, Suc(Rec(An(), Q1(), x, y)),
    R.app_f(ds, q, t, g, y,
      R.trans(ds, t, Bk.Term.App{p, K.Kt.add(), Suc(x)}, g, call(ds, An(), K.Kt.add(), h, {==}, p, Suc(x)),
        case_suc(ds, p, Bk.Term.Lam{Q1(), Bk.Term.Var{0n}}, Q1(), f, x))),
    (%R.back(x, y) : R.Run(ds, Bk.Term.App{q, g, y}, Suc(Rec(An(), Q1(), _, y)));
     R.beta(ds, q, Q1(), Suc(Rec(An(), Q1(), Ev.Term.shift(x, 1n, 0n), Bk.Term.Var{0n})), y)))

def suc_run(-ds: R.Ds, +x: Bk.Term, +y: Bk.Term, r: R.Run(ds, x, y)) -> R.Run(ds, Suc(x), Suc(y)):
  R.tup_b(ds, Q1(), Bk.Term.Lab{Sn()}, Bk.Term.Tup{Q1(), x, Bk.Term.Lab{Un()}}, Bk.Term.Tup{Q1(), y, Bk.Term.Lab{Un()}}, R.tup_a(ds, Q1(), x, y, Bk.Term.Lab{Un()}, r))

def sucs_run(-ds: R.Ds, n: Nat, +x: Bk.Term, +y: Bk.Term, r: R.Run(ds, x, y)) -> R.Run(ds, Sucs(n, x), Sucs(n, y)):
  match n:
    case 0n:
      r
    case 1n++p:
      suc_run(ds, Sucs(p, x), Sucs(p, y), sucs_run(ds, p, x, y, r))

def add(-ds: R.Ds, k: Nat, +h: Has<ds, An(), K.Kt.add()>, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{An()}, Sucs(1n+k, x), y), Sucs(1n+k, Rec(An(), Q1(), x, y))):
  match k:
    case 0n:
      add_one(ds, h, p, q, x, y)
    case 1n++j:
      R.trans(ds, On(p, q, Bk.Term.Ref{An()}, Sucs(2n+j, x), y), Suc(Rec(An(), Q1(), Sucs(1n+j, x), y)), Sucs(2n+j, Rec(An(), Q1(), x, y)),
        add_one(ds, h, p, q, Sucs(1n+j, x), y),
        suc_run(ds, Rec(An(), Q1(), Sucs(1n+j, x), y), Sucs(1n+j, Rec(An(), Q1(), x, y)), add(ds, j, h, Q1(), Q1(), x, y)))

def add_zero(-ds: R.Ds, h: Has<ds, An(), K.Kt.add()>, +p: Bk.Quan, +q: Bk.Quan, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{An()}, Zero(), y), y):
  +I = {Bk.Term.Lam{Q1(), Bk.Term.Var{0n}} : Bk.Term}
  +t = {Bk.Term.App{p, Bk.Term.Ref{An()}, Zero()} : Bk.Term}
  R.trans(ds, On(p, q, Bk.Term.Ref{An()}, Zero(), y), Bk.Term.App{q, I, y}, y,
    R.app_f(ds, q, t, I, y,
      R.trans(ds, t, Bk.Term.App{p, K.Kt.add(), Zero()}, I, call(ds, An(), K.Kt.add(), h, {==}, p, Zero()),
        case_zero(ds, p, I, Arm(Q1(), Bk.Term.Lam{Q1(), Suc(Rec(An(), Q1(), Bk.Term.Var{1n}, Bk.Term.Var{0n}))})))),
    R.beta(ds, q, Q1(), Bk.Term.Var{0n}, y))

# m + y, for the number m
def add_num(-ds: R.Ds, m: Nat, +h: Has<ds, An(), K.Kt.add()>, +p: Bk.Quan, +q: Bk.Quan, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{An()}, Sucs(m, Zero()), y), Sucs(m, y)):
  match m:
    case 0n:
      add_zero(ds, h, p, q, y)
    case 1n++j:
      R.trans(ds, On(p, q, Bk.Term.Ref{An()}, Sucs(1n+j, Zero()), y), Sucs(1n+j, Rec(An(), Q1(), Zero(), y)), Sucs(1n+j, y),
        add(ds, j, h, p, q, Zero(), y),
        sucs_run(ds, 1n+j, Rec(An(), Q1(), Zero(), y), y, add_zero(ds, h, Q1(), Q1(), y)))

# Doubles
# -------

def Half(x: Bk.Term) -> Bk.Term:
  Bk.Term.App{Q1(), Bk.Term.Ref{Dn()}, x}

def double_one(-ds: R.Ds, h: Has<ds, Dn(), K.Kt.double()>, +q: Bk.Quan, +x: Bk.Term) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Ref{Dn()}, Suc(x)}, Suc(Suc(Half(x)))):
  R.trans(ds, Bk.Term.App{q, Bk.Term.Ref{Dn()}, Suc(x)}, Bk.Term.App{q, K.Kt.double(), Suc(x)}, Suc(Suc(Half(x))),
    call(ds, Dn(), K.Kt.double(), h, {==}, q, Suc(x)),
    case_suc(ds, q, Zero(), Q1(), Suc(Suc(Half(Bk.Term.Var{0n}))), x))

def double(-ds: R.Ds, k: Nat, +h: Has<ds, Dn(), K.Kt.double()>, +q: Bk.Quan, +x: Bk.Term) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Ref{Dn()}, Sucs(1n+k, x)}, Sucs(Nat.double(1n+k), Half(x))):
  match k:
    case 0n:
      double_one(ds, h, q, x)
    case 1n++j:
      R.trans(ds, Bk.Term.App{q, Bk.Term.Ref{Dn()}, Sucs(2n+j, x)}, Suc(Suc(Half(Sucs(1n+j, x)))), Sucs(Nat.double(2n+j), Half(x)),
        double_one(ds, h, q, Sucs(1n+j, x)),
        sucs_run(ds, 2n, Half(Sucs(1n+j, x)), Sucs(Nat.double(1n+j), Half(x)), double(ds, j, h, Q1(), x)))

# Both numbers one less
# ---------------------

# the body of a def k that takes a successor from both of its arguments. a, b: what it gives for zero
def Two(p: Bk.Quan, a: Bk.Term, b: Bk.Term, k: Mg.Name) -> Bk.Term:
  Case(a, Arm(p, Case(b, Arm(Q1(), Rec(k, Q1(), Bk.Term.Var{1n}, Bk.Term.Var{0n})))))

def two_one(-ds: R.Ds, +k: Mg.Name, +pv: Bk.Quan, +a: Bk.Term, +b: Bk.Term, h: Has<ds, k, Two(pv, a, b, k)>, e: {Th.Term.is_closed(Two(pv, a, b, k), 0n) == True{} : Bool}, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{k}, Suc(x), Suc(y)), Rec(k, Q1(), x, y)):
  +v = Two(pv, a, b, k)
  +t = {Bk.Term.App{p, Bk.Term.Ref{k}, Suc(x)} : Bk.Term}
  +f = Case(b, Arm(Q1(), Rec(k, Q1(), Bk.Term.Var{1n}, Bk.Term.Var{0n})))
  +r = Rec(k, Q1(), Ev.Term.shift(x, 1n, 0n), Bk.Term.Var{0n})
  +g = Case(Ev.Term.inst(b, x), Arm(Q1(), r))
  R.trans(ds, On(p, q, Bk.Term.Ref{k}, Suc(x), Suc(y)), Bk.Term.App{q, g, Suc(y)}, Rec(k, Q1(), x, y),
    R.app_f(ds, q, t, g, Suc(y), R.trans(ds, t, Bk.Term.App{p, v, Suc(x)}, g, call(ds, k, v, h, e, p, Suc(x)), case_suc(ds, p, a, pv, f, x))),
    (%R.back(x, y) : R.Run(ds, Bk.Term.App{q, g, Suc(y)}, Rec(k, Q1(), _, y));
     case_suc(ds, q, Ev.Term.inst(b, x), Q1(), r, y)))

def two(-ds: R.Ds, c: Nat, +k: Mg.Name, +pv: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +h: Has<ds, k, Two(pv, a, b, k)>, +e: {Th.Term.is_closed(Two(pv, a, b, k), 0n) == True{} : Bool}, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{k}, Sucs(1n+c, x), Sucs(1n+c, y)), Rec(k, Q1(), x, y)):
  match c:
    case 0n:
      two_one(ds, k, pv, a, b, h, e, p, q, x, y)
    case 1n++j:
      R.trans(ds, On(p, q, Bk.Term.Ref{k}, Sucs(2n+j, x), Sucs(2n+j, y)), Rec(k, Q1(), Sucs(1n+j, x), Sucs(1n+j, y)), Rec(k, Q1(), x, y),
        two_one(ds, k, pv, a, b, h, e, p, q, Sucs(1n+j, x), Sucs(1n+j, y)),
        two(ds, j, k, pv, a, b, h, e, Q1(), Q1(), x, y))

def Tag(k: Mg.Name) -> Bk.Term:
  Bk.Term.Tup{Q1(), Bk.Term.Lab{k}, Bk.Term.Lab{Un()}}

def cmp(-ds: R.Ds, +c: Nat, h: Has<ds, Cn(), K.Kt.cmp()>, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{Cn()}, Sucs(1n+c, x), Sucs(1n+c, y)), Rec(Cn(), Q1(), x, y)):
  two(ds, c, Cn(), Q1(), Case(Tag(K.Nm([69, 81])), Arm(Q1(), Tag(K.Nm([76, 84])))), Tag(K.Nm([71, 84])), h, {==}, p, q, x, y)

def sub(-ds: R.Ds, +c: Nat, h: Has<ds, Bn(), K.Kt.sub()>, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{Bn()}, Sucs(1n+c, x), Sucs(1n+c, y)), Rec(Bn(), Q1(), x, y)):
  two(ds, c, Bn(), Bk.Quan.Q2{}, Bk.Term.Lam{Q1(), Zero()}, Suc(Bk.Term.Var{0n}), h, {==}, p, q, x, y)

# Products
# --------

def Q2() -> Bk.Quan:
  Bk.Quan.Q2{}

def mul_one(-ds: R.Ds, h: Has<ds, Mn(), K.Kt.mul()>, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{Mn()}, Suc(x), y), Rec(An(), Q1(), y, Rec(Mn(), Q2(), x, y))):
  +f = {Bk.Term.Lam{Q2(), Rec(An(), Q1(), Bk.Term.Var{0n}, Rec(Mn(), Q2(), Bk.Term.Var{1n}, Bk.Term.Var{0n}))} : Bk.Term}
  +r = Rec(An(), Q1(), Bk.Term.Var{0n}, Rec(Mn(), Q2(), Ev.Term.shift(x, 1n, 0n), Bk.Term.Var{0n}))
  +g = {Bk.Term.Lam{Q2(), r} : Bk.Term}
  +t = {Bk.Term.App{p, Bk.Term.Ref{Mn()}, Suc(x)} : Bk.Term}
  +z = {Bk.Term.Lam{Q2(), Zero()} : Bk.Term}
  R.trans(ds, On(p, q, Bk.Term.Ref{Mn()}, Suc(x), y), Bk.Term.App{q, g, y}, Rec(An(), Q1(), y, Rec(Mn(), Q2(), x, y)),
    R.app_f(ds, q, t, g, y,
      R.trans(ds, t, Bk.Term.App{p, K.Kt.mul(), Suc(x)}, g, call(ds, Mn(), K.Kt.mul(), h, {==}, p, Suc(x)), case_suc(ds, p, z, Q1(), f, x))),
    (%R.back(x, y) : R.Run(ds, Bk.Term.App{q, g, y}, Rec(An(), Q1(), y, Rec(Mn(), Q2(), _, y)));
     R.beta(ds, q, Q2(), r, y)))

def mul_zero(-ds: R.Ds, h: Has<ds, Mn(), K.Kt.mul()>, +p: Bk.Quan, +q: Bk.Quan, +y: Bk.Term) -> R.Run(ds, On(p, q, Bk.Term.Ref{Mn()}, Zero(), y), Zero()):
  +f = {Bk.Term.Lam{Q2(), Rec(An(), Q1(), Bk.Term.Var{0n}, Rec(Mn(), Q2(), Bk.Term.Var{1n}, Bk.Term.Var{0n}))} : Bk.Term}
  +z = {Bk.Term.Lam{Q2(), Zero()} : Bk.Term}
  +t = {Bk.Term.App{p, Bk.Term.Ref{Mn()}, Zero()} : Bk.Term}
  R.trans(ds, On(p, q, Bk.Term.Ref{Mn()}, Zero(), y), Bk.Term.App{q, z, y}, Zero(),
    R.app_f(ds, q, t, z, y,
      R.trans(ds, t, Bk.Term.App{p, K.Kt.mul(), Zero()}, z, call(ds, Mn(), K.Kt.mul(), h, {==}, p, Zero()), case_zero(ds, p, z, Arm(Q1(), f)))),
    R.beta(ds, q, Q2(), Zero(), y))

# m successors of n successors
def sucs_add(m: Nat, +n: Nat, +x: Bk.Term) -> {Sucs(m, Sucs(n, x)) == Sucs(Nat.add(m, n), x) : Bk.Term}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Bk.Term, Bk.Term, t => Suc(t), Sucs(p, Sucs(n, x)), Sucs(Nat.add(p, n), x), sucs_add(p, n, x))

# y is the number m
def mul(-ds: R.Ds, k: Nat, +ha: Has<ds, An(), K.Kt.add()>, +h: Has<ds, Mn(), K.Kt.mul()>, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +m: Nat) -> R.Run(ds, On(p, q, Bk.Term.Ref{Mn()}, Sucs(1n+k, x), Sucs(m, Zero())), Sucs(Nat.mul(1n+k, m), Rec(Mn(), Q2(), x, Sucs(m, Zero())))):
  match k:
    case 0n:
      +y = Sucs(m, Zero())
      +r = Rec(Mn(), Q2(), x, y)
      %Equal.sym(Nat, Nat.add(m, 0n), m, Kt.add.zero(m)) : R.Run(ds, On(p, q, Bk.Term.Ref{Mn()}, Suc(x), y), Sucs(_, r))
      R.trans(ds, On(p, q, Bk.Term.Ref{Mn()}, Suc(x), y), Rec(An(), Q1(), y, r), Sucs(m, r), mul_one(ds, h, p, q, x, y), add_num(ds, m, ha, Q1(), Q1(), r))
    case 1n++j:
      +y = Sucs(m, Zero())
      +n = Nat.mul(1n+j, m)
      +r = Rec(Mn(), Q2(), Sucs(1n+j, x), y)
      +u = Rec(Mn(), Q2(), x, y)
      %sucs_add(m, n, u) : R.Run(ds, On(p, q, Bk.Term.Ref{Mn()}, Sucs(2n+j, x), y), _)
      R.trans(ds, On(p, q, Bk.Term.Ref{Mn()}, Sucs(2n+j, x), y), Rec(An(), Q1(), y, r), Sucs(m, Sucs(n, u)), mul_one(ds, h, p, q, Sucs(1n+j, x), y),
        R.trans(ds, Rec(An(), Q1(), y, r), Sucs(m, r), Sucs(m, Sucs(n, u)), add_num(ds, m, ha, Q1(), Q1(), r),
          sucs_run(ds, m, r, Sucs(n, u), mul(ds, j, ha, h, Q1(), Q2(), x, m))))

# y comes to the number t: y and then z come to t successors of z
def add_run(-ds: R.Ds, +ha: Has<ds, An(), K.Kt.add()>, +t: Nat, +y: Bk.Term, +z: Bk.Term, r: R.Run(ds, y, Sucs(t, Zero()))) -> R.Run(ds, Rec(An(), Q1(), y, z), Sucs(t, z)):
  R.trans(ds, Rec(An(), Q1(), y, z), Rec(An(), Q1(), Sucs(t, Zero()), z), Sucs(t, z),
    R.app_f(ds, Q1(), Bk.Term.App{Q1(), Bk.Term.Ref{An()}, y}, Bk.Term.App{Q1(), Bk.Term.Ref{An()}, Sucs(t, Zero())}, z, R.app_x(ds, Q1(), Bk.Term.Ref{An()}, y, Sucs(t, Zero()), r)),
    add_num(ds, t, ha, Q1(), Q1(), z))

# y comes to the number t, of any rows: 1 + k successors of x times y
def mul_chain(-ds: R.Ds, k: Nat, +ha: Has<ds, An(), K.Kt.add()>, +h: Has<ds, Mn(), K.Kt.mul()>, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term, +t: Nat, +r: R.Run(ds, y, Sucs(t, Zero()))) ->
  R.Run(ds, On(p, q, Bk.Term.Ref{Mn()}, Sucs(1n+k, x), y), Sucs(Nat.mul(1n+k, t), Rec(Mn(), Q2(), x, y))):
  match k:
    case 0n:
      +b = Rec(Mn(), Q2(), x, y)
      %Equal.sym(Nat, Nat.add(t, 0n), t, Kt.add.zero(t)) : R.Run(ds, On(p, q, Bk.Term.Ref{Mn()}, Suc(x), y), Sucs(_, b))
      R.trans(ds, On(p, q, Bk.Term.Ref{Mn()}, Suc(x), y), Rec(An(), Q1(), y, b), Sucs(t, b), mul_one(ds, h, p, q, x, y), add_run(ds, ha, t, y, b, r))
    case 1n++j:
      +b = Rec(Mn(), Q2(), x, y)
      +u = Rec(Mn(), Q2(), Sucs(1n+j, x), y)
      +n = Nat.mul(1n+j, t)
      %sucs_add(t, n, b) : R.Run(ds, On(p, q, Bk.Term.Ref{Mn()}, Sucs(2n+j, x), y), _)
      R.trans(ds, On(p, q, Bk.Term.Ref{Mn()}, Sucs(2n+j, x), y), Rec(An(), Q1(), y, u), Sucs(t, Sucs(n, b)), mul_one(ds, h, p, q, Sucs(1n+j, x), y),
        R.trans(ds, Rec(An(), Q1(), y, u), Sucs(t, u), Sucs(t, Sucs(n, b)), add_run(ds, ha, t, y, u, r),
          sucs_run(ds, t, u, Sucs(n, b), mul_chain(ds, j, ha, h, Q1(), Q2(), x, y, t, r))))
