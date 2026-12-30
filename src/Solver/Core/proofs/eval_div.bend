import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/subst.bend as Sb
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./eval_runs.bend as R
import ./eval_num.bend as Nu

# Nat.divmod on numbers
# =====================
#
# With the bodies of known_terms.bend, Nat.divmod.go on four numbers comes to the pair of numbers that Nat.divmod.go of
# Base gives, step by step as it does.

def Gn() -> Mg.Name:
  K.Nm([78, 97, 116, 46, 100, 105, 118, 109, 111, 100, 46, 103, 111])

def Tn() -> Mg.Name:
  K.Nm([84, 117, 112, 108, 101])

def Q1() -> Bk.Quan:
  Bk.Quan.Q1{}

def Num(n: Nat) -> Bk.Term:
  Nu.Sucs(n, Nu.Zero())

# f on a, b, c and d
def A4(f: Bk.Term, a: Bk.Term, b: Bk.Term, c: Bk.Term, d: Bk.Term) -> Bk.Term:
  Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), f, a}, b}, c}, d}

def Go(a: Bk.Term, b: Bk.Term, c: Bk.Term, d: Bk.Term) -> Bk.Term:
  A4(Bk.Term.Ref{Gn()}, a, b, c, d)

# the pair (a, b)
def Res(a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Q1(), Bk.Term.Lab{Tn()}, Bk.Term.Tup{Q1(), a, Bk.Term.Tup{Q1(), b, Bk.Term.Lab{Nu.Un()}}}}

# The body
# --------

def V(i: Nat) -> Bk.Term:
  Bk.Term.Var{i}

def Lam2(f: Bk.Term) -> Bk.Term:
  Bk.Term.Lam{Q1(), Bk.Term.Lam{Q1(), f}}

# n is zero
def Zt() -> Bk.Term:
  Bk.Term.Lam{Q1(), Lam2(Res(V(1n), V(0n)))}

# m is zero, under n - 1
def Zm() -> Bk.Term:
  Lam2(Go(V(2n), V(0n), Nu.Suc(V(1n)), Nu.Zero()))

# m is not, under n - 1 and m - 1
def Gm() -> Bk.Term:
  Lam2(Go(V(3n), V(2n), V(1n), Nu.Suc(V(0n))))

def Fm() -> Bk.Term:
  Nu.Case(Zm(), Nu.Arm(Q1(), Gm()))

def Body() -> Bk.Term:
  Nu.Case(Zt(), Nu.Arm(Bk.Quan.Q2{}, Fm()))

# What is put in for the variables
# --------------------------------

def un2(+x: Bk.Term, +a: Bk.Term, +b: Bk.Term) -> {Ev.Term.subst(Ev.Term.subst(Ev.Term.shift(x, 2n, 0n), Con{a, Nil{}}, 1n), Con{b, Nil{}}, 0n) == x : Bk.Term}:
  %Sb.unshift(x, a, 1n, 0n) : {Ev.Term.subst(_, Con{b, Nil{}}, 0n) == x : Bk.Term}
  R.back(x, b)

def un3(+x: Bk.Term, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term) -> {Ev.Term.subst(Ev.Term.subst(Ev.Term.subst(Ev.Term.shift(x, 3n, 0n), Con{a, Nil{}}, 2n), Con{b, Nil{}}, 1n), Con{c, Nil{}}, 0n) == x : Bk.Term}:
  %Sb.unshift(x, a, 2n, 0n) : {Ev.Term.subst(Ev.Term.subst(_, Con{b, Nil{}}, 1n), Con{c, Nil{}}, 0n) == x : Bk.Term}
  un2(x, b, c)

# The steps
# ---------

# the known bodies are these
def go_is() -> {K.Kt.divgo() == Body() : Bk.Term}:
  {==}

# the def Nat.divmod.go has the body
def Has(-ds: R.Ds) -> Data:
  Nu.Has<ds, Gn(), K.Kt.divgo()>

# f2 for f, before three more arguments
def in3(-ds: R.Ds, +f: Bk.Term, -f2: Bk.Term, +b: Bk.Term, +c: Bk.Term, +d: Bk.Term, r: R.Run(ds, f, f2)) -> R.Run(ds, Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), f, b}, c}, d}, Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), f2, b}, c}, d}):
  R.app_f(ds, Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), f, b}, c}, Bk.Term.App{Q1(), Bk.Term.App{Q1(), f2, b}, c}, d,
    R.app_f(ds, Q1(), Bk.Term.App{Q1(), f, b}, Bk.Term.App{Q1(), f2, b}, c, R.app_f(ds, Q1(), f, f2, b, r)))

# the body, with n put in
def open(-ds: R.Ds, h: Has(ds), +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +d: Bk.Term) -> R.Run(ds, Go(a, b, c, d), A4(Body(), a, b, c, d)):
  in3(ds, Bk.Term.App{Q1(), Bk.Term.Ref{Gn()}, a}, Bk.Term.App{Q1(), Body(), a}, b, c, d, Nu.call(ds, Gn(), K.Kt.divgo(), h, {==}, Q1(), a))

def go_zero(-ds: R.Ds, h: Has(ds), +b: Bk.Term, +c: Bk.Term, +d: Bk.Term) -> R.Run(ds, Go(Nu.Zero(), b, c, d), Res(c, d)):
  +t1 = A4(Body(), Nu.Zero(), b, c, d)
  +t2 = {Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), Zt(), b}, c}, d} : Bk.Term}
  +L1 = {Lam2(Res(V(1n), V(0n))) : Bk.Term}
  +t3 = {Bk.Term.App{Q1(), Bk.Term.App{Q1(), Ev.Term.inst(L1, b), c}, d} : Bk.Term}
  +L2 = {Bk.Term.Lam{Q1(), Res(Ev.Term.shift(c, 1n, 0n), V(0n))} : Bk.Term}
  %R.back(c, d) : R.Run(ds, Go(Nu.Zero(), b, c, d), Res(_, d))
  R.trans(ds, Go(Nu.Zero(), b, c, d), t1, Res(Ev.Term.subst(Ev.Term.shift(c, 1n, 0n), Con{d, Nil{}}, 0n), d), open(ds, h, Nu.Zero(), b, c, d),
    R.trans(ds, t1, t2, Res(Ev.Term.subst(Ev.Term.shift(c, 1n, 0n), Con{d, Nil{}}, 0n), d), in3(ds, Bk.Term.App{Q1(), Body(), Nu.Zero()}, Zt(), b, c, d, Nu.case_zero(ds, Q1(), Zt(), Nu.Arm(Bk.Quan.Q2{}, Fm()))),
      R.trans(ds, t2, t3, Res(Ev.Term.subst(Ev.Term.shift(c, 1n, 0n), Con{d, Nil{}}, 0n), d),
        R.app_f(ds, Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), Zt(), b}, c}, Bk.Term.App{Q1(), Ev.Term.inst(L1, b), c}, d, R.app_f(ds, Q1(), Bk.Term.App{Q1(), Zt(), b}, Ev.Term.inst(L1, b), c, R.beta(ds, Q1(), Q1(), L1, b))),
        R.trans(ds, t3, Bk.Term.App{Q1(), L2, d}, Res(Ev.Term.subst(Ev.Term.shift(c, 1n, 0n), Con{d, Nil{}}, 0n), d),
          R.app_f(ds, Q1(), Bk.Term.App{Q1(), L1, c}, L2, d, R.beta(ds, Q1(), Q1(), Bk.Term.Lam{Q1(), Res(V(1n), V(0n))}, c)),
          R.beta(ds, Q1(), Q1(), Res(Ev.Term.shift(c, 1n, 0n), V(0n)), d)))))

def App3(f: Bk.Term, b: Bk.Term, c: Bk.Term, d: Bk.Term) -> Bk.Term:
  Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), f, b}, c}, d}

# the body, with n - 1 put in
def open_suc(-ds: R.Ds, +h: Has(ds), +x: Bk.Term, +b: Bk.Term, +c: Bk.Term, +d: Bk.Term) -> R.Run(ds, Go(Nu.Suc(x), b, c, d), App3(Ev.Term.inst(Fm(), x), b, c, d)):
  R.trans(ds, Go(Nu.Suc(x), b, c, d), A4(Body(), Nu.Suc(x), b, c, d), App3(Ev.Term.inst(Fm(), x), b, c, d), open(ds, h, Nu.Suc(x), b, c, d),
    in3(ds, Bk.Term.App{Q1(), Body(), Nu.Suc(x)}, Ev.Term.inst(Fm(), x), b, c, d, Nu.case_suc(ds, Q1(), Zt(), Bk.Quan.Q2{}, Fm(), x)))

# f on c and then d, where f is λ. λ. g
def two_beta(-ds: R.Ds, +g: Bk.Term, +c: Bk.Term, +d: Bk.Term) -> R.Run(ds, Bk.Term.App{Q1(), Bk.Term.App{Q1(), Lam2(g), c}, d}, Ev.Term.inst(Ev.Term.subst(g, Con{c, Nil{}}, 1n), d)):
  R.trans(ds, Bk.Term.App{Q1(), Bk.Term.App{Q1(), Lam2(g), c}, d}, Bk.Term.App{Q1(), Ev.Term.inst(Bk.Term.Lam{Q1(), g}, c), d}, Ev.Term.inst(Ev.Term.subst(g, Con{c, Nil{}}, 1n), d),
    R.app_f(ds, Q1(), Bk.Term.App{Q1(), Lam2(g), c}, Ev.Term.inst(Bk.Term.Lam{Q1(), g}, c), d, R.beta(ds, Q1(), Q1(), Bk.Term.Lam{Q1(), g}, c)),
    R.beta(ds, Q1(), Q1(), Ev.Term.subst(g, Con{c, Nil{}}, 1n), d))

def go_suc_zero(-ds: R.Ds, +h: Has(ds), +x: Bk.Term, +c: Bk.Term, +d: Bk.Term) -> R.Run(ds, Go(Nu.Suc(x), Nu.Zero(), c, d), Go(x, d, Nu.Suc(c), Nu.Zero())):
  +z = Ev.Term.subst(Zm(), Con{x, Nil{}}, 0n)
  +g = Go(Ev.Term.shift(x, 2n, 0n), V(0n), Nu.Suc(V(1n)), Nu.Zero())
  +t2 = App3(Ev.Term.inst(Fm(), x), Nu.Zero(), c, d)
  +t3 = {Bk.Term.App{Q1(), Bk.Term.App{Q1(), z, c}, d} : Bk.Term}
  +u = Ev.Term.inst(Ev.Term.subst(g, Con{c, Nil{}}, 1n), d)
  %un2(x, c, d) : R.Run(ds, Go(Nu.Suc(x), Nu.Zero(), c, d), Go(_, d, Nu.Suc(c), Nu.Zero()))
  %R.back(c, d) : R.Run(ds, Go(Nu.Suc(x), Nu.Zero(), c, d), Go(Ev.Term.subst(Ev.Term.subst(Ev.Term.shift(x, 2n, 0n), Con{c, Nil{}}, 1n), Con{d, Nil{}}, 0n), d, Nu.Suc(_), Nu.Zero()))
  R.trans(ds, Go(Nu.Suc(x), Nu.Zero(), c, d), t2, u, open_suc(ds, h, x, Nu.Zero(), c, d),
    R.trans(ds, t2, t3, u,
      R.app_f(ds, Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), Ev.Term.inst(Fm(), x), Nu.Zero()}, c}, Bk.Term.App{Q1(), z, c}, d,
        R.app_f(ds, Q1(), Bk.Term.App{Q1(), Ev.Term.inst(Fm(), x), Nu.Zero()}, z, c, Nu.case_zero(ds, Q1(), z, Nu.Arm(Q1(), Ev.Term.subst(Gm(), Con{x, Nil{}}, 1n))))),
      two_beta(ds, g, c, d)))

def go_suc_suc(-ds: R.Ds, +h: Has(ds), +x: Bk.Term, +y: Bk.Term, +c: Bk.Term, +d: Bk.Term) -> R.Run(ds, Go(Nu.Suc(x), Nu.Suc(y), c, d), Go(x, y, c, Nu.Suc(d))):
  +z = Ev.Term.subst(Zm(), Con{x, Nil{}}, 0n)
  +f = Ev.Term.subst(Gm(), Con{x, Nil{}}, 1n)
  +g = Go(Ev.Term.subst(Ev.Term.shift(x, 3n, 0n), Con{y, Nil{}}, 2n), Ev.Term.shift(y, 2n, 0n), V(1n), Nu.Suc(V(0n)))
  +t2 = App3(Ev.Term.inst(Fm(), x), Nu.Suc(y), c, d)
  +t3 = {Bk.Term.App{Q1(), Bk.Term.App{Q1(), Ev.Term.inst(f, y), c}, d} : Bk.Term}
  +u = Ev.Term.inst(Ev.Term.subst(g, Con{c, Nil{}}, 1n), d)
  %un3(x, y, c, d) : R.Run(ds, Go(Nu.Suc(x), Nu.Suc(y), c, d), Go(_, y, c, Nu.Suc(d)))
  %un2(y, c, d) : R.Run(ds, Go(Nu.Suc(x), Nu.Suc(y), c, d), Go(Ev.Term.subst(Ev.Term.subst(Ev.Term.subst(Ev.Term.shift(x, 3n, 0n), Con{y, Nil{}}, 2n), Con{c, Nil{}}, 1n), Con{d, Nil{}}, 0n), _, c, Nu.Suc(d)))
  %R.back(c, d) : R.Run(ds, Go(Nu.Suc(x), Nu.Suc(y), c, d), Go(Ev.Term.subst(Ev.Term.subst(Ev.Term.subst(Ev.Term.shift(x, 3n, 0n), Con{y, Nil{}}, 2n), Con{c, Nil{}}, 1n), Con{d, Nil{}}, 0n), Ev.Term.subst(Ev.Term.subst(Ev.Term.shift(y, 2n, 0n), Con{c, Nil{}}, 1n), Con{d, Nil{}}, 0n), _, Nu.Suc(d)))
  R.trans(ds, Go(Nu.Suc(x), Nu.Suc(y), c, d), t2, u, open_suc(ds, h, x, Nu.Suc(y), c, d),
    R.trans(ds, t2, t3, u,
      R.app_f(ds, Q1(), Bk.Term.App{Q1(), Bk.Term.App{Q1(), Ev.Term.inst(Fm(), x), Nu.Suc(y)}, c}, Bk.Term.App{Q1(), Ev.Term.inst(f, y), c}, d,
        R.app_f(ds, Q1(), Bk.Term.App{Q1(), Ev.Term.inst(Fm(), x), Nu.Suc(y)}, Ev.Term.inst(f, y), c, Nu.case_suc(ds, Q1(), z, Q1(), f, y))),
      two_beta(ds, g, c, d)))

# The whole run
# -------------

# the pair of numbers that Nat.divmod.go of Base gives
def Out(+n: Nat, +m: Nat, +d: Nat, +r: Nat) -> Bk.Term:
  Res(Num(Nat.div.go(Nat.divmod.go(n, m, d, r))), Num(Nat.mod.go(Nat.divmod.go(n, m, d, r))))

def go_run(-ds: R.Ds, +h: Has(ds), n: Nat, +m: Nat, +d: Nat, +r: Nat) -> R.Run(ds, Go(Num(n), Num(m), Num(d), Num(r)), Out(n, m, d, r)):
  match n m:
    case 0n _:
      go_zero(ds, h, Num(m), Num(d), Num(r))
    case 1n++p 0n:
      R.trans(ds, Go(Num(1n+p), Nu.Zero(), Num(d), Num(r)), Go(Num(p), Num(r), Num(1n+d), Nu.Zero()), Out(1n+p, 0n, d, r), go_suc_zero(ds, h, Num(p), Num(d), Num(r)), go_run(ds, h, p, r, 1n+d, 0n))
    case 1n++p 1n++j:
      R.trans(ds, Go(Num(1n+p), Num(1n+j), Num(d), Num(r)), Go(Num(p), Num(j), Num(d), Num(1n+r)), Out(1n+p, 1n+j, d, r), go_suc_suc(ds, h, Num(p), Num(j), Num(d), Num(r)), go_run(ds, h, p, j, d, 1n+r))

# Nat.divmod
# ----------

def Vn() -> Mg.Name:
  K.Nm([78, 97, 116, 46, 100, 105, 118, 109, 111, 100])

# under a and b - 1
def Fb() -> Bk.Term:
  Go(V(1n), V(0n), Nu.Zero(), Nu.Zero())

def C() -> Bk.Term:
  Nu.Case(Res(Nu.Zero(), V(0n)), Nu.Arm(Q1(), Fb()))

def Top() -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q2{}, C()}

def dm_is() -> {K.Kt.divmod() == Top() : Bk.Term}:
  {==}

# the body, with a put in
def head(-ds: R.Ds, hv: Nu.Has<ds, Vn(), K.Kt.divmod()>, +p: Bk.Quan, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term) -> R.Run(ds, Nu.On(p, q, Bk.Term.Ref{Vn()}, A, B), Bk.Term.App{q, Ev.Term.inst(C(), A), B}):
  R.trans(ds, Nu.On(p, q, Bk.Term.Ref{Vn()}, A, B), Bk.Term.App{q, Bk.Term.App{p, Top(), A}, B}, Bk.Term.App{q, Ev.Term.inst(C(), A), B},
    R.app_f(ds, q, Bk.Term.App{p, Bk.Term.Ref{Vn()}, A}, Bk.Term.App{p, Top(), A}, B, Nu.call(ds, Vn(), K.Kt.divmod(), hv, {==}, p, A)),
    R.app_f(ds, q, Bk.Term.App{p, Top(), A}, Ev.Term.inst(C(), A), B, R.beta(ds, p, Bk.Quan.Q2{}, C(), A)))

# the quotient and the remainder
def divmod(-ds: R.Ds, +hv: Nu.Has<ds, Vn(), K.Kt.divmod()>, +h: Has(ds), +p: Bk.Quan, +q: Bk.Quan, +a: Nat, b: Nat) -> R.Run(ds, Nu.On(p, q, Bk.Term.Ref{Vn()}, Num(a), Num(b)), Res(Num(Nat.div(a, b)), Num(Nat.mod(a, b)))):
  match b:
    case 0n:
      +A = Num(a)
      R.trans(ds, Nu.On(p, q, Bk.Term.Ref{Vn()}, A, Nu.Zero()), Bk.Term.App{q, Ev.Term.inst(C(), A), Nu.Zero()}, Res(Nu.Zero(), A), head(ds, hv, p, q, A, Nu.Zero()),
        Nu.case_zero(ds, q, Res(Nu.Zero(), A), Nu.Arm(Q1(), Ev.Term.subst(Fb(), Con{A, Nil{}}, 1n))))
    case 1n++j:
      +A = Num(a)
      +t1 = {Bk.Term.App{q, Ev.Term.inst(C(), A), Num(1n+j)} : Bk.Term}
      +g = Go(Ev.Term.shift(A, 1n, 0n), V(0n), Nu.Zero(), Nu.Zero())
      R.trans(ds, Nu.On(p, q, Bk.Term.Ref{Vn()}, A, Num(1n+j)), t1, Out(a, j, 0n, 0n), head(ds, hv, p, q, A, Num(1n+j)),
        R.trans(ds, t1, Go(A, Num(j), Nu.Zero(), Nu.Zero()), Out(a, j, 0n, 0n),
          (%R.back(A, Num(j)) : R.Run(ds, t1, Go(_, Num(j), Nu.Zero(), Nu.Zero())); Nu.case_suc(ds, q, Res(Nu.Zero(), A), Q1(), g, Num(j))),
          go_run(ds, h, a, j, 0n, 0n)))
