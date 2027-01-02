import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/numop.bend as Q
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./eval_runs.bend as R
import ./eval_num.bend as Nu
import ../../../Shared/proofs/split.bend as By

# U32.from_nat of a number
# ========================
#
# With the bodies of known_terms.bend, U32.from_nat on k successors of zero comes to the literal of k.

def Fn() -> Mg.Name:
  K.Nm([85, 51, 50, 46, 102, 114, 111, 109, 95, 95, 110, 97, 116])

def In() -> Mg.Name:
  K.Nm([85, 51, 50, 46, 105, 110, 99])

def Wn() -> Mg.Name:
  K.Nm([87, 111, 114, 100, 46, 105, 110, 99])

def Ln() -> Mg.Name:
  K.Nm([85, 51, 50, 46, 108, 105, 116, 48])

def Wc() -> Mg.Name:
  K.Nm([87, 67, 111, 110])

def Tru() -> Mg.Name:
  K.Nm([84, 114, 117, 101])

def Fal() -> Mg.Name:
  K.Nm([70, 97, 108, 115, 101])

def Q1() -> Bk.Quan:
  Bk.Quan.Q1{}

def Both(a: Bk.Term, b: Bk.Term) -> Bk.Term:
  K.Kt.pair(a, b)

def End() -> Bk.Term:
  K.Kt.end()

# Matches on pairs
# ----------------

def mat_pair(-ds: R.Ds, +q: Bk.Quan, +k: Mg.Name, +h: Bk.Term, +m: Bk.Term, +b: Bk.Term) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Mat{k, h, m}}, Both(Bk.Term.Lab{k}, b)}, Bk.Term.App{q, h, b}):
  +M = {Bk.Term.Mat{k, h, m} : Bk.Term}
  R.trans(ds, Bk.Term.App{q, Bk.Term.Prj{M}, Both(Bk.Term.Lab{k}, b)}, Bk.Term.App{q, Bk.Term.App{q, M, Bk.Term.Lab{k}}, b}, Bk.Term.App{q, h, b},
    R.split(ds, q, Q1(), M, Bk.Term.Lab{k}, b),
    R.app_f(ds, q, Bk.Term.App{q, M, Bk.Term.Lab{k}}, h, b, R.hit(ds, q, k, h, m)))

# the last field of a constructor
def last(-ds: R.Ds, +q: Bk.Quan, +f: Bk.Term, +t: Bk.Term) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Prj{Nu.Arm(Q1(), f)}, Both(t, End())}, Ev.Term.inst(f, t)):
  +H = Nu.Arm(Q1(), f)
  +g = Ev.Term.inst(f, t)
  +M = {Bk.Term.Mat{Nu.Un(), g, Bk.Term.Efq{}} : Bk.Term}
  R.trans(ds, Bk.Term.App{q, Bk.Term.Prj{H}, Both(t, End())}, Bk.Term.App{q, Bk.Term.App{q, H, t}, End()}, g,
    R.split(ds, q, Q1(), H, t, End()),
    R.trans(ds, Bk.Term.App{q, Bk.Term.App{q, H, t}, End()}, Bk.Term.App{q, M, End()}, g,
      R.app_f(ds, q, Bk.Term.App{q, H, t}, M, End(), R.beta(ds, q, Q1(), Bk.Term.Mat{Nu.Un(), f, Bk.Term.Efq{}}, t)),
      Nu.unit(ds, q, g)))

# One more
# --------

def If(b: Bool, +n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      n

def odd_more(k: Nat) -> {Q.odd(1n+k) == Bool.not(Q.odd(k)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+m:
      odd_more(m)

def half_more(k: Nat) -> {Q.half(1n+k) == If(Q.odd(k), Q.half(k)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++m:
      Equal.trans(Nat, 1n+Q.half(1n+m), 1n+If(Q.odd(m), Q.half(m)), If(Q.odd(m), 1n+Q.half(m)),
        Equal.cong(Nat, Nat, z => 1n+z, Q.half(1n+m), If(Q.odd(m), Q.half(m)), half_more(m)), By.bool(Q.odd(m), b => {1n+If(b, Q.half(m)) == If(b, 1n+Q.half(m)) : Nat}, {==}, {==}))

# the word p bits long, whose lowest bit is b
def Cons(b: Bool, t: Bk.Term) -> Bk.Term:
  Both(Bk.Term.Lab{Wc()}, Both(K.Kt.bit(b), Both(t, End())))

# Word.inc
# --------

# the call with the width n on t
def Call(n: Bk.Term, t: Bk.Term) -> Bk.Term:
  Nu.Rec(Wn(), Q1(), n, t)

def Low(b: Bool, n: Bk.Term, t: Bk.Term) -> Bk.Term:
  match b:
    case True{}:
      Cons(False{}, Call(n, t))
    case False{}:
      Cons(True{}, t)

# the arm for a word of the width 1n+n. m: n under one more binder
def Bits(m: Bk.Term) -> Bk.Term:
  Bk.Term.Mat{Fal(), Bk.Term.Mat{Nu.Un(), Bk.Term.Prj{Nu.Arm(Q1(), Cons(True{}, Bk.Term.Var{0n}))}, Bk.Term.Efq{}},
    Bk.Term.Mat{Tru(), Bk.Term.Mat{Nu.Un(), Bk.Term.Prj{Nu.Arm(Q1(), Cons(False{}, Call(m, Bk.Term.Var{0n})))}, Bk.Term.Efq{}}, Bk.Term.Efq{}}}

def Tree(m: Bk.Term) -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Wc(), Bk.Term.Prj{Bk.Term.Prj{Bits(m)}}, Bk.Term.Efq{}}}

def cons_run(-ds: R.Ds, +b: Bool, +t: Bk.Term, +u: Bk.Term, r: R.Run(ds, t, u)) -> R.Run(ds, Cons(b, t), Cons(b, u)):
  R.tup_b(ds, Q1(), Bk.Term.Lab{Wc()}, Both(K.Kt.bit(b), Both(t, End())), Both(K.Kt.bit(b), Both(u, End())),
    R.tup_b(ds, Q1(), K.Kt.bit(b), Both(t, End()), Both(u, End()), R.tup_a(ds, Q1(), t, u, End(), r)))

def word_inc(-ds: R.Ds, n: Nat, +h: Nu.Has<ds, Wn(), K.Kt.step()>, +k: Nat) -> R.Run(ds, Call(Nu.Sucs(n, Nu.Zero()), K.Kt.word(n, k)), K.Kt.word(n, 1n+k)):
  match n:
    case 0n:
      +e = K.Kt.word(0n, 0n)
      +z2 = {Bk.Term.Lam{Q1(), e} : Bk.Term}
      +f2 = {Bk.Term.App{Q1(), Bk.Term.Ref{Wn()}, Nu.Zero()} : Bk.Term}
      R.trans(ds, Call(Nu.Zero(), K.Kt.word(0n, k)), Bk.Term.App{Q1(), z2, K.Kt.word(0n, k)}, e, R.app_f(ds, Q1(), f2, z2, K.Kt.word(0n, k), R.trans(ds, f2, Bk.Term.App{Q1(), K.Kt.step(), Nu.Zero()}, z2, Nu.call(ds, Wn(), K.Kt.step(), h, {==}, Q1(), Nu.Zero()), Nu.case_zero(ds, Q1(), z2, Nu.Arm(Q1(), Tree(Bk.Term.Var{1n}))))), R.beta(ds, Q1(), Q1(), e, K.Kt.word(0n, k)))
    case 1n++p:
      +N = Nu.Sucs(p, Nu.Zero())
      +t = K.Kt.word(p, Q.half(k))
      %{(%odd_more(k) : {Cons(_, K.Kt.word(p, If(Q.odd(k), Q.half(k)))) == K.Kt.word(1n+p, 1n+k) : Bk.Term}; %half_more(k) : {Cons(Q.odd(1n+k), K.Kt.word(p, _)) == K.Kt.word(1n+p, 1n+k) : Bk.Term}; {==}) : {Cons(Bool.not(Q.odd(k)), K.Kt.word(p, If(Q.odd(k), Q.half(k)))) == K.Kt.word(1n+p, 1n+k) : Bk.Term}} : R.Run(ds, Call(Nu.Suc(N), K.Kt.word(1n+p, k)), _)
      R.trans(ds, Call(Nu.Suc(N), Cons(Q.odd(k), t)), Low(Q.odd(k), N, t), Cons(Bool.not(Q.odd(k)), K.Kt.word(p, If(Q.odd(k), Q.half(k)))), (+m = Ev.Term.shift(N, 1n, 0n); +X = Cons(Q.odd(k), t); +B = Bits(m); +f = {Bk.Term.App{Q1(), Bk.Term.Ref{Wn()}, Nu.Suc(N)} : Bk.Term}; +r = Both(K.Kt.bit(Q.odd(k)), Both(t, End())); +z = {Bk.Term.Lam{Q1(), Both(Bk.Term.Lab{K.Nm([87, 78, 105, 108])}, End())} : Bk.Term}; R.trans(ds, Call(Nu.Suc(N), X), Bk.Term.App{Q1(), Tree(m), X}, Low(Q.odd(k), N, t), R.app_f(ds, Q1(), f, Tree(m), X, R.trans(ds, f, Bk.Term.App{Q1(), K.Kt.step(), Nu.Suc(N)}, Tree(m), Nu.call(ds, Wn(), K.Kt.step(), h, {==}, Q1(), Nu.Suc(N)), Nu.case_suc(ds, Q1(), z, Q1(), Tree(Bk.Term.Var{1n}), N))), R.trans(ds, Bk.Term.App{Q1(), Tree(m), X}, Bk.Term.App{Q1(), Bk.Term.Prj{Bk.Term.Prj{B}}, r}, Low(Q.odd(k), N, t), mat_pair(ds, Q1(), Wc(), Bk.Term.Prj{Bk.Term.Prj{B}}, Bk.Term.Efq{}, r), R.trans(ds, Bk.Term.App{Q1(), Bk.Term.Prj{Bk.Term.Prj{B}}, r}, Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.Prj{B}, K.Kt.bit(Q.odd(k))}, Both(t, End())}, Low(Q.odd(k), N, t), R.split(ds, Q1(), Q1(), Bk.Term.Prj{B}, K.Kt.bit(Q.odd(k)), Both(t, End())), By.bool(Q.odd(k), b2 => R.Run(ds, Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.Prj{Bits(Ev.Term.shift(N, 1n, 0n))}, K.Kt.bit(b2)}, Both(t, End())}, Low(b2, N, t)), (+m2 = Ev.Term.shift(N, 1n, 0n); +h2 = {Bk.Term.Prj{Nu.Arm(Q1(), Cons(False{}, Call(m2, Bk.Term.Var{0n})))} : Bk.Term}; +g = {Bk.Term.Prj{Nu.Arm(Q1(), Cons(True{}, Bk.Term.Var{0n}))} : Bk.Term}; +y = {Bk.Term.App{Q1(), Bk.Term.Prj{Bits(m2)}, K.Kt.bit(True{})} : Bk.Term}; R.trans(ds, Bk.Term.App{Q1(), y, Both(t, End())}, Bk.Term.App{Q1(), h2, Both(t, End())}, Low(True{}, N, t), R.app_f(ds, Q1(), y, h2, Both(t, End()), R.trans(ds, y, Bk.Term.App{Q1(), Bk.Term.Mat{Nu.Un(), h2, Bk.Term.Efq{}}, End()}, h2, (+M = {Bk.Term.Mat{Tru(), Bk.Term.Mat{Nu.Un(), h2, Bk.Term.Efq{}}, Bk.Term.Efq{}} : Bk.Term}; +N = {Bk.Term.Mat{Fal(), Bk.Term.Mat{Nu.Un(), g, Bk.Term.Efq{}}, M} : Bk.Term}; +L = {Bk.Term.Lab{Tru()} : Bk.Term}; R.trans(ds, Bk.Term.App{Q1(), Bk.Term.Prj{N}, Both(L, End())}, Bk.Term.App{Q1(), Bk.Term.App{Q1(), N, L}, End()}, Bk.Term.App{Q1(), Bk.Term.Mat{Nu.Un(), h2, Bk.Term.Efq{}}, End()}, R.split(ds, Q1(), Q1(), N, L, End()), R.app_f(ds, Q1(), Bk.Term.App{Q1(), N, L}, Bk.Term.Mat{Nu.Un(), h2, Bk.Term.Efq{}}, End(), R.trans(ds, Bk.Term.App{Q1(), N, L}, Bk.Term.App{Q1(), M, L}, Bk.Term.Mat{Nu.Un(), h2, Bk.Term.Efq{}}, R.miss(ds, Q1(), Tru(), Fal(), Bk.Term.Mat{Nu.Un(), g, Bk.Term.Efq{}}, M, {==}), R.hit(ds, Q1(), Tru(), Bk.Term.Mat{Nu.Un(), h2, Bk.Term.Efq{}}, Bk.Term.Efq{}))))), Nu.unit(ds, Q1(), h2))), (%R.back(N, t) : R.Run(ds, Bk.Term.App{Q1(), h2, Both(t, End())}, Low(True{}, _, t)); last(ds, Q1(), Cons(False{}, Call(m2, Bk.Term.Var{0n})), t)))), (+m2 = Ev.Term.shift(N, 1n, 0n); +h2 = {Bk.Term.Prj{Nu.Arm(Q1(), Cons(True{}, Bk.Term.Var{0n}))} : Bk.Term}; +g = {Bk.Term.Mat{Tru(), Bk.Term.Mat{Nu.Un(), Bk.Term.Prj{Nu.Arm(Q1(), Cons(False{}, Call(m2, Bk.Term.Var{0n})))}, Bk.Term.Efq{}}, Bk.Term.Efq{}} : Bk.Term}; +y = {Bk.Term.App{Q1(), Bk.Term.Prj{Bits(m2)}, K.Kt.bit(False{})} : Bk.Term}; R.trans(ds, Bk.Term.App{Q1(), y, Both(t, End())}, Bk.Term.App{Q1(), h2, Both(t, End())}, Low(False{}, N, t), R.app_f(ds, Q1(), y, h2, Both(t, End()), R.trans(ds, y, Bk.Term.App{Q1(), Bk.Term.Mat{Nu.Un(), h2, Bk.Term.Efq{}}, End()}, h2, mat_pair(ds, Q1(), Fal(), Bk.Term.Mat{Nu.Un(), h2, Bk.Term.Efq{}}, g, End()), Nu.unit(ds, Q1(), h2))), last(ds, Q1(), Cons(True{}, Bk.Term.Var{0n}), t)))))))),
        By.bool(Q.odd(k), b => R.Run(ds, Low(b, N, K.Kt.word(p, Q.half(k))), Cons(Bool.not(b), K.Kt.word(p, If(b, Q.half(k))))), cons_run(ds, False{}, Call(N, K.Kt.word(p, Q.half(k))), K.Kt.word(p, 1n+Q.half(k)), word_inc(ds, p, h, Q.half(k))), R.same(ds, Cons(True{}, K.Kt.word(p, Q.half(k))))))

# U32.inc
# -------

def Lit(t: Bk.Term) -> Bk.Term:
  Both(Bk.Term.Lab{K.Nm([85, 51, 50])}, Both(t, End()))

def Width() -> Bk.Term:
  Nu.Sucs(32n, Nu.Zero())

# U32.from_nat
# ------------

type Bodies<-ds: R.Ds> is Data:
  Bodies{hf: Nu.Has<ds, Fn(), K.Kt.nat()>, hi: Nu.Has<ds, In(), K.Kt.inc()>, hw: Nu.Has<ds, Wn(), K.Kt.step()>, hl: Nu.Has<ds, Ln(), K.Kt.u32(0n)>}

def zero(-ds: R.Ds, h: Nu.Has<ds, Ln(), K.Kt.u32(0n)>) -> R.Run(ds, Bk.Term.Ref{Ln()}, K.Kt.u32(0n)):
  match h:
    case Nu.Has{n, T, o, g}:
      R.delta(ds, Ln(), n, T, K.Kt.u32(0n), o, g, {==})

def nat_go(-ds: R.Ds, k: Nat, +hf: Nu.Has<ds, Fn(), K.Kt.nat()>, +hi: Nu.Has<ds, In(), K.Kt.inc()>, +hw: Nu.Has<ds, Wn(), K.Kt.step()>, +hl: Nu.Has<ds, Ln(), K.Kt.u32(0n)>, +q: Bk.Quan) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Ref{Fn()}, Nu.Sucs(k, Nu.Zero())}, K.Kt.u32(k)):
  match k:
    case 0n:
      +r = {Bk.Term.App{Q1(), Bk.Term.Ref{In()}, Bk.Term.App{Q1(), Bk.Term.Ref{Fn()}, Bk.Term.Var{0n}}} : Bk.Term}
      R.trans(ds, Bk.Term.App{q, Bk.Term.Ref{Fn()}, Nu.Zero()}, Bk.Term.App{q, K.Kt.nat(), Nu.Zero()}, K.Kt.u32(0n), Nu.call(ds, Fn(), K.Kt.nat(), hf, {==}, q, Nu.Zero()),
        R.trans(ds, Bk.Term.App{q, K.Kt.nat(), Nu.Zero()}, Bk.Term.Ref{Ln()}, K.Kt.u32(0n), Nu.case_zero(ds, q, Bk.Term.Ref{Ln()}, Nu.Arm(Q1(), r)), zero(ds, hl)))
    case 1n++j:
      +r = {Bk.Term.App{Q1(), Bk.Term.Ref{In()}, Bk.Term.App{Q1(), Bk.Term.Ref{Fn()}, Bk.Term.Var{0n}}} : Bk.Term}
      +x = Nu.Sucs(j, Nu.Zero())
      +y = {Bk.Term.App{Q1(), Bk.Term.Ref{Fn()}, x} : Bk.Term}
      R.trans(ds, Bk.Term.App{q, Bk.Term.Ref{Fn()}, Nu.Suc(x)}, Bk.Term.App{q, K.Kt.nat(), Nu.Suc(x)}, K.Kt.u32(1n+j), Nu.call(ds, Fn(), K.Kt.nat(), hf, {==}, q, Nu.Suc(x)),
        R.trans(ds, Bk.Term.App{q, K.Kt.nat(), Nu.Suc(x)}, Bk.Term.App{Q1(), Bk.Term.Ref{In()}, y}, K.Kt.u32(1n+j), Nu.case_suc(ds, q, Bk.Term.Ref{Ln()}, Q1(), r, x),
          R.trans(ds, Bk.Term.App{Q1(), Bk.Term.Ref{In()}, y}, Bk.Term.App{Q1(), Bk.Term.Ref{In()}, K.Kt.u32(j)}, K.Kt.u32(1n+j), R.app_x(ds, Q1(), Bk.Term.Ref{In()}, y, K.Kt.u32(j), nat_go(ds, j, hf, hi, hw, hl, Q1())),
            (+t = K.Kt.word(32n, j); +f = Lit(Call(Width(), Bk.Term.Var{0n})); +a = {Bk.Term.Prj{Nu.Arm(Q1(), f)} : Bk.Term}; +g = Lit(Call(Width(), t)); R.trans(ds, Bk.Term.App{Q1(), Bk.Term.Ref{In()}, Lit(t)}, Bk.Term.App{Q1(), K.Kt.inc(), Lit(t)}, K.Kt.u32(1n+j), Nu.call(ds, In(), K.Kt.inc(), hi, {==}, Q1(), Lit(t)), R.trans(ds, Bk.Term.App{Q1(), K.Kt.inc(), Lit(t)}, Bk.Term.App{Q1(), a, Both(t, End())}, K.Kt.u32(1n+j), mat_pair(ds, Q1(), K.Nm([85, 51, 50]), a, Bk.Term.Efq{}, Both(t, End())), R.trans(ds, Bk.Term.App{Q1(), a, Both(t, End())}, g, K.Kt.u32(1n+j), last(ds, Q1(), f, t), R.tup_b(ds, Q1(), Bk.Term.Lab{K.Nm([85, 51, 50])}, Both(Call(Width(), t), End()), Both(K.Kt.word(32n, 1n+j), End()), R.tup_a(ds, Q1(), Call(Width(), t), K.Kt.word(32n, 1n+j), End(), word_inc(ds, 32n, hw, j))))))))))

def nat(-ds: R.Ds, +k: Nat, b: Bodies<ds>, +q: Bk.Quan) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Ref{Fn()}, Nu.Sucs(k, Nu.Zero())}, K.Kt.u32(k)):
  match b:
    case Bodies{hf, hi, hw, hl}:
      nat_go(ds, k, hf, hi, hw, hl, q)

# Word.from_nat of Shared
# -----------------------

def Zn() -> Mg.Name:
  K.Nm([87, 111, 114, 100, 46, 122, 101, 114, 111])

def Wf() -> Mg.Name:
  K.Nm([83, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 51, 97, 95, 87, 111, 114, 100, 46, 102, 114, 111, 109, 95, 95, 110, 97, 116])

# Word.zero(n) is the word of n bits of 0
def wzero_go(-ds: R.Ds, n: Nat, +h: Nu.Has<ds, Zn(), K.Kt.wzero()>, +q: Bk.Quan) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Ref{Zn()}, Nu.Sucs(n, Nu.Zero())}, K.Kt.word(n, 0n)):
  match n:
    case 0n:
      +f = Cons(False{}, Bk.Term.App{Q1(), Bk.Term.Ref{Zn()}, Bk.Term.Var{0n}})
      R.trans(ds, Bk.Term.App{q, Bk.Term.Ref{Zn()}, Nu.Zero()}, Bk.Term.App{q, K.Kt.wzero(), Nu.Zero()}, K.Kt.word(0n, 0n), Nu.call(ds, Zn(), K.Kt.wzero(), h, {==}, q, Nu.Zero()),
        Nu.case_zero(ds, q, K.Kt.word(0n, 0n), Nu.Arm(Q1(), f)))
    case 1n++p:
      +f = Cons(False{}, Bk.Term.App{Q1(), Bk.Term.Ref{Zn()}, Bk.Term.Var{0n}})
      +x = Nu.Sucs(p, Nu.Zero())
      R.trans(ds, Bk.Term.App{q, Bk.Term.Ref{Zn()}, Nu.Suc(x)}, Bk.Term.App{q, K.Kt.wzero(), Nu.Suc(x)}, K.Kt.word(1n+p, 0n), Nu.call(ds, Zn(), K.Kt.wzero(), h, {==}, q, Nu.Suc(x)),
        R.trans(ds, Bk.Term.App{q, K.Kt.wzero(), Nu.Suc(x)}, Cons(False{}, Bk.Term.App{Q1(), Bk.Term.Ref{Zn()}, x}), K.Kt.word(1n+p, 0n), Nu.case_suc(ds, q, K.Kt.word(0n, 0n), Q1(), f, x),
          cons_run(ds, False{}, Bk.Term.App{Q1(), Bk.Term.Ref{Zn()}, x}, K.Kt.word(p, 0n), wzero_go(ds, p, h, Q1()))))

# the bodies that Word.from_nat rests on
type WBodies<-ds: R.Ds> is Data:
  WBodies{hf: Nu.Has<ds, Wf(), K.Kt.wnat()>, hw: Nu.Has<ds, Wn(), K.Kt.step()>, hz: Nu.Has<ds, Zn(), K.Kt.wzero()>}

# the arm of a successor, with the width N under its binder
def WArm(+N: Bk.Term) -> Bk.Term:
  Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.Ref{Wn()}, N}, Bk.Term.App{Q1(), Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Ref{Wf()}, N}, Bk.Term.Var{0n}}}

# the body of Word.from_nat on the width N
def WCase(+N: Bk.Term) -> Bk.Term:
  Nu.Case(Bk.Term.App{Q1(), Bk.Term.Ref{Zn()}, N}, Nu.Arm(Q1(), WArm(Ev.Term.shift(N, 1n, 0n))))

def wnat_head(-ds: R.Ds, +hf: Nu.Has<ds, Wf(), K.Kt.wnat()>, +p: Bk.Quan, +q: Bk.Quan, +N: Bk.Term, +K0: Bk.Term) ->
  R.Run(ds, Nu.On(p, q, Bk.Term.Ref{Wf()}, N, K0), Bk.Term.App{q, WCase(N), K0}):
  +t = {Bk.Term.App{p, Bk.Term.Ref{Wf()}, N} : Bk.Term}
  R.app_f(ds, q, t, WCase(N), K0,
    R.trans(ds, t, Bk.Term.App{p, K.Kt.wnat(), N}, WCase(N), Nu.call(ds, Wf(), K.Kt.wnat(), hf, {==}, p, N),
      R.beta(ds, p, Bk.Quan.Q2{}, Nu.Case(Bk.Term.App{Q1(), Bk.Term.Ref{Zn()}, Bk.Term.Var{0n}}, Nu.Arm(Q1(), WArm(Bk.Term.Var{1n}))), N)))

# Word.from_nat(n, k) is the word of n bits of k
def wnat_go(-ds: R.Ds, k: Nat, +b: WBodies<ds>, +n: Nat, +p: Bk.Quan, +q: Bk.Quan) -> R.Run(ds, Nu.On(p, q, Bk.Term.Ref{Wf()}, Nu.Sucs(n, Nu.Zero()), Nu.Sucs(k, Nu.Zero())), K.Kt.word(n, k)):
  match k b:
    case 0n WBodies{+hf, _, +hz}:
      +N = Nu.Sucs(n, Nu.Zero())
      R.trans(ds, Nu.On(p, q, Bk.Term.Ref{Wf()}, N, Nu.Zero()), Bk.Term.App{q, WCase(N), Nu.Zero()}, K.Kt.word(n, 0n), wnat_head(ds, hf, p, q, N, Nu.Zero()),
        R.trans(ds, Bk.Term.App{q, WCase(N), Nu.Zero()}, Bk.Term.App{Q1(), Bk.Term.Ref{Zn()}, N}, K.Kt.word(n, 0n), Nu.case_zero(ds, q, Bk.Term.App{Q1(), Bk.Term.Ref{Zn()}, N}, Nu.Arm(Q1(), WArm(Ev.Term.shift(N, 1n, 0n)))),
          wzero_go(ds, n, hz, Q1())))
    case 1n++j WBodies{+hf, +hw, +hz}:
      +N = Nu.Sucs(n, Nu.Zero())
      +x = Nu.Sucs(j, Nu.Zero())
      +y = {Bk.Term.App{Q1(), Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Ref{Wf()}, N}, x} : Bk.Term}
      R.trans(ds, Nu.On(p, q, Bk.Term.Ref{Wf()}, N, Nu.Suc(x)), Bk.Term.App{q, WCase(N), Nu.Suc(x)}, K.Kt.word(n, 1n+j), wnat_head(ds, hf, p, q, N, Nu.Suc(x)),
        R.trans(ds, Bk.Term.App{q, WCase(N), Nu.Suc(x)}, Call(N, y), K.Kt.word(n, 1n+j),
          (%R.back(N, x) : R.Run(ds, Bk.Term.App{q, WCase(N), Nu.Suc(x)}, Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.Ref{Wn()}, _}, Bk.Term.App{Q1(), Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Ref{Wf()}, _}, x}});
           Nu.case_suc(ds, q, Bk.Term.App{Q1(), Bk.Term.Ref{Zn()}, N}, Q1(), WArm(Ev.Term.shift(N, 1n, 0n)), x)),
          R.trans(ds, Call(N, y), Call(N, K.Kt.word(n, j)), K.Kt.word(n, 1n+j), R.app_x(ds, Q1(), Bk.Term.App{Q1(), Bk.Term.Ref{Wn()}, N}, y, K.Kt.word(n, j), wnat_go(ds, j, b, n, Bk.Quan.Q2{}, Q1())),
            word_inc(ds, n, hw, j))))
