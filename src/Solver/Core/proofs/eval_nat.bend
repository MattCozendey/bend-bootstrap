import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/numop.bend as Q
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./eval_runs.bend as R
import ./eval_num.bend as Nu
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nums.bend as Nms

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

def mat_miss(-ds: R.Ds, +q: Bk.Quan, +k: Mg.Name, +j: Mg.Name, +g: Bk.Term, +h: Bk.Term, +m: Bk.Term, +b: Bk.Term, e: Bo.False(Sd.Name.is_eq(k, j))) -> R.Run(ds, Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Mat{j, g, Bk.Term.Mat{k, h, m}}}, Both(Bk.Term.Lab{k}, b)}, Bk.Term.App{q, h, b}):
  +M = {Bk.Term.Mat{k, h, m} : Bk.Term}
  +N = {Bk.Term.Mat{j, g, M} : Bk.Term}
  +L = {Bk.Term.Lab{k} : Bk.Term}
  R.trans(ds, Bk.Term.App{q, Bk.Term.Prj{N}, Both(L, b)}, Bk.Term.App{q, Bk.Term.App{q, N, L}, b}, Bk.Term.App{q, h, b},
    R.split(ds, q, Q1(), N, L, b),
    R.app_f(ds, q, Bk.Term.App{q, N, L}, h, b,
      R.trans(ds, Bk.Term.App{q, N, L}, Bk.Term.App{q, M, L}, h, R.miss(ds, q, k, j, g, M, e), R.hit(ds, q, k, h, m))))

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

def if_more(b: Bool, +n: Nat) -> {1n+If(b, n) == If(b, 1n+n) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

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
        Equal.cong(Nat, Nat, z => 1n+z, Q.half(1n+m), If(Q.odd(m), Q.half(m)), half_more(m)), if_more(Q.odd(m), Q.half(m)))

# the word p bits long, whose lowest bit is b
def Cons(b: Bool, t: Bk.Term) -> Bk.Term:
  Both(Bk.Term.Lab{Wc()}, Both(K.Kt.bit(b), Both(t, End())))

def word_more(+p: Nat, +k: Nat) -> {Cons(Bool.not(Q.odd(k)), K.Kt.word(p, If(Q.odd(k), Q.half(k)))) == K.Kt.word(1n+p, 1n+k) : Bk.Term}:
  %odd_more(k) : {Cons(_, K.Kt.word(p, If(Q.odd(k), Q.half(k)))) == K.Kt.word(1n+p, 1n+k) : Bk.Term}
  %half_more(k) : {Cons(Q.odd(1n+k), K.Kt.word(p, _)) == K.Kt.word(1n+p, 1n+k) : Bk.Term}
  {==}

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

def low(-ds: R.Ds, b: Bool, +q: Bk.Quan, +n: Bk.Term, +t: Bk.Term) -> R.Run(ds, Bk.Term.App{q, Bk.Term.App{q, Bk.Term.Prj{Bits(Ev.Term.shift(n, 1n, 0n))}, K.Kt.bit(b)}, Both(t, End())}, Low(b, n, t)):
  match b:
    case True{}:
      +m = Ev.Term.shift(n, 1n, 0n)
      +h = {Bk.Term.Prj{Nu.Arm(Q1(), Cons(False{}, Call(m, Bk.Term.Var{0n})))} : Bk.Term}
      +g = {Bk.Term.Prj{Nu.Arm(Q1(), Cons(True{}, Bk.Term.Var{0n}))} : Bk.Term}
      +y = {Bk.Term.App{q, Bk.Term.Prj{Bits(m)}, K.Kt.bit(True{})} : Bk.Term}
      R.trans(ds, Bk.Term.App{q, y, Both(t, End())}, Bk.Term.App{q, h, Both(t, End())}, Low(True{}, n, t),
        R.app_f(ds, q, y, h, Both(t, End()),
          R.trans(ds, y, Bk.Term.App{q, Bk.Term.Mat{Nu.Un(), h, Bk.Term.Efq{}}, End()}, h,
            mat_miss(ds, q, Tru(), Fal(), Bk.Term.Mat{Nu.Un(), g, Bk.Term.Efq{}}, Bk.Term.Mat{Nu.Un(), h, Bk.Term.Efq{}}, Bk.Term.Efq{}, End(), {==}), Nu.unit(ds, q, h))),
        (%R.back(n, t) : R.Run(ds, Bk.Term.App{q, h, Both(t, End())}, Low(True{}, _, t)); last(ds, q, Cons(False{}, Call(m, Bk.Term.Var{0n})), t)))
    case False{}:
      +m = Ev.Term.shift(n, 1n, 0n)
      +h = {Bk.Term.Prj{Nu.Arm(Q1(), Cons(True{}, Bk.Term.Var{0n}))} : Bk.Term}
      +g = {Bk.Term.Mat{Tru(), Bk.Term.Mat{Nu.Un(), Bk.Term.Prj{Nu.Arm(Q1(), Cons(False{}, Call(m, Bk.Term.Var{0n})))}, Bk.Term.Efq{}}, Bk.Term.Efq{}} : Bk.Term}
      +y = {Bk.Term.App{q, Bk.Term.Prj{Bits(m)}, K.Kt.bit(False{})} : Bk.Term}
      R.trans(ds, Bk.Term.App{q, y, Both(t, End())}, Bk.Term.App{q, h, Both(t, End())}, Low(False{}, n, t),
        R.app_f(ds, q, y, h, Both(t, End()),
          R.trans(ds, y, Bk.Term.App{q, Bk.Term.Mat{Nu.Un(), h, Bk.Term.Efq{}}, End()}, h, mat_pair(ds, q, Fal(), Bk.Term.Mat{Nu.Un(), h, Bk.Term.Efq{}}, g, End()), Nu.unit(ds, q, h))),
        last(ds, q, Cons(True{}, Bk.Term.Var{0n}), t))

def word_one(-ds: R.Ds, h: Nu.Has<ds, Wn(), K.Kt.step()>, +b: Bool, +n: Bk.Term, +t: Bk.Term) -> R.Run(ds, Call(Nu.Suc(n), Cons(b, t)), Low(b, n, t)):
  +m = Ev.Term.shift(n, 1n, 0n)
  +X = Cons(b, t)
  +B = Bits(m)
  +f = {Bk.Term.App{Q1(), Bk.Term.Ref{Wn()}, Nu.Suc(n)} : Bk.Term}
  +r = Both(K.Kt.bit(b), Both(t, End()))
  +z = {Bk.Term.Lam{Q1(), Both(Bk.Term.Lab{K.Nm([87, 78, 105, 108])}, End())} : Bk.Term}
  R.trans(ds, Call(Nu.Suc(n), X), Bk.Term.App{Q1(), Tree(m), X}, Low(b, n, t),
    R.app_f(ds, Q1(), f, Tree(m), X,
      R.trans(ds, f, Bk.Term.App{Q1(), K.Kt.step(), Nu.Suc(n)}, Tree(m), Nu.call(ds, Wn(), K.Kt.step(), h, {==}, Q1(), Nu.Suc(n)),
        Nu.case_suc(ds, Q1(), z, Q1(), Tree(Bk.Term.Var{1n}), n))),
    R.trans(ds, Bk.Term.App{Q1(), Tree(m), X}, Bk.Term.App{Q1(), Bk.Term.Prj{Bk.Term.Prj{B}}, r}, Low(b, n, t),
      mat_pair(ds, Q1(), Wc(), Bk.Term.Prj{Bk.Term.Prj{B}}, Bk.Term.Efq{}, r),
      R.trans(ds, Bk.Term.App{Q1(), Bk.Term.Prj{Bk.Term.Prj{B}}, r}, Bk.Term.App{Q1(), Bk.Term.App{Q1(), Bk.Term.Prj{B}, K.Kt.bit(b)}, Both(t, End())}, Low(b, n, t),
        R.split(ds, Q1(), Q1(), Bk.Term.Prj{B}, K.Kt.bit(b), Both(t, End())),
        low(ds, b, Q1(), n, t))))

def word_zero(-ds: R.Ds, h: Nu.Has<ds, Wn(), K.Kt.step()>, +t: Bk.Term) -> R.Run(ds, Call(Nu.Zero(), t), K.Kt.word(0n, 0n)):
  +e = K.Kt.word(0n, 0n)
  +z = {Bk.Term.Lam{Q1(), e} : Bk.Term}
  +f = {Bk.Term.App{Q1(), Bk.Term.Ref{Wn()}, Nu.Zero()} : Bk.Term}
  R.trans(ds, Call(Nu.Zero(), t), Bk.Term.App{Q1(), z, t}, e,
    R.app_f(ds, Q1(), f, z, t,
      R.trans(ds, f, Bk.Term.App{Q1(), K.Kt.step(), Nu.Zero()}, z, Nu.call(ds, Wn(), K.Kt.step(), h, {==}, Q1(), Nu.Zero()),
        Nu.case_zero(ds, Q1(), z, Nu.Arm(Q1(), Tree(Bk.Term.Var{1n}))))),
    R.beta(ds, Q1(), Q1(), e, t))

def cons_run(-ds: R.Ds, +b: Bool, +t: Bk.Term, +u: Bk.Term, r: R.Run(ds, t, u)) -> R.Run(ds, Cons(b, t), Cons(b, u)):
  R.tup_b(ds, Q1(), Bk.Term.Lab{Wc()}, Both(K.Kt.bit(b), Both(t, End())), Both(K.Kt.bit(b), Both(u, End())),
    R.tup_b(ds, Q1(), K.Kt.bit(b), Both(t, End()), Both(u, End()), R.tup_a(ds, Q1(), t, u, End(), r)))

# the word t has the bit b below it. ih: Word.inc on t
def low_run(-ds: R.Ds, b: Bool, +n: Bk.Term, +p: Nat, +j: Nat, ih: R.Run(ds, Call(n, K.Kt.word(p, j)), K.Kt.word(p, 1n+j))) -> R.Run(ds, Low(b, n, K.Kt.word(p, j)), Cons(Bool.not(b), K.Kt.word(p, If(b, j)))):
  match b:
    case True{}:
      cons_run(ds, False{}, Call(n, K.Kt.word(p, j)), K.Kt.word(p, 1n+j), ih)
    case False{}:
      R.same(ds, Cons(True{}, K.Kt.word(p, j)))

def word_inc(-ds: R.Ds, n: Nat, +h: Nu.Has<ds, Wn(), K.Kt.step()>, +k: Nat) -> R.Run(ds, Call(Nu.Sucs(n, Nu.Zero()), K.Kt.word(n, k)), K.Kt.word(n, 1n+k)):
  match n:
    case 0n:
      word_zero(ds, h, K.Kt.word(0n, k))
    case 1n++p:
      +N = Nu.Sucs(p, Nu.Zero())
      +t = K.Kt.word(p, Q.half(k))
      %word_more(p, k) : R.Run(ds, Call(Nu.Suc(N), K.Kt.word(1n+p, k)), _)
      R.trans(ds, Call(Nu.Suc(N), Cons(Q.odd(k), t)), Low(Q.odd(k), N, t), Cons(Bool.not(Q.odd(k)), K.Kt.word(p, If(Q.odd(k), Q.half(k)))), word_one(ds, h, Q.odd(k), N, t),
        low_run(ds, Q.odd(k), N, p, Q.half(k), word_inc(ds, p, h, Q.half(k))))

# U32.inc
# -------

def Lit(t: Bk.Term) -> Bk.Term:
  Both(Bk.Term.Lab{K.Nm([85, 51, 50])}, Both(t, End()))

def lit_run(-ds: R.Ds, +t: Bk.Term, +u: Bk.Term, r: R.Run(ds, t, u)) -> R.Run(ds, Lit(t), Lit(u)):
  R.tup_b(ds, Q1(), Bk.Term.Lab{K.Nm([85, 51, 50])}, Both(t, End()), Both(u, End()), R.tup_a(ds, Q1(), t, u, End(), r))

def Width() -> Bk.Term:
  Nu.Sucs(Nms.n32(), Nu.Zero())

def lit_inc(-ds: R.Ds, +h: Nu.Has<ds, In(), K.Kt.inc()>, +hw: Nu.Has<ds, Wn(), K.Kt.step()>, +k: Nat) -> R.Run(ds, Bk.Term.App{Q1(), Bk.Term.Ref{In()}, K.Kt.u32(k)}, K.Kt.u32(1n+k)):
  +t = K.Kt.word(Nms.n32(), k)
  +f = Lit(Call(Width(), Bk.Term.Var{0n}))
  +a = {Bk.Term.Prj{Nu.Arm(Q1(), f)} : Bk.Term}
  +g = Lit(Call(Width(), t))
  R.trans(ds, Bk.Term.App{Q1(), Bk.Term.Ref{In()}, Lit(t)}, Bk.Term.App{Q1(), K.Kt.inc(), Lit(t)}, K.Kt.u32(1n+k),
    Nu.call(ds, In(), K.Kt.inc(), h, {==}, Q1(), Lit(t)),
    R.trans(ds, Bk.Term.App{Q1(), K.Kt.inc(), Lit(t)}, Bk.Term.App{Q1(), a, Both(t, End())}, K.Kt.u32(1n+k),
      mat_pair(ds, Q1(), K.Nm([85, 51, 50]), a, Bk.Term.Efq{}, Both(t, End())),
      R.trans(ds, Bk.Term.App{Q1(), a, Both(t, End())}, g, K.Kt.u32(1n+k), last(ds, Q1(), f, t),
        lit_run(ds, Call(Width(), t), K.Kt.word(Nms.n32(), 1n+k), word_inc(ds, Nms.n32(), hw, k)))))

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
            lit_inc(ds, hi, hw, j))))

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
    case 0n WBodies{+hf, +hw, +hz}:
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
          R.trans(ds, Call(N, y), Call(N, K.Kt.word(n, j)), K.Kt.word(n, 1n+j), R.app_x(ds, Q1(), Bk.Term.App{Q1(), Bk.Term.Ref{Wn()}, N}, y, K.Kt.word(n, j), wnat_go(ds, j, WBodies{hf, hw, hz}, n, Bk.Quan.Q2{}, Q1())),
            word_inc(ds, n, hw, j))))
