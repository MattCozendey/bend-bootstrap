import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./host/cost.bend as Co
import ./passes_code.bend as P
import ./passes_step.bend as S
import ./took_cost.bend as Tc

# The static cost of a turn
# =========================
#
# It is too large for one computation, so it is cut in pieces.

def A1() -> Sh.Code:
  S.First(S.First(P.Rest(16n, S.Turns())))

def bd.jumps() -> {Tc.Bd(S.First(A1())) == 4082n : Nat}:
  {==}

def bd.top() -> {Tc.Bd(P.Rest(1n, A1())) == 120n : Nat}:
  {==}

def bd.rest() -> {Tc.Bd(P.Rest(17n, S.Turns())) == 907n : Nat}:
  {==}

# the first j instructions
def Front(j: Nat, c: Sh.Code) -> Sh.Code:
  match j c:
    case 0n _: Sh.Code.end{}
    case 1n+p Sh.Code.set{v, e, d}: Sh.Code.set{v, e, Front(p, d)}
    case 1n+p Sh.Code.put{b, y, e, d}: Sh.Code.put{b, y, e, Front(p, d)}
    case 1n+p Sh.Code.if{e, a, b, d}: Sh.Code.if{e, a, b, Front(p, d)}
    case 1n+p Sh.Code.switch{e, cs, d}: Sh.Code.switch{e, cs, Front(p, d)}
    case 1n+_ Sh.Code.case{a, cs}: Sh.Code.case{a, cs}
    case 1n+_ Sh.Code.end{}: Sh.Code.end{}

def cut(j: Nat, c: Sh.Code, +r: Nat) -> {C.Code.cost(Front(j, c), C.Code.cost(P.Rest(j, c), r)) == C.Code.cost(c, r) : Nat}:
  match j c:
    case 0n _: {==}
    case 1n+p Sh.Code.set{_, +e, +d}: Equal.cong(Nat, Nat, x => X.Exp.cost(e, 1n+x), C.Code.cost(Front(p, d), C.Code.cost(P.Rest(p, d), r)), C.Code.cost(d, r), cut(p, d, r))
    case 1n+p Sh.Code.put{_, +y, +e, +d}: Equal.cong(Nat, Nat, x => X.Exp.cost(y, X.Exp.cost(e, 2n+x)), C.Code.cost(Front(p, d), C.Code.cost(P.Rest(p, d), r)), C.Code.cost(d, r), cut(p, d, r))
    case 1n+p Sh.Code.if{+e, +a, +b, +d}: Equal.cong(Nat, Nat, +x => X.Exp.cost(e, 2n+Nat.max(C.Code.cost(a, 1n+x), C.Code.cost(b, 1n+x))), C.Code.cost(Front(p, d), C.Code.cost(P.Rest(p, d), r)), C.Code.cost(d, r), cut(p, d, r))
    case 1n+p Sh.Code.switch{+e, +cs, +d}: Equal.cong(Nat, Nat, x => X.Exp.cost(e, 1n+C.Code.cost(cs, x)), C.Code.cost(Front(p, d), C.Code.cost(P.Rest(p, d), r)), C.Code.cost(d, r), cut(p, d, r))
    case 1n+_ Sh.Code.case{_, _}: {==}
    case 1n+_ Sh.Code.end{}: {==}

def join(+j: Nat, +c: Sh.Code, +p: Nat, +q: Nat, +hp: Li.Le(Tc.Bd(Front(j, c)), p), +hq: Li.Le(Tc.Bd(P.Rest(j, c)), q)) -> Li.Le(Tc.Bd(c), Nat.add(p, q)):
  %cut(j, c, 0n) : Li.Le(_, Nat.add(p, q))
  +z = Tc.Bd(P.Rest(j, c))
  +a = Tc.Bd(Front(j, c))
  Li.lin([C.Code.cost(Front(j, c), z), a, z, p, q], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (Co.code.by(Front(j, c), z, 0n, z, K.le.refl(z)), (hp, (hq, {==}))))

def more(+a: Sh.Code, +z: Nat, +p: Nat, +q: Nat, +ha: Li.Le(Tc.Bd(a), p), +hz: Li.Le(z, q)) -> Li.Le(C.Code.cost(a, 1n+z), 1n+Nat.add(p, q)):
  Li.lin([C.Code.cost(a, 1n+z), Tc.Bd(a), z, p, q], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==},
    (Co.code.by(a, 1n+z, 0n, 1n+z, K.le.refl(1n+z)), (ha, (hz, {==}))))

def fork(+e: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +p: Nat, +q: Nat, +ha: Li.Le(Tc.Bd(a), p), +hb: Li.Le(Tc.Bd(b), p), +hd: Li.Le(Tc.Bd(d), q)) -> Li.Le(Tc.Bd(Sh.Code.if{e, a, b, d}), X.Exp.cost(e, 3n+Nat.add(p, q))):
  +z = Tc.Bd(d)
  Tc.exp.mono(e, 2n+Nat.max(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z)), 3n+Nat.add(p, q), Co.max.le(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z), 1n+Nat.add(p, q), more(a, z, p, q, ha, hd), more(b, z, p, q, hb, hd)))

def Cond(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.if{e, _, _, _}: e
    case _: Sh.Exp.k{0}

def If(+c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Cond(c), S.First(c), S.Second(c), P.Rest(1n, c)}

def jumps.is() -> {If(A1()) == A1() : Sh.Code}:
  {==}

def again.is() -> {If(S.First(P.Rest(16n, S.Turns()))) == S.First(P.Rest(16n, S.Turns())) : Sh.Code}:
  {==}

def late.is() -> {If(P.Rest(16n, S.Turns())) == P.Rest(16n, S.Turns()) : Sh.Code}:
  {==}

def le.of(+x: Nat, +n: Nat, e: {x == n : Nat}) -> Li.Le(x, n):
  %Equal.sym(Nat, x, n, e) : Li.Le(_, n)
  K.le.refl(n)

def bd.a1() -> Li.Le(Tc.Bd(A1()), 4205n):
  %jumps.is() : Li.Le(Tc.Bd(_), 4205n)
  fork(Cond(A1()), S.First(A1()), S.Second(A1()), P.Rest(1n, A1()), 4082n, 120n, le.of(Tc.Bd(S.First(A1())), 4082n, bd.jumps()), {==}, le.of(Tc.Bd(P.Rest(1n, A1())), 120n, bd.top()))

def bd.a0() -> Li.Le(Tc.Bd(S.First(P.Rest(16n, S.Turns()))), 4211n):
  +c = S.First(P.Rest(16n, S.Turns()))
  %again.is() : Li.Le(Tc.Bd(_), 4211n)
  fork(Cond(c), S.First(c), S.Second(c), P.Rest(1n, c), 4205n, 0n, bd.a1(), {==}, {==})

def bd.late() -> Li.Le(Tc.Bd(P.Rest(16n, S.Turns())), 5121n):
  +c = P.Rest(16n, S.Turns())
  %late.is() : Li.Le(Tc.Bd(_), 5121n)
  fork(Cond(c), S.First(c), S.Second(c), P.Rest(1n, c), 4211n, 907n, bd.a0(), {==}, le.of(Tc.Bd(P.Rest(17n, S.Turns())), 907n, bd.rest()))

def bd.front() -> {Tc.Bd(Front(16n, S.Turns())) == 765n : Nat}:
  {==}

# LEMMA: the count of a turn
def turn() -> Li.Le(Tc.Bd(S.Turns()), 5886n):
  join(16n, S.Turns(), 765n, 5121n, le.of(Tc.Bd(Front(16n, S.Turns())), 765n, bd.front()), bd.late())
