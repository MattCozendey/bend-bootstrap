import Base
import ../../../../Shared/proofs/lin.bend as Li
import ./passes_step.bend as S
import ./took_cost.bend as Tc
import ./took_pass.bend as Ps
import ./took_need.bend as Nd
import ./took_cut.bend as Ct

# The numbers of the shader
# =========================

def Real() -> Nd.Weights:
  Nd.Weights{812n, 2544n, 5891n, 1091n}

def bd.board() -> {Tc.Bd(S.Boards()) == 797n : Nat}:
  {==}

def bd.decide() -> {Tc.Bd(S.Decides()) == 2523n : Nat}:
  {==}

def bd.walk() -> {Tc.Bd(S.Learns()) == 441n : Nat}:
  {==}

def bd.ready() -> {Tc.Bd(S.Ready()) == 1091n : Nat}:
  {==}

def by(+k: Nat, +x: Nat, +n: Nat, +b: Nat, h: Li.Le(x, n), g: Li.Le(Nat.add(k, n), b)) -> Li.Le(Nat.add(k, x), b):
  Li.lin([k, x, n, b], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}, {==}, (h, (g, {==})))

def board() -> Li.Le(Ps.Wb(), 812n):
  by(15n, Tc.Bd(S.Boards()), 797n, 812n, Ct.le.of(Tc.Bd(S.Boards()), 797n, bd.board()), {==})

def decide() -> Li.Le(Ps.Wd(), 2544n):
  by(21n, Tc.Bd(S.Decides()), 2523n, 2544n, Ct.le.of(Tc.Bd(S.Decides()), 2523n, bd.decide()), {==})

def turn() -> Li.Le(Ps.Wt(), 5891n):
  by(9n, Tc.Bd(S.Turns()), 5882n, 5891n, Ct.turn(), {==})

def walk() -> Li.Le(Ps.Wl(), 5891n):
  by(27n, Tc.Bd(S.Learns()), 441n, 5891n, Ct.le.of(Tc.Bd(S.Learns()), 441n, bd.walk()), {==})

def ready() -> Li.Le(Ps.Wr(), 1091n):
  Ct.le.of(Tc.Bd(S.Ready()), 1091n, bd.ready())

# LEMMA: the weights are enough
def enough() -> Nd.Enough(Real()):
  ((board(), decide()), ((turn(), walk()), ready()))
