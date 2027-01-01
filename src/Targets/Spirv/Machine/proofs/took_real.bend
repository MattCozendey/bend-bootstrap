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
  Nd.Weights{812n, 2548n, 5895n, 1095n}

def bd.board() -> {Tc.Bd(S.Boards()) == 797n : Nat}:
  {==}

def bd.decide() -> {Tc.Bd(S.Decides()) == 2527n : Nat}:
  {==}

def bd.walk() -> {Tc.Bd(S.Learns()) == 445n : Nat}:
  {==}

def bd.ready() -> {Tc.Bd(S.Ready()) == 1095n : Nat}:
  {==}

def by(+k: Nat, +x: Nat, +n: Nat, +b: Nat, h: Li.Le(x, n), g: Li.Le(Nat.add(k, n), b)) -> Li.Le(Nat.add(k, x), b):
  Li.lin([k, x, n, b], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}, {==}, (h, (g, {==})))

def board() -> Li.Le(Ps.Wb(), 812n):
  by(15n, Tc.Bd(S.Boards()), 797n, 812n, Ct.le.of(Tc.Bd(S.Boards()), 797n, bd.board()), {==})

def decide() -> Li.Le(Ps.Wd(), 2548n):
  by(21n, Tc.Bd(S.Decides()), 2527n, 2548n, Ct.le.of(Tc.Bd(S.Decides()), 2527n, bd.decide()), {==})

def turn() -> Li.Le(Ps.Wt(), 5895n):
  by(9n, Tc.Bd(S.Turns()), 5886n, 5895n, Ct.turn(), {==})

def walk() -> Li.Le(Ps.Wl(), 5895n):
  by(27n, Tc.Bd(S.Learns()), 445n, 5895n, Ct.le.of(Tc.Bd(S.Learns()), 445n, bd.walk()), {==})

def ready() -> Li.Le(Ps.Wr(), 1095n):
  Ct.le.of(Tc.Bd(S.Ready()), 1095n, bd.ready())

# LEMMA: the weights are enough
def enough() -> Nd.Enough(Real()):
  ((board(), decide()), ((turn(), walk()), ready()))
