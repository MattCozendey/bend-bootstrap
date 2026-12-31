import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./touched.bend as To
import ./lets.bend as L
import ./passes_code.bend as P
import ./passes_step.bend as S
import ./passes_count.bend as Pc
import ./took.bend as Tk
import ./took_cost.bend as Tc
import ./took_pass.bend as Tp2

# What a pass that moves words costs
# ==================================
#
# Pc.moved with the steps: those of the code Ready come only when the words are all moved.

# the code Ready comes, or the pass ends here; t steps, for b steps after the pass
def Paid(+two: Nat, +c: U32, +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +t: Nat, +b: Nat) -> Data:
  Either<&2, &2, K.P2(P.Ran(S.Ready(), n, 0, 0, us, cs, z), Li.Le(t, Nat.add(Tp2.Wr(), b))), K.P2(K.P2({Me.St{us, cs} == z : Me.St}, Li.Le(1n+U32.to_nat(c), S.Two(two))), Li.Le(t, b))>

def Moved(+two: Nat, +l: U32, +st: U32, +vs: S.Vals(), +n: U32, +z: Me.St, +t: Nat, +b: Nat) -> Data:
  Sigma<&2, &2, S.Vals(), us => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, U32, c =>
    K.P2(K.P2(S.Held(vs, G.CH(), c), S.Held(us, G.CH(), U32.add(c, 8))), K.P2(K.P2(S.Held(us, G.Stage(), st), K.P2(S.Held(us, Ma.Two(), Gr.U(two)), S.Held(us, Ma.Left(), l))), Paid(two, U32.add(c, 8), n, us, cs, z, t, b)))>>>

def paid.of(b: Bool, +two: Nat, +c: U32, +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +t: Nat, +d: Nat, +r: Nat, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +e: {U32.is_ge(c, Gr.U(S.Two(two))) == b : Bool}, +h: P.Ran(S.Arm(b, S.Ready(), Sh.Code.end{}), n, 0, 0, us, cs, z),
  +le: Li.Le(t, Nat.add(d, Tp2.T(S.Arm(b, S.Ready(), Sh.Code.end{}), n, us, cs, 1n+r)))) -> Paid(two, c, n, us, cs, z, t, 1n+Nat.add(d, r)):
  match b:
    case True{}:
      Inl{(h, Li.lin([t, d, Tp2.T(S.Ready(), n, us, cs, 1n+r), Tp2.Wr(), r],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}, {==}, (le, (Tc.bd(S.Ready(), n, us, cs, 1n+r), {==}))))}
    case False{}:
      Inr{((Tp.some.inj(Me.St, Me.St{us, cs}, z, h), Pc.less.of(c, two, f, e)),
        Li.lin([t, d, r], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, (le, {==})))}

# the last test takes seven steps, and those of its arm
def tail(+two: Nat, +c: U32, +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +t: Nat, +d: Nat, +r: Nat, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +ht: S.Held(us, Ma.Two(), Gr.U(two)), +hc: S.Held(us, G.CH(), c),
  +h: P.Ran(Pc.Tail(), n, 0, 0, us, cs, z), +le: Li.Le(t, Nat.add(d, Tp2.T(Pc.Tail(), n, us, cs, r)))) -> Paid(two, c, n, us, cs, z, t, 1n+Nat.add(Nat.add(d, 7n), r)):
  +b = U32.is_ge(c, Gr.U(S.Two(two)))
  +ge = {Pc.ge.eval(us, n, cs, two, c, ht, hc) : {Me.Exp.eval(Ma.Ge(G.V(G.CH()), S.Frames()), n, us, cs) == Some{Me.Bit(U32.is_ge(c, Gr.U(S.Two(two))))} : Maybe<&2, U32>}}
  +h2 = {S.arm(Ma.Ge(G.V(G.CH()), S.Frames()), S.Ready(), Sh.Code.end{}, n, us, cs, z, Me.Bit(b), b, ge, L.bit.ne(b), h) : P.Ran(S.Arm(b, S.Ready(), Sh.Code.end{}), n, 0, 0, us, cs, z)}
  +a = Tp2.T(S.Arm(b, S.Ready(), Sh.Code.end{}), n, us, cs, 1n+r)
  +e = {Tc.arm(Ma.Ge(G.V(G.CH()), S.Frames()), S.Ready(), Sh.Code.end{}, n, us, cs, z, Me.Bit(b), b, r, ge, L.bit.ne(b), h2) : {Tp2.T(Pc.Tail(), n, us, cs, r) == 7n+a : Nat}}
  paid.of(b, two, c, n, us, cs, z, t, Nat.add(d, 7n), r, f, {==}, h2, 
    Li.lin([t, d, a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{7n}}, Li.Ex.v{2n}}, {==}, ((%e : Li.Le(t, Nat.add(d, _)); le), {==})))

# the number of the channel goes up, and the last test comes
def last.with(+two: Nat, +l: U32, +st: U32, +vs: S.Vals(), +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +t: Nat, +d: Nat, +r: Nat, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +ec: {Me.At(U32, vs, G.CH(), 0) == Me.At(U32, us, G.CH(), 0) : Maybe<&2, U32>}, +hs: S.Held(us, G.Stage(), st), +ht: S.Held(us, Ma.Two(), Gr.U(two)), +hl: S.Held(us, Ma.Left(), l),
  +x: U32, +p: {Me.Exp.eval(Ma.Add(G.V(G.CH()), G.K(8)), n, us, cs) == Some{x} : Maybe<&2, U32>}, +q: P.Ran(Pc.Tail(), n, 0, 0, Me.With(U32, us, G.CH(), 0, x), cs, z), +le: Li.Le(t, Nat.add(d, Tp2.T(S.Parks.last(), n, us, cs, r))), e: Sigma<&2, &2, U32, c => K.P2(S.Held(us, G.CH(), c), {U32.add(c, 8) == x : U32})>) -> Moved(two, l, st, vs, n, z, t, 1n+Nat.add(Nat.add(Nat.add(d, 3n), 7n), r)):
  match e:
    case Tuple{+c, Tuple{+pc, +ex}}:
      +y = U32.add(c, 8)
      +a = Tp2.T(Pc.Tail(), n, Me.With(U32, us, G.CH(), 0, x), cs, r)
      +l1 = {(%p : Li.Le(t, Nat.add(d, Tk.On.word(_, +w => X.Exp.cost(Ma.Add(G.V(G.CH()), G.K(8)), 1n+Tp2.T(Pc.Tail(), n, Me.With(U32, us, G.CH(), 0, w), cs, r))))); le) : Li.Le(t, Nat.add(d, 3n+Tp2.T(Pc.Tail(), n, Me.With(U32, us, G.CH(), 0, x), cs, r)))}
      +l2 = {Li.lin([t, d, a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{3n}}, Li.Ex.v{2n}}, {==}, (l1, {==})) : Li.Le(t, Nat.add(Nat.add(d, 3n), Tp2.T(Pc.Tail(), n, Me.With(U32, us, G.CH(), 0, x), cs, r)))}
      (Me.With(U32, us, G.CH(), 0, y), (cs, (c, ((Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, G.CH(), 0), Me.At(U32, us, G.CH(), 0), Some{c}, ec, pc), S.held.now(us, G.CH(), c, y, pc)),
        ((S.held.other(us, G.CH(), G.Stage(), st, y, {==}, hs), (S.held.other(us, G.CH(), Ma.Two(), Gr.U(two), y, {==}, ht), S.held.other(us, G.CH(), Ma.Left(), l, y, {==}, hl))),
          tail(two, y, n, Me.With(U32, us, G.CH(), 0, y), cs, z, t, Nat.add(d, 3n), r, f, S.held.other(us, G.CH(), Ma.Two(), Gr.U(two), y, {==}, ht), S.held.now(us, G.CH(), c, y, pc),
            (%Equal.sym(U32, y, x, ex) : P.Ran(Pc.Tail(), n, 0, 0, Me.With(U32, us, G.CH(), 0, _), cs, z); q),
            (%Equal.sym(U32, y, x, ex) : Li.Le(t, Nat.add(Nat.add(d, 3n), Tp2.T(Pc.Tail(), n, Me.With(U32, us, G.CH(), 0, _), cs, r))); l2)))))))

def last(+two: Nat, +l: U32, +st: U32, +vs: S.Vals(), +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +t: Nat, +d: Nat, +r: Nat, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +hs: S.Held(vs, G.Stage(), st), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l),
  k: To.Kept(S.Park.vars(), vs, us), h: P.Ran(S.Parks.last(), n, 0, 0, us, cs, z), +le: Li.Le(t, Nat.add(d, Tp2.T(S.Parks.last(), n, us, cs, r)))) -> Moved(two, l, st, vs, n, z, t, 1n+Nat.add(Nat.add(Nat.add(d, 3n), 7n), r)):
  match k:
    case Tuple{+a, Tuple{b, Tuple{c, Tuple{e, _}}}}:
      +hs1 = {S.held.kept(vs, us, G.Stage(), st, b, hs) : S.Held(us, G.Stage(), st)}
      +ht1 = {S.held.kept(vs, us, Ma.Two(), Gr.U(two), c, ht) : S.Held(us, Ma.Two(), Gr.U(two))}
      +hl1 = {S.held.kept(vs, us, Ma.Left(), l, e, hl) : S.Held(us, Ma.Left(), l)}
      X.given(U32, Me.St, Moved(two, l, st, vs, n, z, t, 1n+Nat.add(Nat.add(Nat.add(d, 3n), 7n), r)), Me.Exp.eval(Ma.Add(G.V(G.CH()), G.K(8)), n, us, cs), x => Me.Code.run(Pc.Tail(), n, 0, 0, Me.With(U32, us, G.CH(), 0, x), cs), z, h,
        +x => +p => q => last.with(two, l, st, vs, n, us, cs, z, t, d, r, f, a, hs1, ht1, hl1, x, p, q, le, Pc.plus.of(us, x, p)))

# the moves of the eight words
def Eight() -> Sh.Code:
  S.First(S.Parks())

def eight.leaves() -> P.Yes(To.Code.leaves(Eight(), S.Park.vars())):
  {==}

def eight.bd() -> {Tc.Bd(Eight()) == 328n : Nat}:
  {==}

def eight(+n: U32, +vs: S.Vals(), +m: Mm.Buffers, +us: S.Vals(), +cs: Mm.Buffers, +r: Nat, e: P.Ran(Eight(), n, 0, 0, vs, m, Me.St{us, cs})) -> Li.Le(Tp2.T(S.Parks(), n, vs, m, r), Nat.add(331n, Tp2.T(S.Parks.last(), n, us, cs, r))):
  +a = Tp2.T(S.Parks.last(), n, us, cs, r)
  +g = {Tc.bd(Eight(), n, vs, m, 1n+a) : Li.Le(Tp2.T(Eight(), n, vs, m, 1n+a), Nat.add(Tc.Bd(Eight()), 1n+a))}
  +g1 = {(%eight.bd() : Li.Le(Tp2.T(Eight(), n, vs, m, 1n+a), Nat.add(_, 1n+a)); g) : Li.Le(Tp2.T(Eight(), n, vs, m, 1n+a), Nat.add(328n, 1n+a))}
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Eight(), n, 0, 0, vs, m), Some{Me.St{us, cs}}, e) : Li.Le(2n+Tp2.T(Eight(), n, vs, m, 1n+Tk.On.state(_, +ws => +ds => Tp2.T(S.Parks.last(), n, ws, ds, r))), Nat.add(331n, a))
  Li.lin([Tp2.T(Eight(), n, vs, m, 1n+a), a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{328n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{331n}, Li.Ex.v{1n}}, {==}, (g1, {==}))

# LEMMA: what the pass leaves, and its steps
def moved(+two: Nat, +l: U32, +st: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +hs: S.Held(vs, G.Stage(), st), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), h: P.Ran(S.Parks(), n, 0, 0, vs, m, z)) -> Moved(two, l, st, vs, n, z, Tp2.T(S.Parks(), n, vs, m, r), 342n+r):
  C.ran(Moved(two, l, st, vs, n, z, Tp2.T(S.Parks(), n, vs, m, r), 342n+r), Me.Code.run(Eight(), n, 0, 0, vs, m), us => cs => Me.Code.run(S.Parks.last(), n, 0, 0, us, cs), z, h,
    +us => +cs => +e => q => last(two, l, st, vs, n, us, cs, z, Tp2.T(S.Parks(), n, vs, m, r), 331n, r, f, hs, ht, hl, To.kept(Eight(), n, 0, 0, S.Park.vars(), vs, vs, m, Me.St{us, cs}, e, eight.leaves(), To.kept.all(S.Park.vars(), vs)), q, eight(n, vs, m, us, cs, r, e)))
