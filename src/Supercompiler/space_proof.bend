import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/proof.bend as IncP
import ./impl.bend as Opt
import ./proof.bend as OPr
import ./book_proof.bend as BP
import ./book_complete.bend as BC
import ./tier1_proof.bend as T1P
import ./tier1_book_proof.bend as T1B

# Whole-Book Supercompiler Space Bound (`Program.largest`) Preservation Proof
# ===========================================================================
#
# Proves that optimizing ANY book `ds` with Tier-0 (`Opt.book_safe`) and/or
# Tier-1 (`T1B.book_inline`) NEVER increases peak term size (`Program.largest`):
#   1. `SpP.largest_skip`: skipping `m <= n` deterministic `Eval` steps never
#      exceeds the peak term size of the full `n`-step run.
#   2. `SpP.book_safe_space`: if `ds` reaches value `v` in `n` steps, then
#      `Opt.book_safe(fuel, ds)` reaches `v` in `k <= n` steps with
#      `Program.largest.go(k, opt, t) <= Program.largest.go(n, ds, t)`.
#   3. `SpP.book_inline_space`: the same exact `1.00x` space bound for
#      `T1B.book_inline(env, ds)`.
#   4. `SpP.book_tier1_space`: full 2-tier composition (`Opt.book_safe` after
#      `T1B.book_inline(T1B.collect_env(ds), ds)`) preserves `Program.result`,
#      step count (`k <= n`), AND `Program.largest` (`<= 1.00x`).

# 1. Nat.max & Program.largest Monotonicity Helpers
# -------------------------------------------------

def SpP.nat_le_max_r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n b0: IncP.Fuel.nat_le_refl(b0)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: SpP.nat_le_max_r(ap, bp)

def SpP.nat_le_max_l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n b0: IncP.Fuel.nat_le_0(b0)
    case 1n+ap 0n: IncP.Fuel.nat_le_refl(ap)
    case 1n+ap 1n+bp: SpP.nat_le_max_l(ap, bp)

def SpP.nat_max_mono_r(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), Nat.max(a, c)) == True{} : Bool}:
  match a b c:
    case 0n _ _: h
    case 1n+ap 0n 0n: IncP.Fuel.nat_le_refl(ap)
    case 1n+ap 0n 1n+cp: SpP.nat_le_max_l(ap, cp)
    case 1n+ap 1n+bp 0n: Empty.absurd({Nat.is_le(Nat.max(1n+ap, 1n+bp), Nat.max(1n+ap, 0n)) == True{} : Bool}, BP.BP.false_ne_true(h))
    case 1n+ap 1n+bp 1n+cp: SpP.nat_max_mono_r(ap, bp, cp, h)

def SpP.largest_step_ge(
  +np: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  hstep: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}
) -> {Nat.is_le(Pg.Program.largest.go(np, ds, u), Pg.Program.largest.go(1n+np, ds, t)) == True{} : Bool}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hstep) :
    {Nat.is_le(Pg.Program.largest.go(np, ds, u),
      Nat.max(Pg.Term.size(t), Pg.Program.largest.next(_, next => Pg.Program.largest.go(np, ds, next)))) == True{} : Bool}
  SpP.nat_le_max_r(Pg.Term.size(t), Pg.Program.largest.go(np, ds, u))

def SpP.largest_skip.step(
  +mp: Nat, +np2: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +u2: Bk.Term,
  st: Maybe<Bk.Term>, hst: {El.Eval.step(ds, u) == st : Maybe<Bk.Term>},
  hle: {Nat.is_le(mp, np2) == True{} : Bool},
  hm: {El.Eval.run(mp, ds, El.Eval.step(ds, u)) == Some{u2} : Maybe<Bk.Term>},
  ih: @+u1: Bk.Term ->
    {Nat.is_le(mp, np2) == True{} : Bool} ->
    {El.Eval.steps(mp, ds, u1) == Some{u2} : Maybe<Bk.Term>} ->
    {Nat.is_le(Pg.Program.largest.go(Nat.sub(np2, mp), ds, u2), Pg.Program.largest.go(np2, ds, u1)) == True{} : Bool}
) -> {Nat.is_le(Pg.Program.largest.go(Nat.sub(np2, mp), ds, u2), Pg.Program.largest.go(1n+np2, ds, u)) == True{} : Bool}:
  match st:
    case None{}:
      Empty.absurd(
        {Nat.is_le(Pg.Program.largest.go(Nat.sub(np2, mp), ds, u2), Pg.Program.largest.go(1n+np2, ds, u)) == True{} : Bool},
        (%BP.BP.run_none(mp, ds, u2,
          Equal.trans(Maybe<Bk.Term>, El.Eval.run(mp, ds, None{}), El.Eval.run(mp, ds, El.Eval.step(ds, u)), Some{u2},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(mp, ds, r), None{}, El.Eval.step(ds, u),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), None{}, hst)), hm)) : OPr.SP.is_none_1(_); Unit{}))
    case Some{+u1}:
      BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u1}, hst,
        {Nat.is_le(Pg.Program.largest.go(Nat.sub(np2, mp), ds, u2), Pg.Program.largest.go(1n+np2, ds, u)) == True{} : Bool})(
        hst1 => hst2 =>
          +hm1 = Equal.trans(Maybe<Bk.Term>, El.Eval.run(mp, ds, Some{u1}), El.Eval.run(mp, ds, El.Eval.step(ds, u)), Some{u2},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(mp, ds, r), Some{u1}, El.Eval.step(ds, u),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u1}, hst1)), hm)
          BC.BC.nat_le_trans(
            Pg.Program.largest.go(Nat.sub(np2, mp), ds, u2),
            Pg.Program.largest.go(np2, ds, u1),
            Pg.Program.largest.go(1n+np2, ds, u))(
            ih(u1, hle, hm1),
            SpP.largest_step_ge(np2, ds, u, u1, hst2)))

def SpP.un_some(d: Bk.Term, m: Maybe<Bk.Term>) -> Bk.Term:
  match m:
    case Some{x}: x
    case None{}: d

def SpP.some_inj(+a: Bk.Term, +b: Bk.Term, h: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, m => SpP.un_some(a, m), Some{a}, Some{b}, h)

# Skipping m <= n deterministic Eval steps never exceeds the original run's peak term size!
def SpP.largest_skip(
  m: Nat, n: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +u2: Bk.Term
) ->
  {Nat.is_le(m, n) == True{} : Bool} ->
  {El.Eval.steps(m, ds, u) == Some{u2} : Maybe<Bk.Term>} ->
  {Nat.is_le(Pg.Program.largest.go(Nat.sub(n, m), ds, u2), Pg.Program.largest.go(n, ds, u)) == True{} : Bool}:
  match m n:
    case 0n +n0:
      _ => hm =>
        %Equal.sym(Nat, Nat.sub(n0, 0n), n0, BC.BC.sub_zero(n0)) :
          {Nat.is_le(Pg.Program.largest.go(_, ds, u2), Pg.Program.largest.go(n0, ds, u)) == True{} : Bool}
        %SpP.some_inj(u, u2, hm) :
          {Nat.is_le(Pg.Program.largest.go(n0, ds, _), Pg.Program.largest.go(n0, ds, u)) == True{} : Bool}
        IncP.Fuel.nat_le_refl(Pg.Program.largest.go(n0, ds, u))
    case 1n+_ 0n:
      hle => _ =>
        Empty.absurd(
          {Nat.is_le(Pg.Program.largest.go(0n, ds, u2), Pg.Program.largest.go(0n, ds, u)) == True{} : Bool},
          BP.BP.false_ne_true(hle))
    case 1n+(+mp) 1n+(+np2):
      hle => hm =>
        SpP.largest_skip.step(mp, np2, ds, u, u2, El.Eval.step(ds, u), {==}, hle, hm,
          +u1 => hle1 => hm1 => SpP.largest_skip(mp, np2, ds, u1, u2)(hle1, hm1))

# 2. Tier-0 (`Opt.book_safe`) Peak Term Size Bound
# ------------------------------------------------

def SpP.SpaceGoal(+opt_ds: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +n: Nat, +t: Bk.Term, +v: Bk.Term) -> Type:
  Sigma<Nat, k =>
    Sigma<{Nat.is_le(k, n) == True{} : Bool}, _ =>
      Sigma<{El.Eval.steps(k, opt_ds, t) == Some{v} : Maybe<Bk.Term>}, _ =>
        {Nat.is_le(Pg.Program.largest.go(k, opt_ds, t), Pg.Program.largest.go(n, ds, t)) == True{} : Bool}>>>

def SpP.safe.after_ih(
  +np: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term, +u2: Bk.Term, +v: Bk.Term,
  hstep_ds: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>},
  hstep_opt: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), t) == Some{u2} : Maybe<Bk.Term>},
  hskip_lg: {Nat.is_le(Pg.Program.largest.go(Nat.sub(np, m), ds, u2), Pg.Program.largest.go(np, ds, u)) == True{} : Bool},
  res: SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, Nat.sub(np, m), u2, v)
) -> SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v):
  match res:
    case Tuple{+k1, Tuple{hk1_le, Tuple{hk1_steps, hk1_lg}}}:
      BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t), Some{u2}, hstep_opt,
        SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v))(
        hs1 => hs2 =>
          +hlg_u2_u = BC.BC.nat_le_trans(
            Pg.Program.largest.go(k1, Opt.Opt.book_safe(fuel, ds), u2),
            Pg.Program.largest.go(Nat.sub(np, m), ds, u2),
            Pg.Program.largest.go(np, ds, u))(hk1_lg, hskip_lg)
          Tuple{1n+k1, Tuple{
            BC.BC.nat_le_trans(k1, Nat.sub(np, m), np)(hk1_le, BC.BC.sub_le(np, m)),
            Tuple{
              (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t), Some{u2}, hs1) :
                {El.Eval.run(k1, Opt.Opt.book_safe(fuel, ds), _) == Some{v} : Maybe<Bk.Term>};
                hk1_steps),
              (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t), Some{u2}, hs2) :
                {Nat.is_le(Nat.max(Pg.Term.size(t), Pg.Program.largest.next(_, nx => Pg.Program.largest.go(k1, Opt.Opt.book_safe(fuel, ds), nx))),
                  Pg.Program.largest.go(1n+np, ds, t)) == True{} : Bool};
                %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hstep_ds) :
                  {Nat.is_le(Nat.max(Pg.Term.size(t), Pg.Program.largest.go(k1, Opt.Opt.book_safe(fuel, ds), u2)),
                    Nat.max(Pg.Term.size(t), Pg.Program.largest.next(_, nx => Pg.Program.largest.go(np, ds, nx)))) == True{} : Bool};
                SpP.nat_max_mono_r(Pg.Term.size(t),
                  Pg.Program.largest.go(k1, Opt.Opt.book_safe(fuel, ds), u2),
                  Pg.Program.largest.go(np, ds, u), hlg_u2_u))}}})

def SpP.safe.after_skip(
  +bp: Nat, +np: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term, +u2: Bk.Term, +v: Bk.Term,
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hstep_ds: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>},
  hstep_opt: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), t) == Some{u2} : Maybe<Bk.Term>},
  hm: {El.Eval.steps(m, ds, u) == Some{u2} : Maybe<Bk.Term>},
  sk: Sigma<{Nat.is_le(m, np) == True{} : Bool},
    _ => {El.Eval.steps(Nat.sub(np, m), ds, u2) == Some{v} : Maybe<Bk.Term>}>,
  ih: @+n2: Nat -> @+t2: Bk.Term ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, n2, t2, v)
) -> SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v):
  match sk:
    case Tuple{hm_le, hrem}:
      +h_sub_le_bp = BC.BC.nat_le_trans(Nat.sub(np, m), np, bp)(BC.BC.sub_le(np, m), hle)
      +hskip_lg = SpP.largest_skip(m, np, ds, u, u2)(hm_le, hm)
      SpP.safe.after_ih(np, m, ds, fuel, t, u, u2, v, hstep_ds, hstep_opt, hskip_lg,
        ih(Nat.sub(np, m), u2, h_sub_le_bp, hval, hrem))

def SpP.safe.unpack(
  +bp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hstep_ds: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>},
  hnp: {El.Eval.steps(np, ds, u) == Some{v} : Maybe<Bk.Term>},
  sim: BC.BC.StepSim(ds, fuel, t, u),
  ih: @+n2: Nat -> @+t2: Bk.Term ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, n2, t2, v)
) -> SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v):
  match sim:
    case Tuple{+u2, Tuple{+m, Tuple{hstep_opt, hm}}}:
      BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.steps(m, ds, u), Some{u2}, hm,
        SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v))(
        hm1 => hm2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{}, hval,
            SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v))(
            hval1 => hval2 =>
              SpP.safe.after_skip(bp, np, m, ds, fuel, t, u, u2, v, hle, hval2, hstep_ds, hstep_opt, hm2,
                BC.BC.steps_skip(m, np, ds, u, u2, v)(hval1, hnp, hm1), ih)))

def SpP.safe.step(
  +bp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +v: Bk.Term,
  st: Maybe<Bk.Term>, hst: {El.Eval.step(ds, t) == st : Maybe<Bk.Term>},
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hn: {El.Eval.run(np, ds, El.Eval.step(ds, t)) == Some{v} : Maybe<Bk.Term>},
  ih: @+n2: Nat -> @+t2: Bk.Term ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, n2, t2, v)
) -> SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v):
  match st:
    case None{}:
      Empty.absurd(
        SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v),
        (%BP.BP.run_none(np, ds, v,
          Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, None{}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), None{}, El.Eval.step(ds, t),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, hst)), hn)) : OPr.SP.is_none_1(_); Unit{}))
    case Some{+u}:
      BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst,
        SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v))(
        hst1 => hst2 =>
          BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst2,
            SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v))(
            hst2a => hst2b =>
              SpP.safe.unpack(bp, np, ds, fuel, t, u, v, hle, hval, hst2a,
                Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, Some{u}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
                  Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), Some{u}, El.Eval.step(ds, t),
                    Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst1)), hn),
                BC.BC.step_ds_sim(ds, fuel, t, u)(hst2b), ih)))

def SpP.book_safe_space.go(
  bound: Nat, n: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +v: Bk.Term
) ->
  {Nat.is_le(n, bound) == True{} : Bool} ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, n, t, v):
  match bound n:
    case 0n 0n:
      _ => _ => hn => Tuple{0n, Tuple{{==}, Tuple{hn, IncP.Fuel.nat_le_refl(Pg.Term.size(t))}}}
    case 0n 1n+np:
      hle => _ => _ =>
        Empty.absurd(SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, 1n+np, t, v), BP.BP.false_ne_true(hle))
    case 1n+_ 0n:
      _ => _ => hn => Tuple{0n, Tuple{{==}, Tuple{hn, IncP.Fuel.nat_le_refl(Pg.Term.size(t))}}}
    case 1n+(+bp) 1n+(+np):
      hle => hval => hn =>
        SpP.safe.step(bp, np, ds, fuel, t, v, El.Eval.step(ds, t), {==}, hle, hval, hn,
          +n2 => +t2 => hle2 => hval2 => hn2 => SpP.book_safe_space.go(bp, n2, ds, fuel, t2, v)(hle2, hval2, hn2))

# THEOREM 1: Tier-0 (`Opt.book_safe`) preserves values in k <= n steps AND peak term size <= 1.00x!
def SpP.book_safe_space(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +v: Bk.Term
) ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  SpP.SpaceGoal(Opt.Opt.book_safe(fuel, ds), ds, n, t, v):
  hval => hn =>
    SpP.book_safe_space.go(n, n, ds, fuel, t, v)(IncP.Fuel.nat_le_refl(n), hval, hn)

# 3. Tier-1 (`T1B.book_inline`) Peak Term Size Bound
# --------------------------------------------------

def SpP.inl.after_ih(
  +np: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, +t: Bk.Term, +u: Bk.Term, +u2: Bk.Term, +v: Bk.Term,
  hstep_ds: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>},
  hstep_opt: {El.Eval.step(T1B.T1B.book_inline(env, ds), t) == Some{u2} : Maybe<Bk.Term>},
  hskip_lg: {Nat.is_le(Pg.Program.largest.go(Nat.sub(np, m), ds, u2), Pg.Program.largest.go(np, ds, u)) == True{} : Bool},
  res: SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, Nat.sub(np, m), u2, v)
) -> SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v):
  match res:
    case Tuple{+k1, Tuple{hk1_le, Tuple{hk1_steps, hk1_lg}}}:
      BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(T1B.T1B.book_inline(env, ds), t), Some{u2}, hstep_opt,
        SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v))(
        hs1 => hs2 =>
          +hlg_u2_u = BC.BC.nat_le_trans(
            Pg.Program.largest.go(k1, T1B.T1B.book_inline(env, ds), u2),
            Pg.Program.largest.go(Nat.sub(np, m), ds, u2),
            Pg.Program.largest.go(np, ds, u))(hk1_lg, hskip_lg)
          Tuple{1n+k1, Tuple{
            BC.BC.nat_le_trans(k1, Nat.sub(np, m), np)(hk1_le, BC.BC.sub_le(np, m)),
            Tuple{
              (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(T1B.T1B.book_inline(env, ds), t), Some{u2}, hs1) :
                {El.Eval.run(k1, T1B.T1B.book_inline(env, ds), _) == Some{v} : Maybe<Bk.Term>};
                hk1_steps),
              (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(T1B.T1B.book_inline(env, ds), t), Some{u2}, hs2) :
                {Nat.is_le(Nat.max(Pg.Term.size(t), Pg.Program.largest.next(_, nx => Pg.Program.largest.go(k1, T1B.T1B.book_inline(env, ds), nx))),
                  Pg.Program.largest.go(1n+np, ds, t)) == True{} : Bool};
                %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hstep_ds) :
                  {Nat.is_le(Nat.max(Pg.Term.size(t), Pg.Program.largest.go(k1, T1B.T1B.book_inline(env, ds), u2)),
                    Nat.max(Pg.Term.size(t), Pg.Program.largest.next(_, nx => Pg.Program.largest.go(np, ds, nx)))) == True{} : Bool};
                SpP.nat_max_mono_r(Pg.Term.size(t),
                  Pg.Program.largest.go(k1, T1B.T1B.book_inline(env, ds), u2),
                  Pg.Program.largest.go(np, ds, u), hlg_u2_u))}}})

def SpP.inl.after_skip(
  +bp: Nat, +np: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +u: Bk.Term, +u2: Bk.Term, +v: Bk.Term,
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hstep_ds: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>},
  hstep_opt: {El.Eval.step(T1B.T1B.book_inline(env, ds), t) == Some{u2} : Maybe<Bk.Term>},
  hm: {El.Eval.steps(m, ds, u) == Some{u2} : Maybe<Bk.Term>},
  sk: Sigma<{Nat.is_le(m, np) == True{} : Bool},
    _ => {El.Eval.steps(Nat.sub(np, m), ds, u2) == Some{v} : Maybe<Bk.Term>}>,
  ih: @+n2: Nat -> @+t2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, n2, t2, v)
) -> SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v):
  match sk:
    case Tuple{hm_le, hrem}:
      +h_sub_le_bp = BC.BC.nat_le_trans(Nat.sub(np, m), np, bp)(BC.BC.sub_le(np, m), hle)
      +hskip_lg = SpP.largest_skip(m, np, ds, u, u2)(hm_le, hm)
      SpP.inl.after_ih(np, m, ds, env, t, u, u2, v, hstep_ds, hstep_opt, hskip_lg,
        ih(Nat.sub(np, m), u2, henv, h_sub_le_bp, hval, hrem))

def SpP.inl.unpack(
  +bp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hstep_ds: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>},
  hnp: {El.Eval.steps(np, ds, u) == Some{v} : Maybe<Bk.Term>},
  sim: T1B.T1B.StepSim(ds, env, t, u),
  ih: @+n2: Nat -> @+t2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, n2, t2, v)
) -> SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v):
  match sim:
    case Tuple{+u2, Tuple{+m, Tuple{hstep_opt, hm}}}:
      BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.steps(m, ds, u), Some{u2}, hm,
        SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v))(
        hm1 => hm2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{}, hval,
            SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v))(
            hval1 => hval2 =>
              SpP.inl.after_skip(bp, np, m, ds, env, henv, t, u, u2, v, hle, hval2, hstep_ds, hstep_opt, hm2,
                BC.BC.steps_skip(m, np, ds, u, u2, v)(hval1, hnp, hm1), ih)))

def SpP.inl.step(
  +bp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +v: Bk.Term,
  st: Maybe<Bk.Term>, hst: {El.Eval.step(ds, t) == st : Maybe<Bk.Term>},
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hn: {El.Eval.run(np, ds, El.Eval.step(ds, t)) == Some{v} : Maybe<Bk.Term>},
  ih: @+n2: Nat -> @+t2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, n2, t2, v)
) -> SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v):
  match st:
    case None{}:
      Empty.absurd(
        SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v),
        (%BP.BP.run_none(np, ds, v,
          Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, None{}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), None{}, El.Eval.step(ds, t),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, hst)), hn)) : OPr.SP.is_none_1(_); Unit{}))
    case Some{+u}:
      T1B.T1B.dup_env_ok(ds, env, henv, SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v))(
        he1 => he2 =>
          BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst,
            SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v))(
            hst1 => hst2 =>
              BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst2,
                SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v))(
                hst2a => hst2b =>
                  SpP.inl.unpack(bp, np, ds, env, he2, t, u, v, hle, hval, hst2a,
                    Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, Some{u}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
                      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), Some{u}, El.Eval.step(ds, t),
                        Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst1)), hn),
                    T1B.T1B.step_ds_sim(ds, env, t, u, he1)(hst2b), ih))))

def SpP.book_inline_space.go(
  bound: Nat, n: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +v: Bk.Term
) ->
  {Nat.is_le(n, bound) == True{} : Bool} ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, n, t, v):
  match bound n:
    case 0n 0n:
      _ => _ => hn => Tuple{0n, Tuple{{==}, Tuple{hn, IncP.Fuel.nat_le_refl(Pg.Term.size(t))}}}
    case 0n 1n+np:
      hle => _ => _ =>
        Empty.absurd(SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, 1n+np, t, v), BP.BP.false_ne_true(hle))
    case 1n+_ 0n:
      _ => _ => hn => Tuple{0n, Tuple{{==}, Tuple{hn, IncP.Fuel.nat_le_refl(Pg.Term.size(t))}}}
    case 1n+(+bp) 1n+(+np):
      hle => hval => hn =>
        SpP.inl.step(bp, np, ds, env, henv, t, v, El.Eval.step(ds, t), {==}, hle, hval, hn,
          +n2 => +t2 => he => hle2 => hval2 => hn2 => SpP.book_inline_space.go(bp, n2, ds, env, he, t2, v)(hle2, hval2, hn2))

# THEOREM 2: Tier-1 (`T1B.book_inline`) preserves values in k <= n steps AND peak term size <= 1.00x!
def SpP.book_inline_space(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +n: Nat, +t: Bk.Term, +v: Bk.Term
) ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  SpP.SpaceGoal(T1B.T1B.book_inline(env, ds), ds, n, t, v):
  hval => hn =>
    SpP.book_inline_space.go(n, n, ds, env, henv, t, v)(IncP.Fuel.nat_le_refl(n), hval, hn)

# 4. Full 2-Tier Composition (`Opt.book_safe(fuel, T1B.book_inline(collect_env(ds), ds))`)
# ----------------------------------------------------------------------------------------

def SpP.tier1_compose.join(
  +ds: List<&2, Bk.Def>, +ds1: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>,
  +n: Nat, +k1: Nat, +t: Bk.Term, +v: Bk.Term,
  hk1_le: {Nat.is_le(k1, n) == True{} : Bool},
  hk1_lg: {Nat.is_le(Pg.Program.largest.go(k1, ds1, t), Pg.Program.largest.go(n, ds, t)) == True{} : Bool},
  sub2: SpP.SpaceGoal(ds2, ds1, k1, t, v)
) -> SpP.SpaceGoal(ds2, ds, n, t, v):
  match sub2:
    case Tuple{+k2, Tuple{hk2_le, Tuple{hk2_steps, hk2_lg}}}:
      Tuple{k2, Tuple{
        BC.BC.nat_le_trans(k2, k1, n)(hk2_le, hk1_le),
        Tuple{hk2_steps,
          BC.BC.nat_le_trans(
            Pg.Program.largest.go(k2, ds2, t),
            Pg.Program.largest.go(k1, ds1, t),
            Pg.Program.largest.go(n, ds, t))(hk2_lg, hk1_lg)}}}

def SpP.tier1_compose(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +v: Bk.Term,
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  sub1: SpP.SpaceGoal(T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds), ds, n, t, v)
) -> SpP.SpaceGoal(Opt.Opt.book_safe(fuel, T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds)), ds, n, t, v):
  match sub1:
    case Tuple{+k1, Tuple{hk1_le, Tuple{hk1_steps, hk1_lg}}}:
      +env = T1B.T1B.collect_env(ds)
      +ds1 = T1B.T1B.book_inline(env, ds)
      +hval1 = T1B.T1B.vals_ds_to_inl(ds, env, T1B.T1B.env_ok_collect(ds), v, False{}, hval)
      SpP.tier1_compose.join(ds, ds1, Opt.Opt.book_safe(fuel, ds1), n, k1, t, v, hk1_le, hk1_lg,
        SpP.book_safe_space(ds1, fuel, k1, t, v)(hval1, hk1_steps))

# THEOREM 3: Full 2-tier supercompiler (`book_tier1`) preserves values, step count (k <= n),
# AND peak term size (`Program.largest.go <= 1.00x`) for EVERY book ds!
def SpP.book_tier1_space(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +v: Bk.Term
) ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  SpP.SpaceGoal(Opt.Opt.book_safe(fuel, T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds)), ds, n, t, v):
  hval => hn =>
    BP.BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{}, hval,
      SpP.SpaceGoal(Opt.Opt.book_safe(fuel, T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds)), ds, n, t, v))(
      hv1 => hv2 =>
        SpP.tier1_compose(ds, fuel, n, t, v, hv1,
          SpP.book_inline_space(ds, T1B.T1B.collect_env(ds), T1B.T1B.env_ok_collect(ds), n, t, v)(hv2, hn)))
