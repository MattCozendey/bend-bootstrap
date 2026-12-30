import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../impl.bend as Ma

# Per-lane SPIR-V machine stack invariants
# ========================================
#
# Proves:
# 1. Lane 0 coincides identically with the single-lane control layout (base = 0, call_at = 32 + sp,
#    deep = 64 + d * two, Frames.qwords(1, two) = 64 + 16 * two, Frames.pages.lanes(1, n) = Frames.pages(n)).
# 2. Zero-gap packing: lane l ends at exact start of lane l + 1's saved regs.
# 3. Strict disjointness: saved < call_stack < frames within each lane, and lane l1 < lane l2 for l1 < l2.
# 4. In-bounds: every saved/call/frame address for l < lanes is strictly below Frames.qwords(lanes, two).
# 5. Active-lane gate: for lanes = 1, only lane 0 passes (l < 1 <-> l == 0).

def lane0.base(two: Nat) -> {Ma.Lane.base(0n, two) == 0n : Nat}:
  {==}

def lane0.call(two: Nat, sp: Nat) -> {Ma.Lane.call_at(0n, two, sp) == Nat.add(32n, sp) : Nat}:
  {==}

def lane0.frame(two: Nat, d: Nat) -> {Ma.Lane.deep(0n, two, d) == Nat.add(64n, Nat.mul(d, two)) : Nat}:
  {==}

def lane0.qwords(two: Nat) -> {Ma.Frames.qwords(1n, two) == Nat.add(64n, Nat.mul(16n, two)) : Nat}:
  %Equal.sym(Nat, Nat.add(Ma.Lane.stride(two), 0n), Ma.Lane.stride(two), K.add.zero(Ma.Lane.stride(two))) : {Nat.add(28n, _) == Nat.add(64n, Nat.mul(16n, two)) : Nat}
  {==}

def u32.mul1(+x: U32) -> {U32.mul(1, x) == x : U32}:
  match x:
    case U32{+w}:
      %Q.inc.to(32n, w) : {U32{Word.mul(32n, N.from(32n, 1n), _)} == U32{_} : U32}
      %Equal.sym(Word(32n), Word.mul(32n, N.from(32n, 1n), N.from(32n, N.to(32n, w))), N.from(32n, Nat.mul(1n, N.to(32n, w))), Su.mul(32n, 1n, N.to(32n, w), {==})) :
        {U32{_} == U32{N.from(32n, N.to(32n, w))} : U32}
      %Equal.sym(Nat, Nat.mul(1n, N.to(32n, w)), N.to(32n, w), K.add.zero(N.to(32n, w))) : {U32{N.from(32n, _)} == U32{N.from(32n, N.to(32n, w))} : U32}
      {==}

def u32.add27(+x: U32) -> {U32.add(27, U32.add(36, x)) == U32.add(63, x) : U32}:
  match x:
    case U32{+w}:
      +k = N.to(32n, w)
      %Q.inc.to(32n, w) : {U32.add(27, U32.add(36, U32{_})) == U32.add(63, U32{_}) : U32}
      %Equal.sym(U32, U32.add(U32{N.from(32n, 36n)}, U32{N.from(32n, k)}), U32{N.from(32n, Nat.add(36n, k))}, Gr.add.nat(36n, k)) :
        {U32.add(U32{N.from(32n, 27n)}, _) == U32.add(U32{N.from(32n, 63n)}, U32{N.from(32n, k)}) : U32}
      %Equal.sym(U32, U32.add(U32{N.from(32n, 27n)}, U32{N.from(32n, Nat.add(36n, k))}), U32{N.from(32n, Nat.add(27n, Nat.add(36n, k)))}, Gr.add.nat(27n, Nat.add(36n, k))) :
        {_ == U32.add(U32{N.from(32n, 63n)}, U32{N.from(32n, k)}) : U32}
      %Equal.sym(U32, U32.add(U32{N.from(32n, 63n)}, U32{N.from(32n, k)}), U32{N.from(32n, Nat.add(63n, k))}, Gr.add.nat(63n, k)) :
        {U32{N.from(32n, Nat.add(27n, Nat.add(36n, k)))} == _ : U32}
      %K.add.assoc(27n, 36n, k) : {U32{N.from(32n, _)} == U32{N.from(32n, Nat.add(63n, k))} : U32}
      {==}

def lane0.pages(+n: U32) -> {Ma.Frames.pages.lanes(1, n) == U32.inc(U32.shrn(U32.add(63, U32.mul(32, n)), 13n)) : U32}:
  %Equal.sym(U32, U32.mul(1, U32.add(36, U32.mul(32, n))), U32.add(36, U32.mul(32, n)), u32.mul1(U32.add(36, U32.mul(32, n)))) :
    {U32.inc(U32.shrn(U32.add(27, _), 13n)) == U32.inc(U32.shrn(U32.add(63, U32.mul(32, n)), 13n)) : U32}
  %Equal.sym(U32, U32.add(27, U32.add(36, U32.mul(32, n))), U32.add(63, U32.mul(32, n)), u32.add27(U32.mul(32, n))) :
    {U32.inc(U32.shrn(_, 13n)) == U32.inc(U32.shrn(U32.add(63, U32.mul(32, n)), 13n)) : U32}
  {==}

# Zero-gap packing: end of lane l equals start of lane l + 1
def lane.end.eq(+l: Nat, +two: Nat) -> {Nat.add(64n, Nat.add(Ma.Lane.base(l, two), Nat.mul(16n, two))) == Ma.Lane.saved_q(1n+l, two) : Nat}:
  +s = Ma.Lane.stride(two)
  +e1 = Equal.trans(Nat, Ma.Lane.saved_q(1n+l, two), Nat.add(28n, Nat.add(Nat.mul(1n, s), Nat.mul(l, s))), Nat.add(28n, Nat.add(s, Nat.mul(l, s))),
    Equal.cong(Nat, Nat, x => Nat.add(28n, x), Nat.mul(1n+l, s), Nat.add(Nat.mul(1n, s), Nat.mul(l, s)), Li.mul.add.l(1n, l, s)),
    Equal.cong(Nat, Nat, x => Nat.add(28n, Nat.add(x, Nat.mul(l, s))), Nat.mul(1n, s), s, K.add.zero(s)))
  +e2 : {Nat.add(64n, Nat.add(Nat.mul(l, s), Nat.mul(16n, two))) == Nat.add(28n, Nat.add(Nat.add(36n, Nat.mul(16n, two)), Nat.mul(l, s))) : Nat} =
    %K.add.comm(Nat.mul(16n, two), Nat.mul(l, s)) : {Nat.add(64n, _) == Nat.add(28n, Nat.add(Nat.add(36n, Nat.mul(16n, two)), Nat.mul(l, s))) : Nat}
    %Equal.sym(Nat, Nat.add(Nat.add(36n, Nat.mul(16n, two)), Nat.mul(l, s)), Nat.add(36n, Nat.add(Nat.mul(16n, two), Nat.mul(l, s))), K.add.assoc(36n, Nat.mul(16n, two), Nat.mul(l, s))) :
      {Nat.add(64n, Nat.add(Nat.mul(16n, two), Nat.mul(l, s))) == Nat.add(28n, _) : Nat}
    %K.add.assoc(28n, 36n, Nat.add(Nat.mul(16n, two), Nat.mul(l, s))) :
      {Nat.add(64n, Nat.add(Nat.mul(16n, two), Nat.mul(l, s))) == _ : Nat}
    {==}
  Equal.trans(Nat, Nat.add(64n, Nat.add(Ma.Lane.base(l, two), Nat.mul(16n, two))), Nat.add(28n, Nat.add(s, Nat.mul(l, s))), Ma.Lane.saved_q(1n+l, two),
    e2, Equal.sym(Nat, Ma.Lane.saved_q(1n+l, two), Nat.add(28n, Nat.add(s, Nat.mul(l, s))), e1))

# Within-lane disjointness: saved < call < frames
def lane.saved_lt_call(+l: Nat, +two: Nat, +k: Nat, +sp: Nat, hk: Li.Le(1n+k, 4n)) -> Li.Le(1n+Nat.add(Ma.Lane.saved_q(l, two), k), Ma.Lane.call_at(l, two, sp)):
  +b = Ma.Lane.base(l, two)
  Li.lin([b, k, sp], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{4n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}},
    Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (hk, {==}))

def lane.call_lt_frame(+l: Nat, +two: Nat, +sp: Nat, +d: Nat, hsp: Li.Le(1n+sp, 32n)) -> Li.Le(1n+Ma.Lane.call_at(l, two, sp), Ma.Lane.deep(l, two, d)):
  +b = Ma.Lane.base(l, two)
  Li.lin([b, sp, Nat.mul(d, two)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{32n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}},
    Li.Ex.add{Li.Ex.k{64n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (hsp, {==}))

# Frame element stays below lane l + 1's saved regs
def lane.frame_lt_next(+l: Nat, +two: Nat, +d: Nat, +off: Nat, hd: Li.Le(1n+d, 16n), hoff: Li.Le(1n+off, two)) ->
    Li.Le(1n+Nat.add(Ma.Lane.deep(l, two, d), off), Ma.Lane.saved_q(1n+l, two)):
  +b = Ma.Lane.base(l, two)
  +hstep : Li.D(Nat.add(Nat.mul(d, two), 1n+off), Nat.mul(1n+d, two)) =
    %K.add.comm(Nat.mul(d, two), two) : Li.D(Nat.add(Nat.mul(d, two), 1n+off), _)
    Li.d.add(Nat.mul(d, two), Nat.mul(d, two), 1n+off, two, Li.d.of(Nat.mul(d, two), Nat.mul(d, two), Li.eq.le(Nat.mul(d, two), Nat.mul(d, two), {==})), Li.d.of(1n+off, two, hoff))
  +hinner = Li.le.of(Nat.add(Nat.mul(d, two), 1n+off), Nat.mul(16n, two),
    Li.d.trans(Nat.add(Nat.mul(d, two), 1n+off), Nat.mul(1n+d, two), Nat.mul(16n, two), hstep, Li.d.mul(1n+d, 16n, two, Li.d.of(1n+d, 16n, hd))))
  %lane.end.eq(l, two) : Li.Le(1n+Nat.add(Ma.Lane.deep(l, two, d), off), _)
  Li.lin([b, Nat.mul(d, two), off, Nat.mul(16n, two)],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{64n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}},
    Li.Ex.add{Li.Ex.k{64n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, {==}, (hinner, {==}))

# Monotonicity of lane start and cross-lane disjointness (l1 < l2)
def lane.saved.mono(+l1: Nat, +l2: Nat, +two: Nat, hl: Li.Le(l1, l2)) -> Li.Le(Ma.Lane.saved_q(l1, two), Ma.Lane.saved_q(l2, two)):
  Li.le.of(Ma.Lane.saved_q(l1, two), Ma.Lane.saved_q(l2, two),
    Li.d.add(28n, 28n, Ma.Lane.base(l1, two), Ma.Lane.base(l2, two),
      Li.d.of(28n, 28n, Li.eq.le(28n, 28n, {==})),
      Li.d.mul(l1, l2, Ma.Lane.stride(two), Li.d.of(l1, l2, hl))))

def lanes.disjoint(+l1: Nat, +l2: Nat, +two: Nat, +d: Nat, +off: Nat, hl: Li.Le(1n+l1, l2), hd: Li.Le(1n+d, 16n), hoff: Li.Le(1n+off, two)) ->
    Li.Le(1n+Nat.add(Ma.Lane.deep(l1, two, d), off), Ma.Lane.saved_q(l2, two)):
  K.le.trans(1n+Nat.add(Ma.Lane.deep(l1, two, d), off), Ma.Lane.saved_q(1n+l1, two), Ma.Lane.saved_q(l2, two),
    lane.frame_lt_next(l1, two, d, off, hd, hoff), lane.saved.mono(1n+l1, l2, two, hl))

# In-bounds: any frame address of lane l < lanes fits strictly below Frames.qwords(lanes, two)
def lanes.bounds.frame(+l: Nat, +lanes: Nat, +two: Nat, +d: Nat, +off: Nat, hl: Li.Le(1n+l, lanes), hd: Li.Le(1n+d, 16n), hoff: Li.Le(1n+off, two)) ->
    Li.Le(1n+Nat.add(Ma.Lane.deep(l, two, d), off), Ma.Frames.qwords(lanes, two)):
  lanes.disjoint(l, lanes, two, d, off, hl, hd, hoff)

# In-bounds: any call-stack entry of lane l < lanes fits strictly below Frames.qwords(lanes, two)
def lanes.bounds.call(+l: Nat, +lanes: Nat, +two: Nat, +sp: Nat, hl: Li.Le(1n+l, lanes), hsp: Li.Le(1n+sp, 32n)) ->
    Li.Le(1n+Ma.Lane.call_at(l, two, sp), Ma.Frames.qwords(lanes, two)):
  +h1 : Li.Le(1n+Ma.Lane.call_at(l, two, sp), Ma.Lane.saved_q(1n+l, two)) =
    %lane.end.eq(l, two) : Li.Le(1n+Ma.Lane.call_at(l, two, sp), _)
    Li.lin([Ma.Lane.base(l, two), sp, Nat.mul(16n, two)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{32n}}],
      Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}},
      Li.Ex.add{Li.Ex.k{64n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (hsp, {==}))
  K.le.trans(1n+Ma.Lane.call_at(l, two, sp), Ma.Lane.saved_q(1n+l, two), Ma.Frames.qwords(lanes, two),
    h1, lane.saved.mono(1n+l, lanes, two, hl))

# Active-lane gate at lanes = 1: l < 1 iff l == 0
def lanes.gate(l: Nat) -> {Nat.is_lt(l, 1n) == Nat.is_eq(l, 0n) : Bool}:
  match l:
    case 0n: {==}
    case 1n+p:
      match p:
        case 0n: {==}
        case 1n+_: {==}
