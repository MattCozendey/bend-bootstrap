import Base
import ../../../../../../Shared/ctrl.bend as Ct
import ../../../../../../Shared/shared.bend as Sd
import ../../../../../../Shared/vec.bend as Vc

# SIMD
# ====
#
# The vector instructions of WebAssembly 3.0, relaxed SIMD included, as
# functions on bits (spec 4.3.5, Vector Operations; 4.3.6, Relaxed
# Operations; 4.6, Vector Instructions). A v128 is a Word(128n), its lowest
# bit first. A shape of c lanes of k bits reads it as c words of k bits,
# lane 0 the lowest (spec 4.3.1, lanes_), which matches the little-endian
# bytes of memory: lane 0 holds the first bytes.
#
# A def takes each operator on one lane (Int's, Float's) as a template, and
# the widths in that operator's type as templates; it takes the number of
# lanes as a Nat. A float operator's result can be a NaN that the engine
# picks, so a def that maps one gives the lanes (Lanes), and the executor
# picks each lane's bits and joins them with V128.from_lanes. A relaxed
# operator takes a choice r, the spec's parameter R: a Bool picks the
# first of the two results the spec lists (False) or the second (True).
#
# The memory side of the loads and stores is the executor's: load_splat is
# splat, load_zero is Word.resize to 128 bits, load_lane is replace_lane and
# store_lane is extract_lane, on the bits read or to write. v128.not, and,
# or and xor are Base's Word.not, and, or and xor at 128 bits; v128.andnot
# and bitselect are Int's andnot and bitselect at 128 bits.

# Vc.Vec of a v128
# ---------------

# lanes_ of the shape of c lanes of k bits (spec 4.3.1)
def V128.to_lanes(+c: Nat, +k: Nat, +w: Word(Nat.mul(c, k))) -> Vc.Vec(c, Word(k)):
  match c:
    case 0n:
      Vc.Vec.nil{}
    case 1n+p:
      Vc.Vec.con{Sd.Word.low(k, Nat.mul(p, k), w), V128.to_lanes(p, k, Sd.Word.high(k, Nat.mul(p, k), w))}

# lanes_^-1 (spec 4.3.1)
def V128.from_lanes(+c: Nat, +k: Nat, ls: Vc.Vec(c, Word(k))) -> Word(Nat.mul(c, k)):
  match c:
    case 0n:
      WNil{}
    case 1n+p:
      match ls:
        case Vc.Vec.con{h, t}:
          Sd.Word.cat(k, Nat.mul(p, k), h, V128.from_lanes(p, k, t))

# lanes_^-1 of ls, then c lanes 0 (spec 4.3.5, vcvtop with zero)
def V128.from_lanes_zero(+c: Nat, +k: Nat, ls: Vc.Vec(c, Word(k))) -> Word(Nat.mul(Nat.add(c, c), k)):
  V128.from_lanes(Nat.add(c, c), k, Vc.Vec.append(Word(k), c, c, ls, Vc.Vec.fill(Word(k), c, Word.zero(k))))

# the low c of 2c lanes of k bits, or the high c when high (spec 4.3.5,
# vcvtop with half: lanes_[half(half, 0, c) : c])
def V128.half(+c: Nat, +k: Nat, high: Bool, v: Word(Nat.mul(Nat.add(c, c), k))) -> Vc.Vec(c, Word(k)):
  +ls = V128.to_lanes(Nat.add(c, c), k, v)
  Ct.Pick.lazy(Vc.Vec(c, Word(k)), high, _ => Vc.Vec.high(Word(k), c, c, ls), _ => Vc.Vec.low(Word(k), c, c, ls))

def V128.extend.lanes(~n: Nat, ~d: Nat, +c: Nat, s: Bool, ls: Vc.Vec(c, Word(n))) -> Vc.Vec(c, Word(Nat.add(n, d))):
  Vc.Vec.zip(~Bool, ~Word(n), ~Word(Nat.add(n, d)), ~(s => w => Sd.Word.extend(n, d, s, w)), c,
    Vc.Vec.fill(Bool, c, s), ls)

# Lanewise
# --------
#
# Most vector instructions apply an operator to each lane (spec 4.6, Vector
# Instructions).

# f of each lane: fvunop, and vcvtop's lanes (spec 4.3.5): convert,
# trunc_sat, and (after V128.half) convert low, promote low and extend
def V128.map(~k: Nat, ~B: Data, ~f: Word(k) -> B, +c: Nat, v: Word(Nat.mul(c, k))) -> Vc.Vec(c, B):
  Vc.Vec.map(~Word(k), ~B, ~f, c, V128.to_lanes(c, k, v))

# f of each two lanes: fvbinop (spec 4.3.5)
def V128.zip(
  ~k: Nat, ~B: Data, ~f: Word(k) -> Word(k) -> B, +c: Nat, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Vc.Vec(c, B):
  Vc.Vec.zip(~Word(k), ~Word(k), ~B, ~f, c, V128.to_lanes(c, k, a), V128.to_lanes(c, k, b))

# f of each three lanes: fvternop (spec 4.3.5)
def V128.zip3(
  ~k: Nat, ~B: Data, ~f: Word(k) -> Word(k) -> Word(k) -> B, +c: Nat, a: Word(Nat.mul(c, k)),
  b: Word(Nat.mul(c, k)), d: Word(Nat.mul(c, k))
) -> Vc.Vec(c, B):
  Vc.Vec.zip3(~Word(k), ~Word(k), ~Word(k), ~B, ~f, c, V128.to_lanes(c, k, a), V128.to_lanes(c, k, b),
    V128.to_lanes(c, k, d))

# ivunop (spec 4.3.5)
def V128.ivunop(~k: Nat, ~f: Word(k) -> Word(k), +c: Nat, v: Word(Nat.mul(c, k))) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, V128.map(~k, ~Word(k), ~f, c, v))

# ivbinop (spec 4.3.5)
def V128.ivbinop(
  ~k: Nat, ~f: Word(k) -> Word(k) -> Word(k), +c: Nat, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, V128.zip(~k, ~Word(k), ~f, c, a, b))

# ivrelop, fvrelop (spec 4.3.5): each lane all ones where f holds, else 0
def V128.relop(
  ~k: Nat, ~f: Word(k) -> Word(k) -> Bool, +c: Nat, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, V128.zip(~k, ~Word(k), ~(x => y => Sd.Word.fill(k, f(x, y))), c, a, b))

# ivshiftop (spec 4.3.5): f of each lane and the count n, given to f as k
# bits (n's low bits, or n with zeros above): for k = 8, 16, 32 or 64 they
# keep n mod k, all that ishl and ishr read
def V128.shiftop(
  ~k: Nat, ~f: Word(k) -> Word(k) -> Word(k), +c: Nat, v: Word(Nat.mul(c, k)), n: Word(32n)
) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, Vc.Vec.zip(~Word(k), ~Word(k), ~Word(k), ~f, c, V128.to_lanes(c, k, v),
    Vc.Vec.fill(Word(k), c, Sd.Word.resize(32n, k, n))))

# Vc.Vec and bits
# --------------

# splat (spec 4.6): c lanes of x packed to k bits (lpacknum_: x's low bits)
def V128.splat(+c: Nat, +k: Nat, j: Nat, x: Word(j)) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, Vc.Vec.fill(Word(k), c, Sd.Word.resize(j, k, x)))

# extract_lane i (spec 4.6): lane i; 0 past the last lane, which validation
# rules out
def V128.extract_lane(+c: Nat, +k: Nat, v: Word(Nat.mul(c, k)), i: Nat) -> Word(k):
  Vc.Vec.get(Word(k), c, V128.to_lanes(c, k, v), i, Word.zero(k))

# extract_lane_sx i of a packed shape (spec 4.6): lane i, extended to n + d
# bits, signed when s
def V128.extract_lane_sx(+c: Nat, +n: Nat, d: Nat, s: Bool, v: Word(Nat.mul(c, n)), i: Nat) -> Word(Nat.add(n, d)):
  Sd.Word.extend(n, d, s, V128.extract_lane(c, n, v, i))

# replace_lane i (spec 4.6): v with lane i x packed to k bits (lpacknum_)
def V128.replace_lane(+c: Nat, +k: Nat, j: Nat, v: Word(Nat.mul(c, k)), i: Nat, x: Word(j)) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, Vc.Vec.set(Word(k), c, V128.to_lanes(c, k, v), i, Sd.Word.resize(j, k, x)))

# any_true (spec 4.6, vvtestop: inez_N): some bit is 1
def V128.any_true(+n: Nat, v: Word(n)) -> Bool:
  Bool.not(Sd.Word.is_zero(n, v))

# all_true (spec 4.6, vtestop): no lane is 0
def V128.all_true(~k: Nat, +c: Nat, v: Word(Nat.mul(c, k))) -> Bool:
  Vc.Vec.all(~Word(k), ~(w => V128.any_true(k, w)), c, V128.to_lanes(c, k, v))

# ivbitmask (spec 4.3.5): bit i is 1 when lane i is below 0 (signed), for
# c <= 32 lanes
def V128.bitmask(~k: Nat, +c: Nat, v: Word(Nat.mul(c, k))) -> Word(32n):
  Sd.Word.resize(c, 32n, Vc.Vec.to_word(c, V128.map(~k, ~Bool, ~(w => Sd.Word.msb(k, w)), c, v)))

# ivswizzle (spec 4.3.5): lane i is lane j of a, j lane i of b; 0 for j >= 16
def V128.swizzle(a: Word(128n), b: Word(128n)) -> Word(128n):
  V128.from_lanes(16n, 8n, Vc.Vec.zip(~Vc.Vec(16n, Word(8n)), ~Word(8n), ~Word(8n),
    ~(xs => j => Vc.Vec.get(Word(8n), 16n, xs, Word.to_nat(8n, j), Word.zero(8n))), 16n,
    Vc.Vec.fill(Vc.Vec(16n, Word(8n)), 16n, V128.to_lanes(16n, 8n, a)), V128.to_lanes(16n, 8n, b)))

# ivshuffle (spec 4.3.5): lane i is lane j of the 32 lanes of a then b, j
# item i of js (validation makes them 16, each below 32)
def V128.shuffle(js: List<&2, Nat>, a: Word(128n), b: Word(128n)) -> Word(128n):
  V128.from_lanes(16n, 8n, Vc.Vec.zip(~Vc.Vec(32n, Word(8n)), ~Nat, ~Word(8n),
    ~(xs => j => Vc.Vec.get(Word(8n), 32n, xs, j, Word.zero(8n))), 16n,
    Vc.Vec.fill(Vc.Vec(32n, Word(8n)), 16n,
      Vc.Vec.append(Word(8n), 16n, 16n, V128.to_lanes(16n, 8n, a), V128.to_lanes(16n, 8n, b))),
    Vc.Vec.from_list(Nat, 16n, js, 0n)))

def V128.narrow.lanes(
  ~n: Nat, ~d: Nat, ~f: Bool -> Word(Nat.add(n, d)) -> Word(n), +c: Nat, s: Bool, v: Word(Nat.mul(c, Nat.add(n, d)))
) -> Vc.Vec(c, Word(n)):
  Vc.Vec.zip(~Bool, ~Word(Nat.add(n, d)), ~Word(n), ~f, c, Vc.Vec.fill(Bool, c, s), V128.to_lanes(c, Nat.add(n, d), v))

# vnarrowop (spec 4.3.5): the c lanes of a, then of b, each narrowed from
# n + d to n bits by f (narrow^sx, signed when s)
def V128.narrow(
  ~n: Nat, ~d: Nat, ~f: Bool -> Word(Nat.add(n, d)) -> Word(n), +c: Nat, +s: Bool,
  a: Word(Nat.mul(c, Nat.add(n, d))), b: Word(Nat.mul(c, Nat.add(n, d)))
) -> Word(Nat.mul(Nat.add(c, c), n)):
  V128.from_lanes(Nat.add(c, c), n, Vc.Vec.append(Word(n), c, c, V128.narrow.lanes(~n, ~d, ~f, c, s, a),
    V128.narrow.lanes(~n, ~d, ~f, c, s, b)))

# vcvtop extend half sx (spec 4.3.5): the low (or high) c of 2c lanes of n
# bits, each extended by d bits
def V128.extend(
  ~n: Nat, ~d: Nat, +c: Nat, high: Bool, s: Bool, v: Word(Nat.mul(Nat.add(c, c), n))
) -> Word(Nat.mul(c, Nat.add(n, d))):
  V128.from_lanes(c, Nat.add(n, d), V128.extend.lanes(~n, ~d, c, s, V128.half(c, n, high, v)))

# vload of the shape c lanes of n bits, sx (spec 4.6, Memory Instructions):
# the c lanes of w, the c * n bits read, each extended by d bits
def V128.load_extend(~n: Nat, ~d: Nat, +c: Nat, s: Bool, w: Word(Nat.mul(c, n))) -> Word(Nat.mul(c, Nat.add(n, d))):
  V128.from_lanes(c, Nat.add(n, d), V128.extend.lanes(~n, ~d, c, s, V128.to_lanes(c, n, w)))

# vextbinop extmul half sx (spec 4.3.5): ivmul, with mul imul, of the low
# (or high) c of 2c lanes of a and b, each extended by d bits
def V128.extmul(
  ~n: Nat, ~d: Nat, ~mul: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)), +c: Nat,
  +high: Bool, +s: Bool, a: Word(Nat.mul(Nat.add(c, c), n)), b: Word(Nat.mul(Nat.add(c, c), n))
) -> Word(Nat.mul(c, Nat.add(n, d))):
  V128.from_lanes(c, Nat.add(n, d), Vc.Vec.zip(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)),
    ~mul, c, V128.extend.lanes(~n, ~d, c, s, V128.half(c, n, high, a)),
    V128.extend.lanes(~n, ~d, c, s, V128.half(c, n, high, b))))

# vextunop extadd_pairwise sx (spec 4.3.5): ivadd_pairwise, with add iadd,
# of the 2c lanes of v, each extended by d bits
def V128.extadd_pairwise(
  ~n: Nat, ~d: Nat, ~add: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)), +c: Nat, s: Bool,
  v: Word(Nat.mul(Nat.double(c), n))
) -> Word(Nat.mul(c, Nat.add(n, d))):
  V128.from_lanes(c, Nat.add(n, d), Vc.Vec.pairs(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~add, c,
    V128.extend.lanes(~n, ~d, Nat.double(c), s, V128.to_lanes(Nat.double(c), n, v))))

# the products, by mul (imul), of the lanes of a and b, each extended by d
# bits, a's signed and b's signed when s (spec 4.3.5, ivdot)
def V128.dot.products(
  ~n: Nat, ~d: Nat, ~mul: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)), +c: Nat, s: Bool,
  a: Word(Nat.mul(c, n)), b: Word(Nat.mul(c, n))
) -> Vc.Vec(c, Word(Nat.add(n, d))):
  Vc.Vec.zip(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~mul, c,
    V128.extend.lanes(~n, ~d, c, True{}, V128.to_lanes(c, n, a)),
    V128.extend.lanes(~n, ~d, c, s, V128.to_lanes(c, n, b)))

# vextbinop dot_s (spec 4.3.5): ivdot, with mul imul and add iadd, of the 2c
# lanes of a and b, each extended by d bits (signed)
def V128.dot(
  ~n: Nat, ~d: Nat, ~mul: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)),
  ~add: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)), +c: Nat,
  a: Word(Nat.mul(Nat.double(c), n)), b: Word(Nat.mul(Nat.double(c), n))
) -> Word(Nat.mul(c, Nat.add(n, d))):
  V128.from_lanes(c, Nat.add(n, d), Vc.Vec.pairs(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~add, c,
    V128.dot.products(~n, ~d, ~mul, Nat.double(c), True{}, a, b)))

# Relaxed
# -------

# ivrelaxed_swizzle_lane (spec 4.3.6) of the 16 lanes xs: lane j when j < 16;
# 0 when j >= 128 (signed below 0); else, 0 (r False) or lane j mod 16
# (r True)
def V128.relaxed_swizzle.lane(+r: Bool, +xs: Vc.Vec(16n, Word(8n)), +j: Word(8n)) -> Word(8n):
  +i = Word.to_nat(8n, j)
  Ct.Pick.lazy(Word(8n), Nat.is_lt(i, 16n), _ => Vc.Vec.get(Word(8n), 16n, xs, i, Word.zero(8n)),
    _ => Ct.Pick.lazy(Word(8n), r && Bool.not(Sd.Word.msb(8n, j)),
      _ => Vc.Vec.get(Word(8n), 16n, xs, Nat.mod(i, 16n), Word.zero(8n)), _ => Word.zero(8n)))

# ivrelaxed_swizzle (spec 4.3.6): relaxed_swizzle.lane of the lanes of a
# and each lane of b
def V128.relaxed_swizzle(+r: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  V128.from_lanes(16n, 8n, Vc.Vec.zip3(~Bool, ~Vc.Vec(16n, Word(8n)), ~Word(8n), ~Word(8n),
    ~(r => xs => j => V128.relaxed_swizzle.lane(r, xs, j)), 16n, Vc.Vec.fill(Bool, 16n, r),
    Vc.Vec.fill(Vc.Vec(16n, Word(8n)), 16n, V128.to_lanes(16n, 8n, a)), V128.to_lanes(16n, 8n, b)))

def V128.relaxed_trunc.of(-n: Nat, t: Maybe<&2, Word(n)>, r: Maybe<&2, Word(n)>, sat: Unit -> Word(n)) -> Word(n):
  match t r:
    case Some{i} _:
      i
    case None{} None{}:
      sat(Unit{})
    case None{} Some{x}:
      x

def V128.relaxed_trunc.lane(
  ~m: Nat, ~n: Nat, ~trunc: Word(m) -> Maybe<&2, Word(n)>, ~trunc_sat: Word(m) -> Word(n), r: Maybe<&2, Word(n)>,
  +z: Word(m)
) -> Word(n):
  V128.relaxed_trunc.of(n, trunc(z), r, _ => trunc_sat(z))

# relaxed_trunc^sx_{m,n} (spec 4.3.6) of each lane, with trunc the exact
# truncation (None for a NaN or a value out of range) and trunc_sat: where
# trunc gives None, the lane's choice in rs gives trunc_sat's result (None)
# or x (Some{x}), as R, the spec's second result, is any value
def V128.relaxed_trunc(
  ~m: Nat, ~n: Nat, ~trunc: Word(m) -> Maybe<&2, Word(n)>, ~trunc_sat: Word(m) -> Word(n), +c: Nat,
  rs: Vc.Vec(c, Maybe<&2, Word(n)>), v: Word(Nat.mul(c, m))
) -> Vc.Vec(c, Word(n)):
  Vc.Vec.zip(~Maybe<&2, Word(n)>, ~Word(m), ~Word(n),
    ~(r => z => V128.relaxed_trunc.lane(~m, ~n, ~trunc, ~trunc_sat, r, z)),
    c, rs, V128.to_lanes(c, m, v))

# frelaxed_madd_N (spec 4.3.6) of each lane: fadd(fmul(z1, z2), z3), by
# mul_add, when r is False; fma(z1, z2, z3) when True
def V128.relaxed_madd(
  ~k: Nat, ~B: Data, ~mul_add: Word(k) -> Word(k) -> Word(k) -> B, ~fma: Word(k) -> Word(k) -> Word(k) -> B,
  +c: Nat, r: Bool, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k)), d: Word(Nat.mul(c, k))
) -> Vc.Vec(c, B):
  match r:
    case True{}: V128.zip3(~k, ~B, ~fma, c, a, b, d)
    case False{}: V128.zip3(~k, ~B, ~mul_add, c, a, b, d)

# frelaxed_nmadd_N (spec 4.3.6): relaxed_madd of -z1 (neg: fneg), z2 and z3
def V128.relaxed_nmadd(
  ~k: Nat, ~B: Data, ~neg: Word(k) -> Word(k), ~mul_add: Word(k) -> Word(k) -> Word(k) -> B,
  ~fma: Word(k) -> Word(k) -> Word(k) -> B, +c: Nat, r: Bool, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k)),
  d: Word(Nat.mul(c, k))
) -> Vc.Vec(c, B):
  V128.relaxed_madd(~k, ~B, ~mul_add, ~fma, c, r, V128.ivunop(~k, ~neg, c, a), b, d)

# The three alternatives to the ordinary minimum or maximum, indexed by R - 1.
def V128.relaxed_minmax.alt(-k: Nat, i: Nat, na: Bool, nb: Bool, a: Word(k), b: Word(k), z: Word(k)) -> Word(k):
  match i:
    case 0n: a
    case 1n: b
    case _: Bool.pick(Word(k), na, b, Bool.pick(Word(k), nb, a, z))

# frelaxed_min_N and frelaxed_max_N (spec 4.3.6), with op fmin or fmax, val
# a value's bits as a result, and z the zero of their last result (-0 for
# min, +0 for max): r picks R's result. The result NaN(n),
# whose sign the spec leaves out, is that NaN operand as it is
def V128.relaxed_minmax.lane(
  ~k: Nat, ~B: Data, ~is_nan: Word(k) -> Bool, ~op: Word(k) -> Word(k) -> B, ~val: Word(k) -> B, +z: Word(k),
  r: Nat, +a: Word(k), +b: Word(k)
) -> B:
  match r:
    case 0n:
      op(a, b)
    case 1n+i:
      +na = is_nan(a)
      +nb = is_nan(b)
      +zeros = Sd.Word.is_zero(k, Word.shl(k, a)) && Sd.Word.is_zero(k, Word.shl(k, b)) &&
        Bool.xor(Sd.Word.msb(k, a), Sd.Word.msb(k, b))
      Ct.Pick.lazy(B, na || nb || zeros,
        _ => val(V128.relaxed_minmax.alt(k, i, na, nb, a, b, z)), _ => op(a, b))

# relaxed_min (spec 4.3.6, frelaxed_min_N) of each lane, with min fmin; r as
# in relaxed_minmax.lane
def V128.relaxed_min(
  ~k: Nat, ~B: Data, ~is_nan: Word(k) -> Bool, ~min: Word(k) -> Word(k) -> B, ~val: Word(k) -> B, +c: Nat,
  r: Nat, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Vc.Vec(c, B):
  Vc.Vec.zip3(~Nat, ~Word(k), ~Word(k), ~B,
    ~(r => x => y => V128.relaxed_minmax.lane(~k, ~B, ~is_nan, ~min, ~val, Sd.Word.top(k), r, x, y)), c,
    Vc.Vec.fill(Nat, c, r), V128.to_lanes(c, k, a), V128.to_lanes(c, k, b))

# relaxed_max (spec 4.3.6, frelaxed_max_N) of each lane, with max fmax; r as
# in relaxed_minmax.lane
def V128.relaxed_max(
  ~k: Nat, ~B: Data, ~is_nan: Word(k) -> Bool, ~max: Word(k) -> Word(k) -> B, ~val: Word(k) -> B, +c: Nat,
  r: Nat, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Vc.Vec(c, B):
  Vc.Vec.zip3(~Nat, ~Word(k), ~Word(k), ~B,
    ~(r => x => y => V128.relaxed_minmax.lane(~k, ~B, ~is_nan, ~max, ~val, Word.zero(k), r, x, y)), c,
    Vc.Vec.fill(Nat, c, r), V128.to_lanes(c, k, a), V128.to_lanes(c, k, b))

def V128.relaxed_q15mulr_s.lane(
  ~k: Nat, ~f: Word(k) -> Word(k) -> Word(k), r: Bool, +x: Word(k), +y: Word(k)
) -> Word(k):
  +top = Sd.Word.top(k)
  Ct.Pick.lazy(Word(k), Ct.And.then(Cmp.is_eq(Word.cmp(k, x, top)), _ => Cmp.is_eq(Word.cmp(k, y, top))),
    _ => Bool.pick(Word(k), r, top, Word.not(k, top)), _ => f(x, y))

# irelaxed_q15mulr_s_N (spec 4.3.6) of each lane, with f iq15mulr_sat_s:
# for two lanes -2^(k-1), 2^(k-1) - 1 when r is False, -2^(k-1) when True
def V128.relaxed_q15mulr_s(
  ~k: Nat, ~f: Word(k) -> Word(k) -> Word(k), +c: Nat, r: Bool, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, Vc.Vec.zip3(~Bool, ~Word(k), ~Word(k), ~Word(k),
    ~(r => x => y => V128.relaxed_q15mulr_s.lane(~k, ~f, r, x, y)), c, Vc.Vec.fill(Bool, c, r), V128.to_lanes(c, k, a),
    V128.to_lanes(c, k, b)))

# the mask of irelaxed_laneselect_N (spec 4.3.6), which ibitselect takes,
# of each lane: m when r is False; each lane of m all its top bit when True
def V128.relaxed_laneselect.mask(~k: Nat, +c: Nat, r: Bool, m: Word(Nat.mul(c, k))) -> Word(Nat.mul(c, k)):
  match r:
    case True{}: V128.ivunop(~k, ~(w => Sd.Word.fill(k, Sd.Word.msb(k, w))), c, m)
    case False{}: m

# vextbinop relaxed_dot_s (spec 4.3.5, 4.3.6): ivrelaxed_dot of the 2c lanes
# of a and b, each extended by d bits, a's signed: when r is False, b's
# signed and ivdot (add: iadd); when True, b's unsigned and ivdot_sat
# (add_sat: iadd_sat_s)
def V128.relaxed_dot(
  ~n: Nat, ~d: Nat, ~mul: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)),
  ~add: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)),
  ~add_sat: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)), +c: Nat, +r: Bool,
  a: Word(Nat.mul(Nat.double(c), n)), b: Word(Nat.mul(Nat.double(c), n))
) -> Word(Nat.mul(c, Nat.add(n, d))):
  +js = V128.dot.products(~n, ~d, ~mul, Nat.double(c), Bool.not(r), a, b)
  V128.from_lanes(c, Nat.add(n, d), Ct.Pick.lazy(Vc.Vec(c, Word(Nat.add(n, d))), r,
    _ => Vc.Vec.pairs(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~add_sat, c, js),
    _ => Vc.Vec.pairs(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~add, c, js)))

# vextternop relaxed_dot_add_s (spec 4.3.5): i32x4.relaxed_dot_i8x16_i7x16_add_s,
# the relaxed_dot of a and b to 8 lanes of 16 bits (mul16, add16, add_sat16
# as there, r as there), then extadd_pairwise to 4 lanes of 32 bits, plus d
# (add32: iadd)
def V128.relaxed_dot_add(
  ~mul16: Word(16n) -> Word(16n) -> Word(16n), ~add16: Word(16n) -> Word(16n) -> Word(16n),
  ~add_sat16: Word(16n) -> Word(16n) -> Word(16n), ~add32: Word(32n) -> Word(32n) -> Word(32n), r: Bool,
  a: Word(128n), b: Word(128n), d: Word(128n)
) -> Word(128n):
  V128.ivbinop(~32n, ~add32, 4n, V128.extadd_pairwise(~16n, ~16n, ~add32, 4n, True{},
    V128.relaxed_dot(~8n, ~8n, ~mul16, ~add16, ~add_sat16, 8n, r, a, b)), d)
