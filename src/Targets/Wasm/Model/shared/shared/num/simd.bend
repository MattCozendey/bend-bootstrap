import Base
import ../../../../../../Shared/shared.bend as Sd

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

# Lanes
# -----

# c values of A, lane 0 first: the lanes of a vector (spec 4.3.1, lanes_)
type Lanes.Nil is Data:
  Lanes.nil{}

type Lanes.Con<-p: Nat, -A: Data> is Data:
  Lanes.con{head: A, tail: Lanes(p, A)}

def Lanes(c: Nat, -A: Data) -> Data:
  match c:
    case 0n:
      Lanes.Nil
    case 1n+p:
      Lanes.Con<p, A>

# c lanes of x
def Lanes.fill(-A: Data, c: Nat, +x: A) -> Lanes(c, A):
  match c:
    case 0n:
      Lanes.nil{}
    case 1n+p:
      Lanes.con{x, Lanes.fill(A, p, x)}

def Lanes.map(~A: Data, ~B: Data, ~f: A -> B, c: Nat, xs: Lanes(c, A)) -> Lanes(c, B):
  match c:
    case 0n:
      Lanes.nil{}
    case 1n+p:
      match xs:
        case Lanes.con{x, t}:
          Lanes.con{f(x), Lanes.map(~A, ~B, ~f, p, t)}

def Lanes.zip(
  ~A: Data, ~B: Data, ~C: Data, ~f: A -> B -> C, c: Nat, xs: Lanes(c, A), ys: Lanes(c, B)
) -> Lanes(c, C):
  match c:
    case 0n:
      Lanes.nil{}
    case 1n+p:
      match xs ys:
        case Lanes.con{x, xt} Lanes.con{y, yt}:
          Lanes.con{f(x, y), Lanes.zip(~A, ~B, ~C, ~f, p, xt, yt)}

def Lanes.zip3(
  ~A: Data, ~B: Data, ~C: Data, ~D: Data, ~f: A -> B -> C -> D, c: Nat, xs: Lanes(c, A),
  ys: Lanes(c, B), zs: Lanes(c, C)
) -> Lanes(c, D):
  match c:
    case 0n:
      Lanes.nil{}
    case 1n+p:
      match xs ys zs:
        case Lanes.con{x, xt} Lanes.con{y, yt} Lanes.con{z, zt}:
          Lanes.con{f(x, y, z), Lanes.zip3(~A, ~B, ~C, ~D, ~f, p, xt, yt, zt)}

# f of each pair of lanes, in order: (x0 x1)(x2 x3)... (spec 4.3.5,
# ivadd_pairwise)
def Lanes.pairs(~A: Data, ~B: Data, ~f: A -> A -> B, c: Nat, xs: Lanes(Nat.double(c), A)) -> Lanes(c, B):
  match c:
    case 0n:
      Lanes.nil{}
    case 1n+p:
      match xs:
        case Lanes.con{x, Lanes.con{y, t}}:
          Lanes.con{f(x, y), Lanes.pairs(~A, ~B, ~f, p, t)}

def Lanes.all(~A: Data, ~f: A -> Bool, c: Nat, xs: Lanes(c, A)) -> Bool:
  match c:
    case 0n:
      True{}
    case 1n+p:
      match xs:
        case Lanes.con{x, t}:
          f(x) && Lanes.all(~A, ~f, p, t)

# lane i; d past the last lane
def Lanes.get(-A: Data, c: Nat, xs: Lanes(c, A), i: Nat, d: A) -> A:
  match c:
    case 0n:
      d
    case 1n+p:
      match xs i:
        case Lanes.con{x, _} 0n:
          x
        case Lanes.con{_, t} 1n+j:
          Lanes.get(A, p, t, j, d)

# xs with lane i x; xs past the last lane
def Lanes.set(-A: Data, c: Nat, xs: Lanes(c, A), i: Nat, x: A) -> Lanes(c, A):
  match c:
    case 0n:
      xs
    case 1n+p:
      match xs i:
        case Lanes.con{_, t} 0n:
          Lanes.con{x, t}
        case Lanes.con{h, t} 1n+j:
          Lanes.con{h, Lanes.set(A, p, t, j, x)}

def Lanes.append(-A: Data, c: Nat, d: Nat, xs: Lanes(c, A), ys: Lanes(d, A)) -> Lanes(Nat.add(c, d), A):
  match c:
    case 0n:
      ys
    case 1n+p:
      match xs:
        case Lanes.con{x, t}:
          Lanes.con{x, Lanes.append(A, p, d, t, ys)}

# the first c lanes
def Lanes.low(-A: Data, c: Nat, d: Nat, xs: Lanes(Nat.add(c, d), A)) -> Lanes(c, A):
  match c:
    case 0n:
      Lanes.nil{}
    case 1n+p:
      match xs:
        case Lanes.con{x, t}:
          Lanes.con{x, Lanes.low(A, p, d, t)}

# the lanes after the first c
def Lanes.high(-A: Data, c: Nat, d: Nat, xs: Lanes(Nat.add(c, d), A)) -> Lanes(d, A):
  match c:
    case 0n:
      xs
    case 1n+p:
      match xs:
        case Lanes.con{_, t}:
          Lanes.high(A, p, d, t)

# the first c items of xs, then d when xs runs out
def Lanes.from_list(-A: Data, c: Nat, xs: List<&2, A>, +d: A) -> Lanes(c, A):
  match c:
    case 0n:
      Lanes.nil{}
    case 1n+p:
      match xs:
        case Nil{}:
          Lanes.con{d, Lanes.from_list(A, p, Nil{}, d)}
        case Con{x, t}:
          Lanes.con{x, Lanes.from_list(A, p, t, d)}

# the bits of c lanes, lane 0 lowest
def Lanes.to_word(c: Nat, bs: Lanes(c, Bool)) -> Word(c):
  match c:
    case 0n:
      WNil{}
    case 1n+p:
      match bs:
        case Lanes.con{b, t}:
          WCon{b, Lanes.to_word(p, t)}

# Lanes of a v128
# ---------------

# lanes_ of the shape of c lanes of k bits (spec 4.3.1)
def V128.to_lanes(+c: Nat, +k: Nat, +w: Word(Nat.mul(c, k))) -> Lanes(c, Word(k)):
  match c:
    case 0n:
      Lanes.nil{}
    case 1n+p:
      Lanes.con{Sd.Word.low(k, Nat.mul(p, k), w), V128.to_lanes(p, k, Sd.Word.high(k, Nat.mul(p, k), w))}

# lanes_^-1 (spec 4.3.1)
def V128.from_lanes(+c: Nat, +k: Nat, ls: Lanes(c, Word(k))) -> Word(Nat.mul(c, k)):
  match c:
    case 0n:
      WNil{}
    case 1n+p:
      match ls:
        case Lanes.con{h, t}:
          Sd.Word.cat(k, Nat.mul(p, k), h, V128.from_lanes(p, k, t))

# lanes_^-1 of ls, then c lanes 0 (spec 4.3.5, vcvtop with zero)
def V128.from_lanes_zero(+c: Nat, +k: Nat, ls: Lanes(c, Word(k))) -> Word(Nat.mul(Nat.add(c, c), k)):
  V128.from_lanes(Nat.add(c, c), k, Lanes.append(Word(k), c, c, ls, Lanes.fill(Word(k), c, Word.zero(k))))

# the low c of 2c lanes of k bits, or the high c when high (spec 4.3.5,
# vcvtop with half: lanes_[half(half, 0, c) : c])
def V128.half(+c: Nat, +k: Nat, high: Bool, v: Word(Nat.mul(Nat.add(c, c), k))) -> Lanes(c, Word(k)):
  +ls = V128.to_lanes(Nat.add(c, c), k, v)
  Bool.pick(Lanes(c, Word(k)), high, Lanes.high(Word(k), c, c, ls), Lanes.low(Word(k), c, c, ls))

def V128.extend.lanes(~n: Nat, ~d: Nat, +c: Nat, s: Bool, ls: Lanes(c, Word(n))) -> Lanes(c, Word(Nat.add(n, d))):
  Lanes.zip(~Bool, ~Word(n), ~Word(Nat.add(n, d)), ~(s => w => Sd.Word.extend(n, d, s, w)), c,
    Lanes.fill(Bool, c, s), ls)

# Lanewise
# --------
#
# Most vector instructions apply an operator to each lane (spec 4.6, Vector
# Instructions).

# f of each lane: fvunop, and vcvtop's lanes (spec 4.3.5): convert,
# trunc_sat, and (after V128.half) convert low, promote low and extend
def V128.map(~k: Nat, ~B: Data, ~f: Word(k) -> B, +c: Nat, v: Word(Nat.mul(c, k))) -> Lanes(c, B):
  Lanes.map(~Word(k), ~B, ~f, c, V128.to_lanes(c, k, v))

# f of each two lanes: fvbinop (spec 4.3.5)
def V128.zip(
  ~k: Nat, ~B: Data, ~f: Word(k) -> Word(k) -> B, +c: Nat, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Lanes(c, B):
  Lanes.zip(~Word(k), ~Word(k), ~B, ~f, c, V128.to_lanes(c, k, a), V128.to_lanes(c, k, b))

# f of each three lanes: fvternop (spec 4.3.5)
def V128.zip3(
  ~k: Nat, ~B: Data, ~f: Word(k) -> Word(k) -> Word(k) -> B, +c: Nat, a: Word(Nat.mul(c, k)),
  b: Word(Nat.mul(c, k)), d: Word(Nat.mul(c, k))
) -> Lanes(c, B):
  Lanes.zip3(~Word(k), ~Word(k), ~Word(k), ~B, ~f, c, V128.to_lanes(c, k, a), V128.to_lanes(c, k, b),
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
  V128.from_lanes(c, k, Lanes.zip(~Word(k), ~Word(k), ~Word(k), ~f, c, V128.to_lanes(c, k, v),
    Lanes.fill(Word(k), c, Sd.Word.resize(32n, k, n))))

# Lanes and bits
# --------------

# splat (spec 4.6): c lanes of x packed to k bits (lpacknum_: x's low bits)
def V128.splat(+c: Nat, +k: Nat, j: Nat, x: Word(j)) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, Lanes.fill(Word(k), c, Sd.Word.resize(j, k, x)))

# extract_lane i (spec 4.6): lane i; 0 past the last lane, which validation
# rules out
def V128.extract_lane(+c: Nat, +k: Nat, v: Word(Nat.mul(c, k)), i: Nat) -> Word(k):
  Lanes.get(Word(k), c, V128.to_lanes(c, k, v), i, Word.zero(k))

# extract_lane_sx i of a packed shape (spec 4.6): lane i, extended to n + d
# bits, signed when s
def V128.extract_lane_sx(+c: Nat, +n: Nat, d: Nat, s: Bool, v: Word(Nat.mul(c, n)), i: Nat) -> Word(Nat.add(n, d)):
  Sd.Word.extend(n, d, s, V128.extract_lane(c, n, v, i))

# replace_lane i (spec 4.6): v with lane i x packed to k bits (lpacknum_)
def V128.replace_lane(+c: Nat, +k: Nat, j: Nat, v: Word(Nat.mul(c, k)), i: Nat, x: Word(j)) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, Lanes.set(Word(k), c, V128.to_lanes(c, k, v), i, Sd.Word.resize(j, k, x)))

# any_true (spec 4.6, vvtestop: inez_N): some bit is 1
def V128.any_true(+n: Nat, v: Word(n)) -> Bool:
  Bool.not(Sd.Word.is_zero(n, v))

# all_true (spec 4.6, vtestop): no lane is 0
def V128.all_true(~k: Nat, +c: Nat, v: Word(Nat.mul(c, k))) -> Bool:
  Lanes.all(~Word(k), ~(w => V128.any_true(k, w)), c, V128.to_lanes(c, k, v))

# ivbitmask (spec 4.3.5): bit i is 1 when lane i is below 0 (signed), for
# c <= 32 lanes
def V128.bitmask(~k: Nat, +c: Nat, v: Word(Nat.mul(c, k))) -> Word(32n):
  Sd.Word.resize(c, 32n, Lanes.to_word(c, V128.map(~k, ~Bool, ~(w => Sd.Word.msb(k, w)), c, v)))

# ivswizzle (spec 4.3.5): lane i is lane j of a, j lane i of b; 0 for j >= 16
def V128.swizzle(a: Word(128n), b: Word(128n)) -> Word(128n):
  V128.from_lanes(16n, 8n, Lanes.zip(~Lanes(16n, Word(8n)), ~Word(8n), ~Word(8n),
    ~(xs => j => Lanes.get(Word(8n), 16n, xs, Word.to_nat(8n, j), Word.zero(8n))), 16n,
    Lanes.fill(Lanes(16n, Word(8n)), 16n, V128.to_lanes(16n, 8n, a)), V128.to_lanes(16n, 8n, b)))

# ivshuffle (spec 4.3.5): lane i is lane j of the 32 lanes of a then b, j
# item i of js (validation makes them 16, each below 32)
def V128.shuffle(js: List<&2, Nat>, a: Word(128n), b: Word(128n)) -> Word(128n):
  V128.from_lanes(16n, 8n, Lanes.zip(~Lanes(32n, Word(8n)), ~Nat, ~Word(8n),
    ~(xs => j => Lanes.get(Word(8n), 32n, xs, j, Word.zero(8n))), 16n,
    Lanes.fill(Lanes(32n, Word(8n)), 16n,
      Lanes.append(Word(8n), 16n, 16n, V128.to_lanes(16n, 8n, a), V128.to_lanes(16n, 8n, b))),
    Lanes.from_list(Nat, 16n, js, 0n)))

def V128.narrow.lanes(
  ~n: Nat, ~d: Nat, ~f: Bool -> Word(Nat.add(n, d)) -> Word(n), +c: Nat, s: Bool, v: Word(Nat.mul(c, Nat.add(n, d)))
) -> Lanes(c, Word(n)):
  Lanes.zip(~Bool, ~Word(Nat.add(n, d)), ~Word(n), ~f, c, Lanes.fill(Bool, c, s), V128.to_lanes(c, Nat.add(n, d), v))

# vnarrowop (spec 4.3.5): the c lanes of a, then of b, each narrowed from
# n + d to n bits by f (narrow^sx, signed when s)
def V128.narrow(
  ~n: Nat, ~d: Nat, ~f: Bool -> Word(Nat.add(n, d)) -> Word(n), +c: Nat, +s: Bool,
  a: Word(Nat.mul(c, Nat.add(n, d))), b: Word(Nat.mul(c, Nat.add(n, d)))
) -> Word(Nat.mul(Nat.add(c, c), n)):
  V128.from_lanes(Nat.add(c, c), n, Lanes.append(Word(n), c, c, V128.narrow.lanes(~n, ~d, ~f, c, s, a),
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
  V128.from_lanes(c, Nat.add(n, d), Lanes.zip(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)),
    ~mul, c, V128.extend.lanes(~n, ~d, c, s, V128.half(c, n, high, a)),
    V128.extend.lanes(~n, ~d, c, s, V128.half(c, n, high, b))))

# vextunop extadd_pairwise sx (spec 4.3.5): ivadd_pairwise, with add iadd,
# of the 2c lanes of v, each extended by d bits
def V128.extadd_pairwise(
  ~n: Nat, ~d: Nat, ~add: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)), +c: Nat, s: Bool,
  v: Word(Nat.mul(Nat.double(c), n))
) -> Word(Nat.mul(c, Nat.add(n, d))):
  V128.from_lanes(c, Nat.add(n, d), Lanes.pairs(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~add, c,
    V128.extend.lanes(~n, ~d, Nat.double(c), s, V128.to_lanes(Nat.double(c), n, v))))

# the products, by mul (imul), of the lanes of a and b, each extended by d
# bits, a's signed and b's signed when s (spec 4.3.5, ivdot)
def V128.dot.products(
  ~n: Nat, ~d: Nat, ~mul: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)), +c: Nat, s: Bool,
  a: Word(Nat.mul(c, n)), b: Word(Nat.mul(c, n))
) -> Lanes(c, Word(Nat.add(n, d))):
  Lanes.zip(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~mul, c,
    V128.extend.lanes(~n, ~d, c, True{}, V128.to_lanes(c, n, a)),
    V128.extend.lanes(~n, ~d, c, s, V128.to_lanes(c, n, b)))

# vextbinop dot_s (spec 4.3.5): ivdot, with mul imul and add iadd, of the 2c
# lanes of a and b, each extended by d bits (signed)
def V128.dot(
  ~n: Nat, ~d: Nat, ~mul: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)),
  ~add: Word(Nat.add(n, d)) -> Word(Nat.add(n, d)) -> Word(Nat.add(n, d)), +c: Nat,
  a: Word(Nat.mul(Nat.double(c), n)), b: Word(Nat.mul(Nat.double(c), n))
) -> Word(Nat.mul(c, Nat.add(n, d))):
  V128.from_lanes(c, Nat.add(n, d), Lanes.pairs(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~add, c,
    V128.dot.products(~n, ~d, ~mul, Nat.double(c), True{}, a, b)))

# Relaxed
# -------

# relaxed(R)[a0, a1, a2, a3] (spec 4.3.6), R = r; r above 3 gives a3
def V128.relaxed(-A: Type, r: Nat, a0: A, a1: A, a2: A, a3: A) -> A:
  match r:
    case 0n:
      a0
    case 1n+p:
      match p:
        case 0n:
          a1
        case 1n+q:
          match q:
            case 0n:
              a2
            case 1n+e:
              a3

# ivrelaxed_swizzle_lane (spec 4.3.6) of the 16 lanes xs: lane j when j < 16;
# 0 when j >= 128 (signed below 0); else, 0 (r False) or lane j mod 16
# (r True)
def V128.relaxed_swizzle.lane(+r: Bool, +xs: Lanes(16n, Word(8n)), +j: Word(8n)) -> Word(8n):
  +i = Word.to_nat(8n, j)
  Bool.pick(Word(8n), Nat.is_lt(i, 16n), Lanes.get(Word(8n), 16n, xs, i, Word.zero(8n)),
    Bool.pick(Word(8n), r && Bool.not(Sd.Word.msb(8n, j)), Lanes.get(Word(8n), 16n, xs, Nat.mod(i, 16n), Word.zero(8n)),
      Word.zero(8n)))

# ivrelaxed_swizzle (spec 4.3.6): relaxed_swizzle.lane of the lanes of a
# and each lane of b
def V128.relaxed_swizzle(+r: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  V128.from_lanes(16n, 8n, Lanes.zip3(~Bool, ~Lanes(16n, Word(8n)), ~Word(8n), ~Word(8n),
    ~(r => xs => j => V128.relaxed_swizzle.lane(r, xs, j)), 16n, Lanes.fill(Bool, 16n, r),
    Lanes.fill(Lanes(16n, Word(8n)), 16n, V128.to_lanes(16n, 8n, a)), V128.to_lanes(16n, 8n, b)))

def V128.relaxed_trunc.of(-n: Nat, t: Maybe<&2, Word(n)>, r: Maybe<&2, Word(n)>, sat: Word(n)) -> Word(n):
  match t r:
    case Some{i} _:
      i
    case None{} None{}:
      sat
    case None{} Some{x}:
      x

def V128.relaxed_trunc.lane(
  ~m: Nat, ~n: Nat, ~trunc: Word(m) -> Maybe<&2, Word(n)>, ~trunc_sat: Word(m) -> Word(n), r: Maybe<&2, Word(n)>,
  +z: Word(m)
) -> Word(n):
  V128.relaxed_trunc.of(n, trunc(z), r, trunc_sat(z))

# relaxed_trunc^sx_{m,n} (spec 4.3.6) of each lane, with trunc the exact
# truncation (None for a NaN or a value out of range) and trunc_sat: where
# trunc gives None, the lane's choice in rs gives trunc_sat's result (None)
# or x (Some{x}), as R, the spec's second result, is any value
def V128.relaxed_trunc(
  ~m: Nat, ~n: Nat, ~trunc: Word(m) -> Maybe<&2, Word(n)>, ~trunc_sat: Word(m) -> Word(n), +c: Nat,
  rs: Lanes(c, Maybe<&2, Word(n)>), v: Word(Nat.mul(c, m))
) -> Lanes(c, Word(n)):
  Lanes.zip(~Maybe<&2, Word(n)>, ~Word(m), ~Word(n),
    ~(r => z => V128.relaxed_trunc.lane(~m, ~n, ~trunc, ~trunc_sat, r, z)),
    c, rs, V128.to_lanes(c, m, v))

# frelaxed_madd_N (spec 4.3.6) of each lane: fadd(fmul(z1, z2), z3), by
# mul_add, when r is False; fma(z1, z2, z3) when True
def V128.relaxed_madd(
  ~k: Nat, ~B: Data, ~mul_add: Word(k) -> Word(k) -> Word(k) -> B, ~fma: Word(k) -> Word(k) -> Word(k) -> B,
  +c: Nat, r: Bool, +a: Word(Nat.mul(c, k)), +b: Word(Nat.mul(c, k)), +d: Word(Nat.mul(c, k))
) -> Lanes(c, B):
  Bool.pick(Lanes(c, B), r, V128.zip3(~k, ~B, ~fma, c, a, b, d), V128.zip3(~k, ~B, ~mul_add, c, a, b, d))

# frelaxed_nmadd_N (spec 4.3.6): relaxed_madd of -z1 (neg: fneg), z2 and z3
def V128.relaxed_nmadd(
  ~k: Nat, ~B: Data, ~neg: Word(k) -> Word(k), ~mul_add: Word(k) -> Word(k) -> Word(k) -> B,
  ~fma: Word(k) -> Word(k) -> Word(k) -> B, +c: Nat, r: Bool, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k)),
  d: Word(Nat.mul(c, k))
) -> Lanes(c, B):
  V128.relaxed_madd(~k, ~B, ~mul_add, ~fma, c, r, V128.ivunop(~k, ~neg, c, a), b, d)

# frelaxed_min_N and frelaxed_max_N (spec 4.3.6), with op fmin or fmax, val
# a value's bits as a result, and z the zero of their last result (-0 for
# min, +0 for max): r picks R's result (V128.relaxed); the result NaN(n),
# whose sign the spec leaves out, is that NaN operand as it is
def V128.relaxed_minmax.lane(
  ~k: Nat, ~B: Data, ~is_nan: Word(k) -> Bool, ~op: Word(k) -> Word(k) -> B, ~val: Word(k) -> B, +z: Word(k),
  r: Nat, +a: Word(k), +b: Word(k)
) -> B:
  +na = is_nan(a)
  +nb = is_nan(b)
  +zeros = Sd.Word.is_zero(k, Word.shl(k, a)) && Sd.Word.is_zero(k, Word.shl(k, b)) &&
    Bool.xor(Sd.Word.msb(k, a), Sd.Word.msb(k, b))
  Bool.pick(B, na || nb || zeros,
    V128.relaxed(B, r, op(a, b), val(a), val(b), val(Bool.pick(Word(k), na, b, Bool.pick(Word(k), nb, a, z)))),
    op(a, b))

# relaxed_min (spec 4.3.6, frelaxed_min_N) of each lane, with min fmin; r as
# in relaxed_minmax.lane
def V128.relaxed_min(
  ~k: Nat, ~B: Data, ~is_nan: Word(k) -> Bool, ~min: Word(k) -> Word(k) -> B, ~val: Word(k) -> B, +c: Nat,
  r: Nat, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Lanes(c, B):
  Lanes.zip3(~Nat, ~Word(k), ~Word(k), ~B,
    ~(r => x => y => V128.relaxed_minmax.lane(~k, ~B, ~is_nan, ~min, ~val, Sd.Word.top(k), r, x, y)), c,
    Lanes.fill(Nat, c, r), V128.to_lanes(c, k, a), V128.to_lanes(c, k, b))

# relaxed_max (spec 4.3.6, frelaxed_max_N) of each lane, with max fmax; r as
# in relaxed_minmax.lane
def V128.relaxed_max(
  ~k: Nat, ~B: Data, ~is_nan: Word(k) -> Bool, ~max: Word(k) -> Word(k) -> B, ~val: Word(k) -> B, +c: Nat,
  r: Nat, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Lanes(c, B):
  Lanes.zip3(~Nat, ~Word(k), ~Word(k), ~B,
    ~(r => x => y => V128.relaxed_minmax.lane(~k, ~B, ~is_nan, ~max, ~val, Word.zero(k), r, x, y)), c,
    Lanes.fill(Nat, c, r), V128.to_lanes(c, k, a), V128.to_lanes(c, k, b))

def V128.relaxed_q15mulr_s.lane(
  ~k: Nat, ~f: Word(k) -> Word(k) -> Word(k), r: Bool, +x: Word(k), +y: Word(k)
) -> Word(k):
  Bool.pick(Word(k),
    Cmp.is_eq(Word.cmp(k, x, Sd.Word.top(k))) && Cmp.is_eq(Word.cmp(k, y, Sd.Word.top(k))),
    Bool.pick(Word(k), r, Sd.Word.top(k), Word.not(k, Sd.Word.top(k))), f(x, y))

# irelaxed_q15mulr_s_N (spec 4.3.6) of each lane, with f iq15mulr_sat_s:
# for two lanes -2^(k-1), 2^(k-1) - 1 when r is False, -2^(k-1) when True
def V128.relaxed_q15mulr_s(
  ~k: Nat, ~f: Word(k) -> Word(k) -> Word(k), +c: Nat, r: Bool, a: Word(Nat.mul(c, k)), b: Word(Nat.mul(c, k))
) -> Word(Nat.mul(c, k)):
  V128.from_lanes(c, k, Lanes.zip3(~Bool, ~Word(k), ~Word(k), ~Word(k),
    ~(r => x => y => V128.relaxed_q15mulr_s.lane(~k, ~f, r, x, y)), c, Lanes.fill(Bool, c, r), V128.to_lanes(c, k, a),
    V128.to_lanes(c, k, b)))

# the mask of irelaxed_laneselect_N (spec 4.3.6), which ibitselect takes,
# of each lane: m when r is False; each lane of m all its top bit when True
def V128.relaxed_laneselect.mask(~k: Nat, +c: Nat, r: Bool, +m: Word(Nat.mul(c, k))) -> Word(Nat.mul(c, k)):
  Bool.pick(Word(Nat.mul(c, k)), r, V128.ivunop(~k, ~(w => Sd.Word.fill(k, Sd.Word.msb(k, w))), c, m), m)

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
  V128.from_lanes(c, Nat.add(n, d), Bool.pick(Lanes(c, Word(Nat.add(n, d))), r,
    Lanes.pairs(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~add_sat, c, js),
    Lanes.pairs(~Word(Nat.add(n, d)), ~Word(Nat.add(n, d)), ~add, c, js)))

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
