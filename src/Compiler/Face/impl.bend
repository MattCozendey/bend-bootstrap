import Base
import ../shared.bend as Cfg
import ../../Shared/f32.bend as F32
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Code/impl.bend as Cd
import ../Naive/impl.bend as Nv
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl
import ../Prims/impl.bend as Pm

# Faces
# =====
#
# What the callers of a def know of it: how they call it, what they can put in
# place of a call, and what it does with numbers.

# Types
# -----

# a def that can go in place of its calls
type Body is Data:
  # its code, and how much that is
  Body{z: Nat, d: Cd.Def}
  # a constant that has no cell
  Body.val{v: Fl.Val}
  # the code of a def that calls itself, and how much it is: it goes only in place of a call
  # that knows all its arguments, which decide each step
  Body.rec{z: Nat, d: Cd.Def}

# what a def of Base does with numbers
type Does is Data:
  Does.prim{p: Nt.Prim}
  # the Bool that says whether the numbers x and y are so. flip: y and x; neg:
  # whether they are not
  Does.rel{r: Nt.Rel, flip: Bool, neg: Bool}
  # LT{}, EQ{} or GT{}
  Does.cmp{}
  # whether x, a U32, is 0
  Does.zero{}
  # the larger of x and y; the smaller one
  Does.max{}
  Does.min{}
  # the pair of the quotient and the remainder of two Nats
  Does.divmod{}

# such a def, whose arguments are numbers of the kinds ts; or a constant Nat n,
# then two Words of n bits, or the Word whose Nat it gives
type Arith is Data:
  Arith{ts: List<&2, Nt.Num>, d: Does}
  Arith.word{d: Does}
  Arith.nat{}
  # what p gives when some arguments are constants (Shape.of)
  Arith.form{p: Pm.Prim}

# a few operations on the arguments x and y
type Form is Data:
  # the low n bits of what p gives for the words x and y of n bits as U32s; and for x alone
  Form.two{p: Nt.Prim, n: Nat}
  Form.one{p: Nt.Prim, n: Nat}
  # the word x of n bits with m bits
  Form.size{n: Nat, m: Nat}
  # the pair of the quotient and the remainder of the Nat x by n, which is not 0
  Form.by{n: Nat}
  # the same for the bits x of a U32: the bits of the quotient, then the remainder as a U32
  Form.split{b: U32}

# what an argument of a call is: the constant v, or a number of the kind t
type Par is Data:
  Par.fix{v: Fl.Val}
  Par.num{t: Nt.Num}

# a call with such arguments gives what f gives for those that are numbers
type Shape is Data:
  Shape{ps: List<&2, Par>, f: Form}

# what is known of a def
type Info is Data:
  Info{
    # the arguments that its calls give at once, dead (True{}) or not: no path of
    # its case tree needs fewer. None when it is no function
    ds: List<&2, Bool>,
    # so many arguments does the def take before it looks into one
    w: Nat,
    # what can go in place of a call
    b: Maybe<&2, Body>,
    # what it does with numbers
    a: Maybe<&2, Arith>,
    # for a def with a b: whether it is a chain. For another one: whether it calls itself
    c: Bool}

# Arguments
# ---------

# the arguments that a path takes: None{} when no path ends
def Flags.lam(d: Bool, r: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, List<&2, Bool>>:
  match r:
    case Some{ds}:
      Some{Con{d, ds}}
    case None{}:
      None{}

# a pair in place of the next two arguments
def Flags.prj(r: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, List<&2, Bool>>:
  match r:
    case Some{Con{_, Con{_, ds}}}:
      Some{Con{False{}, ds}}
    case Some{_}:
      Some{[False{}]}
    case None{}:
      None{}

# the shorter list
def Flags.min(a: List<&2, Bool>, b: List<&2, Bool>) -> List<&2, Bool>:
  match a b:
    case Con{x, xs} Con{_, ys}:
      Con{x, Flags.min(xs, ys)}
    case _ _:
      Nil{}

# a label, which only the case h takes
def Flags.mat(h: Maybe<&2, List<&2, Bool>>, m: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, List<&2, Bool>>:
  match h m:
    case Some{xs} Some{Con{_, ys}}:
      Some{Con{False{}, Flags.min(xs, ys)}}
    case Some{_} Some{Nil{}}:
      Some{[False{}]}
    case Some{xs} None{}:
      Some{Con{False{}, xs}}
    case None{} Some{Con{_, ys}}:
      Some{Con{False{}, ys}}
    case None{} Some{Nil{}}:
      Some{[False{}]}
    case None{} None{}:
      None{}

def Flags.app(r: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, List<&2, Bool>>:
  match r:
    case Some{Con{_, ds}}:
      Some{ds}
    case r0:
      r0

# the arguments of the shortest path of the case tree t
def Term.flags(t: Bk.Term) -> Maybe<&2, List<&2, Bool>>:
  match t:
    case Bk.Term.Lam{q, b}:
      Flags.lam(Cd.Quan.is_dead(q), Term.flags(b))
    case Bk.Term.Prj{h}:
      Flags.prj(Term.flags(h))
    case Bk.Term.Mat{_, h, m}:
      Flags.mat(Term.flags(h), Term.flags(m))
    case Bk.Term.Efq{}:
      None{}
    case Bk.Term.App{_, f, Bk.Term.Var{_}}:
      Flags.app(Term.flags(f))
    case _:
      Some{Nil{}}

def Flags.take(n: Nat, ds: List<&2, Bool>) -> List<&2, Bool>:
  match n ds:
    case 1n+p Con{d, rest}:
      Con{d, Flags.take(p, rest)}
    case _ _:
      Nil{}

def Flags.first(d: Bool, r: Maybe<&2, List<&2, Bool>>) -> List<&2, Bool>:
  match r:
    case Some{Con{_, rest}}:
      Con{d, Flags.take(Nat.sub(Nv.Sig.limit(), 1n), rest)}
    case _:
      [d]

# the arguments that the calls of a def whose body is v give at once
def Def.args(takes: Bool, +v: Bk.Term) -> List<&2, Bool>:
  match takes:
    case True{}:
      Flags.first(Nv.Term.is_dead_fun(v), Term.flags(v))
    case False{}:
      Nil{}

# with so many arguments or fewer, a def of the body v waits for the next one, and
# has looked into none: a Î» counts when its body takes the next argument itself
def Term.lams(v: Bk.Term) -> Nat:
  match v:
    case Bk.Term.Lam{Bk.Quan.Q2{}, _}:
      0n
    case Bk.Term.Lam{_, Bk.Term.Lam{q, b}}:
      1n+Term.lams(Bk.Term.Lam{q, b})
    case Bk.Term.Lam{_, Bk.Term.Prj{_}}:
      1n
    case Bk.Term.Lam{_, Bk.Term.Mat{_, _, _}}:
      1n
    case Bk.Term.Lam{_, Bk.Term.Efq{}}:
      1n
    case _:
      0n

# Arithmetic
# ----------

def Arith.one(t: Nt.Num, p: Nt.Prim) -> Maybe<&2, Arith>:
  Some{Arith{[t], Does.prim{p}}}

def Arith.two(+t: Nt.Num, p: Nt.Prim) -> Maybe<&2, Arith>:
  Some{Arith{[t, t], Does.prim{p}}}

def Arith.rel(+t: Nt.Num, r: Nt.Rel, flip: Bool, neg: Bool) -> Maybe<&2, Arith>:
  Some{Arith{[t, t], Does.rel{r, flip, neg}}}

def Arith.pair(+t: Nt.Num, d: Does) -> Maybe<&2, Arith>:
  Some{Arith{[t, t], d}}

# the operation of a def on floats
def Flt.flo(f: Pm.Flt) -> Maybe<&2, F32.Flo>:
  match f:
    case Pm.Flt.f32_add{}:
      Some{F32.Flo.add{}}
    case Pm.Flt.f32_sub{}:
      Some{F32.Flo.sub{}}
    case Pm.Flt.f32_mul{}:
      Some{F32.Flo.mul{}}
    case Pm.Flt.f32_div{}:
      Some{F32.Flo.div{}}
    case Pm.Flt.f32_sqrt{}:
      Some{F32.Flo.sqrt{}}
    case Pm.Flt.f32_floor{}:
      Some{F32.Flo.floor{}}
    case Pm.Flt.f32_ceil{}:
      Some{F32.Flo.ceil{}}
    case Pm.Flt.f32_trunc{}:
      Some{F32.Flo.trunc{}}
    case Pm.Flt.f32_convert{}:
      Some{F32.Flo.convert{}}
    case _:
      None{}

def Arith.flo.of(two: Bool, o: F32.Flo) -> Maybe<&2, Arith>:
  match two:
    case True{}:
      Arith.two(Nt.Num.word{32n}, Nt.Prim.f32{o})
    case False{}:
      Arith.one(Nt.Num.word{32n}, Nt.Prim.f32{o})

def Arith.flo(o: Maybe<&2, F32.Flo>) -> Maybe<&2, Arith>:
  match o:
    case Some{+o0}:
      Arith.flo.of(F32.Flo.is_two(o0), o0)
    case None{}:
      None{}

# what a primitive does with numbers
def Arith.of(p: Pm.Prim) -> Maybe<&2, Arith>:
  match p:
    case Pm.Prim.nat_add{}:
      Arith.two(Nt.Num.nat{}, Nt.Prim.nat_add{})
    case Pm.Prim.nat_sub{}:
      Arith.two(Nt.Num.nat{}, Nt.Prim.nat_sub{})
    case Pm.Prim.nat_mul{}:
      Arith.two(Nt.Num.nat{}, Nt.Prim.nat_mul{})
    case Pm.Prim.nat_double{}:
      Arith.one(Nt.Num.nat{}, Nt.Prim.nat_double{})
    case Pm.Prim.nat_cmp{}:
      Arith.pair(Nt.Num.nat{}, Does.cmp{})
    case Pm.Prim.nat_is_eq{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.eq{}, False{}, False{})
    case Pm.Prim.nat_is_ne{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.eq{}, False{}, True{})
    case Pm.Prim.nat_is_lt{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.lt{}, False{}, False{})
    case Pm.Prim.nat_is_le{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.lt{}, True{}, True{})
    case Pm.Prim.nat_is_gt{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.lt{}, True{}, False{})
    case Pm.Prim.nat_is_ge{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.lt{}, False{}, True{})
    case Pm.Prim.nat_min{}:
      Arith.pair(Nt.Num.nat{}, Does.min{})
    case Pm.Prim.nat_max{}:
      Arith.pair(Nt.Num.nat{}, Does.max{})
    case Pm.Prim.nat_divmod{}:
      Arith.pair(Nt.Num.nat{}, Does.divmod{})
    case Pm.Prim.word_cmp{}:
      Some{Arith.word{Does.cmp{}}}
    case Pm.Prim.word_to_nat{}:
      Some{Arith.nat{}}
    case Pm.Prim.word_and{}:
      Some{Arith.form{Pm.Prim.word_and{}}}
    case Pm.Prim.word_or{}:
      Some{Arith.form{Pm.Prim.word_or{}}}
    case Pm.Prim.word_xor{}:
      Some{Arith.form{Pm.Prim.word_xor{}}}
    case Pm.Prim.word_not{}:
      Some{Arith.form{Pm.Prim.word_not{}}}
    case Pm.Prim.word_inc{}:
      Some{Arith.form{Pm.Prim.word_inc{}}}
    case Pm.Prim.word_shl{}:
      Some{Arith.form{Pm.Prim.word_shl{}}}
    case Pm.Prim.word_shr{}:
      Some{Arith.form{Pm.Prim.word_shr{}}}
    case Pm.Prim.word_add{}:
      Some{Arith.form{Pm.Prim.word_add{}}}
    case Pm.Prim.word_sub{}:
      Some{Arith.form{Pm.Prim.word_sub{}}}
    case Pm.Prim.word_mul{}:
      Some{Arith.form{Pm.Prim.word_mul{}}}
    case Pm.Prim.word_adc{}:
      Some{Arith.form{Pm.Prim.word_adc{}}}
    case Pm.Prim.word_mul_go{}:
      Some{Arith.form{Pm.Prim.word_mul_go{}}}
    case Pm.Prim.word_pad{}:
      Some{Arith.form{Pm.Prim.word_pad{}}}
    case Pm.Prim.word_low{}:
      Some{Arith.form{Pm.Prim.word_low{}}}
    case Pm.Prim.nat_divmod_go{}:
      Some{Arith.form{Pm.Prim.nat_divmod_go{}}}
    case Pm.Prim.u32_divmod_go{}:
      Some{Arith.form{Pm.Prim.u32_divmod_go{}}}
    case Pm.Prim.u32_add{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_add{})
    case Pm.Prim.u32_sub{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_sub{})
    case Pm.Prim.u32_mul{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_mul{})
    case Pm.Prim.u32_div{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_div{})
    case Pm.Prim.u32_mod{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_mod{})
    case Pm.Prim.u32_and{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_and{})
    case Pm.Prim.u32_or{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_or{})
    case Pm.Prim.u32_xor{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_xor{})
    case Pm.Prim.u32_not{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_not{})
    case Pm.Prim.u32_inc{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_inc{})
    case Pm.Prim.u32_shl{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_shl{})
    case Pm.Prim.u32_shr{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_shr{})
    case Pm.Prim.u32_shln{}:
      Some{Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Does.prim{Nt.Prim.u32_shln{}}}}
    case Pm.Prim.u32_shrn{}:
      Some{Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Does.prim{Nt.Prim.u32_shrn{}}}}
    case Pm.Prim.u32_cmp{}:
      Arith.pair(Nt.Num.u32{}, Does.cmp{})
    case Pm.Prim.u32_is_eq{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.eq{}, False{}, False{})
    case Pm.Prim.u32_is_ne{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.eq{}, False{}, True{})
    case Pm.Prim.u32_is_lt{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.lt{}, False{}, False{})
    case Pm.Prim.u32_is_le{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.lt{}, True{}, True{})
    case Pm.Prim.u32_is_gt{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.lt{}, True{}, False{})
    case Pm.Prim.u32_is_ge{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.lt{}, False{}, True{})
    case Pm.Prim.u32_is_zero{}:
      Some{Arith{[Nt.Num.u32{}], Does.zero{}}}
    case Pm.Prim.u32_min{}:
      Arith.pair(Nt.Num.u32{}, Does.min{})
    case Pm.Prim.u32_max{}:
      Arith.pair(Nt.Num.u32{}, Does.max{})
    case Pm.Prim.u32_to_nat{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_to_nat{})
    case Pm.Prim.u32_popcount{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_count{Nt.Count.ones{}})
    case Pm.Prim.u32_ctz{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_count{Nt.Count.zeros{}})
    case Pm.Prim.u32_log2{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_count{Nt.Count.log{}})
    case Pm.Prim.u32_from_nat{}:
      Arith.one(Nt.Num.nat{}, Nt.Prim.u32_from_nat{})
    case Pm.Prim.byte_is_eq{}:
      Arith.rel(Nt.Num.word{8n}, Nt.Rel.eq{}, False{}, False{})
    case Pm.Prim.byte_from_u32{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_fit{8n})
    case Pm.Prim.byte_to_u32{}:
      Arith.one(Nt.Num.word{8n}, Nt.Prim.word_u32{8n})
    case Pm.Prim.flt{f}:
      Arith.flo(Flt.flo(f))
    case _:
      None{}

# Calls with constant arguments
# -----------------------------
#
# Word.and(8n, x, y) is an instruction and a few more once its size is a constant. In a template
# Bend unfolds a function that starts without a match, so Word.add(8n, x, y) is there
# Word.adc.group(8n, x, y, False{}, Word.adc{}, False{}), and Nat.divmod(x, 10n) is
# Nat.divmod.go(x, 9n, 0n, 0n). These loops have a shape too.

def Par.nat(n: Nat) -> Par:
  Par.fix{Fl.Val.nat{n}}

def Par.word(n: Nat) -> Par:
  Par.num{Nt.Num.word{n}}

def Shape.two(p: Nt.Prim, +n: Nat) -> Shape:
  Shape{[Par.nat(n), Par.word(n), Par.word(n)], Form.two{p, n}}

def Shape.one(p: Nt.Prim, +n: Nat) -> Shape:
  Shape{[Par.nat(n), Par.word(n)], Form.one{p, n}}

def Shape.when(small: Bool, h: Shape) -> Maybe<&2, Shape>:
  match small:
    case True{}:
      Some{h}
    case False{}:
      None{}

# the two flags of Word.adc say whether it subtracts
def Shape.adc(minus: Bool) -> Nt.Prim:
  match minus:
    case True{}:
      Nt.Prim.u32_sub{}
    case False{}:
      Nt.Prim.u32_add{}

# the shape of a call of p. n and m: the first two arguments when they are constant Nats, else 0;
# b: whether the fourth is True{}; u: the third when it is a constant U32, else 0
def Shape.of(p: Pm.Prim, +n: Nat, +m: Nat, +b: Bool, +u: U32) -> Maybe<&2, Shape>:
  match p:
    case Pm.Prim.word_and{}:
      Shape.when(Nat.is_le(n, 32n), Shape.two(Nt.Prim.u32_and{}, n))
    case Pm.Prim.word_or{}:
      Shape.when(Nat.is_le(n, 32n), Shape.two(Nt.Prim.u32_or{}, n))
    case Pm.Prim.word_xor{}:
      Shape.when(Nat.is_le(n, 32n), Shape.two(Nt.Prim.u32_xor{}, n))
    case Pm.Prim.word_add{}:
      Shape.when(Nat.is_le(n, 32n), Shape.two(Nt.Prim.u32_add{}, n))
    case Pm.Prim.word_sub{}:
      Shape.when(Nat.is_le(n, 32n), Shape.two(Nt.Prim.u32_sub{}, n))
    case Pm.Prim.word_mul{}:
      Shape.when(Nat.is_le(n, 32n), Shape.two(Nt.Prim.u32_mul{}, n))
    case Pm.Prim.word_not{}:
      Shape.when(Nat.is_le(n, 32n), Shape.one(Nt.Prim.u32_not{}, n))
    case Pm.Prim.word_inc{}:
      Shape.when(Nat.is_le(n, 32n), Shape.one(Nt.Prim.u32_inc{}, n))
    case Pm.Prim.word_shl{}:
      Shape.when(Nat.is_le(n, 32n), Shape.one(Nt.Prim.u32_shl{}, n))
    case Pm.Prim.word_shr{}:
      Shape.when(Nat.is_le(n, 32n), Shape.one(Nt.Prim.u32_shr{}, n))
    case Pm.Prim.word_adc{}:
      Shape.when(Nat.is_le(n, 32n), Shape{[Par.nat(n), Par.word(n), Par.word(n), Par.fix{Fl.Val.bool(b)}, Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Par.fix{Fl.Val.bool(b)}], Form.two{Shape.adc(b), n}})
    case Pm.Prim.word_mul_go{}:
      Shape.when(Nat.is_le(n, 32n), Shape{[Par.nat(n), Par.nat(n), Par.word(n), Par.word(n), Par.fix{Fl.Val.word{n, Word.zero(n)}}], Form.two{Nt.Prim.u32_mul{}, n}})
    case Pm.Prim.word_pad{}:
      Shape.when(Nat.is_le(Nat.add(n, m), 32n), Shape{[Par.nat(n), Par.nat(m), Par.word(n)], Form.size{n, Nat.add(n, m)}})
    case Pm.Prim.word_low{}:
      Shape.when(Nat.is_le(Nat.add(n, m), 32n), Shape{[Par.nat(n), Par.nat(m), Par.word(Nat.add(n, m))], Form.size{Nat.add(n, m), n}})
    case Pm.Prim.nat_divmod_go{}:
      Some{Shape{[Par.num{Nt.Num.nat{}}, Par.nat(m), Par.nat(0n), Par.nat(0n)], Form.by{1n+m}}}
    case Pm.Prim.u32_divmod_go{}:
      Shape.when(Bool.not(U32.is_zero(u)), Shape{[Par.nat(32n), Par.word(32n), Par.fix{Fl.Val.u32{u}}], Form.split{u}})
    case _:
      None{}

# the kinds of the arguments that are numbers
def Pars.nums(ps: List<&2, Par>) -> List<&2, Nt.Num>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Par.fix{_}, rest}:
      Pars.nums(rest)
    case Con{Par.num{t}, rest}:
      Con{t, Pars.nums(rest)}

# how many pairs the constant v has, and one more
def Lit.size(v: Cd.Val) -> Nat:
  match v:
    case Cd.Val.tup{_, a, b}:
      Nat.add(Lit.size(a), Lit.size(b))
    case _:
      1n

# v, when it has no cell
def Val.flat(v: Fl.Val) -> Maybe<&2, Fl.Val>:
  match v:
    case Fl.Val.nat{n}:
      Some{Fl.Val.nat{n}}
    case Fl.Val.u32{x}:
      Some{Fl.Val.u32{x}}
    case Fl.Val.word{n, w}:
      Some{Fl.Val.word{n, w}}
    case Fl.Val.ctor{k, Fl.Val.nil{}}:
      Some{Fl.Val.ctor{k, Fl.Val.nil{}}}
    case _:
      None{}

# Small bodies
# ------------

def Left.if(hit: Bool, n: Nat) -> Nat:
  match hit:
    case True{}:
      0n
    case False{}:
      n

def Fields.con(v: Maybe<&2, Fl.Val>, rest: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  match v rest:
    case Some{x} Some{xs}:
      Some{Fl.Val.con{x, xs}}
    case _ _:
      None{}

def Fields.end(ok: Bool) -> Maybe<&2, Fl.Val>:
  match ok:
    case True{}:
      Some{Fl.Val.nil{}}
    case False{}:
      None{}

# the value of the term t, when it is Data without a cell. in: t is the rest of
# a constructor, whose fields this gives as a list
def Term.const(t: Bk.Term, in: Bool) -> Maybe<&2, Fl.Val>:
  match t in:
    case Bk.Term.Lab{k} True{}:
      Fields.end(Sd.Name.is_eq(k, Pg.Program.name.unit()))
    case Bk.Term.Lab{k} False{}:
      Some{Fl.Val.lab{k}}
    case Bk.Term.Tup{Bk.Quan.Q1{}, a, b} True{}:
      Fields.con(Term.const(a, False{}), Term.const(b, True{}))
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, b} False{}:
      Maybe.bind(&2, Fl.Val, Fl.Val, Term.const(b, True{}), vs => Val.flat(Fl.Val.pack(k, vs)))
    case _ _:
      None{}

# n less 1 for the constant v; else r
def Lits.if(v: Maybe<&2, Fl.Val>, n: Nat, r: Unit -> Nat) -> Nat:
  match v:
    case Some{_}:
      n
    case None{}:
      r(Unit{})

# n less the size of the term t, which must not name the def k; 0 when it does
def Term.left(t: Bk.Term, +k: List<&2, Word(8n)>, n: Nat) -> Nat:
  match t n:
    case _ 0n:
      0n
    case Bk.Term.Ref{j} 1n+p:
      Left.if(Sd.Name.is_eq(j, k), p)
    case Bk.Term.Ann{x, _} n0:
      Term.left(x, k, n0)
    case Bk.Term.Let{_, v, f} 1n+p:
      Term.left(v, k, Term.left(f, k, p))
    case Bk.Term.Min{a, b} 1n+p:
      Term.left(a, k, Term.left(b, k, p))
    case Bk.Term.Lam{_, f} 1n+p:
      Term.left(f, k, p)
    case Bk.Term.App{_, f, x} 1n+p:
      Term.left(f, k, Term.left(x, k, p))
    case Bk.Term.Tup{+q, +a, +b} 1n+(+p):
      Lits.if(Term.const(Bk.Term.Tup{q, a, b}, False{}), p, u => Term.left(a, k, Term.left(b, k, p)))
    case Bk.Term.Prj{h} 1n+p:
      Term.left(h, k, p)
    case Bk.Term.Mat{_, h, m} 1n+p:
      Term.left(h, k, Term.left(m, k, p))
    case Bk.Term.Rwt{e, _, f} 1n+p:
      Term.left(e, k, Term.left(f, k, p))
    case _ 1n+p:
      p

# the same for a constant of the naive code
def Lit.const(v: Cd.Val, in: Bool) -> Maybe<&2, Fl.Val>:
  match v in:
    case Cd.Val.lab{k} True{}:
      Fields.end(Sd.Name.is_eq(k, Pg.Program.name.unit()))
    case Cd.Val.lab{k} False{}:
      Some{Fl.Val.lab{k}}
    case Cd.Val.tup{Bk.Quan.Q1{}, a, b} True{}:
      Fields.con(Lit.const(a, False{}), Lit.const(b, True{}))
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{+k}, b} False{}:
      Maybe.bind(&2, Fl.Val, Fl.Val, Lit.const(b, True{}), vs => Val.flat(Fl.Val.pack(k, vs)))
    case _ _:
      None{}

def Lit.number.if(s: Nt.Special, v: Unit -> Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  match s:
    case Nt.Special.none{}:
      None{}
    case _:
      v(Unit{})

# the number that the constant v is, when it is one
def Lit.number(+v: Cd.Val) -> Maybe<&2, Fl.Val>:
  match v:
    case Cd.Val.tup{+q, Cd.Val.lab{+k}, +b}:
      Lit.number.if(Nt.Special.of(k), u => Lit.const(Cd.Val.tup{q, Cd.Val.lab{k}, b}, False{}))
    case _:
      None{}

# how much code the constant v is, which is the number n if it is one
def Lit.cost(n: Maybe<&2, Fl.Val>, v: Cd.Val) -> Nat:
  match n:
    case Some{_}:
      1n
    case None{}:
      Lit.size(v)

# how many instructions c has
def Code.size(c: Cd.Code) -> Nat:
  match c:
    case Cd.Code.push{f, _, d}:
      Nat.add(1n, Nat.add(Code.size(f), Code.size(d)))
    case Cd.Code.tup{_, _, _, d}:
      1n+Code.size(d)
    case Cd.Code.con{_, _, d}:
      Code.size(d)
    case Cd.Code.clo{_, f, _, d}:
      Nat.add(1n, Nat.add(Code.size(f), Code.size(d)))
    case Cd.Code.pap{_, _, _, d}:
      1n+Code.size(d)
    case Cd.Code.exp{_, _, d}:
      1n+Code.size(d)
    case Cd.Code.open{_, d}:
      Code.size(d)
    case Cd.Code.split{_, _, d}:
      1n+Code.size(d)
    case Cd.Code.unpair{_, d}:
      1n+Code.size(d)
    case Cd.Code.data{_, d}:
      1n+Code.size(d)
    case Cd.Code.mat{_, _, h, m}:
      Nat.add(1n, Nat.add(Code.size(h), Code.size(m)))
    case Cd.Code.case{_, _, _, h, m}:
      Nat.add(1n, Nat.add(Code.size(h), Code.size(m)))
    case Cd.Code.rfl{_, d}:
      1n+Code.size(d)
    case Cd.Code.cut{_, d}:
      Code.size(d)
    # the arguments that come next are known in most cases
    case Cd.Code.more{_, h, _}:
      Code.size(h)
    case Cd.Code.lit{+v}:
      Lit.cost(Lit.number(v), v)
    case Cd.Code.stuck{}:
      0n
    case _:
      1n

def Def.size(d: Cd.Def) -> Nat:
  match d:
    case Cd.Def.fun{_, _, c}:
      Code.size(c)
    case Cd.Def.run{_, c}:
      Code.size(c)

# at most how much code goes in place of a call, and how large its term is
def Body.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{Cfg.Inline{n, _, _, _}, _, _, _, _, _, _, _}:
      n

def Term.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{Cfg.Inline{_, n, _, _}, _, _, _, _, _, _, _}:
      n

def Body.fit(ok: Bool, z: Nat, d: Cd.Def) -> Maybe<&2, Body>:
  match ok:
    case True{}:
      Some{Body{z, d}}
    case False{}:
      None{}

def Body.of(~limits: Cfg.Limits, copy: Bool, +d: Cd.Def) -> Maybe<&2, Body>:
  match copy:
    case True{}:
      Some{Body{1n+Cfg.limit(~Body.limit(limits)), d}}
    case False{}:
      +z = Def.size(d)
      Body.fit(Nat.is_le(z, Cfg.limit(~Body.limit(limits))), z, d)

def Body.const(v: Maybe<&2, Fl.Val>, rest: Unit -> Maybe<&2, Body>) -> Maybe<&2, Body>:
  match v:
    case Some{x}:
      Some{Body.val{x}}
    case None{}:
      rest(Unit{})

# Copies
#
# The walks of Base down an array call themselves, so no body goes in place of a call. A def
# that calls one of them gets a block of its own for it, a copy, and Select gives the copies a
# step for flat arrays. The size of such a body says that it is only for this.

def Copy.if(b: Bool, ks: List<&2, Maybe<&2, Nt.Num>>, rest: Unit -> Maybe<&2, List<&2, Maybe<&2, Nt.Num>>>) -> Maybe<&2, List<&2, Maybe<&2, Nt.Num>>>:
  match b:
    case True{}:
      Some{ks}
    case False{}:
      rest(Unit{})

# the kinds of numbers that the arguments of a call of k have to be, when k gets copies
def Copy.kinds(+k: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Maybe<&2, Nt.Num>>>:
  Copy.if(Sd.Name.is_eq([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(115), Sd.Byte.from_u32(105), Sd.Byte.from_u32(122), Sd.Byte.from_u32(101)], k), [None{}, None{}], u =>
    Copy.if(Sd.Name.is_eq([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(103), Sd.Byte.from_u32(101), Sd.Byte.from_u32(116), Sd.Byte.from_u32(46), Sd.Byte.from_u32(103), Sd.Byte.from_u32(111)], k), [None{}, None{}, Some{Nt.Num.u32{}}, Some{Nt.Num.u32{}}, None{}], u =>
      Copy.if(Sd.Name.is_eq([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(115), Sd.Byte.from_u32(119), Sd.Byte.from_u32(97), Sd.Byte.from_u32(112), Sd.Byte.from_u32(46), Sd.Byte.from_u32(103), Sd.Byte.from_u32(111)], k), [None{}, None{}, Some{Nt.Num.u32{}}, Some{Nt.Num.u32{}}, None{}, None{}], u => None{})))

# whether k is what a walk does on its way back: its frame. A copy is a walk only with this code in it
def Copy.back(+k: List<&2, Word(8n)>) -> Bool:
  Sd.Name.is_eq([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(115), Sd.Byte.from_u32(105), Sd.Byte.from_u32(122), Sd.Byte.from_u32(101), Sd.Byte.from_u32(46), Sd.Byte.from_u32(110), Sd.Byte.from_u32(111), Sd.Byte.from_u32(100), Sd.Byte.from_u32(101)], k) ||
    (Sd.Name.is_eq([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(115), Sd.Byte.from_u32(119), Sd.Byte.from_u32(97), Sd.Byte.from_u32(112), Sd.Byte.from_u32(46), Sd.Byte.from_u32(108), Sd.Byte.from_u32(111)], k) ||
      Sd.Name.is_eq([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(115), Sd.Byte.from_u32(119), Sd.Byte.from_u32(97), Sd.Byte.from_u32(112), Sd.Byte.from_u32(46), Sd.Byte.from_u32(104), Sd.Byte.from_u32(105)], k))

def Copy.is(k: List<&2, Word(8n)>) -> Bool:
  Maybe.is_some(&2, List<&2, Maybe<&2, Nt.Num>>, Copy.kinds(k))

def Body.rec.fit(ok: Bool, z: Nat, d: Cd.Def) -> Maybe<&2, Body>:
  match ok:
    case True{}:
      Some{Body.rec{z, d}}
    case False{}:
      None{}

# at most how much code of a def that calls itself goes in place of a call, and how large its
# term is
def Body.rec.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{Cfg.Inline{_, _, n, _}, _, _, _, _, _, _, _}:
      n

def Term.rec.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{Cfg.Inline{_, _, _, n}, _, _, _, _, _, _, _}:
      n

def Body.rec.of(~limits: Cfg.Limits, +d: Cd.Def) -> Maybe<&2, Body>:
  +z = Def.size(d)
  Body.rec.fit(Nat.is_le(z, Cfg.limit(~Body.rec.limit(limits))), z, d)

def Body.rec.if(~limits: Cfg.Limits, rec: Bool, d: Unit -> Cd.Def) -> Maybe<&2, Body>:
  match rec:
    case True{}:
      Body.rec.of(~limits, d(Unit{}))
    case False{}:
      None{}

# whether a part of t that runs names the def k
def Term.has(t: Bk.Term, +k: List<&2, Word(8n)>) -> Bool:
  match t:
    case Bk.Term.Ref{j}:
      Sd.Name.is_eq(j, k)
    case Bk.Term.Ann{x, _}:
      Term.has(x, k)
    case Bk.Term.Let{_, v, f}:
      Term.has(v, k) || Term.has(f, k)
    case Bk.Term.Min{a, b}:
      Term.has(a, k) || Term.has(b, k)
    case Bk.Term.Lam{_, f}:
      Term.has(f, k)
    case Bk.Term.App{_, f, x}:
      Term.has(f, k) || Term.has(x, k)
    case Bk.Term.Tup{_, a, b}:
      Term.has(a, k) || Term.has(b, k)
    case Bk.Term.Prj{h}:
      Term.has(h, k)
    case Bk.Term.Mat{_, h, m}:
      Term.has(h, k) || Term.has(m, k)
    case Bk.Term.Rwt{e, _, f}:
      Term.has(e, k) || Term.has(f, k)
    case _:
      False{}

# ok: the def goes in place of a call; else rec: it calls itself, and its term is small when that
# call counts as any other
def Body.pick(~limits: Cfg.Limits, ok: Bool, copy: Bool, rec: Unit -> Bool, d: Unit -> Cd.Def) -> Maybe<&2, Body>:
  match ok:
    case True{}:
      Body.of(~limits, copy, d(Unit{}))
    case False{}:
      Body.rec.if(~limits, rec(Unit{}), d)

# what goes in place of a call of the def d, when something can
def Def.body(~limits: Cfg.Limits, +d: Bk.Def, code: Bk.Def -> Cd.Def) -> Maybe<&2, Body>:
  match d:
    case Bk.Def{+k, +t, +v, +o}:
      +c = Copy.is(k)
      Body.const(Term.const(v, False{}), u => Body.pick(~limits, Bool.or(c, Nat.is_lt(0n, Term.left(v, k, Cfg.limit(~Term.limit(limits))))), c,
        u => Bool.and(Nat.is_lt(0n, Term.left(v, Nil{}, Cfg.limit(~Term.rec.limit(limits)))), Term.has(v, k)), z => code(Bk.Def{k, t, v, o})))

# Chains
#
# A chain looks into none of its arguments: it goes straight into a call. When one of the defs
# that it names is a loop, the work is in that def, and a chain in place of its call saves next
# to nothing. Then the call stays, so that all calls of the chain share one code.

def Term.is_call(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{_}:
      True{}
    case Bk.Term.App{_, f, _}:
      Term.is_call(f)
    case _:
      False{}

def Term.is_chain(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{_, f}:
      Term.is_chain(f)
    case Bk.Term.Ann{x, _}:
      Term.is_chain(x)
    case Bk.Term.Let{_, _, f}:
      Term.is_chain(f)
    case Bk.Term.App{_, f, _}:
      Term.is_call(f)
    case _:
      False{}

# Info.c of the def k with the body v; b: what goes in place of its calls
def Body.chain(b: Maybe<&2, Body>, v: Bk.Term, k: List<&2, Word(8n)>) -> Bool:
  match b:
    case Some{Body.rec{_, _}}:
      Term.has(v, k)
    case Some{_}:
      Term.is_chain(v)
    case None{}:
      Term.has(v, k)

# Results
# -------

def Info.of(+ds: List<&2, Bool>, w: Nat, +b: Maybe<&2, Body>, a: Maybe<&2, Arith>, v: Bk.Term, k: List<&2, Word(8n)>) -> Info:
  Info{ds, Nat.min(w, List.length(&2, Bool, ds)), b, a, Body.chain(b, v, k)}

# what is known of the def d. code: its naive code; p: the primitive that it is
def Def.info(~limits: Cfg.Limits, +d: Bk.Def, code: Bk.Def -> Cd.Def, p: Maybe<&2, Pm.Prim>) -> Info:
  match d:
    case Bk.Def{+k, +t, +v, +o}:
      Info.of(Def.args(Nv.Term.is_fun(v), v), Term.lams(v), Def.body(~limits, Bk.Def{k, t, v, o}, code), Maybe.bind(&2, Pm.Prim, Arith, p, q => Arith.of(q)), v, k)

def Info.args(i: Maybe<&2, Info>) -> List<&2, Bool>:
  match i:
    case Some{Info{ds, _, _, _, _}}:
      ds
    case None{}:
      Nil{}
