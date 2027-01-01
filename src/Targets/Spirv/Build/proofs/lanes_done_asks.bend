import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/like_flow.bend as Lf
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/together_step.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_done_like.bend as Dl

# What a turn leaves when it stops
# ================================
#
# As LEMMA turn of ./lanes_done_like.bend: m are the buffers of a way, u those that are there, and some words are free. A turn that begins with the status 0 runs on and leaves the status 0, or it stops. And behind it the status is 0, or it is 6 (the function
# of a jump is not there), or the turn asked the host: then the question, in the words 3 and 4, is the same in m and u. So a question is never one of the free words.
# The text of the turn says it (Flow of ../../Machine/proofs/like_flow.bend). Only `host` and a jump write the status with a number of their own. Each other write in control has an address that the turn computes, and two words side by side are written:
# if one of them were the word 0, the other one would be the word 1 or the last one, which no turn may write (Writes of ../../Machine/proofs/may_loose.bend).

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

def Bu() -> Data:
  Mm.Buffers

def Ts() -> Data:
  T.Touches()

# The state along the text
# ------------------------

# Goes: the machine runs, and the status is 0. Puts: the status is written. Stops: and Run is 0. Any: Goes or Stops
type How is Data:
  Goes{}
  Puts{}
  Stops{}
  Any{}
  Bad{}

# the word written last is the one of the variable w and c more
type Last is Data:
  No{}
  Spot{w: U32, c: U32}

# three, four: the words 3 and 4 are the same in both
type Now is Data:
  Now{how: How, three: Bool, four: Bool, last: Last}

def Add.is(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case _:
      False{}

def Var.of(x: Sh.Exp) -> Maybe<&2, U32>:
  match x:
    case Sh.Exp.var{w}:
      Some{w}
    case _:
      None{}

def Num.of(x: Sh.Exp) -> Maybe<&2, U32>:
  match x:
    case Sh.Exp.k{c}:
      Some{c}
    case _:
      None{}

def Last.op(add: Bool, x: Maybe<&2, U32>, y: Maybe<&2, U32>) -> Last:
  match add x y:
    case True{} Some{w} Some{c}:
      Spot{w, c}
    case _ _ _:
      No{}

def Last.of(y: Sh.Exp) -> Last:
  match y:
    case Sh.Exp.var{w}:
      Spot{w, 0}
    case Sh.Exp.op{o, x, z}:
      Last.op(Add.is(o), Var.of(x), Num.of(z))
    case _:
      No{}

def Last.is(l: Last, +w: U32, +c: U32) -> Bool:
  match l:
    case No{}:
      False{}
    case Spot{x, d}:
      U32.is_eq(x, w) && U32.is_eq(d, c)

def Last.drop(l: Last, +i: U32) -> Last:
  match l:
    case No{}:
      No{}
    case Spot{+w, +c}:
      Bool.pick(Last, U32.is_eq(i, w), No{}, Spot{w, c})

def Exp.is(e: Sh.Exp, +x: U32) -> Bool:
  match e:
    case Sh.Exp.k{y}:
      U32.is_eq(y, x)
    case _:
      False{}

def How.set(how: How, z: Bool) -> How:
  match how z:
    case Bad{} _:
      Bad{}
    case _ True{}:
      Stops{}
    case _ False{}:
      Bad{}

def clear(q: Now, +i: U32, e: Sh.Exp) -> Now:
  match q:
    case Now{+how, three, four, last}:
      Now{Bool.pick(How, U32.is_eq(i, Ma.Run()), How.set(how, Exp.is(e, 0)), how), three, four, Last.drop(last, i)}

def How.meet(a: How, b: How) -> How:
  match a b:
    case Goes{} Goes{}:
      Goes{}
    case Goes{} Stops{}:
      Any{}
    case Goes{} Any{}:
      Any{}
    case Stops{} Goes{}:
      Any{}
    case Stops{} Stops{}:
      Stops{}
    case Stops{} Any{}:
      Any{}
    case Any{} Goes{}:
      Any{}
    case Any{} Stops{}:
      Any{}
    case Any{} Any{}:
      Any{}
    case _ _:
      Bad{}

def meet(a: Now, b: Now) -> Now:
  match a b:
    case Now{h1, t1, f1, _} Now{h2, t2, f2, _}:
      Now{How.meet(h1, h2), t1 && t2, f1 && f2, No{}}

def Goes.is(how: How) -> Bool:
  match how:
    case Goes{}:
      True{}
    case _:
      False{}

# the word n of control gets e
def Word.put(q: Now, z: Bool, t: Bool, f: Bool, e: Sh.Exp) -> Maybe<&2, Now>:
  match q:
    case Now{+how, +three, +four, +last}:
      match z t f:
        case True{} _ _:
          Bool.pick(Maybe<&2, Now>, Goes.is(how) && (Exp.is(e, 6) || (three && four)), Some{Now{Puts{}, three, four, last}}, None{})
        case False{} True{} _:
          Some{Now{how, True{}, four, last}}
        case False{} False{} True{}:
          Some{Now{how, three, True{}, last}}
        case False{} False{} False{}:
          Some{Now{how, three, four, last}}

# the next write is in the word behind
def Then(+w: U32, +c: U32, d: Sh.Code) -> Bool:
  match d:
    case Sh.Code.put{b, y, _, _}:
      U32.is_eq(b, 0) && Last.is(Last.of(y), w, U32.add(c, 1))
    case _:
      False{}

# or the last one was in the word before
def Was(l: Last, +w: U32, +c: U32) -> Bool:
  match l:
    case No{}:
      False{}
    case Spot{x, +d}:
      U32.is_eq(x, w) && U32.is_eq(U32.add(d, 1), c)

def Spot.put(l: Last, q: Now, +d: Sh.Code) -> Maybe<&2, Now>:
  match l q:
    case No{} _:
      None{}
    case Spot{+w, +c} Now{how, three, four, +last}:
      Bool.pick(Maybe<&2, Now>, Then(w, c, d) || Was(last, w, c), Some{Now{how, three, four, Spot{w, c}}}, None{})

def Zero.put(y: Sh.Exp, q: Now, e: Sh.Exp, +d: Sh.Code) -> Maybe<&2, Now>:
  match y:
    case Sh.Exp.k{+n}:
      Word.put(q, U32.is_eq(n, 0), U32.is_eq(n, 3), U32.is_eq(n, 4), e)
    case +y0:
      Spot.put(Last.of(y0), q, d)

def Put.if(z: Bool, q: Now, y: Sh.Exp, e: Sh.Exp, +d: Sh.Code) -> Maybe<&2, Now>:
  match z:
    case True{}:
      Zero.put(y, q, e, d)
    case False{}:
      Some{q}

def puts(q: Now, +b: U32, y: Sh.Exp, e: Sh.Exp, d: Sh.Code) -> Maybe<&2, Now>:
  Put.if(U32.is_eq(b, 0), q, y, e, d)

def Begin() -> Now:
  Now{Goes{}, False{}, False{}, No{}}

def End() -> Now:
  Now{Any{}, False{}, False{}, No{}}

# Where an address points
# -----------------------

def Var(+vs: Vs(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Mu()}

def Ev(+y: Sh.Exp, +n: U32, +vs: Vs(), +m: Bu(), +v: U32) -> Data:
  {Me.Exp.eval(y, n, vs, m) == Some{v} : Mu()}

# the address v is the one that l names
def Means(l: Last, +vs: Vs(), +v: U32) -> Data:
  match l:
    case No{}:
      Unit
    case Spot{+w, +c}:
      Sigma<&2, &2, U32, x => K.P2(Var(vs, w, x), {v == U32.add(x, c) : U32})>

def add.of(o: Sh.Bin, h: Yes(Add.is(o))) -> {o == Sh.Bin.add{} : Sh.Bin}:
  match o h:
    case Sh.Bin.add{} h0:
      {==}
    case Sh.Bin.sub{} h0:
      K.ff({Sh.Bin.sub{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.mul{} h0:
      K.ff({Sh.Bin.mul{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.div{} h0:
      K.ff({Sh.Bin.div{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.mod{} h0:
      K.ff({Sh.Bin.mod{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.and{} h0:
      K.ff({Sh.Bin.and{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.or{} h0:
      K.ff({Sh.Bin.or{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.xor{} h0:
      K.ff({Sh.Bin.xor{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.shl{} h0:
      K.ff({Sh.Bin.shl{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.shr{} h0:
      K.ff({Sh.Bin.shr{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.eq{} h0:
      K.ff({Sh.Bin.eq{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.ne{} h0:
      K.ff({Sh.Bin.ne{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.lt{} h0:
      K.ff({Sh.Bin.lt{} == Sh.Bin.add{} : Sh.Bin}, h0)
    case Sh.Bin.ge{} h0:
      K.ff({Sh.Bin.ge{} == Sh.Bin.add{} : Sh.Bin}, h0)


def none.is(m: Mu()) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def none.some(-G: Type, -w: U32, h: {None{} == Some{w} : Mu()}) -> G:
  Empty.absurd(G, (%h : none.is(_); Unit{}))

def var.of(x: Sh.Exp, +w: U32, h: {Var.of(x) == Some{w} : Mu()}) -> {x == Sh.Exp.var{w} : Sh.Exp}:
  match x h:
    case Sh.Exp.k{+x} h0:
      none.some({Sh.Exp.k{x} == Sh.Exp.var{w} : Sh.Exp}, w, h0)
    case Sh.Exp.var{+i} +h0:
      Equal.cong(U32, Sh.Exp, z => Sh.Exp.var{z}, i, w, K.some.inj(U32, i, w, h0))
    case Sh.Exp.at{+b, +i} h0:
      none.some({Sh.Exp.at{b, i} == Sh.Exp.var{w} : Sh.Exp}, w, h0)
    case Sh.Exp.op{+o, +x, +z} h0:
      none.some({Sh.Exp.op{o, x, z} == Sh.Exp.var{w} : Sh.Exp}, w, h0)
    case Sh.Exp.ones{+x} h0:
      none.some({Sh.Exp.ones{x} == Sh.Exp.var{w} : Sh.Exp}, w, h0)
    case Sh.Exp.pick{+c, +x, +z} h0:
      none.some({Sh.Exp.pick{c, x, z} == Sh.Exp.var{w} : Sh.Exp}, w, h0)
    case Sh.Exp.lane{} h0:
      none.some({Sh.Exp.lane{} == Sh.Exp.var{w} : Sh.Exp}, w, h0)


def k.of(x: Sh.Exp, +w: U32, h: {Num.of(x) == Some{w} : Mu()}) -> {x == Sh.Exp.k{w} : Sh.Exp}:
  match x h:
    case Sh.Exp.k{+x} +h0:
      Equal.cong(U32, Sh.Exp, z => Sh.Exp.k{z}, x, w, K.some.inj(U32, x, w, h0))
    case Sh.Exp.var{+i} h0:
      none.some({Sh.Exp.var{i} == Sh.Exp.k{w} : Sh.Exp}, w, h0)
    case Sh.Exp.at{+b, +i} h0:
      none.some({Sh.Exp.at{b, i} == Sh.Exp.k{w} : Sh.Exp}, w, h0)
    case Sh.Exp.op{+o, +x, +z} h0:
      none.some({Sh.Exp.op{o, x, z} == Sh.Exp.k{w} : Sh.Exp}, w, h0)
    case Sh.Exp.ones{+x} h0:
      none.some({Sh.Exp.ones{x} == Sh.Exp.k{w} : Sh.Exp}, w, h0)
    case Sh.Exp.pick{+c, +x, +z} h0:
      none.some({Sh.Exp.pick{c, x, z} == Sh.Exp.k{w} : Sh.Exp}, w, h0)
    case Sh.Exp.lane{} h0:
      none.some({Sh.Exp.lane{} == Sh.Exp.k{w} : Sh.Exp}, w, h0)

def means.add(+w: U32, +c: U32, +n: U32, +vs: Vs(), +m: Bu(), +v: U32, a: Mu(), +ea: {Me.At(U32, vs, w, 0) == a : Mu()}, h: {Maybe.bind(&2, U32, U32, a, +a => Maybe.bind(&2, U32, U32, Some{c}, b => Me.Bin.eval(Sh.Bin.add{}, a, b))) == Some{v} : Mu()}) -> Means(Spot{w, c}, vs, v):
  match a:
    case None{}:
      none.some(Means(Spot{w, c}, vs, v), v, h)
    case Some{+x}:
      (x, (ea, Equal.sym(U32, U32.add(x, c), v, K.some.inj(U32, U32.add(x, c), v, h))))

def means.op(add: Bool, a: Mu(), b: Mu(), +o: Sh.Bin, +x: Sh.Exp, +z: Sh.Exp, +eo: {Add.is(o) == add : Bool}, +ex: {Var.of(x) == a : Mu()}, +ez: {Num.of(z) == b : Mu()}, +n: U32, +vs: Vs(), +m: Bu(), +v: U32, h: Ev(Sh.Exp.op{o, x, z}, n, vs, m, v)) -> Means(Last.op(add, a, b), vs, v):
  match add a b:
    case True{} Some{+w} Some{+c}:
      means.add(w, c, n, vs, m, v, Me.At(U32, vs, w, 0), {==}, (%k.of(z, c, ez) : Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{w}, _}, n, vs, m, v); (%var.of(x, w, ex) : Ev(Sh.Exp.op{Sh.Bin.add{}, _, z}, n, vs, m, v); (%add.of(o, eo) : Ev(Sh.Exp.op{_, x, z}, n, vs, m, v); h))))
    case True{} Some{_} None{}:
      Unit{}
    case True{} None{} _:
      Unit{}
    case False{} _ _:
      Unit{}

def means(y: Sh.Exp, +n: U32, +vs: Vs(), +m: Bu(), +v: U32, h: Ev(y, n, vs, m, v)) -> Means(Last.of(y), vs, v):
  match y:
    case Sh.Exp.k{+x}:
      Unit{}
    case Sh.Exp.var{+i}:
      (v, (h, Equal.sym(U32, U32.add(v, 0), v, Gr.zero(v))))
    case Sh.Exp.at{+b, +i}:
      Unit{}
    case Sh.Exp.op{+o, +x, +z}:
      means.op(Add.is(o), Var.of(x), Num.of(z), o, x, z, {==}, {==}, {==}, n, vs, m, v, h)
    case Sh.Exp.ones{+x}:
      Unit{}
    case Sh.Exp.pick{+c, +x, +z}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}

# and the other way: the variable of l has the value x
def Has(l: Last, +r: Mu(), +vs: Vs(), +x: U32) -> Type:
  match l:
    case No{}:
      Unit
    case Spot{+w, +c}:
      Var(vs, w, x) -> {r == Some{U32.add(x, c)} : Mu()}

def has.op(add: Bool, a: Mu(), b: Mu(), +o: Sh.Bin, +x: Sh.Exp, +z: Sh.Exp, +eo: {Add.is(o) == add : Bool}, +ex: {Var.of(x) == a : Mu()}, +ez: {Num.of(z) == b : Mu()}, +n: U32, +vs: Vs(), +m: Bu(), +v: U32) -> Has(Last.op(add, a, b), Me.Exp.eval(Sh.Exp.op{o, x, z}, n, vs, m), vs, v):
  match add a b:
    case True{} Some{+w} Some{+c}:
      +e => (%Equal.sym(Sh.Exp, z, Sh.Exp.k{c}, k.of(z, c, ez)) : Ev(Sh.Exp.op{o, x, _}, n, vs, m, U32.add(v, c)); (%Equal.sym(Sh.Exp, x, Sh.Exp.var{w}, var.of(x, w, ex)) : Ev(Sh.Exp.op{o, _, Sh.Exp.k{c}}, n, vs, m, U32.add(v, c));
        (%Equal.sym(Sh.Bin, o, Sh.Bin.add{}, add.of(o, eo)) : Ev(Sh.Exp.op{_, Sh.Exp.var{w}, Sh.Exp.k{c}}, n, vs, m, U32.add(v, c));
          (%Equal.sym(Mu(), Me.At(U32, vs, w, 0), Some{v}, e) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Some{c}, b => Me.Bin.eval(Sh.Bin.add{}, a, b))) == Some{U32.add(v, c)} : Mu()}; {==}))))
    case True{} Some{_} None{}:
      Unit{}
    case True{} None{} _:
      Unit{}
    case False{} _ _:
      Unit{}

def has(y: Sh.Exp, +n: U32, +vs: Vs(), +m: Bu(), +v: U32) -> Has(Last.of(y), Me.Exp.eval(y, n, vs, m), vs, v):
  match y:
    case Sh.Exp.k{+x}:
      Unit{}
    case Sh.Exp.var{+i}:
      e => (%Equal.sym(U32, U32.add(v, 0), v, Gr.zero(v)) : {Me.At(U32, vs, i, 0) == Some{_} : Mu()}; e)
    case Sh.Exp.at{+b, +i}:
      Unit{}
    case Sh.Exp.op{+o, +x, +z}:
      has.op(Add.is(o), Var.of(x), Num.of(z), o, x, z, {==}, {==}, {==}, n, vs, m, v)
    case Sh.Exp.ones{+x}:
      Unit{}
    case Sh.Exp.pick{+c, +x, +z}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}

# The word 0 is not the one
# -------------------------

def Writes(+two: U32, +i: U32) -> Data:
  Yes(Fi.Writes(two, i))

def may.at(ts: Ts(), +two: U32, +t: T.Touch, g: St.In(t, ts), +h: Yes(Fi.Touches.may(two, ts))) -> Yes(Fi.Touch.may(two, t)):
  match ts g:
    case Nil{} e:
      Empty.absurd(Yes(Fi.Touch.may(two, t)), e)
    case Con{+x, +rest} Inl{e}:
      K.and.l(Fi.Touch.may(two, t), Fi.Touches.may(two, rest), (%Equal.sym(T.Touch, t, x, e) : Yes(Fi.Touch.may(two, _) && Fi.Touches.may(two, rest)); h))
    case Con{+x, +rest} Inr{g1}:
      may.at(rest, two, t, g1, K.and.r(Fi.Touch.may(two, x), Fi.Touches.may(two, rest), h))

def ones.most(b: Bool) -> Yes(Cmp.is_le(Bool.pick(Cmp, b, EQ{}, LT{}))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ones.le(e: U32) -> Yes(U32.is_le(e, 4294967295)):
  match e:
    case U32{+w}:
      (%Equal.sym(Cmp, Word.cmp(Nu.n32(), w, Wd.ones(Nu.n32())), Bool.pick(Cmp, Nm.full(Nu.n32(), w), EQ{}, LT{}), Q.lt.ones(Nu.n32(), w)) : Yes(Cmp.is_le(_)); ones.most(Nm.full(Nu.n32(), w)))

# no word is behind the last one
def last.not(z: Bool, +e: U32, +h: {U32.is_lt(4294967295, e) == z : Bool}) -> {z == False{} : Bool}:
  match z:
    case True{}:
      K.ff({True{} == False{} : Bool}, Q.lt.le.trans(4294967295, e, 4294967295, h, ones.le(e)))
    case False{}:
      {==}

def last.out(+two: U32, -G: Type, h: Writes(two, 4294967295)) -> G:
  K.ff(G, (%last.not(U32.is_lt(4294967295, Ls.End(two)), Ls.End(two), {==}) : Yes(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2], 4294967295)) && (U32.is_lt(4294967295, 128) || _)); h))

# the word behind it is written too
def first.if(z: Bool, +v: U32, +two: U32, +e: {U32.is_eq(v, 0) == z : Bool}, +h: Writes(two, U32.add(v, 1))) -> {z == False{} : Bool}:
  match z:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%Q.eq.of(v, 0, e) : Writes(two, U32.add(_, 1)); h))
    case False{}:
      {==}

# or the word before it
def second.if(z: Bool, +p: U32, +two: U32, +e: {U32.is_eq(U32.add(p, 1), 0) == z : Bool}, +h: Writes(two, p)) -> {z == False{} : Bool}:
  match z:
    case True{}:
      last.out(two, {True{} == False{} : Bool}, (%Gr.cancel(p, 4294967295, 1, Q.eq.of(U32.add(p, 1), 0, e)) : Writes(two, _); h))
    case False{}:
      {==}

# What the state says
# -------------------

def Eqs(+m: Bu(), +u: Bu(), +n: U32) -> Data:
  {Me.Read(m, 0, n) == Me.Read(u, 0, n) : Mu()}

def If(b: Bool, A: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      Unit

# r: the variable Run. w: the word 0
def Runs(+r: Mu(), +w: Mu()) -> Data:
  K.P2({r == Some{1} : Mu()}, {w == Some{0} : Mu()})

def How.of(how: How, +r: Mu(), +w: Mu()) -> Data:
  match how:
    case Goes{}:
      Runs(r, w)
    case Puts{}:
      Sigma<&2, &2, U32, x => {r == Some{x} : Mu()}>
    case Stops{}:
      {r == Some{0} : Mu()}
    case Any{}:
      Sa.Alt(Runs(r, w), {r == Some{0} : Mu()})
    case Bad{}:
      Unit

def Asked(+w: Mu(), +m: Bu(), +u: Bu()) -> Data:
  Sa.Alt(Sa.Alt({w == Some{0} : Mu()}, {w == Some{6} : Mu()}), K.P2(Eqs(m, u, 3), Eqs(m, u, 4)))

def Last.at(l: Last, +vs: Vs(), +two: U32) -> Data:
  match l:
    case No{}:
      Unit
    case Spot{+w, +c}:
      Sigma<&2, &2, U32, x => K.P2(Var(vs, w, x), Writes(two, U32.add(x, c)))>

def Parts(+how: How, +three: Bool, +four: Bool, +last: Last, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu()) -> Data:
  K.P2(How.of(how, Me.At(U32, vs, Ma.Run(), 0), Me.Read(m, 0, 0)), K.P2(K.P2(If(three, Eqs(m, u, 3)), If(four, Eqs(m, u, 4))), K.P2(Asked(Me.Read(m, 0, 0), m, u), Last.at(last, vs, two))))

def Body(q: Now, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu()) -> Data:
  match q:
    case Now{+how, +three, +four, +last}:
      Parts(how, three, four, last, two, vs, m, u)

def After(r: Maybe<&2, Now>, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu()) -> Data:
  match r:
    case None{}:
      Unit
    case Some{q}:
      Body(q, two, vs, m, u)

# One write in both
# -----------------

def Wr(+m: Bu(), +b: U32, +v: U32, +x: U32, +z: Bu()) -> Data:
  {Me.Write(m, b, v, x) == Some{z} : Sa.Mb()}

def eqs.here(c: Bool, d: Bool, +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +n: U32, +ec: {U32.is_eq(0, b) == c : Bool}, +ed: {U32.is_eq(n, v) == d : Bool}, e: {W.Apart(b, v, 0, n) == False{} : Bool}, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y)) -> Eqs(z, y, n):
  match c d:
    case True{} True{}:
      %Equal.sym(U32, 0, b, Q.eq.of(0, b, ec)) : {Me.Read(z, _, n) == Me.Read(y, _, n) : Mu()}
      %Equal.sym(U32, n, v, Q.eq.of(n, v, ed)) : {Me.Read(z, b, _) == Me.Read(y, b, _) : Mu()}
      Equal.trans(Mu(), Me.Read(z, b, v), Some{x}, Me.Read(y, b, v), W.there(m, b, v, x, z, h), Equal.sym(Mu(), Me.Read(y, b, v), Some{x}, W.there(u, b, v, x, y, g)))
    case False{} _:
      K.ft(Eqs(z, y, n), (%ec : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(n, v))) == False{} : Bool}; e))
    case True{} False{}:
      K.ft(Eqs(z, y, n), Equal.trans(Bool, True{}, Bool.or(Bool.not(U32.is_eq(0, b)), True{}), False{}, Equal.sym(Bool, Bool.or(Bool.not(U32.is_eq(0, b)), True{}), True{}, K.or.t(Bool.not(U32.is_eq(0, b)))), (%ed : {Bool.or(Bool.not(U32.is_eq(0, b)), Bool.not(_)) == False{} : Bool}; e)))

def eqs.if(c: Bool, +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +n: U32, +e: {W.Apart(b, v, 0, n) == c : Bool}, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), a: Eqs(m, u, n)) -> Eqs(z, y, n):
  match c:
    case True{}:
      Equal.trans(Mu(), Me.Read(z, 0, n), Me.Read(m, 0, n), Me.Read(y, 0, n), W.other(m, b, v, x, z, 0, n, h, e),
        Equal.trans(Mu(), Me.Read(m, 0, n), Me.Read(u, 0, n), Me.Read(y, 0, n), a, Equal.sym(Mu(), Me.Read(y, 0, n), Me.Read(u, 0, n), W.other(u, b, v, x, y, 0, n, g, e))))
    case False{}:
      eqs.here(U32.is_eq(0, b), U32.is_eq(n, v), m, u, z, y, b, v, x, n, {==}, {==}, e, h, g)

def eqs(+m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +n: U32, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), a: Eqs(m, u, n)) -> Eqs(z, y, n):
  eqs.if(W.Apart(b, v, 0, n), m, u, z, y, b, v, x, n, {==}, h, g, a)

def eqs.set(+m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +x: U32, +n: U32, +h: Wr(m, 0, n, x, z), +g: Wr(u, 0, n, x, y)) -> Eqs(z, y, n):
  Equal.trans(Mu(), Me.Read(z, 0, n), Some{x}, Me.Read(y, 0, n), W.there(m, 0, n, x, z, h), Equal.sym(Mu(), Me.Read(y, 0, n), Some{x}, W.there(u, 0, n, x, y, g)))

def if.eqs(c: Bool, +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +n: U32, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), a: If(c, Eqs(m, u, n))) -> If(c, Eqs(z, y, n)):
  match c:
    case True{}:
      eqs(m, u, z, y, b, v, x, n, h, g, a)
    case False{}:
      a

def asked.keep(+w: Mu(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), a: Asked(w, m, u)) -> Asked(w, z, y):
  match a:
    case Inl{p}:
      Inl{p}
    case Inr{Tuple{p, q}}:
      Inr{(eqs(m, u, z, y, b, v, x, 3, h, g, p), eqs(m, u, z, y, b, v, x, 4, h, g, q))}

def flags(+three: Bool, +four: Bool, +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), a: K.P2(If(three, Eqs(m, u, 3)), If(four, Eqs(m, u, 4)))) -> K.P2(If(three, Eqs(z, y, 3)), If(four, Eqs(z, y, 4))):
  (a3, a4) = a
  (if.eqs(three, m, u, z, y, b, v, x, 3, h, g, a3), if.eqs(four, m, u, z, y, b, v, x, 4, h, g, a4))

# a write that is not in the word 0
def keep(+how: How, +three: Bool, +four: Bool, +last: Last, +new: Last, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), +ap: {W.Apart(b, v, 0, 0) == True{} : Bool}, l: Last.at(new, vs, two), a: Parts(how, three, four, last, two, vs, m, u)) -> Parts(how, three, four, new, two, vs, z, y):
  (ho, a1) = a
  (fl, a2) = a1
  (wo, _) = a2
  +e = Equal.sym(Mu(), Me.Read(z, 0, 0), Me.Read(m, 0, 0), W.other(m, b, v, x, z, 0, 0, h, ap))
  ((%e : How.of(how, Me.At(U32, vs, Ma.Run(), 0), _); ho), (flags(three, four, m, u, z, y, b, v, x, h, g, fl), ((%e : Asked(_, z, y); asked.keep(Me.Read(m, 0, 0), m, u, z, y, b, v, x, h, g, wo)), l)))

def last.at(+how: How, +three: Bool, +four: Bool, +last: Last, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu(), a: Parts(how, three, four, last, two, vs, m, u)) -> Last.at(last, vs, two):
  (_, a1) = a
  (_, a2) = a1
  (_, l) = a2
  l

def apart.other(+b: U32, +v: U32, +e: {U32.is_eq(b, 0) == False{} : Bool}) -> {W.Apart(b, v, 0, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(0, b), False{}, Q.eq.sym(b, 0, False{}, e)) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(0, v))) == True{} : Bool}
  {==}

def apart.zero(+v: U32, +e: {U32.is_eq(v, 0) == False{} : Bool}) -> {W.Apart(0, v, 0, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(0, v), False{}, Q.eq.sym(v, 0, False{}, e)) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}
  {==}

# A literal address
# -----------------

def exp.is(e: Sh.Exp, +k: U32, +n: U32, +vs: Vs(), +m: Bu(), +x: U32, h: Yes(Exp.is(e, k)), ev: Ev(e, n, vs, m, x)) -> {x == k : U32}:
  match e h ev:
    case Sh.Exp.k{+c} h0 ev0:
      Equal.trans(U32, x, c, k, Equal.sym(U32, c, x, K.some.inj(U32, c, x, ev0)), Q.eq.of(c, k, h0))
    case Sh.Exp.var{_} h0 _:
      K.ff({x == k : U32}, h0)
    case Sh.Exp.at{_, _} h0 _:
      K.ff({x == k : U32}, h0)
    case Sh.Exp.op{_, _, _} h0 _:
      K.ff({x == k : U32}, h0)
    case Sh.Exp.ones{_} h0 _:
      K.ff({x == k : U32}, h0)
    case Sh.Exp.pick{_, _, _} h0 _:
      K.ff({x == k : U32}, h0)
    case Sh.Exp.lane{} h0 _:
      K.ff({x == k : U32}, h0)

# the status is written: with 6, or behind the question
def status(+six: Bool, +e: Sh.Exp, +es: {Exp.is(e, 6) == six : Bool}, +three: Bool, +four: Bool, +c: Yes(six || (three && four)), +n: U32, +vs: Vs(), +k: Bu(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +x: U32, ev: Ev(e, n, vs, k, x), +h: Wr(m, 0, 0, x, z), +g: Wr(u, 0, 0, x, y), a: K.P2(If(three, Eqs(m, u, 3)), If(four, Eqs(m, u, 4)))) -> Asked(Me.Read(z, 0, 0), z, y):
  match six three four a:
    case True{} _ _ _:
      Inl{Inr{(%exp.is(e, 6, n, vs, k, x, es, ev) : {Me.Read(z, 0, 0) == Some{_} : Mu()}; W.there(m, 0, 0, x, z, h))}}
    case False{} True{} True{} Tuple{p, q}:
      Inr{(eqs(m, u, z, y, 0, 0, x, 3, h, g, p), eqs(m, u, z, y, 0, 0, x, 4, h, g, q))}
    case False{} True{} False{} _:
      K.ff(Asked(Me.Read(z, 0, 0), z, y), c)
    case False{} False{} _ _:
      K.ff(Asked(Me.Read(z, 0, 0), z, y), c)

def zero.at(c: Bool, how: How, +three: Bool, +four: Bool, +last: Last, +e: Sh.Exp, +ec: {(Goes.is(how) && (Exp.is(e, 6) || (three && four))) == c : Bool}, +n: U32, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +x: U32, ev: Ev(e, n, vs, m, x), +h: Wr(m, 0, 0, x, z), +g: Wr(u, 0, 0, x, y), +a: Parts(how, three, four, last, two, vs, m, u)) ->
  After(Bool.pick(Maybe<&2, Now>, c, Some{Now{Puts{}, three, four, last}}, None{}), two, vs, z, y):
  match c how:
    case False{} _:
      Unit{}
    case True{} Goes{}:
      (r, a1) = a
      (r0, _) = r
      (+fl, a2) = a1
      (_, l) = a2
      ((1, r0), (flags(three, four, m, u, z, y, 0, 0, x, h, g, fl), (status(Exp.is(e, 6), e, {==}, three, four, ec, n, vs, m, m, u, z, y, x, ev, h, g, fl), l)))
    case True{} Puts{}:
      K.ff(Parts(Puts{}, three, four, last, two, vs, z, y), ec)
    case True{} Stops{}:
      K.ff(Parts(Puts{}, three, four, last, two, vs, z, y), ec)
    case True{} Any{}:
      K.ff(Parts(Puts{}, three, four, last, two, vs, z, y), ec)
    case True{} Bad{}:
      K.ff(Parts(Puts{}, three, four, last, two, vs, z, y), ec)

def set.three(+how: How, +three: Bool, +four: Bool, +last: Last, +two: U32, +vs: Vs(), +z: Bu(), +y: Bu(), e: Eqs(z, y, 3), a: Parts(how, three, four, last, two, vs, z, y)) -> Parts(how, True{}, four, last, two, vs, z, y):
  (ho, a1) = a
  (fl, a2) = a1
  (_, f4) = fl
  (ho, ((e, f4), a2))

def set.four(+how: How, +three: Bool, +four: Bool, +last: Last, +two: U32, +vs: Vs(), +z: Bu(), +y: Bu(), e: Eqs(z, y, 4), a: Parts(how, three, four, last, two, vs, z, y)) -> Parts(how, three, True{}, last, two, vs, z, y):
  (ho, a1) = a
  (fl, a2) = a1
  (f3, _) = fl
  (ho, ((f3, e), a2))

def literal(t0: Bool, t3: Bool, t4: Bool, +v: U32, +e0: {U32.is_eq(v, 0) == t0 : Bool}, +e3: {U32.is_eq(v, 3) == t3 : Bool}, +e4: {U32.is_eq(v, 4) == t4 : Bool}, +how: How, +three: Bool, +four: Bool, +last: Last, +e: Sh.Exp, +n: U32, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +x: U32, +ev: Ev(e, n, vs, m, x), +h: Wr(m, 0, v, x, z), +g: Wr(u, 0, v, x, y), +a: Parts(how, three, four, last, two, vs, m, u)) ->
  After(Word.put(Now{how, three, four, last}, t0, t3, t4, e), two, vs, z, y):
  match t0 t3 t4:
    case True{} _ _:
      zero.at(Goes.is(how) && (Exp.is(e, 6) || (three && four)), how, three, four, last, e, {==}, n, two, vs, m, u, z, y, x, ev, (%Q.eq.of(v, 0, e0) : Wr(m, 0, _, x, z); h), (%Q.eq.of(v, 0, e0) : Wr(u, 0, _, x, y); g), a)
    case False{} True{} _:
      set.three(how, three, four, last, two, vs, z, y, eqs.set(m, u, z, y, x, 3, (%Q.eq.of(v, 3, e3) : Wr(m, 0, _, x, z); h), (%Q.eq.of(v, 3, e3) : Wr(u, 0, _, x, y); g)),
        keep(how, three, four, last, last, two, vs, m, u, z, y, 0, v, x, h, g, apart.zero(v, e0), last.at(how, three, four, last, two, vs, m, u, a), a))
    case False{} False{} True{}:
      set.four(how, three, four, last, two, vs, z, y, eqs.set(m, u, z, y, x, 4, (%Q.eq.of(v, 4, e4) : Wr(m, 0, _, x, z); h), (%Q.eq.of(v, 4, e4) : Wr(u, 0, _, x, y); g)),
        keep(how, three, four, last, last, two, vs, m, u, z, y, 0, v, x, h, g, apart.zero(v, e0), last.at(how, three, four, last, two, vs, m, u, a), a))
    case False{} False{} False{}:
      keep(how, three, four, last, last, two, vs, m, u, z, y, 0, v, x, h, g, apart.zero(v, e0), last.at(how, three, four, last, two, vs, m, u, a), a)

# An address that the turn computes
# ---------------------------------

def is.at(l: Last, +w: U32, +c: U32, +r: Mu(), +vs: Vs(), +x: U32, +h: Yes(Last.is(l, w, c)), f: Has(l, r, vs, x), +e: Var(vs, w, x)) -> {r == Some{U32.add(x, c)} : Mu()}:
  match l f:
    case No{} _:
      K.ff({r == Some{U32.add(x, c)} : Mu()}, h)
    case Spot{+w2, +c2} f0:
      (%Q.eq.of(c2, c, K.and.r(U32.is_eq(w2, w), U32.is_eq(c2, c), h)) : {r == Some{U32.add(x, _)} : Mu()}; f0((%Equal.sym(U32, w2, w, Q.eq.of(w2, w, K.and.l(U32.is_eq(w2, w), U32.is_eq(c2, c), h))) : Var(vs, _, x); e)))

def then.may(+d: Sh.Code, +w: U32, +c: U32, +n: U32, +k: U32, +i: U32, +vs: Vs(), +z: Bu(), +x: U32, +ts: Ts(), +two: U32, +t: Yes(Then(w, c, d)), +e: Var(vs, w, x), s: Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts), +my: Yes(Fi.Touches.may(two, ts))) -> Writes(two, U32.add(x, U32.add(c, 1))):
  match d:
    case Sh.Code.put{+b, +y, +e1, +d1}:
      +j = U32.add(x, U32.add(c, 1))
      +ej = is.at(Last.of(y), w, U32.add(c, 1), Me.Exp.eval(y, n, vs, z), vs, x, K.and.r(U32.is_eq(b, 0), Last.is(Last.of(y), w, U32.add(c, 1)), t), has(y, n, vs, z, x), e)
      i1 = K.p2.fst(St.In(T.Touch{True{}, b, j}, ts), Xt.Subs(T.Next(Me.Exp.eval(e1, n, vs, z), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(z, b, j, x)), ws => cs => T.Code.touches(d1, n, k, i, ws, cs))), ts), Xt.subs.next(Me.Exp.eval(y, n, vs, z), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e1, n, vs, z), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(z, b, j, x)), ws => cs => T.Code.touches(d1, n, k, i, ws, cs)))}, j, ts,
        Xt.subs.r(T.Exp.touches(e1, n, vs, z), T.Next(Me.Exp.eval(y, n, vs, z), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e1, n, vs, z), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(z, b, j, x)), ws => cs => T.Code.touches(d1, n, k, i, ws, cs)))}), ts,
          Xt.subs.r(T.Exp.touches(y, n, vs, z), T.Both(T.Exp.touches(e1, n, vs, z), T.Next(Me.Exp.eval(y, n, vs, z), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e1, n, vs, z), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(z, b, j, x)), ws => cs => T.Code.touches(d1, n, k, i, ws, cs)))})), ts, s)), ej))
      (%Q.eq.of(b, 0, K.and.l(U32.is_eq(b, 0), Last.is(Last.of(y), w, U32.add(c, 1)), t)) : Yes(Bool.not(U32.is_eq(_, 0)) || Fi.Writes(two, j)); may.at(ts, two, T.Touch{True{}, b, j}, i1, my))
    case Sh.Code.end{}:
      K.ff(Writes(two, U32.add(x, U32.add(c, 1))), t)
    case Sh.Code.set{_, _, _}:
      K.ff(Writes(two, U32.add(x, U32.add(c, 1))), t)
    case Sh.Code.if{_, _, _, _}:
      K.ff(Writes(two, U32.add(x, U32.add(c, 1))), t)
    case Sh.Code.switch{_, _, _}:
      K.ff(Writes(two, U32.add(x, U32.add(c, 1))), t)
    case Sh.Code.case{_, _}:
      K.ff(Writes(two, U32.add(x, U32.add(c, 1))), t)

def NotZero(+v: U32) -> Data:
  {U32.is_eq(v, 0) == False{} : Bool}

def behind(+v: U32, +x: U32, +c: U32, +two: U32, +e: {v == U32.add(x, c) : U32}, h: Writes(two, U32.add(x, U32.add(c, 1)))) -> NotZero(v):
  first.if(U32.is_eq(v, 0), v, two, {==}, (%Equal.sym(U32, v, U32.add(x, c), e) : Writes(two, U32.add(_, 1)); (%Equal.sym(U32, U32.add(U32.add(x, c), 1), U32.add(x, U32.add(c, 1)), Gr.assoc(x, c, 1)) : Writes(two, _); h)))

def before(l: Last, +v: U32, +w: U32, +x: U32, +c: U32, +two: U32, +vs: Vs(), +e: {v == U32.add(x, c) : U32}, +ex: Var(vs, w, x), +h: Yes(Was(l, w, c)), a: Last.at(l, vs, two)) -> NotZero(v):
  match l a:
    case No{} _:
      K.ff(NotZero(v), h)
    case Spot{+w2, +d} Tuple{+x2, Tuple{e2, m}}:
      +ew = Q.eq.of(w2, w, K.and.l(U32.is_eq(w2, w), U32.is_eq(U32.add(d, 1), c), h))
      +ec = Q.eq.of(U32.add(d, 1), c, K.and.r(U32.is_eq(w2, w), U32.is_eq(U32.add(d, 1), c), h))
      +e3 = K.some.inj(U32, x2, x, Equal.trans(Mu(), Some{x2}, Me.At(U32, vs, w, 0), Some{x}, Equal.sym(Mu(), Me.At(U32, vs, w, 0), Some{x2}, (%ew : Var(vs, _, x2); e2)), ex))
      (%Equal.sym(U32, v, U32.add(x, c), e) : NotZero(_); (%ec : NotZero(U32.add(x, _)); (%Gr.assoc(x, d, 1) : NotZero(_); second.if(U32.is_eq(U32.add(U32.add(x, d), 1), 0), U32.add(x, d), two, {==}, (%e3 : Writes(two, U32.add(_, d)); m)))))

def computed.not(t: Bool, +l: Last, +v: U32, +w: U32, +x: U32, +c: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +two: U32, +vs: Vs(), +z: Bu(), +ts: Ts(), +et: {Then(w, c, d) == t : Bool}, +e: {v == U32.add(x, c) : U32}, +ex: Var(vs, w, x), h: Yes(t || Was(l, w, c)), a: Last.at(l, vs, two), s: Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts), +my: Yes(Fi.Touches.may(two, ts))) -> NotZero(v):
  match t:
    case True{}:
      behind(v, x, c, two, e, then.may(d, w, c, n, k, i, vs, z, x, ts, two, et, ex, s, my))
    case False{}:
      before(l, v, w, x, c, two, vs, e, ex, h, a)

def computed.if(b: Bool, +how: How, +three: Bool, +four: Bool, +last: Last, +v: U32, +w: U32, +x: U32, +c: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +x1: U32, +ts: Ts(), +eb: {(Then(w, c, d) || Was(last, w, c)) == b : Bool}, +e: {v == U32.add(x, c) : U32}, +ex: Var(vs, w, x), +h: Wr(m, 0, v, x1, z), +g: Wr(u, 0, v, x1, y), +a: Parts(how, three, four, last, two, vs, m, u), s: Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts), +my: Yes(Fi.Touches.may(two, ts)), wr: Writes(two, v)) ->
  After(Bool.pick(Maybe<&2, Now>, b, Some{Now{how, three, four, Spot{w, c}}}, None{}), two, vs, z, y):
  match b:
    case True{}:
      keep(how, three, four, last, Spot{w, c}, two, vs, m, u, z, y, 0, v, x1, h, g, apart.zero(v, computed.not(Then(w, c, d), last, v, w, x, c, d, n, k, i, two, vs, z, ts, {==}, e, ex, eb, last.at(how, three, four, last, two, vs, m, u, a), s, my)), (x, (ex, (%e : Writes(two, _); wr))), a)
    case False{}:
      Unit{}

def computed(l: Last, +how: How, +three: Bool, +four: Bool, +last: Last, +v: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +x1: U32, +ts: Ts(), me: Means(l, vs, v), +h: Wr(m, 0, v, x1, z), +g: Wr(u, 0, v, x1, y), +a: Parts(how, three, four, last, two, vs, m, u), s: Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts), +my: Yes(Fi.Touches.may(two, ts)), wr: Writes(two, v)) ->
  After(Spot.put(l, Now{how, three, four, last}, d), two, vs, z, y):
  match l me:
    case No{} _:
      Unit{}
    case Spot{+w, +c} Tuple{+x, Tuple{+ex, +e}}:
      computed.if(Then(w, c, d) || Was(last, w, c), how, three, four, last, v, w, x, c, d, n, k, i, two, vs, m, u, z, y, x1, ts, {==}, e, ex, h, g, a, s, my, wr)

# Each write
# ----------

def zero.put(yy: Sh.Exp, +how: How, +three: Bool, +four: Bool, +last: Last, +e: Sh.Exp, +v: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +x: U32, +ts: Ts(), +ey: Ev(yy, n, vs, m, v), +ev: Ev(e, n, vs, m, x), +h: Wr(m, 0, v, x, z), +g: Wr(u, 0, v, x, y), +a: Parts(how, three, four, last, two, vs, m, u), s: Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts), +my: Yes(Fi.Touches.may(two, ts)), wr: Writes(two, v)) ->
  After(Zero.put(yy, Now{how, three, four, last}, e, d), two, vs, z, y):
  match yy:
    case Sh.Exp.k{+c}:
      (%Equal.sym(U32, c, v, K.some.inj(U32, c, v, ey)) : After(Word.put(Now{how, three, four, last}, U32.is_eq(_, 0), U32.is_eq(_, 3), U32.is_eq(_, 4), e), two, vs, z, y);
        literal(U32.is_eq(v, 0), U32.is_eq(v, 3), U32.is_eq(v, 4), v, {==}, {==}, {==}, how, three, four, last, e, n, two, vs, m, u, z, y, x, ev, h, g, a))
    case Sh.Exp.var{+j}:
      computed(Last.of(Sh.Exp.var{j}), how, three, four, last, v, d, n, k, i, two, vs, m, u, z, y, x, ts, means(Sh.Exp.var{j}, n, vs, m, v, ey), h, g, a, s, my, wr)
    case Sh.Exp.at{+b, +j}:
      computed(Last.of(Sh.Exp.at{b, j}), how, three, four, last, v, d, n, k, i, two, vs, m, u, z, y, x, ts, means(Sh.Exp.at{b, j}, n, vs, m, v, ey), h, g, a, s, my, wr)
    case Sh.Exp.op{+o, +x0, +z0}:
      computed(Last.of(Sh.Exp.op{o, x0, z0}), how, three, four, last, v, d, n, k, i, two, vs, m, u, z, y, x, ts, means(Sh.Exp.op{o, x0, z0}, n, vs, m, v, ey), h, g, a, s, my, wr)
    case Sh.Exp.ones{+x0}:
      computed(Last.of(Sh.Exp.ones{x0}), how, three, four, last, v, d, n, k, i, two, vs, m, u, z, y, x, ts, means(Sh.Exp.ones{x0}, n, vs, m, v, ey), h, g, a, s, my, wr)
    case Sh.Exp.pick{+c, +x0, +z0}:
      computed(Last.of(Sh.Exp.pick{c, x0, z0}), how, three, four, last, v, d, n, k, i, two, vs, m, u, z, y, x, ts, means(Sh.Exp.pick{c, x0, z0}, n, vs, m, v, ey), h, g, a, s, my, wr)
    case Sh.Exp.lane{}:
      computed(Last.of(Sh.Exp.lane{}), how, three, four, last, v, d, n, k, i, two, vs, m, u, z, y, x, ts, means(Sh.Exp.lane{}, n, vs, m, v, ey), h, g, a, s, my, wr)

def put.if(t: Bool, q: Now, +b: U32, +yy: Sh.Exp, +e: Sh.Exp, +v: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +x: U32, +ts: Ts(), +et: {U32.is_eq(b, 0) == t : Bool}, +ey: Ev(yy, n, vs, m, v), +ev: Ev(e, n, vs, m, x), +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), +a: Body(q, two, vs, m, u), s: Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts), +my: Yes(Fi.Touches.may(two, ts)), w: St.In(T.Touch{True{}, b, v}, ts)) ->
  After(Put.if(t, q, yy, e, d), two, vs, z, y):
  match t q:
    case True{} Now{+how, +three, +four, +last}:
      zero.put(yy, how, three, four, last, e, v, d, n, k, i, two, vs, m, u, z, y, x, ts, ey, ev, (%Q.eq.of(b, 0, et) : Wr(m, _, v, x, z); h), (%Q.eq.of(b, 0, et) : Wr(u, _, v, x, y); g), a, s, my,
        (%Q.eq.of(b, 0, et) : Yes(Bool.not(U32.is_eq(_, 0)) || Fi.Writes(two, v)); may.at(ts, two, T.Touch{True{}, b, v}, w, my)))
    case False{} Now{+how, +three, +four, +last}:
      keep(how, three, four, last, last, two, vs, m, u, z, y, b, v, x, h, g, apart.other(b, v, et), last.at(how, three, four, last, two, vs, m, u, a), a)

# The relation
# ------------

# u0, m0: the buffers before the turn, those that are there and those of the way
type Run is Data:
  Run{f: Dl.Free, two: U32, ts: List<&2, T.Touch>, u0: Mm.Buffers, m0: Mm.Buffers}

# the word n is the same in both, or each is as it was
def Old(+u0: Bu(), +m0: Bu(), +m: Bu(), +u: Bu(), +n: U32) -> Data:
  Sa.Alt(Eqs(m, u, n), K.P2({Me.Read(u, 0, n) == Me.Read(u0, 0, n) : Mu()}, {Me.Read(m, 0, n) == Me.Read(m0, 0, n) : Mu()}))

def Olds(+u0: Bu(), +m0: Bu(), +m: Bu(), +u: Bu()) -> Data:
  K.P2(Old(u0, m0, m, u, 34), Old(u0, m0, m, u, 38))

def old.if(c: Bool, +u0: Bu(), +m0: Bu(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +n: U32, +e: {W.Apart(b, v, 0, n) == c : Bool}, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), a: {Me.Read(u, 0, n) == Me.Read(u0, 0, n) : Mu()}, a2: {Me.Read(m, 0, n) == Me.Read(m0, 0, n) : Mu()}) -> Old(u0, m0, z, y, n):
  match c:
    case True{}:
      Inr{(Equal.trans(Mu(), Me.Read(y, 0, n), Me.Read(u, 0, n), Me.Read(u0, 0, n), W.other(u, b, v, x, y, 0, n, g, e), a), Equal.trans(Mu(), Me.Read(z, 0, n), Me.Read(m, 0, n), Me.Read(m0, 0, n), W.other(m, b, v, x, z, 0, n, h, e), a2))}
    case False{}:
      Inl{eqs.here(U32.is_eq(0, b), U32.is_eq(n, v), m, u, z, y, b, v, x, n, {==}, {==}, e, h, g)}

def old(+u0: Bu(), +m0: Bu(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +n: U32, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), a: Old(u0, m0, m, u, n)) -> Old(u0, m0, z, y, n):
  match a:
    case Inl{a}:
      Inl{eqs(m, u, z, y, b, v, x, n, h, g, a)}
    case Inr{Tuple{a, c}}:
      old.if(W.Apart(b, v, 0, n), u0, m0, m, u, z, y, b, v, x, n, {==}, h, g, a, c)

def olds(+u0: Bu(), +m0: Bu(), +m: Bu(), +u: Bu(), +z: Bu(), +y: Bu(), +b: U32, +v: U32, +x: U32, +h: Wr(m, b, v, x, z), +g: Wr(u, b, v, x, y), a: Olds(u0, m0, m, u)) -> Olds(u0, m0, z, y):
  (a3, a8) = a
  (old(u0, m0, m, u, z, y, b, v, x, 34, h, g, a3), old(u0, m0, m, u, z, y, b, v, x, 38, h, g, a8))

def Run.ts(r: Run) -> Ts():
  match r:
    case Run{_, _, ts, _, _}:
      ts

def Rel(r: Run, +q: Now, +vs: Vs(), +m: Bu(), +u: Bu()) -> Data:
  match r:
    case Run{+f, +two, +ts, +u0, +m0}:
      K.P2(Dl.Likes(f, m, u), K.P2(K.P2(K.P2(Yes(Dl.Bar(f, ts)), Yes(Fi.Touches.may(two, ts))), Olds(u0, m0, m, u)), Body(q, two, vs, m, u)))

def reads(+r: Run, +q: Now, +vs: Vs(), +b: U32, +i: U32, +y: U32, +m: Bu(), +u: Bu(), a: Rel(r, q, vs, m, u), lo: Yes(Lf.Four(b)), g: St.In(T.Touch{False{}, b, i}, Run.ts(r)), h: Lf.Got(m, b, i, y)) -> Lf.Got(u, b, i, y):
  match r:
    case Run{+f, +two, +ts, _, _}:
      (l, a1) = a
      (c1, _) = a1
      (c, _) = c1
      (+c0, _) = c
      Dl.read(f, m, u, b, i, y, l, Sa.four.is(b, lo), Dl.bar.at(ts, f, b, i, g, c0), h)

def has.set(+r: Mu(), +vs: Vs(), +i: U32, +x: U32, h: {Me.At(U32, vs, i, 0) == r : Mu()}, s: Yes(Maybe.is_some(&2, U32, r))) -> {Me.At(U32, Me.With(U32, vs, i, 0, x), i, 0) == Some{x} : Mu()}:
  Le.with.same(vs, i, 0, x, (%Equal.sym(Mu(), Me.At(U32, vs, i, 0), r, h) : Yes(Maybe.is_some(&2, U32, _)); s))

def Bad.is(how: How) -> Bool:
  match how:
    case Bad{}:
      True{}
    case _:
      False{}

def run.there(how: How, +r: Mu(), +w: Mu(), +ok: Yes(Bool.not(Bad.is(how))), a: How.of(how, r, w)) -> Yes(Maybe.is_some(&2, U32, r)):
  match how a:
    case Goes{} Tuple{e, _}:
      (%Equal.sym(Mu(), r, Some{1}, e) : Yes(Maybe.is_some(&2, U32, _)); {==})
    case Puts{} Tuple{+x, e}:
      (%Equal.sym(Mu(), r, Some{x}, e) : Yes(Maybe.is_some(&2, U32, _)); {==})
    case Stops{} e:
      (%Equal.sym(Mu(), r, Some{0}, e) : Yes(Maybe.is_some(&2, U32, _)); {==})
    case Any{} Inl{Tuple{e, _}}:
      (%Equal.sym(Mu(), r, Some{1}, e) : Yes(Maybe.is_some(&2, U32, _)); {==})
    case Any{} Inr{e}:
      (%Equal.sym(Mu(), r, Some{0}, e) : Yes(Maybe.is_some(&2, U32, _)); {==})
    case Bad{} _:
      K.ff(Yes(Maybe.is_some(&2, U32, r)), ok)

def how.stop(how: How, t: Bool, +r: Mu(), +w: Mu(), +vs: Vs(), +x: U32, +er: {Me.At(U32, vs, Ma.Run(), 0) == r : Mu()}, x0: If(t, {x == 0 : U32}), a: How.of(how, r, w)) -> How.of(How.set(how, t), Me.At(U32, Me.With(U32, vs, Ma.Run(), 0, x), Ma.Run(), 0), w):
  match how t x0 a:
    case Goes{} True{} e +a0:
      (%e : {Me.At(U32, Me.With(U32, vs, Ma.Run(), 0, x), Ma.Run(), 0) == Some{_} : Mu()}; has.set(r, vs, Ma.Run(), x, er, run.there(Goes{}, r, w, {==}, a0)))
    case Goes{} False{} _ _:
      Unit{}
    case Puts{} True{} e +a0:
      (%e : {Me.At(U32, Me.With(U32, vs, Ma.Run(), 0, x), Ma.Run(), 0) == Some{_} : Mu()}; has.set(r, vs, Ma.Run(), x, er, run.there(Puts{}, r, w, {==}, a0)))
    case Puts{} False{} _ _:
      Unit{}
    case Stops{} True{} e +a0:
      (%e : {Me.At(U32, Me.With(U32, vs, Ma.Run(), 0, x), Ma.Run(), 0) == Some{_} : Mu()}; has.set(r, vs, Ma.Run(), x, er, run.there(Stops{}, r, w, {==}, a0)))
    case Stops{} False{} _ _:
      Unit{}
    case Any{} True{} e +a0:
      (%e : {Me.At(U32, Me.With(U32, vs, Ma.Run(), 0, x), Ma.Run(), 0) == Some{_} : Mu()}; has.set(r, vs, Ma.Run(), x, er, run.there(Any{}, r, w, {==}, a0)))
    case Any{} False{} _ _:
      Unit{}
    case Bad{} True{} _ _:
      Unit{}
    case Bad{} False{} _ _:
      Unit{}

def is.zero(t: Bool, +e: Sh.Exp, +et: {Exp.is(e, 0) == t : Bool}, +n: U32, +vs: Vs(), +m: Bu(), +x: U32, ev: Ev(e, n, vs, m, x)) -> If(t, {x == 0 : U32}):
  match t:
    case True{}:
      exp.is(e, 0, n, vs, m, x, et, ev)
    case False{}:
      Unit{}

def how.clear(t: Bool, +how: How, +e: Sh.Exp, +i: U32, +et: {U32.is_eq(i, Ma.Run()) == t : Bool}, +n: U32, +vs: Vs(), +m: Bu(), +x: U32, +w: Mu(), ev: Ev(e, n, vs, m, x), a: How.of(how, Me.At(U32, vs, Ma.Run(), 0), w)) ->
  How.of(Bool.pick(How, t, How.set(how, Exp.is(e, 0)), how), Me.At(U32, Me.With(U32, vs, i, 0, x), Ma.Run(), 0), w):
  match t:
    case True{}:
      (%Equal.sym(U32, i, Ma.Run(), Q.eq.of(i, Ma.Run(), et)) : How.of(How.set(how, Exp.is(e, 0)), Me.At(U32, Me.With(U32, vs, _, 0, x), Ma.Run(), 0), w);
        how.stop(how, Exp.is(e, 0), Me.At(U32, vs, Ma.Run(), 0), w, vs, x, {==}, is.zero(Exp.is(e, 0), e, {==}, n, vs, m, x, ev), a))
    case False{}:
      (%Equal.sym(Mu(), Me.At(U32, Me.With(U32, vs, i, 0, x), Ma.Run(), 0), Me.At(U32, vs, Ma.Run(), 0), Le.with.other(vs, i, Ma.Run(), 0, x, et)) : How.of(how, _, w); a)

def drop.if(t: Bool, +w: U32, +c: U32, +i: U32, +et: {U32.is_eq(i, w) == t : Bool}, +vs: Vs(), +x: U32, +two: U32, a: Last.at(Spot{w, c}, vs, two)) -> Last.at(Bool.pick(Last, t, No{}, Spot{w, c}), Me.With(U32, vs, i, 0, x), two):
  match t a:
    case True{} _:
      Unit{}
    case False{} Tuple{+y, Tuple{e, h}}:
      (y, ((%Equal.sym(Mu(), Me.At(U32, Me.With(U32, vs, i, 0, x), w, 0), Me.At(U32, vs, w, 0), Le.with.other(vs, i, w, 0, x, et)) : {_ == Some{y} : Mu()}; e), h))

def drop(l: Last, +i: U32, +vs: Vs(), +x: U32, +two: U32, a: Last.at(l, vs, two)) -> Last.at(Last.drop(l, i), Me.With(U32, vs, i, 0, x), two):
  match l a:
    case No{} _:
      Unit{}
    case Spot{+w, +c} a0:
      drop.if(U32.is_eq(i, w), w, c, i, {==}, vs, x, two, a0)

def sets(+r: Run, +q: Now, +vs: Vs(), +m: Bu(), +u: Bu(), +i: U32, +x: U32, +e: Sh.Exp, +n: U32, h: Ev(e, n, vs, m, x), a: Rel(r, q, vs, m, u)) -> Rel(r, clear(q, i, e), Me.With(U32, vs, i, 0, x), m, u):
  match r q:
    case Run{_, +two, _, _, _} Now{+how, +three, +four, +last}:
      (l, a1) = a
      (b, a2) = a1
      (ho, a3) = a2
      (fl, a4) = a3
      (wo, la) = a4
      (l, (b, (how.clear(U32.is_eq(i, Ma.Run()), how, e, i, {==}, n, vs, m, x, Me.Read(m, 0, 0), h, ho), (fl, (wo, drop(last, i, vs, x, two, la))))))

def how.one(a: How, b: How, +r: Mu(), +w: Mu(), h: How.of(a, r, w)) -> How.of(How.meet(a, b), r, w):
  match a b h:
    case Goes{} Goes{} h0:
      h0
    case Goes{} Puts{} _:
      Unit{}
    case Goes{} Stops{} h0:
      Inl{h0}
    case Goes{} Any{} h0:
      Inl{h0}
    case Goes{} Bad{} _:
      Unit{}
    case Puts{} Goes{} _:
      Unit{}
    case Puts{} Puts{} _:
      Unit{}
    case Puts{} Stops{} _:
      Unit{}
    case Puts{} Any{} _:
      Unit{}
    case Puts{} Bad{} _:
      Unit{}
    case Stops{} Goes{} h0:
      Inr{h0}
    case Stops{} Puts{} _:
      Unit{}
    case Stops{} Stops{} h0:
      h0
    case Stops{} Any{} h0:
      Inr{h0}
    case Stops{} Bad{} _:
      Unit{}
    case Any{} Goes{} h0:
      h0
    case Any{} Puts{} _:
      Unit{}
    case Any{} Stops{} h0:
      h0
    case Any{} Any{} h0:
      h0
    case Any{} Bad{} _:
      Unit{}
    case Bad{} Goes{} _:
      Unit{}
    case Bad{} Puts{} _:
      Unit{}
    case Bad{} Stops{} _:
      Unit{}
    case Bad{} Any{} _:
      Unit{}
    case Bad{} Bad{} _:
      Unit{}

def how.two(a: How, b: How, +r: Mu(), +w: Mu(), h: How.of(b, r, w)) -> How.of(How.meet(a, b), r, w):
  match a b h:
    case Goes{} Goes{} h0:
      h0
    case Goes{} Puts{} _:
      Unit{}
    case Goes{} Stops{} h0:
      Inr{h0}
    case Goes{} Any{} h0:
      h0
    case Goes{} Bad{} _:
      Unit{}
    case Puts{} Goes{} _:
      Unit{}
    case Puts{} Puts{} _:
      Unit{}
    case Puts{} Stops{} _:
      Unit{}
    case Puts{} Any{} _:
      Unit{}
    case Puts{} Bad{} _:
      Unit{}
    case Stops{} Goes{} h0:
      Inl{h0}
    case Stops{} Puts{} _:
      Unit{}
    case Stops{} Stops{} h0:
      h0
    case Stops{} Any{} h0:
      h0
    case Stops{} Bad{} _:
      Unit{}
    case Any{} Goes{} h0:
      Inl{h0}
    case Any{} Puts{} _:
      Unit{}
    case Any{} Stops{} h0:
      Inr{h0}
    case Any{} Any{} h0:
      h0
    case Any{} Bad{} _:
      Unit{}
    case Bad{} Goes{} _:
      Unit{}
    case Bad{} Puts{} _:
      Unit{}
    case Bad{} Stops{} _:
      Unit{}
    case Bad{} Any{} _:
      Unit{}
    case Bad{} Bad{} _:
      Unit{}

def if.one(a: Bool, b: Bool, -A: Data, h: If(a, A)) -> If(a && b, A):
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      Unit{}
    case False{} _:
      Unit{}

def if.two(a: Bool, b: Bool, -A: Data, h: If(b, A)) -> If(a && b, A):
  match a:
    case True{}:
      h
    case False{}:
      Unit{}

def one(+r: Run, +q: Now, +q2: Now, +vs: Vs(), +m: Bu(), +u: Bu(), a: Rel(r, q, vs, m, u)) -> Rel(r, meet(q, q2), vs, m, u):
  match r q q2:
    case Run{_, _, _, _, _} Now{+how, +t, +f, _} Now{+how2, +t2, +f2, _}:
      (l, a1) = a
      (b, a2) = a1
      (ho, a3) = a2
      (fl, a4) = a3
      (f3, f4) = fl
      (wo, _) = a4
      (l, (b, (how.one(how, how2, Me.At(U32, vs, Ma.Run(), 0), Me.Read(m, 0, 0), ho), ((if.one(t, t2, Eqs(m, u, 3), f3), if.one(f, f2, Eqs(m, u, 4), f4)), (wo, Unit{})))))

def other(+r: Run, +q2: Now, +q: Now, +vs: Vs(), +m: Bu(), +u: Bu(), a: Rel(r, q, vs, m, u)) -> Rel(r, meet(q2, q), vs, m, u):
  match r q2 q:
    case Run{_, _, _, _, _} Now{+how2, +t2, +f2, _} Now{+how, +t, +f, _}:
      (l, a1) = a
      (b, a2) = a1
      (ho, a3) = a2
      (fl, a4) = a3
      (f3, f4) = fl
      (wo, _) = a4
      (l, (b, (how.two(how2, how, Me.At(U32, vs, Ma.Run(), 0), Me.Read(m, 0, 0), ho), ((if.two(t2, t, Eqs(m, u, 3), f3), if.two(f2, f, Eqs(m, u, 4), f4)), (wo, Unit{})))))

def wrote.rel(+q: Now, +r: Maybe<&2, Now>, +e: {r == Some{q} : Maybe<&2, Now>}, +f: Dl.Free, +two: U32, +ts: Ts(), +u0: Bu(), +m0: Bu(), +vs: Vs(), +z: Bu(), +y: Bu(), l: Dl.Likes(f, z, y), c: K.P2(K.P2(Yes(Dl.Bar(f, ts)), Yes(Fi.Touches.may(two, ts))), Olds(u0, m0, z, y)), h: After(r, two, vs, z, y)) -> Rel(Run{f, two, ts, u0, m0}, q, vs, z, y):
  (l, (c, (%e : After(_, two, vs, z, y); h)))

def wrote.all(+q: Now, +q2: Now, +f: Dl.Free, +two: U32, +ts: Ts(), +u0: Bu(), +m0: Bu(), +b: U32, +yy: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +v: U32, +x: U32, +m: Bu(), +u: Bu(), +z: Bu(), +fl: {puts(q, b, yy, e, d) == Some{q2} : Maybe<&2, Now>}, +ey: Ev(yy, n, vs, m, v), +ev: Ev(e, n, vs, m, x), +w: St.In(T.Touch{True{}, b, v}, ts), +s: Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts), +h: Wr(m, b, v, x, z), +c: Yes(Dl.Bar(f, ts)), +my: Yes(Fi.Touches.may(two, ts)), +ol: Olds(u0, m0, m, u), +a: Body(q, two, vs, m, u), o: Dl.Wrote(f, u, z, b, v, x)) ->
  Sigma<&2, &2, Bu(), u2 => K.P2({Me.Write(u, b, v, x) == Some{u2} : Maybe<&2, Bu()>}, Rel(Run{f, two, ts, u0, m0}, q2, vs, z, u2))>:
  (+y, o1) = o
  (+g, l) = o1
  (y, (g, wrote.rel(q2, puts(q, b, yy, e, d), fl, f, two, ts, u0, m0, vs, z, y, l, ((c, my), olds(u0, m0, m, u, z, y, b, v, x, h, g, ol)), put.if(U32.is_eq(b, 0), q, b, yy, e, v, d, n, k, i, two, vs, m, u, z, y, x, ts, {==}, ey, ev, h, g, a, s, my, w))))

def writes(+r: Run, +q: Now, +q2: Now, +w: Lf.Put.at, +u: Bu(), a: Rel(r, q, Lf.Put.vs(w), Lf.Put.m(w), u), f: {puts(q, Lf.Put.b(w), Lf.Put.y(w), Lf.Put.e(w), Lf.Put.d(w)) == Some{q2} : Maybe<&2, Now>}, ok: Lf.Put.ok(w, Run.ts(r))) ->
  Sigma<&2, &2, Bu(), u2 => K.P2({Me.Write(u, Lf.Put.b(w), Lf.Put.v(w), Lf.Put.x(w)) == Some{u2} : Maybe<&2, Bu()>}, Rel(r, q2, Lf.Put.vs(w), Lf.Put.z(w), u2))>:
  match r w:
    case Run{+f0, +two, +ts, +u0, +m0} Lf.Put.at{+b, +yy, +e, +d, +n, +k, +i, +vs, +v, +x, +m, +z}:
      (+l, a1) = a
      (cn, +bo) = a1
      (cm, +ol) = cn
      (+c, +my) = cm
      (lo, g1) = ok
      (+ey, g2) = g1
      (+ev, g3) = g2
      (+wi, g4) = g3
      (+sb, +h) = g4
      wrote.all(q, q2, f0, two, ts, u0, m0, b, yy, e, d, n, k, i, vs, v, x, m, u, z, f, ey, ev, wi, sb, h, c, my, ol, bo, Dl.write(f0, m, u, z, b, v, x, l, Sa.four.is(b, lo), Dl.bar.put(ts, f0, b, v, wi, c), h))

def turn.flow() -> {Lf.Flow(~Now, ~clear, ~puts, ~meet, Ma.Turn(), Begin()) == Some{End()} : Maybe<&2, Now>}:
  {==}

# the turn that ends in ws and m2 goes the same way on u. It runs on with the status 0, or it stops. And the status is 0 or 6, or it asks the same of the host. Each of the words 34 and 38 is the same in both behind it, or it is as it was in both
def Turned(+f: Dl.Free, +vs: Vs(), +m: Bu(), +u: Bu(), +ws: Vs(), +m2: Bu()) -> Data:
  Sigma<&2, &2, Bu(), u2 => K.P2({Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u) == Some{Me.St{ws, u2}} : Maybe<&2, Me.St>}, K.P2(Dl.Likes(f, m2, u2), K.P2({Dl.Ts.of(vs, u) == Dl.Ts.of(vs, m) : Ts()},
    K.P2(Sa.Alt(Runs(Me.At(U32, ws, Ma.Run(), 0), Me.Read(m2, 0, 0)), {Me.At(U32, ws, Ma.Run(), 0) == Some{0} : Mu()}), K.P2(Asked(Me.Read(m2, 0, 0), m2, u2), Olds(u, m, m2, u2))))))>

def turn.out(+f: Dl.Free, +two: U32, +ts: Ts(), +vs: Vs(), +m: Bu(), +u: Bu(), +ws: Vs(), +m2: Bu(), h: Lf.Out(~Run, ~Now, ~Rel, Run{f, two, ts, u, m}, End(), Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u), Dl.Ts.of(vs, u), Dl.Ts.of(vs, m), Me.St{ws, m2})) -> Turned(f, vs, m, u, ws, m2):
  (+u2, h1) = h
  (e, h2) = h1
  (a, t) = h2
  (l, a1) = a
  (c, a2) = a1
  (_, ol) = c
  (ho, a3) = a2
  (_, a4) = a3
  (wo, _) = a4
  (u2, (e, (l, (t, (ho, (wo, ol))))))

# LEMMA
def turn(+f: Dl.Free, +two: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +ws: Vs(), +m2: Bu(), +h: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}, b: Yes(Dl.Bar(f, Dl.Ts.of(vs, m))), t: Yes(Fi.Touches.may(two, Dl.Ts.of(vs, m))), l: Dl.Likes(f, m, u), r: Var(vs, Ma.Run(), 1), +w: {Me.Read(m, 0, 0) == Some{0} : Mu()}) -> Turned(f, vs, m, u, ws, m2):
  +ts = Dl.Ts.of(vs, m)
  turn.out(f, two, ts, vs, m, u, ws, m2, Lf.code(~Run, ~Now, ~Rel, ~Run.ts, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~other, ~writes, Run{f, two, ts, u, m}, Ma.Turn(), Begin(), End(), 0, 0, 0, vs, m, u, Me.St{ws, m2}, h, turn.flow(), Dl.turn.low(), Tl.subs.all(ts), (l, (((b, t), (Inr{({==}, {==})}, Inr{({==}, {==})})), ((r, w), ((Unit{}, Unit{}), (Inl{Inl{w}}, Unit{})))))))
