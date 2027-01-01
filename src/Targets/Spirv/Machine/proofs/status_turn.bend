import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ./may_loose.bend as Ls
import ./may_first.bend as Fi
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./writes.bend as W
import ./like_flow.bend as Lf
import ./flow_facts.bend as Ff
import ./lets.bend as Lt
import ./like_same.bend as Sa
import ./together_code.bend as Ct
import ./together_law.bend as Tl

# A turn that leaves a status stops the machine
# =============================================
#
# As ./like_turn.bend, but for each number that the turn leaves in the word 0 of control, and not only for the 4: when it is not 0, the turn stopped the machine (Run is 0). It is found by the same look at the text (turn.flow): the text
# sets Run to 0 right behind such a write, and a place of control that the machine works out is not the word 0. The framework of ./like_flow.bend speaks of two memories; here they are one. LEMMA stops.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# a place of control in the text: a number, a variable and a number, or another one
type Spot is Data:
  Spot.k{k: U32}
  Spot.var{u: U32, k: U32}
  Spot.other{}

def Bin.adds(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case _:
      False{}

def Spot.add(b: Bool, x: Spot, y: Spot) -> Spot:
  match b x y:
    case True{} Spot.var{u, j} Spot.k{k}:
      Spot.var{u, U32.add(j, k)}
    case _ _ _:
      Spot.other{}

def Spot.of(e: Sh.Exp) -> Spot:
  match e:
    case Sh.Exp.k{k}:
      Spot.k{k}
    case Sh.Exp.var{u}:
      Spot.var{u, 0}
    case Sh.Exp.op{o, x, y}:
      Spot.add(Bin.adds(o), Spot.of(x), Spot.of(y))
    case _:
      Spot.other{}

# the next word is no 0
type Hot is Data:
  Hot.none{}
  Hot.at{u: U32, k: U32}

def Hot.is(h: Hot, +u: U32, +k: U32) -> Bool:
  match h:
    case Hot.none{}:
      False{}
    case Hot.at{w, j}:
      U32.is_eq(w, u) && U32.is_eq(j, k)

# w3, w4: whether the words 3 and 4 were written. owes: a question may be there, and the machine was not stopped yet
type Now is Data:
  Now{w3: Bool, w4: Bool, hot: Hot, owes: Bool}

def Is.zero(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{k}:
      U32.is_eq(k, 0)
    case _:
      False{}

def Owes(run: Bool, zero: Bool, o: Bool) -> Bool:
  match run zero:
    case True{} True{}:
      False{}
    case True{} False{}:
      True{}
    case False{} _:
      o

def clear(q: Now, i: U32, e: Sh.Exp) -> Now:
  match q:
    case Now{a, b, _, o}:
      Now{a, b, Hot.none{}, Owes(U32.is_eq(i, Ma.Run()), Is.zero(e), o)}

def meet(q: Now, r: Now) -> Now:
  match q r:
    case Now{a, b, _, o} Now{c, d, _, p}:
      Now{a && c, b && d, Hot.none{}, o || p}

def Spot.is(s: Spot, +u: U32, +k: U32) -> Bool:
  match s:
    case Spot.var{w, j}:
      U32.is_eq(w, u) && U32.is_eq(j, k)
    case _:
      False{}

def Next.is(d: Sh.Code, +u: U32, +k: U32) -> Bool:
  match d:
    case Sh.Code.put{b, i, _, _}:
      U32.is_eq(b, 0) && Spot.is(Spot.of(i), u, k)
    case _:
      False{}

# no question, or the two words are written
def Calm(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{k}:
      U32.is_eq(k, 0)
    case _:
      False{}

def When(b: Bool, q: Now) -> Maybe<&2, Now>:
  match b:
    case True{}:
      Some{q}
    case False{}:
      None{}

def puts.k(zero: Bool, +q: Now, +k: U32, +e: Sh.Exp) -> Maybe<&2, Now>:
  match zero q:
    case True{} Now{+a, +b, +h, +o}:
      When(Calm(e) || True{}, Now{a, b, h, Bool.not(Calm(e))})
    case False{} Now{+a, +b, +h, +o}:
      Some{Now{a || U32.is_eq(k, 3), b || U32.is_eq(k, 4), h, o}}

def Hot.next(b: Bool, +u: U32, +k: U32) -> Hot:
  match b:
    case True{}:
      Hot.at{u, k}
    case False{}:
      Hot.none{}

def puts.var(q: Now, +u: U32, +k: U32, +d: Sh.Code) -> Maybe<&2, Now>:
  match q:
    case Now{a, b, +h, o}:
      When(Hot.is(h, u, k) || Next.is(d, u, U32.add(k, 1)), Now{a, b, Hot.next(Next.is(d, u, U32.add(k, 1)), u, U32.add(k, 1)), o})

def puts.spot(s: Spot, +q: Now, +e: Sh.Exp, +d: Sh.Code) -> Maybe<&2, Now>:
  match s:
    case Spot.k{+k}:
      puts.k(U32.is_eq(k, 0), q, k, e)
    case Spot.var{+u, +k}:
      puts.var(q, u, k, d)
    case Spot.other{}:
      None{}

def puts.at(three: Bool, control: Bool, +q: Now, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code) -> Maybe<&2, Now>:
  match three control:
    case True{} True{}:
      puts.spot(Spot.of(y), q, e, d)
    case True{} False{}:
      Some{q}
    case False{} _:
      None{}

def puts(+q: Now, +b: U32, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code) -> Maybe<&2, Now>:
  puts.at(Sa.Three(b), U32.is_eq(b, 0), q, y, e, d)

def Start() -> Now:
  Now{False{}, False{}, Hot.none{}, False{}}

def turn.flow() -> {Lf.Flow(~Now, ~clear, ~puts, ~meet, Ma.Turn(), Start()) == Some{Start()} : Maybe<&2, Now>}:
  {==}

def turn.low() -> Yes(Lf.Code.low(Ma.Turn())):
  {==}

# What the text says of a place
# -----------------------------

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Mb() -> Data:
  Maybe<&2, Mm.Buffers>

def Vs() -> Data:
  List<&2, U32>

def At(+vs: Vs(), +u: U32) -> Mu():
  Me.At(U32, vs, u, 0)

def Plus(x: Mu(), +k: U32) -> Mu():
  match x:
    case None{}:
      None{}
    case Some{w}:
      Some{U32.add(w, k)}

def Means(s: Spot, +r: Mu(), +vs: Vs()) -> Data:
  match s:
    case Spot.k{+k}:
      {r == Some{k} : Mu()}
    case Spot.var{+u, +k}:
      {r == Plus(At(vs, u), k) : Mu()}
    case Spot.other{}:
      Unit

def plus.zero(x: Mu()) -> {x == Plus(x, 0) : Mu()}:
  match x:
    case None{}:
      {==}
    case Some{+w}:
      Equal.cong(U32, Mu(), z => Some{z}, w, U32.add(w, 0), Equal.sym(U32, U32.add(w, 0), w, Gr.zero(w)))

def plus.two(x: Mu(), +j: U32, +k: U32) -> {Maybe.bind(&2, U32, U32, Plus(x, j), +a => Maybe.bind(&2, U32, U32, Some{k}, b => Me.Bin.eval(Sh.Bin.add{}, a, b))) == Plus(x, U32.add(j, k)) : Mu()}:
  match x:
    case None{}:
      {==}
    case Some{+w}:
      Equal.cong(U32, Mu(), z => Some{z}, U32.add(U32.add(w, j), k), U32.add(w, U32.add(j, k)), Gr.assoc(w, j, k))

def adds(o: Sh.Bin, h: {Bin.adds(o) == True{} : Bool}) -> {o == Sh.Bin.add{} : Sh.Bin}:
  match o:
    case Sh.Bin.add{}:
      {==}
    case Sh.Bin.sub{}:
      K.ff({Sh.Bin.sub{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.mul{}:
      K.ff({Sh.Bin.mul{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.div{}:
      K.ff({Sh.Bin.div{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.mod{}:
      K.ff({Sh.Bin.mod{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.and{}:
      K.ff({Sh.Bin.and{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.or{}:
      K.ff({Sh.Bin.or{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.xor{}:
      K.ff({Sh.Bin.xor{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.shl{}:
      K.ff({Sh.Bin.shl{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.shr{}:
      K.ff({Sh.Bin.shr{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.eq{}:
      K.ff({Sh.Bin.eq{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.ne{}:
      K.ff({Sh.Bin.ne{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.lt{}:
      K.ff({Sh.Bin.lt{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.ge{}:
      K.ff({Sh.Bin.ge{} == Sh.Bin.add{} : Sh.Bin}, h)

def spot.add(b: Bool, s1: Spot, s2: Spot, +o: Sh.Bin, +r1: Mu(), +r2: Mu(), +vs: Vs(), eb: {Bin.adds(o) == b : Bool}, h1: Means(s1, r1, vs), h2: Means(s2, r2, vs)) -> Means(Spot.add(b, s1, s2), Maybe.bind(&2, U32, U32, r1, +x => Maybe.bind(&2, U32, U32, r2, y => Me.Bin.eval(o, x, y))), vs):
  match b s1 s2:
    case True{} Spot.var{+u, +j} Spot.k{+k}:
      %Equal.sym(Sh.Bin, o, Sh.Bin.add{}, adds(o, eb)) : {Maybe.bind(&2, U32, U32, r1, +x => Maybe.bind(&2, U32, U32, r2, y => Me.Bin.eval(_, x, y))) == Plus(At(vs, u), U32.add(j, k)) : Mu()}
      %Equal.sym(Mu(), r1, Plus(At(vs, u), j), h1) : {Maybe.bind(&2, U32, U32, _, +x => Maybe.bind(&2, U32, U32, r2, y => Me.Bin.eval(Sh.Bin.add{}, x, y))) == Plus(At(vs, u), U32.add(j, k)) : Mu()}
      %Equal.sym(Mu(), r2, Some{k}, h2) : {Maybe.bind(&2, U32, U32, Plus(At(vs, u), j), +x => Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.add{}, x, y))) == Plus(At(vs, u), U32.add(j, k)) : Mu()}
      plus.two(At(vs, u), j, k)
    case False{} _ _:
      Unit{}
    case True{} Spot.k{_} _:
      Unit{}
    case True{} Spot.other{} _:
      Unit{}
    case True{} Spot.var{_, _} Spot.var{_, _}:
      Unit{}
    case True{} Spot.var{_, _} Spot.other{}:
      Unit{}

def spot(e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> Means(Spot.of(e), Me.Exp.eval(e, n, vs, m), vs):
  match e:
    case Sh.Exp.k{k}:
      {==}
    case Sh.Exp.var{+u}:
      plus.zero(At(vs, u))
    case Sh.Exp.op{+o, +x, +y}:
      spot.add(Bin.adds(o), Spot.of(x), Spot.of(y), o, Me.Exp.eval(x, n, vs, m), Me.Exp.eval(y, n, vs, m), vs, {==}, spot(x, n, vs, m), spot(y, n, vs, m))
    case Sh.Exp.lane{}:
      Unit{}
    case Sh.Exp.at{_, _}:
      Unit{}
    case Sh.Exp.ones{_}:
      Unit{}
    case Sh.Exp.pick{_, _, _}:
      Unit{}

# What the state says
# -------------------

type Pp is Data:
  Pp{ts: T.Touches(), two: U32}

def Pp.ts(p: Pp) -> T.Touches():
  match p:
    case Pp{ts, _}:
      ts

def If(b: Bool, A: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      Unit

def Nope(r: Mu()) -> Bool:
  match r:
    case None{}:
      True{}
    case Some{x}:
      U32.is_eq(x, 0)

# the machine stopped
def Stopped(+vs: Vs()) -> Data:
  {Maybe.default(&2, U32, At(vs, Ma.Run()), 0) == 0 : U32}

# when the machine asks for pages, the question is the same in both, and it stopped
def Ask(+o: Bool, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Sa.Alt(Yes(Nope(Me.Read(m, 0, 0))), K.P2(If(Bool.not(o), Stopped(vs)), Unit))

def Cool.at(x: Mu()) -> Data:
  match x:
    case None{}:
      Unit
    case Some{w}:
      {U32.is_eq(0, w) == False{} : Bool}

def Cool(h: Hot, +vs: Vs()) -> Data:
  match h:
    case Hot.none{}:
      Unit
    case Hot.at{+u, +k}:
      Cool.at(Plus(At(vs, u), k))

def Told(q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match q:
    case Now{+a, +b, +h, +o}:
      K.P2(If(a, Sa.Is(m, u, 0, 3)), K.P2(If(b, Sa.Is(m, u, 0, 4)), K.P2(Ask(o, vs, m, u), Cool(h, vs))))

def Rel(pp: Pp, +q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match pp:
    case Pp{+r, +two}:
      K.P2({m == u : Mm.Buffers}, K.P2(Yes(Fi.Touches.may(two, r)), Told(q, vs, m, u)))

def reads(+pp: Pp, +q: Now, +vs: Vs(), +b: U32, +i: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(pp, q, vs, m, u), lo: Yes(Lf.Four(b)), g: St.In(T.Touch{False{}, b, i}, Pp.ts(pp)), h: Lf.Got(m, b, i, y)) -> Lf.Got(u, b, i, y):
  match pp:
    case Pp{+r, +two}:
      (s, _) = a
      (%s : Lf.Got(_, b, i, y); h)

def stopped.at(x: Mu(), h: Ff.Is(x, 0)) -> {Maybe.default(&2, U32, x, 0) == 0 : U32}:
  match x:
    case None{}:
      {==}
    case Some{y}:
      h

def zero.is(e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, h: {Is.zero(e) == True{} : Bool}, f: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}) -> {x == 0 : U32}:
  match e:
    case Sh.Exp.k{+k}:
      Equal.trans(U32, x, k, 0, Equal.sym(U32, k, x, K.some.inj(U32, k, x, f)), Q.eq.of(k, 0, h))
    case Sh.Exp.var{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.lane{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.at{_, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.op{_, _, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.ones{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.pick{_, _, _}:
      K.ff({x == 0 : U32}, h)

def owes.set(b: Bool, c: Bool, o: Bool, +e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +i: U32, +x: U32, +eb: {U32.is_eq(i, Ma.Run()) == b : Bool}, ec: {Is.zero(e) == c : Bool}, f: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: If(Bool.not(o), Stopped(vs))) -> If(Bool.not(Owes(b, c, o)), Stopped(Me.With(U32, vs, i, 0, x))):
  match b c o:
    case True{} True{} _:
      %Equal.sym(U32, i, Ma.Run(), Q.eq.of(i, Ma.Run(), eb)) : Stopped(Me.With(U32, vs, _, 0, x))
      %Equal.sym(U32, x, 0, zero.is(e, n, vs, m, x, ec, f)) : Stopped(Me.With(U32, vs, Ma.Run(), 0, _))
      stopped.at(At(Me.With(U32, vs, Ma.Run(), 0, 0), Ma.Run()), Ff.with.same(vs, Ma.Run(), 0, 0))
    case True{} False{} _:
      Unit{}
    case False{} _ True{}:
      Unit{}
    case False{} _ False{}:
      %Equal.sym(Mu(), At(Me.With(U32, vs, i, 0, x), Ma.Run()), At(vs, Ma.Run()), Lt.with.other(vs, i, Ma.Run(), 0, x, eb)) : {Maybe.default(&2, U32, _, 0) == 0 : U32}
      a

def ask.set(+b: Bool, +c: Bool, +o: Bool, +e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +eb: {U32.is_eq(i, Ma.Run()) == b : Bool}, ec: {Is.zero(e) == c : Bool}, f: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Ask(o, vs, m, u)) -> Ask(Owes(b, c, o), Me.With(U32, vs, i, 0, x), m, u):
  match a:
    case Inl{h}:
      Inl{h}
    case Inr{Tuple{h, g}}:
      Inr{(owes.set(b, c, o, e, n, vs, m, i, x, eb, ec, f, h), g)}

def sets(+pp: Pp, +q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +e: Sh.Exp, +n: U32, f: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Rel(pp, q, vs, m, u)) -> Rel(pp, clear(q, i, e), Me.With(U32, vs, i, 0, x), m, u):
  match pp q:
    case Pp{+r, +two} Now{+c, +d, +h, +o}:
      (s, a1) = a
      (t, a2) = a1
      (w3, a3) = a2
      (w4, a4) = a3
      (k, _) = a4
      (s, (t, (w3, (w4, (ask.set(U32.is_eq(i, Ma.Run()), Is.zero(e), o, e, n, vs, m, u, i, x, {==}, {==}, f, k), Unit{})))))

def ask.l(o: Bool, p: Bool, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Ask(o, vs, m, u)) -> Ask(o || p, vs, m, u):
  match o p a:
    case True{} _ _:
      a
    case False{} False{} _:
      a
    case False{} True{} Inl{h}:
      Inl{h}
    case False{} True{} Inr{Tuple{_, g}}:
      Inr{(Unit{}, g)}

def ask.r(o: Bool, p: Bool, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Ask(p, vs, m, u)) -> Ask(o || p, vs, m, u):
  match o a:
    case False{} _:
      a
    case True{} Inl{h}:
      Inl{h}
    case True{} Inr{Tuple{_, g}}:
      Inr{(Unit{}, g)}

def if.l(c: Bool, d: Bool, -A: Data, h: If(c, A)) -> If(c && d, A):
  match c d:
    case True{} True{}:
      h
    case True{} False{}:
      Unit{}
    case False{} _:
      Unit{}

def if.r(c: Bool, d: Bool, -A: Data, h: If(d, A)) -> If(c && d, A):
  match c d:
    case True{} True{}:
      h
    case True{} False{}:
      Unit{}
    case False{} _:
      Unit{}

def one(+pp: Pp, +q: Now, +q2: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(pp, q, vs, m, u)) -> Rel(pp, meet(q, q2), vs, m, u):
  match pp q q2:
    case Pp{+r, +two} Now{+c, +d, +h, +o} Now{+c2, +d2, +h2, +o2}:
      (s, a1) = a
      (t, a2) = a1
      (w3, a3) = a2
      (w4, a4) = a3
      (k, _) = a4
      (s, (t, (if.l(c, c2, Sa.Is(m, u, 0, 3), w3), (if.l(d, d2, Sa.Is(m, u, 0, 4), w4), (ask.l(o, o2, vs, m, u, k), Unit{})))))

def other(+pp: Pp, +q2: Now, +q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(pp, q, vs, m, u)) -> Rel(pp, meet(q2, q), vs, m, u):
  match pp q2 q:
    case Pp{+r, +two} Now{+c2, +d2, +h2, +o2} Now{+c, +d, +h, +o}:
      (s, a1) = a
      (t, a2) = a1
      (w3, a3) = a2
      (w4, a4) = a3
      (k, _) = a4
      (s, (t, (if.r(c2, c, Sa.Is(m, u, 0, 3), w3), (if.r(d2, d, Sa.Is(m, u, 0, 4), w4), (ask.r(o2, o, vs, m, u, k), Unit{})))))
# One write
# ---------

def is.put.if(c: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +v: U32, +x: U32, +j: U32, +e: {W.Apart(b, v, 0, j) == c : Bool}, +h: {Me.Write(m, b, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, v, x) == Some{y} : Mb()}, a: Sa.Is(m, u, 0, j)) -> Sa.Is(z, y, 0, j):
  match c:
    case True{}:
      K.trans3(Mu(), Me.Read(z, 0, j), Me.Read(m, 0, j), Me.Read(u, 0, j), Me.Read(y, 0, j), W.other(m, b, v, x, z, 0, j, h, e), a, Equal.sym(Mu(), Me.Read(y, 0, j), Me.Read(u, 0, j), W.other(u, b, v, x, y, 0, j, g, e)))
    case False{}:
      Sa.ctl.here(U32.is_eq(0, b), U32.is_eq(j, v), m, u, z, y, b, v, x, j, {==}, {==}, e, h, g)

def is.put(+m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +v: U32, +x: U32, +j: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, v, x) == Some{y} : Mb()}, a: Sa.Is(m, u, 0, j)) -> Sa.Is(z, y, 0, j):
  is.put.if(W.Apart(b, v, 0, j), m, u, z, y, b, v, x, j, {==}, h, g, a)

def is.here(+m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, 0, v, x) == Some{y} : Mb()}) -> Sa.Is(z, y, 0, v):
  Equal.trans(Mu(), Me.Read(z, 0, v), Some{x}, Me.Read(y, 0, v), W.there(m, 0, v, x, z, h), Equal.sym(Mu(), Me.Read(y, 0, v), Some{x}, W.there(u, 0, v, x, y, g)))

def if.put(c: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +v: U32, +x: U32, +j: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, v, x) == Some{y} : Mb()}, a: If(c, Sa.Is(m, u, 0, j))) -> If(c, Sa.Is(z, y, 0, j)):
  match c:
    case True{}:
      is.put(m, u, z, y, b, v, x, j, h, g, a)
    case False{}:
      Unit{}

# the word j, when it was written or is the one that is written now
def if.more(c: Bool, d: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +v: U32, +x: U32, +j: U32, +e: {U32.is_eq(v, j) == d : Bool}, +h: {Me.Write(m, 0, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, 0, v, x) == Some{y} : Mb()}, a: If(c, Sa.Is(m, u, 0, j))) -> If(c || d, Sa.Is(z, y, 0, j)):
  match c d:
    case True{} _:
      is.put(m, u, z, y, 0, v, x, j, h, g, a)
    case False{} True{}:
      (%Q.eq.of(v, j, e) : Sa.Is(z, y, 0, _); is.here(m, u, z, y, v, x, h, g))
    case False{} False{}:
      Unit{}

def ask.put(+o: Bool, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +v: U32, +x: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, v, x) == Some{y} : Mb()}, e: {W.Apart(b, v, 0, 0) == True{} : Bool}, a: Ask(o, vs, m, u)) -> Ask(o, vs, z, y):
  match a:
    case Inl{f}:
      Inl{(%Equal.sym(Mu(), Me.Read(z, 0, 0), Me.Read(m, 0, 0), W.other(m, b, v, x, z, 0, 0, h, e)) : Yes(Nope(_)); f)}
    case Inr{Tuple{st, _}}:
      Inr{(st, Unit{})}

# a write to another buffer, or to a word that is not 0
def told.keep(+o: Bool, c: Bool, d: Bool, +k: Hot, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +v: U32, +x: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, v, x) == Some{y} : Mb()}, e: {W.Apart(b, v, 0, 0) == True{} : Bool}, w3: If(c, Sa.Is(m, u, 0, 3)), w4: If(d, Sa.Is(m, u, 0, 4)), a: Ask(o, vs, m, u), l: Cool(k, vs)) ->
  Told(Now{c, d, k, o}, vs, z, y):
  (if.put(c, m, u, z, y, b, v, x, 3, h, g, w3), (if.put(d, m, u, z, y, b, v, x, 4, h, g, w4), (ask.put(o, vs, m, u, z, y, b, v, x, h, g, e, a), l)))

def when(b: Bool, +q: Now, +q2: Now, e: {When(b, q) == Some{q2} : Maybe<&2, Now>}) -> K.P2(Yes(b), {q == q2 : Now}):
  match b:
    case True{}:
      ({==}, K.some.inj(Now, q, q2, e))
    case False{}:
      K.none.some(Now, K.P2(Yes(False{}), {q == q2 : Now}), q2, e)

def calm(e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, h: Yes(Calm(e)), f: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}) -> Yes(Nope(Some{x})):
  match e:
    case Sh.Exp.k{+k}:
      (%K.some.inj(U32, k, x, f) : Yes(Nope(Some{_})); h)
    case Sh.Exp.var{_}:
      K.ff(Yes(Nope(Some{x})), h)
    case Sh.Exp.lane{}:
      K.ff(Yes(Nope(Some{x})), h)
    case Sh.Exp.at{_, _}:
      K.ff(Yes(Nope(Some{x})), h)
    case Sh.Exp.op{_, _, _}:
      K.ff(Yes(Nope(Some{x})), h)
    case Sh.Exp.ones{_}:
      K.ff(Yes(Nope(Some{x})), h)
    case Sh.Exp.pick{_, _, _}:
      K.ff(Yes(Nope(Some{x})), h)

def ask.now(f: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +x: U32, +h: {Me.Write(m, 0, 0, x) == Some{z} : Mb()}, +g: {Me.Write(u, 0, 0, x) == Some{y} : Mb()}, +e: Sh.Exp, +n: U32, +vs: Vs(), ef: {Calm(e) == f : Bool}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}) -> Ask(Bool.not(f), vs, z, y):
  match f:
    case True{}:
      Inl{(%Equal.sym(Mu(), Me.Read(z, 0, 0), Some{x}, W.there(m, 0, 0, x, z, h)) : Yes(Nope(_)); calm(e, n, vs, m, x, ef, ex))}
    case False{}:
      Inr{(Unit{}, Unit{})}

def told.zero(+q2: Now, +c: Bool, +d: Bool, +k: Hot, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +x: U32, +h: {Me.Write(m, 0, 0, x) == Some{z} : Mb()}, +g: {Me.Write(u, 0, 0, x) == Some{y} : Mb()}, +e: Sh.Exp, +n: U32, +vs: Vs(), f: K.P2(Yes(Calm(e) || True{}), {Now{c, d, k, Bool.not(Calm(e))} == q2 : Now}), ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +w3: If(c, Sa.Is(m, u, 0, 3)), +w4: If(d, Sa.Is(m, u, 0, 4)), l: Cool(k, vs)) -> Told(q2, vs, z, y):
  (_, e2) = f
  %e2 : Told(_, vs, z, y)
  (if.put(c, m, u, z, y, 0, 0, x, 3, h, g, w3), (if.put(d, m, u, z, y, 0, 0, x, 4, h, g, w4), (ask.now(Calm(e), m, u, z, y, x, h, g, e, n, vs, {==}, ex), l)))

def told.k(o: Bool, +q: Now, +q2: Now, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, 0, v, x) == Some{y} : Mb()}, +e: Sh.Exp, +n: U32, +vs: Vs(), +eo: {U32.is_eq(v, 0) == o : Bool}, f: {puts.k(o, q, v, e) == Some{q2} : Maybe<&2, Now>}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Told(q, vs, m, u)) -> Told(q2, vs, z, y):
  match o q:
    case True{} Now{+c, +d, +k, +ow}:
      (w3, a1) = a
      (w4, a2) = a1
      (_, l) = a2
      +ev : {v == 0 : U32} = Q.eq.of(v, 0, eo)
      told.zero(q2, c, d, k, m, u, z, y, x, (%ev : {Me.Write(m, 0, _, x) == Some{z} : Mb()}; h), (%ev : {Me.Write(u, 0, _, x) == Some{y} : Mb()}; g), e, n, vs, when(Calm(e) || True{}, Now{c, d, k, Bool.not(Calm(e))}, q2, f), ex, w3, w4, l)
    case False{} Now{+c, +d, +k, +ow}:
      (w3, a1) = a
      (w4, a2) = a1
      (w0, l) = a2
      %K.some.inj(Now, Now{c || U32.is_eq(v, 3), d || U32.is_eq(v, 4), k, ow}, q2, f) : Told(_, vs, z, y)
      (if.more(c, U32.is_eq(v, 3), m, u, z, y, v, x, 3, {==}, h, g, w3), (if.more(d, U32.is_eq(v, 4), m, u, z, y, v, x, 4, {==}, h, g, w4), (ask.put(ow, vs, m, u, z, y, 0, v, x, h, g, (%Equal.sym(Bool, U32.is_eq(0, v), False{}, Q.eq.sym(v, 0, False{}, eo)) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}; {==}), w0), l)))
# A place that the machine works out
# ----------------------------------

def may.in(ts: T.Touches(), +t: T.Touch, +two: U32, g: St.In(t, ts), h: Yes(Fi.Touches.may(two, ts))) -> Yes(Fi.Touch.may(two, t)):
  match ts g:
    case Nil{} e:
      Empty.absurd(Yes(Fi.Touch.may(two, t)), e)
    case Con{+a, +rest} Inl{e}:
      %Equal.sym(T.Touch, t, a, e) : Yes(Fi.Touch.may(two, _))
      K.and.l(Fi.Touch.may(two, a), Fi.Touches.may(two, rest), h)
    case Con{+a, +rest} Inr{g1}:
      may.in(rest, t, two, g1, K.and.r(Fi.Touch.may(two, a), Fi.Touches.may(two, rest), h))

def or.no(a: Bool, +b: Bool, h: Yes(Bool.not(a || b))) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# no turn writes the word 1
def not.one(+v: U32, +two: U32, h: Yes(Fi.Touch.may(two, T.Touch{True{}, 0, v}))) -> {U32.is_eq(1, v) == False{} : Bool}:
  or.no(U32.is_eq(1, v), Ls.Among([46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5], v), K.and.l(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5], v)), U32.is_lt(v, 128) || U32.is_lt(v, Ls.End(two)), h))

def not.zero(c: Bool, +v: U32, e: {U32.is_eq(0, v) == c : Bool}, h: {U32.is_eq(1, U32.add(v, 1)) == False{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      K.ft({True{} == False{} : Bool}, (%Equal.sym(U32, 0, v, Q.eq.of(0, v, e)) : {U32.is_eq(1, U32.add(_, 1)) == False{} : Bool}; h))
    case False{}:
      {==}

def not.last(c: Bool, +v: U32, e: {U32.is_eq(0, U32.add(v, 1)) == c : Bool}, h: Yes(U32.is_lt(v, 1073741824))) -> {c == False{} : Bool}:
  match c:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%Gr.cancel(v, 4294967295, 1, Equal.sym(U32, 0, U32.add(v, 1), Q.eq.of(0, U32.add(v, 1), e))) : Yes(U32.is_lt(_, 1073741824)); h))
    case False{}:
      {==}

def spot.is(s: Spot, +u: U32, +k: U32, h: Yes(Spot.is(s, u, k))) -> {s == Spot.var{u, k} : Spot}:
  match s:
    case Spot.k{+j}:
      K.ff({Spot.k{j} == Spot.var{u, k} : Spot}, h)
    case Spot.other{}:
      K.ff({Spot.other{} == Spot.var{u, k} : Spot}, h)
    case Spot.var{+w, +j}:
      +h0 : Yes(U32.is_eq(w, u) && U32.is_eq(j, k)) = h
      %Equal.sym(U32, w, u, Q.eq.of(w, u, K.and.l(U32.is_eq(w, u), U32.is_eq(j, k), h0))) : {Spot.var{_, j} == Spot.var{u, k} : Spot}
      %Equal.sym(U32, j, k, Q.eq.of(j, k, K.and.r(U32.is_eq(w, u), U32.is_eq(j, k), h0))) : {Spot.var{u, _} == Spot.var{u, k} : Spot}
      {==}

def hot.is(s: Hot, +u: U32, +k: U32, h: Yes(Hot.is(s, u, k))) -> {s == Hot.at{u, k} : Hot}:
  match s:
    case Hot.none{}:
      K.ff({Hot.none{} == Hot.at{u, k} : Hot}, h)
    case Hot.at{+w, +j}:
      +h0 : Yes(U32.is_eq(w, u) && U32.is_eq(j, k)) = h
      %Equal.sym(U32, w, u, Q.eq.of(w, u, K.and.l(U32.is_eq(w, u), U32.is_eq(j, k), h0))) : {Hot.at{_, j} == Hot.at{u, k} : Hot}
      %Equal.sym(U32, j, k, Q.eq.of(j, k, K.and.r(U32.is_eq(w, u), U32.is_eq(j, k), h0))) : {Hot.at{u, _} == Hot.at{u, k} : Hot}
      {==}

# the code d writes the word of this place next
def next.in(d: Sh.Code, +u: U32, +k: U32, +n: U32, +c: U32, +i: U32, +vs: Vs(), +z: Mm.Buffers, +v: U32, +ts: T.Touches(), +h: Yes(Next.is(d, u, k)), e: {Plus(At(vs, u), k) == Some{v} : Mu()}, t: Xt.Subs(T.Code.touches(d, n, c, i, vs, z), ts)) -> St.In(T.Touch{True{}, 0, v}, ts):
  match d:
    case Sh.Code.end{}:
      K.ff(St.In(T.Touch{True{}, 0, v}, ts), h)
    case Sh.Code.set{_, _, _}:
      K.ff(St.In(T.Touch{True{}, 0, v}, ts), h)
    case Sh.Code.put{+b, +y, +e1, +d1}:
      +o : {U32.is_eq(b, 0) == True{} : Bool} = K.and.l(U32.is_eq(b, 0), Spot.is(Spot.of(y), u, k), h)
      +q : {Me.Exp.eval(y, n, vs, z) == Some{v} : Mu()} = Equal.trans(Mu(), Me.Exp.eval(y, n, vs, z), Plus(At(vs, u), k), Some{v}, (%spot.is(Spot.of(y), u, k, K.and.r(U32.is_eq(b, 0), Spot.is(Spot.of(y), u, k), h)) : Means(_, Me.Exp.eval(y, n, vs, z), vs); spot(y, n, vs, z)), e)
      %Q.eq.of(b, 0, o) : St.In(T.Touch{True{}, _, v}, ts)
      K.p2.fst(St.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(Me.Exp.eval(e1, n, vs, z), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(z, b, v, x)), ws => cs => T.Code.touches(d1, n, c, i, ws, cs))), ts), Xt.subs.next(Me.Exp.eval(y, n, vs, z), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e1, n, vs, z), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(z, b, j, x)), ws => cs => T.Code.touches(d1, n, c, i, ws, cs)))}, v, ts, Xt.subs.r(T.Exp.touches(e1, n, vs, z), T.Next(Me.Exp.eval(y, n, vs, z), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e1, n, vs, z), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(z, b, j, x)), ws => cs => T.Code.touches(d1, n, c, i, ws, cs)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, z), T.Both(T.Exp.touches(e1, n, vs, z), T.Next(Me.Exp.eval(y, n, vs, z), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e1, n, vs, z), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(z, b, j, x)), ws => cs => T.Code.touches(d1, n, c, i, ws, cs)))})), ts, t)), q))
    case Sh.Code.if{_, _, _, _}:
      K.ff(St.In(T.Touch{True{}, 0, v}, ts), h)
    case Sh.Code.switch{_, _, _}:
      K.ff(St.In(T.Touch{True{}, 0, v}, ts), h)
    case Sh.Code.case{_, _}:
      K.ff(St.In(T.Touch{True{}, 0, v}, ts), h)

def plus.next(x: Mu(), +k: U32, +v: U32, e: {Plus(x, k) == Some{v} : Mu()}) -> {Plus(x, U32.add(k, 1)) == Some{U32.add(v, 1)} : Mu()}:
  match x:
    case None{}:
      K.none.some(U32, {None{} == Some{U32.add(v, 1)} : Mu()}, v, e)
    case Some{+w}:
      %K.some.inj(U32, U32.add(w, k), v, e) : {Some{U32.add(w, U32.add(k, 1))} == Some{U32.add(_, 1)} : Mu()}
      Equal.cong(U32, Mu(), q => Some{q}, U32.add(w, U32.add(k, 1)), U32.add(U32.add(w, k), 1), Equal.sym(U32, U32.add(U32.add(w, k), 1), U32.add(w, U32.add(k, 1)), Gr.assoc(w, k, 1)))

def cool.next(b: Bool, +u: U32, +k: U32, +v: U32, +vs: Vs(), e: {Plus(At(vs, u), k) == Some{v} : Mu()}, l: Yes(U32.is_lt(v, 1073741824))) -> Cool(Hot.next(b, u, U32.add(k, 1)), vs):
  match b:
    case True{}:
      %Equal.sym(Mu(), Plus(At(vs, u), U32.add(k, 1)), Some{U32.add(v, 1)}, plus.next(At(vs, u), k, v, e)) : Cool.at(_)
      not.last(U32.is_eq(0, U32.add(v, 1)), v, {==}, l)
    case False{}:
      Unit{}

def small(+m: Mm.Buffers, +v: U32, h: W.In(m, 0, v)) -> Yes(U32.is_lt(v, 1073741824)):
  (+n, h1) = h
  (_, l) = h1
  K.and.l(U32.is_lt(v, 1073741824), U32.is_lt(v, n), l)

# such a place is not the word 0
def var.off(a: Bool, b: Bool, +s: Hot, +u: U32, +k: U32, +d: Sh.Code, +n: U32, +c: U32, +i: U32, +vs: Vs(), +z: Mm.Buffers, +v: U32, +ts: T.Touches(), +two: U32, ea: {Hot.is(s, u, k) == a : Bool}, eb: {Next.is(d, u, U32.add(k, 1)) == b : Bool}, o: Yes(a || b), +e: {Plus(At(vs, u), k) == Some{v} : Mu()}, l: Cool(s, vs),
  t: Xt.Subs(T.Code.touches(d, n, c, i, vs, z), ts), may: Yes(Fi.Touches.may(two, ts))) -> {U32.is_eq(0, v) == False{} : Bool}:
  match a b:
    case True{} _:
      (%e : Cool.at(_); (%hot.is(s, u, k, ea) : Cool(_, vs); l))
    case False{} True{}:
      not.zero(U32.is_eq(0, v), v, {==}, not.one(U32.add(v, 1), two, may.in(ts, T.Touch{True{}, 0, U32.add(v, 1)}, two, next.in(d, u, U32.add(k, 1), n, c, i, vs, z, U32.add(v, 1), ts, eb, plus.next(At(vs, u), k, v, e), t), may)))
    case False{} False{}:
      K.ff({U32.is_eq(0, v) == False{} : Bool}, o)

def told.var.to(+ow: Bool, +q2: Now, +c: Bool, +e: Bool, +s: Hot, +u0: U32, +k: U32, +d: Sh.Code, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, 0, v, x) == Some{y} : Mb()}, +vs: Vs(), f: K.P2(Yes(Hot.is(s, u0, k) || Next.is(d, u0, U32.add(k, 1))), {Now{c, e, Hot.next(Next.is(d, u0, U32.add(k, 1)), u0, U32.add(k, 1)), ow} == q2 : Now}), +ev: {Plus(At(vs, u0), k) == Some{v} : Mu()},
  w3: If(c, Sa.Is(m, u, 0, 3)), w4: If(e, Sa.Is(m, u, 0, 4)), a: Ask(ow, vs, m, u), off: @o: Yes(Hot.is(s, u0, k) || Next.is(d, u0, U32.add(k, 1))) -> {U32.is_eq(0, v) == False{} : Bool}) -> Told(q2, vs, z, y):
  (o, e2) = f
  %e2 : Told(_, vs, z, y)
  told.keep(ow, c, e, Hot.next(Next.is(d, u0, U32.add(k, 1)), u0, U32.add(k, 1)), vs, m, u, z, y, 0, v, x, h, g, (%Equal.sym(Bool, U32.is_eq(0, v), False{}, off(o)) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}; {==}), w3, w4, a,
    cool.next(Next.is(d, u0, U32.add(k, 1)), u0, k, v, vs, ev, small(m, v, Sa.wrote.in.of(m, 0, v, x, z, W.changed(m, 0, v, x, z, h)))))

def told.var(q: Now, +q2: Now, +u0: U32, +k: U32, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, 0, v, x) == Some{y} : Mb()}, +vs: Vs(), +ts: T.Touches(), +two: U32, f: {puts.var(q, u0, k, d) == Some{q2} : Maybe<&2, Now>}, +ev: {Plus(At(vs, u0), k) == Some{v} : Mu()}, a: Told(q, vs, m, u), +t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), +may: Yes(Fi.Touches.may(two, ts))) ->
  Told(q2, vs, z, y):
  match q:
    case Now{+c, +e, +s, +ow}:
      (w3, a1) = a
      (w4, a2) = a1
      (w0, +l) = a2
      told.var.to(ow, q2, c, e, s, u0, k, d, m, u, z, y, v, x, h, g, vs, when(Hot.is(s, u0, k) || Next.is(d, u0, U32.add(k, 1)), Now{c, e, Hot.next(Next.is(d, u0, U32.add(k, 1)), u0, U32.add(k, 1)), ow}, q2, f), ev, w3, w4, w0,
        o => var.off(Hot.is(s, u0, k), Next.is(d, u0, U32.add(k, 1)), s, u0, k, d, n, kk, i, vs, z, v, ts, two, {==}, {==}, o, ev, l, t, may))

def told.spot(s: Spot, +q: Now, +q2: Now, +e: Sh.Exp, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, 0, v, x) == Some{y} : Mb()}, +vs: Vs(), +ts: T.Touches(), +two: U32, +r: Mu(), f: {puts.spot(s, q, e, d) == Some{q2} : Maybe<&2, Now>}, mn: Means(s, r, vs), +er: {r == Some{v} : Mu()}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()},
  a: Told(q, vs, m, u), t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), may: Yes(Fi.Touches.may(two, ts))) -> Told(q2, vs, z, y):
  match s:
    case Spot.k{+k}:
      +e0 : {k == v : U32} = K.some.inj(U32, k, v, Equal.trans(Mu(), Some{k}, r, Some{v}, Equal.sym(Mu(), r, Some{k}, mn), er))
      told.k(U32.is_eq(v, 0), q, q2, m, u, z, y, v, x, h, g, e, n, vs, {==}, (%e0 : {puts.k(U32.is_eq(_, 0), q, _, e) == Some{q2} : Maybe<&2, Now>}; f), ex, a)
    case Spot.var{+u0, +k}:
      told.var(q, q2, u0, k, d, n, kk, i, m, u, z, y, v, x, h, g, vs, ts, two, f, Equal.trans(Mu(), Plus(At(vs, u0), k), r, Some{v}, Equal.sym(Mu(), r, Plus(At(vs, u0), k), mn), er), a, t, may)
    case Spot.other{}:
      K.none.some(Now, Told(q2, vs, z, y), q2, f)

def told.other(q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +v: U32, +x: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, v, x) == Some{y} : Mb()}, e: {U32.is_eq(b, 0) == False{} : Bool}, a: Told(q, vs, m, u)) -> Told(q, vs, z, y):
  match q:
    case Now{+c, +d, +k, +ow}:
      (w3, a1) = a
      (w4, a2) = a1
      (w0, l) = a2
      told.keep(ow, c, d, k, vs, m, u, z, y, b, v, x, h, g, (%Equal.sym(Bool, U32.is_eq(0, b), False{}, Q.eq.sym(b, 0, False{}, e)) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(0, v))) == True{} : Bool}; {==}), w3, w4, w0, l)

def told.at(c: Bool, o: Bool, +q: Now, +q2: Now, +b: U32, +yy: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, v, x) == Some{y} : Mb()}, +vs: Vs(), +ts: T.Touches(), +two: U32, +eo: {U32.is_eq(b, 0) == o : Bool}, f: {puts.at(c, o, q, yy, e, d) == Some{q2} : Maybe<&2, Now>},
  ey: {Me.Exp.eval(yy, n, vs, m) == Some{v} : Mu()}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Told(q, vs, m, u), t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), may: Yes(Fi.Touches.may(two, ts))) -> Told(q2, vs, z, y):
  match c o:
    case True{} True{}:
      +e0 : {b == 0 : U32} = Q.eq.of(b, 0, eo)
      told.spot(Spot.of(yy), q, q2, e, d, n, kk, i, m, u, z, y, v, x, (%e0 : {Me.Write(m, _, v, x) == Some{z} : Mb()}; h), (%e0 : {Me.Write(u, _, v, x) == Some{y} : Mb()}; g), vs, ts, two, Me.Exp.eval(yy, n, vs, m), f, spot(yy, n, vs, m), ey, ex, a, t, may)
    case True{} False{}:
      (%K.some.inj(Now, q, q2, f) : Told(_, vs, z, y); told.other(q, vs, m, u, z, y, b, v, x, h, g, eo, a))
    case False{} _:
      K.none.some(Now, Told(q2, vs, z, y), q2, f)

def writes.to(+r: T.Touches(), +two: U32, +q2: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +b: U32, +v: U32, +x: U32, s: {m == u : Mm.Buffers}, +h: {Me.Write(m, b, v, x) == Some{z} : Mb()}, may: Yes(Fi.Touches.may(two, r)), k: @+y: Mm.Buffers -> @+g: {Me.Write(u, b, v, x) == Some{y} : Mb()} -> Told(q2, vs, z, y)) ->
  Sigma<&2, &2, Mm.Buffers, y => K.P2({Me.Write(u, b, v, x) == Some{y} : Mb()}, Rel(Pp{r, two}, q2, vs, z, y))>:
  +g = {(%s : {Me.Write(_, b, v, x) == Some{z} : Mb()}; h) : {Me.Write(u, b, v, x) == Some{z} : Mb()}}
  (z, (g, ({==}, (may, k(z)(g)))))

def writes(+pp: Pp, +q: Now, +q2: Now, +w: Lf.Put.at, +u: Mm.Buffers, a: Rel(pp, q, Lf.Put.vs(w), Lf.Put.m(w), u), +f: {puts(q, Lf.Put.b(w), Lf.Put.y(w), Lf.Put.e(w), Lf.Put.d(w)) == Some{q2} : Maybe<&2, Now>}, ok: Lf.Put.ok(w, Pp.ts(pp))) ->
  Sigma<&2, &2, Mm.Buffers, u2 => K.P2({Me.Write(u, Lf.Put.b(w), Lf.Put.v(w), Lf.Put.x(w)) == Some{u2} : Maybe<&2, Mm.Buffers>}, Rel(pp, q2, Lf.Put.vs(w), Lf.Put.z(w), u2))>:
  match pp w:
    case Pp{+r, +two} Lf.Put.at{+b, +yy, +e, +d, +n, +kk, +i, +vs, +v, +x, +m, +z}:
      (s, a1) = a
      (+may, t) = a1
      (_, g1) = ok
      (ey, g2) = g1
      (ex, g3) = g2
      (_, g4) = g3
      (tc, +h) = g4
      writes.to(r, two, q2, vs, m, u, z, b, v, x, s, h, may,
        +y => +g => told.at(Sa.Three(b), U32.is_eq(b, 0), q, q2, b, yy, e, d, n, kk, i, m, u, z, y, v, x, h, g, vs, r, two, {==}, f, ey, ex, t, tc, may))

def start(+vs: Vs(), +v: Mm.Buffers, +z: {Me.Read(v, 0, 0) == Some{0} : Mu()}) -> Told(Start(), vs, v, v):
  (Unit{}, (Unit{}, (Inl{(%Equal.sym(Mu(), Me.Read(v, 0, 0), Some{0}, z) : Yes(Nope(_)); {==})}, Unit{})))

def asked(+ws: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, t: Told(Start(), ws, m, u)) -> Ask(False{}, ws, m, u):
  (_, t1) = t
  (_, t2) = t1
  (a, _) = t2
  a

def end.ask(+ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, a: Ask(False{}, ws, w, u)) -> Sa.Alt(Yes(Nope(Me.Read(w, 0, 0))), Stopped(ws)):
  match a:
    case Inl{h}:
      Inl{h}
    case Inr{Tuple{s, _}}:
      Inr{s}

def end.of(+pp: Pp, r: Ms(), -tu: T.Touches(), -tm: T.Touches(), +ws: Vs(), +w: Mm.Buffers, h: Lf.Out(~Pp, ~Now, ~Rel, pp, Start(), r, tu, tm, Me.St{ws, w})) -> Sa.Alt(Yes(Nope(Me.Read(w, 0, 0))), Stopped(ws)):
  match pp h:
    case Pp{+ts, +two} Tuple{+u, Tuple{_, Tuple{Tuple{_, Tuple{_, t}}, _}}}:
      end.ask(ws, w, u, asked(ws, w, u, t))

# LEMMA. From the status 0: the status behind the turn is 0, or the machine stopped
def stops(+two: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, z: {Me.Read(v, 0, 0) == Some{0} : Mu()}, may: Yes(Fi.Touches.may(two, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))), h: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v) == Some{Me.St{ws, w}} : Ms()}) -> Sa.Alt(Yes(Nope(Me.Read(w, 0, 0))), Stopped(ws)):
  +ts = T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)
  end.of(Pp{ts, two}, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v), ts, ts, ws, w, Lf.code(~Pp, ~Now, ~Rel, ~Pp.ts, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~other, ~writes, Pp{ts, two}, Ma.Turn(), Start(), Start(), 0, 0, 0, vs, v, v, Me.St{ws, w}, h, turn.flow(), turn.low(), Tl.subs.all(ts), ({==}, (may, start(vs, v, z)))))
