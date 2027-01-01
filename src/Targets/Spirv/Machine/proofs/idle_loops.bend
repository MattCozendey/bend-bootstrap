# The loop of a lane without work touches what the deal gives it
# ===========================================================
#
# It looks at the boards, pass by pass, finds nothing, decides, stops, and then ends its dispatch. Each pass has the touches that ./idle_fair.bend computed.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Link/proofs/turn_mem.bend as Tm
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./assign.bend as A
import ./together.bend as T
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./control_own.bend as Co
import ./control_sites.bend as Cs
import ./columns.bend as Cl
import ./dispatch_deal.bend as Dd
import ./board_text.bend as Bt
import ./search.bend as S
import ./takes.bend as Tk
import ./lets.bend as L
import ./rooms.bend as Ro
import ./pass.bend as Pa
import ./turns_board.bend as Tu
import ./reads.bend as Re
import ./idle_loop.bend as Il
import ./idle_first.bend as Ifi
import ./idle_reads.bend as Ird
import ./lane_union.bend as Lu
import ./width_touched.bend as Wi
import ./known.bend as Kn
import ./known_zones.bend as Kz
import ./known_less.bend as Le
import ./idle_known.bend as Ik
import ./idle_fair.bend as If
import ./idle_symbols.bend as Is
import ./idle_apart.bend as Ia
import ./idle_zones.bend as Iz

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Nobody shows anything
# ---------------------

def no.more(-P: Data, +n: Nat, h: {1n+n == 0n : Nat}) -> P:
  K.ff(P, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+n, 0n, h))

def none.of(a: Bool, c: Bool, d: Bool, e: Bool, h: {Nat.add(A.One(c), Nat.add(Nat.double(A.One(d)), Nat.double(Nat.double(A.One(e))))) == 0n : Nat}) -> K.P2({c == False{} : Bool}, K.P2({d == False{} : Bool}, {e == False{} : Bool})):
  match c d e:
    case False{} False{} False{}:
      ({==}, ({==}, {==}))
    case False{} False{} True{}:
      no.more(K.P2({False{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, {True{} == False{} : Bool})), 3n, h)
    case False{} True{} False{}:
      no.more(K.P2({False{} == False{} : Bool}, K.P2({True{} == False{} : Bool}, {False{} == False{} : Bool})), 1n, h)
    case False{} True{} True{}:
      no.more(K.P2({False{} == False{} : Bool}, K.P2({True{} == False{} : Bool}, {True{} == False{} : Bool})), 5n, h)
    case True{} False{} False{}:
      no.more(K.P2({True{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, {False{} == False{} : Bool})), 0n, h)
    case True{} False{} True{}:
      no.more(K.P2({True{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, {True{} == False{} : Bool})), 4n, h)
    case True{} True{} False{}:
      no.more(K.P2({True{} == False{} : Bool}, K.P2({True{} == False{} : Bool}, {False{} == False{} : Bool})), 2n, h)
    case True{} True{} True{}:
      no.more(K.P2({True{} == False{} : Bool}, K.P2({True{} == False{} : Bool}, {True{} == False{} : Bool})), 6n, h)

# the four bits of a board word that say something of the lane
def Bits(+x: U32) -> Data:
  K.P2({A.Bit(0n, x) == False{} : Bool}, K.P2({A.Bit(2n, x) == False{} : Bool}, K.P2({A.Bit(3n, x) == False{} : Bool}, {A.Bit(4n, x) == False{} : Bool})))

def bits.of(+x: U32, q: K.P2({A.Free(x) == False{} : Bool}, {A.Open(x) == 0n : Nat})) -> Bits(x):
  match q:
    case Tuple{+a, +o}:
      (a, none.of(A.Bit(0n, x), A.Bit(2n, x), A.Bit(3n, x), A.Bit(4n, x), o))

def bits(+x: U32, +h: {U32.and(x, 29) == 0 : U32}) -> Bits(x):
  bits.of(x, Tk.quiet(x, (%Equal.sym(U32, U32.and(x, 29), 0, h) : {U32.is_ne(_, 0) == False{} : Bool}; {==})))

# no lane has the bit k
def Nobody(+k: Nat, xs: Us()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2({A.Bit(k, x) == False{} : Bool}, Nobody(k, rest))

def nobody.after(n: Nat, +k: Nat, xs: Us(), h: Nobody(k, xs)) -> Nobody(k, Bt.After(n, xs)):
  match n xs h:
    case 0n _ h:
      h
    case 1n+p Nil{} _:
      Unit{}
    case 1n+p Con{_, rest} Tuple{_, more}:
      nobody.after(p, k, rest, more)

def column(n: Nat, +k: Nat, xs: Us(), h: Nobody(k, xs)) -> {Bt.Column(n, k, xs) == Bt.Column(n, k, Nil{}) : Word(n)}:
  match n xs h:
    case 0n _ _:
      {==}
    case 1n+p Nil{} _:
      {==}
    case 1n+(+p) Con{+x, +rest} Tuple{a, more}:
      %Equal.sym(Bool, A.Bit(k, x), False{}, a) : {WCon{_, Bt.Column(p, k, rest)} == WCon{False{}, Bt.Column(p, k, Nil{})} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Bt.Column(p, k, rest), Bt.Column(p, k, Nil{}), column(p, k, rest, more))

def none.col(k: Nat) -> {Cl.Col(k, Nil{}) == 0 : U32}:
  {==}

def col(+k: Nat, +xs: Us(), +h: Nobody(k, xs)) -> {Cl.Col(k, xs) == 0 : U32}:
  Equal.trans(U32, Cl.Col(k, xs), Cl.Col(k, Nil{}), 0, Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Bt.Column(Nu.n32(), k, xs), Bt.Column(Nu.n32(), k, Nil{}), column(Nu.n32(), k, xs, h)), none.col(k))

def Calms(+xs: Us()) -> Data:
  K.P2(Nobody(0n, xs), K.P2(Nobody(2n, xs), K.P2(Nobody(3n, xs), Nobody(4n, xs))))

def calms.more(+x: U32, +xs: Us(), a: Bits(x), b: Calms(xs)) -> Calms(Con{x, xs}):
  match a b:
    case Tuple{a0, Tuple{a2, Tuple{a3, a4}}} Tuple{b0, Tuple{b2, Tuple{b3, b4}}}:
      ((a0, b0), ((a2, b2), ((a3, b3), (a4, b4))))

def calms(xs: Us(), h: Ifi.Calm(xs)) -> Calms(xs):
  match xs h:
    case Nil{} _:
      (Unit{}, (Unit{}, (Unit{}, Unit{})))
    case Con{+x, +rest} Tuple{+a, b}:
      calms.more(x, rest, bits(x, a), calms(rest, b))

# What a variable is, as ./known.bend asks for it
# -----------------------------------------------

def At(+vs: Us(), +ss: Us(), +i: U32, +f: Kn.Fact) -> Data:
  Sigma<&2, &2, U32, +x => K.P2({Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}, Kn.Is(f, x, ss))>

def num(+vs: Us(), +ss: Us(), +i: U32, +d: U32, h: Bt.Vars.has(vs, i, d)) -> At(vs, ss, i, Ik.Num(d)):
  (d, (h, Inl{Is.none(d)}))

# x: what the symbol is
def sym(+vs: Us(), +ss: Us(), +i: U32, +k: U32, +x: U32, h: Bt.Vars.has(vs, i, x), +e: {Kn.Sum([k], ss) == U32.add(x, 0) : U32}) -> At(vs, ss, i, Ik.Sym(k)):
  (x, (h, Inl{(%Equal.sym(U32, Kn.Sum([k], ss), U32.add(x, 0), e) : {x == U32.add(_, 0) : U32}; Is.sym(x))}))

def some(m: Maybe<&2, U32>, +ss: Us(), h: Yes(Maybe.is_some(&2, U32, m))) -> Sigma<&2, &2, U32, +x => K.P2({m == Some{x} : Maybe<&2, U32>}, Kn.Is(Kn.Fact.none{}, x, ss))>:
  match m:
    case Some{+x}:
      (x, ({==}, Unit{}))
    case None{}:
      K.ff(Sigma<&2, &2, U32, +x => K.P2({None{} == Some{x} : Maybe<&2, U32>}, Kn.Is(Kn.Fact.none{}, x, ss))>, h)

def free(+vs: Us(), +ss: Us(), +i: U32, +r: L.Room(vs), +g: L.Yes(L.Ok(i))) -> At(vs, ss, i, Kn.Fact.none{}):
  some(Me.At(U32, vs, i, 0), ss, L.there(vs, i, r, g))

# the other way round
def was.num(+vs: Us(), +ss: Us(), +i: U32, +d: U32, h: At(vs, ss, i, Ik.Num(d))) -> Bt.Vars.has(vs, i, d):
  match h:
    case Tuple{+x, Tuple{+a, Inl{+e}}}:
      %Equal.trans(U32, x, U32.add(0, d), d, e, Gr.zero.l(d)) : Bt.Vars.has(vs, i, _)
      a
    case Tuple{+x, Tuple{+a, Inr{no}}}:
      Empty.absurd(Bt.Vars.has(vs, i, d), no)

def was.sym(+vs: Us(), +ss: Us(), +i: U32, +k: U32, +x: U32, +e: {Kn.Sum([k], ss) == U32.add(x, 0) : U32}, h: At(vs, ss, i, Ik.Sym(k))) -> Bt.Vars.has(vs, i, x):
  match h:
    case Tuple{+y, Tuple{+a, Inl{+g}}}:
      %Equal.trans(U32, y, U32.add(Kn.Sum([k], ss), 0), x, g, (%Equal.sym(U32, Kn.Sum([k], ss), U32.add(x, 0), e) : {U32.add(_, 0) == x : U32}; Equal.sym(U32, x, U32.add(U32.add(x, 0), 0), Is.sym(x)))) : Bt.Vars.has(vs, i, _)
      a
    case Tuple{+y, Tuple{+a, Inr{no}}}:
      Empty.absurd(Bt.Vars.has(vs, i, x), no)

# The loop, and the end
# ---------------------

def Pass() -> Sh.Code:
  G.Group.slice(G.Group.pass())

# the loop from there on, and then the last code, touch only what is in the zones
def Goal(+k: Nat, +n: U32, +vs: Us(), +bs: Mm.Buffers, +zs: Zo.Zones()) -> Data:
  K.P2(Lu.Each(k, Pass(), n, vs, bs, zs), Lu.Then(Lo.Loop.run(k, Ma.V(Ma.Run()), Pass(), n, vs, bs), ws => cs => Zo.Inside(T.Code.touches(Lu.End(), n, 0, 0, ws, cs), zs)))

# too few passes
def zero(+n: U32, +vs: Us(), +bs: Mm.Buffers, +zs: Zo.Zones(), +h: Bt.Vars.has(vs, Ma.Run(), 1)) -> Goal(0n, n, vs, bs, zs):
  (Unit{}, (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{1}, h) :
    Lu.Then(Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, bs}})), ws => cs => Zo.Inside(T.Code.touches(Lu.End(), n, 0, 0, ws, cs), zs)); Unit{}))

def stops.each(k: Nat, +n: U32, +vs: Us(), +bs: Mm.Buffers, +zs: Zo.Zones(), +h: Bt.Vars.has(vs, Ma.Run(), 0)) -> Lu.Each(k, Pass(), n, vs, bs, zs):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{0}, h) : Lu.On(_, K.P2(Zo.Inside(T.Code.touches(Pass(), n, 0, 0, vs, bs), zs), Lu.Then(Me.Code.run(Pass(), n, 0, 0, vs, bs), ws => cs => Lu.Each(p, Pass(), n, ws, cs, zs))))
      Unit{}

# it stopped
def stops(+k: Nat, +n: U32, +vs: Us(), +bs: Mm.Buffers, +zs: Zo.Zones(), +h: Bt.Vars.has(vs, Ma.Run(), 0), +e: Zo.Inside(T.Code.touches(Lu.End(), n, 0, 0, vs, bs), zs)) -> Goal(k, n, vs, bs, zs):
  (stops.each(k, n, vs, bs, zs, h), (%Equal.sym(Maybe<&2, Me.St>, Lo.Loop.run(k, Ma.V(Ma.Run()), Pass(), n, vs, bs), Some{Me.St{vs, bs}}, Il.halts(k, Pass(), n, vs, bs, h)) :
    Lu.Then(_, ws => cs => Zo.Inside(T.Code.touches(Lu.End(), n, 0, 0, ws, cs), zs)); e))

def goal.each(+k: Nat, +n: U32, +vs: Us(), +bs: Mm.Buffers, +zs: Zo.Zones(), g: Goal(k, n, vs, bs, zs)) -> Lu.Each(k, Pass(), n, vs, bs, zs):
  match g:
    case Tuple{a, _}:
      a

def goal.end(+k: Nat, +n: U32, +vs: Us(), +bs: Mm.Buffers, +zs: Zo.Zones(), g: Goal(k, n, vs, bs, zs)) -> Lu.Then(Lo.Loop.run(k, Ma.V(Ma.Run()), Pass(), n, vs, bs), ws => cs => Zo.Inside(T.Code.touches(Lu.End(), n, 0, 0, ws, cs), zs)):
  match g:
    case Tuple{_, b}:
      b

# one more pass. m: how it ends
def step.each(m: Maybe<&2, Me.St>, +k: Nat, +n: U32, +zs: Zo.Zones(), g: Lu.Then(m, ws => cs => Goal(k, n, ws, cs, zs))) -> Lu.Then(m, ws => cs => Lu.Each(k, Pass(), n, ws, cs, zs)):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +cs}}:
      goal.each(k, n, ws, cs, zs, g)

def step.end(m: Maybe<&2, Me.St>, +k: Nat, +n: U32, +zs: Zo.Zones(), g: Lu.Then(m, ws => cs => Goal(k, n, ws, cs, zs))) -> Lu.Then(Me.St.then(m, ws => ds => Lo.Loop.run(k, Ma.V(Ma.Run()), Pass(), n, ws, ds)), ws => cs => Zo.Inside(T.Code.touches(Lu.End(), n, 0, 0, ws, cs), zs)):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +cs}}:
      goal.end(k, n, ws, cs, zs, g)

def step.of(+m: Maybe<&2, Me.St>, +k: Nat, +n: U32, +vs: Us(), +bs: Mm.Buffers, +zs: Zo.Zones(), +h: Bt.Vars.has(vs, Ma.Run(), 1), +i: Zo.Inside(T.Code.touches(Pass(), n, 0, 0, vs, bs), zs), +e: {Me.Code.run(Pass(), n, 0, 0, vs, bs) == m : Maybe<&2, Me.St>}, +g: Lu.Then(m, ws => cs => Goal(k, n, ws, cs, zs))) -> Goal(1n+k, n, vs, bs, zs):
  (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{1}, h) : Lu.On(_, K.P2(Zo.Inside(T.Code.touches(Pass(), n, 0, 0, vs, bs), zs), Lu.Then(Me.Code.run(Pass(), n, 0, 0, vs, bs), ws => cs => Lu.Each(k, Pass(), n, ws, cs, zs))));
    %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pass(), n, 0, 0, vs, bs), m, e) : K.P2(Zo.Inside(T.Code.touches(Pass(), n, 0, 0, vs, bs), zs), Lu.Then(_, ws => cs => Lu.Each(k, Pass(), n, ws, cs, zs)));
    (i, step.each(m, k, n, zs, g)),
   %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{1}, h) : Lu.Then(Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(Pass(), n, 0, 0, vs, bs), ws => ds => Lo.Loop.run(k, Ma.V(Ma.Run()), Pass(), n, ws, ds)), Some{Me.St{vs, bs}})), ws => cs => Zo.Inside(T.Code.touches(Lu.End(), n, 0, 0, ws, cs), zs));
    %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pass(), n, 0, 0, vs, bs), m, e) : Lu.Then(Me.St.then(_, ws => ds => Lo.Loop.run(k, Ma.V(Ma.Run()), Pass(), n, ws, ds)), ws => cs => Zo.Inside(T.Code.touches(Lu.End(), n, 0, 0, ws, cs), zs));
    step.end(m, k, n, zs, g))
