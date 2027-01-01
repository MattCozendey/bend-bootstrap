# What the code that saves a lane touches
# =======================================
#
# L.Save.code and L.Left.code of ./lanes_lane.bend, for a lane that knows where its slice is. Of control the lane touches only words of its own slice (../../Machine/proofs/flow.bend, and by hand the one read of Skip). Of the memory it touches what
# Fail.code touches, and that is nothing when its work did not fail.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/flow.bend as Fl
import ../../Machine/proofs/flow_facts.bend as Fa
import ../../Machine/proofs/flow_text.bend as Ft
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_control.bend as Kc
import ./lanes_lane.bend as L

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Vs() -> Data:
  List<&2, U32>

# Touches inside zones
# --------------------

def both(ts: T.Touches(), +us: T.Touches(), +zs: Zo.Zones(), h: Zo.Inside(ts, zs), +g: Zo.Inside(us, zs)) -> Zo.Inside(T.Both(ts, us), zs):
  match ts h:
    case Nil{} _:
      g
    case Con{t, rest} Tuple{a, r}:
      (a, both(rest, us, zs, r, g))

def next(m: Mu(), -f: U32 -> T.Touches(), +zs: Zo.Zones(), h: @+x: U32 -> @+e: {m == Some{x} : Mu()} -> Zo.Inside(f(x), zs)) -> Zo.Inside(T.Next(m, f), zs):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      h(x)({==})

def after(m: Mst(), -f: Vs() -> Mm.Buffers -> T.Touches(), +zs: Zo.Zones(), h: @+us: Vs() -> @+cs: Mm.Buffers -> @+e: {m == Some{Me.St{us, cs}} : Mst()} -> Zo.Inside(f(us)(cs), zs)) -> Zo.Inside(T.After(m, f), zs):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+us, +cs}}:
      h(us)(cs)({==})

def Of(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> T.Touches():
  T.Code.touches(G.Group.slice(c), n, 0, 0, vs, bs)

def Ran(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Mst():
  Me.Code.run(G.Group.slice(c), n, 0, 0, vs, bs)

def seq(+c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +zs: Zo.Zones(), f: Zo.Inside(Of(c, n, vs, bs), zs), g: @+us: Vs() -> @+cs: Mm.Buffers -> @+e: {Ran(c, n, vs, bs) == Some{Me.St{us, cs}} : Mst()} -> Zo.Inside(Of(d, n, us, cs), zs)) -> Zo.Inside(Of(G.Seq(c, d), n, vs, bs), zs):
  both(Of(c, n, vs, bs), T.After(Ran(c, n, vs, bs), us => cs => Of(d, n, us, cs)), zs, f, after(Ran(c, n, vs, bs), us => cs => Of(d, n, us, cs), zs, g))

def pick(z: Bool, +ts: T.Touches(), +A: Mst(), +st: Me.St, +zs: Zo.Zones(), h: {z == True{} : Bool} -> Zo.Inside(ts, zs)) -> Zo.Inside(T.Both(Bool.pick(T.Touches(), z, ts, Nil{}), T.After(Bool.pick(Mst(), z, A, Some{st}), us => cs => Nil{})), zs):
  match z:
    case True{}:
      both(ts, T.After(A, us => cs => Nil{}), zs, h({==}), after(A, us => cs => Nil{}, zs, us => cs => e => Unit{}))
    case False{}:
      after(Some{st}, us => cs => Nil{}, zs, us => cs => e => Unit{})

def when(+t: Sh.Exp, +c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +zs: Zo.Zones(), f: Zo.Inside(T.Exp.touches(t, n, vs, bs), zs), g: @+x: U32 -> @+e: {Me.Exp.eval(t, n, vs, bs) == Some{x} : Mu()} -> @+o: {U32.is_ne(x, 0) == True{} : Bool} -> Zo.Inside(T.Code.touches(c, n, 0, 0, vs, bs), zs)) ->
  Zo.Inside(T.Code.touches(Sh.Code.if{t, c, Sh.Code.end{}, Sh.Code.end{}}, n, 0, 0, vs, bs), zs):
  both(T.Exp.touches(t, n, vs, bs), T.Next(Me.Exp.eval(t, n, vs, bs), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(c, n, 0, 0, vs, bs), Nil{}), T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(c, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}), us => cs => Nil{}))), zs, f,
    next(Me.Exp.eval(t, n, vs, bs), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(c, n, 0, 0, vs, bs), Nil{}), T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(c, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}), us => cs => Nil{})), zs,
      x => e => pick(U32.is_ne(x, 0), T.Code.touches(c, n, 0, 0, vs, bs), Me.Code.run(c, n, 0, 0, vs, bs), Me.St{vs, bs}, zs, o => g(x)(e)(o))))

# a test that never holds
def no.pick(z: Bool, +A: Mst(), +st: Me.St, +s: Me.St, no: {z == False{} : Bool}, h: {Me.St.then(Bool.pick(Mst(), z, A, Some{st}), us => cs => Some{Me.St{us, cs}}) == Some{s} : Mst()}) -> {Me.St.then(Some{st}, us => cs => Some{Me.St{us, cs}}) == Some{s} : Mst()}:
  match z:
    case True{}:
      K.ft({Me.St.then(Some{st}, us => cs => Some{Me.St{us, cs}}) == Some{s} : Mst()}, no)
    case False{}:
      h

def no.run(m: Mu(), +A: Mst(), +vs: Vs(), +bs: Mm.Buffers, +s: Me.St, no: @+x: U32 -> @+e: {m == Some{x} : Mu()} -> {U32.is_ne(x, 0) == False{} : Bool}, h: {Maybe.bind(&2, U32, Me.St, m, x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), A, Some{Me.St{vs, bs}}), us => cs => Some{Me.St{us, cs}})) == Some{s} : Mst()}) -> {Me.St{vs, bs} == s : Me.St}:
  match m:
    case None{}:
      K.none.some(Me.St, {Me.St{vs, bs} == s : Me.St}, s, h)
    case Some{+x}:
      K.some.inj(Me.St, Me.St{vs, bs}, s, no.pick(U32.is_ne(x, 0), A, Me.St{vs, bs}, s, no(x)({==}), h))

# The own words of control
# ------------------------

def Mine(+l: Nat, +two: Nat, +b: Bool, +w: U32) -> Zo.Zones():
  D.Zones(l, C.Row(C.Control(two, b, w), 0, 0n))

def zoned(ts: T.Touches(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, h: Fl.All.flow(ts, Nil{}, n, Fl.At{l, two, b, w})) -> Zo.Inside(ts, Mine(l, two, b, w)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{Inl{a}, more}:
      (a, zoned(rest, l, two, b, w, n, more))
    case Con{+t, rest} Tuple{Inr{Tuple{ws, Tuple{ds, Tuple{g, no}}}}, more}:
      Empty.absurd(Zo.Inside(Con{t, rest}, Mine(l, two, b, w)), no)

# the bank that the lane reads
def Banked(+b: Bool, +vs: Vs()) -> Data:
  {Me.At(U32, vs, G.Bank(), 0) == Some{Me.Bit(b)} : Mu()}

def holds(b: Bool, +vs: Vs(), h: Banked(b, vs)) -> Fa.Holds(Ft.Bank(b), vs):
  match b h:
    case True{} h:
      ((%Equal.sym(Mu(), Me.At(U32, vs, G.Bank(), 0), Some{1}, h) : Fa.Is(_, 1); {==}), Unit{})
    case False{} h:
      ((%Equal.sym(Mu(), Me.At(U32, vs, G.Bank(), 0), Some{0}, h) : Fa.Is(_, 0); {==}), Unit{})

# what the lane knows
def Knows(+l: Nat, +two: Nat, +b: Bool, +w: U32, +vs: Vs()) -> Data:
  K.P2(Fl.Lane(Fl.At{l, two, b, w}, vs), Banked(b, vs))

# a code with no open site
def Shut(+c: Sh.Code, +l: Nat, +two: Nat, +b: Bool, +w: U32) -> Data:
  {Fl.Code.open(G.Group.slice(c), Nil{}, Ft.Bank(b), Fl.At{l, two, b, w}) == Nil{} : To.Sites()}

def Stays(+c: Sh.Code) -> Data:
  K.P2(Yes(To.Code.leaves(G.Group.slice(c), Fl.Ends())), Yes(To.Code.leaves(G.Group.slice(c), [G.Bank()])))

def part.by(+c: Sh.Code, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), lv: Stays(c), g: Knows(l, two, b, w, vs), +s: Shut(c, l, two, b, w)) -> Fl.All.flow(Of(c, n, vs, bs), Nil{}, n, Fl.At{l, two, b, w}):
  match lv g:
    case Tuple{+v, _} Tuple{+g, +k}:
      %s : Fl.All.flow(Of(c, n, vs, bs), _, n, Fl.At{l, two, b, w})
      Fl.code(G.Group.slice(c), Nil{}, Ft.Bank(b), n, 0, 0, Fl.At{l, two, b, w}, vs, bs, f, o, v, g, holds(b, vs, k))

def part(+c: Sh.Code, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +lv: Stays(c), +g: Knows(l, two, b, w, vs), +s: Shut(c, l, two, b, w)) -> Zo.Inside(Of(c, n, vs, bs), Mine(l, two, b, w)):
  zoned(Of(c, n, vs, bs), l, two, b, w, n, part.by(c, l, two, b, w, n, vs, bs, f, o, lv, g, s))

def bank.by(+b: Bool, +vs: Vs(), +us: Vs(), k: Banked(b, vs), h: To.Kept([G.Bank()], vs, us)) -> Banked(b, us):
  match h:
    case Tuple{+e, _}:
      %e : {_ == Some{Me.Bit(b)} : Mu()}
      k

def lane(+c: Sh.Code, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +cs: Mm.Buffers, lv: Stays(c), g: Knows(l, two, b, w, vs), +e: {Ran(c, n, vs, bs) == Some{Me.St{us, cs}} : Mst()}) -> Knows(l, two, b, w, us):
  match lv g:
    case Tuple{+v, +z} Tuple{+g, +k}:
      (Fl.lane.ran(Fl.At{l, two, b, w}, G.Group.slice(c), n, 0, 0, vs, bs, us, cs, v, g, e), bank.by(b, vs, us, k, To.kept(G.Group.slice(c), n, 0, 0, [G.Bank()], vs, vs, bs, Me.St{us, cs}, e, z, To.kept.all([G.Bank()], vs))))

def shut.wrong(l: Nat, +two: Nat, b: Bool, +w: U32) -> Shut(G.Wrong(), l, two, b, w):
  match l b:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      {==}

def shut.machine(l: Nat, +two: Nat, b: Bool, +w: U32) -> Shut(Ma.Machine.save(), l, two, b, w):
  match l b:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      {==}

def shut.kept(l: Nat, +two: Nat, b: Bool, +w: U32) -> Shut(L.Kept.code(), l, two, b, w):
  match l b:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      {==}

def One() -> Sh.Code:
  Ma.Let(G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End())

def Four() -> Sh.Code:
  G.Hold(G.K(17), G.K(4), Ma.End())

def Cut() -> Sh.Code:
  G.Hold(G.K(G.At.ready()), Ma.And(G.V(G.Ready()), L.Left.bits()), Ma.End())

def shut.one(l: Nat, +two: Nat, b: Bool, +w: U32) -> Shut(One(), l, two, b, w):
  match l b:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      {==}

def shut.four(l: Nat, +two: Nat, b: Bool, +w: U32) -> Shut(Four(), l, two, b, w):
  match l b:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      {==}

def shut.cut(l: Nat, +two: Nat, b: Bool, +w: U32) -> Shut(Cut(), l, two, b, w):
  match l b:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      {==}

# Skip reads the record of the entry Fc, when Fc is below 8
# ---------------------------------------------------------

def Foot(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, C.Size(two)))

def Spot(+l: Nat, +two: Nat, +c: U32) -> U32:
  U32.add(Foot(l, two), U32.add(Gr.U(Co.Rel(two)), c))

def Word.of(+l: Nat, +two: Nat, +a: U32) -> Mu():
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.shl{}, a, 1), c => Some{U32.add(64, c)}), z => Some{U32.add(Gr.U(Co.Rel(two)), z)}), y => Some{U32.add(Foot(l, two), y)})

def entry.at(+l: Nat, +two: Nat, +b: Bool, +w: U32, +a: U32, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +e: {Word.of(l, two, a) == Some{j} : Mu()}, h: Kn.Has(Kc.Below(8n), a, 0)) -> Yes(Zo.Zones.have(Mine(l, two, b, w), T.Touch{False{}, 0, j})):
  match h:
    case Inl{+q}:
      Cs.link.at(l, two, b, w, False{}, 78, j, f, o, {==}, K.some.inj(U32, Spot(l, two, 78), j, (%q : {Word.of(l, two, _) == Some{j} : Mu()}; e)))
    case Inr{Inl{+q}}:
      Cs.link.at(l, two, b, w, False{}, 76, j, f, o, {==}, K.some.inj(U32, Spot(l, two, 76), j, (%q : {Word.of(l, two, _) == Some{j} : Mu()}; e)))
    case Inr{Inr{Inl{+q}}}:
      Cs.link.at(l, two, b, w, False{}, 74, j, f, o, {==}, K.some.inj(U32, Spot(l, two, 74), j, (%q : {Word.of(l, two, _) == Some{j} : Mu()}; e)))
    case Inr{Inr{Inr{Inl{+q}}}}:
      Cs.link.at(l, two, b, w, False{}, 72, j, f, o, {==}, K.some.inj(U32, Spot(l, two, 72), j, (%q : {Word.of(l, two, _) == Some{j} : Mu()}; e)))
    case Inr{Inr{Inr{Inr{Inl{+q}}}}}:
      Cs.link.at(l, two, b, w, False{}, 70, j, f, o, {==}, K.some.inj(U32, Spot(l, two, 70), j, (%q : {Word.of(l, two, _) == Some{j} : Mu()}; e)))
    case Inr{Inr{Inr{Inr{Inr{Inl{+q}}}}}}:
      Cs.link.at(l, two, b, w, False{}, 68, j, f, o, {==}, K.some.inj(U32, Spot(l, two, 68), j, (%q : {Word.of(l, two, _) == Some{j} : Mu()}; e)))
    case Inr{Inr{Inr{Inr{Inr{Inr{Inl{+q}}}}}}}:
      Cs.link.at(l, two, b, w, False{}, 66, j, f, o, {==}, K.some.inj(U32, Spot(l, two, 66), j, (%q : {Word.of(l, two, _) == Some{j} : Mu()}; e)))
    case Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{+q}}}}}}}}:
      Cs.link.at(l, two, b, w, False{}, 64, j, f, o, {==}, K.some.inj(U32, Spot(l, two, 64), j, (%q : {Word.of(l, two, _) == Some{j} : Mu()}; e)))
    case Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{no}}}}}}}}:
      Empty.absurd(Yes(Zo.Zones.have(Mine(l, two, b, w), T.Touch{False{}, 0, j})), no)

def At(+vs: Vs(), +i: U32) -> Mu():
  Me.At(U32, vs, i, 0)

def Place() -> Sh.Exp:
  Ma.Add(Ma.V(G.Base()), Ma.Add(Ma.V(G.Rel()), Ma.Add(Ma.K(64), Ma.Shl(Ma.V(G.Fc()), 1))))

def place(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +n: U32, +a: U32, +hb: {At(vs, G.Base()) == Some{Foot(l, two)} : Mu()}, +hr: {At(vs, G.Rel()) == Some{Gr.U(Co.Rel(two))} : Mu()}, +ha: {At(vs, G.Fc()) == Some{a} : Mu()}) -> {Me.Exp.eval(Place(), n, vs, bs) == Word.of(l, two, a) : Mu()}:
  %Equal.sym(Mu(), At(vs, G.Base()), Some{Foot(l, two)}, hb) : {Maybe.bind(&2, U32, U32, _, +x => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, At(vs, G.Rel()), +y => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, At(vs, G.Fc()), c => Me.Bin.eval(Sh.Bin.shl{}, c, 1)), c => Some{U32.add(64, c)}), z => Some{U32.add(y, z)})), y => Some{U32.add(x, y)})) == Word.of(l, two, a) : Mu()}
  %Equal.sym(Mu(), At(vs, G.Rel()), Some{Gr.U(Co.Rel(two))}, hr) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +y => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, At(vs, G.Fc()), c => Me.Bin.eval(Sh.Bin.shl{}, c, 1)), c => Some{U32.add(64, c)}), z => Some{U32.add(y, z)})), y => Some{U32.add(Foot(l, two), y)}) == Word.of(l, two, a) : Mu()}
  %Equal.sym(Mu(), At(vs, G.Fc()), Some{a}, ha) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, c => Me.Bin.eval(Sh.Bin.shl{}, c, 1)), c => Some{U32.add(64, c)}), z => Some{U32.add(Gr.U(Co.Rel(two)), z)}), y => Some{U32.add(Foot(l, two), y)}) == Word.of(l, two, a) : Mu()}
  {==}

# the variable Fc, when the test of Skip holds
def Few(+vs: Vs()) -> Data:
  Sigma<&2, &2, U32, a => K.P2({At(vs, G.Fc()) == Some{a} : Mu()}, Kn.Has(Kc.Below(8n), a, 0))>

def few.at(m: Mu(), +y: U32, e: {Maybe.bind(&2, U32, U32, m, a => Me.Bin.eval(Sh.Bin.lt{}, a, 8)) == Some{y} : Mu()}, +o: {U32.is_ne(y, 0) == True{} : Bool}) -> Sigma<&2, &2, U32, a => K.P2({m == Some{a} : Mu()}, Kn.Has(Kc.Below(8n), a, 0))>:
  match m:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, U32, a => K.P2({None{} == Some{a} : Mu()}, Kn.Has(Kc.Below(8n), a, 0))>, y, e)
    case Some{+a}:
      (a, ({==}, Kc.below(a, 8, Kc.bit.ne(U32.is_lt(a, 8), (%Equal.sym(U32, Me.Bit(U32.is_lt(a, 8)), y, K.some.inj(U32, Me.Bit(U32.is_lt(a, 8)), y, e)) : {U32.is_ne(_, 0) == True{} : Bool}; o)))))

def few(+vs: Vs(), +x: U32, +e: {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, At(vs, G.Fc()), +a => Maybe.bind(&2, U32, U32, At(vs, G.Ripe()), b => Me.Bin.eval(Sh.Bin.lt{}, a, b))), +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, At(vs, G.Fc()), c => Me.Bin.eval(Sh.Bin.lt{}, c, 8)), b => Me.Bin.eval(Sh.Bin.and{}, a, b))) == Some{x} : Mu()}, +o: {U32.is_ne(x, 0) == True{} : Bool}) -> Few(vs):
  Kc.ands(Maybe.bind(&2, U32, U32, At(vs, G.Fc()), +a => Maybe.bind(&2, U32, U32, At(vs, G.Ripe()), b => Me.Bin.eval(Sh.Bin.lt{}, a, b))), Maybe.bind(&2, U32, U32, At(vs, G.Fc()), c => Me.Bin.eval(Sh.Bin.lt{}, c, 8)), x, Few(vs), e, o,
    a => b => p => q => r => t => few.at(At(vs, G.Fc()), b, r, t))

def skip.read(+l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), g: Knows(l, two, b, w, vs), h: Few(vs)) -> Zo.Inside(T.Exp.touches(Ma.Eq(Sh.Exp.at{0, Place()}, Ma.K(0)), n, vs, bs), Mine(l, two, b, w)):
  match g h:
    case Tuple{Tuple{+hb, +hr}, _} Tuple{+a, Tuple{+ha, +k}}:
      both(T.Next(Me.Exp.eval(Place(), n, vs, bs), j => [T.Touch{False{}, 0, j}]), Nil{}, Mine(l, two, b, w), next(Me.Exp.eval(Place(), n, vs, bs), j => [T.Touch{False{}, 0, j}], Mine(l, two, b, w),
        j => e => (entry.at(l, two, b, w, a, j, f, o, (%place(l, two, vs, bs, n, a, hb, hr, ha) : {_ == Some{j} : Mu()}; e), k), Unit{})), Unit{})

def skip(+l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, w, vs)) -> Zo.Inside(Of(G.Skip(), n, vs, bs), Mine(l, two, b, w)):
  when(Ma.And(Ma.Lt(Ma.V(G.Fc()), Ma.V(G.Ripe())), Ma.Lt(Ma.V(G.Fc()), Ma.K(8))), Sh.Code.if{Ma.Eq(Sh.Exp.at{0, Place()}, Ma.K(0)), G.Group.slice(One()), Sh.Code.end{}, Sh.Code.end{}}, n, vs, bs, Mine(l, two, b, w), Unit{},
    x => e => q => when(Ma.Eq(Sh.Exp.at{0, Place()}, Ma.K(0)), G.Group.slice(One()), n, vs, bs, Mine(l, two, b, w), skip.read(l, two, b, w, n, vs, bs, f, o, g, few(vs, x, e, q)),
      y => r => t => part(One(), l, two, b, w, n, vs, bs, f, o, ({==}, {==}), g, shut.one(l, two, b, w))))

# Behind Fail.code
# ----------------

def Rest() -> Sh.Code:
  G.Seq(Ma.Machine.save(), G.Seq(G.Skip(), L.Kept.code()))

def rest(+l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, w, vs)) -> Zo.Inside(Of(Rest(), n, vs, bs), Mine(l, two, b, w)):
  seq(Ma.Machine.save(), G.Seq(G.Skip(), L.Kept.code()), n, vs, bs, Mine(l, two, b, w), part(Ma.Machine.save(), l, two, b, w, n, vs, bs, f, o, ({==}, {==}), g, shut.machine(l, two, b, w)),
    us => cs => e => seq(G.Skip(), L.Kept.code(), n, us, cs, Mine(l, two, b, w), skip(l, two, b, w, n, us, cs, f, o, lane(Ma.Machine.save(), l, two, b, w, n, vs, bs, us, cs, ({==}, {==}), g, e)),
      ws => ds => d => part(L.Kept.code(), l, two, b, w, n, ws, ds, f, o, ({==}, {==}), lane(G.Skip(), l, two, b, w, n, us, cs, ws, ds, ({==}, {==}), lane(Ma.Machine.save(), l, two, b, w, n, vs, bs, us, cs, ({==}, {==}), g, e), d), shut.kept(l, two, b, w))))

# In the deal
# -----------

def deal(ts: T.Touches(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), h: Zo.Inside(ts, Mine(l, two, b, w))) -> Zo.Inside(ts, D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs)))):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{a, r}:
      (Dd.control(l, two, b, w, code, arr, xs, t, a), deal(rest, l, two, b, w, code, arr, xs, r))

# LEMMA. What L.Save.code touches, when what Fail.code touches there is in the zones of the lane. All of the other words are of its slice
def save(+l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, w, vs),
  fail: @+us: Vs() -> @+cs: Mm.Buffers -> @+e: {Ran(G.Wrong(), n, vs, bs) == Some{Me.St{us, cs}} : Mst()} -> Zo.Inside(Of(L.Fail.code(), n, us, cs), D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs))))) ->
  Zo.Inside(Of(L.Save.code(), n, vs, bs), D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs)))):
  +zs = {D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs))) : Zo.Zones()}
  seq(G.Wrong(), G.Seq(L.Fail.code(), Rest()), n, vs, bs, zs, deal(Of(G.Wrong(), n, vs, bs), l, two, b, w, code, arr, xs, part(G.Wrong(), l, two, b, w, n, vs, bs, f, o, ({==}, {==}), g, shut.wrong(l, two, b, w))),
    us => cs => e => seq(L.Fail.code(), Rest(), n, us, cs, zs, fail(us)(cs)(e),
      ws => ds => d => deal(Of(Rest(), n, ws, ds), l, two, b, w, code, arr, xs, rest(l, two, b, w, n, ws, ds, f, o, lane(L.Fail.code(), l, two, b, w, n, us, cs, ws, ds, ({==}, {==}), lane(G.Wrong(), l, two, b, w, n, vs, bs, us, cs, ({==}, {==}), g, e), d)))))

def left(+l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, w, vs), h: Zo.Inside(Of(L.Save.code(), n, vs, bs), D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs))))) ->
  Zo.Inside(Of(L.Left.code(), n, vs, bs), D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs)))):
  +zs = {D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs))) : Zo.Zones()}
  seq(L.Left.save(), Cut(), n, vs, bs, zs,
    seq(L.Save.code(), Four(), n, vs, bs, zs, h, us => cs => e => deal(Of(Four(), n, us, cs), l, two, b, w, code, arr, xs, part(Four(), l, two, b, w, n, us, cs, f, o, ({==}, {==}), lane(L.Save.code(), l, two, b, w, n, vs, bs, us, cs, ({==}, {==}), g, e), shut.four(l, two, b, w)))),
    us => cs => e => deal(Of(Cut(), n, us, cs), l, two, b, w, code, arr, xs, part(Cut(), l, two, b, w, n, us, cs, f, o, ({==}, {==}), lane(L.Left.save(), l, two, b, w, n, vs, bs, us, cs, ({==}, {==}), g, e), shut.cut(l, two, b, w))))

# Nothing failed
# --------------

# the word 0 of the slice is no fault
def no.six.at(b: Bool, +v: U32, +y: U32, +q: {U32.is_eq(v, 6) == b : Bool}, +s: {U32.is_ne(v, 0) == False{} : Bool}, +e: {Some{Me.Bit(U32.is_eq(v, 6))} == Some{y} : Mu()}, +o: {U32.is_ne(y, 0) == True{} : Bool}) -> Empty:
  match b:
    case True{}:
      K.ft(Empty, (%No.eq.of(v, 6, q) : {U32.is_ne(_, 0) == False{} : Bool}; s))
    case False{}:
      K.ff(Empty, (%q : {U32.is_ne(Me.Bit(_), 0) == True{} : Bool}; %Equal.sym(U32, Me.Bit(U32.is_eq(v, 6)), y, K.some.inj(U32, Me.Bit(U32.is_eq(v, 6)), y, e)) : {U32.is_ne(_, 0) == True{} : Bool}; o))

def no.six(m: Mu(), +y: U32, s: {U32.is_ne(Maybe.default(&2, U32, m, 0), 0) == False{} : Bool}, e: {Maybe.bind(&2, U32, U32, m, a => Me.Bin.eval(Sh.Bin.eq{}, a, 6)) == Some{y} : Mu()}, o: {U32.is_ne(y, 0) == True{} : Bool}) -> Empty:
  match m:
    case None{}:
      K.none.some(U32, Empty, y, e)
    case Some{+v}:
      no.six.at(U32.is_eq(v, 6), v, y, {==}, s, e, o)

# Fail.code reads only variables when Fail is 0
def no.fail(k: Mu(), +x: U32, e: {Maybe.bind(&2, U32, U32, k, y => Me.Bin.eval(Sh.Bin.and{}, 0, y)) == Some{x} : Mu()}, o: {U32.is_ne(x, 0) == True{} : Bool}) -> Empty:
  match k:
    case None{}:
      K.none.some(U32, Empty, x, e)
    case Some{+y}:
      K.ff(Empty, Kc.and.l.if(True{}, 0, y, {==}, Kc.ne.some(0, y, x, e, o)))

def Lost() -> Sh.Code:
  G.Seq(G.Drops(G.K(0)), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Say(G.K(3), Ma.End()))))))

def nothing(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +zs: Zo.Zones(), +h: {Me.At(U32, vs, G.Fail(), 0) == Some{0} : Mu()}) -> Zo.Inside(Of(L.Fail.code(), n, vs, bs), zs):
  when(Ma.And(G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0))), G.Group.slice(Lost()), n, vs, bs, zs, Unit{},
    x => e => o => Empty.absurd(Zo.Inside(T.Code.touches(G.Group.slice(Lost()), n, 0, 0, vs, bs), zs), no.fail(Me.Exp.eval(Ma.Ne(G.Lent(), G.K(0)), n, vs, bs), x,
      (%h : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Ma.Ne(G.Lent(), G.K(0)), n, vs, bs), b => Me.Bin.eval(Sh.Bin.and{}, a, b))) == Some{x} : Mu()}; e), o)))

def ne.no(b: Bool, +z: Bool, +e: {z == b : Bool}, no: {b == True{} : Bool} -> Empty) -> {z == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({z == False{} : Bool}, no({==}))
    case False{}:
      e

def Zero() -> Sh.Exp:
  Sh.Exp.at{0, Ma.Add(Ma.V(G.Base()), Ma.K(0))}

def Asks() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Zero(), G.K(6)))

def Fault() -> Sh.Code:
  Ma.Put(0, G.K(0), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()))

def asked(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +s: {U32.is_ne(Maybe.default(&2, U32, Me.Exp.eval(Zero(), n, vs, bs), 0), 0) == False{} : Bool}, +e: {Me.Exp.eval(Asks(), n, vs, bs) == Some{x} : Mu()}, +o: {U32.is_ne(x, 0) == True{} : Bool}) -> Empty:
  Kc.ands(Me.Exp.eval(Ma.Ne(G.Lent(), G.K(0)), n, vs, bs), Me.Exp.eval(Ma.Eq(Zero(), G.K(6)), n, vs, bs), x, Empty, e, o, a => b => p => q => r => t => no.six(Me.Exp.eval(Zero(), n, vs, bs), b, s, r, t))

# Wrong does nothing when the word 0 of the slice is no fault
def same(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +cs: Mm.Buffers, +s: {U32.is_ne(Maybe.default(&2, U32, Me.Exp.eval(Zero(), n, vs, bs), 0), 0) == False{} : Bool}, +e: {Ran(G.Wrong(), n, vs, bs) == Some{Me.St{us, cs}} : Mst()}) -> {Me.St{vs, bs} == Me.St{us, cs} : Me.St}:
  no.run(Me.Exp.eval(Asks(), n, vs, bs), Me.Code.run(G.Group.slice(Fault()), n, 0, 0, vs, bs), vs, bs, Me.St{us, cs}, x => q => ne.no(U32.is_ne(x, 0), U32.is_ne(x, 0), {==}, o => asked(n, vs, bs, x, s, q, o)), e)

# LEMMA. No fault, and Fail is 0
def clean(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +cs: Mm.Buffers, +zs: Zo.Zones(), +h: {Me.At(U32, vs, G.Fail(), 0) == Some{0} : Mu()}, +s: {U32.is_ne(Maybe.default(&2, U32, Me.Exp.eval(Zero(), n, vs, bs), 0), 0) == False{} : Bool}, +e: {Ran(G.Wrong(), n, vs, bs) == Some{Me.St{us, cs}} : Mst()}) ->
  Zo.Inside(Of(L.Fail.code(), n, us, cs), zs):
  %same(n, vs, bs, us, cs, s, e) : Zo.Inside(Of(L.Fail.code(), n, Cd.St.vs(_), Cd.St.bs(_)), zs)
  nothing(n, vs, bs, zs, h)
