import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../impl.bend as Ma
import ../group.bend as G
import ./operand.bend as O
import ./words.bend as Wo
import ./together.bend as T
import ./zones.bend as Zo
import ./width_text.bend as Wt
import ./width.bend as W

# What a lane touches before it knows whether it takes part
# =========================================================
#
# Only the word 4 of the program, which has the size of a slice. A lane that takes no part touches nothing else in the whole dispatch.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Xs() -> Data:
  List<&2, U32>

def Size4() -> T.Touch:
  T.Touch{False{}, 3, 4}

def Has(+zs: Zo.Zones()) -> Data:
  Yes(Zo.Zones.have(zs, Size4()))

def both(xs: T.Touches(), +ys: T.Touches(), +zs: Zo.Zones(), h: Zo.Inside(xs, zs), g: Zo.Inside(ys, zs)) -> Zo.Inside(T.Both(xs, ys), zs):
  match xs h:
    case Nil{} _:
      g
    case Con{+x, +rest} Tuple{a, b}:
      (a, both(rest, ys, zs, b, g))

# a set whose value is x
def set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +x: U32, +zs: Zo.Zones(), h: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, a: Zo.Inside(T.Exp.touches(e, n, vs, bs), zs), b: Zo.Inside(T.Code.touches(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs), zs)) ->
  Zo.Inside(T.Code.touches(Sh.Code.set{i, e, d}, n, 0, 0, vs, bs), zs):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, bs), Some{x}, h) : Zo.Inside(T.Both(T.Exp.touches(e, n, vs, bs), T.Next(_, y => T.Code.touches(d, n, 0, 0, Me.With(U32, vs, i, 0, y), bs))), zs)
  both(T.Exp.touches(e, n, vs, bs), T.Code.touches(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs), zs, a, b)

def nothing(m: Maybe<&2, Me.St>) -> {T.After(m, ws => cs => Nil{}) == Nil{} : T.Touches()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{ws, cs}}:
      {==}

def when.bit(q: Bool, +a: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +zs: Zo.Zones(), h: @e: Yes(q) -> Zo.Inside(T.Code.touches(a, n, 0, 0, vs, bs), zs)) ->
  Zo.Inside(T.Both(Bool.pick(T.Touches(), U32.is_ne(Me.Bit(q), 0), T.Code.touches(a, n, 0, 0, vs, bs), Nil{}), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(Me.Bit(q), 0), Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}), ws => cs => Nil{})), zs):
  match q:
    case True{}:
      both(T.Code.touches(a, n, 0, 0, vs, bs), T.After(Me.Code.run(a, n, 0, 0, vs, bs), ws => cs => Nil{}), zs, h({==}), (%Equal.sym(T.Touches(), T.After(Me.Code.run(a, n, 0, 0, vs, bs), ws => cs => Nil{}), Nil{}, nothing(Me.Code.run(a, n, 0, 0, vs, bs))) : Zo.Inside(_, zs); Unit{}))
    case False{}:
      Unit{}

# a code under a condition, which is q
def when(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +q: Bool, +zs: Zo.Zones(), e: {Me.Exp.eval(t, n, vs, bs) == Some{Me.Bit(q)} : Maybe<&2, U32>}, i: Zo.Inside(T.Exp.touches(t, n, vs, bs), zs), h: @e: Yes(q) -> Zo.Inside(T.Code.touches(a, n, 0, 0, vs, bs), zs)) ->
  Zo.Inside(T.Code.touches(G.When(t, a), n, 0, 0, vs, bs), zs):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{Me.Bit(q)}, e) :
    Zo.Inside(T.Both(T.Exp.touches(t, n, vs, bs), T.Next(_, +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, 0, 0, vs, bs), Nil{}), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}), ws => cs => Nil{})))), zs)
  both(T.Exp.touches(t, n, vs, bs), T.Both(Bool.pick(T.Touches(), U32.is_ne(Me.Bit(q), 0), T.Code.touches(a, n, 0, 0, vs, bs), Nil{}), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(Me.Bit(q), 0), Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}), ws => cs => Nil{})), zs, i,
    when.bit(q, a, n, vs, bs, zs, h))

# The width
# ---------

def floors(+n: Nat, +size: U32, +l: U32, +bs: Mm.Buffers, +x: U32, +d: Sh.Code, +zs: Zo.Zones(), h: Zo.Inside(T.Code.touches(d, l, 0, 0, W.With.w(n, size, W.Floor(x)), bs), zs)) -> Zo.Inside(T.Code.touches(G.Floor(G.Vars(), d), l, 0, 0, W.With.w(n, size, x), bs), zs):
  +v = G.Vars()
  +x1 = W.Up(x, 1n)
  +x2 = W.Up(x1, 2n)
  +x3 = W.Up(x2, 4n)
  +e4 = Ma.Shr(Ma.Add(G.V(v), G.K(1)), 1)
  +d4 = Ma.Let(v, e4, d)
  +e3 = Ma.Join(G.V(v), Ma.Shr(G.V(v), 4))
  +d3 = Ma.Let(v, e3, d4)
  +e2 = Ma.Join(G.V(v), Ma.Shr(G.V(v), 2))
  +d2 = Ma.Let(v, e2, d3)
  +e1 = Ma.Join(G.V(v), Ma.Shr(G.V(v), 1))
  set(v, e1, d2, l, W.With.w(n, size, x), bs, x1, zs, W.up(n, size, l, bs, x, 1, Wo.shr(x, 1)), Unit{}, set(v, e2, d3, l, W.With.w(n, size, x1), bs, x2, zs, W.up(n, size, l, bs, x1, 2, Wo.shr(x1, 2)), Unit{},
    set(v, e3, d4, l, W.With.w(n, size, x2), bs, x3, zs, W.up(n, size, l, bs, x2, 4, Wo.shr(x2, 4)), Unit{}, set(v, e4, d, l, W.With.w(n, size, x3), bs, W.Floor(x), zs,
      W.op(Sh.Bin.shr{}, Ma.Add(G.V(v), G.K(1)), G.K(1), l, W.With.w(n, size, x3), bs, U32.add(x3, 1), 1, W.Floor(x), {==}, {==}, Wo.shr(U32.add(x3, 1), 1)), Unit{}, h))))

def lane.lt(+n: Nat, +l: Nat, +hl: Li.Le(1n+l, n), +f: Yes(N.fits(Nu.n32(), n))) -> {U32.is_lt(Gr.U(l), Gr.U(Wt.Wide(n))) == Nat.is_lt(l, Wt.Wide(n)) : Bool}:
  W.lt.word(l, Wt.Wide(n), N.fits.le(Nu.n32(), l, n, K.le.trans(l, 1n+l, n, K.le.succ(l, l, K.le.refl(l)), hl), f), N.fits.le(Nu.n32(), Wt.Wide(n), 64n, W.wide.le(n), {==}))

# LAW: a lane touches the word 4 of the program, and what d touches when the lane takes part
def wide(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, +l: Nat, +d: Sh.Code, +zs: Zo.Zones(), +z: Has(zs), +hl: Li.Le(1n+l, n), +p1: Li.Le(1n, n), +f: Yes(N.fits(Nu.n32(), n)), +hs: Li.Le(W.Need(two), U32.to_nat(size)), +got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>},
  h: @e: Yes(Nat.is_lt(l, Wt.Wide(n))) -> Zo.Inside(T.Code.touches(Wt.Body(d), Gr.U(l), 0, 0, Wt.Began(n, size), bs), zs)) -> Zo.Inside(T.Code.touches(G.Group.wide(d), Gr.U(l), 0, 0, Wt.Vars(n, size), bs), zs):
  +u = Gr.U(l)
  +q = Nat.is_lt(n, 64n)
  +x = W.Most(q, n)
  +fl = G.Floor(G.Vars(), W.In(d))
  set(G.On(), W.Room.exp(), Ma.Let(G.Vars(), W.Most.exp(), fl), u, Wt.Vars(n, size), bs, 1, zs, W.on(n, size, u, two, bs, got, hs), (z, Unit{}),
    set(G.Vars(), W.Most.exp(), fl, u, W.Vs(n, size), bs, x, zs, W.most(n, size, u, bs, f), Unit{}, floors(n, size, u, bs, x, W.In(d), zs,
      (%Equal.sym(U32, W.Floor(x), Gr.U(Wt.Wide(n)), W.floor(q, n, p1, f, {==})) : Zo.Inside(T.Code.touches(W.In(d), u, 0, 0, W.With.w(n, size, _), bs), zs);
        when(Ma.Lt(Sh.Exp.lane{}, G.Width()), Wt.Body(d), u, Wt.Began(n, size), bs, Nat.is_lt(l, Wt.Wide(n)), zs, Equal.cong(Bool, Maybe<&2, U32>, b => Some{Me.Bit(b)}, U32.is_lt(u, Gr.U(Wt.Wide(n))), Nat.is_lt(l, Wt.Wide(n)), lane.lt(n, l, hl, f)), Unit{}, h)))))

# A lane that takes no part
# -------------------------

def loop.no(k: Nat, +b: Sh.Code, +n: Nat, +size: U32, +l: U32, +bs: Mm.Buffers, +zs: Zo.Zones()) -> Zo.Inside(T.Loop.touches(k, G.V(Ma.Run()), b, l, Wt.Began(n, size), bs), zs):
  match k:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

def no(+q: Bool, e: {q == False{} : Bool}, t: Yes(q)) -> {False{} == True{} : Bool}:
  Equal.trans(Bool, False{}, q, True{}, Equal.sym(Bool, q, False{}, e), t)

def rest.end(+n: Nat, +size: U32, +l: Nat, +bs: Mm.Buffers, +d: Sh.Code, +zs: Zo.Zones(), +hl: Li.Le(1n+l, n), +f: Yes(N.fits(Nu.n32(), n)), +out: {Nat.is_lt(l, Wt.Wide(n)) == False{} : Bool}) ->
  Zo.Inside(T.Code.touches(G.When(Ma.Lt(Sh.Exp.lane{}, G.Width()), d), Gr.U(l), 0, 0, Wt.Began(n, size), bs), zs):
  when(Ma.Lt(Sh.Exp.lane{}, G.Width()), d, Gr.U(l), Wt.Began(n, size), bs, Nat.is_lt(l, Wt.Wide(n)), zs,
    Equal.cong(Bool, Maybe<&2, U32>, b => Some{Me.Bit(b)}, U32.is_lt(Gr.U(l), Gr.U(Wt.Wide(n))), Nat.is_lt(l, Wt.Wide(n)), lane.lt(n, l, hl, f)), Unit{},
    e => K.ff(Zo.Inside(T.Code.touches(d, Gr.U(l), 0, 0, Wt.Began(n, size), bs), zs), no(Nat.is_lt(l, Wt.Wide(n)), out, e)))

# the shader on a lane whose first part ends in ws and cs, and its loop in us and ds
def parts(+s: Sh.Shader, +vs: Xs(), +k: Nat, +n: U32, +bs: Mm.Buffers, +zs: Zo.Zones(), +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ws: Xs(), +us: Xs(), +cs: Mm.Buffers, +ds: Mm.Buffers, ra: {Me.Code.run(a, n, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>},
  rl: {Lo.Loop.run(k, t, b, n, ws, cs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, h1: Zo.Inside(T.Code.touches(a, n, 0, 0, vs, bs), zs), h2: Zo.Inside(T.Loop.touches(k, t, b, n, ws, cs), zs), h3: Zo.Inside(T.Code.touches(c, n, 0, 0, us, ds), zs)) ->
  Zo.Inside(T.Both(T.Code.touches(a, n, 0, 0, vs, bs), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, bs), xs => ms => T.Loop.touches(k, t, b, n, xs, ms)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, bs), xs => ms => Lo.Loop.run(k, t, b, n, xs, ms)), xs => ms => T.Code.touches(c, n, 0, 0, xs, ms)))), zs):
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{ws, cs}}, ra) :
    Zo.Inside(T.Both(T.Code.touches(a, n, 0, 0, vs, bs), T.Both(T.After(_, xs => ms => T.Loop.touches(k, t, b, n, xs, ms)), T.After(Me.St.then(_, xs => ms => Lo.Loop.run(k, t, b, n, xs, ms)), xs => ms => T.Code.touches(c, n, 0, 0, xs, ms)))), zs)
  %Equal.sym(Maybe<&2, Me.St>, Lo.Loop.run(k, t, b, n, ws, cs), Some{Me.St{us, ds}}, rl) :
    Zo.Inside(T.Both(T.Code.touches(a, n, 0, 0, vs, bs), T.Both(T.Loop.touches(k, t, b, n, ws, cs), T.After(_, xs => ms => T.Code.touches(c, n, 0, 0, xs, ms)))), zs)
  both(T.Code.touches(a, n, 0, 0, vs, bs), T.Both(T.Loop.touches(k, t, b, n, ws, cs), T.Code.touches(c, n, 0, 0, us, ds)), zs, h1, both(T.Loop.touches(k, t, b, n, ws, cs), T.Code.touches(c, n, 0, 0, us, ds), zs, h2, h3))

# LAW: a lane from the width on touches one word of the program, in the whole dispatch
def rest(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, +l: Nat, +k: Nat, +zs: Zo.Zones(), +z: Has(zs), +hw: Li.Le(Wt.Wide(n), l), +hl: Li.Le(1n+l, n), +p1: Li.Le(1n, n), +f: Yes(N.fits(Nu.n32(), n)), +hs: Li.Le(W.Need(two), U32.to_nat(size)), +got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) ->
  Zo.Inside(T.Touched(G.Group.shader(), Wt.Vars(n, size), k, Gr.U(l), bs), zs):
  +ws = Wt.Began(n, size)
  +out = W.lt.false(Nat.is_lt(l, Wt.Wide(n)), l, Wt.Wide(n), {==}, hw)
  parts(G.Group.shader(), Wt.Vars(n, size), k, Gr.U(l), bs, zs, G.Group.wide(W.Start.code()), G.V(Ma.Run()), G.Group.slice(G.Group.pass()), W.End.code(), ws, ws, bs, bs,
    (%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(G.Group.wide(W.Start.code()), Gr.U(l), 0, 0, Wt.Vars(n, size), bs), Bool.pick(Maybe<&2, Me.St>, Nat.is_lt(l, Wt.Wide(n)), Me.Code.run(Wt.Body(W.Start.code()), Gr.U(l), 0, 0, ws, bs), Some{Me.St{ws, bs}}), W.widens.of(n, size, two, bs, l, W.Start.code(), hl, p1, f, hs, got)) :
        {_ == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>};
      (%Equal.sym(Bool, Nat.is_lt(l, Wt.Wide(n)), False{}, out) : {Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(Wt.Body(W.Start.code()), Gr.U(l), 0, 0, ws, bs), Some{Me.St{ws, bs}}) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}; {==})),
    W.loop.no(k, G.V(Ma.Run()), G.Group.slice(G.Group.pass()), Gr.U(l), ws, bs, {==}),
    wide(n, size, two, bs, l, W.Start.code(), zs, z, hl, p1, f, hs, got, e => K.ff(Zo.Inside(T.Code.touches(Wt.Body(W.Start.code()), Gr.U(l), 0, 0, ws, bs), zs), no(Nat.is_lt(l, Wt.Wide(n)), out, e))),
    loop.no(k, G.Group.slice(G.Group.pass()), n, size, Gr.U(l), bs, zs), rest.end(n, size, l, bs, G.Group.slice(G.Group.end()), zs, hl, f, out))
