import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ./ks.bend as Ks
import ./checks.bend as Ck
import ../../../../Shared/proofs/nums.bend as Nu

# What a lane of the machine has when its variables are made, by computation
# ==========================================================================

def Var0() -> U32:
  Sh.Ids.var(Ck.Ids(), 0)

# the pointers to the variables
def Vals() -> F.Vals():
  S.Made.vals(Nu.n28(), Var0(), Ck.First(), Tr.Tree.none{})

# the number of the lane, as the shader reads it
def Number(lane: U32, more: List<&2, Sx.Val>) -> Sx.Val:
  Sx.Val.parts{Con{Sp.Lit(lane), more}}

def Input(+lane: U32, more: List<&2, Sx.Val>) -> F.Vals():
  Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, Number(lane, more))

def Made(+lane: U32, more: List<&2, Sx.Val>) -> F.Vals():
  S.Made.vt(Nu.n28(), Ck.First(), Input(lane, more))

def Clear(+lane: U32, more: List<&2, Sx.Val>) -> F.Vals():
  S.Cleared(S.Made.ss(Nu.n28(), Ck.First()), Made(lane, more))

def Ids.after(xs: List<&2, U32>, id: U32) -> U32:
  match xs:
    case Nil{}:
      id
    case Con{_, rest}:
      Ids.after(rest, U32.inc(id))

def Vals0() -> F.Vals():
  S.Made.vals(Nu.n28(), 92, Ck.First(), Tr.Tree.none{})

def vals.is() -> {Vals() == Vals0() : F.Vals()}:
  {==}

def Ss.a() -> List<&2, U32>:
  S.Made.ss(7n, 1073741824)

def Ss.b() -> List<&2, U32>:
  S.Made.ss(7n, 1073741831)

def Ss.c() -> List<&2, U32>:
  S.Made.ss(7n, 1073741838)

def Ss.d() -> List<&2, U32>:
  S.Made.ss(7n, 1073741845)

def ss.parts.eq() -> {S.Made.ss(Nu.n28(), Ck.First()) == List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))) : List<&2, U32>}:
  {==}

def has.in(+f: F.Fix, +vals: F.Vals(), +x: U32, +v: Sx.Val, h: {Tr.Tree.get(Sx.Val, vals, x) == Some{v} : Maybe<&2, Sx.Val>}) -> F.Has(f, vals, x, v):
  %Equal.sym(Maybe<&2, Sx.Val>, Tr.Tree.get(Sx.Val, vals, x), Some{v}, h) :
    {Maybe.or(&2, Sx.Val, _, Tr.Tree.get(Sx.Val, Ln.Code.base(F.Fix.c(f)), x)) == Some{v} : Maybe<&2, Sx.Val>}
  {==}

# Generic 4-way split combinator (replaces 4 copies of *.all.go / *.rw / *.at)
# ----------------------------------------------------------------------------

def parts4(-S: Data, -P: List<&2, U32> -> S -> Data, -step: List<&2, U32> -> S -> S,
  app1: @+xs: List<&2, U32> -> @+ys: List<&2, U32> -> @+st: S -> @hx: P(xs)(st) -> @hy: P(ys)(step(xs)(st)) -> P(List.append(&2, U32, xs, ys))(st),
  app2: @+xs: List<&2, U32> -> @+ys: List<&2, U32> -> @+st: S -> @hx: P(xs)(st) -> @hy: P(ys)(step(xs)(st)) -> P(List.append(&2, U32, xs, ys))(st),
  app3: @+xs: List<&2, U32> -> @+ys: List<&2, U32> -> @+st: S -> @hx: P(xs)(st) -> @hy: P(ys)(step(xs)(st)) -> P(List.append(&2, U32, xs, ys))(st),
  +xs: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>,
  +st0: S, +st1: S, +st2: S, +st3: S,
  eq_xs: {xs == List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, d))) : List<&2, U32>},
  e1: {step(a)(st0) == st1 : S}, e2: {step(b)(st1) == st2 : S}, e3: {step(c)(st2) == st3 : S},
  ha: P(a)(st0), hb: P(b)(st1), hc: P(c)(st2), hd: P(d)(st3)) -> P(xs)(st0):
  +cd = List.append(&2, U32, c, d)
  +bcd = List.append(&2, U32, b, cd)
  +abcd = List.append(&2, U32, a, bcd)
  %Equal.sym(List<&2, U32>, xs, abcd, eq_xs) : P(_)(st0)
  app1(a)(bcd)(st0)(ha)(
    (%Equal.sym(S, step(a)(st0), st1, e1) : P(bcd)(_);
     app2(b)(cd)(st1)(hb)(
       (%Equal.sym(S, step(b)(st1), st2, e2) : P(cd)(_);
        app3(c)(d)(st2)(hc)(
          (%Equal.sym(S, step(c)(st2), st3, e3) : P(d)(_); hd))))))

# Variable pointers and initial slot state
# ----------------------------------------

def Vals.has(ss: List<&2, U32>, +id: U32, +vals: F.Vals()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2({Tr.Tree.get(Sx.Val, vals, id) == Some{Sp.Var(s, Tt.Ty.word())} : Maybe<&2, Sx.Val>},
        Vals.has(rest, U32.inc(id), vals))

def vals.has.app(xs: List<&2, U32>, +ys: List<&2, U32>, +id: U32, +vals: F.Vals(),
  hx: Vals.has(xs, id, vals), hy: Vals.has(ys, Ids.after(xs, id), vals)) ->
  Vals.has(List.append(&2, U32, xs, ys), id, vals):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, rest} Tuple{a, b}:
      (a, vals.has.app(rest, ys, U32.inc(id), vals, b, hy))

def vals.has.all() -> Vals.has(S.Made.ss(Nu.n28(), Ck.First()), 92, Vals0()):
  parts4(U32, ss => id => Vals.has(ss, id, Vals0()), xs => id => Ids.after(xs, id),
    +xs => +ys => +id => hx => hy => vals.has.app(xs, ys, id, Vals0(), hx, hy),
    +xs => +ys => +id => hx => hy => vals.has.app(xs, ys, id, Vals0(), hx, hy),
    +xs => +ys => +id => hx => hy => vals.has.app(xs, ys, id, Vals0(), hx, hy),
    S.Made.ss(Nu.n28(), Ck.First()), Ss.a(), Ss.b(), Ss.c(), Ss.d(), 92, 99, 106, 113, ss.parts.eq(), {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def Vt.ready(ss: List<&2, U32>, +vt: F.Vals()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2({Tr.Tree.get(Sx.Val, vt, s) == Some{Ln.Ty.blank(Tt.Ty.to_var())} : Maybe<&2, Sx.Val>},
        Vt.ready(rest, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))))

def vt.ready.app(xs: List<&2, U32>, +ys: List<&2, U32>, +vt: F.Vals(),
  hx: Vt.ready(xs, vt), hy: Vt.ready(ys, S.Cleared(xs, vt))) ->
  Vt.ready(List.append(&2, U32, xs, ys), vt):
  match xs hx:
    case Nil{} _:
      hy
    case Con{+s, rest} Tuple{a, b}:
      (a, vt.ready.app(rest, ys, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)), b, hy))

def vt.ready.all(+lane: U32, +more: List<&2, Sx.Val>) -> Vt.ready(S.Made.ss(Nu.n28(), Ck.First()), Made(lane, more)):
  +v0 = Made(lane, more)
  +v1 = S.Cleared(Ss.a(), v0)
  +v2 = S.Cleared(Ss.b(), v1)
  +v3 = S.Cleared(Ss.c(), v2)
  parts4(F.Vals(), ss => vt => Vt.ready(ss, vt), xs => vt => S.Cleared(xs, vt),
    +xs => +ys => +vt => hx => hy => vt.ready.app(xs, ys, vt, hx, hy),
    +xs => +ys => +vt => hx => hy => vt.ready.app(xs, ys, vt, hx, hy),
    +xs => +ys => +vt => hx => hy => vt.ready.app(xs, ys, vt, hx, hy),
    S.Made.ss(Nu.n28(), Ck.First()), Ss.a(), Ss.b(), Ss.c(), Ss.d(), v0, v1, v2, v3, ss.parts.eq(), {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def ready.join(ss: List<&2, U32>, +id: U32, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(),
  hv: Vals.has(ss, id, vals), ht: Vt.ready(ss, vt)) -> S.Ready(ss, id, f, vals, vt):
  match ss hv ht:
    case Nil{} _ _:
      Unit{}
    case Con{+s, rest} Tuple{a, b} Tuple{c, d}:
      (has.in(f, vals, id, Sp.Var(s, Tt.Ty.word()), a),
        (c, ready.join(rest, U32.inc(id), f, vals, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)), b, d)))

def ready(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> S.Ready(S.Made.ss(Nu.n28(), Ck.First()), Var0(), Ck.Fix(a, lane, more, t), Vals(), Made(lane, more)):
  +ev0 : {Var0() == 92 : U32} = {==}
  %Equal.sym(U32, Var0(), 92, ev0) : S.Ready(S.Made.ss(Nu.n28(), Ck.First()), _, Ck.Fix(a, lane, more, t), Vals(), Made(lane, more))
  %Equal.sym(F.Vals(), Vals(), Vals0(), vals.is()) : S.Ready(S.Made.ss(Nu.n28(), Ck.First()), 92, Ck.Fix(a, lane, more, t), _, Made(lane, more))
  ready.join(S.Made.ss(Nu.n28(), Ck.First()), 92, Ck.Fix(a, lane, more, t), Vals0(), Made(lane, more), vals.has.all(), vt.ready.all(lane, more))

def slots(+lane: U32, +more: List<&2, Sx.Val>) -> E.Slots(S.Made.ss(Nu.n28(), Ck.First()), S.Zeros(Nu.n28()), Clear(lane, more)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))

def number(+lane: U32, +more: List<&2, Sx.Val>) -> {Tr.Tree.get(Sx.Val, Clear(lane, more), 12) == Some{Number(lane, more)} : Maybe<&2, Sx.Val>}:
  {==}

# Constants, base values, and Fix projections
# -------------------------------------------

def Part.a() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31, 16, 29]

def Part.b() -> List<&2, U32>:
  [4294967288, 4294967231, 8336, 128, 18, 8208, 656, 15, 13, 3344, 16777215, 2192, 16777216, 80, 71, 73, 72, 2147483648, 2147483647]

def Part.c() -> List<&2, U32>:
  [2139095040, 23, 8388607, 254, 2143289344, 1000, 75, 74, 24, 132, 126, 76, 873, 8388608, 4194304, 2097152, 1048576, 524288]

def Part.d() -> List<&2, U32>:
  [262144, 131072, 65536, 32768, 16384, 8192, 4096, 2048, 1024, 512, 256, 367, 79, 1258291200, 1065353216, 77, 150, 158]

def Base.of(ks: List<&2, U32>) -> F.Vals():
  Ds.Globals.base(Tt.Globals(), Ds.Consts.vals(Tt.Consts.of(ks, Sh.Id.consts(), Tr.Tree.none{})))

def Base.zero() -> F.Vals():
  Base.of(Ks.KS())

def Fix.zero() -> F.Fix:
  F.Fix{Ln.Code{False{}, Base.zero(), Tr.Tree.none{}, Tr.Tree.none{}}, 0, 0n, Mm.Clock.new(), Ks.Ids0(), 120, Nil{}, 0, 0, Nil{}, Mm.Buffers{Tr.Tree.none{}}}

def Mod.of(+s: Sh.Shader, +ks: List<&2, U32>) -> Sx.Module:
  Sx.Module{0n, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(ks, Sh.Id.consts(), Tr.Tree.none{}), Tt.Globals(), [Tt.Shader.main(s)]}

def consts.app(xs: List<&2, U32>, +ys: List<&2, U32>, +id: U32, +f: F.Fix, +vals: F.Vals(),
  hx: F.Consts(xs, id, f, vals), hy: F.Consts(ys, Ids.after(xs, id), f, vals)) ->
  F.Consts(List.append(&2, U32, xs, ys), id, f, vals):
  match xs hx:
    case Nil{} _:
      hy
    case Con{+k, rest} Tuple{a, b}:
      (a, consts.app(rest, ys, U32.inc(id), f, vals, b, hy))

def low.same(+f1: F.Fix, +f2: F.Fix, +vals: F.Vals(), +x: U32, +v: Sx.Val,
  ec: {Ln.Code.base(F.Fix.c(f1)) == Ln.Code.base(F.Fix.c(f2)) : F.Vals()},
  en: {F.Fix.n0(f1) == F.Fix.n0(f2) : U32},
  h: F.Low(f2, vals, x, v)) -> F.Low(f1, vals, x, v):
  match h:
    case (a, b):
      ((%Equal.sym(F.Vals(), Ln.Code.base(F.Fix.c(f1)), Ln.Code.base(F.Fix.c(f2)), ec) :
          {Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, vals, x), Tr.Tree.get(Sx.Val, _, x)) == Some{v} : Maybe<&2, Sx.Val>}; a),
        (%Equal.sym(U32, F.Fix.n0(f1), F.Fix.n0(f2), en) : {U32.is_lt(x, _) == True{} : Bool}; b))

def consts.same(ks: List<&2, U32>, +id: U32, +f1: F.Fix, +f2: F.Fix, +vals: F.Vals(),
  +ec: {Ln.Code.base(F.Fix.c(f1)) == Ln.Code.base(F.Fix.c(f2)) : F.Vals()},
  +en: {F.Fix.n0(f1) == F.Fix.n0(f2) : U32},
  h: F.Consts(ks, id, f2, vals)) -> F.Consts(ks, id, f1, vals):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{+k, rest} Tuple{a, b}:
      (low.same(f1, f2, vals, id, Sp.Lit(k), ec, en, a), consts.same(rest, U32.inc(id), f1, f2, vals, ec, en, b))

def consts.a() -> F.Consts(Part.a(), 18, Fix.zero(), Vals()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))

def consts.b() -> F.Consts(Part.b(), 37, Fix.zero(), Vals()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))

def consts.c() -> F.Consts(Part.c(), 56, Fix.zero(), Vals()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))

def consts.d() -> F.Consts(Part.d(), 74, Fix.zero(), Vals()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))

def consts.all() -> F.Consts(Ks.KS(), Sh.Id.consts(), Fix.zero(), Vals()):
  +eks : {Ks.KS() == List.append(&2, U32, Part.a(), List.append(&2, U32, Part.b(), List.append(&2, U32, Part.c(), Part.d()))) : List<&2, U32>} = {==}
  +e18 : {Sh.Id.consts() == 18 : U32} = {==}
  %Equal.sym(U32, Sh.Id.consts(), 18, e18) : F.Consts(Ks.KS(), _, Fix.zero(), Vals())
  parts4(U32, ks => id => F.Consts(ks, id, Fix.zero(), Vals()), xs => id => Ids.after(xs, id),
    +xs => +ys => +id => hx => hy => consts.app(xs, ys, id, Fix.zero(), Vals(), hx, hy),
    +xs => +ys => +id => hx => hy => consts.app(xs, ys, id, Fix.zero(), Vals(), hx, hy),
    +xs => +ys => +id => hx => hy => consts.app(xs, ys, id, Fix.zero(), Vals(), hx, hy),
    Ks.KS(), Part.a(), Part.b(), Part.c(), Part.d(), 18, 37, 56, 74, eks, {==}, {==}, {==},
    consts.a(), consts.b(), consts.c(), consts.d())

def code.base.of(+s: Sh.Shader, +ks: List<&2, U32>) -> {Ln.Code.base(Ds.Code.of(Mod.of(s, ks))) == Base.of(ks) : F.Vals()}:
  {==}

def tree.open(-u: Unit) -> {Ck.Tree(0n) == Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())) : Sx.Module}:
  {==}

def code.open(-u: Unit) -> {Ck.Code() == Ds.Code.of(Ck.Tree(0n)) : Ln.Code}:
  {==}

def base.is(-u: Unit) -> {Ln.Code.base(Ck.Code()) == Base.zero() : F.Vals()}:
  Equal.trans(F.Vals(), Ln.Code.base(Ck.Code()), Ln.Code.base(Ds.Code.of(Ck.Tree(0n))), Base.zero(),
    Equal.cong(Ln.Code, F.Vals(), c => Ln.Code.base(c), Ck.Code(), Ds.Code.of(Ck.Tree(0n)), code.open(Unit{})),
    Equal.trans(F.Vals(), Ln.Code.base(Ds.Code.of(Ck.Tree(0n))), Base.of(Tt.Shader.ks(Ma.Machine.shader())), Base.zero(),
      Equal.trans(F.Vals(), Ln.Code.base(Ds.Code.of(Ck.Tree(0n))), Ln.Code.base(Ds.Code.of(Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())))), Base.of(Tt.Shader.ks(Ma.Machine.shader())),
        Equal.cong(Sx.Module, F.Vals(), x => Ln.Code.base(Ds.Code.of(x)), Ck.Tree(0n), Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())), tree.open(Unit{})),
        code.base.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()))),
      Equal.cong(List<&2, U32>, F.Vals(), ks => Base.of(ks), Tt.Shader.ks(Ma.Machine.shader()), Ks.KS(), Ks.shader.ks())))

def fix.open(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {Ck.Fix(a, lane, more, t) == F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t} : F.Fix}:
  {==}

def fix.c.of(+c: Ln.Code, +a: U32, +ids: Sh.Ids, +n0: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.c(F.Fix{c, a, 0n, Mm.Clock.new(), ids, n0, ss, nx, lane, more, t}) == c : Ln.Code}:
  {==}

def fix.n0.of(+c: Ln.Code, +a: U32, +ids: Sh.Ids, +n0: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.n0(F.Fix{c, a, 0n, Mm.Clock.new(), ids, n0, ss, nx, lane, more, t}) == n0 : U32}:
  {==}

def fix.ids.of(+c: Ln.Code, +a: U32, +ids: Sh.Ids, +n0: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.ids(F.Fix{c, a, 0n, Mm.Clock.new(), ids, n0, ss, nx, lane, more, t}) == ids : Sh.Ids}:
  {==}

def fix.c(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.c(Ck.Fix(a, lane, more, t)) == Ck.Code() : Ln.Code}:
  Equal.trans(Ln.Code, F.Fix.c(Ck.Fix(a, lane, more, t)), F.Fix.c(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}), Ck.Code(),
    Equal.cong(F.Fix, Ln.Code, f => F.Fix.c(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, fix.open(a, lane, more, t)),
    fix.c.of(Ck.Code(), a, Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t))

def fix.n0(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.n0(Ck.Fix(a, lane, more, t)) == 120 : U32}:
  Equal.trans(U32, F.Fix.n0(Ck.Fix(a, lane, more, t)), Ck.Label(), 120,
    Equal.trans(U32, F.Fix.n0(Ck.Fix(a, lane, more, t)), F.Fix.n0(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}), Ck.Label(),
      Equal.cong(F.Fix, U32, f => F.Fix.n0(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, fix.open(a, lane, more, t)),
      fix.n0.of(Ck.Code(), a, Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t)),
    Ck.label.is())

def fix.ids(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.ids(Ck.Fix(a, lane, more, t)) == Ks.Ids0() : Sh.Ids}:
  Equal.trans(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Ids(), Ks.Ids0(),
    Equal.trans(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), F.Fix.ids(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}), Ck.Ids(),
      Equal.cong(F.Fix, Sh.Ids, f => F.Fix.ids(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, fix.open(a, lane, more, t)),
      fix.ids.of(Ck.Code(), a, Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t)),
    Ck.ids.is())

def fix.base(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {Ln.Code.base(F.Fix.c(Ck.Fix(a, lane, more, t))) == Base.zero() : F.Vals()}:
  Equal.trans(F.Vals(), Ln.Code.base(F.Fix.c(Ck.Fix(a, lane, more, t))), Ln.Code.base(Ck.Code()), Base.zero(),
    Equal.cong(Ln.Code, F.Vals(), c => Ln.Code.base(c), F.Fix.c(Ck.Fix(a, lane, more, t)), Ck.Code(), fix.c(a, lane, more, t)),
    base.is(Unit{}))

def consts(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Consts(F.Ids.ks(Ck.Ids()), Sh.Id.consts(), Ck.Fix(a, lane, more, t), Vals()):
  +eks : {F.Ids.ks(Ck.Ids()) == Ks.KS() : List<&2, U32>} =
    Equal.trans(List<&2, U32>, F.Ids.ks(Ck.Ids()), F.Ids.ks(Ks.Ids0()), Ks.KS(),
      Equal.cong(Sh.Ids, List<&2, U32>, ids => F.Ids.ks(ids), Ck.Ids(), Ks.Ids0(), Ck.ids.is()), {==})
  %Equal.sym(List<&2, U32>, F.Ids.ks(Ck.Ids()), Ks.KS(), eks) : F.Consts(_, Sh.Id.consts(), Ck.Fix(a, lane, more, t), Vals())
  consts.same(Ks.KS(), Sh.Id.consts(), Ck.Fix(a, lane, more, t), Fix.zero(), Vals(), fix.base(a, lane, more, t), fix.n0(a, lane, more, t), consts.all())

# Variables, buffers, input, and constant 0
# -----------------------------------------

def Var.ids.ok(ss: List<&2, U32>, +j: U32, +id: U32) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{_, rest}:
      K.P2(K.P2({Sh.Ids.var(Ks.Ids0(), j) == id : U32}, {U32.is_lt(id, 120) == True{} : Bool}),
        Var.ids.ok(rest, U32.inc(j), U32.inc(id)))

def var.ids.app(xs: List<&2, U32>, +ys: List<&2, U32>, +j: U32, +id: U32,
  hx: Var.ids.ok(xs, j, id), hy: Var.ids.ok(ys, Ids.after(xs, j), Ids.after(xs, id))) ->
  Var.ids.ok(List.append(&2, U32, xs, ys), j, id):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, rest} Tuple{a, b}:
      (a, var.ids.app(rest, ys, U32.inc(j), U32.inc(id), b, hy))

def VarIdsP(ss: List<&2, U32>, st: K.P2(U32, U32)) -> Data:
  match st:
    case (j, id):
      Var.ids.ok(ss, j, id)

def VarIdsStep(+xs: List<&2, U32>, st: K.P2(U32, U32)) -> K.P2(U32, U32):
  match st:
    case (j, id):
      (Ids.after(xs, j), Ids.after(xs, id))

def var.ids.app.p(+xs: List<&2, U32>, +ys: List<&2, U32>, st: K.P2(U32, U32), hx: VarIdsP(xs, st), hy: VarIdsP(ys, VarIdsStep(xs, st))) ->
  VarIdsP(List.append(&2, U32, xs, ys), st):
  match st hx hy:
    case (+j, +id) hx0 hy0:
      var.ids.app(xs, ys, j, id, hx0, hy0)

def var.ids.all() -> Var.ids.ok(S.Made.ss(Nu.n28(), Ck.First()), 0, 92):
  parts4(K.P2(U32, U32), ss => st => VarIdsP(ss, st), xs => st => VarIdsStep(xs, st),
    +xs => +ys => +st => hx => hy => var.ids.app.p(xs, ys, st, hx, hy),
    +xs => +ys => +st => hx => hy => var.ids.app.p(xs, ys, st, hx, hy),
    +xs => +ys => +st => hx => hy => var.ids.app.p(xs, ys, st, hx, hy),
    S.Made.ss(Nu.n28(), Ck.First()), Ss.a(), Ss.b(), Ss.c(), Ss.d(), (0, 92), (7, 99), (14, 106), (21, 113), ss.parts.eq(), {==}, {==}, {==},
    (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))),
    (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))),
    (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))),
    (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))

def vars.join(ss: List<&2, U32>, +j: U32, +id: U32, +f: F.Fix, +vals: F.Vals(), +vals0: F.Vals(),
  +ei: {F.Fix.ids(f) == Ks.Ids0() : Sh.Ids},
  +en: {F.Fix.n0(f) == 120 : U32},
  +ev: {vals == vals0 : F.Vals()},
  hv: Vals.has(ss, id, vals0),
  hi: Var.ids.ok(ss, j, id)) -> F.Vars(ss, j, f, vals):
  match ss hv hi:
    case Nil{} _ _:
      Unit{}
    case Con{+s, rest} Tuple{a, b} Tuple{Tuple{ej, hlt}, r}:
      ((%Equal.sym(Sh.Ids, F.Fix.ids(f), Ks.Ids0(), ei) : F.Low(f, vals, Sh.Ids.var(_, j), Sp.Var(s, Tt.Ty.word()));
        %Equal.sym(U32, Sh.Ids.var(Ks.Ids0(), j), id, ej) : F.Low(f, vals, _, Sp.Var(s, Tt.Ty.word()));
        %Equal.sym(F.Vals(), vals, vals0, ev) : F.Low(f, _, id, Sp.Var(s, Tt.Ty.word()));
        (has.in(f, vals0, id, Sp.Var(s, Tt.Ty.word()), a),
          (%Equal.sym(U32, F.Fix.n0(f), 120, en) : {U32.is_lt(id, _) == True{} : Bool}; hlt))),
        vars.join(rest, U32.inc(j), U32.inc(id), f, vals, vals0, ei, en, ev, b, r))

def vars(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Vars(S.Made.ss(Nu.n28(), Ck.First()), 0, Ck.Fix(a, lane, more, t), Vals()):
  vars.join(S.Made.ss(Nu.n28(), Ck.First()), 0, 92, Ck.Fix(a, lane, more, t), Vals(), Vals0(),
    fix.ids(a, lane, more, t), fix.n0(a, lane, more, t), vals.is(), vals.has.all(), var.ids.all())

def has.from.base(+f: F.Fix, +vals1: F.Vals(), +vals2: F.Vals(), +x: U32, +v: Sx.Val,
  ec: {Ln.Code.base(F.Fix.c(f)) == Base.zero() : F.Vals()},
  ev: {vals1 == vals2 : F.Vals()},
  h: {Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, vals2, x), Tr.Tree.get(Sx.Val, Base.zero(), x)) == Some{v} : Maybe<&2, Sx.Val>}) -> F.Has(f, vals1, x, v):
  %Equal.sym(F.Vals(), Ln.Code.base(F.Fix.c(f)), Base.zero(), ec) :
    {Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, vals1, x), Tr.Tree.get(Sx.Val, _, x)) == Some{v} : Maybe<&2, Sx.Val>}
  %Equal.sym(F.Vals(), vals1, vals2, ev) :
    {Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, _, x), Tr.Tree.get(Sx.Val, Base.zero(), x)) == Some{v} : Maybe<&2, Sx.Val>}
  h

def low.from.base(+f: F.Fix, +vals1: F.Vals(), +vals2: F.Vals(), +x: U32, +v: Sx.Val,
  ec: {Ln.Code.base(F.Fix.c(f)) == Base.zero() : F.Vals()},
  en: {F.Fix.n0(f) == 120 : U32},
  ev: {vals1 == vals2 : F.Vals()},
  hh: {Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, vals2, x), Tr.Tree.get(Sx.Val, Base.zero(), x)) == Some{v} : Maybe<&2, Sx.Val>},
  hl: {U32.is_lt(x, 120) == True{} : Bool}) -> F.Low(f, vals1, x, v):
  (has.from.base(f, vals1, vals2, x, v, ec, ev, hh),
    (%Equal.sym(U32, F.Fix.n0(f), 120, en) : {U32.is_lt(x, _) == True{} : Bool}; hl))

def Buf.ok(n: Nat, +j: U32, +vals: F.Vals()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2(K.P2({Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, vals, U32.add(14, j)), Tr.Tree.get(Sx.Val, Base.zero(), U32.add(14, j))) == Some{Sp.Buf(j)} : Maybe<&2, Sx.Val>},
          {U32.is_lt(U32.add(14, j), 120) == True{} : Bool}),
        Buf.ok(p, U32.inc(j), vals))

def bufs.join(n: Nat, +j: U32, +f: F.Fix, +vals1: F.Vals(), +vals2: F.Vals(),
  +ec: {Ln.Code.base(F.Fix.c(f)) == Base.zero() : F.Vals()},
  +en: {F.Fix.n0(f) == 120 : U32},
  +ev: {vals1 == vals2 : F.Vals()},
  h: Buf.ok(n, j, vals2)) -> F.Bufs(n, j, f, vals1):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Tuple{hh, hl}, r}:
      (low.from.base(f, vals1, vals2, U32.add(14, j), Sp.Buf(j), ec, en, ev, hh, hl),
        bufs.join(p, U32.inc(j), f, vals1, vals2, ec, en, ev, r))

def bufs(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Bufs(4n, 0, Ck.Fix(a, lane, more, t), Vals()):
  bufs.join(4n, 0, Ck.Fix(a, lane, more, t), Vals(), Vals0(), fix.base(a, lane, more, t), fix.n0(a, lane, more, t), vals.is(),
    (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))

def input.of(+f: F.Fix, +vals: F.Vals(), h: F.Low(f, vals, 12, Sp.Var(12, Tt.Ty.three()))) -> F.Input(f, vals):
  h

def input.has() -> {Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, Vals0(), 12), Tr.Tree.get(Sx.Val, Base.zero(), 12)) == Some{Sp.Var(12, Tt.Ty.three())} : Maybe<&2, Sx.Val>}:
  {==}

def input(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Input(Ck.Fix(a, lane, more, t), Vals()):
  input.of(Ck.Fix(a, lane, more, t), Vals(),
    low.from.base(Ck.Fix(a, lane, more, t), Vals(), Vals0(), 12, Sp.Var(12, Tt.Ty.three()), fix.base(a, lane, more, t), fix.n0(a, lane, more, t), vals.is(), input.has(), {==}))

def zero(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Has(Ck.Fix(a, lane, more, t), Vals(), Sh.Ids.const(Ck.Ids(), 0), Sp.Lit(0)):
  +e0 : {Sh.Ids.const(Ck.Ids(), 0) == 18 : U32} =
    Equal.trans(U32, Sh.Ids.const(Ck.Ids(), 0), Sh.Ids.const(Ks.Ids0(), 0), 18,
      Equal.cong(Sh.Ids, U32, ids => Sh.Ids.const(ids, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()), {==})
  %Equal.sym(U32, Sh.Ids.const(Ck.Ids(), 0), 18, e0) : F.Has(Ck.Fix(a, lane, more, t), Vals(), _, Sp.Lit(0))
  has.from.base(Ck.Fix(a, lane, more, t), Vals(), Vals0(), 18, Sp.Lit(0), fix.base(a, lane, more, t), vals.is(), {==})
