import Base
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/dispatch.bend as Ds
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ./ks.bend as Ks
import ./checks.bend as Ck

# What a lane of the machine has when its variables are made, by computation
# ==========================================================================

def Var0() -> U32:
  Sh.Ids.var(Ck.Ids(), 0)

# the pointers to the variables
def Vals() -> F.Vals():
  S.Made.vals(28n, Var0(), Ck.First(), Tr.Tree.none{})

# the number of the lane, as the shader reads it
def Number(lane: U32, more: List<&2, Sx.Val>) -> Sx.Val:
  Sx.Val.parts{Con{Sp.Lit(lane), more}}

def Input(+lane: U32, more: List<&2, Sx.Val>) -> F.Vals():
  Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, Number(lane, more))

def Made(+lane: U32, more: List<&2, Sx.Val>) -> F.Vals():
  S.Made.vt(28n, Ck.First(), Input(lane, more))

def Clear(+lane: U32, more: List<&2, Sx.Val>) -> F.Vals():
  S.Cleared(S.Made.ss(28n, Ck.First()), Made(lane, more))

def ready(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> S.Ready(S.Made.ss(28n, Ck.First()), Var0(), Ck.Fix(a, lane, more, t), Vals(), Made(lane, more)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def slots(+lane: U32, +more: List<&2, Sx.Val>) -> E.Slots(S.Made.ss(28n, Ck.First()), S.Zeros(28n), Clear(lane, more)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))

def number(+lane: U32, +more: List<&2, Sx.Val>) -> {Tr.Tree.get(Sx.Val, Clear(lane, more), 12) == Some{Number(lane, more)} : Maybe<&2, Sx.Val>}:
  {==}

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

def Ids.after(xs: List<&2, U32>, id: U32) -> U32:
  match xs:
    case Nil{}:
      id
    case Con{_, rest}:
      Ids.after(rest, U32.inc(id))

def consts.app(xs: List<&2, U32>, +ys: List<&2, U32>, +id: U32, +f: F.Fix, +vals: F.Vals(),
  hx: F.Consts(xs, id, f, vals), hy: F.Consts(ys, Ids.after(xs, id), f, vals)) ->
  F.Consts(List.append(&2, U32, xs, ys), id, f, vals):
  match xs hx:
    case Nil{} _:
      hy
    case Con{+k, rest} Tuple{a, b}:
      (a, consts.app(rest, ys, U32.inc(id), f, vals, b, hy))

def consts.at(+ks: List<&2, U32>, +id1: U32, +id2: U32, +f: F.Fix, +vals: F.Vals(), e: {id1 == id2 : U32}, h: F.Consts(ks, id2, f, vals)) ->
  F.Consts(ks, id1, f, vals):
  %Equal.sym(U32, id1, id2, e) : F.Consts(ks, _, f, vals)
  h

def consts.ks(+ks1: List<&2, U32>, +ks2: List<&2, U32>, +id: U32, +f: F.Fix, +vals: F.Vals(), e: {ks1 == ks2 : List<&2, U32>}, h: F.Consts(ks2, id, f, vals)) ->
  F.Consts(ks1, id, f, vals):
  %Equal.sym(List<&2, U32>, ks1, ks2, e) : F.Consts(_, id, f, vals)
  h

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
  +kcd = List.append(&2, U32, Part.c(), Part.d())
  +kbcd = List.append(&2, U32, Part.b(), kcd)
  +kabcd = List.append(&2, U32, Part.a(), kbcd)
  consts.ks(Ks.KS(), kabcd, Sh.Id.consts(), Fix.zero(), Vals(), {==},
    consts.app(Part.a(), kbcd, 18, Fix.zero(), Vals(), consts.a(),
      consts.at(kbcd, Ids.after(Part.a(), 18), 37, Fix.zero(), Vals(), {==},
        consts.app(Part.b(), kcd, 37, Fix.zero(), Vals(), consts.b(),
          consts.at(kcd, Ids.after(Part.b(), 37), 56, Fix.zero(), Vals(), {==},
            consts.app(Part.c(), Part.d(), 56, Fix.zero(), Vals(), consts.c(),
              consts.at(Part.d(), Ids.after(Part.c(), 56), 74, Fix.zero(), Vals(), {==}, consts.d())))))))

def code.base.of(+s: Sh.Shader, +ks: List<&2, U32>) -> {Ln.Code.base(Ds.Code.of(Mod.of(s, ks))) == Base.of(ks) : F.Vals()}:
  {==}

def tree.open(-u: Unit) -> {Ck.Tree(0n) == Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())) : Sx.Module}:
  {==}

def code.open(-u: Unit) -> {Ck.Code() == Ds.Code.of(Ck.Tree(0n)) : Ln.Code}:
  {==}

def base.of.code(+m: Sx.Module, +s: Sh.Shader, +ks: List<&2, U32>, e: {m == Mod.of(s, ks) : Sx.Module}) -> {Ln.Code.base(Ds.Code.of(m)) == Base.of(ks) : F.Vals()}:
  Equal.trans(F.Vals(), Ln.Code.base(Ds.Code.of(m)), Ln.Code.base(Ds.Code.of(Mod.of(s, ks))), Base.of(ks),
    Equal.cong(Sx.Module, F.Vals(), x => Ln.Code.base(Ds.Code.of(x)), m, Mod.of(s, ks), e),
    code.base.of(s, ks))

def base.is(-u: Unit) -> {Ln.Code.base(Ck.Code()) == Base.zero() : F.Vals()}:
  Equal.trans(F.Vals(), Ln.Code.base(Ck.Code()), Ln.Code.base(Ds.Code.of(Ck.Tree(0n))), Base.zero(),
    Equal.cong(Ln.Code, F.Vals(), c => Ln.Code.base(c), Ck.Code(), Ds.Code.of(Ck.Tree(0n)), code.open(Unit{})),
    Equal.trans(F.Vals(), Ln.Code.base(Ds.Code.of(Ck.Tree(0n))), Base.of(Tt.Shader.ks(Ma.Machine.shader())), Base.zero(),
      base.of.code(Ck.Tree(0n), Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()), tree.open(Unit{})),
      Equal.cong(List<&2, U32>, F.Vals(), ks => Base.of(ks), Tt.Shader.ks(Ma.Machine.shader()), Ks.KS(), Ks.shader.ks())))

def fix.open(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {Ck.Fix(a, lane, more, t) == F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t} : F.Fix}:
  {==}

def fix.c.of(+c: Ln.Code, +a: U32, +ids: Sh.Ids, +n0: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.c(F.Fix{c, a, 0n, Mm.Clock.new(), ids, n0, ss, nx, lane, more, t}) == c : Ln.Code}:
  {==}

def fix.n0.of(+c: Ln.Code, +a: U32, +ids: Sh.Ids, +n0: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.n0(F.Fix{c, a, 0n, Mm.Clock.new(), ids, n0, ss, nx, lane, more, t}) == n0 : U32}:
  {==}

def fix.c(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.c(Ck.Fix(a, lane, more, t)) == Ck.Code() : Ln.Code}:
  Equal.trans(Ln.Code, F.Fix.c(Ck.Fix(a, lane, more, t)), F.Fix.c(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), Ck.Code(),
    Equal.cong(F.Fix, Ln.Code, f => F.Fix.c(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.open(a, lane, more, t)),
    fix.c.of(Ck.Code(), a, Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t))

def fix.n0(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.n0(Ck.Fix(a, lane, more, t)) == 120 : U32}:
  Equal.trans(U32, F.Fix.n0(Ck.Fix(a, lane, more, t)), Ck.Label(), 120,
    Equal.trans(U32, F.Fix.n0(Ck.Fix(a, lane, more, t)), F.Fix.n0(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), Ck.Label(),
      Equal.cong(F.Fix, U32, f => F.Fix.n0(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.open(a, lane, more, t)),
      fix.n0.of(Ck.Code(), a, Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t)),
    Ck.label.is())

def ids.ks.is(-u: Unit) -> {F.Ids.ks(Ck.Ids()) == Ks.KS() : List<&2, U32>}:
  Equal.trans(List<&2, U32>, F.Ids.ks(Ck.Ids()), F.Ids.ks(Ks.Ids0()), Ks.KS(),
    Equal.cong(Sh.Ids, List<&2, U32>, ids => F.Ids.ks(ids), Ck.Ids(), Ks.Ids0(), Ck.ids.is()),
    {==})

def consts(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Consts(F.Ids.ks(Ck.Ids()), Sh.Id.consts(), Ck.Fix(a, lane, more, t), Vals()):
  +ec = Equal.trans(F.Vals(), Ln.Code.base(F.Fix.c(Ck.Fix(a, lane, more, t))), Ln.Code.base(Ck.Code()), Base.zero(),
    Equal.cong(Ln.Code, F.Vals(), c => Ln.Code.base(c), F.Fix.c(Ck.Fix(a, lane, more, t)), Ck.Code(), fix.c(a, lane, more, t)),
    base.is(Unit{}))
  consts.ks(F.Ids.ks(Ck.Ids()), Ks.KS(), Sh.Id.consts(), Ck.Fix(a, lane, more, t), Vals(), ids.ks.is(Unit{}),
    consts.same(Ks.KS(), Sh.Id.consts(), Ck.Fix(a, lane, more, t), Fix.zero(), Vals(), ec, fix.n0(a, lane, more, t), consts.all()))

def vars(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Vars(S.Made.ss(28n, Ck.First()), 0, Ck.Fix(a, lane, more, t), Vals()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))))))))

def bufs(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Bufs(4n, 0, Ck.Fix(a, lane, more, t), Vals()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))

def input(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Input(Ck.Fix(a, lane, more, t), Vals()):
  ({==}, {==})

def zero(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Has(Ck.Fix(a, lane, more, t), Vals(), Sh.Ids.const(Ck.Ids(), 0), Sp.Lit(0)):
  {==}
