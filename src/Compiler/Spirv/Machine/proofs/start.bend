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

def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def Ids.after(xs: List<&2, U32>, id: U32) -> U32:
  match xs:
    case Nil{}:
      id
    case Con{_, rest}:
      Ids.after(rest, U32.inc(id))

def Vals0() -> F.Vals():
  S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{})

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

def ss.parts.eq() -> {S.Made.ss(28n, Ck.First()) == List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))) : List<&2, U32>}:
  {==}

def has.in(+f: F.Fix, +vals: F.Vals(), +x: U32, +v: Sx.Val, h: {Tr.Tree.get(Sx.Val, vals, x) == Some{v} : Maybe<&2, Sx.Val>}) -> F.Has(f, vals, x, v):
  %Equal.sym(Maybe<&2, Sx.Val>, Tr.Tree.get(Sx.Val, vals, x), Some{v}, h) :
    {Maybe.or(&2, Sx.Val, _, Tr.Tree.get(Sx.Val, Ln.Code.base(F.Fix.c(f)), x)) == Some{v} : Maybe<&2, Sx.Val>}
  {==}

def Vals.has(ss: List<&2, U32>, +id: U32, +vals: F.Vals()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      P2({Tr.Tree.get(Sx.Val, vals, id) == Some{Sp.Var(s, Tt.Ty.word())} : Maybe<&2, Sx.Val>},
        Vals.has(rest, U32.inc(id), vals))

def vals.has.app(xs: List<&2, U32>, +ys: List<&2, U32>, +id: U32, +vals: F.Vals(),
  hx: Vals.has(xs, id, vals), hy: Vals.has(ys, Ids.after(xs, id), vals)) ->
  Vals.has(List.append(&2, U32, xs, ys), id, vals):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, rest} Tuple{a, b}:
      (a, vals.has.app(rest, ys, U32.inc(id), vals, b, hy))

def vals.has.at(+ss: List<&2, U32>, +id1: U32, +id2: U32, +vals: F.Vals(), e: {id1 == id2 : U32}, h: Vals.has(ss, id2, vals)) ->
  Vals.has(ss, id1, vals):
  %Equal.sym(U32, id1, id2, e) : Vals.has(ss, _, vals)
  h

def vals.has.rw(+ss1: List<&2, U32>, +ss2: List<&2, U32>, +id: U32, +vals: F.Vals(), e: {ss1 == ss2 : List<&2, U32>}, h: Vals.has(ss2, id, vals)) ->
  Vals.has(ss1, id, vals):
  %Equal.sym(List<&2, U32>, ss1, ss2, e) : Vals.has(_, id, vals)
  h

def after.sa() -> {Ids.after(Ss.a(), 92) == 99 : U32}:
  {==}

def after.sb() -> {Ids.after(Ss.b(), 99) == 106 : U32}:
  {==}

def after.sc() -> {Ids.after(Ss.c(), 106) == 113 : U32}:
  {==}

def vals.has.all() -> Vals.has(S.Made.ss(28n, Ck.First()), 92, Vals0()):
  vals.has.rw(S.Made.ss(28n, Ck.First()), List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))), 92, Vals0(), ss.parts.eq(), vals.has.rw(List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))), List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))), 92, Vals0(), {==}, vals.has.app(Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), 92, Vals0(), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), vals.has.at(List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), Ids.after(Ss.a(), 92), 99, Vals0(), after.sa(), vals.has.rw(List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), 99, Vals0(), {==}, vals.has.app(Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()), 99, Vals0(), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), vals.has.at(List.append(&2, U32, Ss.c(), Ss.d()), Ids.after(Ss.b(), 99), 106, Vals0(), after.sb(), vals.has.rw(List.append(&2, U32, Ss.c(), Ss.d()), List.append(&2, U32, Ss.c(), Ss.d()), 106, Vals0(), {==}, vals.has.app(Ss.c(), Ss.d(), 106, Vals0(), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), vals.has.at(Ss.d(), Ids.after(Ss.c(), 106), 113, Vals0(), after.sc(), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))

def Vt.ready(ss: List<&2, U32>, +vt: F.Vals()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      P2({Tr.Tree.get(Sx.Val, vt, s) == Some{Ln.Ty.blank(Tt.Ty.to_var())} : Maybe<&2, Sx.Val>},
        Vt.ready(rest, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))))

def vt.ready.app(xs: List<&2, U32>, +ys: List<&2, U32>, +vt: F.Vals(),
  hx: Vt.ready(xs, vt), hy: Vt.ready(ys, S.Cleared(xs, vt))) ->
  Vt.ready(List.append(&2, U32, xs, ys), vt):
  match xs hx:
    case Nil{} _:
      hy
    case Con{+s, rest} Tuple{a, b}:
      (a, vt.ready.app(rest, ys, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)), b, hy))

def vt.ready.rw(+ss1: List<&2, U32>, +ss2: List<&2, U32>, +vt: F.Vals(), e: {ss1 == ss2 : List<&2, U32>}, h: Vt.ready(ss2, vt)) ->
  Vt.ready(ss1, vt):
  %Equal.sym(List<&2, U32>, ss1, ss2, e) : Vt.ready(_, vt)
  h

def ready.join(ss: List<&2, U32>, +id: U32, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(),
  hv: Vals.has(ss, id, vals), ht: Vt.ready(ss, vt)) -> S.Ready(ss, id, f, vals, vt):
  match ss hv ht:
    case Nil{} _ _:
      Unit{}
    case Con{+s, rest} Tuple{a, b} Tuple{c, d}:
      (has.in(f, vals, id, Sp.Var(s, Tt.Ty.word()), a),
        (c, ready.join(rest, U32.inc(id), f, vals, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)), b, d)))

def ready(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> S.Ready(S.Made.ss(28n, Ck.First()), Var0(), Ck.Fix(a, lane, more, t), Vals(), Made(lane, more)):
  %Equal.sym(U32, Var0(), 92, {==}) : S.Ready(S.Made.ss(28n, Ck.First()), _, Ck.Fix(a, lane, more, t), Vals(), Made(lane, more))
  %Equal.sym(F.Vals(), Vals(), Vals0(), vals.is()) : S.Ready(S.Made.ss(28n, Ck.First()), 92, Ck.Fix(a, lane, more, t), _, Made(lane, more))
  ready.join(S.Made.ss(28n, Ck.First()), 92, Ck.Fix(a, lane, more, t), Vals0(), Made(lane, more), vals.has.all(), vt.ready.rw(S.Made.ss(28n, Ck.First()), List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))), Made(lane, more), ss.parts.eq(), vt.ready.rw(List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))), List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))), Made(lane, more), {==}, vt.ready.app(Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), Made(lane, more), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), vt.ready.rw(List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), S.Cleared(Ss.a(), Made(lane, more)), {==}, vt.ready.app(Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()), S.Cleared(Ss.a(), Made(lane, more)), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), vt.ready.rw(List.append(&2, U32, Ss.c(), Ss.d()), List.append(&2, U32, Ss.c(), Ss.d()), S.Cleared(Ss.b(), S.Cleared(Ss.a(), Made(lane, more))), {==}, vt.ready.app(Ss.c(), Ss.d(), S.Cleared(Ss.b(), S.Cleared(Ss.a(), Made(lane, more))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))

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

def consts.app(xs: List<&2, U32>, +ys: List<&2, U32>, +id: U32, +f: F.Fix, +vals: F.Vals(),
  hx: F.Consts(xs, id, f, vals), hy: F.Consts(ys, Ids.after(xs, id), f, vals)) ->
  F.Consts(List.append(&2, U32, xs, ys), id, f, vals):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, rest} Tuple{a, b}:
      (a, consts.app(rest, ys, U32.inc(id), f, vals, b, hy))

def consts.at(+ks: List<&2, U32>, +id1: U32, +id2: U32, +f: F.Fix, +vals: F.Vals(), e: {id1 == id2 : U32}, h: F.Consts(ks, id2, f, vals)) ->
  F.Consts(ks, id1, f, vals):
  %Equal.sym(U32, id1, id2, e) : F.Consts(ks, _, f, vals)
  h

def consts.ks(+ks1: List<&2, U32>, +ks2: List<&2, U32>, +id: U32, +f: F.Fix, +vals: F.Vals(), e: {ks1 == ks2 : List<&2, U32>}, h: F.Consts(ks2, id, f, vals)) ->
  F.Consts(ks1, id, f, vals):
  %Equal.sym(List<&2, U32>, ks1, ks2, e) : F.Consts(_, id, f, vals)
  h

def consts.same(ks: List<&2, U32>, +id: U32, +f1: F.Fix, +f2: F.Fix, +vals: F.Vals(),
  +ec: {Ln.Code.base(F.Fix.c(f1)) == Ln.Code.base(F.Fix.c(f2)) : F.Vals()},
  +en: {F.Fix.n0(f1) == F.Fix.n0(f2) : U32},
  h: F.Consts(ks, id, f2, vals)) -> F.Consts(ks, id, f1, vals):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{+k, rest} Tuple{a, b}:
      ({\{Tuple: a2 => b2 => ((%Equal.sym(F.Vals(), Ln.Code.base(F.Fix.c(f1)), Ln.Code.base(F.Fix.c(f2)), ec) : {Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, vals, id), Tr.Tree.get(Sx.Val, _, id)) == Some{Sp.Lit(k)} : Maybe<&2, Sx.Val>}; a2), (%Equal.sym(U32, F.Fix.n0(f1), F.Fix.n0(f2), en) : {U32.is_lt(id, _) == True{} : Bool}; b2)); \{}} : @h2: F.Low(f2, vals, id, Sp.Lit(k)) -> F.Low(f1, vals, id, Sp.Lit(k))}(a), consts.same(rest, U32.inc(id), f1, f2, vals, ec, en, b))

def tree.open(-u: Unit) -> {Ck.Tree(0n) == Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())) : Sx.Module}:
  {==}

def code.open(-u: Unit) -> {Ck.Code() == Ds.Code.of(Ck.Tree(0n)) : Ln.Code}:
  {==}

def base.is(-u: Unit) -> {Ln.Code.base(Ck.Code()) == Base.zero() : F.Vals()}:
  Equal.trans(F.Vals(), Ln.Code.base(Ck.Code()), Ln.Code.base(Ds.Code.of(Ck.Tree(0n))), Base.zero(),
    Equal.cong(Ln.Code, F.Vals(), c => Ln.Code.base(c), Ck.Code(), Ds.Code.of(Ck.Tree(0n)), code.open(Unit{})),
    Equal.trans(F.Vals(), Ln.Code.base(Ds.Code.of(Ck.Tree(0n))), Base.of(Tt.Shader.ks(Ma.Machine.shader())), Base.zero(),
      Equal.trans(F.Vals(), Ln.Code.base(Ds.Code.of(Ck.Tree(0n))), Ln.Code.base(Ds.Code.of(Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())))), Base.of(Tt.Shader.ks(Ma.Machine.shader())), Equal.cong(Sx.Module, F.Vals(), x => Ln.Code.base(Ds.Code.of(x)), Ck.Tree(0n), Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())), tree.open(Unit{})), {==}),
      Equal.cong(List<&2, U32>, F.Vals(), ks => Base.of(ks), Tt.Shader.ks(Ma.Machine.shader()), Ks.KS(), Ks.shader.ks())))

def fix.open(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {Ck.Fix(a, lane, more, t) == F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t} : F.Fix}:
  {==}

def fix.c(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.c(Ck.Fix(a, lane, more, t)) == Ck.Code() : Ln.Code}:
  Equal.trans(Ln.Code, F.Fix.c(Ck.Fix(a, lane, more, t)), F.Fix.c(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), Ck.Code(),
    Equal.cong(F.Fix, Ln.Code, f => F.Fix.c(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.open(a, lane, more, t)),
    {==})

def fix.n0(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.n0(Ck.Fix(a, lane, more, t)) == 120 : U32}:
  Equal.trans(U32, F.Fix.n0(Ck.Fix(a, lane, more, t)), Ck.Label(), 120,
    Equal.trans(U32, F.Fix.n0(Ck.Fix(a, lane, more, t)), F.Fix.n0(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), Ck.Label(),
      Equal.cong(F.Fix, U32, f => F.Fix.n0(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.open(a, lane, more, t)),
      {==}),
    Ck.label.is())

def consts(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Consts(F.Ids.ks(Ck.Ids()), Sh.Id.consts(), Ck.Fix(a, lane, more, t), Vals()):
  +ec = Equal.trans(F.Vals(), Ln.Code.base(F.Fix.c(Ck.Fix(a, lane, more, t))), Ln.Code.base(Ck.Code()), Base.zero(),
    Equal.cong(Ln.Code, F.Vals(), c => Ln.Code.base(c), F.Fix.c(Ck.Fix(a, lane, more, t)), Ck.Code(), fix.c(a, lane, more, t)),
    base.is(Unit{}))
  consts.ks(F.Ids.ks(Ck.Ids()), Ks.KS(), Sh.Id.consts(), Ck.Fix(a, lane, more, t), Vals(), Equal.trans(List<&2, U32>, F.Ids.ks(Ck.Ids()), F.Ids.ks(Ks.Ids0()), Ks.KS(), Equal.cong(Sh.Ids, List<&2, U32>, ids => F.Ids.ks(ids), Ck.Ids(), Ks.Ids0(), Ck.ids.is()), {==}),
    consts.same(Ks.KS(), Sh.Id.consts(), Ck.Fix(a, lane, more, t), Fix.zero(), Vals(), ec, fix.n0(a, lane, more, t), consts.ks(Ks.KS(), List.append(&2, U32, Part.a(), List.append(&2, U32, Part.b(), List.append(&2, U32, Part.c(), Part.d()))), Sh.Id.consts(), Fix.zero(), Vals(), {==}, consts.at(List.append(&2, U32, Part.a(), List.append(&2, U32, Part.b(), List.append(&2, U32, Part.c(), Part.d()))), Sh.Id.consts(), 18, Fix.zero(), Vals(), {==}, consts.ks(List.append(&2, U32, Part.a(), List.append(&2, U32, Part.b(), List.append(&2, U32, Part.c(), Part.d()))), List.append(&2, U32, Part.a(), List.append(&2, U32, Part.b(), List.append(&2, U32, Part.c(), Part.d()))), 18, Fix.zero(), Vals(), {==}, consts.app(Part.a(), List.append(&2, U32, Part.b(), List.append(&2, U32, Part.c(), Part.d())), 18, Fix.zero(), Vals(), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))), consts.at(List.append(&2, U32, Part.b(), List.append(&2, U32, Part.c(), Part.d())), Ids.after(Part.a(), 18), 37, Fix.zero(), Vals(), {==}, consts.ks(List.append(&2, U32, Part.b(), List.append(&2, U32, Part.c(), Part.d())), List.append(&2, U32, Part.b(), List.append(&2, U32, Part.c(), Part.d())), 37, Fix.zero(), Vals(), {==}, consts.app(Part.b(), List.append(&2, U32, Part.c(), Part.d()), 37, Fix.zero(), Vals(), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))), consts.at(List.append(&2, U32, Part.c(), Part.d()), Ids.after(Part.b(), 37), 56, Fix.zero(), Vals(), {==}, consts.ks(List.append(&2, U32, Part.c(), Part.d()), List.append(&2, U32, Part.c(), Part.d()), 56, Fix.zero(), Vals(), {==}, consts.app(Part.c(), Part.d(), 56, Fix.zero(), Vals(), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))), consts.at(Part.d(), Ids.after(Part.c(), 56), 74, Fix.zero(), Vals(), {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))

def fix.base(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {Ln.Code.base(F.Fix.c(Ck.Fix(a, lane, more, t))) == Base.zero() : F.Vals()}:
  Equal.trans(F.Vals(), Ln.Code.base(F.Fix.c(Ck.Fix(a, lane, more, t))), Ln.Code.base(Ck.Code()), Base.zero(),
    Equal.cong(Ln.Code, F.Vals(), c => Ln.Code.base(c), F.Fix.c(Ck.Fix(a, lane, more, t)), Ck.Code(), fix.c(a, lane, more, t)),
    base.is(Unit{}))

def Var.ids.ok(ss: List<&2, U32>, +j: U32, +id: U32) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{_, rest}:
      P2(P2({Sh.Ids.var(Ks.Ids0(), j) == id : U32}, {U32.is_lt(id, 120) == True{} : Bool}),
        Var.ids.ok(rest, U32.inc(j), U32.inc(id)))

def var.ids.app(xs: List<&2, U32>, +ys: List<&2, U32>, +j: U32, +id: U32,
  hx: Var.ids.ok(xs, j, id), hy: Var.ids.ok(ys, Ids.after(xs, j), Ids.after(xs, id))) ->
  Var.ids.ok(List.append(&2, U32, xs, ys), j, id):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, rest} Tuple{a, b}:
      (a, var.ids.app(rest, ys, U32.inc(j), U32.inc(id), b, hy))

def var.ids.at(+ss: List<&2, U32>, +j1: U32, +j2: U32, +id1: U32, +id2: U32,
  ej: {j1 == j2 : U32}, ei: {id1 == id2 : U32}, h: Var.ids.ok(ss, j2, id2)) ->
  Var.ids.ok(ss, j1, id1):
  %Equal.sym(U32, j1, j2, ej) : Var.ids.ok(ss, _, id1)
  %Equal.sym(U32, id1, id2, ei) : Var.ids.ok(ss, j2, _)
  h

def var.ids.rw(+ss1: List<&2, U32>, +ss2: List<&2, U32>, +j: U32, +id: U32,
  e: {ss1 == ss2 : List<&2, U32>}, h: Var.ids.ok(ss2, j, id)) ->
  Var.ids.ok(ss1, j, id):
  %Equal.sym(List<&2, U32>, ss1, ss2, e) : Var.ids.ok(_, j, id)
  h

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
      ((%Equal.sym(Sh.Ids, F.Fix.ids(f), Ks.Ids0(), ei) : F.Low(f, vals, Sh.Ids.var(_, j), Sp.Var(s, Tt.Ty.word())); %Equal.sym(U32, Sh.Ids.var(Ks.Ids0(), j), id, ej) : F.Low(f, vals, _, Sp.Var(s, Tt.Ty.word())); %Equal.sym(F.Vals(), vals, vals0, ev) : F.Low(f, _, id, Sp.Var(s, Tt.Ty.word())); (has.in(f, vals0, id, Sp.Var(s, Tt.Ty.word()), a), (%Equal.sym(U32, F.Fix.n0(f), 120, en) : {U32.is_lt(id, _) == True{} : Bool}; hlt))),
        vars.join(rest, U32.inc(j), U32.inc(id), f, vals, vals0, ei, en, ev, b, r))

def vars(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Vars(S.Made.ss(28n, Ck.First()), 0, Ck.Fix(a, lane, more, t), Vals()):
  vars.join(S.Made.ss(28n, Ck.First()), 0, 92, Ck.Fix(a, lane, more, t), Vals(), Vals0(),
    Equal.trans(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Ids(), Ks.Ids0(), Equal.trans(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), F.Fix.ids(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), Ck.Ids(), Equal.cong(F.Fix, Sh.Ids, f => F.Fix.ids(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.open(a, lane, more, t)), {==}), Ck.ids.is()), fix.n0(a, lane, more, t), vals.is(), vals.has.all(), var.ids.rw(S.Made.ss(28n, Ck.First()), List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))), 0, 92, ss.parts.eq(), var.ids.rw(List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))), List.append(&2, U32, Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()))), 0, 92, {==}, var.ids.app(Ss.a(), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), 0, 92, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))), var.ids.at(List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), Ids.after(Ss.a(), 0), 7, Ids.after(Ss.a(), 92), 99, {==}, after.sa(), var.ids.rw(List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), List.append(&2, U32, Ss.b(), List.append(&2, U32, Ss.c(), Ss.d())), 7, 99, {==}, var.ids.app(Ss.b(), List.append(&2, U32, Ss.c(), Ss.d()), 7, 99, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))), var.ids.at(List.append(&2, U32, Ss.c(), Ss.d()), Ids.after(Ss.b(), 7), 14, Ids.after(Ss.b(), 99), 106, {==}, after.sb(), var.ids.rw(List.append(&2, U32, Ss.c(), Ss.d()), List.append(&2, U32, Ss.c(), Ss.d()), 14, 106, {==}, var.ids.app(Ss.c(), Ss.d(), 14, 106, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))), var.ids.at(Ss.d(), Ids.after(Ss.c(), 14), 21, Ids.after(Ss.c(), 106), 113, {==}, after.sc(), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))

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
      P2(P2({Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, vals, U32.add(14, j)), Tr.Tree.get(Sx.Val, Base.zero(), U32.add(14, j))) == Some{Sp.Buf(j)} : Maybe<&2, Sx.Val>},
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
  bufs.join(4n, 0, Ck.Fix(a, lane, more, t), Vals(), Vals0(), fix.base(a, lane, more, t), fix.n0(a, lane, more, t), vals.is(), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))

def input(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Input(Ck.Fix(a, lane, more, t), Vals()):
  low.from.base(Ck.Fix(a, lane, more, t), Vals(), Vals0(), 12, Sp.Var(12, Tt.Ty.three()), fix.base(a, lane, more, t), fix.n0(a, lane, more, t), vals.is(), {==}, {==})

def zero(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Has(Ck.Fix(a, lane, more, t), Vals(), Sh.Ids.const(Ck.Ids(), 0), Sp.Lit(0)):
  %Equal.sym(U32, Sh.Ids.const(Ck.Ids(), 0), 18, Equal.trans(U32, Sh.Ids.const(Ck.Ids(), 0), Sh.Ids.const(Ks.Ids0(), 0), 18, Equal.cong(Sh.Ids, U32, ids => Sh.Ids.const(ids, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()), {==})) : F.Has(Ck.Fix(a, lane, more, t), Vals(), _, Sp.Lit(0))
  has.from.base(Ck.Fix(a, lane, more, t), Vals(), Vals0(), 18, Sp.Lit(0), fix.base(a, lane, more, t), vals.is(), {==})
