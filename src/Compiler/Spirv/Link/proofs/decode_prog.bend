import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as Tp
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/dispatch.bend as Ds
import ../../../../Spirv/shared/decode.bend as Sde
import ../../../../Spirv/shared/valid.bend as Va
import ../../../Runtime/program.bend as Rp
import ../../../Native/impl.bend as Nt
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/checks.bend as Ck
import ../../Machine/proofs/fetch.bend as F
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/law.bend as Lw
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./decode.bend as De
import ./frames.bend as Fr

# Decoding a linked SPIR-V program and bridging Spirv.run to Machine/host/law
# ===========================================================================
#
# Proves:
# 1. Byte/word round-trip: Sv.Spirv.words on Ls.U32.bytes, Ls.Words.bytes, Ls.Code.bytes.
# 2. Exact word count of Sh.Shader.words, Lw.Single() <= len(Ma.Machine.words()), and
#    N.fits(32n, len(Ma.Machine.words())) == True (without unfolding Ma.Machine.words()).
# 3. Program decoding: Sv.Spirv.part(Ma.Machine.words()) and Sv.Spirv.program(...)
#    produce the machine module Ck.Tree(len(Ma.Machine.words())) and code.
# 4. End-to-end Sv.Spirv.run bridge (refused, Lw.ends, Lw.early, Lw.goes_on over Md.Start),
#    plus driver helpers (groups.pos, most.to_nat, most.lt65536) and initial Sv.Spirv.first
#    buffer/layout facts (control[0..5] == 0, sizes 16384/0/0/len(code), De.Code at 0).

# Section 1: Byte / Word round-trip (Sv.Spirv.words on U32.bytes, Words.bytes, Code.bytes)
# ----------------------------------------------------------------------------------------

def word.cat.split(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {Sd.Word.cat(n, m, Sd.Word.low(n, m, w), Sd.Word.high(n, m, w)) == w : Word(Nat.add(n, m))}:
  match n w:
    case 0n _:
      {==}
    case 1n++p WCon{+b, +t}:
      Wd.con.eq(Nat.add(p, m), b,
        Sd.Word.cat(p, m, Sd.Word.low(p, m, t), Sd.Word.high(p, m, t)), t,
        word.cat.split(p, m, t))

def word.cat.assoc8816(x: Word(8n), +y: Word(8n), +z: Word(16n)) ->
  {Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, z)) == Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, x, y), z) : Word(32n)}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def word32.bytes.roundtrip(+w: Word(32n)) ->
  {Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, w)), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, w)), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w))))) == w : Word(32n)}:
  +l = Sd.Word.low(16n, 16n, w)
  +h = Sd.Word.high(16n, 16n, w)
  +eh : {Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, h), Sd.Word.high(8n, 8n, h)) == h : Word(16n)} = word.cat.split(8n, 8n, h)
  +el : {Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, l), Sd.Word.high(8n, 8n, l)) == l : Word(16n)} = word.cat.split(8n, 8n, l)
  %Equal.sym(Word(16n), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, h), Sd.Word.high(8n, 8n, h)), h, eh) :
    {Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, l), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, l), _)) == w : Word(32n)}
  Equal.trans(Word(32n),
    Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, l), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, l), h)),
    Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, l), Sd.Word.high(8n, 8n, l)), h),
    w,
    word.cat.assoc8816(Sd.Word.low(8n, 8n, l), Sd.Word.high(8n, 8n, l), h),
    (%Equal.sym(Word(16n), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, l), Sd.Word.high(8n, 8n, l)), l, el) :
      {Sd.Word.cat(16n, 16n, _, h) == w : Word(32n)};
     word.cat.split(16n, 16n, w)))

# LAW: Sv.Spirv.words inverts Ls.U32.bytes on any prefix
def u32.bytes.words(x: U32, +r: List<&2, Word(8n)>, +ws: List<&2, U32>,
  h: {Sv.Spirv.words(r) == Some{ws} : Maybe<&2, List<&2, U32>>}) ->
  {Sv.Spirv.words(Ls.U32.bytes(x, r)) == Some{Con{x, ws}} : Maybe<&2, List<&2, U32>>}:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(16n, 16n, w)
      +hh = Sd.Word.high(16n, 16n, w)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Sv.Spirv.words(r), Some{ws}, h) :
        {Maybe.map(&2, List<&2, U32>, List<&2, U32>, us => Con{U32{Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, l), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, l), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, hh), Sd.Word.high(8n, 8n, hh))))}, us}, _) == Some{Con{U32{w}, ws}} : Maybe<&2, List<&2, U32>>}
      Equal.cong(Word(32n), Maybe<&2, List<&2, U32>>, v => Some{Con{U32{v}, ws}},
        Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, l), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, l), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, hh), Sd.Word.high(8n, 8n, hh)))),
        w, word32.bytes.roundtrip(w))

# LAW: Sv.Spirv.words inverts Ls.Words.bytes on any prefix
def words.bytes.words(xs: List<&2, U32>, +r: List<&2, Word(8n)>, +ws: List<&2, U32>,
  h: {Sv.Spirv.words(r) == Some{ws} : Maybe<&2, List<&2, U32>>}) ->
  {Sv.Spirv.words(Ls.Words.bytes(xs, r)) == Some{List.append(&2, U32, xs, ws)} : Maybe<&2, List<&2, U32>>}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      u32.bytes.words(x, Ls.Words.bytes(rest, r), List.append(&2, U32, rest, ws), words.bytes.words(rest, r, ws, h))

# LAW: Sv.Spirv.words inverts Ls.Code.bytes(ms, code)
def code.bytes.words(+ms: List<&2, U32>, code: List<&2, U32>) ->
  {Sv.Spirv.words(Ls.Code.bytes(ms, code)) == Some{Con{1, Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, code)}}} : Maybe<&2, List<&2, U32>>}:
  match code:
    case Nil{}:
      +hm = words.bytes.words(ms, Nil{}, Nil{}, {==})
      u32.bytes.words(1, Ls.U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, Nil{})),
        Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, Nil{})},
        u32.bytes.words(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, Nil{}), List.append(&2, U32, ms, Nil{}), hm))
    case Con{+x, +rest}:
      +hr0 : {Sv.Spirv.words(Ls.Words.bytes(rest, Nil{})) == Some{rest} : Maybe<&2, List<&2, U32>>} =
        Equal.trans(Maybe<&2, List<&2, U32>>, Sv.Spirv.words(Ls.Words.bytes(rest, Nil{})), Some{List.append(&2, U32, rest, Nil{})}, Some{rest},
          words.bytes.words(rest, Nil{}, Nil{}, {==}),
          Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, zs => Some{zs}, List.append(&2, U32, rest, Nil{}), rest, K.app.nil(U32, rest)))
      +hx = u32.bytes.words(x, Ls.Words.bytes(rest, Nil{}), rest, hr0)
      +hm = words.bytes.words(ms, Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{})), Con{x, rest}, hx)
      u32.bytes.words(1, Ls.U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{})))),
        Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, Con{x, rest})},
        u32.bytes.words(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{}))),
          List.append(&2, U32, ms, Con{x, rest}), hm))

def lin.eq(+xs: List<&2, Nat>, +a: Li.E, +b: Li.E, +h: {Bool.and(Li.Sound([], a, b), Li.Sound([], b, a)) == True{} : Bool}) ->
  {Li.Ev(a, xs) == Li.Ev(b, xs) : Nat}:
  Li.eq.of(xs, [], a, b, {==}, K.and.l(Li.Sound([], a, b), Li.Sound([], b, a), h), K.and.r(Li.Sound([], a, b), Li.Sound([], b, a), h))

# Section 2: How many words the machine has
# ------------------------------------------

# LAW: The machine module has at least Lw.Single() words (required by Machine/host/law.bend)
def machine.single.le() -> L.Le(Lw.Single(), List.length(&2, U32, Ma.Machine.words())):
  Kn.single()

# LAW: The length of Ma.Machine.words() fits in 32 bits
def machine.words.fits32() -> {N.fits(32n, List.length(&2, U32, Ma.Machine.words())) == True{} : Bool}:
  N.fits.le(32n, List.length(&2, U32, Ma.Machine.words()), Q.times2(15n, 1n), Kn.most(),
    Nu.small(16n, Q.times2(15n, 1n), {==}, Fr.fits.times2(15n, 1n, 1n, {==})))

# Section 3: Program decoding (Sv.Spirv.part, Sv.Spirv.parts, Sv.Spirv.program)
# ----------------------------------------------------------------------------

def list.take.zero(ys: List<&2, U32>) -> {List.take(&2, U32, ys, 0n) == Nil{} : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def list.drop.zero(ys: List<&2, U32>) -> {List.drop(&2, U32, ys, 0n) == ys : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def list.take.app(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.take(&2, U32, List.append(&2, U32, xs, ys), List.length(&2, U32, xs)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      list.take.zero(ys)
    case Con{+x, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, zs => Con{x, zs},
        List.take(&2, U32, List.append(&2, U32, rest, ys), List.length(&2, U32, rest)), rest, list.take.app(rest, ys))

def list.drop.app(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.drop(&2, U32, List.append(&2, U32, xs, ys), List.length(&2, U32, xs)) == ys : List<&2, U32>}:
  match xs:
    case Nil{}:
      list.drop.zero(ys)
    case Con{_, rest}:
      list.drop.app(rest, ys)

def part.of(+ws: List<&2, U32>, +m: Sx.Module,
  hv: {Va.Module.is_valid(ws, [1852399981, 0]) == True{} : Bool},
  hd: {Sde.Module.decode(ws, [1852399981, 0]) == Some{m} : Maybe<&2, Sx.Module>},
  hb: {Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m))) == True{} : Bool}) ->
  {Sv.Spirv.part(ws) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}:
  %Equal.sym(Bool, Va.Module.is_valid(ws, [1852399981, 0]), True{}, hv) :
    {Bool.pick(Maybe<&2, Sv.Spirv.Part>, _, Maybe.bind(&2, Sx.Module, Sv.Spirv.Part, Sde.Module.decode(ws, [1852399981, 0]),
      +m0 => Bool.pick(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m0))), Some{Sv.Spirv.Part{m0, Ds.Code.of(m0)}}, None{})), None{}) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}
  %Equal.sym(Maybe<&2, Sx.Module>, Sde.Module.decode(ws, [1852399981, 0]), Some{m}, hd) :
    {Maybe.bind(&2, Sx.Module, Sv.Spirv.Part, _,
      +m0 => Bool.pick(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m0))), Some{Sv.Spirv.Part{m0, Ds.Code.of(m0)}}, None{})) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}
  %Equal.sym(Bool, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m))), True{}, hb) :
    {Bool.pick(Maybe<&2, Sv.Spirv.Part>, _, Some{Sv.Spirv.Part{m, Ds.Code.of(m)}}, None{}) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}
  {==}

def shader.are_bound(+words: Nat, +s: Sh.Shader) ->
  {Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(Tt.Shader.module(words, s)))) == True{} : Bool}:
  {==}

def tree.eq(+words: Nat) -> {Tt.Shader.module(words, Ma.Machine.shader()) == Ck.Tree(words) : Sx.Module}:
  {==}

def part.machine.of(+ws: List<&2, U32>, +m: Sx.Module, +s: Sh.Shader,
  hv: {Va.Module.is_valid(ws, [1852399981, 0]) == True{} : Bool},
  hd: {Sde.Module.decode(ws, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, ws), s)} : Maybe<&2, Sx.Module>},
  em: {Tt.Shader.module(List.length(&2, U32, ws), s) == m : Sx.Module}) ->
  {Sv.Spirv.part(ws) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}:
  %em :
    {Sv.Spirv.part(ws) == Some{Sv.Spirv.Part{_, Ds.Code.of(_)}} : Maybe<&2, Sv.Spirv.Part>}
  part.of(ws, Tt.Shader.module(List.length(&2, U32, ws), s), hv, hd, shader.are_bound(List.length(&2, U32, ws), s))

# LAW: Sv.Spirv.part decodes Ma.Machine.words() into Ck.Tree(len) and its compiled lane code
def part.machine() ->
  {Sv.Spirv.part(Ma.Machine.words()) == Some{Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, Ma.Machine.words())), Ds.Code.of(Ck.Tree(List.length(&2, U32, Ma.Machine.words())))}} : Maybe<&2, Sv.Spirv.Part>}:
  part.machine.of(Ma.Machine.words(), Ck.Tree(List.length(&2, U32, Ma.Machine.words())), Ma.Machine.shader(), Kn.valid(), Kn.tree(), tree.eq(List.length(&2, U32, Ma.Machine.words())))

def pick.prog.true(b: Bool, +x: Maybe<&2, Sv.Spirv.Program>, +y: Maybe<&2, Sv.Spirv.Program>, h: {b == True{} : Bool}) ->
  {Bool.pick(Maybe<&2, Sv.Spirv.Program>, b, x, y) == x : Maybe<&2, Sv.Spirv.Program>}:
  match b h:
    case True{} _:
      {==}
    case False{} e:
      K.ft({y == x : Maybe<&2, Sv.Spirv.Program>}, Equal.sym(Bool, False{}, True{}, e))

# Existential witness for code length <= 1073725440 without ever normalizing U32.to_nat(1073725440)
def CodeFits(+code: List<&2, U32>) -> Data:
  Sigma<&2, &2, U32, lim => K.P2({lim == 1073725440 : U32}, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool})>

def few.go.of.le(ws: List<&2, U32>, +k: Nat, +lim: U32, +elim: {lim == 1073725440 : U32},
  +hle: {Nat.is_le(Nat.add(k, List.length(&2, U32, ws)), U32.to_nat(lim)) == True{} : Bool}) ->
  {Sv.Spirv.few.go(ws, True{}, U32.from_nat(k)) == True{} : Bool}:
  match ws hle:
    case Nil{} _:
      {==}
    case Con{_, +rest} +hle0:
      +hflim : {N.fits(32n, U32.to_nat(lim)) == True{} : Bool} = Na.to.fits(lim)
      +hk1 : Li.Le(1n+k, U32.to_nat(lim)) =
        Li.le([k, List.length(&2, U32, rest), U32.to_nat(lim)], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, (hle0, {==}))
      +hfk : {N.fits(32n, k) == True{} : Bool} =
        N.fits.le(32n, k, U32.to_nat(lim), Li.le([k, U32.to_nat(lim)], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}], Li.V{0n}, Li.V{1n}, (hk1, {==})), hflim)
      +hlt : {U32.is_lt(U32.from_nat(k), lim) == True{} : Bool} =
        (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_lt(_, lim) == True{} : Bool};
         %Na.from.to(lim) : {U32.is_lt(Gr.U(k), _) == True{} : Bool};
         %Equal.sym(U32, U32.from_nat(U32.to_nat(lim)), Gr.U(U32.to_nat(lim)), N.u32.from(U32.to_nat(lim))) : {U32.is_lt(Gr.U(k), _) == True{} : Bool};
         Nu.lt.yes(k, U32.to_nat(lim), hfk, hflim, hk1))
      +hlt0 : {U32.is_lt(U32.from_nat(k), 1073725440) == True{} : Bool} =
        (%elim : {U32.is_lt(U32.from_nat(k), _) == True{} : Bool}; hlt)
      %Equal.sym(Bool, U32.is_lt(U32.from_nat(k), 1073725440), True{}, hlt0) :
        {Sv.Spirv.few.go(rest, _, U32.inc(U32.from_nat(k))) == True{} : Bool}
      few.go.of.le(rest, 1n+k, lim, elim, (%K.add.succ(k, List.length(&2, U32, rest)) : {Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}; hle0))

def parts.nil.true(+code: List<&2, U32>, hlim: CodeFits(code)) ->
  {Sv.Spirv.parts(Nil{}, code) == Some{Sv.Spirv.Program{Nil{}, code}} : Maybe<&2, Sv.Spirv.Program>}:
  (+lim, (elim, h)) = hlim
  pick.prog.true(Sv.Spirv.few.go(code, True{}, 0), Some{Sv.Spirv.Program{Nil{}, code}}, None{}, few.go.of.le(code, 0n, lim, elim, h))

def program.one(+u: U32, +ws: List<&2, U32>) ->
  {Sv.Spirv.program(Con{1, Con{u, ws}}) ==
   Sv.Spirv.parts.con(Sv.Spirv.part(List.take(&2, U32, ws, U32.to_nat(u))), Sv.Spirv.parts(Nil{}, List.drop(&2, U32, ws, U32.to_nat(u)))) : Maybe<&2, Sv.Spirv.Program>}:
  +e1 : {Sv.Spirv.program(Con{1, Con{u, ws}}) == Sv.Spirv.parts(Con{u, List.take(&2, U32, ws, 0n)}, List.drop(&2, U32, ws, 0n)) : Maybe<&2, Sv.Spirv.Program>} =
    Equal.cong(Nat, Maybe<&2, Sv.Spirv.Program>,
      k => Sv.Spirv.parts(List.take(&2, U32, Con{u, ws}, k), List.drop(&2, U32, Con{u, ws}, k)),
      U32.to_nat(1), 1n, {==})
  +e2 : {Sv.Spirv.parts(Con{u, List.take(&2, U32, ws, 0n)}, List.drop(&2, U32, ws, 0n)) == Sv.Spirv.parts(Con{u, Nil{}}, ws) : Maybe<&2, Sv.Spirv.Program>} =
    (%Equal.sym(List<&2, U32>, List.take(&2, U32, ws, 0n), Nil{}, list.take.zero(ws)) :
      {Sv.Spirv.parts(Con{u, _}, List.drop(&2, U32, ws, 0n)) == Sv.Spirv.parts(Con{u, Nil{}}, ws) : Maybe<&2, Sv.Spirv.Program>};
     %Equal.sym(List<&2, U32>, List.drop(&2, U32, ws, 0n), ws, list.drop.zero(ws)) :
      {Sv.Spirv.parts(Con{u, Nil{}}, _) == Sv.Spirv.parts(Con{u, Nil{}}, ws) : Maybe<&2, Sv.Spirv.Program>};
     {==})
  Equal.trans(Maybe<&2, Sv.Spirv.Program>,
    Sv.Spirv.program(Con{1, Con{u, ws}}),
    Sv.Spirv.parts(Con{u, List.take(&2, U32, ws, 0n)}, List.drop(&2, U32, ws, 0n)),
    Sv.Spirv.parts(Con{u, Nil{}}, ws),
    e1, e2)

def program.words.of(+ms: List<&2, U32>, +m: Sx.Module, +code: List<&2, U32>,
  +hf: {N.fits(32n, List.length(&2, U32, ms)) == True{} : Bool},
  hp: {Sv.Spirv.part(ms) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>},
  hlim: CodeFits(code)) ->
  {Sv.Spirv.program(Con{1, Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, code)}}) ==
   Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>}:
  +n = List.length(&2, U32, ms)
  +u = U32.from_nat(n)
  +ws = List.append(&2, U32, ms, code)
  +en : {U32.to_nat(u) == n : Nat} = U321.to.from(n, hf)
  +etake : {List.take(&2, U32, ws, U32.to_nat(u)) == ms : List<&2, U32>} =
    (%Equal.sym(Nat, U32.to_nat(u), n, en) : {List.take(&2, U32, ws, _) == ms : List<&2, U32>};
     list.take.app(ms, code))
  +edrop : {List.drop(&2, U32, ws, U32.to_nat(u)) == code : List<&2, U32>} =
    (%Equal.sym(Nat, U32.to_nat(u), n, en) : {List.drop(&2, U32, ws, _) == code : List<&2, U32>};
     list.drop.app(ms, code))
  +e1 : {Sv.Spirv.parts.con(Sv.Spirv.part(List.take(&2, U32, ws, U32.to_nat(u))), Sv.Spirv.parts(Nil{}, List.drop(&2, U32, ws, U32.to_nat(u)))) ==
         Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>} =
    (%Equal.sym(List<&2, U32>, List.take(&2, U32, ws, U32.to_nat(u)), ms, etake) :
      {Sv.Spirv.parts.con(Sv.Spirv.part(_), Sv.Spirv.parts(Nil{}, List.drop(&2, U32, ws, U32.to_nat(u)))) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>};
     %Equal.sym(List<&2, U32>, List.drop(&2, U32, ws, U32.to_nat(u)), code, edrop) :
      {Sv.Spirv.parts.con(Sv.Spirv.part(ms), Sv.Spirv.parts(Nil{}, _)) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>};
     %Equal.sym(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.part(ms), Some{Sv.Spirv.Part{m, Ds.Code.of(m)}}, hp) :
      {Sv.Spirv.parts.con(_, Sv.Spirv.parts(Nil{}, code)) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>};
     %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Sv.Spirv.parts(Nil{}, code), Some{Sv.Spirv.Program{Nil{}, code}}, parts.nil.true(code, hlim)) :
      {Sv.Spirv.parts.con(Some{Sv.Spirv.Part{m, Ds.Code.of(m)}}, _) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>};
     {==})
  Equal.trans(Maybe<&2, Sv.Spirv.Program>,
    Sv.Spirv.program(Con{1, Con{u, ws}}),
    Sv.Spirv.parts.con(Sv.Spirv.part(List.take(&2, U32, ws, U32.to_nat(u))), Sv.Spirv.parts(Nil{}, List.drop(&2, U32, ws, U32.to_nat(u)))),
    Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}},
    program.one(u, ws), e1)

def program.machine.of(+ms: List<&2, U32>, +m: Sx.Module, +code: List<&2, U32>,
  +hf: {N.fits(32n, List.length(&2, U32, ms)) == True{} : Bool},
  hp: {Sv.Spirv.part(ms) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>},
  hlim: CodeFits(code)) ->
  {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)) ==
   Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>}:
  +ew = code.bytes.words(ms, code)
  %Equal.sym(Maybe<&2, List<&2, U32>>, Sv.Spirv.words(Ls.Code.bytes(ms, code)),
    Some{Con{1, Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, code)}}}, ew) :
    {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, _, ws => Sv.Spirv.program(ws)) ==
     Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>}
  program.words.of(ms, m, code, hf, hp, hlim)

# LAW: Decoding the full byte stream Ls.Code.bytes(Ma.Machine.words(), code) gives the machine program
def program.machine(+code: List<&2, U32>, hlim: CodeFits(code)) ->
  {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(Ma.Machine.words(), code)), ws => Sv.Spirv.program(ws)) ==
   Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, Ma.Machine.words())), Ds.Code.of(Ck.Tree(List.length(&2, U32, Ma.Machine.words())))}], code}} : Maybe<&2, Sv.Spirv.Program>}:
  program.machine.of(Ma.Machine.words(), Ck.Tree(List.length(&2, U32, Ma.Machine.words())), code,
    machine.words.fits32(), part.machine(), hlim)

# Section 4: Driver helpers and Sv.Spirv.run -> Machine/host/law bridge
# ---------------------------------------------------------------------

def full.pad(n: Nat, +m: Nat, w: Word(n)) -> {N.full(Nat.add(n, 1n+m), Sd.Word.pad(n, 1n+m, w)) == False{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+p WCon{True{}, t}:
      full.pad(p, m, t)

# LAW: The driver group count 1 + pad(groups) is strictly positive (> 0)
def groups.pos(+k: Word(16n)) -> {U32.is_lt(0, U32.inc(U32{Sd.Word.pad(16n, 16n, k)})) == True{} : Bool}:
  +x : Word(32n) = Sd.Word.pad(16n, 16n, k)
  +y : U32 = U32.inc(U32{x})
  +ef : {N.full(32n, x) == False{} : Bool} = full.pad(16n, 15n, k)
  +eto : {U32.to_nat(y) == 1n+N.to(32n, x) : Nat} =
    (%ef : {N.to(32n, Word.inc(32n, x)) == N.bump(_, N.to(32n, x)) : Nat};
     N.inc.nat(32n, x))
  Equal.trans(Bool, U32.is_lt(0, y), Nat.is_lt(0n, U32.to_nat(y)), True{}, Na.lt.to(0, y),
    (%Equal.sym(Nat, U32.to_nat(y), 1n+N.to(32n, x), eto) : {Nat.is_lt(0n, _) == True{} : Bool}; {==}))

def word.to_nat.zero(n: Nat) -> {Word.to_nat(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, k => Nat.double(k), Word.to_nat(p, Word.zero(p)), 0n, word.to_nat.zero(p))

def word.is_zero.nat(+n: Nat, +w: Word(n)) -> {Sd.Word.is_zero(n, w) == Nat.is_eq(Word.to_nat(n, w), 0n) : Bool}:
  Equal.trans(Bool, Cmp.is_eq(Word.cmp(n, w, Word.zero(n))),
    Cmp.is_eq(Nat.cmp(Word.to_nat(n, w), Word.to_nat(n, Word.zero(n)))),
    Nat.is_eq(Word.to_nat(n, w), 0n),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(n, w, Word.zero(n)), Nat.cmp(Word.to_nat(n, w), Word.to_nat(n, Word.zero(n))), Q.cmp.to(n, w, Word.zero(n))),
    Equal.cong(Nat, Bool, k => Nat.is_eq(Word.to_nat(n, w), k), Word.to_nat(n, Word.zero(n)), 0n, word.to_nat.zero(n)))

def nat.eq.zero.false.ge1(k: Nat, h: {Nat.is_eq(k, 0n) == False{} : Bool}) -> L.Le(1n, k):
  match k h:
    case 0n h0:
      K.ft(L.Le(1n, 0n), h0)
    case 1n++p _:
      K.le.of_zero(p)

def word.is_zero.true.nat(+n: Nat, +w: Word(n), h: {Sd.Word.is_zero(n, w) == True{} : Bool}) -> {Word.to_nat(n, w) == 0n : Nat}:
  K.eq.nat(Word.to_nat(n, w), 0n,
    Equal.trans(Bool, Nat.is_eq(Word.to_nat(n, w), 0n), Sd.Word.is_zero(n, w), True{},
      Equal.sym(Bool, Sd.Word.is_zero(n, w), Nat.is_eq(Word.to_nat(n, w), 0n), word.is_zero.nat(n, w)), h))

def word.is_zero.false.ge1(+n: Nat, +w: Word(n), h: {Sd.Word.is_zero(n, w) == False{} : Bool}) -> L.Le(1n, Word.to_nat(n, w)):
  nat.eq.zero.false.ge1(Word.to_nat(n, w),
    Equal.trans(Bool, Nat.is_eq(Word.to_nat(n, w), 0n), Sd.Word.is_zero(n, w), False{},
      Equal.sym(Bool, Sd.Word.is_zero(n, w), Nat.is_eq(Word.to_nat(n, w), 0n), word.is_zero.nat(n, w)), h))

def word.to_nat.pad(n: Nat, +m: Nat, w: Word(n)) -> {Word.to_nat(Nat.add(n, m), Sd.Word.pad(n, m, w)) == Word.to_nat(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      word.to_nat.zero(m)
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Nat, Nat, k => Nat.double(k), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t), word.to_nat.pad(p, m, t))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+Nat.double(k), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t), word.to_nat.pad(p, m, t))

def word.to_nat.cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) ->
  {Word.to_nat(Nat.add(n, m), Sd.Word.cat(n, m, a, b)) == Nat.add(Word.to_nat(n, a), Q.times2(n, Word.to_nat(m, b))) : Nat}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      +ih = word.to_nat.cat(p, m, t, b)
      %Q.times2.out(p, Word.to_nat(m, b)) : {Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))) == Nat.add(Nat.double(Word.to_nat(p, t)), _) : Nat}
      Equal.trans(Nat, Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))),
        Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))),
        Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))),
        Equal.cong(Nat, Nat, k => Nat.double(k), Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b)), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), ih),
        (%Equal.sym(Nat, Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))), Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))), Fr.dbl.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))))) :
          {_ == Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))) : Nat};
         %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), Fr.dbl.add(Word.to_nat(p, t))) :
          {Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))) == Nat.add(_, Nat.double(Q.times2(p, Word.to_nat(m, b)))) : Nat};
         %Equal.sym(Nat, Nat.double(Q.times2(p, Word.to_nat(m, b))), Nat.add(Q.times2(p, Word.to_nat(m, b)), Q.times2(p, Word.to_nat(m, b))), Fr.dbl.add(Q.times2(p, Word.to_nat(m, b)))) :
          {Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))) == Nat.add(Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), _) : Nat};
         lin.eq([Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))],
           Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.V{0n}, Li.V{1n}}},
           Li.P{Li.P{Li.V{0n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{1n}}}, {==})))
    case 1n++p WCon{True{}, +t}:
      +ih = word.to_nat.cat(p, m, t, b)
      %Q.times2.out(p, Word.to_nat(m, b)) : {1n+Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))) == 1n+Nat.add(Nat.double(Word.to_nat(p, t)), _) : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))), Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))),
        Equal.trans(Nat, Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))),
          Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))),
          Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))),
          Equal.cong(Nat, Nat, k => Nat.double(k), Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b)), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), ih),
          (%Equal.sym(Nat, Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))), Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))), Fr.dbl.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))))) :
            {_ == Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))) : Nat};
           %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), Fr.dbl.add(Word.to_nat(p, t))) :
            {Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))) == Nat.add(_, Nat.double(Q.times2(p, Word.to_nat(m, b)))) : Nat};
           %Equal.sym(Nat, Nat.double(Q.times2(p, Word.to_nat(m, b))), Nat.add(Q.times2(p, Word.to_nat(m, b)), Q.times2(p, Word.to_nat(m, b))), Fr.dbl.add(Q.times2(p, Word.to_nat(m, b)))) :
            {Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))) == Nat.add(Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), _) : Nat};
           lin.eq([Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))],
             Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.V{0n}, Li.V{1n}}},
             Li.P{Li.P{Li.V{0n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{1n}}}, {==}))))

def word.to_nat.lt(n: Nat, w: Word(n)) -> L.Le(1n+Word.to_nat(n, w), Q.times2(n, 1n)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      +ih = word.to_nat.lt(p, t)
      %Q.times2.out(p, 1n) : L.Le(1n+Nat.double(Word.to_nat(p, t)), _)
      %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), Fr.dbl.add(Word.to_nat(p, t))) : L.Le(1n+_, Nat.double(Q.times2(p, 1n)))
      %Equal.sym(Nat, Nat.double(Q.times2(p, 1n)), Nat.add(Q.times2(p, 1n), Q.times2(p, 1n)), Fr.dbl.add(Q.times2(p, 1n))) : L.Le(1n+Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), _)
      Li.le([Word.to_nat(p, t), Q.times2(p, 1n)], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}], Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.V{0n}}}, Li.P{Li.V{1n}, Li.V{1n}}, (ih, (ih, {==})))
    case 1n++p WCon{True{}, +t}:
      +ih = word.to_nat.lt(p, t)
      %Q.times2.out(p, 1n) : L.Le(2n+Nat.double(Word.to_nat(p, t)), _)
      %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), Fr.dbl.add(Word.to_nat(p, t))) : L.Le(2n+_, Nat.double(Q.times2(p, 1n)))
      %Equal.sym(Nat, Nat.double(Q.times2(p, 1n)), Nat.add(Q.times2(p, 1n), Q.times2(p, 1n)), Fr.dbl.add(Q.times2(p, 1n))) : L.Le(2n+Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), _)
      Li.le([Word.to_nat(p, t), Q.times2(p, 1n)], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}], Li.P{Li.C{2n}, Li.P{Li.V{0n}, Li.V{0n}}}, Li.P{Li.V{1n}, Li.V{1n}}, (ih, (ih, {==})))

def times2.le.r(n: Nat, +a: Nat, +b: Nat, h: L.Le(a, b)) -> L.Le(Q.times2(n, a), Q.times2(n, b)):
  match n:
    case 0n:
      h
    case 1n++p:
      +ih = times2.le.r(p, a, b, h)
      %Q.times2.out(p, a) : L.Le(_, Q.times2(1n+p, b))
      %Q.times2.out(p, b) : L.Le(Nat.double(Q.times2(p, a)), _)
      %Equal.sym(Nat, Nat.double(Q.times2(p, a)), Nat.add(Q.times2(p, a), Q.times2(p, a)), Fr.dbl.add(Q.times2(p, a))) : L.Le(_, Nat.double(Q.times2(p, b)))
      %Equal.sym(Nat, Nat.double(Q.times2(p, b)), Nat.add(Q.times2(p, b), Q.times2(p, b)), Fr.dbl.add(Q.times2(p, b))) : L.Le(Nat.add(Q.times2(p, a), Q.times2(p, a)), _)
      Li.le([Q.times2(p, a), Q.times2(p, b)], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{1n}}, (ih, (ih, {==})))

def min.of.le(a: Nat, b: Nat, h: L.Le(a, b)) -> {Nat.min(a, b) == a : Nat}:
  match a b h:
    case 0n _ _:
      {==}
    case 1n++p 0n h0:
      K.ff({0n == 1n+p : Nat}, h0)
    case 1n++p 1n++q h0:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.min(p, q), p, min.of.le(p, q, h0))

def min.of.ge(a: Nat, b: Nat, h: L.Le(b, a)) -> {Nat.min(a, b) == b : Nat}:
  match a b h:
    case _ 0n _:
      Na.min.zero(a)
    case 0n 1n++q h0:
      K.ff({0n == 1n+q : Nat}, h0)
    case 1n++p 1n++q h0:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.min(p, q), q, min.of.ge(p, q, h0))

def pow2.sixteen() -> {Q.times2(16n, 1n) == 65536n : Nat}:
  {==}

def word64.split.nat(+m: Word(64n)) ->
  {Word.to_nat(64n, m) == Nat.add(Word.to_nat(16n, Sd.Word.low(16n, 48n, m)), Q.times2(16n, Word.to_nat(48n, Sd.Word.high(16n, 48n, m)))) : Nat}:
  +lo = Sd.Word.low(16n, 48n, m)
  +hi = Sd.Word.high(16n, 48n, m)
  Equal.trans(Nat, Word.to_nat(64n, m), Word.to_nat(64n, Sd.Word.cat(16n, 48n, lo, hi)),
    Nat.add(Word.to_nat(16n, lo), Q.times2(16n, Word.to_nat(48n, hi))),
    Equal.cong(Word(64n), Nat, v => Word.to_nat(64n, v), m, Sd.Word.cat(16n, 48n, lo, hi),
      Equal.sym(Word(64n), Sd.Word.cat(16n, 48n, lo, hi), m, word.cat.split(16n, 48n, m))),
    word.to_nat.cat(16n, 48n, lo, hi))

def most.to_nat.if(z: Bool, +m: Word(64n), ez: {Sd.Word.is_zero(48n, Sd.Word.high(16n, 48n, m)) == z : Bool}) ->
  {U32.to_nat(Bool.pick(U32, z, U32{Sd.Word.pad(16n, 16n, Sd.Word.low(16n, 48n, m))}, 65535)) == Ls.Pages(m) : Nat}:
  match z ez:
    case True{} ez0:
      +lo = Sd.Word.low(16n, 48n, m)
      +hi = Sd.Word.high(16n, 48n, m)
      +em = word64.split.nat(m)
      +eh0 : {Word.to_nat(48n, hi) == 0n : Nat} = word.is_zero.true.nat(48n, hi, ez0)
      +em0 : {Word.to_nat(64n, m) == Word.to_nat(16n, lo) : Nat} =
        Equal.trans(Nat, Word.to_nat(64n, m), Nat.add(Word.to_nat(16n, lo), Q.times2(16n, 0n)), Word.to_nat(16n, lo),
          (%eh0 : {Word.to_nat(64n, m) == Nat.add(Word.to_nat(16n, lo), Q.times2(16n, _)) : Nat}; em),
          K.add.zero(Word.to_nat(16n, lo)))
      +hle : L.Le(Word.to_nat(16n, lo), 65535n) =
        (%Equal.sym(Nat, Q.times2(16n, 1n), 65536n, pow2.sixteen()) : L.Le(1n+Word.to_nat(16n, lo), _); word.to_nat.lt(16n, lo))
      Equal.trans(Nat, Word.to_nat(32n, Sd.Word.pad(16n, 16n, lo)), Word.to_nat(16n, lo), Nat.min(Word.to_nat(64n, m), 65535n),
        word.to_nat.pad(16n, 16n, lo),
        (%Equal.sym(Nat, Word.to_nat(64n, m), Word.to_nat(16n, lo), em0) : {Word.to_nat(16n, lo) == Nat.min(_, 65535n) : Nat};
         Equal.sym(Nat, Nat.min(Word.to_nat(16n, lo), 65535n), Word.to_nat(16n, lo), min.of.le(Word.to_nat(16n, lo), 65535n, hle))))
    case False{} ez0:
      +lo = Sd.Word.low(16n, 48n, m)
      +hi = Sd.Word.high(16n, 48n, m)
      +em = word64.split.nat(m)
      +hge1 = word.is_zero.false.ge1(48n, hi, ez0)
      +hge65536 : L.Le(65536n, Q.times2(16n, Word.to_nat(48n, hi))) =
        (%pow2.sixteen() : L.Le(_, Q.times2(16n, Word.to_nat(48n, hi))); times2.le.r(16n, 1n, Word.to_nat(48n, hi), hge1))
      +hge : L.Le(65535n, Word.to_nat(64n, m)) =
        (%Equal.sym(Nat, Word.to_nat(64n, m), Nat.add(Word.to_nat(16n, lo), Q.times2(16n, Word.to_nat(48n, hi))), em) : L.Le(65535n, _);
         Li.le([Word.to_nat(16n, lo), Q.times2(16n, Word.to_nat(48n, hi))], [Li.F{Li.C{65536n}, Li.V{1n}}], Li.C{65535n}, Li.P{Li.V{0n}, Li.V{1n}}, (hge65536, {==})))
      Equal.sym(Nat, Nat.min(Word.to_nat(64n, m), 65535n), 65535n, min.of.ge(Word.to_nat(64n, m), 65535n, hge))

# LAW: Sv.Spirv.most(m) equals Ls.Pages(m) as a Nat
def most.to_nat(+m: Word(64n)) -> {U32.to_nat(Sv.Spirv.most(m)) == Ls.Pages(m) : Nat}:
  most.to_nat.if(Sd.Word.is_zero(48n, Sd.Word.high(16n, 48n, m)), m, {==})

def min.le.r(a: Nat, b: Nat) -> L.Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.le.r(p, q)

# LAW: Sv.Spirv.most(m) is strictly below 65536
def most.lt65536(+m: Word(64n)) -> {U32.is_lt(Sv.Spirv.most(m), 65536) == True{} : Bool}:
  +x = Sv.Spirv.most(m)
  +hle : L.Le(Ls.Pages(m), 65535n) = min.le.r(Word.to_nat(64n, m), 65535n)
  Equal.trans(Bool, U32.is_lt(x, 65536), Nat.is_lt(U32.to_nat(x), U32.to_nat(65536)), True{}, Na.lt.to(x, 65536),
    (%Equal.sym(Nat, U32.to_nat(x), Ls.Pages(m), most.to_nat(m)) : {Nat.is_lt(_, U32.to_nat(65536)) == True{} : Bool};
     K.le.lt(Ls.Pages(m), 65536n, hle)))

def run.refused.of(+ms: List<&2, U32>, +m0: Sx.Module, +f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  ep: {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)) ==
       Some{Sv.Spirv.Program{[Sv.Spirv.Part{m0, Ds.Code.of(m0)}], code}} : Maybe<&2, Sv.Spirv.Program>}) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(ms, code), i, rs, Sv.Spirv.Driver{m, grows, False{}, turns, groups, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}:
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>,
    Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)),
    Some{Sv.Spirv.Program{[Sv.Spirv.Part{m0, Ds.Code.of(m0)}], code}}, ep) :
    {Sv.Spirv.start(_, False{}, f, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), order, turns, grows, Con{i, rs}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}
  {==}

# LAW: When accepts == False, Sv.Spirv.run returns refused for any valid compiled code
def run.refused(+f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  hlim: CodeFits(code)) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, False{}, turns, groups, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}:
  run.refused.of(Ma.Machine.words(), Ck.Tree(List.length(&2, U32, Ma.Machine.words())), f, code, i, rs, m, grows, turns, groups, order, program.machine(code, hlim))

def run.eq.host.of(+ms: List<&2, U32>, +f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  ep: {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)) ==
       Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, ms)), Ds.Code.of(Ck.Tree(List.length(&2, U32, ms)))}], code}} : Maybe<&2, Sv.Spirv.Program>}) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(ms, code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) ==
   Lw.Run(f, Lw.Host(List.length(&2, U32, ms), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}) : Sv.Spirv.Outcome}:
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>,
    Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)),
    Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, ms)), Ds.Code.of(Ck.Tree(List.length(&2, U32, ms)))}], code}}, ep) :
    {Sv.Spirv.start(_, True{}, f, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), order, turns, grows, Con{i, rs}) ==
     Lw.Run(f, Lw.Host(List.length(&2, U32, ms), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}) : Sv.Spirv.Outcome}
  {==}

# LAW: When accepts == True, Sv.Spirv.run equals Lw.Run over Lw.Host(len(Machine.words()), ...)
def run.eq.host(+f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  hlim: CodeFits(code)) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) ==
   Lw.Run(f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}) : Sv.Spirv.Outcome}:
  run.eq.host.of(Ma.Machine.words(), f, code, i, rs, m, grows, turns, groups, order, program.machine(code, hlim))

# LAW: Bridge from Md.Steps ending in o to Sv.Spirv.run ending in o (with sufficient fuel)
def run.ends(+f: Nat, +k: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>, +o: Sv.Spirv.Outcome,
  hlim: CodeFits(code),
  he: {Md.Steps(k, Md.Start(code, turns, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.Cfg.end{o} : Md.Cfg},
  enough: L.Le(Lw.Bound(k, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)})), f)) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == o : Sv.Spirv.Outcome}:
  Equal.trans(Sv.Spirv.Outcome,
    Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}),
    Lw.Run(f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}),
    o,
    run.eq.host(f, code, i, rs, m, grows, turns, groups, order, hlim),
    Lw.ends(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), code, order, turns, grows, Con{i, rs}, k, f, o,
      machine.single.le(), groups.pos(groups), he, enough))

def early.map(+a: Sv.Spirv.Outcome, +b: Sv.Spirv.Outcome, +o: Sv.Spirv.Outcome, e: {a == b : Sv.Spirv.Outcome},
  h: {b == o : Sv.Spirv.Outcome} | {b == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}) ->
  {a == o : Sv.Spirv.Outcome} | {a == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match h:
    case Inl{h1}:
      Inl{Equal.trans(Sv.Spirv.Outcome, a, b, o, e, h1)}
    case Inr{h2}:
      Inr{Equal.trans(Sv.Spirv.Outcome, a, b, Sv.Spirv.Outcome.not_done{}, e, h2)}

# LAW: Bridge from Md.Steps ending in o to Sv.Spirv.run ending in o or not_done for any fuel f
def run.early(+f: Nat, +k: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>, +o: Sv.Spirv.Outcome,
  hlim: CodeFits(code),
  he: {Md.Steps(k, Md.Start(code, turns, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.Cfg.end{o} : Md.Cfg}) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == o : Sv.Spirv.Outcome} |
    {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  early.map(
    Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}),
    Lw.Run(f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}),
    o,
    run.eq.host(f, code, i, rs, m, grows, turns, groups, order, hlim),
    Lw.early(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), code, order, turns, grows, Con{i, rs}, k, f, o,
      machine.single.le(), groups.pos(groups), he))

# LAW: Bridge from Md.Steps still running at Long(f, turns) to Sv.Spirv.run returning not_done
def run.goes_on(+f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  +vs: List<&2, U32>, +mb: Mm.Buffers, +b: Nat, +r: Md.Rest,
  hlim: CodeFits(code),
  he: {Md.Steps(Lw.Long(f, turns), Md.Start(code, turns, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  Equal.trans(Sv.Spirv.Outcome,
    Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}),
    Lw.Run(f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}),
    Sv.Spirv.Outcome.not_done{},
    run.eq.host(f, code, i, rs, m, grows, turns, groups, order, hlim),
    Lw.goes_on(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), code, order, turns, grows, Con{i, rs}, f, vs, mb, b, r,
      machine.single.le(), groups.pos(groups), he))

# Section 5: Initial buffer/layout facts on Sv.Spirv.first(code) and Source.bytes unpacking
# -----------------------------------------------------------------------------------------

def U32.word(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def fits30.of.u32(u: U32, hp: {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, U32.word(u))) == U32.word(u) : Word(32n)}) ->
  {N.fits(30n, U32.to_nat(u)) == True{} : Bool}:
  match u hp:
    case U32{+w} hp0:
      +lo = Sd.Word.low(30n, 2n, w)
      +ew : {Word.to_nat(32n, w) == Word.to_nat(30n, lo) : Nat} =
        Equal.trans(Nat, Word.to_nat(32n, w), Word.to_nat(32n, Sd.Word.pad(30n, 2n, lo)), Word.to_nat(30n, lo),
          Equal.cong(Word(32n), Nat, v => Word.to_nat(32n, v), w, Sd.Word.pad(30n, 2n, lo), Equal.sym(Word(32n), Sd.Word.pad(30n, 2n, lo), w, hp0)),
          word.to_nat.pad(30n, 2n, lo))
      %Equal.sym(Nat, Word.to_nat(32n, w), Word.to_nat(30n, lo), ew) : {N.fits(30n, _) == True{} : Bool}
      D.fits.to(30n, lo)

def fits30.of.le(+n: Nat, +m: U32, hp: {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, U32.word(m))) == U32.word(m) : Word(32n)}, +hle: L.Le(n, U32.to_nat(m))) ->
  {N.fits(30n, n) == True{} : Bool}:
  N.fits.le(30n, n, U32.to_nat(m), hle, fits30.of.u32(m, hp))

def tree.get.below(ws: List<&2, U32>, +k: Nat, +j: Nat, +t: Tr.Tree<Word(32n)>,
  +hjk: Li.Le(1n+j, k), +hfit: {N.fits(32n, Nat.add(k, List.length(&2, U32, ws))) == True{} : Bool}) ->
  {Tr.Tree.get(Word(32n), Sv.Spirv.tree(ws, U32.from_nat(k), t), U32.from_nat(j)) == Tr.Tree.get(Word(32n), t, U32.from_nat(j)) : Maybe<&2, Word(32n)>}:
  match ws hfit:
    case Nil{} _:
      {==}
    case Con{U32{+w}, +rest} +hf0:
      +hfk = N.fits.le(32n, k, Nat.add(k, 1n+List.length(&2, U32, rest)),
        Li.le([k, List.length(&2, U32, rest)], [], Li.V{0n}, Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, {==}), hf0)
      +hfj = N.fits.le(32n, j, k, Li.le([j, k], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}], Li.V{0n}, Li.V{1n}, (hjk, {==})), hfk)
      +hne : {U32.is_eq(U32.from_nat(j), U32.from_nat(k)) == False{} : Bool} =
        (%Equal.sym(U32, U32.from_nat(j), Gr.U(j), N.u32.from(j)) : {U32.is_eq(_, U32.from_nat(k)) == False{} : Bool};
         %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_eq(Gr.U(j), _) == False{} : Bool};
         Equal.trans(Bool, U32.is_eq(Gr.U(j), Gr.U(k)), Nat.is_eq(j, k), False{}, Nu.eq(j, k, hfj, hfk), K.lt.ne(j, k, K.le.lt(j, k, hjk))))
      +hf1 : {N.fits(32n, Nat.add(1n+k, List.length(&2, U32, rest))) == True{} : Bool} =
        (%K.add.succ(k, List.length(&2, U32, rest)) : {N.fits(32n, _) == True{} : Bool}; hf0)
      Equal.trans(Maybe<&2, Word(32n)>,
        Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(j)),
        Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), U32.from_nat(j)),
        Tr.Tree.get(Word(32n), t, U32.from_nat(j)),
        tree.get.below(rest, 1n+k, j, Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), K.le.succ(1n+j, k, hjk), hf1),
        Tp.other(Word(32n), U32.from_nat(j), U32.from_nat(k), w, t, hne))

def first.code.go(ws: List<&2, U32>, +k: Nat, +n: Nat, +t: Tr.Tree<Word(32n)>, +m: Mm.Buffers,
  +hat: {Mm.Buffers.at(m, 3) == Some{Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(ws, U32.from_nat(k), t), Tr.Tree.none{}}} : Maybe<&2, Mm.Buffer>},
  +hle: Li.Le(Nat.add(k, List.length(&2, U32, ws)), n),
  +hfn30: {N.fits(30n, n) == True{} : Bool}) ->
  De.Code(ws, m, U32.from_nat(k)):
  match ws hat hle:
    case Nil{} _ _:
      Unit{}
    case Con{U32{+w}, +rest} +hat0 +hle0:
      +hfn = Nu.small(30n, n, {==}, hfn30)
      +hkn : Li.Le(1n+k, n) =
        Li.le([k, List.length(&2, U32, rest), n], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, (hle0, {==}))
      +hfk30 = N.fits.le(30n, k, n, Li.le([k, n], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}], Li.V{0n}, Li.V{1n}, (hkn, {==})), hfn30)
      +hfk = Nu.small(30n, k, {==}, hfk30)
      +hfit_rest : {N.fits(32n, Nat.add(1n+k, List.length(&2, U32, rest))) == True{} : Bool} =
        N.fits.le(32n, Nat.add(1n+k, List.length(&2, U32, rest)), n, (%K.add.succ(k, List.length(&2, U32, rest)) : Li.Le(_, n); hle0), hfn)
      +hget : {Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(k)) == Some{w} : Maybe<&2, Word(32n)>} =
        Equal.trans(Maybe<&2, Word(32n)>,
          Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(k)),
          Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), U32.from_nat(k)),
          Some{w},
          tree.get.below(rest, 1n+k, k, Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), K.le.refl(1n+k), hfit_rest),
          Tp.set(Word(32n), U32.from_nat(k), w, t))
      +hhas : {Me.Has(Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), Tr.Tree.none{}}, U32.from_nat(k)) == True{} : Bool} =
        K.and.i(U32.is_lt(U32.from_nat(k), 1073741824), U32.is_lt(U32.from_nat(k), U32.from_nat(n)),
          (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_lt(_, 1073741824) == True{} : Bool}; Fr.lt.pow30(k, hfk30)),
          (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_lt(_, U32.from_nat(n)) == True{} : Bool};
           %Equal.sym(U32, U32.from_nat(n), Gr.U(n), N.u32.from(n)) : {U32.is_lt(Gr.U(k), _) == True{} : Bool};
           Nu.lt.yes(k, n, hfk, hfn, hkn)))
      +hr0 : F.At(m, 3, U32.from_nat(k), U32{w}) =
        (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 3), Some{Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), Tr.Tree.none{}}}, hat0) :
          {Maybe.bind(&2, Mm.Buffer, U32, _, b => Me.Read.of(b, U32.from_nat(k))) == Some{U32{w}} : Maybe<&2, U32>};
         %Equal.sym(Bool, Me.Has(Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), Tr.Tree.none{}}, U32.from_nat(k)), True{}, hhas) :
          {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(32n), Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(k)), Word.zero(32n))}}, None{}) == Some{U32{w}} : Maybe<&2, U32>};
         %Equal.sym(Maybe<&2, Word(32n)>, Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(k)), Some{w}, hget) :
          {Some{U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))}} == Some{U32{w}} : Maybe<&2, U32>}; {==})
      +einc : {U32.add(U32.from_nat(k), 1) == U32.from_nat(1n+k) : U32} =
        (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(_, 1) == U32.from_nat(1n+k) : U32};
         %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.add(Gr.U(k), 1) == _ : U32};
         Gr.eq([k], [], Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{1}}, Gr.G.n{Li.P{Li.C{1n}, Li.V{0n}}}, {==}))
      (hr0,
       %Equal.sym(U32, U32.add(U32.from_nat(k), 1), U32.from_nat(1n+k), einc) : De.Code(rest, m, _);
       first.code.go(rest, 1n+k, n, Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), m, hat0,
         (%K.add.succ(k, List.length(&2, U32, rest)) : Li.Le(_, n); hle0), hfn30))

# LAW: Sv.Spirv.first(code) holds all words of code in buffer 3 starting at 0
def first.code(+code: List<&2, U32>, hlim: CodeFits(code)) ->
  De.Code(code, Sv.Spirv.first(code), 0):
  (+lim, (elim, h)) = hlim
  +hp : {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, U32.word(lim))) == U32.word(lim) : Word(32n)} =
    (%Equal.sym(U32, lim, 1073725440, elim) : {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, U32.word(_))) == U32.word(_) : Word(32n)}; {==})
  first.code.go(code, 0n, List.length(&2, U32, code), Tr.Tree.none{}, Sv.Spirv.first(code), {==}, K.le.refl(List.length(&2, U32, code)),
    fits30.of.le(List.length(&2, U32, code), lim, hp, h))

# Unpacking Ls.Source.bytes / Lk.Program.code into code + length limit <= 1073725440
# ----------------------------------------------------------------------------------

def code.fit.in.ok(b: Bool, +ws: List<&2, U32>, +code: List<&2, U32>,
  h: {Bool.pick(Maybe<&2, List<&2, U32>>, b, Some{ws}, None{}) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  K.P2({b == True{} : Bool}, {ws == code : List<&2, U32>}):
  match b h:
    case True{} h0:
      ({==}, K.some.inj(List<&2, U32>, ws, code, h0))
    case False{} h0:
      K.none.some(List<&2, U32>, K.P2({False{} == True{} : Bool}, {ws == code : List<&2, U32>}), code, h0)

def bind.code.fit.ok(m: Maybe<&2, List<&2, U32>>, +lim: U32, +code: List<&2, U32>,
  h: {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, m, ws => Lk.Code.fit.in(ws, lim)) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  K.P2({m == Some{code} : Maybe<&2, List<&2, U32>>}, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}):
  match m h:
    case None{} h0:
      K.none.some(List<&2, U32>, K.P2({None{} == Some{code} : Maybe<&2, List<&2, U32>>}, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}), code, h0)
    case Some{+ws} h0:
      +p = code.fit.in.ok(Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)), ws, code, h0)
      +hle = K.p2.fst({Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)) == True{} : Bool}, {ws == code : List<&2, U32>}, p)
      +ew = K.p2.snd({Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)) == True{} : Bool}, {ws == code : List<&2, U32>}, p)
      (Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, zs => Some{zs}, ws, code, ew),
       (%ew : {Nat.is_le(List.length(&2, U32, _), U32.to_nat(lim)) == True{} : Bool}; hle))

def program.code.go.ok(ok: Bool, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +n: U32, +lim: U32, +code: List<&2, U32>,
  h: {Lk.Program.code.go(ok, regs, bs, n, lim) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}:
  match ok h:
    case False{} h0:
      K.none.some(List<&2, U32>, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}, code, h0)
    case True{} h0:
      +b0 = Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(n)), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, n)
      K.p2.snd({b0 == Some{code} : Maybe<&2, List<&2, U32>>}, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool},
        bind.code.fit.ok(b0, lim, code, h0))

def program.code.fits.in(b: Lk.Box, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>,
  elim: {lim == 1073725440 : U32},
  h: {Lk.Program.code.in(b, regs, bs, most, lim) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  CodeFits(code):
  match b h:
    case Lk.Box{} h0:
      +top = Lk.Bodies.top(bs, 8n)
      +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
      (lim, (elim, program.code.go.ok(Nat.is_le(top, U32.to_nat(cap)), regs, bs, U32.from_nat(top), lim, code, h0)))

def program.code.fits.box(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32, +code: List<&2, U32>,
  elim: {Lk.Box.limit(b) == 1073725440 : U32},
  h: {Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  CodeFits(code):
  program.code.fits.in(b, Lk.Box.regs(b), bs, most, Lk.Box.limit(b), code, elim, h)

def code.bytes.box.eq.of(+b: Lk.Box, code: List<&2, U32>) ->
  {Ls.Code.bytes.box(b, code) == Ls.Code.bytes(Lk.Box.words(b), code) : List<&2, Word(8n)>}:
  match code:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def map.bytes.box.ok(m: Maybe<&2, List<&2, U32>>, +b: Lk.Box, +w: List<&2, Word(8n)>,
  h: {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Ls.Code.bytes.box(b, ws), m) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, List<&2, U32>, code => K.P2({m == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>})>:
  match m h:
    case None{} h0:
      K.none.some(List<&2, Word(8n)>, Sigma<&2, &2, List<&2, U32>, code => K.P2({None{} == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>})>, w, h0)
    case Some{+code} h0:
      (code, ({==}, Equal.sym(List<&2, Word(8n)>, Ls.Code.bytes.box(b, code), w, K.some.inj(List<&2, Word(8n)>, Ls.Code.bytes.box(b, code), w, h0))))

def source.bytes.of.pack(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32, +w: List<&2, Word(8n)>,
  elim: {Lk.Box.limit(b) == 1073725440 : U32},
  p: Sigma<&2, &2, List<&2, U32>, code => K.P2({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>})>) ->
  Sigma<&2, &2, List<&2, U32>, code =>
    K.P2({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>},
      K.P2({w == Ls.Code.bytes(Lk.Box.words(b), code) : List<&2, Word(8n)>},
        CodeFits(code)))>:
  (+code, +p1) = p
  +hc = K.p2.fst({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>}, p1)
  +ew0 = K.p2.snd({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>}, p1)
  +ew = Equal.trans(List<&2, Word(8n)>, w, Ls.Code.bytes.box(b, code), Ls.Code.bytes(Lk.Box.words(b), code), ew0, code.bytes.box.eq.of(b, code))
  (code, (hc, (ew, program.code.fits.box(b, bs, most, code, elim, hc))))

def bodies.bytes.of.box(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32, +w: List<&2, Word(8n)>,
  elim: {Lk.Box.limit(b) == 1073725440 : U32},
  h: {Ls.Bodies.bytes.of(b, bs, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, List<&2, U32>, code =>
    K.P2({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>},
      K.P2({w == Ls.Code.bytes(Lk.Box.words(b), code) : List<&2, Word(8n)>},
        CodeFits(code)))>:
  source.bytes.of.pack(b, bs, most, w, elim, map.bytes.box.ok(Lk.Program.code.box(b, bs, most), b, w, h))

# LAW: Unpack Ls.Source.bytes(c, most) == Some{w} into code, Code.bytes equation, and size bound
def source.bytes.of(+c: Rp.Source, +most: U32, +w: List<&2, Word(8n)>,
  h: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, List<&2, U32>, code =>
    K.P2({Lk.Program.code(Ls.Source.bodies(c), most) == Some{code} : Maybe<&2, List<&2, U32>>},
      K.P2({w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>},
        CodeFits(code)))>:
  bodies.bytes.of.box(Lk.Box{}, Ls.Source.bodies(c), most, w, {==}, h)
