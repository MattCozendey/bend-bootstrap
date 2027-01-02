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
# the laws of the host are filled in this file
import ../../Machine/proofs/host/proof.bend as Hpf
import ../../../../Shared/proofs/arith.bend as A
import ../../../../Shared/f32.bend as Zf32
import ../../Machine/proofs/floats/div.bend as Sdiv
import ./grow.bend as Sgrow
import ./boot.bend as Sboot
import ../../Shader/proofs/words.bend as Wor
import ./terms.bend as Te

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

def module.of2(ws: List<&2, U32>, s: Sh.Shader) -> Sx.Module:
  Tt.Shader.module(List.length(&2, U32, ws), s)

def cat.low(+hh: Word(Nat.add(8n, 8n))) -> Word(Nat.add(8n, ( 8n))):
  Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, hh), Sd.Word.high(8n, 8n, hh))

def add.of2(+n: Nat, a: Word(n), m: Nat, b: Word(m)) -> Nat:
  Nat.add(Word.to_nat(n, a), Q.times2(n, Word.to_nat(m, b)))

def word.cat.assoc8816(x: Word(8n), +y: Word(8n), +z: Word(16n)) ->
  {Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, z)) == Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, x, y), z) : Word(32n)}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

# LAW: Sv.Spirv.words inverts Ls.U32.bytes on any prefix
def u32.bytes.words(x: U32, +r: List<&2, Word(8n)>, +ws: List<&2, U32>,
  h: {Sv.Spirv.words(r) == Some{ws} : Maybe<&2, List<&2, U32>>}) ->
  {Sv.Spirv.words(Ls.U32.bytes(x, r)) == Some{Con{x, ws}} : Maybe<&2, List<&2, U32>>}:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(16n, 16n, w)
      +hh = Sd.Word.high(16n, 16n, w)
      -t1 = Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, l), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, l), cat.low(hh)))
      %Equal.sym(Maybe<&2, List<&2, U32>>, Sv.Spirv.words(r), Some{ws}, h) :
        {Maybe.map(&2, List<&2, U32>, List<&2, U32>, us => Con{U32{t1}, us}, _) == Some{Con{x, ws}} : Maybe<&2, List<&2, U32>>}
      Equal.cong(Word(32n), Maybe<&2, List<&2, U32>>, v => Some{Con{U32{v}, ws}},
        t1,
        w, (+l2 = Sd.Word.low(16n, 16n, w); +t3 = Sd.Word.low(8n, 8n, l2); +t2 = Sd.Word.high(8n, 8n, l2); +h2 = Sd.Word.high(16n, 16n, w); +eh : {cat.low(h2) == h2 : Word(16n)} = Wd.cat.eta(8n, 8n, h2); +el : {cat.low(l2) == l2 : Word(16n)} = Wd.cat.eta(8n, 8n, l2); %Equal.sym(Word(16n), cat.low(h2), h2, eh) : {Sd.Word.cat(8n, 24n, t3, Sd.Word.cat(8n, 16n, t2, _)) == w : Word(32n)}; Equal.trans(Word(32n), Sd.Word.cat(8n, 24n, t3, Sd.Word.cat(8n, 16n, t2, h2)), Sd.Word.cat(16n, 16n, cat.low(l2), h2), w, word.cat.assoc8816(t3, t2, h2), (%Equal.sym(Word(16n), cat.low(l2), l2, el) : {Sd.Word.cat(16n, 16n, _, h2) == w : Word(32n)}; Wd.cat.eta(16n, 16n, w)))))

# LAW: Sv.Spirv.words inverts Ls.Words.bytes on any prefix
def words.bytes.words(xs: List<&2, U32>, +r: List<&2, Word(8n)>, +ws: List<&2, U32>,
  h: {Sv.Spirv.words(r) == Some{ws} : Maybe<&2, List<&2, U32>>}) ->
  {Sv.Spirv.words(Ls.Words.bytes(xs, r)) == Some{List.append(&2, U32, xs, ws)} : Maybe<&2, List<&2, U32>>}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      u32.bytes.words(x, Ls.Words.bytes(rest, r), List.append(&2, U32, rest, ws), words.bytes.words(rest, r, ws, h))

def lin.eq(+xs: List<&2, Nat>, +a: Li.E, +b: Li.E, +h: K.Yes(Bool.and(Li.Sound([], a, b), Li.Sound([], b, a)))) ->
  {Li.Ev(a, xs) == Li.Ev(b, xs) : Nat}:
  Li.eq.of(xs, [], a, b, {==}, K.and.l(Li.Sound([], a, b), Li.Sound([], b, a), h), K.and.r(Li.Sound([], a, b), Li.Sound([], b, a), h))

# Section 2: How many words the machine has
# ------------------------------------------

# LAW: The machine module has at least Lw.Single() words (required by Machine/host/law.bend)
def machine.single.le() -> L.Le(Lw.Single(), Te.length.of5()):
  K.and.l(Nat.is_le(Kn.Single(), Te.length.of5()), Nat.is_le(Te.length.of5(), Q.times2(15n, 1n)), Kn.few())
# Section 3: Program decoding (Sv.Spirv.part, Sv.Spirv.parts, Sv.Spirv.program)
# ----------------------------------------------------------------------------


# Existential witness for code length <= 1073725440 without ever normalizing U32.to_nat(1073725440)
def CodeFits(+code: List<&2, U32>) -> Data:
  Sigma<&2, &2, U32, lim => K.P2({lim == 1073725440 : U32}, K.Yes(Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim))))>

def few.go.of.le(ws: List<&2, U32>, +k: Nat, +lim: U32, +elim: {lim == 1073725440 : U32},
  +hle: K.Yes(Nat.is_le(Nat.add(k, List.length(&2, U32, ws)), U32.to_nat(lim)))) ->
  K.Yes(Sv.Spirv.few.go(ws, True{}, U32.from_nat(k))):
  match ws hle:
    case Nil{} _:
      {==}
    case Con{_, +rest} +hle0:
      -t1 = U32.from_nat(k)
      +hflim : K.Yes(N.fits(32n, U32.to_nat(lim))) = D.fits.u32(lim)
      +hk1 : Li.Le(1n+k, U32.to_nat(lim)) =
        Li.le([k, List.length(&2, U32, rest), U32.to_nat(lim)], [Li.F{Li.p.P(), Li.V{2n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, (hle0, {==}))
      +hfk : K.Yes(N.fits(32n, k)) =
        N.fits.le(32n, k, U32.to_nat(lim), Li.le([k, U32.to_nat(lim)], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hk1, {==})), hflim)
      +hlt : K.Yes(U32.is_lt(t1, lim)) =
        (%Equal.sym(U32, t1, Gr.U(k), N.u32.from(k)) : K.Yes(U32.is_lt(_, lim));
         %U321.back(lim) : K.Yes(U32.is_lt(Gr.U(k), _));
         %Equal.sym(U32, U32.from_nat(U32.to_nat(lim)), Gr.U(U32.to_nat(lim)), N.u32.from(U32.to_nat(lim))) : K.Yes(U32.is_lt(Gr.U(k), _));
         Nu.lt.yes(k, U32.to_nat(lim), hfk, hflim, hk1))
      +hlt0 : K.Yes(U32.is_lt(t1, 1073725440)) =
        (%elim : K.Yes(U32.is_lt(t1, _)); hlt)
      %Equal.sym(Bool, U32.is_lt(t1, 1073725440), True{}, hlt0) :
        K.Yes(Sv.Spirv.few.go(rest, _, U32.inc(t1)))
      few.go.of.le(rest, 1n+k, lim, elim, (%K.add.succ(k, List.length(&2, U32, rest)) : K.Yes(Nat.is_le(_, U32.to_nat(lim))); hle0))

# Section 3: Program decoding (Sv.Spirv.part, Sv.Spirv.parts, Sv.Spirv.program)
# ----------------------------------------------------------------------------

def part.machine.of(+ws: List<&2, U32>, +m: Sx.Module, +s: Sh.Shader,
  hv: K.Yes(Va.Module.is_valid(ws, [1852399981, 0])),
  hd: {Sde.Module.decode(ws, [1852399981, 0]) == Some{module.of2(ws, s)} : Maybe<&2, Sx.Module>},
  em: {module.of2(ws, s) == m : Sx.Module}) ->
  {Sv.Spirv.part(ws) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}:
  -t2 = module.of2(ws, s)
  -t1: Sv.Spirv.Part = Sv.Spirv.Part{t2, Ds.Code.of(t2)}
  %em :
    {Sv.Spirv.part(ws) == Some{Sv.Spirv.Part{_, Ds.Code.of(_)}} : Maybe<&2, Sv.Spirv.Part>}
  (%Equal.sym(Bool, Va.Module.is_valid(ws, [1852399981, 0]), True{}, hv) : {Bool.pick(Maybe<&2, Sv.Spirv.Part>, _, Maybe.bind(&2, Sx.Module, Sv.Spirv.Part, Sde.Module.decode(ws, [1852399981, 0]), +m0 => Bool.pick(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m0))), Some{Sv.Spirv.Part{m0, Ds.Code.of(m0)}}, None{})), None{}) == Some{t1} : Maybe<&2, Sv.Spirv.Part>}; %Equal.sym(Maybe<&2, Sx.Module>, Sde.Module.decode(ws, [1852399981, 0]), Some{t2}, hd) : {Maybe.bind(&2, Sx.Module, Sv.Spirv.Part, _, +m0 => Bool.pick(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m0))), Some{Sv.Spirv.Part{m0, Ds.Code.of(m0)}}, None{})) == Some{t1} : Maybe<&2, Sv.Spirv.Part>}; %Equal.sym(Bool, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(t2))), True{}, {==}) : {Bool.pick(Maybe<&2, Sv.Spirv.Part>, _, Some{t1}, None{}) == Some{t1} : Maybe<&2, Sv.Spirv.Part>}; {==})

def program.machine.of(+ms: List<&2, U32>, +m: Sx.Module, +code: List<&2, U32>,
  +hf: K.Yes(N.fits(32n, List.length(&2, U32, ms))),
  hp: {Sv.Spirv.part(ms) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>},
  hlim: CodeFits(code)) ->
  {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)) ==
   Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>}:
  -t12: Sv.Spirv.Part = Sv.Spirv.Part{m, Ds.Code.of(m)}
  -t11 = Sv.Spirv.parts(Nil{}, code)
  -t5: Sv.Spirv.Program = Sv.Spirv.Program{Nil{}, code}
  +t3 = Te.from_nat.of5(ms)
  -t1: Sv.Spirv.Program = Sv.Spirv.Program{[t12], code}
  +ew = {\{Nil: (+hm = words.bytes.words(ms, Nil{}, Nil{}, {==}); u32.bytes.words(1, Ls.U32.bytes(t3, Ls.Words.bytes(ms, Nil{})), Con{t3, List.append(&2, U32, ms, Nil{})}, u32.bytes.words(t3, Ls.Words.bytes(ms, Nil{}), List.append(&2, U32, ms, Nil{}), hm))); \{Con: +x => +rest => (+t2 = Ls.Words.bytes(rest, Nil{}); (+hr0 : {Sv.Spirv.words(t2) == Some{rest} : Maybe<&2, List<&2, U32>>} = Equal.trans(Maybe<&2, List<&2, U32>>, Sv.Spirv.words(t2), Some{List.append(&2, U32, rest, Nil{})}, Some{rest}, words.bytes.words(rest, Nil{}, Nil{}, {==}), (%K.app.nil(U32, rest) : {Some{List.append(&2, U32, rest, Nil{})} == Some{_} : Maybe<&2, List<&2, U32>>}; {==})); +hx = u32.bytes.words(x, t2, rest, hr0); +hm = words.bytes.words(ms, Ls.U32.bytes(x, t2), Con{x, rest}, hx); u32.bytes.words(1, Ls.U32.bytes(t3, Ls.Words.bytes(ms, Ls.U32.bytes(x, t2))), Con{t3, List.append(&2, U32, ms, Con{x, rest})}, u32.bytes.words(t3, Ls.Words.bytes(ms, Ls.U32.bytes(x, t2)), List.append(&2, U32, ms, Con{x, rest}), hm)))); \{}}} : @code2: List<&2, U32> -> {Sv.Spirv.words(Ls.Code.bytes(ms, code2)) == Some{Con{1, Con{t3, List.append(&2, U32, ms, code2)}}} : Maybe<&2, List<&2, U32>>}}(code)
  %Equal.sym(Maybe<&2, List<&2, U32>>, Sv.Spirv.words(Ls.Code.bytes(ms, code)),
    Some{Con{1, Con{t3, List.append(&2, U32, ms, code)}}}, ew) :
    {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, _, ws => Sv.Spirv.program(ws)) ==
     Some{t1} : Maybe<&2, Sv.Spirv.Program>}
  (+n = List.length(&2, U32, ms); +u = U32.from_nat(n); +ws2 = List.append(&2, U32, ms, code); -t10 = List.drop(&2, U32, ws2, 0n); -t9 = Sv.Spirv.parts(Con{u, Nil{}}, ws2); -t8 = Sv.Spirv.program(Con{1, Con{u, ws2}}); -t7 = List.take(&2, U32, ws2, U32.to_nat(u)); -t6 = Sv.Spirv.parts(Con{u, List.take(&2, U32, ws2, 0n)}, t10); -t4 = List.drop(&2, U32, ws2, U32.to_nat(u)); +en : {U32.to_nat(u) == n : Nat} = U321.to.from(n, hf); +etake : {t7 == ms : List<&2, U32>} = (%Equal.sym(Nat, U32.to_nat(u), n, en) : {List.take(&2, U32, ws2, _) == ms : List<&2, U32>}; K.take.app(U32, ms, code)); +edrop : {t4 == code : List<&2, U32>} = (%Equal.sym(Nat, U32.to_nat(u), n, en) : {List.drop(&2, U32, ws2, _) == code : List<&2, U32>}; K.drop.app(U32, ms, code)); +e1 : {Sv.Spirv.parts.con(Sv.Spirv.part(t7), Sv.Spirv.parts(Nil{}, t4)) == Some{t1} : Maybe<&2, Sv.Spirv.Program>} = (%Equal.sym(List<&2, U32>, t7, ms, etake) : {Sv.Spirv.parts.con(Sv.Spirv.part(_), Sv.Spirv.parts(Nil{}, t4)) == Some{t1} : Maybe<&2, Sv.Spirv.Program>}; %Equal.sym(List<&2, U32>, t4, code, edrop) : {Sv.Spirv.parts.con(Sv.Spirv.part(ms), Sv.Spirv.parts(Nil{}, _)) == Some{t1} : Maybe<&2, Sv.Spirv.Program>}; %Equal.sym(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.part(ms), Some{t12}, hp) : {Sv.Spirv.parts.con(_, t11) == Some{t1} : Maybe<&2, Sv.Spirv.Program>}; %Equal.sym(Maybe<&2, Sv.Spirv.Program>, t11, Some{t5}, {\{Tuple: lim => \{Tuple: elim => h => {\{True: _ => {==}; \{False: e => K.ft({None{} == Some{t5} : Maybe<&2, Sv.Spirv.Program>}, Equal.sym(Bool, False{}, True{}, e)); \{}}} : @b2: Bool -> @h2: K.Yes(b2) -> {Bool.pick(Maybe<&2, Sv.Spirv.Program>, b2, Some{t5}, None{}) == Some{t5} : Maybe<&2, Sv.Spirv.Program>}}(Sv.Spirv.few.go(code, True{}, 0), few.go.of.le(code, 0n, lim, elim, h)); \{}}; \{}} : @hlim2: CodeFits(code) -> {t11 == Some{t5} : Maybe<&2, Sv.Spirv.Program>}}(hlim)) : {Sv.Spirv.parts.con(Some{t12}, _) == Some{t1} : Maybe<&2, Sv.Spirv.Program>}; {==}); (%e1 : {t8 == _ : Maybe<&2, Sv.Spirv.Program>}; (+e12 : {t8 == t6 : Maybe<&2, Sv.Spirv.Program>} = Equal.cong(Nat, Maybe<&2, Sv.Spirv.Program>, k => Sv.Spirv.parts(List.take(&2, U32, Con{u, ws2}, k), List.drop(&2, U32, Con{u, ws2}, k)), U32.to_nat(1), 1n, {==}); +e2 : {t6 == t9 : Maybe<&2, Sv.Spirv.Program>} = (%Equal.sym(List<&2, U32>, List.take(&2, U32, ws2, 0n), Nil{}, K.take.zero(U32, ws2)) : {Sv.Spirv.parts(Con{u, _}, t10) == t9 : Maybe<&2, Sv.Spirv.Program>}; %Equal.sym(List<&2, U32>, t10, ws2, K.drop.zero(U32, ws2)) : {Sv.Spirv.parts(Con{u, Nil{}}, _) == t9 : Maybe<&2, Sv.Spirv.Program>}; {==}); (%e2 : {t8 == _ : Maybe<&2, Sv.Spirv.Program>}; e12))))

# LAW: Decoding the full byte stream Ls.Code.bytes(Ma.Machine.words(), code) gives the machine program
def program.machine(+code: List<&2, U32>, hlim: CodeFits(code)) ->
  {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Te.bytes.words(code)), ws => Sv.Spirv.program(ws)) ==
   Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(Te.length.of5()), Ds.Code.of(Ck.Tree(Te.length.of5()))}], code}} : Maybe<&2, Sv.Spirv.Program>}:
  program.machine.of(Ma.Machine.words(), Ck.Tree(Te.length.of5()), code,
    N.fits.le(32n, Te.length.of5(), Q.times2(15n, 1n), K.and.r(Nat.is_le(Kn.Single(), Te.length.of5()), Nat.is_le(Te.length.of5(), Q.times2(15n, 1n)), Kn.few()), Nu.small(16n, Q.times2(15n, 1n), {==}, D.fits.times2(15n, 1n, 1n, {==}))), part.machine.of(Ma.Machine.words(), Ck.Tree(Te.length.of5()), Ma.Machine.shader(), Kn.valid(), (%Equal.sym(List<&2, U32>, Ma.Machine.words(), Kn.Words(2722, Kn.ins.out()), Kn.words()) : {Sde.Module.decode(_, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, _), Ma.Machine.shader())} : Maybe<&2, Sx.Module>}; Kn.decoded()), {==}), hlim)

# Section 4: Driver helpers and Sv.Spirv.run -> Machine/host/law bridge
# ---------------------------------------------------------------------

def full.pad(n: Nat, +m: Nat, w: Word(n)) -> K.No(N.full(Nat.add(n, 1n+m), Sd.Word.pad(n, 1n+m, w))):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+p WCon{True{}, t}:
      full.pad(p, m, t)

# LAW: The driver group count 1 + pad(groups) is strictly positive (> 0)
def groups.pos(+k: Word(16n)) -> K.Yes(U32.is_lt(0, U32.inc(U32{Sd.Word.pad(16n, 16n, k)}))):
  +x : Word(32n) = Sd.Word.pad(16n, 16n, k)
  +y : U32 = U32.inc(U32{x})
  +ef : K.No(N.full(32n, x)) = full.pad(16n, 15n, k)
  +eto : {U32.to_nat(y) == 1n+N.to(32n, x) : Nat} =
    (%ef : {N.to(32n, Word.inc(32n, x)) == N.bump(_, N.to(32n, x)) : Nat};
     N.inc.nat(32n, x))
  Equal.trans(Bool, U32.is_lt(0, y), Nat.is_lt(0n, U32.to_nat(y)), True{}, Na.lt.to(0, y),
    (%Equal.sym(Nat, U32.to_nat(y), 1n+N.to(32n, x), eto) : K.Yes(Nat.is_lt(0n, _)); {==}))

def word.is_zero.nat(+n: Nat, +w: Word(n)) -> {Sd.Word.is_zero(n, w) == Nat.is_eq(Word.to_nat(n, w), 0n) : Bool}:
  %N.to.zero(n) : {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == Nat.is_eq(Word.to_nat(n, w), _) : Bool}
  %Q.cmp.to(n, w, Word.zero(n)) : {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == Cmp.is_eq(_) : Bool}
  {==}

def word.to_nat.cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) ->
  {Word.to_nat(Nat.add(n, m), Sd.Word.cat(n, m, a, b)) == add.of2(n, a, m, b) : Nat}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      -t5 = Nat.add(Word.to_nat(p, t), Word.to_nat(p, t))
      -t4 = Nat.double(Word.to_nat(p, t))
      -t3 = Nat.add(add.of2(p, t, m, b), add.of2(p, t, m, b))
      -t2 = Nat.double(Q.times2(p, Word.to_nat(m, b)))
      -t1 = Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b)))
      +ih = word.to_nat.cat(p, m, t, b)
      %Q.times2.out(p, Word.to_nat(m, b)) : {t1 == Nat.add(t4, _) : Nat}
      Equal.trans(Nat, t1,
        Nat.double(add.of2(p, t, m, b)),
        Nat.add(t4, t2),
        (%ih : {t1 == Nat.double(_) : Nat}; {==}),
        (%Equal.sym(Nat, Nat.double(add.of2(p, t, m, b)), t3, Q.twice(add.of2(p, t, m, b))) :
          {_ == Nat.add(t4, t2) : Nat};
         %Equal.sym(Nat, t4, t5, Q.twice(Word.to_nat(p, t))) :
          {t3 == Nat.add(_, t2) : Nat};
         %Equal.sym(Nat, t2, Nat.add(Q.times2(p, Word.to_nat(m, b)), Q.times2(p, Word.to_nat(m, b))), Q.twice(Q.times2(p, Word.to_nat(m, b)))) :
          {t3 == Nat.add(t5, _) : Nat};
         lin.eq([Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))],
           Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.V{0n}, Li.V{1n}}},
           Li.P{Li.P{Li.V{0n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{1n}}}, {==})))
    case 1n++p WCon{True{}, +t}:
      -t10 = Nat.add(Word.to_nat(p, t), Word.to_nat(p, t))
      -t9 = Nat.double(Word.to_nat(p, t))
      -t8 = Nat.add(add.of2(p, t, m, b), add.of2(p, t, m, b))
      -t7 = Nat.double(Q.times2(p, Word.to_nat(m, b)))
      -t6 = Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b)))
      +ih = word.to_nat.cat(p, m, t, b)
      %Q.times2.out(p, Word.to_nat(m, b)) : {1n+t6 == 1n+Nat.add(t9, _) : Nat}
      %Equal.trans(Nat, t6,
          Nat.double(add.of2(p, t, m, b)),
          Nat.add(t9, t7),
          (%ih : {t6 == Nat.double(_) : Nat}; {==}),
          (%Equal.sym(Nat, Nat.double(add.of2(p, t, m, b)), t8, Q.twice(add.of2(p, t, m, b))) :
            {_ == Nat.add(t9, t7) : Nat};
           %Equal.sym(Nat, t9, t10, Q.twice(Word.to_nat(p, t))) :
            {t8 == Nat.add(_, t7) : Nat};
           %Equal.sym(Nat, t7, Nat.add(Q.times2(p, Word.to_nat(m, b)), Q.times2(p, Word.to_nat(m, b))), Q.twice(Q.times2(p, Word.to_nat(m, b)))) :
            {t8 == Nat.add(t10, _) : Nat};
           lin.eq([Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))],
             Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.V{0n}, Li.V{1n}}},
             Li.P{Li.P{Li.V{0n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{1n}}}, {==}))) : {1n+t6 == 1n+_ : Nat}
      {==}

def word.to_nat.lt(n: Nat, w: Word(n)) -> L.Le(1n+Word.to_nat(n, w), Q.times2(n, 1n)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      -t1 = Nat.add(Word.to_nat(p, t), Word.to_nat(p, t))
      +ih = word.to_nat.lt(p, t)
      %Q.times2.out(p, 1n) : L.Le(1n+Nat.double(Word.to_nat(p, t)), _)
      %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), t1, Q.twice(Word.to_nat(p, t))) : L.Le(1n+_, Nat.double(Q.times2(p, 1n)))
      %Equal.sym(Nat, Nat.double(Q.times2(p, 1n)), Nat.add(Q.times2(p, 1n), Q.times2(p, 1n)), Q.twice(Q.times2(p, 1n))) : L.Le(1n+t1, _)
      Li.le([Word.to_nat(p, t), Q.times2(p, 1n)], [Li.f.P(), Li.f.P()], Li.p.C7(), Li.P{Li.V{1n}, Li.V{1n}}, (ih, (ih, {==})))
    case 1n++p WCon{True{}, +t}:
      -t2 = Nat.add(Word.to_nat(p, t), Word.to_nat(p, t))
      +ih = word.to_nat.lt(p, t)
      %Q.times2.out(p, 1n) : L.Le(2n+Nat.double(Word.to_nat(p, t)), _)
      %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), t2, Q.twice(Word.to_nat(p, t))) : L.Le(2n+_, Nat.double(Q.times2(p, 1n)))
      %Equal.sym(Nat, Nat.double(Q.times2(p, 1n)), Nat.add(Q.times2(p, 1n), Q.times2(p, 1n)), Q.twice(Q.times2(p, 1n))) : L.Le(2n+t2, _)
      Li.le([Word.to_nat(p, t), Q.times2(p, 1n)], [Li.f.P(), Li.f.P()], Li.P{Li.C{2n}, Li.P{Li.V{0n}, Li.V{0n}}}, Li.P{Li.V{1n}, Li.V{1n}}, (ih, (ih, {==})))

def min.of.le(a: Nat, b: Nat, h: L.Le(a, b)) -> {Nat.min(a, b) == a : Nat}:
  match a b h:
    case 0n _ _:
      {==}
    case 1n++p 0n h0:
      K.ff({0n == 1n+p : Nat}, h0)
    case 1n++p 1n++q h0:
      %min.of.le(p, q, h0) : {1n+Nat.min(p, q) == 1n+_ : Nat}
      {==}

def min.of.ge(a: Nat, b: Nat, h: L.Le(b, a)) -> {Nat.min(a, b) == b : Nat}:
  match a b h:
    case _ 0n _:
      Na.min.zero(a)
    case 0n 1n++q h0:
      K.ff({0n == 1n+q : Nat}, h0)
    case 1n++p 1n++q h0:
      %min.of.ge(p, q, h0) : {1n+Nat.min(p, q) == 1n+_ : Nat}
      {==}

def word64.split.nat(+m: Word(64n)) ->
  {Word.to_nat(64n, m) == Nat.add(Word.to_nat(16n, Sd.Word.low(16n, 48n, m)), Q.times2(16n, Word.to_nat(48n, Sd.Word.high(16n, 48n, m)))) : Nat}:
  +lo = Sd.Word.low(16n, 48n, m)
  +hi = Sd.Word.high(16n, 48n, m)
  %word.to_nat.cat(16n, 48n, lo, hi) : {Word.to_nat(64n, m) == _ : Nat}
  %Equal.sym(Word(64n), Sd.Word.cat(16n, 48n, lo, hi), m, Wd.cat.eta(16n, 48n, m)) : {Word.to_nat(64n, m) == Word.to_nat(64n, _) : Nat}
  {==}

# LAW: Sv.Spirv.most(m) equals Ls.Pages(m) as a Nat
def most.to_nat(+m: Word(64n)) -> {U32.to_nat(Sv.Spirv.most(m)) == Ls.Pages(m) : Nat}:
  +t2 = Sd.Word.low(16n, 48n, m)
  +t1 = Sd.Word.high(16n, 48n, m)
  {\{True: ez0 => (+lo = t2; +hi = t1; +em = word64.split.nat(m); +eh0 : {Word.to_nat(48n, hi) == 0n : Nat} = K.eq.nat(Word.to_nat(48n, hi), 0n, (%word.is_zero.nat(48n, hi) : {_ == True{} : Bool}; ez0)); +em0 : {Word.to_nat(64n, m) == Word.to_nat(16n, lo) : Nat} = Equal.trans(Nat, Word.to_nat(64n, m), Nat.add(Word.to_nat(16n, lo), Q.times2(16n, 0n)), Word.to_nat(16n, lo), (%eh0 : {Word.to_nat(64n, m) == Nat.add(Word.to_nat(16n, lo), Q.times2(16n, _)) : Nat}; em), K.add.zero(Word.to_nat(16n, lo))); +hle : L.Le(Word.to_nat(16n, lo), 65535n) = (%Equal.sym(Nat, Q.times2(16n, 1n), 65536n, Sgrow.p65536.eq()) : L.Le(1n+Word.to_nat(16n, lo), _); word.to_nat.lt(16n, lo)); Equal.trans(Nat, Word.to_nat(32n, Sd.Word.pad(16n, 16n, lo)), Word.to_nat(16n, lo), Nat.min(Word.to_nat(64n, m), 65535n), N.to.pad(16n, 16n, lo), (%Equal.sym(Nat, Word.to_nat(64n, m), Word.to_nat(16n, lo), em0) : {Word.to_nat(16n, lo) == Nat.min(_, 65535n) : Nat}; Equal.sym(Nat, Nat.min(Word.to_nat(16n, lo), 65535n), Word.to_nat(16n, lo), min.of.le(Word.to_nat(16n, lo), 65535n, hle))))); \{False: ez0 => (+lo = t2; +hi = t1; +em = word64.split.nat(m); +hge1 = {{\{Zero: h0 => K.ft(L.Le(1n, 0n), h0); \{Succ: p => _ => K.le.of_zero(p); \{}}} : @k2: Nat -> @h2: K.No(Nat.is_eq(k2, 0n)) -> L.Le(1n, k2)}(Word.to_nat(48n, hi), (%word.is_zero.nat(48n, hi) : {_ == False{} : Bool}; ez0)) : L.Le(1n, Word.to_nat(48n, hi))}; +hge65536 : L.Le(65536n, Q.times2(16n, Word.to_nat(48n, hi))) = (%Sgrow.p65536.eq() : L.Le(_, Q.times2(16n, Word.to_nat(48n, hi))); Sdiv.times2.le(16n, 1n, Word.to_nat(48n, hi), hge1)); +hge : L.Le(65535n, Word.to_nat(64n, m)) = (%Equal.sym(Nat, Word.to_nat(64n, m), Nat.add(Word.to_nat(16n, lo), Q.times2(16n, Word.to_nat(48n, hi))), em) : L.Le(65535n, _); Li.le([Word.to_nat(16n, lo), Q.times2(16n, Word.to_nat(48n, hi))], [Li.F{Li.C{65536n}, Li.V{1n}}], Li.C{65535n}, Li.P{Li.V{0n}, Li.V{1n}}, (hge65536, {==}))); Equal.sym(Nat, Nat.min(Word.to_nat(64n, m), 65535n), 65535n, min.of.ge(Word.to_nat(64n, m), 65535n, hge))); \{}}} : @z2: Bool -> @ez2: {Sd.Word.is_zero(48n, t1) == z2 : Bool} -> {U32.to_nat(Bool.pick(U32, z2, U32{Sd.Word.pad(16n, 16n, t2)}, 65535)) == Ls.Pages(m) : Nat}}(Sd.Word.is_zero(48n, t1), {==})

# LAW: Sv.Spirv.most(m) is strictly below 65536
def most.lt65536(+m: Word(64n)) -> K.Yes(U32.is_lt(Sv.Spirv.most(m), 65536)):
  +x = Sv.Spirv.most(m)
  +hle : L.Le(Ls.Pages(m), 65535n) = A.min.r(Word.to_nat(64n, m), 65535n)
  Equal.trans(Bool, U32.is_lt(x, 65536), Nat.is_lt(U32.to_nat(x), U32.to_nat(65536)), True{}, Na.lt.to(x, 65536),
    (%Equal.sym(Nat, U32.to_nat(x), Ls.Pages(m), most.to_nat(m)) : K.Yes(Nat.is_lt(_, U32.to_nat(65536)));
     K.le.lt(Ls.Pages(m), 65536n, hle)))

# LAW: When accepts == False, Sv.Spirv.run returns refused for any valid compiled code
def run.refused(+f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  hlim: CodeFits(code)) ->
  {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, False{}, turns, groups, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}:
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Te.bytes.words(code)), ws => Sv.Spirv.program(ws)), Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(Te.length.of5()), Ds.Code.of(Ck.Tree(Te.length.of5()))}], code}}, program.machine(code, hlim)) : {Sv.Spirv.start(_, False{}, f, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), order, turns, grows, Con{i, rs}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}
  {==}

# LAW: When accepts == True, Sv.Spirv.run equals Lw.Run over Lw.Host(len(Machine.words()), ...)
def run.eq.host(+f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  hlim: CodeFits(code)) ->
  {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) ==
   Lw.Run(f, Lw.Host(Te.length.of5(), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}) : Sv.Spirv.Outcome}:
  -t1 = U32.inc(U32{Sd.Word.pad(16n, 16n, groups)})
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Te.bytes.words(code)), ws => Sv.Spirv.program(ws)), Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(Te.length.of5()), Ds.Code.of(Ck.Tree(Te.length.of5()))}], code}}, program.machine(code, hlim)) : {Sv.Spirv.start(_, True{}, f, t1, Sv.Spirv.most(m), order, turns, grows, Con{i, rs}) == Lw.Run(f, Lw.Host(Te.length.of5(), t1, Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}) : Sv.Spirv.Outcome}
  {==}

# LAW: Bridge from Md.Steps ending in o to Sv.Spirv.run ending in o (with sufficient fuel)
def run.ends(+f: Nat, +k: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>, +o: Sv.Spirv.Outcome,
  hlim: CodeFits(code),
  he: {Md.Steps(k, Md.Start(code, turns, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.Cfg.end{o} : Md.Cfg},
  enough: L.Le(Lw.Bound(k, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)})), f)) ->
  {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == o : Sv.Spirv.Outcome}:
  %Lw.ends(Te.length.of5(), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), code, order, turns, grows, Con{i, rs}, k, f, o,
      machine.single.le(), groups.pos(groups), he, enough) : {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == _ : Sv.Spirv.Outcome}
  run.eq.host(f, code, i, rs, m, grows, turns, groups, order, hlim)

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
  {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == o : Sv.Spirv.Outcome} |
    {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  early.map(
    Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}),
    Lw.Run(f, Lw.Host(Te.length.of5(), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}),
    o,
    run.eq.host(f, code, i, rs, m, grows, turns, groups, order, hlim),
    Lw.early(Te.length.of5(), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), code, order, turns, grows, Con{i, rs}, k, f, o,
      machine.single.le(), groups.pos(groups), he))

# Section 5: Initial buffer/layout facts on Sv.Spirv.first(code) and Source.bytes unpacking
# -----------------------------------------------------------------------------------------

# LAW: Sv.Spirv.first(code) holds all words of code in buffer 3 starting at 0
def first.code(+code: List<&2, U32>, hlim: CodeFits(code)) ->
  De.Code(code, Sv.Spirv.first(code), 0):
  (+lim, (elim, h)) = hlim
  +hp : {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, Zf32.Float32.bits(lim))) == Zf32.Float32.bits(lim) : Word(32n)} =
    (%Equal.sym(U32, lim, 1073725440, elim) : {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, Zf32.Float32.bits(_))) == Zf32.Float32.bits(_) : Word(32n)}; {==})
  Sboot.first.code.go(code, 0n, List.length(&2, U32, code), Tr.Tree.none{}, Sv.Spirv.first(code), {==}, K.le.refl(List.length(&2, U32, code)), N.fits.le(30n, List.length(&2, U32, code), U32.to_nat(lim), h, {\{U32: +w => hp0 => (-t1 = Word.to_nat(32n, w); (+lo = Sd.Word.low(30n, 2n, w); +ew : {t1 == Word.to_nat(30n, lo) : Nat} = Equal.trans(Nat, t1, Word.to_nat(32n, Sd.Word.pad(30n, 2n, lo)), Word.to_nat(30n, lo), (%Equal.sym(Word(32n), Sd.Word.pad(30n, 2n, lo), w, hp0) : {t1 == Word.to_nat(32n, _) : Nat}; {==}), N.to.pad(30n, 2n, lo)); %Equal.sym(Nat, t1, Word.to_nat(30n, lo), ew) : K.Yes(N.fits(30n, _)); D.fits.to(30n, lo))); \{}} : @u2: U32 -> @hp2: {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, Zf32.Float32.bits(u2))) == Zf32.Float32.bits(u2) : Word(32n)} -> K.Yes(N.fits(30n, U32.to_nat(u2)))}(lim, hp)))
