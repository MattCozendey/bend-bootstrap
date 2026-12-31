# The host reads back the two modules of a program with forks
# ===========================================================
#
# Two.bytes of ../group.bend writes a program from its end on: the number of modules, their sizes in words, the modules, and the code. FACT words: these bytes are
# the words of both modules as Sh.Out.words gives them, then the code. FACT program: from them the host has the part of each module and the code. FACT shaders: so for
# any two shaders, whose words are those of Sh.Dispatch.words, as Modules.bytes writes them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Shader/impl.bend as Sh
import ../../Link/proofs/bytes_same.bend as Sa
import ../../Link/proofs/decode_prog.bend as Dp
import ../impl.bend as Bui
import ../group.bend as G

def Ws() -> Data:
  List<&2, U32>

def Bs() -> Data:
  List<&2, Word(8n)>

def Len(ws: Ws()) -> Nat:
  List.length(&2, U32, ws)

# The writer
# ----------

def back.go(ws: Ws(), +ys: Ws(), +r: Bs()) -> {G.Back.bytes(ws, Bui.Words.bytes(ys, r)) == Bui.Words.bytes(K.rev(U32, ws, ys), r) : Bs()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      back.go(rest, Con{x, ys}, r)

def module.bytes(o: Sh.Out, +r: Bs()) -> {G.Module.bytes(o, r) == Bui.Words.bytes(Sh.Out.words(o), r) : Bs()}:
  match o:
    case Sh.Out{+n, +ws}:
      Equal.cong(Bs(), Bs(), z => Bui.U32.bytes(119734787, Bui.U32.bytes(66816, Bui.U32.bytes(0, Bui.U32.bytes(n, Bui.U32.bytes(0, z))))), G.Back.bytes(ws, r), Bui.Words.bytes(K.rev(U32, ws, Nil{}), r), back.go(ws, Nil{}, r))

def add.five(+n: Nat) -> {U32.add(5, U32.from_nat(n)) == U32.from_nat(5n+n) : U32}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nms.n32(), n)}, N.u32.from(n)) : {U32.add(5, _) == U32.from_nat(5n+n) : U32}
  %Equal.sym(U32, U32.from_nat(5n+n), U32{N.from(Nms.n32(), 5n+n)}, N.u32.from(5n+n)) : {U32.add(5, U32{N.from(Nms.n32(), n)}) == _ : U32}
  Gr.add.nat(5n, n)

# FACT: the size that is written is the number of the words
def module.size(o: Sh.Out) -> {G.Module.size(o) == U32.from_nat(Len(Sh.Out.words(o))) : U32}:
  match o:
    case Sh.Out{_, +ws}:
      %Equal.sym(Nat, Len(K.rev(U32, ws, Nil{})), Len(ws), Equal.trans(Nat, Len(K.rev(U32, ws, Nil{})), Nat.add(Len(ws), 0n), Len(ws), K.rev.len(U32, ws, Nil{}), K.add.zero(Len(ws)))) : {U32.add(5, U32.from_nat(Len(ws))) == U32.from_nat(5n+_) : U32}
      add.five(Len(ws))

# The words
# ---------

def All(+wa: Ws(), +wb: Ws(), +code: Ws()) -> Ws():
  Con{2, Con{U32.from_nat(Len(wa)), Con{U32.from_nat(Len(wb)), List.append(&2, U32, wa, List.append(&2, U32, wb, code))}}}

def two.bytes(+a: Sh.Out, +b: Sh.Out, +code: Ws()) ->
  {G.Two.bytes(a, b, code) == Bui.U32.bytes(2, Bui.U32.bytes(U32.from_nat(Len(Sh.Out.words(a))), Bui.U32.bytes(U32.from_nat(Len(Sh.Out.words(b))), Bui.Words.bytes(Sh.Out.words(a), Bui.Words.bytes(Sh.Out.words(b), Bui.Words.bytes(code, Nil{})))))) : Bs()}:
  +wa = Sh.Out.words(a)
  +wb = Sh.Out.words(b)
  +r = Bui.Words.bytes(code, Nil{})
  %module.size(a) : {G.Two.bytes(a, b, code) == Bui.U32.bytes(2, Bui.U32.bytes(_, Bui.U32.bytes(U32.from_nat(Len(wb)), Bui.Words.bytes(wa, Bui.Words.bytes(wb, r))))) : Bs()}
  %module.size(b) : {G.Two.bytes(a, b, code) == Bui.U32.bytes(2, Bui.U32.bytes(G.Module.size(a), Bui.U32.bytes(_, Bui.Words.bytes(wa, Bui.Words.bytes(wb, r))))) : Bs()}
  %module.bytes(b, r) : {G.Two.bytes(a, b, code) == Bui.U32.bytes(2, Bui.U32.bytes(G.Module.size(a), Bui.U32.bytes(G.Module.size(b), Bui.Words.bytes(wa, _)))) : Bs()}
  %module.bytes(a, G.Module.bytes(b, r)) : {G.Two.bytes(a, b, code) == Bui.U32.bytes(2, Bui.U32.bytes(G.Module.size(a), Bui.U32.bytes(G.Module.size(b), _))) : Bs()}
  {==}

def word.read(+x: U32, +r: Bs(), +ws: Ws(), h: {Sv.Spirv.words(r) == Some{ws} : Maybe<&2, Ws()>}) -> {Sv.Spirv.words(Bui.U32.bytes(x, r)) == Some{Con{x, ws}} : Maybe<&2, Ws()>}:
  %Sa.u32.bytes.same(x, r) : {Sv.Spirv.words(_) == Some{Con{x, ws}} : Maybe<&2, Ws()>}
  Dp.u32.bytes.words(x, r, ws, h)

def words.read(+xs: Ws(), +r: Bs(), +ws: Ws(), h: {Sv.Spirv.words(r) == Some{ws} : Maybe<&2, Ws()>}) -> {Sv.Spirv.words(Bui.Words.bytes(xs, r)) == Some{List.append(&2, U32, xs, ws)} : Maybe<&2, Ws()>}:
  %Sa.words.bytes.same(xs, r) : {Sv.Spirv.words(_) == Some{List.append(&2, U32, xs, ws)} : Maybe<&2, Ws()>}
  Dp.words.bytes.words(xs, r, ws, h)

def code.words(+code: Ws()) -> {Sv.Spirv.words(Bui.Words.bytes(code, Nil{})) == Some{code} : Maybe<&2, Ws()>}:
  Equal.trans(Maybe<&2, Ws()>, Sv.Spirv.words(Bui.Words.bytes(code, Nil{})), Some{List.append(&2, U32, code, Nil{})}, Some{code}, words.read(code, Nil{}, Nil{}, {==}),
    Equal.cong(Ws(), Maybe<&2, Ws()>, zs => Some{zs}, List.append(&2, U32, code, Nil{}), code, K.app.nil(U32, code)))

# FACT
def words(+a: Sh.Out, +b: Sh.Out, +code: Ws()) -> {Sv.Spirv.words(G.Two.bytes(a, b, code)) == Some{All(Sh.Out.words(a), Sh.Out.words(b), code)} : Maybe<&2, Ws()>}:
  +wa = Sh.Out.words(a)
  +wb = Sh.Out.words(b)
  +na = U32.from_nat(Len(wa))
  +nb = U32.from_nat(Len(wb))
  +rc = Bui.Words.bytes(code, Nil{})
  +rb = Bui.Words.bytes(wb, rc)
  +ra = Bui.Words.bytes(wa, rb)
  +tb = {List.append(&2, U32, wb, code) : Ws()}
  +ta = {List.append(&2, U32, wa, tb) : Ws()}
  %Equal.sym(Bs(), G.Two.bytes(a, b, code), Bui.U32.bytes(2, Bui.U32.bytes(na, Bui.U32.bytes(nb, ra))), two.bytes(a, b, code)) : {Sv.Spirv.words(_) == Some{All(wa, wb, code)} : Maybe<&2, Ws()>}
  word.read(2, Bui.U32.bytes(na, Bui.U32.bytes(nb, ra)), Con{na, Con{nb, ta}},
    word.read(na, Bui.U32.bytes(nb, ra), Con{nb, ta},
      word.read(nb, ra, ta, words.read(wa, rb, tb, words.read(wb, rc, code, code.words(code))))))

# The program
# -----------

def Fits(+ws: Ws()) -> Data:
  {N.fits(Nms.n32(), Len(ws)) == True{} : Bool}

# one module: its words are taken, and the rest is left
def part.next(+ws: Ws(), +rest: Ws(), +ns: Ws(), +f: Fits(ws)) ->
  {Sv.Spirv.parts(Con{U32.from_nat(Len(ws)), ns}, List.append(&2, U32, ws, rest)) == Sv.Spirv.parts.con(Sv.Spirv.part(ws), Sv.Spirv.parts(ns, rest)) : Maybe<&2, Sv.Spirv.Program>}:
  +all = {List.append(&2, U32, ws, rest) : Ws()}
  +n = U32.to_nat(U32.from_nat(Len(ws)))
  +en = {Uu.to.from(Len(ws), f) : {n == Len(ws) : Nat}}
  %Equal.sym(Ws(), List.take(&2, U32, all, n), ws, (%Equal.sym(Nat, n, Len(ws), en) : {List.take(&2, U32, all, _) == ws : Ws()}; K.take.app(U32, ws, rest))) :
    {Sv.Spirv.parts.con(Sv.Spirv.part(_), Sv.Spirv.parts(ns, List.drop(&2, U32, all, n))) == Sv.Spirv.parts.con(Sv.Spirv.part(ws), Sv.Spirv.parts(ns, rest)) : Maybe<&2, Sv.Spirv.Program>}
  %Equal.sym(Ws(), List.drop(&2, U32, all, n), rest, (%Equal.sym(Nat, n, Len(ws), en) : {List.drop(&2, U32, all, _) == rest : Ws()}; K.drop.app(U32, ws, rest))) :
    {Sv.Spirv.parts.con(Sv.Spirv.part(ws), Sv.Spirv.parts(ns, _)) == Sv.Spirv.parts.con(Sv.Spirv.part(ws), Sv.Spirv.parts(ns, rest)) : Maybe<&2, Sv.Spirv.Program>}
  {==}

# the first word says that there are two
def program.two(+x: U32, +y: U32, +ws: Ws()) -> {Sv.Spirv.program(Con{2, Con{x, Con{y, ws}}}) == Sv.Spirv.parts([x, y], ws) : Maybe<&2, Sv.Spirv.Program>}:
  +all = {Con{x, Con{y, ws}} : Ws()}
  +e = {Equal.cong(Nat, Maybe<&2, Sv.Spirv.Program>, k => Sv.Spirv.parts(List.take(&2, U32, all, k), List.drop(&2, U32, all, k)), U32.to_nat(2), 2n, {==}) :
    {Sv.Spirv.program(Con{2, all}) == Sv.Spirv.parts(Con{x, Con{y, List.take(&2, U32, ws, 0n)}}, List.drop(&2, U32, ws, 0n)) : Maybe<&2, Sv.Spirv.Program>}}
  %K.take.zero(U32, ws) : {Sv.Spirv.program(Con{2, all}) == Sv.Spirv.parts(Con{x, Con{y, _}}, ws) : Maybe<&2, Sv.Spirv.Program>}
  %K.drop.zero(U32, ws) : {Sv.Spirv.program(Con{2, all}) == Sv.Spirv.parts(Con{x, Con{y, List.take(&2, U32, ws, 0n)}}, _) : Maybe<&2, Sv.Spirv.Program>}
  e

# what the host reads from the bytes of a program
def Read(+bs: Bs()) -> Maybe<&2, Sv.Spirv.Program>:
  Maybe.bind(&2, Ws(), Sv.Spirv.Program, Sv.Spirv.words(bs), ws => Sv.Spirv.program(ws))

# FACT. pa, pb: the parts of the two modules
def program(+a: Sh.Out, +b: Sh.Out, +code: Ws(), +fa: Fits(Sh.Out.words(a)), +fb: Fits(Sh.Out.words(b)), +pa: Sv.Spirv.Part, +pb: Sv.Spirv.Part, +ea: {Sv.Spirv.part(Sh.Out.words(a)) == Some{pa} : Maybe<&2, Sv.Spirv.Part>}, +eb: {Sv.Spirv.part(Sh.Out.words(b)) == Some{pb} : Maybe<&2, Sv.Spirv.Part>},
  few: Dp.CodeFits(code)) -> {Read(G.Two.bytes(a, b, code)) == Some{Sv.Spirv.Program{[pa, pb], code}} : Maybe<&2, Sv.Spirv.Program>}:
  +wa = Sh.Out.words(a)
  +wb = Sh.Out.words(b)
  +na = U32.from_nat(Len(wa))
  +nb = U32.from_nat(Len(wb))
  +tb = {List.append(&2, U32, wb, code) : Ws()}
  +ta = {List.append(&2, U32, wa, tb) : Ws()}
  +end = {Some{Sv.Spirv.Program{[pa, pb], code}} : Maybe<&2, Sv.Spirv.Program>}
  %Equal.sym(Maybe<&2, Ws()>, Sv.Spirv.words(G.Two.bytes(a, b, code)), Some{All(wa, wb, code)}, words(a, b, code)) : {Maybe.bind(&2, Ws(), Sv.Spirv.Program, _, ws => Sv.Spirv.program(ws)) == end : Maybe<&2, Sv.Spirv.Program>}
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Sv.Spirv.program(All(wa, wb, code)), Sv.Spirv.parts([na, nb], ta), program.two(na, nb, ta)) : {_ == end : Maybe<&2, Sv.Spirv.Program>}
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Sv.Spirv.parts([na, nb], ta), Sv.Spirv.parts.con(Sv.Spirv.part(wa), Sv.Spirv.parts([nb], tb)), part.next(wa, tb, [nb], fa)) : {_ == end : Maybe<&2, Sv.Spirv.Program>}
  %Equal.sym(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.part(wa), Some{pa}, ea) : {Sv.Spirv.parts.con(_, Sv.Spirv.parts([nb], tb)) == end : Maybe<&2, Sv.Spirv.Program>}
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Sv.Spirv.parts([nb], tb), Sv.Spirv.parts.con(Sv.Spirv.part(wb), Sv.Spirv.parts(Nil{}, code)), part.next(wb, code, Nil{}, fb)) : {Sv.Spirv.parts.con(Some{pa}, _) == end : Maybe<&2, Sv.Spirv.Program>}
  %Equal.sym(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.part(wb), Some{pb}, eb) : {Sv.Spirv.parts.con(Some{pa}, Sv.Spirv.parts.con(_, Sv.Spirv.parts(Nil{}, code))) == end : Maybe<&2, Sv.Spirv.Program>}
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Sv.Spirv.parts(Nil{}, code), Some{Sv.Spirv.Program{Nil{}, code}}, Dp.parts.nil.true(code, few)) : {Sv.Spirv.parts.con(Some{pa}, Sv.Spirv.parts.con(Some{pb}, _)) == end : Maybe<&2, Sv.Spirv.Program>}
  {==}

# The modules
# -----------

# FACT: the words that go in front of the others are those of the shader
def shader.back(s: Sh.Shader) -> {Sh.Out.words(G.Shader.back(s)) == Sh.Dispatch.words(s) : Ws()}:
  match s:
    case Sh.Shader{+n, +a, +t, +b, +c}:
      {==}

# FACT: for any two shaders
def shaders(+a: Sh.Shader, +b: Sh.Shader, +code: Ws(), +fa: Fits(Sh.Dispatch.words(a)), +fb: Fits(Sh.Dispatch.words(b)), +pa: Sv.Spirv.Part, +pb: Sv.Spirv.Part, +ea: {Sv.Spirv.part(Sh.Dispatch.words(a)) == Some{pa} : Maybe<&2, Sv.Spirv.Part>},
  +eb: {Sv.Spirv.part(Sh.Dispatch.words(b)) == Some{pb} : Maybe<&2, Sv.Spirv.Part>}, few: Dp.CodeFits(code)) -> {Read(G.Two.bytes(G.Shader.back(a), G.Shader.back(b), code)) == Some{Sv.Spirv.Program{[pa, pb], code}} : Maybe<&2, Sv.Spirv.Program>}:
  +sa = {shader.back(a) : {Sh.Out.words(G.Shader.back(a)) == Sh.Dispatch.words(a) : Ws()}}
  +sb = {shader.back(b) : {Sh.Out.words(G.Shader.back(b)) == Sh.Dispatch.words(b) : Ws()}}
  program(G.Shader.back(a), G.Shader.back(b), code, (%Equal.sym(Ws(), Sh.Out.words(G.Shader.back(a)), Sh.Dispatch.words(a), sa) : Fits(_); fa), (%Equal.sym(Ws(), Sh.Out.words(G.Shader.back(b)), Sh.Dispatch.words(b), sb) : Fits(_); fb), pa, pb,
    (%Equal.sym(Ws(), Sh.Out.words(G.Shader.back(a)), Sh.Dispatch.words(a), sa) : {Sv.Spirv.part(_) == Some{pa} : Maybe<&2, Sv.Spirv.Part>}; ea),
    (%Equal.sym(Ws(), Sh.Out.words(G.Shader.back(b)), Sh.Dispatch.words(b), sb) : {Sv.Spirv.part(_) == Some{pb} : Maybe<&2, Sv.Spirv.Part>}; eb), few)
