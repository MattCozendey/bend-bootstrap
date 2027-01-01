# The specification and the build write the same bytes
# ===================================================

import Base
import ../../../../Shared/proofs/pack.bend as Pk
import ../../Build/impl.bend as Sb
import ../impl.bend as Lk
import ../spec.bend as Ls

def u32.bytes.same(x: U32, +r: List<&2, Word(8n)>) -> {Ls.U32.bytes(x, r) == Sb.U32.bytes(x, r) : List<&2, Word(8n)>}:
  match x:
    case U32{+w}: Equal.sym(List<&2, Word(8n)>, Sb.U32.bytes(U32{w}, r), Ls.U32.bytes(U32{w}, r), Pk.put.u32(U32{w}, r))

def words.bytes.same(ws: List<&2, U32>, +r: List<&2, Word(8n)>) -> {Ls.Words.bytes(ws, r) == Sb.Words.bytes(ws, r) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}: {==}
    case Con{+x, +rest}:
      %words.bytes.same(rest, r) : {Ls.U32.bytes(x, Ls.Words.bytes(rest, r)) == Sb.U32.bytes(x, _) : List<&2, Word(8n)>}
      u32.bytes.same(x, Ls.Words.bytes(rest, r))

def code.bytes.hdr(+ms: List<&2, U32>, +lt: List<&2, Word(8n)>, +st: List<&2, Word(8n)>, et: {lt == st : List<&2, Word(8n)>}) ->
  {Ls.U32.bytes(1, Ls.U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, lt))) ==
   Sb.U32.bytes(1, Sb.U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Sb.Words.bytes(ms, st))) : List<&2, Word(8n)>}:
  +n = U32.from_nat(List.length(&2, U32, ms))
  %Equal.sym(List<&2, Word(8n)>, lt, st, et) : {Ls.U32.bytes(1, Ls.U32.bytes(n, Ls.Words.bytes(ms, _))) == Sb.U32.bytes(1, Sb.U32.bytes(n, Sb.Words.bytes(ms, st))) : List<&2, Word(8n)>}
  %Equal.sym(List<&2, Word(8n)>, Ls.Words.bytes(ms, st), Sb.Words.bytes(ms, st), words.bytes.same(ms, st)) : {Ls.U32.bytes(1, Ls.U32.bytes(n, _)) == Sb.U32.bytes(1, Sb.U32.bytes(n, Sb.Words.bytes(ms, st))) : List<&2, Word(8n)>}
  Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.U32.bytes(1, t),
    Ls.U32.bytes(n, Sb.Words.bytes(ms, st)), Sb.U32.bytes(n, Sb.Words.bytes(ms, st)), u32.bytes.same(n, Sb.Words.bytes(ms, st)))

def code.bytes.box.same(+b: Lk.Box, ws: List<&2, U32>) -> {Ls.Code.bytes.box(b, ws) == Sb.Code.bytes.box(b, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}: code.bytes.hdr(Lk.Box.words(b), Nil{}, Nil{}, {==})
    case Con{+x, +rest}:
      code.bytes.hdr(Lk.Box.words(b), Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{})), Sb.U32.bytes(x, Sb.Words.bytes(rest, Nil{})),
        (%Equal.sym(List<&2, Word(8n)>, Ls.Words.bytes(rest, Nil{}), Sb.Words.bytes(rest, Nil{}), words.bytes.same(rest, Nil{})) : {Ls.U32.bytes(x, _) == Sb.U32.bytes(x, Sb.Words.bytes(rest, Nil{})) : List<&2, Word(8n)>};
         u32.bytes.same(x, Sb.Words.bytes(rest, Nil{}))))
