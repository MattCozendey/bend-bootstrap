# The program of a pair is well formed
# ====================================
#
# FACT is_ok: a program of a book with homes that are right is well formed, when the bytes of the book are read and are few, as the laws of the build of the
# WASM module ask (../../Wasm/proof.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../Wasm/tuning.bend as Tune
import ../../shared/proofs/build.bend as Sb

def is_ok(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +p: List<&2, Word(8n)>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) ->
  {Fs.Prog.is_ok(Bp.Book.prog(~Tune.limits(), n, ds, hs)) == True{} : Bool}:
  Bp.prog.is_ok(~Tune.limits(), n, ds, Sb.small(p, ds, read, few), hs, ok)
