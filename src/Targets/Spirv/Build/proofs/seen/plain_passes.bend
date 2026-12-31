# passes.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Native/proofs/passes.bend as Me0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def Fn.run(+own9: Ow.Own, +p: Nat, f: Nt.Fn, +ws: Me0.Wds(), +s: Nt.State, +fs: Me0.Fs()) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), c => Gv9.Ins.run(own9, p, c, ws, s, fs))
