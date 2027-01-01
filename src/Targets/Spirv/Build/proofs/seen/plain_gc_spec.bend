# gc_spec.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def Fn.run(+own9: Ow.Own, +p: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), +c => Gv9.Go(own9, p, f, c, ws, s, fs))

# the same where no mark may be
def Fn.at(+own9: Ow.Own, +p: Nat, f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, f), List.length(&2, Nt.Wd, ws)), c => Gv9.Ins.run(own9, p, c, ws, s, fs))

def Wd.run(+own9: Ow.Own, +p: Nat, x: Nt.Wd, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), c => Gv9.Ins.run(own9, p, c, ws, s, fs))
