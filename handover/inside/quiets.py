# makes src/Targets/Spirv/Build/proofs/lane_quiets.bend: the helpers of a block and the functions of the collector make no frame, in a program for lanes. From the root: python3 handover/inside/quiets.py
H=[19,1,2,3,18,20,40,41]+list(range(69,92))+[96,99,100,102]+list(range(104,111))
C=list(range(8,18))+[92,93,94,95,96,97,98,101,103,90,77,76,78,79,99,100,102,73,74,75,104,105,106,107,108,109,110,91,84,85,86,87,88,89]
o='''# The helpers and the collector of a lane make no frame
# ======================================================
#
# FACT helpers, collectors: the functions that a block calls, and those that the collector calls, make no frame and call each other alone. FACT all: nor does the collector itself, for any number of words, before it goes on with the
# function that asked. Made by handover/inside/quiets.py

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ./lane_funs.bend as Lf
import ./lane_ruled.bend as Ru
import ./lane_mute.bend as Mu

def Collectors() -> List<&2, Nat>:
  ['''+', '.join(f'{c}n' for c in C)+''']

'''
def each(nm,l,lst):
    s=''
    for u in l: s+=f'def {nm}.u{u}(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {{Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{{{u}n}}), {lst}) == True{{}} : Bool}}:\n  {{==}}\n\n'
    return s+f'# FACT\ndef {nm}(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Ru.Stills({lst}, Lf.Funs(y, st, ps)):\n  '+''.join(f'({nm}.u{u}(y, st, ps), ' for u in l)+'Unit{}'+')'*len(l)+'\n\n'
o+=each('helpers',H,'Lg.Helpers()')+each('collectors',C,'Collectors()')
o+='''def save(n: Nat, +a: Nt.Exp, +i: Nat, +c: Nt.Ins, h: {Mu.mute(c, Collectors()) == True{} : Bool}) -> {Mu.mute(Rt.Ins.save(n, a, i, c), Collectors()) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      save(p, a, 1n+i, c, h)

# FACT
def all(+n: Nat) -> {Mu.mute(Lq.Code.all(n), Collectors()) == True{} : Bool}:
  save(n, Rt.L(4n+n), 0n, Lq.Code.watch(n), {==})
'''
open('src/Targets/Spirv/Build/proofs/lane_quiets.bend','w').write(o)
