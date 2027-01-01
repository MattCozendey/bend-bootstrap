# The client replaces the machine, header, or one slot by index.
# Only asking for bytes traverses all slots.

import Base
import ../../../Shared/bittree.bend as Bt
import ./edit.bend as Ed
import ./words.bend as Spc

type Host is Data:
  Host{machine: List<&2, U32>, header: List<&2, U32>, slots: Bt.BitTree<List<&2, U32>>, count: Nat}

def Host.apply(p: Ed.Patch, h: Host) -> Host:
  match p h:
    case Ed.Patch{+kind, +idx, +ws} Host{+ms, +hd, +sl, +cnt}:
      Bool.pick(Host, U32.is_eq(kind, 77), Host{ws, hd, sl, cnt},
      Bool.pick(Host, U32.is_eq(kind, 72), Host{ms, ws, sl, cnt},
      Bool.pick(Host, U32.is_eq(kind, 70), Host{ms, hd, Bt.BitTree.set32(List<&2, U32>, sl, idx, ws), cnt},
      Bool.pick(Host, U32.is_eq(kind, 78), Host{ms, hd, sl, U32.to_nat(idx)},
        Host{ms, hd, sl, cnt}))))

def Host.applies(ps: List<&2, Ed.Patch>, h: Host) -> Host:
  match ps:
    case Nil{}: h
    case Con{p, rest}: Host.applies(rest, Host.apply(p, h))

def Host.slot(sl: Bt.BitTree<List<&2, U32>>, i: Nat) -> List<&2, U32>:
  Maybe.default(&2, List<&2, U32>, Bt.BitTree.get32(List<&2, U32>, sl, U32.from_nat(i)), Nil{})

def Host.slots.words(n: Nat, +i: Nat, +sl: Bt.BitTree<List<&2, U32>>) -> List<&2, U32>:
  match n:
    case 0n: Nil{}
    case 1n+m: List.append(&2, U32, Host.slot(sl, i), Host.slots.words(m, 1n+i, sl))

def Host.code(h: Host) -> List<&2, U32>:
  match h:
    case Host{_, hd, sl, cnt}: List.append(&2, U32, hd, Host.slots.words(cnt, 0n, sl))

def Host.bytes(h: Host) -> List<&2, Word(8n)>:
  match h:
    case Host{ms, hd, sl, cnt}: Spc.Words.bytes(List.append(&2, U32, ms, List.append(&2, U32, hd, Host.slots.words(cnt, 0n, sl))), Nil{})
