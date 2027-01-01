# The old state let a lane from 1 on owe a word that undoes a value
# ==============================================================
#
# For the lanes from 1 on, what ./lanes_owner_echo.bend says of the first lane. The offer 1000 has its value: both halves of its record say 2. The old text of N.Echo.now (Was of ./lanes_owner_echo.bend) let a lane owe the half 2 of this record, and the word may be 3 (no.value), or any other one, as 7 (any.word).
# Echo writes what is owed. Then the half 2 says 3 or 7, and N.Said.now asks for a 2. v: what the lane sees of its slice.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ./lanes_jumps_real.bend as Jr
import ./lanes_now.bend as N
import ./lanes_owner_echo.bend as Oe

# two is 8. The link 104 says the half 2 of the record 1000, and the link 105 the word x
def V(+x: U32) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 8}]), Tr.Tree.none{}}), 1, Mm.Buffer{8388608, Jr.Words([Jr.Spot{2002, 2}, Jr.Spot{2003, 2}]), Tr.Tree.none{}}), 0, Mm.Buffer{40960, Jr.Words([Jr.Spot{34, 512},
    Jr.Spot{488, 8008}, Jr.Spot{489, x}]), Tr.Tree.none{}})

def said(+e: U32) -> Gc.And(N.Word.comes(V(3), 8n, e, 1n, 1000n, 2, 2), N.Word.comes(V(3), 8n, e, 0n, 1000n, 3, 2)):
  (Inl{{==}}, Inl{{==}})

def no.value(+t: N.Turn) -> Oe.Was(t, 1n, 8n, V(3), V(3), [Gc.Spot{1000n, 6n}], Nil{}, [1000n]):
  Inr{(1000n, (2, (3, ({==}, ({==}, (Inl{{==}}, (Inl{({==}, {==})}, ({==}, Inl{({==}, Inl{{==}})}))))))))}

def any.word(+t: N.Turn) -> Oe.Was(t, 1n, 8n, V(7), V(7), [Gc.Spot{1000n, 6n}], Nil{}, [1000n]):
  Inr{(1000n, (2, (7, ({==}, ({==}, (Inl{{==}}, (Inl{({==}, {==})}, ({==}, Inr{Inl{{==}}}))))))))}
