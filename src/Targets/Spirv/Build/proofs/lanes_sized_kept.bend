# X2: a dispatch keeps what the buffers have in the whole run
# ===========================================================
#
# LEMMA sized: X.Sized of ./lanes_x2.bend after the lanes, one after the other. No code of the shader writes the program (free), and no buffer gets another length (../../Machine/proofs/sizes_kept_all.bend).

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/sizes_kept_all.bend as Sk
import ./lanes_boots.bend as Br
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_x2.bend as X

def free() -> {Sk.Shader.free(G.Group.shader()) == True{} : Bool}:
  {==}

def keeps(+p: Nat, +l: Nat, +d: M.Disp, +bs: Mm.Buffers, +v: Mm.Buffers, +e: {Mp.Runs(p, l, d, bs) == Some{v} : Maybe<&2, Mm.Buffers>}) -> Sk.Keeps(bs, v):
  Sk.runs.to(p, l, G.Group.shader(), M.Vars(d), M.Disp.k(d), bs, v, free(), e)

def whole(+u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +e: {W.Size(v, b) == W.Size(u, b) : Maybe<&2, U32>}, h: M.Whole(u, b)) -> M.Whole(v, b):
  match h:
    case Tuple{+n, Tuple{+s, +r}}:
      Tuple{n, Tuple{Equal.trans(Maybe<&2, U32>, W.Size(v, b), W.Size(u, b), Some{n}, e, s), r}}

def most(+u: Mm.Buffers, +v: Mm.Buffers, +m: U32, +e1: {W.Size(v, 1) == W.Size(u, 1) : Maybe<&2, U32>}, +e2: {W.Size(v, 2) == W.Size(u, 2) : Maybe<&2, U32>}, h: Br.Pages.most(u, m)) -> Br.Pages.most(v, m):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{Tuple{+x, +y}, +r}}}:
      Tuple{a, Tuple{b, Tuple{Tuple{Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(u, 1), Some{a}, e1, x), Equal.trans(Maybe<&2, U32>, W.Size(v, 2), W.Size(u, 2), Some{b}, e2, y)}, r}}}

def read.there(+u: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}, +h: {Me.Read(u, 3, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(v, 3, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), e) : {W.Read.at(_, i) == Some{x} : Maybe<&2, U32>}
  h

# LEMMA
def sized(+z: X.Fixed, +u: Mm.Buffers, +v: Mm.Buffers, k: Sk.Keeps(u, v), h: X.Sized(z, u)) -> X.Sized(z, v):
  match k h:
    case (+e3, (+e0, (+e1, +e2))) Tuple{Tuple{+n, Tuple{+s, +r}}, Tuple{+tw, Tuple{Tuple{+w1, +w2}, Tuple{+mo, +co}}}}:
      Tuple{Tuple{n, Tuple{Equal.trans(Maybe<&2, U32>, W.Size(v, 0), W.Size(u, 0), Some{n}, e0, s), r}}, Tuple{read.there(u, v, 4, Gr.U(X.Fixed.two(z)), e3, tw), Tuple{Tuple{whole(u, v, 1, e1, w1), whole(u, v, 2, e2, w2)}, Tuple{most(u, v, X.Fixed.most(z), e1, e2, mo),
        Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3), e3, co)}}}}
