# A state that meets the premises of Slide.next
# =============================================
#
# The words of ./slide_real.bend: the three words from 4 on go down to 2. The frame is at 200 and the program counter at 40.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/marked_slide.bend as Ms
import ../../Code/impl.bend as Cd
import ./slide_real.bend as Sr
import ./turn_real.bend as Tn

def Control() -> Mm.Buffer:
  Tn.Noted(Tn.Noted(Tn.Noted(Tn.Noted(Mm.Buffer{1024, Tr.Tree.none{}, Tr.Tree.none{}}, 22, Cd.Low8(2n)), 24, Cd.Low8(7n)), B.Local(200, 0), Cd.Low8(4n)), B.Local(200, 1), Cd.Low8(2n))

def Code() -> Mm.Buffer:
  Tn.Noted(Tn.Noted(Tn.Noted(Tn.Noted(Mm.Buffer{64, Tr.Tree.none{}, Tr.Tree.none{}}, 40, 189), 41, 1), 42, 0), 43, 4)

def Memory() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Sr.Memory(), 0, Control()), 3, Code())

def Cells(s: Maybe<&2, B.Slide>) -> Mm.Buffers:
  match s:
    case Some{B.Slide{m, _, _}}:
      m
    case None{}:
      Mm.Buffers{Tr.Tree.none{}}

def Or.none(m: Maybe<&2, Mm.Buffers>) -> Mm.Buffers:
  match m:
    case Some{b}:
      b
    case None{}:
      Mm.Buffers{Tr.Tree.none{}}

def Slid() -> Mm.Buffers:
  Cells(B.Slide.steps(8n, B.Slide{Memory(), Cd.Low8(4n), Cd.Low8(2n)}, Cd.Low8(2n), Cd.Low8(7n)))

def After() -> Mm.Buffers:
  Or.none(B.Slide.locals(Slid(), 200, Cd.Low8(7n), Cd.Low8(5n)))

def next() -> Sigma<&2, &2, Bs.Vs(), +ws => K.P2(K.P2(Mt.Does(Gr.Group.turn(), Tn.Vars(), Memory(), ws, After()), B.V(ws, Ma.Pc(), 44)), K.P2({Bs.Mask(Mt.Changed(), ws) == Bs.Mask(Mt.Changed(), Tn.Vars()) : Bs.Vs()}, K.P2(B.V(ws, Ma.Left(), 8), B.V(ws, Ma.Run(), 1))))>:
  Ms.slide.next()(Tn.Vars(), Memory(), After(), Slid(), 200, 40, 9, 1, Cd.Low8(4n), 0, Cd.Low8(2n), 0, Cd.Low8(7n), Cd.Low8(5n), Cd.Low8(2n), Cd.Low8(7n), {==}, (({==}, {==}), ({==}, {==})), ({==}, {==}), (({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, ({==}, ({==}, {==})))), {==}, {==}, {==}, {==})
