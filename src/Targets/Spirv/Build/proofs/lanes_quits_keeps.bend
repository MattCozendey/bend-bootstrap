# A lane that gives its work back leaves all else as it was
# =========================================================
#
# Three steps: the save that the state before the turn speaks of, the turn, which writes one link (./lanes_fail_writes.bend), and the save behind it, which gives the work back (./lanes_saves_writes.bend).
# Together they are Keeps of ./lanes_saved.bend, for any zones that have the words of the two.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_own_view.bend as O
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_alike.bend as Ak
import ./lanes_turn_keeps.bend as Tk
import ./lanes_rest_word.bend as Rw
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_quits_wide.bend as Wi

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# LEMMA. bs, ds: before and behind the turn; u, w: the two saves
def keeps(+n: U32, +ws: List<&2, U32>, +v: Mm.Buffers, +ds: Mm.Buffers, +us: List<&2, U32>, +y: Mm.Buffers, +w: Mm.Buffers, +start: U32, +size: Nat, +rl: U32, +ps: List<&2, U32>, +js: List<&2, U32>, +ks: List<&2, U32>, +zs: Zo.Zones(), +bs: Mm.Buffers, +u: Mm.Buffers, +on: Yes(Sa.Zones.on(zs, 0)), +o: Wi.In(start, rl, ps, zs),
  +ic: Tk.Control.in(js, zs, start), +ik: Tk.Cells.in(ks, zs), a: Sa.From(zs, bs, u), b: Sa.From(Wi.Words(start, rl, ps), bs, ds), t: Tk.Turn(L.Save.code(), n, ws, v, ds, us, y, w, start, size), c: J.Writes(v, y, js, ks)) -> Sa.Keeps(zs, u, w):
  (bs, (w, (Ak.then(zs, bs, ds, w, Wi.turn(start, rl, ps, zs, bs, ds, o, b), Tk.like(L.Save.code(), n, ws, v, ds, us, y, w, start, size, js, ks, zs, on, t, ic, ik, c)), (a, Pl.from.none(zs, w)))))

def local() -> Yes(Sc.Code.is_local(L.Save.code())):
  {==}
