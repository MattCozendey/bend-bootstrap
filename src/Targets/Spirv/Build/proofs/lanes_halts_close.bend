# Near memories
# =============
#
# Near of ./lanes_halts_near.bend goes through a view, through the writes of a pass and through its save, so what a stop says of the memory can be carried from the memory where it was shown to the one that the lane leaves.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nf
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_next.bend as Bn
import ./lanes_boot_keep.bend as Bk
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Gt
import ./lanes_halt_same.bend as Hx
import ./lanes_halts_cap.bend as Cp
import ./lanes_halts_near.bend as Ne
import ./lanes_halts_same.bend as Sa
import ./lanes_kept_back.bend as Kb
import ./lanes_known_on.bend as Ko
import ./lanes_ready_sim.bend as Rs
import ./lanes_rides.bend as Rd
import ./lanes_saves_on.bend as So
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Bs() -> Data:
  Mm.Buffers

def Vs() -> Data:
  List<&2, U32>

def At(+v: Bs(), +k: U32) -> Mb():
  Mm.Buffers.at(v, k)

# In turn
# -------

def links.trans(js: Vs(), +two: Nat, +v: Bs(), +u: Bs(), +w: Bs(), a: E.Links.same(js, v, u, two), b: E.Links.same(js, u, w, two)) -> E.Links.same(js, v, w, two):
  match js a b:
    case Nil{} _ _:
      Unit{}
    case Con{+j, +rest} Tuple{x, a} Tuple{y, b}:
      (Equal.trans(Mu(), S.Link(w, two, j), S.Link(u, two, j), S.Link(v, two, j), y, x), links.trans(rest, two, v, u, w, a, b))

def links.sym(js: Vs(), +two: Nat, +v: Bs(), +u: Bs(), a: E.Links.same(js, v, u, two)) -> E.Links.same(js, u, v, two):
  match js a:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{x, a}:
      (Equal.sym(Mu(), S.Link(u, two, j), S.Link(v, two, j), x), links.sym(rest, two, v, u, a))

# LEMMA
def trans(+two: Nat, +v: Bs(), +u: Bs(), +w: Bs(), a: Ne.Near(v, u, two), b: Ne.Near(u, w, two)) -> Ne.Near(v, w, two):
  (a1, (a2, (a3, (a4, a5)))) = a
  (b1, (b2, (b3, (b4, b5)))) = b
  (Bn.then(48n, w, 0, 16n, u, v, b1, a1), (links.trans(Gt.Marks(), two, v, u, w, a2, b2), (Equal.trans(Mb(), At(w, 2), At(u, 2), At(v, 2), b3, a3), (Equal.trans(Mb(), At(w, 3), At(u, 3), At(v, 3), b4, a4), Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), W.Size(v, 1), b5, a5)))))

# LEMMA
def sym(+two: Nat, +v: Bs(), +u: Bs(), a: Ne.Near(v, u, two)) -> Ne.Near(u, v, two):
  (a1, (a2, (a3, (a4, a5)))) = a
  (Rd.both.sym(48n, u, v, 16n, a1), (links.sym(Gt.Marks(), two, v, u, a2), (Equal.sym(Mb(), At(u, 2), At(v, 2), a3), (Equal.sym(Mb(), At(u, 3), At(v, 3), a4), Equal.sym(Mu(), W.Size(u, 1), W.Size(v, 1), a5)))))

# A view
# ------

def view.words(n: Nat, +two: Nat, +v: Bs(), +u: Bs(), +le: Gc.Le(n, 48n), +sz: So.Sized(two, v), +h: S.View.of(u, 0n, two, v)) -> S.Words.both(n, v, 0, 16n, u, 0, 16n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Sa.seen(two, u, v, Nat.add(16n, p), Sa.low.in(two, v, Nat.add(16n, p), le, sz), h), view.words(p, two, v, u, K.le.trans(p, 1n+p, 48n, K.le.succ(p, p, K.le.refl(p)), le), sz, h))

# LEMMA. v: what the lane sees of u
def view(+two: Nat, +v: Bs(), +u: Bs(), +sz: So.Sized(two, v), +h: S.View.of(u, 0n, two, v)) -> Ne.Near(u, v, two):
  (_, (_, (+b1, (+b2, +b3)))) = h
  (view.words(48n, two, v, u, {==}, sz, h), ((Sa.seen.link(two, u, v, 100n, {==}, h), (Sa.seen.link(two, u, v, 125n, {==}, h), (Sa.seen.link(two, u, v, 127n, {==}, h), (Sa.seen.link(two, u, v, 124n, {==}, h), (Sa.seen.link(two, u, v, 58n, {==}, h), (Sa.seen.link(two, u, v, 59n, {==}, h), (Sa.seen.link(two, u, v, 60n, {==}, h), (Sa.seen.link(two, u, v, 61n, {==}, h), (Sa.seen.link(two, u, v, 62n, {==}, h), (Sa.seen.link(two, u, v, 63n, {==}, h), Unit{})))))))))), (b2, (b3, Hx.size.same(u, v, 1, b1)))))

# Writes
# ------

def frame.words(n: Nat, +two: Nat, +g: Ta.Gave, +i: Nat, +v: Bs(), +le: Gc.Le(n, 48n), +li: Gc.Le(64n, i), +sz: So.Sized(two, v), +t: St.There(Ta.Gives(g, Gr.U(i)), v), +wi: Ta.Within(g, i, Ed.Lk(two))) -> S.Words.both(n, St.After(Ta.Gives(g, Gr.U(i)), v), 0, 16n, v, 0, 16n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Ed.stays(La.Two.none{}, g, 0, i, v, Nat.add(16n, p), Ed.Lk(two), li, Nf.fits.le(Nu.n32(), Nat.add(16n, p), 64n, K.le.trans(Nat.add(16n, p), 1n+Nat.add(16n, p), 64n, K.le.succ(Nat.add(16n, p), Nat.add(16n, p), K.le.refl(Nat.add(16n, p))), le), {==}), Ed.fits.links(two, Sa.f30.of(two, v, sz)), Inl{le}, Unit{}, t, wi),
        frame.words(p, two, g, i, v, K.le.trans(p, 1n+p, 48n, K.le.succ(p, p, K.le.refl(p)), le), li, sz, t, wi))

def frame.low(g: Ta.Gave, +j: U32, +b: U32, +n: {U32.is_eq(b, 0) == False{} : Bool}) -> Kb.Low(Ta.Gives(g, j), b):
  match g:
    case Ta.Gave.none{}:
      Unit{}
    case Ta.Gave.one{_, _}:
      (n, (n, Unit{}))
    case Ta.Gave.two{_, _, _, _}:
      (n, (n, (n, (n, Unit{}))))

def frame.link(+two: Nat, +g: Ta.Gave, +i: Nat, +v: Bs(), +j: Nat, +hj: Gc.Le(1n+j, 128n), +li: Gc.Le(64n, i), +sz: So.Sized(two, v), +t: St.There(Ta.Gives(g, Gr.U(i)), v), +wi: Ta.Within(g, i, Ed.Lk(two))) -> {S.Link(St.After(Ta.Gives(g, Gr.U(i)), v), two, Gr.U(j)) == S.Link(v, two, Gr.U(j)) : Mu()}:
  +f30 = Sa.f30.of(two, v, sz)
  +fj = {Nf.fits.le(Nu.n32(), Nat.add(Ed.Lk(two), j), Ko.Size(two), Ed.slot.in(two, j, hj), Nf.fits.more(Nu.n30(), 2n, Ko.Size(two), f30)) : Pc.Fits(Nat.add(Ed.Lk(two), j))}
  %Gr.nat(Ed.Lk(two), j) : {Me.Read(St.After(Ta.Gives(g, Gr.U(i)), v), 0, _) == Me.Read(v, 0, _) : Mu()}
  Ed.stays(La.Two.none{}, g, 0, i, v, Nat.add(Ed.Lk(two), j), Ed.Lk(two), li, fj, Ed.fits.links(two, f30), Inr{K.le.add(Ed.Lk(two), j)}, Unit{}, t, wi)

# LEMMA: of a frame
def frame(+two: Nat, +g: Ta.Gave, +i: Nat, +v: Bs(), +li: Gc.Le(64n, i), +sz: So.Sized(two, v), +t: St.There(Ta.Gives(g, Gr.U(i)), v), +wi: Ta.Within(g, i, Ed.Lk(two))) -> Ne.Near(v, St.After(Ta.Gives(g, Gr.U(i)), v), two):
  (frame.words(48n, two, g, i, v, {==}, li, sz, t, wi), ((frame.link(two, g, i, v, 100n, {==}, li, sz, t, wi), (frame.link(two, g, i, v, 125n, {==}, li, sz, t, wi), (frame.link(two, g, i, v, 127n, {==}, li, sz, t, wi), (frame.link(two, g, i, v, 124n, {==}, li, sz, t, wi), (frame.link(two, g, i, v, 58n, {==}, li, sz, t, wi), (frame.link(two, g, i, v, 59n, {==}, li, sz, t, wi), (frame.link(two, g, i, v, 60n, {==}, li, sz, t, wi), (frame.link(two, g, i, v, 61n, {==}, li, sz, t, wi), (frame.link(two, g, i, v, 62n, {==}, li, sz, t, wi), (frame.link(two, g, i, v, 63n, {==}, li, sz, t, wi), Unit{})))))))))),
    (Kb.after.same(Ta.Gives(g, Gr.U(i)), v, 2, t, frame.low(g, Gr.U(i), 2, {==})), (Kb.after.same(Ta.Gives(g, Gr.U(i)), v, 3, t, frame.low(g, Gr.U(i), 3, {==})), St.after.size(Ta.Gives(g, Gr.U(i)), v, 1, t)))))

def heap.read(+cs: St.Stores(), +v: Bs(), +i: U32, e: {At(St.After(cs, v), 0) == At(v, 0) : Mb()}) -> {Me.Read(St.After(cs, v), 0, i) == Me.Read(v, 0, i) : Mu()}:
  Bk.read.of(St.After(cs, v), v, 0, i, e)

def heap.words(n: Nat, +cs: St.Stores(), +v: Bs(), +e: {At(St.After(cs, v), 0) == At(v, 0) : Mb()}) -> S.Words.both(n, St.After(cs, v), 0, 16n, v, 0, 16n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (heap.read(cs, v, Gr.U(Nat.add(16n, p)), e), heap.words(p, cs, v, e))

def heap.links(js: Vs(), +two: Nat, +cs: St.Stores(), +v: Bs(), +e: {At(St.After(cs, v), 0) == At(v, 0) : Mb()}) -> E.Links.same(js, v, St.After(cs, v), two):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (heap.read(cs, v, U32.add(Gr.U(Sl.Slice.links(two)), j), e), heap.links(rest, two, cs, v, e))

# LEMMA: of words of the memory of the lane
def heap(+two: Nat, +cs: St.Stores(), +v: Bs(), +t: St.There(cs, v), a: Kb.Low(cs, 0), b: Kb.Low(cs, 2), c: Kb.Low(cs, 3)) -> Ne.Near(v, St.After(cs, v), two):
  +e = {Kb.after.same(cs, v, 0, t, a) : {At(St.After(cs, v), 0) == At(v, 0) : Mb()}}
  (heap.words(48n, cs, v, e), (heap.links(Gt.Marks(), two, cs, v, e), (Kb.after.same(cs, v, 2, t, b), (Kb.after.same(cs, v, 3, t, c), St.after.size(cs, v, 1, t)))))

# The save
# --------

def save.words(n: Nat, +two: Nat, +ws: Vs(), +v: Bs(), +le: Gc.Le(n, 48n), +sz: So.Sized(two, v)) -> S.Words.both(n, So.Out(two, ws, v), 0, 16n, v, 0, 16n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Ed.machine.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, Nat.add(16n, p), K.le.add(16n, p), le, sz, {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), save.words(p, two, ws, v, K.le.trans(p, 1n+p, 48n, K.le.succ(p, p, K.le.refl(p)), le), sz))

def save.links(+two: Nat, +ws: Vs(), +v: Bs(), +sz: So.Sized(two, v)) -> E.Links.same(Gt.Marks(), v, So.Out(two, ws, v), two):
  (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 100n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 125n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 127n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 124n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 58n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 59n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 60n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 61n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 62n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), (Ed.link.of(two, ws, 0, 64n, La.Two.none{}, Ta.Gave.none{}, v, 63n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==}, sz, Unit{}, Unit{}, Unit{}, Sa.f30.of(two, v, sz)), Unit{}))))))))))

def save.of(+two: Nat, +ws: Vs(), +v: Bs(), +sz: So.Sized(two, v), h: Sc.Shared.same(v, So.Out(two, ws, v))) -> Ne.Near(v, So.Out(two, ws, v), two):
  (+b1, (+b2, +b3)) = h
  (save.words(48n, two, ws, v, {==}, sz), (save.links(two, ws, v, sz), (Equal.sym(Mb(), At(v, 2), At(So.Out(two, ws, v), 2), b2), (Equal.sym(Mb(), At(v, 3), At(So.Out(two, ws, v), 3), b3), Equal.sym(Mu(), W.Size(v, 1), W.Size(So.Out(two, ws, v), 1), Hx.size.same(So.Out(two, ws, v), v, 1, b1))))))

def shared.flip(+two: Nat, +ws: Vs(), +v: Bs(), h: Sc.Shared.same(So.Out(two, ws, v), v)) -> Sc.Shared.same(v, So.Out(two, ws, v)):
  (a, (b, c)) = h
  (Equal.sym(Mb(), At(So.Out(two, ws, v), 1), At(v, 1), a), (Equal.sym(Mb(), At(So.Out(two, ws, v), 2), At(v, 2), b), Equal.sym(Mb(), At(So.Out(two, ws, v), 3), At(v, 3), c)))

# LEMMA
def save(+two: Nat, +ws: Vs(), +v: Bs(), +sz: So.Sized(two, v)) -> Ne.Near(v, So.Out(two, ws, v), two):
  save.of(two, ws, v, sz, shared.flip(two, ws, v, Rs.shared(two, v, So.Out(two, ws, v), Ns.sees(two, ws, v, sz))))

# The word that Halt clears
# -------------------------

# LEMMA
def cap(+two: Nat, +a: Nat, +w: Bs(), +t: Cp.Can(a, w)) -> Ne.Near(w, Cp.Out(a, w), two):
  (Cp.ctl(a, w, t), (Cp.links(Gt.Marks(), a, w, two, t), (Cp.same.two(a, w, t), (Cp.same.three(a, w, t), Cp.size(a, w, 1, t)))))
