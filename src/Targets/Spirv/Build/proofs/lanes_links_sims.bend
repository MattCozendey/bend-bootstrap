# One link more is a slice that is the same but for base and many
# ===============================================================
#
#   sim      LEMMA: u, and u with the link base or many (Told of ./lanes_shows_word.bend), are alike but for these two (Sim of ./lanes_links_sim.bend)
#   moved    LEMMA: so are the memories whose lane sees them

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_shows_word.bend as Wd
import ./lanes_state.bend as S
import ./lanes_links_sim.bend as R
import ./lanes_links_tasks.bend as Tt

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# the link is the base or the number of the pieces
def Tells(+j: Nat) -> Data:
  Gc.Alt({j == 54n : Nat}, {j == 55n : Nat})

def low(+j: Nat, h: Tells(j)) -> Gc.Le(1n+j, 128n):
  match h:
    case Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : Gc.Le(1n+_, 128n)
      {==}
    case Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : Gc.Le(1n+_, 128n)
      {==}

def tells(+j: Nat, h: Tells(j)) -> {R.Is.link(j) == True{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {R.Is.link(_) == True{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {R.Is.link(_) == True{} : Bool}
      {==}

def place(+two: Nat, +j: Nat) -> {Wd.Spot(two, j) == Gr.U(Nat.add(Sl.Slice.links(two), j)) : U32}:
  Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), j)), Wd.Spot(two, j), Gr.nat(Sl.Slice.links(two), j))

def loose(+two: Nat, +j: Nat, +t: Tells(j)) -> {R.Is.loose(Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), j)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.sub(Nat.add(Sl.Slice.links(two), j), Sl.Slice.links(two)), j, K.sub.add(Sl.Slice.links(two), j)) : {R.Is.link(_) == True{} : Bool}
  tells(j, t)

def word.if(q: Bool, +two: Nat, +j: Nat, +x: U32, +u: Bs(), +p: Nat, +e: {Nat.is_eq(Nat.add(Sl.Slice.links(two), j), p) == q : Bool}, +t: Tells(j), +i: W.In(u, 0, Wd.Spot(two, j)), +fp: Pc.Fits(p), +fj: Pc.Fits(Nat.add(Sl.Slice.links(two), j))) -> R.One.sim(Sl.Slice.links(two), u, Wd.Told(two, j, x, u), p):
  match q:
    case True{}:
      Inl{(%K.eq.nat(Nat.add(Sl.Slice.links(two), j), p, e) : {R.Is.loose(Sl.Slice.links(two), _) == True{} : Bool}; loose(two, j, t))}
    case False{}:
      Inr{Pp.stays(u, 0, Wd.Spot(two, j), x, 0, Gr.U(p), i, (%Equal.sym(U32, Wd.Spot(two, j), Gr.U(Nat.add(Sl.Slice.links(two), j)), place(two, j)) : {St.Same(0, _, 0, Gr.U(p)) == False{} : Bool}; Pp.other.word(Nat.add(Sl.Slice.links(two), j), p, fj, fp, e)))}

def words(n: Nat, +two: Nat, +j: Nat, +x: U32, +u: Bs(), +t: Tells(j), +i: W.In(u, 0, Wd.Spot(two, j)), +f: Pc.Fits(Sl.Slice.size(two)), +h: Gc.Le(n, Sl.Slice.size(two))) -> R.Words(n, Sl.Slice.links(two), u, Wd.Told(two, j, x, u)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +hp = {K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), h) : Gc.Le(p, Sl.Slice.size(two))}
      +hj = {K.le.trans(Nat.add(Sl.Slice.links(two), j), 1n+Nat.add(Sl.Slice.links(two), j), Sl.Slice.size(two), K.le.succ(Nat.add(Sl.Slice.links(two), j), Nat.add(Sl.Slice.links(two), j), K.le.refl(Nat.add(Sl.Slice.links(two), j))), Sl.link.word(two, j, low(j, t))) : Gc.Le(Nat.add(Sl.Slice.links(two), j), Sl.Slice.size(two))}
      (word.if(Nat.is_eq(Nat.add(Sl.Slice.links(two), j), p), two, j, x, u, p, {==}, t, i, Nu.fits.le(Nm.n32(), p, Sl.Slice.size(two), hp, f), Nu.fits.le(Nm.n32(), Nat.add(Sl.Slice.links(two), j), Sl.Slice.size(two), hj, f)), words(p, two, j, x, u, t, i, f, hp))

def buffer(+two: Nat, +j: Nat, +x: U32, +u: Bs(), +b: U32, +i: W.In(u, 0, Wd.Spot(two, j)), +o: {U32.is_eq(b, 0) == False{} : Bool}) -> Sc.Buffer.same(Wd.Told(two, j, x, u), u, b):
  Sc.buffer.keep(u, 0, Wd.Spot(two, j), x, Wd.Told(two, j, x, u), b, o, St.do.is(u, 0, Wd.Spot(two, j), x, i))

# LEMMA
def sim(+two: Nat, +j: Nat, +x: U32, +u: Bs(), +t: Tells(j), +i: W.In(u, 0, Wd.Spot(two, j)), +f: Pc.Fits(Sl.Slice.size(two))) -> R.Sim(two, u, Wd.Told(two, j, x, u)):
  (words(Sl.Slice.size(two), two, j, x, u, t, i, f, K.le.refl(Sl.Slice.size(two))), (buffer(two, j, x, u, 1, i, {==}), (buffer(two, j, x, u, 2, i, {==}), buffer(two, j, x, u, 3, i, {==}))))

# LEMMA
def moved(+two: Nat, +l: Nat, +j: Nat, +x: U32, +v: Bs(), +bs: Bs(), +ds: Bs(), +t: Tells(j), +i: W.In(v, 0, Wd.Spot(two, j)), +f: Pc.Fits(Sl.Slice.size(two)), +a: S.View.of(bs, l, two, v), +b: S.View.of(ds, l, two, Wd.Told(two, j, x, v))) -> Tt.Moved(two, l, bs, ds):
  (v, (Wd.Told(two, j, x, v), ((a, b), sim(two, j, x, v, t, i, f))))
