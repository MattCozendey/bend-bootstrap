# The word 0 of a lane whose turn failed
# ======================================
#
# While a lane works its word 0 is 0 (L.Sound). The turn that fails writes one word only, the link 87 (./lanes_fail_writes.bend), so the word is 0 behind it as well, and in what the lane sees of its slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_end_facts.bend as Ef
import ./lanes_end_from.bend as Fm
import ./lanes_end_there.bend as Et
import ./lanes_own_vars.bend as Ov
import ./lanes_enter_way.bend as En
import ./lanes_quits_wide.bend as Wi
import ./lanes_failed.bend as Fd

def Vs() -> Data:
  List<&2, U32>

# the place of the word 0
def At(+l: Nat, +two: Nat) -> U32:
  U32.add(Ln.Start(l, two), 0)

def Zero(+l: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  {Me.Read(bs, 0, At(l, two)) == Some{0} : Maybe<&2, U32>}

def before(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +rm: Le.Room(vs), +hb: Ef.Has(vs, G.Base(), Ln.Start(l, two)), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), x: Et.There(l, two, bs, 0n)) -> Zero(l, two, bs):
  match x:
    case (+y, +hy):
      +n = Gr.U(l)
      +j = {At(l, two) : U32}
      +ea = {(%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Ma.Add(G.V(G.Base()), G.K(0)), n, vs, bs), Some{j}, Wd.op(Sh.Bin.add{}, G.V(G.Base()), G.K(0), n, vs, bs, Ln.Start(l, two), 0, j, hb, {==}, {==})) : {Maybe.bind(&2, U32, U32, _, i => Me.Read(bs, 0, i)) == Some{y} : Maybe<&2, U32>}; hy) :
        Fm.Eval(Fm.X(Sh.Exp.at{0, G.K(0)}), n, vs, bs, y)}
      +z = {Ov.not.zero(U32.is_eq(y, 0), y, {==}, (%En.value(Sh.Exp.at{0, G.K(0)}, n, vs, bs, y, rm, ea) : {U32.is_ne(_, 0) == False{} : Bool}; so)) : {y == 0 : U32}}
      %z : {Me.Read(bs, 0, At(l, two)) == Some{_} : Maybe<&2, U32>}
      hy

# the place of the link 87
def full.at(+l: Nat, +two: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> {U32.to_nat(U32.add(Ln.Start(l, two), U32.add(Fd.Rl(two), G.At.full()))) == Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 87n)) : Nat}:
  +p = Nat.add(Sl.Slice.links(two), 87n)
  %Gr.nat(Sl.Slice.links(two), 87n) : {U32.to_nat(U32.add(Ln.Start(l, two), _)) == Nat.add(Nat.mul(l, Sl.Slice.size(two)), p) : Nat}
  V.here(l, two, p, V.places.fit(l, two, p, hl, Sl.link.word(two, 87n, {==}), V.fits(two, ro)))

# the place of the link 88
def count.at(+l: Nat, +two: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> {U32.to_nat(U32.add(Ln.Start(l, two), U32.add(Fd.Rl(two), G.At.count()))) == Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 88n)) : Nat}:
  +p = Nat.add(Sl.Slice.links(two), 88n)
  %Gr.nat(Sl.Slice.links(two), 88n) : {U32.to_nat(U32.add(Ln.Start(l, two), _)) == Nat.add(Nat.mul(l, Sl.Slice.size(two)), p) : Nat}
  V.here(l, two, p, V.places.fit(l, two, p, hl, Sl.link.word(two, 88n, {==}), V.fits(two, ro)))

def first.at(+l: Nat, +two: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> {U32.to_nat(At(l, two)) == Nat.add(Nat.mul(l, Sl.Slice.size(two)), 0n) : Nat}:
  V.here(l, two, 0n, V.places.fit(l, two, 0n, hl, {==}, V.fits(two, ro)))

def le.zero(a: Nat, +p: Nat, +h: Gc.Le(1n, p)) -> Gc.Le(1n+Nat.add(a, 0n), Nat.add(a, p)):
  match a:
    case 0n:
      h
    case 1n++q:
      le.zero(q, p, h)

def under(+l: Nat, +two: Nat, +p: Nat, +j: U32, +h: Gc.Le(1n, p), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +e: {U32.to_nat(j) == Nat.add(Nat.mul(l, Sl.Slice.size(two)), p) : Nat}) -> Gc.Le(1n+U32.to_nat(At(l, two)), U32.to_nat(j)):
  +a = Nat.mul(l, Sl.Slice.size(two))
  %Equal.sym(Nat, U32.to_nat(At(l, two)), Nat.add(a, 0n), first.at(l, two, hl, ro)) : Gc.Le(1n+_, U32.to_nat(j))
  %Equal.sym(Nat, U32.to_nat(j), Nat.add(a, p), e) : Gc.Le(1n+Nat.add(a, 0n), _)
  le.zero(a, p, h)

def apart(+l: Nat, +two: Nat, +ps: List<&2, U32>, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> {Tt.Writes(Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), 0, At(l, two)) == False{} : Bool}:
  Wi.before(Ln.Start(l, two), Fd.Rl(two), ps, At(l, two), under(l, two, Nat.add(Sl.Slice.links(two), 87n), U32.add(Ln.Start(l, two), U32.add(Fd.Rl(two), G.At.full())), {==}, hl, ro, full.at(l, two, hl, ro)), under(l, two, Nat.add(Sl.Slice.links(two), 88n), U32.add(Ln.Start(l, two), U32.add(Fd.Rl(two), G.At.count())), {==}, hl, ro, count.at(l, two, hl, ro)))

def after(+l: Nat, +two: Nat, +ps: List<&2, U32>, +bs: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +z: Zero(l, two, bs), h: Sa.From(Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds)) -> Zero(l, two, ds):
  match h:
    case Tuple{+qs, Tuple{e, i}}:
      Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, At(l, two)), Me.Read(bs, 0, At(l, two)), Some{0}, V.same.read(bs, ds, 0, At(l, two), Pl.puts(qs, Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds, 0, At(l, two), apart(l, two, ps, hl, ro), e, i)), z)

# in what the lane sees
def seen(+l: Nat, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +z: Zero(l, two, bs), h: S.View.of(bs, l, two, v)) -> S.Control.is(v, 0, 0):
  match h:
    case Tuple{w, _}:
      Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(bs, 0, At(l, two)), Some{0}, Sc.words.at(Sl.Slice.size(two), v, bs, Ln.Start(l, two), 0n, {==}, w), z)
