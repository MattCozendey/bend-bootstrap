# The places of a stop are those that its collection asks for
# ===========================================================
#
# Halted.places and Halted.regs of lanes_now.bend say where the memory and the registers are when the first lane collects in a stop. collect.stop of Compiler/Runtime/proofs/lane_stopped.bend
# asks for Place and Fits. Here: the first gives the second.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Runtime/proofs/lane_stopped.bend as Sd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/writes.bend as Wr
import ../../Model/shared/memory.bend as Mm
import ./lanes_enter_control.bend as Cc
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def May() -> Data:
  Maybe<&2, Nt.Wd>

# the registers us, of which the first one is the register 8 of the low language and 16 of the machine, are those that Halted.regs names
def Named(+us: Words(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat) -> Data:
  Gc.And(R.Placed(us, R.Places{start, lim, o}), Gc.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{gaps}} : May()}, Gc.And({Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{base}} : May()}, {Nt.Wds.get(us, 12n) == Some{Nt.Wd.adr{z}} : May()})))

def high(ks: Spots(), +o: Nat, h: Ap.Within(ks, 32n, o)) -> Sh.High(ks):
  match ks:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      ((+l, _), r) = h
      (K.le.trans(4n, 32n, a, {==}, l), high(rest, o, r))

def outside(ks: Spots(), +o: Nat, +most: Nat, h: Ap.Within(ks, 32n, o)) -> W.Outside(ks, o, most):
  match ks:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      ((_, +l), r) = h
      (Inl{l}, outside(rest, o, most, r))

# the first word of the watched frames
def First(+base: Nat) -> Nat:
  Nat.sub(base, S.Watch.words())

def first.back(+base: Nat, +h: Gc.Le(Nat.add(4n, S.Watch.words()), base)) -> {Nat.add(Rl.Watch.back(), First(base)) == base : Nat}:
  K.le.sub(S.Watch.words(), base, K.le.trans(S.Watch.words(), Nat.add(4n, S.Watch.words()), base, L.le.up(4n, S.Watch.words()), h))

def first.four(+base: Nat, +h: Gc.Le(Nat.add(4n, S.Watch.words()), base)) -> Gc.Le(4n, First(base)):
  L.le.less(S.Watch.words(), 4n, First(base), (%Equal.sym(Nat, Nat.add(S.Watch.words(), First(base)), base, first.back(base, h)) : Gc.Le(Nat.add(S.Watch.words(), 4n), _); (%K.add.comm(4n, S.Watch.words()) : Gc.Le(_, base); h)))

# LEMMA: what collect.stop asks for of the places, with the watched frames at First(base)
def place(+y: Rt.Layout, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, r: Gc.Regs, +us: Words(), +most: Nat, h: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r), +n: Named(us, start, lim, base, o, z, gaps)) ->
  Sd.Place(y, start, lim, o, z, gaps, shown, us, First(base), most):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      (_, (_, ((+b4, (+bs, (+so, (+os, (+sl, (+oz, _)))))), ((+cs, +wi), +ap)))) = h
      (+pl, (+g6, (+g11, +g12))) = n
      +eb = {Equal.sym(Nat, Nat.add(Rl.Watch.back(), First(base)), base, first.back(base, b4)) : {base == Nat.add(Rl.Watch.back(), First(base)) : Nat}}
      +bo = {K.le.trans(base, Rt.Layout.start(y), o, bs, so) : Gc.Le(base, o)}
      ((pl, (g6, ((%eb : {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{_}} : May()}; g11), g12))),
        ((first.four(base, b4), ((%eb : Gc.Le(_, o); bo), (os, (sl, K.le.trans(o, Nat.add(Rt.Layout.spare(y), o), z, L.le.up(Rt.Layout.spare(y), o), oz))))), ((cs, high(shown, o, wi)), (ap, outside(shown, o, most, wi)))))

# LEMMA: and of the cells, with the registers that the stop leaves
def fits(+y: Rt.Layout, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, r: Gc.Regs, h: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r)) ->
  Hp.Ex(Nat, hp0 => Hp.Ex(Nat, l => Hp.Ex(Nat, top0 => Hp.Ex(Nat, end => Hp.Ex(Nt.Wd, next => Hp.Ex(Nat, hp => Hp.Ex(Nat, top => Gc.And({r == Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Gc.Regs}, Sd.Fits(y, start, lim, o, z, gaps, hp0, l, top0, end, next, news, olds, hp, top))))))))):
  match r:
    case Gc.Regs{+hp0, +l, +from, +to, +top0, +full, +end, +next}:
      ((+ef, (+et, +eu)), ((+hp, (+top, +f)), _)) = h
      (hp0, (l, (top0, (end, (next, (hp, (top, ((%Equal.sym(Nt.Wd, from, Nt.Wd.adr{o}, ef) : {Gc.Regs{hp0, l, _, to, top0, full, end, next} == Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Gc.Regs};
        %Equal.sym(Nt.Wd, to, Nt.Wd.adr{0n}, et) : {Gc.Regs{hp0, l, Nt.Wd.adr{o}, _, top0, full, end, next} == Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Gc.Regs};
        %Equal.sym(Nat, full, 0n, eu) : {Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, _, end, next} == Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Gc.Regs}; {==}), f))))))))

# The registers
# -------------

# those registers, where a word that nothing is said of may be anything
def Us(+start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat) -> Words():
  +x = {Nt.Wd.raw{Nil{}} : Nt.Wd}
  [x, x, x, x, Nt.Wd.adr{start}, Nt.Wd.adr{o}, Nt.Wd.num{gaps}, x, x, Nt.Wd.adr{lim}, x, Nt.Wd.adr{base}, Nt.Wd.adr{z}]

def named(+start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat) -> Named(Us(start, lim, base, o, z, gaps), start, lim, base, o, z, gaps):
  (({==}, ({==}, {==})), ({==}, ({==}, {==})))

# the word i of the machine is some word
def there(+n: Lr.Nums, +v: Mm.Buffers, +a: Nat, +h: Cc.Size(v, a), +i: Nat, +j: Nat, +le: Gc.Le(2n+j, 128n), +e0: {Gr.U(j) == Ls.At(i) : U32}, +e1: {Gr.U(1n+j) == U32.add(Ls.At(i), 1) : U32}) -> Ls.Has(n, Nt.Wd.raw{Nil{}}, v, 0, i):
  +far = {K.le.trans(2n+j, 128n, Nat.add(128n, a), le, K.le.add(128n, a)) : Gc.Le(2n+j, Nat.add(128n, a))}
  Rf.has.raw.nil(n, v, 0, i, (%e0 : Wr.In(v, 0, _); Cc.in.slice(v, a, j, K.le.trans(1n+j, 2n+j, Nat.add(128n, a), L.le.up(1n, 1n+j), far), h)), (%e1 : Wr.In(v, 0, _); Cc.in.slice(v, a, 1n+j, far, h)))

# LEMMA: the machine has these registers in a stop
def regs(+n: Lr.Nums, +v: Mm.Buffers, +a: Nat, +size: Cc.Size(v, a), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, h: N.Halted.regs(n, v, start, lim, base, o, z, gaps, r)) ->
  Gc.And(Ls.Words(Gc.Regs.words(r), n, v, 0, 8n), Ls.Words(Us(start, lim, base, o, z, gaps), n, v, 0, 16n)):
  (rs, (h20, (h21, (h22, (h25, (h27, h28)))))) = h
  (rs, (there(n, v, a, size, 16n, 32n, {==}, {==}, {==}), (there(n, v, a, size, 17n, 34n, {==}, {==}, {==}), (there(n, v, a, size, 18n, 36n, {==}, {==}, {==}), (there(n, v, a, size, 19n, 38n, {==}, {==}, {==}), (h20, (h21, (h22, (there(n, v, a, size, 23n, 46n, {==}, {==}, {==}), (there(n, v, a, size, 24n, 48n, {==}, {==}, {==}), (h25, (there(n, v, a, size, 26n, 52n, {==}, {==}, {==}), (h27, (h28, Unit{}))))))))))))))

# More words that stay
# --------------------

def within.app(qs: Spots(), +ks: Spots(), +lo: Nat, +lo2: Nat, +hi: Nat, +le: Gc.Le(lo, lo2), h: Ap.Within(qs, lo2, hi), g: Ap.Within(ks, lo, hi)) -> Ap.Within(Kp.app(qs, ks), lo, hi):
  match qs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{l, e}, r}:
      ((K.le.trans(lo, lo2, a, le, l), e), within.app(rest, ks, lo, lo2, hi, le, r, g))

def apart.app(qs: Spots(), +ks: Spots(), +w: Nat, +n: Nat, +lo: Nat, +hi: Nat, +e: Gc.Le(Nat.add(n, w), lo), h: Ap.Within(qs, lo, hi), g: Hp.Spots.apart(ks, w, n)) -> Hp.Spots.apart(Kp.app(qs, ks), w, n):
  match qs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{l, _}, r}:
      (Inl{K.le.trans(Nat.add(n, w), lo, a, e, l)}, apart.app(rest, ks, w, n, lo, hi, e, r, g))

# LEMMA: any words qs before the old space of the stop may be among the shown cells, as those of a checkpoint
def places.more(+qs: Spots(), +y: Rt.Layout, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, r: Gc.Regs, +cq: Sh.Cells(qs), +wq: Ap.Within(qs, base, o), h: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r)) ->
  N.Halted.places(y, Kp.app(qs, shown), news, olds, start, lim, base, o, z, gaps, r):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      (rs, (fi, ((+b4, os), ((cs, wi), ap)))) = h
      (rs, (fi, ((b4, os), ((Sh.cells.app(qs, shown, cq, cs), within.app(qs, shown, 32n, base, o, K.le.trans(32n, Nat.add(4n, S.Watch.words()), base, {==}, b4), wq, wi)),
        apart.app(qs, shown, First(base), S.Watch.words(), base, o, L.le.eq(Nat.add(S.Watch.words(), First(base)), base, first.back(base, b4)), wq, ap)))))
