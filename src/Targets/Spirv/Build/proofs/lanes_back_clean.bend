# The first lane is back: its memory starts again
# ================================================
#
# Clean of ../../Machine/group.bend in the last pass of the way back (lanes_back_last.bend run), and then Top. LEMMA clean: the registers are those of a lane with no cell (N.Space.clean). g: the buffers before Clean.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_begin.bend as Bg
import ./lanes_enter_control.bend as Ec
import ./lanes_back_last.bend as La

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

def Rel(+two: Nat) -> U32:
  Gr.U(Sl.Slice.links(two))

# Words below 64
# --------------

# the first 64 words of g are those of v
def Low64(+v: Mm.Buffers, +g: Mm.Buffers) -> Type:
  @+y: Nat -> Li.Le(1n+y, 64n) -> {Me.Read(g, 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : MU()}

# two words, the halves of the word i of 64 bits
def Same2(+v: Mm.Buffers, +g: Mm.Buffers, +i: Nat) -> Data:
  K.P2({Me.Read(g, 0, Ls.At(i)) == Me.Read(v, 0, Ls.At(i)) : MU()}, {Me.Read(g, 0, U32.add(Ls.At(i), 1)) == Me.Read(v, 0, U32.add(Ls.At(i), 1)) : MU()})

def same2(+p: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, r, v), +i: Nat, +le: Gc.Le(1n+i, 32n)) -> Same2(v, La.Placed(p, two, a, r, v), i):
  +g = La.Placed(p, two, a, r, v)
  +h = Ec.halves(i, le)
  ((%Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {Me.Read(g, 0, _) == Me.Read(v, 0, _) : MU()}; La.low(p, two, a, r, v, hm, Nat.double(i), K.le.trans(1n+Nat.double(i), 2n+Nat.double(i), 64n, K.le.right(1n, 1n+Nat.double(i)), h))),
    (%Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), Ec.one(i)) : {Me.Read(g, 0, _) == Me.Read(v, 0, _) : MU()}; La.low(p, two, a, r, v, hm, 1n+Nat.double(i), h)))

def has(+n: Lr.Nums, +w: Nt.Wd, +v: Mm.Buffers, +g: Mm.Buffers, +i: Nat, s: Same2(v, g, i), h: Ls.Has(n, w, v, 0, i)) -> Ls.Has(n, w, g, 0, i):
  (e1, e2) = s
  (+lo, (+hi, (r, (a, b)))) = h
  (lo, (hi, (r, (Equal.trans(MU(), Me.Read(g, 0, Ls.At(i)), Me.Read(v, 0, Ls.At(i)), Some{lo}, e1, a), Equal.trans(MU(), Me.Read(g, 0, U32.add(Ls.At(i), 1)), Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{hi}, e2, b)))))

def adr(+v: Mm.Buffers, +g: Mm.Buffers, +i: Nat, +a: Nat, s: Same2(v, g, i), h: Cc.Adr(v, i, a)) -> Cc.Adr(g, i, a):
  (e1, e2) = s
  (x, y) = h
  (Equal.trans(MU(), Me.Read(g, 0, Ls.At(i)), Me.Read(v, 0, Ls.At(i)), Some{Cd.Low8(a)}, e1, x), Equal.trans(MU(), Me.Read(g, 0, U32.add(Ls.At(i), 1)), Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{0}, e2, y))

def word(+p: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, r, v), +y: Nat, +ly: Li.Le(1n+y, 64n), +x: U32, h: Cc.Read(v, Gr.U(y), x)) -> Cc.Read(La.Placed(p, two, a, r, v), Gr.U(y), x):
  Equal.trans(MU(), Me.Read(La.Placed(p, two, a, r, v), 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)), Some{x}, La.low(p, two, a, r, v, hm, y, ly), h)

# LEMMA idle: what the state says of a lane that does nothing (N.Space.idle) is so of g too
def idle(+p: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, r, v), +n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, h: Cc.Idle(n, v, start, lim, base, old, end, next)) -> Cc.Idle(n, La.Placed(p, two, a, r, v), start, lim, base, old, end, next):
  ((h1, (h2, (h3, (h4, h5)))), (h6, (h7, (g1, (g2, (g3, (g4, (g5, g6)))))))) = h
  +g = La.Placed(p, two, a, r, v)
  ((adr(v, g, 20n, start, same2(p, two, a, r, v, hm, 20n, {==}), h1), (adr(v, g, 25n, lim, same2(p, two, a, r, v, hm, 25n, {==}), h2), (adr(v, g, 27n, base, same2(p, two, a, r, v, hm, 27n, {==}), h3), (adr(v, g, 21n, old, same2(p, two, a, r, v, hm, 21n, {==}), h4), adr(v, g, 14n, end, same2(p, two, a, r, v, hm, 14n, {==}), h5))))),
    (has(n, next, v, g, 15n, same2(p, two, a, r, v, hm, 15n, {==}), h6), (has(n, Nt.Wd.num{0n}, v, g, 22n, same2(p, two, a, r, v, hm, 22n, {==}), h7),
      (word(p, two, a, r, v, hm, 17n, {==}, 0, g1), (word(p, two, a, r, v, hm, 19n, {==}, 0, g2), (word(p, two, a, r, v, hm, 21n, {==}, 0, g3), (word(p, two, a, r, v, hm, 23n, {==}, 0, g4), (word(p, two, a, r, v, hm, 25n, {==}, 0, g5), word(p, two, a, r, v, hm, 27n, {==}, 0, g6)))))))))

# Clean
# -----

def Stores(+two: Nat, +start: Nat, +lim: Nat, +old: Nat) -> St.Stores():
  Bg.Cleaned(start, lim, old, Rel(two))

def Cleaned(+two: Nat, +start: Nat, +lim: Nat, +old: Nat, +g: Mm.Buffers) -> Mm.Buffers:
  St.After(Stores(two, start, lim, old), g)

# the word j of the slice behind the links
def link(+two: Nat, +j: Nat) -> {U32.add(Rel(two), Gr.U(j)) == Gr.U(Po.L(two, j)) : U32}:
  Gr.add.nat(Sl.Slice.links(two), j)

def link.in(+two: Nat, +j: Nat, +lj: Li.Le(1n+j, 128n), +g: Mm.Buffers, +sl: Po.Slice(two, g)) -> W.In(g, 0, U32.add(Rel(two), Gr.U(j))):
  %Equal.sym(U32, U32.add(Rel(two), Gr.U(j)), Gr.U(Po.L(two, j)), link(two, j)) : W.In(g, 0, _)
  Po.slice.in(two, g, sl, Po.L(two, j), Po.link.lt(two, j, lj))

def low.in(+two: Nat, +y: Nat, +ly: Li.Le(1n+y, 128n), +g: Mm.Buffers, +sl: Po.Slice(two, g)) -> W.In(g, 0, Gr.U(y)):
  Po.slice.in(two, g, sl, y, Po.low.in(two, y, ly))

def there(+two: Nat, +start: Nat, +lim: Nat, +old: Nat, +g: Mm.Buffers, +sl: Po.Slice(two, g)) -> St.There(Stores(two, start, lim, old), g):
  (low.in(two, 26n, {==}, g, sl), (low.in(two, 22n, {==}, g, sl), (low.in(two, 24n, {==}, g, sl), (low.in(two, 20n, {==}, g, sl), (low.in(two, 56n, {==}, g, sl), (low.in(two, 42n, {==}, g, sl),
    (link.in(two, 97n, {==}, g, sl), (link.in(two, 96n, {==}, g, sl), (low.in(two, 18n, {==}, g, sl), (low.in(two, 16n, {==}, g, sl), Unit{}))))))))))

# a link is behind the registers
def behind(+two: Nat, +j: Nat, +lj: Li.Le(1n+j, 128n), +fs: Pc.Fits(Sl.Slice.size(two))) -> {U32.is_le(64, U32.add(Rel(two), Gr.U(j))) == True{} : Bool}:
  %Equal.sym(U32, U32.add(Rel(two), Gr.U(j)), Gr.U(Po.L(two, j)), link(two, j)) : {U32.is_le(64, _) == True{} : Bool}
  Pk.le.word(64n, Po.L(two, j), {==}, Po.fits(two, fs, Po.L(two, j), Po.link.lt(two, j, lj)), Li.lin([two, j], Nil{}, Li.Ex.k{64n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, {==}))

# the variables behind Clean
def Vars(+two: Nat, +old: Nat, +vs: Vals()) -> Vals():
  Le.Puts(Cc.Frozen.vars(Cd.Low8(old), Cc.Known(Rel(two))), vs)

def size(+two: Nat, +g: Mm.Buffers, h: Po.Slice(two, g)) -> Pc.Fits(Sl.Slice.size(two)):
  (_, (_, (_, (_, f)))) = h
  f

# LEMMA clean. k: the words that are left free behind the old space (G.Slack)
def clean(+n: Lr.Nums, +two: Nat, +k: Nat, +vs: Vals(), +g: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +rv: Le.Room(vs), +hr: S.Vars.has(vs, G.Rel(), Rel(two)), +sl: Po.Slice(two, g), +ek: {Cd.Low8(k) == Cc.Slack8() : U32}, +ls: Cc.Lows(k, start, lim, base, old, end), +id: Cc.Idle(n, g, start, lim, base, old, end, next)) ->
  K.P2({Me.Code.run(G.Clean(), 0, 0, 0, vs, g) == Some{Me.St{Vars(two, old, vs), Cleaned(two, start, lim, old, g)}} : Maybe<&2, Me.St>}, S.Space.at(n, Cleaned(two, start, lim, old, g), Shw.Space.empty(k, start, lim, base, old, end, next))):
  +t = {there(two, start, lim, old, g, sl) : St.There(Stores(two, start, lim, old), g)}
  +fs = {size(two, g, sl) : Pc.Fits(Sl.Slice.size(two))}
  +c = {behind(two, 97n, {==}, fs) : {U32.is_le(64, U32.add(Rel(two), G.At.copy())) == True{} : Bool}}
  +f = {behind(two, 96n, {==}, fs) : {U32.is_le(64, U32.add(Rel(two), G.At.follow())) == True{} : Bool}}
  +self = {Le.selfs(Cc.Known(Rel(two)), vs, (hr, Unit{})) : {Le.Puts(Cc.Known(Rel(two)), vs) == vs : Vals()}}
  ((%self : {Me.Code.run(G.Clean(), 0, 0, 0, _, g) == Some{Me.St{Vars(two, old, vs), Cleaned(two, start, lim, old, g)}} : Maybe<&2, Me.St>}; Bg.clean.idle(n, 0, vs, g, Rel(two), start, lim, old, rv, t, c, f, Bg.idle.start(n, g, start, lim, base, old, end, next, id))),
    Cc.clean.space(n, g, Rel(two), k, start, lim, base, old, end, next, t, c, f, ek, ls, id))
