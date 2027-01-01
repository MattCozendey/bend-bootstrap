# LAW Inside.law: a turn that stays in its call
# =============================================
#
# For the kinds plain, arrays, bulk, pushes and inner of ./lanes_lane.bend. The lane makes one pass and is in the call that it was in: the tasks a and the cells stay, and only the number of its turns grows by one
# (LEMMA steps of ./lanes_inside_step.bend). A jump of the machine to the next call without a word of the lane (Goes is 0 there) is none of these.
#
#   Next        the number of the first lane behind this pass
#   Behind      what the lane has in its variables then: it works on, or its loop has ended. A turn that ends the program, or asks, leaves a status, and then there is no Sound
#   Inside.law  L.Turn.law for the five kinds

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_stays.bend as Ls
import ./lanes_sizes_on.bend as Sz
import ./lanes_next_call.bend as Nx
import ./lanes_inside_count.bend as Co

# The kinds
# ---------

def Among(q: L.Deed) -> Bool:
  match q:
    case L.Deed.plain{}:
      True{}
    case L.Deed.arrays{}:
      True{}
    case L.Deed.bulk{}:
      True{}
    case L.Deed.pushes{}:
      True{}
    case L.Deed.inner{}:
      True{}
    case _:
      False{}

# The words of this file
# ----------------------

def Tn(+h: L.Here) -> N.Turn:
  L.Here.t(h)

def Wide(+h: L.Here) -> Data:
  Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h)))

def Saves(+h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  {L.Does(L.Save.code(), L.Here.n(h), x) == Some{u} : Maybe<&2, Me.St>}

# what the lane has in its variables, when it works
def Works(+h: L.Here, +x: Me.St) -> Data:
  Gc.And(L.Var(x, G.Stage(), 0), Gc.And(L.Var(x, Ma.Run(), 1), Gc.And(L.Knows(h, x), Gc.And(L.Watches(L.Here.n(h), x), L.Busy(h, x)))))

def Opened(+h: L.Here, +i: N.Far, +a: S.All, +u: Mm.Buffers) -> Data:
  L.Open.far(Some{i}, Tn(h), L.Here.l(h), L.Here.w0(h), a, u)

def Seen(+h: L.Here, +a: S.All, +u: Mm.Buffers) -> S.All:
  We.Seen(L.Here.two(h), a, u)

def Left(+h: L.Here, +i: N.Far) -> Nat:
  We.Left(L.Here.most(h), i)

def Went(moved: Bool, +h: L.Here, +b: S.All, +j: N.Far, +w: Mm.Buffers) -> Data:
  L.Went.now(moved, Tn(h), L.Here.l(h), Seen(h, L.Here.a(h), L.Here.now(h)), Left(h, L.Here.j(h)), L.Here.now(h), Seen(h, b, w), Left(h, j), w)

# what is known of the state before the pass, but for its meaning, which can be used once
def Old(+h: L.Here, +a: S.All, +i: N.Far, +u: Mm.Buffers) -> Data:
  Gc.And(Opened(h, i, a, u), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), u), Gc.And(Bo.Sizes(L.Here.bs(h), u), Gc.And(We.Near(L.Here.most(h), i), Went(False{}, h, a, i, u)))))

# The pass
# --------

# one turn more since the call, or one turn less before it. A lane from 1 on says nothing of the first one
def Next(l: Nat, i: N.Far) -> N.Far:
  match l i:
    case 0n N.Far.on{+ag, +j, _}:
      N.Far.on{ag, 1n+j, False{}}
    case 0n N.Far.gathers{+j, _}:
      N.Far.gathers{1n+j, False{}}
    case 0n N.Far.to{0n}:
      N.Far.on{False{}, 1n, False{}}
    case 0n N.Far.to{1n+(+j)}:
      N.Far.to{j}
    case 1n+_ i:
      i

def Behind(+h: L.Here, +y: Me.St) -> Data:
  Gc.And(Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)), Gc.Alt(Works(h, y), L.Stopped(L.Here.n(h), y)))

# THE LAW
def Inside.law() -> Type:
  @+q: L.Deed -> {Among(q) == True{} : Bool} -> L.Turn.law(q)

# What stays in the buffers
# -------------------------

def Vs() -> Data:
  List<&2, U32>

def room(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, k: L.Known(h, Me.St{vs, bs})) -> Le.Room(vs):
  (_, (_, (_, (_, e)))) = k
  T.room(vs, Equal.trans(Nat, List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), Nat.add(U32.to_nat(G.Vars()), 2n), e, Sz.vars.long(L.Here.d(h))))

def fixed(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, k: L.Known(h, Me.St{vs, bs})) -> L.Holds(L.Fixed.code(), L.Here.n(h), Me.St{vs, bs}):
  (a, _) = k
  a

def facts(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +k: L.Known(h, Me.St{vs, bs})) -> Sz.Facts(L.Here.n(h), vs, bs):
  Ls.split(L.Fixed.code(), L.Here.n(h), vs, bs, room(h, vs, bs, k), {==}, fixed(h, vs, bs, k))

# as sizes of ./lanes_sizes_on.bend. Of the variables behind the pass only Known is asked: with a status there is no more
def sizes(+h: L.Here, x: Me.St, y: Me.St, u: Me.St, z: Me.St, +le: Wide(h), +kx: L.Known(h, x), +ky: L.Known(h, y), +p: L.Pass(L.Here.n(h), x, y), +su: Saves(h, x, u), +sz: Saves(h, y, z), +f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(u))) ->
  Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(z)), Bo.Sizes(C.St.bs(u), C.St.bs(z))):
  match x y u z kx ky p su sz f:
    case Me.St{+vs, +bs} Me.St{+ws, +cs} Me.St{+us, +ds} Me.St{+zs, +es} +kx1 +ky1 +p1 +su1 +sz1 +f1:
      Sz.all(L.Here.d(h), L.Here.l(h), L.Here.two(h), M.Turn.w(Tn(h)), vs, bs, ws, cs, us, ds, zs, es, le, facts(h, vs, bs, kx1), facts(h, ws, cs, ky1), p1, su1, sz1, f1)

# The state behind the pass
# -------------------------

def walked(moved: Bool, l: Nat, i: N.Far) -> L.Walked(moved, l, Next(l, i)):
  match moved l i:
    case True{} 0n N.Far.on{_, _, _}:
      {==}
    case True{} 0n N.Far.gathers{_, _}:
      {==}
    case True{} 0n N.Far.to{0n}:
      {==}
    case True{} 0n N.Far.to{1n+_}:
      Unit{}
    case True{} 1n+_ _:
      Unit{}
    case False{} _ _:
      Unit{}

def went.now(moved: Bool, +h: L.Here, +b: S.All, +j: N.Far, +w: Mm.Buffers, k: Went(True{}, h, b, j, w)) -> Went(moved, h, b, j, w):
  match moved:
    case True{}:
      k
    case False{}:
      Inl{k}

# all that is known of it, but for its meaning
def New(moved: Bool, +h: L.Here, +y: Me.St, +z: Me.St, +a: S.All, +j: N.Far) -> Data:
  Gc.And(Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)), Gc.And(Saves(h, y, z), Gc.And(Opened(h, j, a, C.St.bs(z)), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(z)), Gc.And(Bo.Sizes(L.Here.bs(h), C.St.bs(z)),
    Gc.And(Gc.And(We.Near(L.Here.most(h), j), L.Walked(moved, L.Here.l(h), j)), Went(moved, h, a, j, C.St.bs(z))))))))

def new(+moved: Bool, +h: L.Here, +y: Me.St, +u: Me.St, +z: Me.St, +a: S.All, +i: N.Far, +k: Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)), +sv: Saves(h, y, z), +op: Opened(h, Next(L.Here.l(h), i), a, C.St.bs(z)), +on: S.All.once(a), +sm: Co.Same(L.Here.two(h), a, C.St.bs(u), C.St.bs(z)),
  +ne: We.Near(L.Here.most(h), Next(L.Here.l(h), i)), +tu: Co.Turns(L.Here.l(h), Left(h, i), Left(h, Next(L.Here.l(h), i))), f: Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(z)), Bo.Sizes(C.St.bs(u), C.St.bs(z))), +old: Old(h, a, i, C.St.bs(u))) -> New(moved, h, y, z, a, Next(L.Here.l(h), i)):
  (+fi, +sz) = f
  (_, (_, (+s0, (_, +we)))) = old
  +j = {Next(L.Here.l(h), i) : N.Far}
  (k, (sv, (op, (fi, (Nx.sizes(L.Here.bs(h), C.St.bs(u), C.St.bs(z), s0, sz), ((ne, walked(moved, L.Here.l(h), i)),
    went.now(moved, h, a, j, C.St.bs(z), Nx.went(False{}, L.Here.l(h), Tn(h), Seen(h, L.Here.a(h), L.Here.now(h)), Left(h, L.Here.j(h)), L.Here.now(h), Seen(h, a, C.St.bs(u)), Left(h, i), C.St.bs(u), Seen(h, a, C.St.bs(z)), Left(h, j), C.St.bs(z), we,
      Co.step(L.Here.l(h), Tn(h), a, Left(h, i), Left(h, j), C.St.bs(u), C.St.bs(z), on, sm, tu)))))))))

def saved(+moved: Bool, +h: L.Here, +y: Me.St, +z: Me.St, +a: S.All, +j: N.Far, me: N.Means(Tn(h), a), n: New(moved, h, y, z, a, j)) -> L.Saved(moved, h, y):
  (k, (sv, (op, (fi, (sz, (nw, we)))))) = n
  (k, (z, (sv, (a, (j, (me, (op, (fi, (sz, (nw, we))))))))))

def known.of(+h: L.Here, +x: Me.St, w: Works(h, x)) -> L.Known(h, x):
  (_, (_, ((k, _), _))) = w
  k
