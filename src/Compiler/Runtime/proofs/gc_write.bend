# collector: writes, registers and new cells
# ==========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_ops.bend as O
import ../../../Shared/proofs/nums.bend as Nu

# Cells between two addresses
# ---------------------------

def fit.le(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> Sp.Le(lo, hi):
  match ps h:
    case Nil{} h0:
      h0
    case Con{Sp.Spot{+a, +n}, rest} Tuple{_, Tuple{le, t}}:
      L.lin([lo, a, n, hi], L.V{0n}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (fit.le(rest, lo, a, t), (le, Unit{})), {==})

# the cells fit up to a higher address
def fit.up(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +top: Nat, h: Sp.Spots.fit(ps, lo, hi), le: Sp.Le(hi, top)) -> Sp.Spots.fit(ps, lo, top):
  match ps h:
    case Nil{} h0:
      K.le.trans(lo, hi, top, h0, le)
    case Con{Sp.Spot{+a, +n}, _} Tuple{some, Tuple{g, t}}:
      (some, (K.le.trans(Nat.add(n, a), hi, top, g, le), t))

def has.fit(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, h: Sp.Spots.fit(ps, lo, hi), g: Sp.Spots.has(ps, a, k)) ->
  Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi))):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+b, +j}, +rest} Tuple{some, Tuple{le, t}} Inl{Tuple{e, f}}:
      %e : Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(lo, _), Sp.Le(Nat.add(k, _), hi)))
      %f : Sp.And(Sp.Le(1n, _), Sp.And(Sp.Le(lo, b), Sp.Le(Nat.add(_, b), hi)))
      (some, (fit.le(rest, lo, b, t), le))
    case Con{Sp.Spot{+b, +j}, rest} Tuple{_, Tuple{+le, t}} Inr{g0}:
      has.fit(rest, lo, hi, a, k, fit.up(rest, lo, b, hi, t, L.lin([j, b, hi], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==})), g0)

def has.end(+ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, h: Sp.Spots.fit(ps, lo, hi), g: Sp.Spots.has(ps, a, k)) -> Sp.Le(Nat.add(k, a), hi):
  L.snd(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi), L.snd(Sp.Le(1n, k), Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)), has.fit(ps, lo, hi, a, k, h, g)))

def has.start(+ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, h: Sp.Spots.fit(ps, lo, hi), g: Sp.Spots.has(ps, a, k)) -> Sp.Le(lo, a):
  L.fst(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi), L.snd(Sp.Le(1n, k), Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)), has.fit(ps, lo, hi, a, k, h, g)))

# its first word is below hi
def has.below(+ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, +h: Sp.Spots.fit(ps, lo, hi), +g: Sp.Spots.has(ps, a, k)) -> Sp.Le(1n+a, hi):
  K.le.trans(1n+a, Nat.add(k, a), hi, L.le.right(1n, k, a, L.fst(Sp.Le(1n, k), Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)), has.fit(ps, lo, hi, a, k, h, g))), has.end(ps, lo, hi, a, k, h, g))

def Hp.apart.below(ps, lo, hi, fit, a, n, le):
  match ps fit:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{_, Tuple{_, +t}}:
      (Inl{K.le.trans(Nat.add(n, a), lo, b, le, fit.le(rest, lo, b, t))}, Hp.apart.below(rest, lo, b, t, a, n, le))

def Hp.apart.above(ps, lo, hi, fit, a, n, le):
  match ps fit:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{_, Tuple{+g, +t}}:
      (Inr{K.le.trans(Nat.add(k, b), hi, a, g, le)}, Hp.apart.above(rest, lo, b, t, a, n,
        L.lin([k, b, hi, a], L.V{1n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (g, (le, Unit{})), {==})))

# The old space
# -------------
#
# What Spots.aged says of cells, as Spots.fit says it of a list without a mark. b is the
# address of the young ones.

def aged.le(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b)) -> Sp.Le(lo, hi):
  match ps h:
    case Nil{} Tuple{_, e}:
      e
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{_, Tuple{e, f}}:
      K.le.trans(lo, a, hi, fit.le(rest, lo, a, f), e)
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{e, f}:
      K.le.trans(lo, a, hi, aged.le(rest, lo, a, b, f), K.le.trans(a, Nat.add(1n+n, a), hi, L.le.up(1n+n, a), e))

# the young ones start between lo and hi
def aged.from(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b)) -> Sp.And(Sp.Le(lo, b), Sp.Le(b, hi)):
  match ps h:
    case Nil{} Tuple{+g, e}:
      %Equal.sym(Nat, b, lo, g) : Sp.And(Sp.Le(lo, _), Sp.Le(_, hi))
      (K.le.refl(lo), e)
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{+g, Tuple{e, f}}:
      %Equal.sym(Nat, b, a, g) : Sp.And(Sp.Le(lo, _), Sp.Le(_, hi))
      (fit.le(rest, lo, a, f), e)
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{e, f}:
      +r = aged.from(rest, lo, a, b, f)
      (L.fst(Sp.Le(lo, b), Sp.Le(b, a), r), K.le.trans(b, a, hi, L.snd(Sp.Le(lo, b), Sp.Le(b, a), r), K.le.trans(a, Nat.add(1n+n, a), hi, L.le.up(1n+n, a), e)))

def aged.up(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, +top: Nat, h: Sp.Spots.aged(ps, lo, hi, b), +t: Sp.Le(hi, top)) -> Sp.Spots.aged(ps, lo, top, b):
  match ps h:
    case Nil{} Tuple{g, e}:
      (g, K.le.trans(lo, hi, top, e, t))
    case Con{Sp.Spot{+a, 0n}, _} Tuple{g, Tuple{e, f}}:
      (g, (K.le.trans(a, hi, top, e, t), f))
    case Con{Sp.Spot{+a, 1n+(+n)}, _} Tuple{e, f}:
      (K.le.trans(Nat.add(1n+n, a), hi, top, e, t), f)

# a new cell, which is young
def aged.con(+ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, +a: Nat, k: Nat, some: Sp.Le(1n, k), h: Sp.Spots.aged(ps, lo, a, b), e: Sp.Le(Nat.add(k, a), hi)) -> Sp.Spots.aged(Con{Sp.Spot{a, k}, ps}, lo, hi, b):
  match k:
    case 0n:
      K.ff(Sp.Spots.aged(Con{Sp.Spot{a, 0n}, ps}, lo, hi, b), some)
    case 1n+_:
      (e, h)

# a list of new cells
def aged.app(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +mid: Nat, +base: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.fit(ks, base, hi), +g: Sp.Spots.aged(ps, lo, mid, b), +t: Sp.Le(mid, base)) -> Sp.Spots.aged(Kp.app(ks, ps), lo, hi, b):
  match ks h:
    case Nil{} e:
      aged.up(ps, lo, mid, b, hi, g, K.le.trans(mid, base, hi, t, e))
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{some, Tuple{e, f}}:
      aged.con(Kp.app(rest, ps), lo, hi, b, a, k, some, aged.app(rest, ps, lo, mid, base, a, b, f, g, t), e)

# where a cell lies
def has.up(+ps: List<&2, Sp.Spot>, +lo: Nat, +mid: Nat, +hi: Nat, +a: Nat, +k: Nat, +h: Sp.Spots.fit(ps, lo, mid), +g: Sp.Spots.has(ps, a, k), t: Sp.Le(mid, hi)) -> Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)):
  (has.start(ps, lo, mid, a, k, h, g), K.le.trans(Nat.add(k, a), mid, hi, has.end(ps, lo, mid, a, k, h, g), t))

def aged.has(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, +a: Nat, +k: Nat, +some: Sp.Le(1n, k), h: Sp.Spots.aged(ps, lo, hi, b), g: Sp.Spots.has(ps, a, k)) -> Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, 0n}, _} _ Inl{Tuple{_, e}}:
      K.ff(Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)), (%Equal.sym(Nat, 0n, k, e) : Sp.Le(1n, _); some : Sp.Le(1n, 0n)))
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{_, Tuple{e, f}} Inr{t}:
      has.up(rest, lo, c, hi, a, k, f, t, e)
    case Con{Sp.Spot{+c, 1n+(+n)}, +rest} Tuple{e, f} Inl{Tuple{i, j}}:
      %i : Sp.And(Sp.Le(lo, _), Sp.Le(Nat.add(k, _), hi))
      %j : Sp.And(Sp.Le(lo, c), Sp.Le(Nat.add(_, c), hi))
      (aged.le(rest, lo, c, b, f), e)
    case Con{Sp.Spot{+c, 1n+(+n)}, +rest} Tuple{+e, f} Inr{t}:
      +r = aged.has(rest, lo, c, b, a, k, some, f, t)
      (L.fst(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), c), r), K.le.trans(Nat.add(k, a), c, hi, L.snd(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), c), r), K.le.trans(c, Nat.add(1n+n, c), hi, L.le.up(1n+n, c), e)))

def mark.below(+ps: List<&2, Sp.Spot>, +lo: Nat, +c: Nat, +f: Sp.Spots.fit(ps, lo, c), +a: Nat, +n: Nat, +t: Sp.Le(Nat.add(n, a), lo)) -> Hp.Spots.apart(Con{Sp.Spot{c, 0n}, ps}, a, n):
  (Inl{K.le.trans(Nat.add(n, a), lo, c, t, fit.le(ps, lo, c, f))}, Hp.apart.below(ps, lo, c, f, a, n, t))

def next.below(+ps: List<&2, Sp.Spot>, +lo: Nat, +c: Nat, +k: Nat, +b: Nat, +f: Sp.Spots.aged(ps, lo, c, b), +a: Nat, +n: Nat, +t: Sp.Le(Nat.add(n, a), lo), ih: Sp.Spots.aged(ps, lo, c, b) -> Hp.Spots.apart(ps, a, n)) -> Hp.Spots.apart(Con{Sp.Spot{c, k}, ps}, a, n):
  (Inl{K.le.trans(Nat.add(n, a), lo, c, t, aged.le(ps, lo, c, b, f))}, ih(f))

def aged.below(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b), +a: Nat, +n: Nat, +t: Sp.Le(Nat.add(n, a), lo)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{_, Tuple{_, f}}:
      mark.below(rest, lo, c, f, a, n, t)
    case Con{Sp.Spot{+c, 1n+(+k)}, +rest} Tuple{_, f}:
      next.below(rest, lo, c, 1n+k, b, f, a, n, t, g => aged.below(rest, lo, c, b, g, a, n, t))

def aged.above(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b), +a: Nat, +n: Nat, +t: Sp.Le(hi, a)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{_, Tuple{+e, f}}:
      +ca = K.le.trans(c, hi, a, e, t)
      (Inr{ca}, Hp.apart.above(rest, lo, c, f, a, n, ca))
    case Con{Sp.Spot{+c, 1n+(+k)}, +rest} Tuple{+e, f}:
      +ka = K.le.trans(Nat.add(1n+k, c), hi, a, e, t)
      (Inr{ka}, aged.above(rest, lo, c, b, f, a, n, K.le.trans(c, Nat.add(1n+k, c), a, L.le.up(1n+k, c), ka)))

# a cell from b on is young: it may point to all cells
def aged.young(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b), +a: Nat, +t: Sp.Le(b, a)) -> {Sp.Spots.below(ps, a) == False{} : Bool}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+c, 0n}, _} Tuple{e, _}:
      %e : {Nat.is_lt(a, _) == False{} : Bool}
      O.not.lt(a, b, t)
    case Con{Sp.Spot{+c, 1n+_}, +rest} Tuple{_, f}:
      aged.young(rest, lo, c, b, f, a, t)

# cells without a mark change nothing for the others
def below.app(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, h: Sp.Spots.fit(ks, lo, hi)) -> {Sp.Spots.below(Kp.app(ks, ps), a) == Sp.Spots.below(ps, a) : Bool}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{some, _}:
      K.ff({Sp.Spots.below(Kp.app(Con{Sp.Spot{c, 0n}, rest}, ps), a) == Sp.Spots.below(ps, a) : Bool}, some)
    case Con{Sp.Spot{+c, 1n+_}, +rest} Tuple{_, Tuple{_, f}}:
      below.app(rest, ps, lo, c, a, f)

def gen.all(+ps: List<&2, Sp.Spot>, +a: Nat, e: {Sp.Spots.below(ps, a) == False{} : Bool}) -> {Sp.Spots.gen(ps, a) == ps : List<&2, Sp.Spot>}:
  %Equal.sym(Bool, Sp.Spots.below(ps, a), False{}, e) : {Bool.pick(List<&2, Sp.Spot>, _, Sp.Spots.past(ps), ps) == ps : List<&2, Sp.Spot>}
  {==}

# The registers of the old space
# ------------------------------

def old.aged(-from: Nt.Wd, -to: Nt.Wd, -ps: List<&2, Sp.Spot>, -lo: Nat, -hi: Nat, h: Sp.Regs.aged(from, to, ps, lo, hi)) -> Sp.Spots.aged(ps, lo, hi, Sp.Wd.place(from)):
  (_, (_, a)) = h
  a

def old.le(+from: Nt.Wd, -to: Nt.Wd, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Regs.aged(from, to, ps, lo, hi)) -> Sp.Le(lo, hi):
  aged.le(ps, lo, hi, Sp.Wd.place(from), old.aged(from, to, ps, lo, hi, h))

def old.up(+from: Nt.Wd, -to: Nt.Wd, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +top: Nat, h: Sp.Regs.aged(from, to, ps, lo, hi), +t: Sp.Le(hi, top)) -> Sp.Regs.aged(from, to, ps, lo, top):
  (e, (g, a)) = h
  (e, (g, aged.up(ps, lo, hi, Sp.Wd.place(from), top, a, t)))

def old.con(+from: Nt.Wd, -to: Nt.Wd, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, some: Sp.Le(1n, k), h: Sp.Regs.aged(from, to, ps, lo, a), t: Sp.Le(Nat.add(k, a), hi)) -> Sp.Regs.aged(from, to, Con{Sp.Spot{a, k}, ps}, lo, hi):
  (e, (g, f)) = h
  (e, (g, aged.con(ps, lo, hi, Sp.Wd.place(from), a, k, some, f, t)))

def old.below(+from: Nt.Wd, -to: Nt.Wd, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Regs.aged(from, to, ps, lo, hi), +a: Nat, +n: Nat, +t: Sp.Le(Nat.add(n, a), lo)) -> Hp.Spots.apart(ps, a, n):
  aged.below(ps, lo, hi, Sp.Wd.place(from), old.aged(from, to, ps, lo, hi, h), a, n, t)

def old.above(+from: Nt.Wd, -to: Nt.Wd, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Regs.aged(from, to, ps, lo, hi), +a: Nat, +n: Nat, +t: Sp.Le(hi, a)) -> Hp.Spots.apart(ps, a, n):
  aged.above(ps, lo, hi, Sp.Wd.place(from), old.aged(from, to, ps, lo, hi, h), a, n, t)

def old.has(+from: Nt.Wd, -to: Nt.Wd, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Regs.aged(from, to, ps, lo, hi), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), g: Sp.Spots.has(ps, a, k)) -> Sp.Le(Nat.add(k, a), hi):
  L.snd(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi), aged.has(ps, lo, hi, Sp.Wd.place(from), a, k, some, old.aged(from, to, ps, lo, hi, h), g))

def below.con(k: Nat, +ps: List<&2, Sp.Spot>, -a: Nat, some: Sp.Le(1n, k), e: {Sp.Spots.below(ps, a) == False{} : Bool}) -> {Sp.Spots.below(Con{Sp.Spot{a, k}, ps}, a) == False{} : Bool}:
  match k:
    case 0n:
      K.ff({Sp.Spots.below(Con{Sp.Spot{a, 0n}, ps}, a) == False{} : Bool}, some)
    case 1n+_:
      e

# a new cell may point to all cells
def gen.new(+from: Nt.Wd, -to: Nt.Wd, +ps: List<&2, Sp.Spot>, +lo: Nat, +a: Nat, +k: Nat, some: Sp.Le(1n, k), h: Sp.Regs.aged(from, to, ps, lo, a)) -> {Sp.Spots.gen(Con{Sp.Spot{a, k}, ps}, a) == Con{Sp.Spot{a, k}, ps} : List<&2, Sp.Spot>}:
  +b = Sp.Wd.place(from)
  +g = {old.aged(from, to, ps, lo, a, h) : Sp.Spots.aged(ps, lo, a, b)}
  gen.all(Con{Sp.Spot{a, k}, ps}, a, below.con(k, ps, a, some, aged.young(ps, lo, a, b, g, a, L.snd(Sp.Le(lo, b), Sp.Le(b, a), aged.from(ps, lo, a, b, g)))))

# Writes
# ------

def same.put(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +a: Nat, h: Hp.Spots.apart(ps, a, M.len(vs))) -> Hp.Spots.same(ps, m, Nt.Mem.put(vs, m, a)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, rest} Tuple{Inl{g}, t}:
      (M.put.high(vs, k, m, a, b, g), same.put(rest, m, vs, a, t))
    case Con{Sp.Spot{+b, +k}, rest} Tuple{Inr{g}, t}:
      (M.put.low(vs, k, m, a, b, g), same.put(rest, m, vs, a, t))

def Hp.put(m, new, old, vs, a, low, n, o):
  (same.put(new, m, vs, a, n), (same.put(old, m, vs, a, o), (Kp.more.refl(new), (Kp.more.refl(old), M.put.low(vs, 2n, m, a, Rt.Bottom.frame(), low)))))

# The layout
# ----------

# what a proof needs of it: the numbers start (a), nursery (b) and spare (c)
def Nums(+a: Nat, +b: Nat, +c: Nat) -> Data:
  Sp.And(Sp.Le(4n, a), Sp.And(Sp.Le(1n, c), Sp.Le(c, b)))

def fine.some(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(1n, Rt.Layout.spare(y)):
  (_, (h, _)) = fine
  K.le.trans(1n, Nu.n32(), Rt.Layout.spare(y), {==}, h)

def nums(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Nums(Rt.Layout.start(y), Rt.Layout.nursery(y), Rt.Layout.spare(y)):
  (a, (b, (c, _))) = fine
  (K.le.trans(4n, Nu.n32(), Rt.Layout.start(y), {==}, a), (K.le.trans(1n, Nu.n32(), Rt.Layout.spare(y), {==}, b), c))

# the end of the room for cells of the nursery and the spare words make the old
# space's start
def lim.eq(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> {Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)) == Rt.Layout.old(y) : Nat}:
  (_, (_, (c, _))) = fine
  K.le.sub(Rt.Layout.spare(y), Rt.Layout.old(y), L.lin([Rt.Layout.start(y), Rt.Layout.nursery(y), Rt.Layout.spare(y)], L.V{2n}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.V{2n}, L.V{1n}}], (c, Unit{}), {==}))

def lim.lt(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(1n+Rt.Layout.lim(y), Rt.Layout.old(y)):
  L.lin([Rt.Layout.spare(y), Rt.Layout.lim(y), Rt.Layout.old(y)], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}],
    (fine.some(y, fine), (L.le.eq(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y), lim.eq(y, fine)), Unit{})), {==})

# Registers
# ---------

def live.fit(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Sp.Regs.fit(y, r, new, old):
  ((_, (fit, _)), _) = live
  fit

# hp changes, and the cells with it. Each part goes by itself: a fact on both the
# registers and the largest memory would have Bend count its pages
def live.at(+y: Rt.Layout, q: Sp.Lim, +max: Nat, r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>,
  live: Hp.Live(y, q, max, r, g, new, old), fit: Sp.Regs.fit(y, Hp.Regs.at(r, a), new2, old2)) -> Hp.Live(y, q, max, Hp.Regs.at(r, a), g, new2, old2):
  match q r live:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (fit, (e, (p, m)))), ((b, c), x))
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (fit, (e, (p, m)))), ((b, c), x))

def Hp.next(y, q, max, r, g, new, old, live, w):
  match q r live:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{f, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (f, (e, (p, m)))), ((b, c), x))
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{f, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (f, (e, (p, m)))), ((b, c), x))

def Hp.set.hp(m, r, g, a):
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def Hp.set.next(m, r, g, w):
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# where new cells go says which of the two modes holds
def small.yes(+y: Rt.Layout, r: Sp.Regs, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, h: Sp.Regs.in_nursery(y, r, new, old)) -> {Hp.Regs.is_small(y, r) == True{} : Bool}:
  match r:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _}:
      (e, _) = h
      %Equal.sym(Nat, lim, Rt.Layout.lim(y), e) : {Nat.is_eq(_, Rt.Layout.lim(y)) == True{} : Bool}
      K.eq.refl(Rt.Layout.lim(y))

def small.no(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, h: Sp.Regs.in_room(y, r, new, old)) -> {Hp.Regs.is_small(y, r) == False{} : Bool}:
  match r:
    case Sp.Regs{_, +lim, _, _, _, _, _, _}:
      (le, _) = h
      M.ne.gt(lim, Rt.Layout.lim(y), K.le.trans(1n+Rt.Layout.lim(y), Rt.Layout.old(y), lim, lim.lt(y, fine), le))

# hp moves up to a, with the cell of n words at hp, or none
def fit.move(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, h: Sp.Regs.fit(y, r, new, old), +a: Nat,
  +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Sp.Regs.fit(y, Hp.Regs.at(r, a), new, old):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, +top, _, +end, _} Inl{Tuple{+e, Tuple{fn, Tuple{_, rest}}}}:
      Inl{(e, (fit.up(new, Rt.Layout.start(y), hp, a, fn, past),
        ((%lim.eq(y, fine) : Sp.Le(a, _); %e : Sp.Le(a, Nat.add(Rt.Layout.spare(y), _)); room : Sp.Le(a, Rt.Layout.old(y))), rest)))}
    case Sp.Regs{+hp, +lim, +from, +to, _, _, +end, _} Inr{Tuple{le, Tuple{e, Tuple{fo, Tuple{_, last}}}}}:
      Inr{(le, (e, (old.up(from, to, old, Rt.Layout.old(y), hp, a, fo, past), (room, last))))}

def Hp.up(y, fine, q, max, r, g, new, old, live, a, past, room):
  live.at(y, q, max, r, g, new, old, a, new, old, live, fit.move(y, fine, r, new, old, live.fit(y, q, max, r, g, new, old, live), a, past, room))

def fit.cell(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +h: Sp.Regs.fit(y, r, new, old), +n: Nat, +some: Sp.Le(1n, n), +a: Nat,
  +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) ->
  Sp.Regs.fit(y, Hp.Regs.at(r, a), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, old)):
  match r h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{in}:
      (e, (fn, (_, rest))) = in
      %Equal.sym(Bool, Hp.Regs.is_small(y, Sp.Regs{hp, lim, from, to, top, full, end, next}), True{}, small.yes(y, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, in)) :
        Sp.Regs.fit(y, Sp.Regs{a, lim, from, to, top, full, end, next}, Hp.New.add(_, Sp.Spot{hp, n}, new), Hp.Old.add(_, Sp.Spot{hp, n}, old))
      Inl{(e, ((some, (past, fn)), ((%lim.eq(y, fine) : Sp.Le(a, _); %e : Sp.Le(a, Nat.add(Rt.Layout.spare(y), _)); room : Sp.Le(a, Rt.Layout.old(y))), rest)))}
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{in}:
      (le, (e, (fo, (_, last)))) = in
      %Equal.sym(Bool, Hp.Regs.is_small(y, Sp.Regs{hp, lim, from, to, top, full, end, next}), False{}, small.no(y, fine, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, in)) :
        Sp.Regs.fit(y, Sp.Regs{a, lim, from, to, top, full, end, next}, Hp.New.add(_, Sp.Spot{hp, n}, new), Hp.Old.add(_, Sp.Spot{hp, n}, old))
      Inr{(le, (e, (old.con(from, to, old, Rt.Layout.old(y), a, hp, n, some, fo, past), (room, last))))}

def Hp.up.cell(y, fine, q, max, r, g, new, old, live, n, some, a, past, room):
  +small = Hp.Regs.is_small(y, r)
  live.at(y, q, max, r, g, new, old, a, Hp.New.add(small, Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(small, Sp.Spot{Sp.Regs.hp(r), n}, old), live,
    fit.cell(y, fine, r, new, old, live.fit(y, q, max, r, g, new, old, live), n, some, a, past, room))
