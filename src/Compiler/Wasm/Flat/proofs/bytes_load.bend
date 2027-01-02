# flat: the bytes of a function are at most its cost
# ==================================================
#
# The count of a function (bytes.bend: Fun.cost) has three numbers, for the three classes. Which
# one holds depends on how many locals the code has in the end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Link/proofs/locals.bend as Lc
import ../../../Select/impl.bend as Sl
import ../../../../Shared/proofs/lin.bend as L
import ../../Build/proofs/status_code.bend as Sc
import ./bare.bend as Ba
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_fun.bend as Fu
import ../../../../Shared/proofs/split.bend as Sz

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# a function has 1 to 4 words
def Four(nw: Nat) -> Data:
  match nw:
    case 1n:
      Unit
    case 2n:
      Unit
    case 3n:
      Unit
    case 4n:
      Unit
    case _:
      Empty

def tested.top(m: Nat, +f: Nt.Fn, +nw: Nat, +i: Nt.Ins) -> {Fi.Top(Fu.Tested(m, f, nw, i), nw) == Fi.Top(i, nw) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      %Equal.sym(Nat, Lc.Last(i, nw, Nat.max(nw, 0n)), Nat.max(Fi.Top(i, nw), Nat.max(nw, 0n)), Fi.last.max(i, nw, Nat.max(nw, 0n))) : {_ == Fi.Top(i, nw) : Nat}
      %Equal.sym(Nat, Nat.max(nw, 0n), nw, Fi.max.zero(nw)) : {Nat.max(Fi.Top(i, nw), _) == Fi.Top(i, nw) : Nat}
      Fi.max.more(Fi.Top(i, nw), nw, Fi.top.ge(i, nw))

# the bytes of the test, for each place of the register hp
def Room(w: Pi.Reg, r: Nat) -> Nat:
  match w:
    case Pi.Reg.global{}:
      20n
    case Pi.Reg.local{_}:
      19n+r

# it takes x8 bytes to push the words that it asks for, in bytes, and x1 to push their number
def Asks(m: Nat, +x8: Nat, +x1: Nat) -> Data:
  match m:
    case 0n:
      Unit
    case 1n+(+q):
      K.P2(Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1))

def tested.size(m: Nat, nw: Nat, w: Pi.Reg, +r: Nat, +o: Nat, +t: U32, +f: Nt.Fn, +i: Nt.Ins, +x8: Nat, +x1: Nat, four: Four(nw), asks: Asks(m, x8, x1), +cx: In.Ctx(r, o, False{}, t, w, 0n)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Fu.Tested(m, f, nw, i), U32.from_nat(nw), Pi.Here(t, w, 0n))), Nat.add(Nat.add(Room(w, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, nw)))), In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(t, w, 0n))))) == True{} : Bool}:
  match m nw w:
    case 0n +k +v:
      Pi.over(Nat.add(Room(v, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, k)))), In.Z(Em.Ins.put(i, U32.from_nat(k), Pi.Here(t, v, 0n))))
    case 1n+(+q) 1n Pi.Reg.global{}:
      (h8, h1) = asks
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(1n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 1n, i), U32.from_nat(1n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{2n}}}}, L.V{3n}}, (Fu.test1.g(r, o, 1n, t, q, f, i, x8, x1, cx, h8, h1), {==}))
    case 1n+(+q) 1n Pi.Reg.local{+h}:
      (h8, h1) = asks
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(1n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 1n, i), U32.from_nat(1n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{2n}}}}, L.V{3n}}, (Fu.test1.l(r, o, 1n, t, h, q, f, i, x8, x1, cx, h8, h1), {==}))
    case 1n+(+q) 2n Pi.Reg.global{}:
      (h8, h1) = asks
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(2n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 2n, i), U32.from_nat(2n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{4n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{4n}}}}, L.V{3n}}, (Fu.test2.g(r, o, 2n, t, q, f, i, x8, x1, cx, h8, h1), {==}))
    case 1n+(+q) 2n Pi.Reg.local{+h}:
      (h8, h1) = asks
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(2n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 2n, i), U32.from_nat(2n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{4n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{4n}}}}, L.V{3n}}, (Fu.test2.l(r, o, 2n, t, h, q, f, i, x8, x1, cx, h8, h1), {==}))
    case 1n+(+q) 3n Pi.Reg.global{}:
      (h8, h1) = asks
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(3n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 3n, i), U32.from_nat(3n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{6n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{6n}}}}, L.V{3n}}, (Fu.test3.g(r, o, 3n, t, q, f, i, x8, x1, cx, h8, h1), {==}))
    case 1n+(+q) 3n Pi.Reg.local{+h}:
      (h8, h1) = asks
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(3n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 3n, i), U32.from_nat(3n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{6n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{6n}}}}, L.V{3n}}, (Fu.test3.l(r, o, 3n, t, h, q, f, i, x8, x1, cx, h8, h1), {==}))
    case 1n+(+q) 4n Pi.Reg.global{}:
      (h8, h1) = asks
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(4n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 4n, i), U32.from_nat(4n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{8n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{8n}}}}, L.V{3n}}, (Fu.test4.g(r, o, 4n, t, q, f, i, x8, x1, cx, h8, h1), {==}))
    case 1n+(+q) 4n Pi.Reg.local{+h}:
      (h8, h1) = asks
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(4n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 4n, i), U32.from_nat(4n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{8n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{8n}}}}, L.V{3n}}, (Fu.test4.l(r, o, 4n, t, h, q, f, i, x8, x1, cx, h8, h1), {==}))
    case 1n+_ 0n _:
      match four:
    case 1n+_ 5n+_ _:
      match four:

# The whole function
# ------------------

# where Emit keeps hp: in a local when the code makes cells
def Home(cells: Bool, m: U32) -> Pi.Reg:
  match cells:
    case False{}:
      Pi.Reg.global{}
    case True{}:
      Pi.Reg.local{U32.inc(m)}

def Begin(cells: Bool, r: Nat) -> Nat:
  match cells:
    case False{}:
      0n
    case True{}:
      3n+r

# its size and its locals, the register hp, and the code c
def body.load(cells: Bool, +m: U32, +ty: U32, +n: U32, +c: Nt.Ins, +r: Nat, +q: Nat, +y: Nat, a: {Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m, n))), q) == True{} : Bool}, b: {Nat.is_le(Lk.Uleb.room(U32.inc(m)), r) == True{} : Bool}, h: {Nat.is_le(In.Z(Em.Ins.put(c, n, Pi.Here(m, Home(cells, m), 0n))), y) == True{} : Bool}) ->
  {Nat.is_le(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, cells}, ty, n, c)), Nat.add(Nat.add(10n, Nat.add(q, Begin(cells, r))), y)) == True{} : Bool}:
  match cells:
    case False{}:
      L.le([Lk.Uleb.room(U32.add(2, U32.sub(m, n))), q, In.Z(Em.Ins.put(c, n, Pi.Here(m, Pi.Reg.global{}, 0n))), y], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.C{7n}, L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.C{1n}}}, L.P{L.V{2n}, L.C{1n}}}}, L.P{L.P{L.C{10n}, L.P{L.V{1n}, L.C{0n}}}, L.V{3n}}, (a, (h, {==})))
    case True{}:
      L.le([Lk.Uleb.room(U32.add(2, U32.sub(m, n))), q, In.Z(Em.Ins.put(c, n, Pi.Here(m, Pi.Reg.local{U32.inc(m)}, 0n))), y, Lk.Uleb.room(U32.inc(m)), r], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{4n}, L.V{5n}}], L.P{L.C{7n}, L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.C{1n}}}, L.P{L.P{L.C{2n}, L.P{L.C{1n}, L.P{L.V{4n}, L.V{2n}}}}, L.C{1n}}}}, L.P{L.P{L.C{10n}, L.P{L.V{1n}, L.P{L.C{3n}, L.V{5n}}}}, L.V{3n}}, (a, (h, (b, {==}))))

# in any class: g are the bytes that the first locals give back, s those of other functions
def body.class(+cells: Bool, +m: U32, +ty: U32, +nw: Nat, +f: Nt.Fn, +i: Nt.Ins, +k: Nat, +r: Nat, +o: Nat, +q: Nat, +x8: Nat, +x1: Nat, +g: Nat, +s: Nat, +c: Nat, four: Four(nw), a: {Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m, U32.from_nat(nw)))), q) == True{} : Bool}, b: {Nat.is_le(Lk.Uleb.room(U32.inc(m)), r) == True{} : Bool},
  asks: Asks(k, x8, x1), cx: In.Ctx(r, o, False{}, m, Home(cells, m), 0n), h: {Nat.is_le(Nat.add(Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, Home(cells, m), 0n))), g), s), c) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, cells}, ty, U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), g), Nat.add(Nat.add(32n, Nat.add(Nat.mul(2n, r), Nat.add(q, Nat.add(x8, x1)))), Nat.add(Nat.mul(2n, nw), c))) == True{} : Bool}:
  +y = Nat.add(Nat.add(Room(Home(cells, m), r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, nw)))), In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, Home(cells, m), 0n))))
  L.le([7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, cells}, ty, U32.from_nat(nw), Fu.Tested(k, f, nw, i))), q, Begin(cells, r), Room(Home(cells, m), r), x8, x1, nw, In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, Home(cells, m), 0n))), g, s, c, r], [L.F{L.V{0n}, L.P{L.P{L.C{10n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.V{5n}, L.M{2n, L.V{6n}}}}}, L.V{7n}}}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.P{L.C{22n}, L.M{2n, L.V{11n}}}}, L.F{L.P{L.P{L.V{7n}, L.V{8n}}, L.V{9n}}, L.V{10n}}], L.P{L.P{L.V{0n}, L.V{9n}}, L.V{8n}}, L.P{L.P{L.C{32n}, L.P{L.M{2n, L.V{11n}}, L.P{L.V{1n}, L.P{L.V{4n}, L.V{5n}}}}}, L.P{L.M{2n, L.V{6n}}, L.V{10n}}}, (body.load(cells, m, ty, U32.from_nat(nw), Fu.Tested(k, f, nw, i), r, q, y, a, b, tested.size(k, nw, Home(cells, m), r, o, m, f, i, x8, x1, four, asks, cx)), (Sz.bool(cells, cells2 => {Nat.is_le(Nat.add(Begin(cells2, r), Room(Home(cells2, m), r)), Nat.add(22n, Nat.mul(2n, r))) == True{} : Bool}, L.le([r], Nil{}, L.P{L.P{L.C{3n}, L.V{0n}}, L.P{L.C{19n}, L.V{0n}}}, L.P{L.C{22n}, L.M{2n, L.V{0n}}}, {==}), {==}), (h, {==}))))

# Small and medium functions
# --------------------------

# how many locals there are besides the words, and the two of Emit
def locals.few(+t: Nat, +nw: Nat, h: {Nat.is_le(1n+nw, t) == True{} : Bool}) -> {Nat.is_le(Nat.add(2n, Nat.sub(t, 1n+nw)), 1n+t) == True{} : Bool}:
  +d = Nat.sub(t, 1n+nw)
  L.le([t, nw, d], [L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.V{0n}}], L.P{L.C{2n}, L.V{2n}}, L.P{L.C{1n}, L.V{0n}}, ((%Equal.sym(Nat, Nat.add(1n+nw, d), t, K.le.sub(1n+nw, t, h)) : {Nat.is_le(_, t) == True{} : Bool}; K.le.refl(t) : {Nat.is_le(1n+Nat.add(nw, d), t) == True{} : Bool}), {==}))

def locals.num(+t: Nat, +nw: Nat, h: {Nat.is_le(nw, t) == True{} : Bool}) -> {U32.add(2, U32.sub(U32.from_nat(t), U32.from_nat(nw))) == U32.from_nat(Nat.add(2n, Nat.sub(t, nw))) : U32}:
  %Equal.sym(U32, U32.sub(U32.from_nat(t), U32.from_nat(nw)), U32.from_nat(Nat.sub(t, nw)), U.sub(t, nw, h)) : {U32.add(2, _) == U32.from_nat(Nat.add(2n, Nat.sub(t, nw))) : U32}
  U.add(2n, Nat.sub(t, nw))

# the bits b of the locals are the bits of their number
def locals.fit(nw: Nat, +t: Nat, +b: Nat, four: Four(nw), +h: {Nat.is_le(nw, t) == True{} : Bool}, f: Ok(N.fits(b, 1n+t))) -> Ok(N.fits(b, Nat.add(2n, Nat.sub(t, nw)))):
  match nw:
    case 1n:
      N.fits.le(b, Nat.add(2n, Nat.sub(t, 1n)), 1n+t, locals.few(t, 0n, h), f)
    case 2n:
      N.fits.le(b, Nat.add(2n, Nat.sub(t, 2n)), 1n+t, locals.few(t, 1n, h), f)
    case 3n:
      N.fits.le(b, Nat.add(2n, Nat.sub(t, 3n)), 1n+t, locals.few(t, 2n, h), f)
    case 4n:
      N.fits.le(b, Nat.add(2n, Nat.sub(t, 4n)), 1n+t, locals.few(t, 3n, h), f)
    case 0n:
      match four:
    case 5n+_:
      match four:

def go.small(+cells: Bool, +t: Nat, +f: Ok(N.fits(7n, 1n+t))) -> Ok(Fi.Go(Fi.Cls.small{}, t, U32.from_nat(t), Home(cells, U32.from_nat(t)))):
  +m = U32.from_nat(t)
  K.and.i(N.fits(7n, 1n+t), Fi.Homes(m, Home(cells, m), 1n), f, K.and.i(Nat.is_le(Lk.Uleb.room(m), 1n), Fi.Reg.small(Home(cells, m), 1n), Nu.room7(t, N.fits.pred(7n, t, f)), Sz.bool(cells, cells2 => Ok(Fi.Reg.small(Home(cells2, U32.from_nat(t)), 1n)), Nu.room7(1n+t, f), {==})))

# What a function gives back
# --------------------------

def min.far(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.min(a, b) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({Nat.min(0n, 1n+q) == 1n+q : Nat}, h)
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.min(p, q), q, min.far(p, q, h))

def not.le(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_le(1n+b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ft({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 0n 1n+(+q):
      K.ft({Nat.is_le(2n+q, 0n) == True{} : Bool}, h)
    case 1n+(+p) 0n:
      K.le.of_zero(p)
    case 1n+p 1n+q:
      not.le(p, q, h)

def gain.mid(nw: Nat, +t: Nat, four: Four(nw), h: {Nat.is_le(127n, t) == True{} : Bool}) -> {Nat.is_le(123n, Fi.Gain(Fi.Cls.mid{}, nw, t)) == True{} : Bool}:
  match nw:
    case 1n:
      %Equal.sym(Nat, Nat.min(t, 127n), 127n, min.far(t, 127n, h)) : {Nat.is_le(123n, Nat.sub(_, 1n)) == True{} : Bool}
      {==}
    case 2n:
      %Equal.sym(Nat, Nat.min(t, 127n), 127n, min.far(t, 127n, h)) : {Nat.is_le(123n, Nat.sub(_, 2n)) == True{} : Bool}
      {==}
    case 3n:
      %Equal.sym(Nat, Nat.min(t, 127n), 127n, min.far(t, 127n, h)) : {Nat.is_le(123n, Nat.sub(_, 3n)) == True{} : Bool}
      {==}
    case 4n:
      %Equal.sym(Nat, Nat.min(t, 127n), 127n, min.far(t, 127n, h)) : {Nat.is_le(123n, Nat.sub(_, 4n)) == True{} : Bool}
      {==}
    case 0n:
      match four:
    case 5n+_:
      match four:

def gain.large(nw: Nat, +t: Nat, four: Four(nw), h: {Nat.is_le(1671n, t) == True{} : Bool}) -> {Nat.is_le(5000n, Fi.Gain(Fi.Cls.large{}, nw, t)) == True{} : Bool}:
  match nw:
    case 1n:
      %Equal.sym(Nat, Nat.min(t, 1671n), 1671n, min.far(t, 1671n, h)) : {Nat.is_le(5000n, Nat.mul(3n, Nat.sub(_, 1n))) == True{} : Bool}
      {==}
    case 2n:
      %Equal.sym(Nat, Nat.min(t, 1671n), 1671n, min.far(t, 1671n, h)) : {Nat.is_le(5000n, Nat.mul(3n, Nat.sub(_, 2n))) == True{} : Bool}
      {==}
    case 3n:
      %Equal.sym(Nat, Nat.min(t, 1671n), 1671n, min.far(t, 1671n, h)) : {Nat.is_le(5000n, Nat.mul(3n, Nat.sub(_, 3n))) == True{} : Bool}
      {==}
    case 4n:
      %Equal.sym(Nat, Nat.min(t, 1671n), 1671n, min.far(t, 1671n, h)) : {Nat.is_le(5000n, Nat.mul(3n, Nat.sub(_, 4n))) == True{} : Bool}
      {==}
    case 0n:
      match four:
    case 5n+_:
      match four:

# Each class
# ----------

def words.of(+k: Nat, +nw: Nat, +t: Nat, h: {Nat.is_le(Nat.add(k, Nat.mul(32n, nw)), Nat.mul(32n, t)) == True{} : Bool}) -> {Nat.is_le(k, Nat.mul(32n, t)) == True{} : Bool}:
  L.le([k, nw, t], [L.F{L.P{L.V{0n}, L.M{32n, L.V{1n}}}, L.M{32n, L.V{2n}}}], L.V{0n}, L.M{32n, L.V{2n}}, (h, {==}))

# Emit counts the locals of a code after its test right
def tested.seen(+k: Nat, +f: Nt.Fn, +nw: Nat, +i: Nt.Ins, +h: Ok(N.fits(32n, Fi.Top(i, nw)))) ->
  {Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(Fi.Top(i, nw)), Lc.Cells(Fu.Tested(k, f, nw, i), False{})} : Em.Seen}:
  +c = Fu.Tested(k, f, nw, i)
  %tested.top(k, f, nw, i) : {Em.Ins.seen(c, U32.from_nat(nw), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(_), Lc.Cells(c, False{})} : Em.Seen}
  Fu.seen(c, nw, 0n, False{}, Fi.Top(c, nw), K.le.refl(Fi.Top(c, nw)), (%Equal.sym(Nat, Fi.Top(c, nw), Fi.Top(i, nw), tested.top(k, f, nw, i)) : Ok(N.fits(32n, _)); h : Ok(N.fits(32n, Fi.Top(c, nw)))))

# All classes
# -----------

def sub.back(a: Nat, c: Nat) -> {Nat.is_le(a, Nat.add(Nat.sub(a, c), c)) == True{} : Bool}:
  match a c:
    case 0n +c0:
      K.le.of_zero(Nat.add(Nat.sub(0n, c0), c0))
    case 1n+(+p) 0n:
      %Equal.sym(Nat, Nat.add(1n+p, 0n), 1n+p, K.add.zero(1n+p)) : {Nat.is_le(1n+p, _) == True{} : Bool}
      K.le.refl(1n+p)
    case 1n+(+p) 1n+(+q):
      %Equal.sym(Nat, Nat.add(Nat.sub(p, q), 1n+q), 1n+Nat.add(Nat.sub(p, q), q), K.add.succ(Nat.sub(p, q), q)) : {Nat.is_le(1n+p, _) == True{} : Bool}
      sub.back(p, q)

# n bytes, of which g come back, are at most the cost
def back.le(+n: Nat, +g: Nat, +d: Nat, +w: Nat, +x: Nat, +b: Nat, +c: Nat, +c1: Nat, h: {Nat.is_le(Nat.add(n, g), Nat.add(c, Nat.add(w, Nat.add(x, b)))) == True{} : Bool}, u: {Nat.is_le(d, g) == True{} : Bool}, v: {Nat.is_le(c, c1) == True{} : Bool}) -> {Nat.is_le(n, Nat.add(Nat.sub(Nat.add(c1, Nat.add(w, x)), d), b)) == True{} : Bool}:
  +y = Nat.sub(Nat.add(c1, Nat.add(w, x)), d)
  L.le([n, g, d, w, x, b, c, c1, y], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{6n}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}}}, L.F{L.V{2n}, L.V{1n}}, L.F{L.V{6n}, L.V{7n}}, L.F{L.P{L.V{7n}, L.P{L.V{3n}, L.V{4n}}}, L.P{L.V{8n}, L.V{2n}}}], L.V{0n}, L.P{L.V{8n}, L.V{5n}}, (h, (u, (v, (sub.back(Nat.add(c1, Nat.add(w, x)), d), {==})))))

# FACT: the function f of nw words with the code of g, and s more bytes, is at most its cost and b
# more, when the code is so in each class
def fun.load(g: Sl.Gen, +f: Nt.Fn, +nw: Nat, +s: Nat, +b: Nat, +x: Nat, +m: Nat, +y: Nat, +four: Four(nw),
  h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(g, Fi.Cls.small{}, nw, t, w, 0n, s, Nat.add(x, b)), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(g, Fi.Cls.mid{}, nw, t, w, 0n, s, Nat.add(m, b)),
  h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(g, Fi.Cls.large{}, nw, t, w, 0n, s, Nat.add(y, b))) -> {Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(Sl.Gen.fun(g, f, nw))), s), Nat.add(By.Fun.cost(nw, x, m, y), b)) == True{} : Bool}:
  match g:
    case Sl.Gen{+i, +k}:
      %Equal.sym(Nt.Fun, Sl.Fun.of(k, f, nw, i), Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)}, Sz.nat(k, m2 => {Sl.Fun.of(m2, f, nw, i) == Nt.Fun{f, nw, Fu.Tested(m2, f, nw, i)} : Nt.Fun}, {==}, _ => {==})) : {Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(_)), s), Nat.add(By.Fun.cost(nw, x, m, y), b)) == True{} : Bool}
      {\{True: _ => +e72 => +e142 => (+t2 = Fi.Top(i, nw); +u = Fi.top.ge(i, nw); +n = Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s); +w2 = Nat.mul(2n, nw); +a1 = Nat.add(42n, Nat.add(w2, x)); +a2 = Nat.sub(Nat.add(47n, Nat.add(w2, m)), 123n); +a3 = Nat.sub(Nat.add(61n, Nat.add(w2, y)), 5000n); +cells = Lc.Cells(Fu.Tested(k, f, nw, i), False{}); +l = Lc.max.l(a1, Nat.max(a2, a3)); L.le([n, a1, b, Nat.max(a1, Nat.max(a2, a3)), w2, x], [L.F{L.P{L.V{0n}, L.C{0n}}, L.P{L.C{42n}, L.P{L.V{4n}, L.P{L.V{5n}, L.V{2n}}}}}, L.F{L.P{L.C{42n}, L.P{L.V{4n}, L.V{5n}}}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{2n}}, ({\{Tuple: h12 => \{Tuple: _ => h32 => (+m23 = U32.from_nat(t2); +w3 = Home(cells, m23); +go = go.small(cells, t2, e72); %Equal.sym(Em.Seen, Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}), Em.Seen{m23, cells}, tested.seen(k, f, nw, i, N.fits.pred(32n, t2, N.fits.more(7n, 25n, 1n+t2, e72)))) : {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(_, Em.Type.words(nw), U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), Fi.Gain(Fi.Cls.small{}, nw, t2)), Nat.add(42n, Nat.add(Nat.mul(2n, nw), Nat.add(x, b)))) == True{} : Bool}; body.class(cells, m23, Em.Type.words(nw), nw, f, i, k, 1n, 2n, 1n, 4n, 3n, Fi.Gain(Fi.Cls.small{}, nw, t2), s, Nat.add(x, b), four, (%Equal.sym(U32, U32.add(2, U32.sub(m23, U32.from_nat(nw))), U32.from_nat(Nat.add(2n, Nat.sub(t2, nw))), locals.num(t2, nw, u)) : {Nat.is_le(Lk.Uleb.room(_), 1n) == True{} : Bool}; Nu.room7(Nat.add(2n, Nat.sub(t2, nw)), locals.fit(nw, t2, 7n, four, u, e72)) : {Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m23, U32.from_nat(nw)))), 1n) == True{} : Bool}), Nu.room7(1n+t2, e72), Sz.nat(k, k2 => @+h: {Nat.is_le(k2, Nat.mul(32n, t2)) == True{} : Bool} -> Asks(k2, 4n, 3n), +h => Unit{}, +q => +h => (+g3 = Fu.fits.words(7n, 1n+q, t2, h, e72); (In.plain(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(1n+q), 29n), U32.shln(U32.from_nat(1n+q), 3n)), 3n, Nu.eight20(1n+q, N.fits.more(16n, 4n, Q.times2(3n, 1n+q), Fu.fits.eight(13n, 1n+q, g3)))), In.plain(Sc.Sleb.room(10n, 0, U32.from_nat(1n+q)), 2n, Nu.signed13(1n+q, g3)))))(words.of(k, nw, t2, h12)), Fi.ctx(Fi.Cls.small{}, False{}, nw, t2, m23, w3, 0n, go, u, ({==}, K.le.of_zero(Nat.mul(24n, nw)))), Fi.imp.e(Fi.Go(Fi.Cls.small{}, t2, m23, w3), Nat.is_le(Nat.add(Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m23, w3, 0n))), Fi.Gain(Fi.Cls.small{}, nw, t2)), s), Nat.add(x, b)), h32, go))); \{}}; \{}} : @p2: Fi.Within(k, t2, In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(U32.from_nat(t2), Home(cells, U32.from_nat(t2)), 0n))), Fi.Cls.small{}, nw, U32.from_nat(t2), Home(cells, U32.from_nat(t2)), s, Nat.add(x, b)) -> {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s), Fi.Gain(Fi.Cls.small{}, nw, t2)), Nat.add(42n, Nat.add(Nat.mul(2n, nw), Nat.add(x, b)))) == True{} : Bool}}(h1(U32.from_nat(t2), Home(cells, U32.from_nat(t2)))), (l, {==})))); \{False: \{True: +e72 => +e142 => (+t2 = Fi.Top(i, nw); +u = Fi.top.ge(i, nw); +n = Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s); +w2 = Nat.mul(2n, nw); +a1 = Nat.add(42n, Nat.add(w2, x)); +a2 = Nat.sub(Nat.add(47n, Nat.add(w2, m)), 123n); +a3 = Nat.sub(Nat.add(61n, Nat.add(w2, y)), 5000n); +cells = Lc.Cells(Fu.Tested(k, f, nw, i), False{}); +l = K.le.trans(a2, Nat.max(a2, a3), Nat.max(a1, Nat.max(a2, a3)), Lc.max.l(a2, a3), Lc.max.r(a1, Nat.max(a2, a3))); L.le([n, a2, b, Nat.max(a1, Nat.max(a2, a3))], [L.F{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{2n}}, (back.le(n, Fi.Gain(Fi.Cls.mid{}, nw, t2), 123n, w2, m, b, 47n, 47n, {\{Tuple: h13 => \{Tuple: _ => h33 => (+m3 = U32.from_nat(t2); +w4 = Home(cells, m3); +go2 = {(+m22 = U32.from_nat(t2); K.and.i(N.fits(14n, 1n+t2), Fi.Homes(m22, Home(cells, m22), 2n), e142, K.and.i(Nat.is_le(Lk.Uleb.room(m22), 2n), Fi.Reg.small(Home(cells, m22), 2n), Nu.room14(t2, N.fits.pred(14n, t2, e142)), Sz.bool(cells, cells2 => Ok(Fi.Reg.small(Home(cells2, U32.from_nat(t2)), 2n)), Nu.room14(1n+t2, e142), {==})))) : Ok(Fi.Go(Fi.Cls.mid{}, t2, U32.from_nat(t2), Home(cells, U32.from_nat(t2))))}; %Equal.sym(Em.Seen, Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}), Em.Seen{m3, cells}, tested.seen(k, f, nw, i, N.fits.pred(32n, t2, N.fits.more(14n, 18n, 1n+t2, e142)))) : {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(_, Em.Type.words(nw), U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), Fi.Gain(Fi.Cls.mid{}, nw, t2)), Nat.add(47n, Nat.add(Nat.mul(2n, nw), Nat.add(m, b)))) == True{} : Bool}; body.class(cells, m3, Em.Type.words(nw), nw, f, i, k, 2n, 3n, 2n, 5n, 4n, Fi.Gain(Fi.Cls.mid{}, nw, t2), s, Nat.add(m, b), four, (%Equal.sym(U32, U32.add(2, U32.sub(m3, U32.from_nat(nw))), U32.from_nat(Nat.add(2n, Nat.sub(t2, nw))), locals.num(t2, nw, u)) : {Nat.is_le(Lk.Uleb.room(_), 2n) == True{} : Bool}; Nu.room14(Nat.add(2n, Nat.sub(t2, nw)), locals.fit(nw, t2, 14n, four, u, e142)) : {Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m3, U32.from_nat(nw)))), 2n) == True{} : Bool}), Nu.room14(1n+t2, e142), Sz.nat(k, k22 => @+h4: {Nat.is_le(k22, Nat.mul(32n, t2)) == True{} : Bool} -> Asks(k22, 5n, 4n), +h4 => Unit{}, +q2 => +h4 => (+g2 = Fu.fits.words(14n, 1n+q2, t2, h4, e142); (In.plain(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(1n+q2), 29n), U32.shln(U32.from_nat(1n+q2), 3n)), 4n, Nu.eight27(1n+q2, N.fits.more(23n, 4n, Q.times2(3n, 1n+q2), Fu.fits.eight(20n, 1n+q2, g2)))), In.plain(Sc.Sleb.room(10n, 0, U32.from_nat(1n+q2)), 3n, Nu.signed20(1n+q2, g2)))))(words.of(k, nw, t2, h13)), Fi.ctx(Fi.Cls.mid{}, False{}, nw, t2, m3, w4, 0n, go2, u, ({==}, K.le.of_zero(Nat.mul(24n, nw)))), Fi.imp.e(Fi.Go(Fi.Cls.mid{}, t2, m3, w4), Nat.is_le(Nat.add(Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m3, w4, 0n))), Fi.Gain(Fi.Cls.mid{}, nw, t2)), s), Nat.add(m, b)), h33, go2))); \{}}; \{}} : @p3: Fi.Within(k, t2, In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(U32.from_nat(t2), Home(cells, U32.from_nat(t2)), 0n))), Fi.Cls.mid{}, nw, U32.from_nat(t2), Home(cells, U32.from_nat(t2)), s, Nat.add(m, b)) -> {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s), Fi.Gain(Fi.Cls.mid{}, nw, t2)), Nat.add(47n, Nat.add(Nat.mul(2n, nw), Nat.add(m, b)))) == True{} : Bool}}(h2(U32.from_nat(t2), Home(cells, U32.from_nat(t2)))), gain.mid(nw, t2, four, Sz.bool.of(Nat.is_le(127n, t2), c2 => {Nat.is_le(127n, t2) == True{} : Bool}, e2 => e2, e2 => K.ft({Nat.is_le(127n, t2) == True{} : Bool}, Equal.trans(Bool, True{}, N.fits(7n, 1n+t2), False{}, Equal.sym(Bool, N.fits(7n, 1n+t2), True{}, N.fits.le(7n, 1n+t2, 127n, not.le(127n, t2, e2), {==})), e72)))), {==}), (l, {==})))); \{False: +e72 => +e142 => (+t2 = Fi.Top(i, nw); +u = Fi.top.ge(i, nw); +n = Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s); +w2 = Nat.mul(2n, nw); +a1 = Nat.add(42n, Nat.add(w2, x)); +a2 = Nat.sub(Nat.add(47n, Nat.add(w2, m)), 123n); +a3 = Nat.sub(Nat.add(61n, Nat.add(w2, y)), 5000n); +cells = Lc.Cells(Fu.Tested(k, f, nw, i), False{}); +l = K.le.trans(a3, Nat.max(a2, a3), Nat.max(a1, Nat.max(a2, a3)), Lc.max.r(a2, a3), Lc.max.r(a1, Nat.max(a2, a3))); L.le([n, a3, b, Nat.max(a1, Nat.max(a2, a3))], [L.F{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{2n}}, (back.le(n, Fi.Gain(Fi.Cls.large{}, nw, t2), 5000n, w2, y, b, 60n, 61n, {\{Em.Seen: +m4 => +cells3 => {\{Tuple: _ => \{Tuple: _ => h34 => body.class(cells3, m4, Em.Type.words(nw), nw, f, i, k, 5n, 5n, 5n, 7n, 6n, Fi.Gain(Fi.Cls.large{}, nw, Fi.Top(i, nw)), s, Nat.add(y, b), four, In.any(U32.add(2, U32.sub(m4, U32.from_nat(nw)))), In.any(U32.inc(m4)), Sz.nat(k, k23 => Asks(k23, 7n, 6n), Unit{}, +q3 => (In.plain(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(1n+q3), 29n), U32.shln(U32.from_nat(1n+q3), 3n)), 6n, Fu.eight.any(U32.from_nat(1n+q3))), In.plain(Sc.Sleb.room(10n, 0, U32.from_nat(1n+q3)), 5n, Nu.low(5n, U32.from_nat(1n+q3))))), (In.any(m4), (Fi.reg.any(Home(cells3, m4)), ({==}, Fi.pend.large(0n)))), h34); \{}}; \{}} : @p22: Fi.Within(k, Fi.Top(i, nw), In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m4, Home(cells3, m4), 0n))), Fi.Cls.large{}, nw, m4, Home(cells3, m4), s, Nat.add(y, b)) -> {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m4, cells3}, Em.Type.words(nw), U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), Fi.Gain(Fi.Cls.large{}, nw, Fi.Top(i, nw))), Nat.add(60n, Nat.add(Nat.mul(2n, nw), Nat.add(y, b)))) == True{} : Bool}}(h3(m4, Home(cells3, m4))); \{}} : @e3: Em.Seen -> {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(e3, Em.Type.words(nw), U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), Fi.Gain(Fi.Cls.large{}, nw, Fi.Top(i, nw))), Nat.add(60n, Nat.add(Nat.mul(2n, nw), Nat.add(y, b)))) == True{} : Bool}}(Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}})), gain.large(nw, t2, four, Sz.bool.of(Nat.is_le(1671n, t2), c => {Nat.is_le(1671n, t2) == True{} : Bool}, e => e, e => K.ft({Nat.is_le(1671n, t2) == True{} : Bool}, Equal.trans(Bool, True{}, N.fits(14n, 1n+t2), False{}, Equal.sym(Bool, N.fits(14n, 1n+t2), True{}, N.fits.le(14n, 1n+t2, 1n+1671n, K.le.succ(1n+t2, 1671n, not.le(1671n, t2, e)), {==})), e142)))), {==}), (l, {==})))); \{}}}; \{}}} : @c72: Bool -> @c142: Bool -> @+e72: {N.fits(7n, 1n+Fi.Top(i, nw)) == c72 : Bool} -> @+e142: {N.fits(14n, 1n+Fi.Top(i, nw)) == c142 : Bool} -> {Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s), Nat.add(By.Fun.cost(nw, x, m, y), b)) == True{} : Bool}}(N.fits(7n, 1n+Fi.Top(i, nw)), N.fits(14n, 1n+Fi.Top(i, nw)), {==}, {==})
