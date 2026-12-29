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
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Link/proofs/locals.bend as Lc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../Build/proofs/status_code.bend as Sc
import ./bare.bend as Ba
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_fun.bend as Fu

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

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

# The code after the test for room
# --------------------------------

def tested.fun(m: Nat, +f: Nt.Fn, +nw: Nat, +i: Nt.Ins) -> {Sl.Fun.of(m, f, nw, i) == Nt.Fun{f, nw, Fu.Tested(m, f, nw, i)} : Nt.Fun}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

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

def sum1.g(+r: Nat, +x8: Nat, +x1: Nat, +z: Nat, +y: Nat, e: {Nat.is_le(z, Nat.add(20n, Nat.add(x8, Nat.add(x1, Nat.add(2n, y))))) == True{} : Bool}) -> {Nat.is_le(z, Nat.add(Nat.add(Room(Pi.Reg.global{}, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, 1n)))), y)) == True{} : Bool}:
  Li.lin([r, x8, x1, y, z], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}}}}}], Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{2n}}}}, Li.Ex.v{3n}}, {==}, (e, {==}))

def sum1.l(-h: U32, +r: Nat, +x8: Nat, +x1: Nat, +z: Nat, +y: Nat, e: {Nat.is_le(z, Nat.add(Nat.add(19n, r), Nat.add(x8, Nat.add(x1, Nat.add(2n, y))))) == True{} : Bool}) -> {Nat.is_le(z, Nat.add(Nat.add(Room(Pi.Reg.local{h}, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, 1n)))), y)) == True{} : Bool}:
  Li.lin([r, x8, x1, y, z], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}}}}}], Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{2n}}}}, Li.Ex.v{3n}}, {==}, (e, {==}))

def sum2.g(+r: Nat, +x8: Nat, +x1: Nat, +z: Nat, +y: Nat, e: {Nat.is_le(z, Nat.add(20n, Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(2n, 2n), y))))) == True{} : Bool}) -> {Nat.is_le(z, Nat.add(Nat.add(Room(Pi.Reg.global{}, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, 2n)))), y)) == True{} : Bool}:
  Li.lin([r, x8, x1, y, z], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{3n}}}}}}], Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{4n}}}}, Li.Ex.v{3n}}, {==}, (e, {==}))

def sum2.l(-h: U32, +r: Nat, +x8: Nat, +x1: Nat, +z: Nat, +y: Nat, e: {Nat.is_le(z, Nat.add(Nat.add(19n, r), Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(2n, 2n), y))))) == True{} : Bool}) -> {Nat.is_le(z, Nat.add(Nat.add(Room(Pi.Reg.local{h}, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, 2n)))), y)) == True{} : Bool}:
  Li.lin([r, x8, x1, y, z], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{3n}}}}}}], Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{4n}}}}, Li.Ex.v{3n}}, {==}, (e, {==}))

def sum3.g(+r: Nat, +x8: Nat, +x1: Nat, +z: Nat, +y: Nat, e: {Nat.is_le(z, Nat.add(20n, Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(3n, 2n), y))))) == True{} : Bool}) -> {Nat.is_le(z, Nat.add(Nat.add(Room(Pi.Reg.global{}, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, 3n)))), y)) == True{} : Bool}:
  Li.lin([r, x8, x1, y, z], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{3n}}}}}}], Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{6n}}}}, Li.Ex.v{3n}}, {==}, (e, {==}))

def sum3.l(-h: U32, +r: Nat, +x8: Nat, +x1: Nat, +z: Nat, +y: Nat, e: {Nat.is_le(z, Nat.add(Nat.add(19n, r), Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(3n, 2n), y))))) == True{} : Bool}) -> {Nat.is_le(z, Nat.add(Nat.add(Room(Pi.Reg.local{h}, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, 3n)))), y)) == True{} : Bool}:
  Li.lin([r, x8, x1, y, z], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{3n}}}}}}], Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{6n}}}}, Li.Ex.v{3n}}, {==}, (e, {==}))

def sum4.g(+r: Nat, +x8: Nat, +x1: Nat, +z: Nat, +y: Nat, e: {Nat.is_le(z, Nat.add(20n, Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(4n, 2n), y))))) == True{} : Bool}) -> {Nat.is_le(z, Nat.add(Nat.add(Room(Pi.Reg.global{}, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, 4n)))), y)) == True{} : Bool}:
  Li.lin([r, x8, x1, y, z], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}}}}], Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{8n}}}}, Li.Ex.v{3n}}, {==}, (e, {==}))

def sum4.l(-h: U32, +r: Nat, +x8: Nat, +x1: Nat, +z: Nat, +y: Nat, e: {Nat.is_le(z, Nat.add(Nat.add(19n, r), Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(4n, 2n), y))))) == True{} : Bool}) -> {Nat.is_le(z, Nat.add(Nat.add(Room(Pi.Reg.local{h}, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, 4n)))), y)) == True{} : Bool}:
  Li.lin([r, x8, x1, y, z], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}}}}], Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{8n}}}}, Li.Ex.v{3n}}, {==}, (e, {==}))

def tested.size(m: Nat, nw: Nat, w: Pi.Reg, +r: Nat, +o: Nat, +t: U32, +f: Nt.Fn, +i: Nt.Ins, +x8: Nat, +x1: Nat, four: Four(nw), asks: Asks(m, x8, x1), +cx: In.Ctx(r, o, False{}, t, w, 0n)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Fu.Tested(m, f, nw, i), U32.from_nat(nw), Pi.Here(t, w, 0n))), Nat.add(Nat.add(Room(w, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, nw)))), In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(t, w, 0n))))) == True{} : Bool}:
  match m nw w:
    case 0n +k +v:
      Pi.over(Nat.add(Room(v, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, k)))), In.Z(Em.Ins.put(i, U32.from_nat(k), Pi.Here(t, v, 0n))))
    case 1n+(+q) 1n Pi.Reg.global{}:
      (h8, h1) = asks
      sum1.g(r, x8, x1, In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 1n, i), U32.from_nat(1n), Pi.Here(t, Pi.Reg.global{}, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n), Pi.Here(t, Pi.Reg.global{}, 0n))), Fu.test1.g(r, o, 1n, t, q, f, i, x8, x1, cx, h8, h1))
    case 1n+(+q) 1n Pi.Reg.local{+h}:
      (h8, h1) = asks
      sum1.l(h, r, x8, x1, In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 1n, i), U32.from_nat(1n), Pi.Here(t, Pi.Reg.local{h}, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n), Pi.Here(t, Pi.Reg.local{h}, 0n))), Fu.test1.l(r, o, 1n, t, h, q, f, i, x8, x1, cx, h8, h1))
    case 1n+(+q) 2n Pi.Reg.global{}:
      (h8, h1) = asks
      sum2.g(r, x8, x1, In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 2n, i), U32.from_nat(2n), Pi.Here(t, Pi.Reg.global{}, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(2n), Pi.Here(t, Pi.Reg.global{}, 0n))), Fu.test2.g(r, o, 2n, t, q, f, i, x8, x1, cx, h8, h1))
    case 1n+(+q) 2n Pi.Reg.local{+h}:
      (h8, h1) = asks
      sum2.l(h, r, x8, x1, In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 2n, i), U32.from_nat(2n), Pi.Here(t, Pi.Reg.local{h}, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(2n), Pi.Here(t, Pi.Reg.local{h}, 0n))), Fu.test2.l(r, o, 2n, t, h, q, f, i, x8, x1, cx, h8, h1))
    case 1n+(+q) 3n Pi.Reg.global{}:
      (h8, h1) = asks
      sum3.g(r, x8, x1, In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 3n, i), U32.from_nat(3n), Pi.Here(t, Pi.Reg.global{}, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(3n), Pi.Here(t, Pi.Reg.global{}, 0n))), Fu.test3.g(r, o, 3n, t, q, f, i, x8, x1, cx, h8, h1))
    case 1n+(+q) 3n Pi.Reg.local{+h}:
      (h8, h1) = asks
      sum3.l(h, r, x8, x1, In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 3n, i), U32.from_nat(3n), Pi.Here(t, Pi.Reg.local{h}, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(3n), Pi.Here(t, Pi.Reg.local{h}, 0n))), Fu.test3.l(r, o, 3n, t, h, q, f, i, x8, x1, cx, h8, h1))
    case 1n+(+q) 4n Pi.Reg.global{}:
      (h8, h1) = asks
      sum4.g(r, x8, x1, In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 4n, i), U32.from_nat(4n), Pi.Here(t, Pi.Reg.global{}, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(4n), Pi.Here(t, Pi.Reg.global{}, 0n))), Fu.test4.g(r, o, 4n, t, q, f, i, x8, x1, cx, h8, h1))
    case 1n+(+q) 4n Pi.Reg.local{+h}:
      (h8, h1) = asks
      sum4.l(h, r, x8, x1, In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 4n, i), U32.from_nat(4n), Pi.Here(t, Pi.Reg.local{h}, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(4n), Pi.Here(t, Pi.Reg.local{h}, 0n))), Fu.test4.l(r, o, 4n, t, h, q, f, i, x8, x1, cx, h8, h1))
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
      Li.lin([Lk.Uleb.room(U32.add(2, U32.sub(m, n))), q, In.Z(Em.Ins.put(c, n, Pi.Here(m, Pi.Reg.global{}, 0n))), y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{3n}}, {==}, (a, (h, {==})))
    case True{}:
      Li.lin([Lk.Uleb.room(U32.add(2, U32.sub(m, n))), q, In.Z(Em.Ins.put(c, n, Pi.Here(m, Pi.Reg.local{U32.inc(m)}, 0n))), y, Lk.Uleb.room(U32.inc(m)), r], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}}, Li.Ex.k{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{5n}}}}, Li.Ex.v{3n}}, {==}, (a, (h, (b, {==}))))

# both forms cost no more than this
def begin.le(cells: Bool, +m: U32, +r: Nat) -> {Nat.is_le(Nat.add(Begin(cells, r), Room(Home(cells, m), r)), Nat.add(22n, Nat.mul(2n, r))) == True{} : Bool}:
  match cells:
    case False{}:
      {==}
    case True{}:
      Li.lin([r], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{22n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})

# in any class: g are the bytes that the first locals give back, s those of other functions
def body.class(+cells: Bool, +m: U32, +ty: U32, +nw: Nat, +f: Nt.Fn, +i: Nt.Ins, +k: Nat, +r: Nat, +o: Nat, +q: Nat, +x8: Nat, +x1: Nat, +g: Nat, +s: Nat, +c: Nat, four: Four(nw), a: {Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m, U32.from_nat(nw)))), q) == True{} : Bool}, b: {Nat.is_le(Lk.Uleb.room(U32.inc(m)), r) == True{} : Bool},
  asks: Asks(k, x8, x1), cx: In.Ctx(r, o, False{}, m, Home(cells, m), 0n), h: {Nat.is_le(Nat.add(Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, Home(cells, m), 0n))), g), s), c) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, cells}, ty, U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), g), Nat.add(Nat.add(32n, Nat.add(Nat.mul(2n, r), Nat.add(q, Nat.add(x8, x1)))), Nat.add(Nat.mul(2n, nw), c))) == True{} : Bool}:
  +y = Nat.add(Nat.add(Room(Home(cells, m), r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, nw)))), In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, Home(cells, m), 0n))))
  Li.lin([7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, cells}, ty, U32.from_nat(nw), Fu.Tested(k, f, nw, i))), q, Begin(cells, r), Room(Home(cells, m), r), x8, x1, nw, In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, Home(cells, m), 0n))), g, s, c, r], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}}, Li.Ex.v{7n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{22n}, Li.Ex.mul{2n, Li.Ex.v{11n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}, Li.Ex.v{9n}}, Li.Ex.v{10n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{9n}}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{11n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.v{10n}}}, {==}, (body.load(cells, m, ty, U32.from_nat(nw), Fu.Tested(k, f, nw, i), r, q, y, a, b, tested.size(k, nw, Home(cells, m), r, o, m, f, i, x8, x1, four, asks, cx)), (begin.le(cells, m, r), (h, {==}))))

# Small and medium functions
# --------------------------

# how many locals there are besides the words, and the two of Emit
def locals.few(+t: Nat, +nw: Nat, h: {Nat.is_le(1n+nw, t) == True{} : Bool}) -> {Nat.is_le(Nat.add(2n, Nat.sub(t, 1n+nw)), 1n+t) == True{} : Bool}:
  +d = Nat.sub(t, 1n+nw)
  Li.lin([t, nw, d], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, ((%Equal.sym(Nat, Nat.add(1n+nw, d), t, K.le.sub(1n+nw, t, h)) : {Nat.is_le(_, t) == True{} : Bool}; K.le.refl(t) : {Nat.is_le(1n+Nat.add(nw, d), t) == True{} : Bool}), {==}))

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

def home.small(cells: Bool, +t: Nat, f: Ok(N.fits(7n, 1n+t))) -> Ok(Fi.Reg.small(Home(cells, U32.from_nat(t)), 1n)):
  match cells:
    case False{}:
      {==}
    case True{}:
      Nu.room7(1n+t, f)

def go.small(+cells: Bool, +t: Nat, +f: Ok(N.fits(7n, 1n+t))) -> Ok(Fi.Go(Fi.Cls.small{}, t, U32.from_nat(t), Home(cells, U32.from_nat(t)))):
  +m = U32.from_nat(t)
  K.and.i(N.fits(7n, 1n+t), Fi.Homes(m, Home(cells, m), 1n), f, K.and.i(Nat.is_le(Lk.Uleb.room(m), 1n), Fi.Reg.small(Home(cells, m), 1n), Nu.room7(t, N.fits.pred(7n, t, f)), home.small(cells, t, f)))

def asks.small(k: Nat, +t: Nat, +h: {Nat.is_le(k, Nat.mul(32n, t)) == True{} : Bool}, +f: Ok(N.fits(7n, 1n+t))) -> Asks(k, 4n, 3n):
  match k:
    case 0n:
      Unit{}
    case 1n+(+q):
      +g = Fu.fits.words(7n, 1n+q, t, h, f)
      (In.plain(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(1n+q), 29n), U32.shln(U32.from_nat(1n+q), 3n)), 3n, Nu.eight20(1n+q, N.fits.more(16n, 4n, Q.times2(3n, 1n+q), Fu.fits.eight(13n, 1n+q, g)))),
        In.plain(Sc.Sleb.room(10n, 0, U32.from_nat(1n+q)), 2n, Nu.signed13(1n+q, g)))

def home.mid(cells: Bool, +t: Nat, f: Ok(N.fits(14n, 1n+t))) -> Ok(Fi.Reg.small(Home(cells, U32.from_nat(t)), 2n)):
  match cells:
    case False{}:
      {==}
    case True{}:
      Nu.room14(1n+t, f)

def go.mid(+cells: Bool, +t: Nat, +f: Ok(N.fits(14n, 1n+t))) -> Ok(Fi.Go(Fi.Cls.mid{}, t, U32.from_nat(t), Home(cells, U32.from_nat(t)))):
  +m = U32.from_nat(t)
  K.and.i(N.fits(14n, 1n+t), Fi.Homes(m, Home(cells, m), 2n), f, K.and.i(Nat.is_le(Lk.Uleb.room(m), 2n), Fi.Reg.small(Home(cells, m), 2n), Nu.room14(t, N.fits.pred(14n, t, f)), home.mid(cells, t, f)))

def asks.mid(k: Nat, +t: Nat, +h: {Nat.is_le(k, Nat.mul(32n, t)) == True{} : Bool}, +f: Ok(N.fits(14n, 1n+t))) -> Asks(k, 5n, 4n):
  match k:
    case 0n:
      Unit{}
    case 1n+(+q):
      +g = Fu.fits.words(14n, 1n+q, t, h, f)
      (In.plain(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(1n+q), 29n), U32.shln(U32.from_nat(1n+q), 3n)), 4n, Nu.eight27(1n+q, N.fits.more(23n, 4n, Q.times2(3n, 1n+q), Fu.fits.eight(20n, 1n+q, g)))),
        In.plain(Sc.Sleb.room(10n, 0, U32.from_nat(1n+q)), 3n, Nu.signed20(1n+q, g)))

def asks.large(k: Nat) -> Asks(k, 7n, 6n):
  match k:
    case 0n:
      Unit{}
    case 1n+(+q):
      (In.plain(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(1n+q), 29n), U32.shln(U32.from_nat(1n+q), 3n)), 6n, Fu.eight.any(U32.from_nat(1n+q))), In.plain(Sc.Sleb.room(10n, 0, U32.from_nat(1n+q)), 5n, Nu.low(5n, U32.from_nat(1n+q))))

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

# a code that is in no smaller class has at least this many locals
def many(c: Bool, +b: Nat, +t: Nat, +x: Nat, +full: Ok(N.fits(b, 1n+x)), e: {Nat.is_le(x, t) == c : Bool}, no: {N.fits(b, 1n+t) == False{} : Bool}) -> {Nat.is_le(x, t) == True{} : Bool}:
  match c:
    case True{}:
      e
    case False{}:
      K.ft({Nat.is_le(x, t) == True{} : Bool}, Equal.trans(Bool, True{}, N.fits(b, 1n+t), False{}, Equal.sym(Bool, N.fits(b, 1n+t), True{}, N.fits.le(b, 1n+t, 1n+x, K.le.succ(1n+t, x, not.le(x, t, e)), full)), no))

def more.locals(c: Bool, +t: Nat, e: {Nat.is_le(127n, t) == c : Bool}, no: {N.fits(7n, 1n+t) == False{} : Bool}) -> {Nat.is_le(127n, t) == True{} : Bool}:
  match c:
    case True{}:
      e
    case False{}:
      K.ft({Nat.is_le(127n, t) == True{} : Bool}, Equal.trans(Bool, True{}, N.fits(7n, 1n+t), False{}, Equal.sym(Bool, N.fits(7n, 1n+t), True{}, N.fits.le(7n, 1n+t, 127n, not.le(127n, t, e), {==})), no))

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
  Li.lin([k, nw, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}, Li.Ex.mul{32n, Li.Ex.v{2n}}}], Li.Ex.v{0n}, Li.Ex.mul{32n, Li.Ex.v{2n}}, {==}, (h, {==}))

# Emit counts the locals of a code after its test right
def tested.seen(+k: Nat, +f: Nt.Fn, +nw: Nat, +i: Nt.Ins, +h: Ok(N.fits(32n, Fi.Top(i, nw)))) ->
  {Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(Fi.Top(i, nw)), Lc.Cells(Fu.Tested(k, f, nw, i), False{})} : Em.Seen}:
  +c = Fu.Tested(k, f, nw, i)
  %tested.top(k, f, nw, i) : {Em.Ins.seen(c, U32.from_nat(nw), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(_), Lc.Cells(c, False{})} : Em.Seen}
  Fu.seen(c, nw, 0n, False{}, Fi.Top(c, nw), K.le.refl(Fi.Top(c, nw)), (%Equal.sym(Nat, Fi.Top(c, nw), Fi.Top(i, nw), tested.top(k, f, nw, i)) : Ok(N.fits(32n, _)); h : Ok(N.fits(32n, Fi.Top(c, nw)))))

def small.of(+f: Nt.Fn, +nw: Nat, +i: Nt.Ins, +k: Nat, +s: Nat, +c: Nat, +four: Four(nw), +cells: Bool, +t: Nat, +u: {Nat.is_le(nw, t) == True{} : Bool}, +fit: Ok(N.fits(7n, 1n+t)), +e: {Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(t), cells} : Em.Seen},
  p: Fi.Within(k, t, In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(U32.from_nat(t), Home(cells, U32.from_nat(t)), 0n))), Fi.Cls.small{}, nw, U32.from_nat(t), Home(cells, U32.from_nat(t)), s, c)) -> {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s), Fi.Gain(Fi.Cls.small{}, nw, t)), Nat.add(42n, Nat.add(Nat.mul(2n, nw), c))) == True{} : Bool}:
  (h1, h2) = p
  (_, h3) = h2
  +m = U32.from_nat(t)
  +w = Home(cells, m)
  +go = go.small(cells, t, fit)
  %Equal.sym(Em.Seen, Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}), Em.Seen{m, cells}, e) : {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(_, Em.Type.words(nw), U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), Fi.Gain(Fi.Cls.small{}, nw, t)), Nat.add(42n, Nat.add(Nat.mul(2n, nw), c))) == True{} : Bool}
  body.class(cells, m, Em.Type.words(nw), nw, f, i, k, 1n, 2n, 1n, 4n, 3n, Fi.Gain(Fi.Cls.small{}, nw, t), s, c, four,
    (%Equal.sym(U32, U32.add(2, U32.sub(m, U32.from_nat(nw))), U32.from_nat(Nat.add(2n, Nat.sub(t, nw))), locals.num(t, nw, u)) : {Nat.is_le(Lk.Uleb.room(_), 1n) == True{} : Bool}; Nu.room7(Nat.add(2n, Nat.sub(t, nw)), locals.fit(nw, t, 7n, four, u, fit)) : {Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m, U32.from_nat(nw)))), 1n) == True{} : Bool}),
    Nu.room7(1n+t, fit), asks.small(k, t, words.of(k, nw, t, h1), fit), Fi.ctx(Fi.Cls.small{}, False{}, nw, t, m, w, 0n, go, u, ({==}, K.le.of_zero(Nat.mul(24n, nw)))),
    Fi.imp.e(Fi.Go(Fi.Cls.small{}, t, m, w), Nat.is_le(Nat.add(Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, w, 0n))), Fi.Gain(Fi.Cls.small{}, nw, t)), s), c), h3, go))

def mid.of(+f: Nt.Fn, +nw: Nat, +i: Nt.Ins, +k: Nat, +s: Nat, +c: Nat, +four: Four(nw), +cells: Bool, +t: Nat, +u: {Nat.is_le(nw, t) == True{} : Bool}, +fit: Ok(N.fits(14n, 1n+t)), +e: {Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(t), cells} : Em.Seen},
  p: Fi.Within(k, t, In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(U32.from_nat(t), Home(cells, U32.from_nat(t)), 0n))), Fi.Cls.mid{}, nw, U32.from_nat(t), Home(cells, U32.from_nat(t)), s, c)) -> {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s), Fi.Gain(Fi.Cls.mid{}, nw, t)), Nat.add(47n, Nat.add(Nat.mul(2n, nw), c))) == True{} : Bool}:
  (h1, h2) = p
  (_, h3) = h2
  +m = U32.from_nat(t)
  +w = Home(cells, m)
  +go = go.mid(cells, t, fit)
  %Equal.sym(Em.Seen, Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}), Em.Seen{m, cells}, e) : {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(_, Em.Type.words(nw), U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), Fi.Gain(Fi.Cls.mid{}, nw, t)), Nat.add(47n, Nat.add(Nat.mul(2n, nw), c))) == True{} : Bool}
  body.class(cells, m, Em.Type.words(nw), nw, f, i, k, 2n, 3n, 2n, 5n, 4n, Fi.Gain(Fi.Cls.mid{}, nw, t), s, c, four,
    (%Equal.sym(U32, U32.add(2, U32.sub(m, U32.from_nat(nw))), U32.from_nat(Nat.add(2n, Nat.sub(t, nw))), locals.num(t, nw, u)) : {Nat.is_le(Lk.Uleb.room(_), 2n) == True{} : Bool}; Nu.room14(Nat.add(2n, Nat.sub(t, nw)), locals.fit(nw, t, 14n, four, u, fit)) : {Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m, U32.from_nat(nw)))), 2n) == True{} : Bool}),
    Nu.room14(1n+t, fit), asks.mid(k, t, words.of(k, nw, t, h1), fit), Fi.ctx(Fi.Cls.mid{}, False{}, nw, t, m, w, 0n, go, u, ({==}, K.le.of_zero(Nat.mul(24n, nw)))),
    Fi.imp.e(Fi.Go(Fi.Cls.mid{}, t, m, w), Nat.is_le(Nat.add(Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, w, 0n))), Fi.Gain(Fi.Cls.mid{}, nw, t)), s), c), h3, go))

def large.go(+cells: Bool, +m: U32, +f: Nt.Fn, +nw: Nat, +i: Nt.Ins, +k: Nat, +s: Nat, +c: Nat, +four: Four(nw), +t: Nat, p: Fi.Within(k, t, In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, Home(cells, m), 0n))), Fi.Cls.large{}, nw, m, Home(cells, m), s, c)) ->
  {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, cells}, Em.Type.words(nw), U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), Fi.Gain(Fi.Cls.large{}, nw, t)), Nat.add(60n, Nat.add(Nat.mul(2n, nw), c))) == True{} : Bool}:
  (_, h2) = p
  (_, h3) = h2
  body.class(cells, m, Em.Type.words(nw), nw, f, i, k, 5n, 5n, 5n, 7n, 6n, Fi.Gain(Fi.Cls.large{}, nw, t), s, c, four, In.any(U32.add(2, U32.sub(m, U32.from_nat(nw)))), In.any(U32.inc(m)), asks.large(k), (In.any(m), (Fi.reg.any(Home(cells, m)), ({==}, Fi.pend.large(0n)))), h3)

def large.of(e: Em.Seen, +f: Nt.Fn, +nw: Nat, +i: Nt.Ins, +k: Nat, +s: Nat, +c: Nat, +four: Four(nw), h: @+m: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(Sl.Gen{i, k}, Fi.Cls.large{}, nw, m, w, 0n, s, c)) ->
  {Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(e, Em.Type.words(nw), U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), Fi.Gain(Fi.Cls.large{}, nw, Fi.Top(i, nw))), Nat.add(60n, Nat.add(Nat.mul(2n, nw), c))) == True{} : Bool}:
  match e:
    case Em.Seen{+m, +cells}:
      large.go(cells, m, f, nw, i, k, s, c, four, Fi.Top(i, nw), h(m, Home(cells, m)))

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
  Li.lin([n, g, d, w, x, b, c, c1, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{2n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{5n}}, {==}, (h, (u, (v, (sub.back(Nat.add(c1, Nat.add(w, x)), d), {==})))))

def fun.pick(c7: Bool, c14: Bool, +f: Nt.Fn, +nw: Nat, +i: Nt.Ins, +k: Nat, +s: Nat, +b: Nat, +x: Nat, +m: Nat, +y: Nat, +four: Four(nw), +e7: {N.fits(7n, 1n+Fi.Top(i, nw)) == c7 : Bool}, +e14: {N.fits(14n, 1n+Fi.Top(i, nw)) == c14 : Bool},
  h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(Sl.Gen{i, k}, Fi.Cls.small{}, nw, t, w, 0n, s, Nat.add(x, b)), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(Sl.Gen{i, k}, Fi.Cls.mid{}, nw, t, w, 0n, s, Nat.add(m, b)),
  h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(Sl.Gen{i, k}, Fi.Cls.large{}, nw, t, w, 0n, s, Nat.add(y, b))) -> {Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s), Nat.add(By.Fun.cost(nw, x, m, y), b)) == True{} : Bool}:
  match c7 c14:
    case True{} _:
      +t = Fi.Top(i, nw)
      +u = Fi.top.ge(i, nw)
      +n = Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s)
      +w2 = Nat.mul(2n, nw)
      +a1 = Nat.add(42n, Nat.add(w2, x))
      +a2 = Nat.sub(Nat.add(47n, Nat.add(w2, m)), 123n)
      +a3 = Nat.sub(Nat.add(61n, Nat.add(w2, y)), 5000n)
      +cells = Lc.Cells(Fu.Tested(k, f, nw, i), False{})
      +l = Lc.max.l(a1, Nat.max(a2, a3))
      Li.lin([n, a1, b, Nat.max(a1, Nat.max(a2, a3)), w2, x], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (small.of(f, nw, i, k, s, Nat.add(x, b), four, cells, t, u, e7, tested.seen(k, f, nw, i, N.fits.pred(32n, t, N.fits.more(7n, 25n, 1n+t, e7))), h1(U32.from_nat(t), Home(cells, U32.from_nat(t)))), (l, {==})))
    case False{} True{}:
      +t = Fi.Top(i, nw)
      +u = Fi.top.ge(i, nw)
      +n = Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s)
      +w2 = Nat.mul(2n, nw)
      +a1 = Nat.add(42n, Nat.add(w2, x))
      +a2 = Nat.sub(Nat.add(47n, Nat.add(w2, m)), 123n)
      +a3 = Nat.sub(Nat.add(61n, Nat.add(w2, y)), 5000n)
      +cells = Lc.Cells(Fu.Tested(k, f, nw, i), False{})
      +l = K.le.trans(a2, Nat.max(a2, a3), Nat.max(a1, Nat.max(a2, a3)), Lc.max.l(a2, a3), Lc.max.r(a1, Nat.max(a2, a3)))
      Li.lin([n, a2, b, Nat.max(a1, Nat.max(a2, a3))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (back.le(n, Fi.Gain(Fi.Cls.mid{}, nw, t), 123n, w2, m, b, 47n, 47n, mid.of(f, nw, i, k, s, Nat.add(m, b), four, cells, t, u, e14, tested.seen(k, f, nw, i, N.fits.pred(32n, t, N.fits.more(14n, 18n, 1n+t, e14))), h2(U32.from_nat(t), Home(cells, U32.from_nat(t)))), gain.mid(nw, t, four, more.locals(Nat.is_le(127n, t), t, {==}, e7)), {==}), (l, {==})))
    case False{} False{}:
      +t = Fi.Top(i, nw)
      +u = Fi.top.ge(i, nw)
      +n = Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)})), s)
      +w2 = Nat.mul(2n, nw)
      +a1 = Nat.add(42n, Nat.add(w2, x))
      +a2 = Nat.sub(Nat.add(47n, Nat.add(w2, m)), 123n)
      +a3 = Nat.sub(Nat.add(61n, Nat.add(w2, y)), 5000n)
      +cells = Lc.Cells(Fu.Tested(k, f, nw, i), False{})
      +l = K.le.trans(a3, Nat.max(a2, a3), Nat.max(a1, Nat.max(a2, a3)), Lc.max.r(a2, a3), Lc.max.r(a1, Nat.max(a2, a3)))
      Li.lin([n, a3, b, Nat.max(a1, Nat.max(a2, a3))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (back.le(n, Fi.Gain(Fi.Cls.large{}, nw, t), 5000n, w2, y, b, 60n, 61n, large.of(Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}), f, nw, i, k, s, Nat.add(y, b), four, h3), gain.large(nw, t, four, many(Nat.is_le(1671n, t), 14n, t, 1671n, {==}, {==}, e14)), {==}), (l, {==})))

# FACT: the function f of nw words with the code of g, and s more bytes, is at most its cost and b
# more, when the code is so in each class
def fun.load(g: Sl.Gen, +f: Nt.Fn, +nw: Nat, +s: Nat, +b: Nat, +x: Nat, +m: Nat, +y: Nat, +four: Four(nw),
  h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(g, Fi.Cls.small{}, nw, t, w, 0n, s, Nat.add(x, b)), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(g, Fi.Cls.mid{}, nw, t, w, 0n, s, Nat.add(m, b)),
  h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(g, Fi.Cls.large{}, nw, t, w, 0n, s, Nat.add(y, b))) -> {Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(Sl.Gen.fun(g, f, nw))), s), Nat.add(By.Fun.cost(nw, x, m, y), b)) == True{} : Bool}:
  match g:
    case Sl.Gen{+i, +k}:
      %Equal.sym(Nt.Fun, Sl.Fun.of(k, f, nw, i), Nt.Fun{f, nw, Fu.Tested(k, f, nw, i)}, tested.fun(k, f, nw, i)) : {Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(_)), s), Nat.add(By.Fun.cost(nw, x, m, y), b)) == True{} : Bool}
      fun.pick(N.fits(7n, 1n+Fi.Top(i, nw)), N.fits(14n, 1n+Fi.Top(i, nw)), f, nw, i, k, s, b, x, m, y, four, {==}, {==}, h1, h2, h3)
