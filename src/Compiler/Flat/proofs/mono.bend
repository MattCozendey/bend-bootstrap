# flat: the count of bytes.bend is monotone
# =========================================
#
# When less is known of the environment, or its values take more bytes, then a slim code does
# not take fewer bytes. So each case of the main proof (load.bend) needs only the worst
# environment.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/lin.bend as Li
import ./asks.bend as A
import ./bytes.bend as By

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# The order
# ---------

# a value that is known as x costs no more than one that is known as y. A list that the block
# made is below one that it did not make when its parts are below what that one gives
def Below(x: By.Know, y: By.Know, +big: Bool) -> Data:
  match x y:
    case By.Know.at{v} By.Know.at{w}:
      Le(v, w)
    case By.Know.list{a, b} By.Know.at{w}:
      K.P2(Le(By.Two(big, 2n, 6n), w), K.P2(Below(a, By.Know.head(big), big), Below(b, By.Know.tail(), big)))
    case By.Know.lab{} By.Know.at{w}:
      Le(7n, w)
    case By.Know.nil{} By.Know.at{w}:
      Le(7n, w)
    case By.Know.imm{} By.Know.at{w}:
      Le(8n, w)
    case By.Know.list{a, b} By.Know.list{c, d}:
      K.P2(Below(a, c, big), Below(b, d, big))
    case By.Know.lab{} By.Know.lab{}:
      Ok(True{})
    case By.Know.nil{} By.Know.nil{}:
      Ok(True{})
    case By.Know.imm{} By.Know.imm{}:
      Ok(True{})
    case _ _:
      Ok(False{})

def All(xs: List<&2, By.Know>, ys: List<&2, By.Know>, +big: Bool) -> Data:
  match xs ys:
    case Nil{} Nil{}:
      Ok(True{})
    case Con{x, r} Con{y, s}:
      K.P2(Below(x, y, big), All(r, s, big))
    case _ _:
      Ok(False{})

def bytes.le(x: By.Know, y: By.Know, +big: Bool, h: Below(x, y, big)) -> Le(By.Know.bytes(x, big), By.Know.bytes(y, big)):
  match x y:
    case By.Know.at{+v} By.Know.at{+w}:
      h
    case By.Know.at{+v} By.Know.list{+c, +d}:
      K.ff(Le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.list{c, d}, big)), h)
    case By.Know.at{+v} By.Know.lab{}:
      K.ff(Le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.lab{}, big)), h)
    case By.Know.at{+v} By.Know.nil{}:
      K.ff(Le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.nil{}, big)), h)
    case By.Know.at{+v} By.Know.imm{}:
      K.ff(Le(By.Know.bytes(By.Know.at{v}, big), By.Know.bytes(By.Know.imm{}, big)), h)
    case By.Know.list{+a, +b} By.Know.at{+w}:
      K.p2.fst(Le(By.Two(big, 2n, 6n), w), K.P2(Below(a, By.Know.head(big), big), Below(b, By.Know.tail(), big)), h)
    case By.Know.list{+a, +b} By.Know.list{+c, +d}:
      K.le.refl(By.Two(big, 2n, 6n))
    case By.Know.list{+a, +b} By.Know.lab{}:
      K.ff(Le(By.Know.bytes(By.Know.list{a, b}, big), By.Know.bytes(By.Know.lab{}, big)), h)
    case By.Know.list{+a, +b} By.Know.nil{}:
      K.ff(Le(By.Know.bytes(By.Know.list{a, b}, big), By.Know.bytes(By.Know.nil{}, big)), h)
    case By.Know.list{+a, +b} By.Know.imm{}:
      K.ff(Le(By.Know.bytes(By.Know.list{a, b}, big), By.Know.bytes(By.Know.imm{}, big)), h)
    case By.Know.lab{} By.Know.at{+w}:
      h
    case By.Know.lab{} By.Know.list{+c, +d}:
      K.ff(Le(By.Know.bytes(By.Know.lab{}, big), By.Know.bytes(By.Know.list{c, d}, big)), h)
    case By.Know.lab{} By.Know.lab{}:
      {==}
    case By.Know.lab{} By.Know.nil{}:
      K.ff(Le(By.Know.bytes(By.Know.lab{}, big), By.Know.bytes(By.Know.nil{}, big)), h)
    case By.Know.lab{} By.Know.imm{}:
      K.ff(Le(By.Know.bytes(By.Know.lab{}, big), By.Know.bytes(By.Know.imm{}, big)), h)
    case By.Know.nil{} By.Know.at{+w}:
      h
    case By.Know.nil{} By.Know.list{+c, +d}:
      K.ff(Le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.list{c, d}, big)), h)
    case By.Know.nil{} By.Know.lab{}:
      K.ff(Le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.lab{}, big)), h)
    case By.Know.nil{} By.Know.nil{}:
      {==}
    case By.Know.nil{} By.Know.imm{}:
      K.ff(Le(By.Know.bytes(By.Know.nil{}, big), By.Know.bytes(By.Know.imm{}, big)), h)
    case By.Know.imm{} By.Know.at{+w}:
      h
    case By.Know.imm{} By.Know.list{+c, +d}:
      K.ff(Le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.list{c, d}, big)), h)
    case By.Know.imm{} By.Know.lab{}:
      K.ff(Le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.lab{}, big)), h)
    case By.Know.imm{} By.Know.nil{}:
      K.ff(Le(By.Know.bytes(By.Know.imm{}, big), By.Know.bytes(By.Know.nil{}, big)), h)
    case By.Know.imm{} By.Know.imm{}:
      {==}

def refl(x: By.Know, +big: Bool) -> Below(x, x, big):
  match x:
    case By.Know.at{+w}:
      K.le.refl(w)
    case By.Know.list{+a, +b}:
      (refl(a, big), refl(b, big))
    case By.Know.lab{}:
      {==}
    case By.Know.nil{}:
      {==}
    case By.Know.imm{}:
      {==}

def all.refl(xs: List<&2, By.Know>, +big: Bool) -> All(xs, xs, big):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      (refl(x, big), all.refl(rest, big))

def Opt(a: Maybe<&2, By.Know>, b: Maybe<&2, By.Know>, +big: Bool) -> Data:
  match a b:
    case Some{x} Some{y}:
      Below(x, y, big)
    case None{} None{}:
      Ok(True{})
    case _ _:
      Ok(False{})

def or.le(a: Maybe<&2, By.Know>, b: Maybe<&2, By.Know>, -big: Bool, h: Opt(a, b, big)) -> Below(By.Know.or(a), By.Know.or(b), big):
  match a b:
    case Some{_} Some{_}:
      h
    case None{} None{}:
      {==}
    case Some{+x} None{}:
      K.ff(Below(x, By.Know.imm{}, big), h)
    case None{} Some{+y}:
      K.ff(Below(By.Know.imm{}, y, big), h)

def get.le(xs: List<&2, By.Know>, ys: List<&2, By.Know>, i: Nat, -big: Bool, h: All(xs, ys, big)) -> Opt(List.get(&2, By.Know, xs, i), List.get(&2, By.Know, ys, i), big):
  match xs ys i:
    case Nil{} Nil{} _:
      {==}
    case Con{+x, +r} Con{+y, +s} 0n:
      K.p2.fst(Below(x, y, big), All(r, s, big), h)
    case Con{+x, +r} Con{+y, +s} 1n+(+p):
      get.le(r, s, p, big, K.p2.snd(Below(x, y, big), All(r, s, big), h))
    case Nil{} Con{+y, +s} +i0:
      K.ff(Opt(List.get(&2, By.Know, Nil{}, i0), List.get(&2, By.Know, Con{y, s}, i0), big), h)
    case Con{+x, +r} Nil{} +i0:
      K.ff(Opt(List.get(&2, By.Know, Con{x, r}, i0), List.get(&2, By.Know, Nil{}, i0), big), h)

# what is known of an atom
def know.le(a: Cd.Atom, +e: List<&2, By.Know>, +f: List<&2, By.Know>, -big: Bool, h: All(e, f, big)) -> Below(By.Atom.know(a, e), By.Atom.know(a, f), big):
  match a:
    case Cd.Atom.loc{+i}:
      or.le(List.get(&2, By.Know, e, i), List.get(&2, By.Know, f, i), big, get.le(e, f, i, big, h))
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

def atoms.le(as: List<&2, Cd.Atom>, +e: List<&2, By.Know>, +f: List<&2, By.Know>, -big: Bool, +h: All(e, f, big)) -> All(By.Atoms.know(as, e), By.Atoms.know(as, f), big):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      (know.le(a, e, f, big, h), atoms.le(rest, e, f, big, h))

def with.le(e: List<&2, By.Know>, f: List<&2, By.Know>, +xs: List<&2, By.Know>, +ys: List<&2, By.Know>, -big: Bool, h: All(e, f, big), g: All(xs, ys, big)) -> All(By.Env.with(e, xs), By.Env.with(f, ys), big):
  match e f:
    case Nil{} Nil{}:
      g
    case Con{_, +r} Con{_, +s}:
      (x, y) = h
      (x, with.le(r, s, xs, ys, big, y, g))
    case Nil{} Con{+y, +s}:
      K.ff(All(By.Env.with(Nil{}, xs), By.Env.with(Con{y, s}, ys), big), h)
    case Con{+x, +r} Nil{}:
      K.ff(All(By.Env.with(Con{x, r}, xs), By.Env.with(Nil{}, ys), big), h)

# Captured values
# ---------------

# a captured value takes 6 to 8 bytes
def cap.le(v: Nat, w: Nat, h: Le(v, w)) -> Le(By.Cap.bytes(v), By.Cap.bytes(w)):
  match v w:
    case 0n 0n:
      {==}
    case 0n 1n:
      {==}
    case 0n 2n:
      {==}
    case 0n 3n:
      {==}
    case 0n 4n:
      {==}
    case 0n 5n:
      {==}
    case 0n 6n:
      {==}
    case 0n 7n:
      {==}
    case 0n 8n:
      {==}
    case 0n 9n+_:
      {==}
    case 1n 0n:
      K.ff(Le(By.Cap.bytes(1n), By.Cap.bytes(0n)), h)
    case 1n 1n:
      {==}
    case 1n 2n:
      {==}
    case 1n 3n:
      {==}
    case 1n 4n:
      {==}
    case 1n 5n:
      {==}
    case 1n 6n:
      {==}
    case 1n 7n:
      {==}
    case 1n 8n:
      {==}
    case 1n 9n+_:
      {==}
    case 2n 0n:
      K.ff(Le(By.Cap.bytes(2n), By.Cap.bytes(0n)), h)
    case 2n 1n:
      K.ff(Le(By.Cap.bytes(2n), By.Cap.bytes(1n)), h)
    case 2n 2n:
      {==}
    case 2n 3n:
      {==}
    case 2n 4n:
      {==}
    case 2n 5n:
      {==}
    case 2n 6n:
      {==}
    case 2n 7n:
      {==}
    case 2n 8n:
      {==}
    case 2n 9n+_:
      {==}
    case 3n 0n:
      K.ff(Le(By.Cap.bytes(3n), By.Cap.bytes(0n)), h)
    case 3n 1n:
      K.ff(Le(By.Cap.bytes(3n), By.Cap.bytes(1n)), h)
    case 3n 2n:
      K.ff(Le(By.Cap.bytes(3n), By.Cap.bytes(2n)), h)
    case 3n 3n:
      {==}
    case 3n 4n:
      {==}
    case 3n 5n:
      {==}
    case 3n 6n:
      {==}
    case 3n 7n:
      {==}
    case 3n 8n:
      {==}
    case 3n 9n+_:
      {==}
    case 4n 0n:
      K.ff(Le(By.Cap.bytes(4n), By.Cap.bytes(0n)), h)
    case 4n 1n:
      K.ff(Le(By.Cap.bytes(4n), By.Cap.bytes(1n)), h)
    case 4n 2n:
      K.ff(Le(By.Cap.bytes(4n), By.Cap.bytes(2n)), h)
    case 4n 3n:
      K.ff(Le(By.Cap.bytes(4n), By.Cap.bytes(3n)), h)
    case 4n 4n:
      {==}
    case 4n 5n:
      {==}
    case 4n 6n:
      {==}
    case 4n 7n:
      {==}
    case 4n 8n:
      {==}
    case 4n 9n+_:
      {==}
    case 5n 0n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(0n)), h)
    case 5n 1n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(1n)), h)
    case 5n 2n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(2n)), h)
    case 5n 3n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(3n)), h)
    case 5n 4n:
      K.ff(Le(By.Cap.bytes(5n), By.Cap.bytes(4n)), h)
    case 5n 5n:
      {==}
    case 5n 6n:
      {==}
    case 5n 7n:
      {==}
    case 5n 8n:
      {==}
    case 5n 9n+_:
      {==}
    case 6n 0n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(0n)), h)
    case 6n 1n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(1n)), h)
    case 6n 2n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(2n)), h)
    case 6n 3n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(3n)), h)
    case 6n 4n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(4n)), h)
    case 6n 5n:
      K.ff(Le(By.Cap.bytes(6n), By.Cap.bytes(5n)), h)
    case 6n 6n:
      {==}
    case 6n 7n:
      {==}
    case 6n 8n:
      {==}
    case 6n 9n+_:
      {==}
    case 7n 0n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(0n)), h)
    case 7n 1n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(1n)), h)
    case 7n 2n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(2n)), h)
    case 7n 3n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(3n)), h)
    case 7n 4n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(4n)), h)
    case 7n 5n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(5n)), h)
    case 7n 6n:
      K.ff(Le(By.Cap.bytes(7n), By.Cap.bytes(6n)), h)
    case 7n 7n:
      {==}
    case 7n 8n:
      {==}
    case 7n 9n+_:
      {==}
    case 8n 0n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(0n)), h)
    case 8n 1n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(1n)), h)
    case 8n 2n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(2n)), h)
    case 8n 3n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(3n)), h)
    case 8n 4n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(4n)), h)
    case 8n 5n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(5n)), h)
    case 8n 6n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(6n)), h)
    case 8n 7n:
      K.ff(Le(By.Cap.bytes(8n), By.Cap.bytes(7n)), h)
    case 8n 8n:
      {==}
    case 8n 9n+_:
      {==}
    case 9n+(+p) 0n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(0n)), h)
    case 9n+(+p) 1n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(1n)), h)
    case 9n+(+p) 2n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(2n)), h)
    case 9n+(+p) 3n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(3n)), h)
    case 9n+(+p) 4n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(4n)), h)
    case 9n+(+p) 5n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(5n)), h)
    case 9n+(+p) 6n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(6n)), h)
    case 9n+(+p) 7n:
      K.ff(Le(By.Cap.bytes(9n+p), By.Cap.bytes(7n)), h)
    case 9n+_ 8n:
      {==}
    case 9n+_ 9n+_:
      {==}

def cap.six(w: Nat) -> Le(6n, By.Cap.bytes(w)):
  match w:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n+_:
      {==}

def cap.seven(w: Nat, h: Le(7n, w)) -> Le(7n, By.Cap.bytes(w)):
  match w:
    case 0n:
      K.ff(Le(7n, By.Cap.bytes(0n)), h)
    case 1n:
      K.ff(Le(7n, By.Cap.bytes(1n)), h)
    case 2n:
      K.ff(Le(7n, By.Cap.bytes(2n)), h)
    case 3n:
      K.ff(Le(7n, By.Cap.bytes(3n)), h)
    case 4n:
      K.ff(Le(7n, By.Cap.bytes(4n)), h)
    case 5n:
      K.ff(Le(7n, By.Cap.bytes(5n)), h)
    case 6n:
      K.ff(Le(7n, By.Cap.bytes(6n)), h)
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n+_:
      {==}

def cap.eight(w: Nat, h: Le(8n, w)) -> Le(8n, By.Cap.bytes(w)):
  match w:
    case 0n:
      K.ff(Le(8n, By.Cap.bytes(0n)), h)
    case 1n:
      K.ff(Le(8n, By.Cap.bytes(1n)), h)
    case 2n:
      K.ff(Le(8n, By.Cap.bytes(2n)), h)
    case 3n:
      K.ff(Le(8n, By.Cap.bytes(3n)), h)
    case 4n:
      K.ff(Le(8n, By.Cap.bytes(4n)), h)
    case 5n:
      K.ff(Le(8n, By.Cap.bytes(5n)), h)
    case 6n:
      K.ff(Le(8n, By.Cap.bytes(6n)), h)
    case 7n:
      K.ff(Le(8n, By.Cap.bytes(7n)), h)
    case 8n:
      {==}
    case 9n+_:
      {==}

# what a block knows of the values that it captures
def caps.le(xs: List<&2, By.Know>, ys: List<&2, By.Know>, +us: List<&2, By.Know>, +vs: List<&2, By.Know>, -big: Bool, -big2: Bool, h: All(xs, ys, big), g: All(us, vs, big2)) -> All(By.Caps.know(xs, us), By.Caps.know(ys, vs), big2):
  match xs ys:
    case Nil{} Nil{}:
      g
    case Con{By.Know.at{+v}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (cap.le(v, w, e), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.at{+v}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.at{v}, r}, us), By.Caps.know(Con{By.Know.list{c, d}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.lab{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.at{v}, r}, us), By.Caps.know(Con{By.Know.lab{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.nil{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.at{v}, r}, us), By.Caps.know(Con{By.Know.nil{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.imm{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.at{v}, r}, us), By.Caps.know(Con{By.Know.imm{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.at{+w}, +s}:
      (_, z) = h
      (cap.six(w), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.list{+c, +d}, +s}:
      (_, z) = h
      ({==}, caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.lab{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.list{a, b}, r}, us), By.Caps.know(Con{By.Know.lab{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.nil{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.list{a, b}, r}, us), By.Caps.know(Con{By.Know.nil{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.imm{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.list{a, b}, r}, us), By.Caps.know(Con{By.Know.imm{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (cap.seven(w, e), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.lab{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.lab{}, r}, us), By.Caps.know(Con{By.Know.list{c, d}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.lab{}, +s}:
      (_, z) = h
      ({==}, caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.lab{}, +r} Con{By.Know.nil{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.lab{}, r}, us), By.Caps.know(Con{By.Know.nil{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.imm{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.lab{}, r}, us), By.Caps.know(Con{By.Know.imm{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (cap.seven(w, e), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.nil{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.nil{}, r}, us), By.Caps.know(Con{By.Know.list{c, d}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.lab{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.nil{}, r}, us), By.Caps.know(Con{By.Know.lab{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.nil{}, +s}:
      (_, z) = h
      ({==}, caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.nil{}, +r} Con{By.Know.imm{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.nil{}, r}, us), By.Caps.know(Con{By.Know.imm{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (cap.eight(w, e), caps.le(r, s, us, vs, big, big2, z, g))
    case Con{By.Know.imm{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.imm{}, r}, us), By.Caps.know(Con{By.Know.list{c, d}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.lab{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.imm{}, r}, us), By.Caps.know(Con{By.Know.lab{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.nil{}, +s}:
      K.ff(All(By.Caps.know(Con{By.Know.imm{}, r}, us), By.Caps.know(Con{By.Know.nil{}, s}, vs), big2), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.imm{}, +s}:
      (_, z) = h
      ({==}, caps.le(r, s, us, vs, big, big2, z, g))
    case Nil{} Con{+y, +s}:
      K.ff(All(By.Caps.know(Nil{}, us), By.Caps.know(Con{y, s}, vs), big2), h)
    case Con{+x, +r} Nil{}:
      K.ff(All(By.Caps.know(Con{x, r}, us), By.Caps.know(Nil{}, vs), big2), h)

def cell.nine(big: Bool) -> Le(By.Two(big, 9n, 20n), Nat.add(By.Two(big, 7n, 14n), By.Two(big, 2n, 6n))):
  match big:
    case False{}:
      {==}
    case True{}:
      {==}

# the bytes that put them into the cell
def caps.bytes(xs: List<&2, By.Know>, ys: List<&2, By.Know>, +big: Bool, h: All(xs, ys, big)) -> Le(By.Caps.bytes(xs, big), By.Caps.bytes(ys, big)):
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{By.Know.at{+v}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      +t = By.Two(big, 7n, 14n)
      Li.lin([v, w, By.Caps.bytes(r, big), By.Caps.bytes(s, big), t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (e, (caps.bytes(r, s, big, z), {==})))
    case Con{By.Know.at{+v}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.at{v}, r}, big), By.Caps.bytes(Con{By.Know.list{c, d}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.lab{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.at{v}, r}, big), By.Caps.bytes(Con{By.Know.lab{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.nil{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.at{v}, r}, big), By.Caps.bytes(Con{By.Know.nil{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.at{+v}, +r} Con{By.Know.imm{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.at{v}, r}, big), By.Caps.bytes(Con{By.Know.imm{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.at{+w}, +s}:
      (e, z) = h
      (e1, _) = e
      +t = By.Two(big, 7n, 14n)
      Li.lin([By.Two(big, 9n, 20n), t, By.Two(big, 2n, 6n), w, By.Caps.bytes(r, big), By.Caps.bytes(s, big)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}, {==}, (cell.nine(big), (e1, (caps.bytes(r, s, big, z), {==}))))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.list{+c, +d}, +s}:
      (_, z) = h
      +t = By.Two(big, 9n, 20n)
      Li.lin([By.Caps.bytes(r, big), By.Caps.bytes(s, big), t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (caps.bytes(r, s, big, z), {==}))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.lab{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.list{a, b}, r}, big), By.Caps.bytes(Con{By.Know.lab{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.nil{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.list{a, b}, r}, big), By.Caps.bytes(Con{By.Know.nil{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.list{+a, +b}, +r} Con{By.Know.imm{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.list{a, b}, r}, big), By.Caps.bytes(Con{By.Know.imm{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.at{+w}, +s}:
      (_, z) = h
      +t = By.Two(big, 7n, 14n)
      Li.lin([By.Caps.bytes(r, big), By.Caps.bytes(s, big), t, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, {==}, (caps.bytes(r, s, big, z), {==}))
    case Con{By.Know.lab{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.lab{}, r}, big), By.Caps.bytes(Con{By.Know.list{c, d}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.lab{}, +s}:
      (_, z) = h
      caps.bytes(r, s, big, z)
    case Con{By.Know.lab{}, +r} Con{By.Know.nil{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.lab{}, r}, big), By.Caps.bytes(Con{By.Know.nil{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.lab{}, +r} Con{By.Know.imm{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.lab{}, r}, big), By.Caps.bytes(Con{By.Know.imm{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.at{+w}, +s}:
      (_, z) = h
      +t = By.Two(big, 7n, 14n)
      Li.lin([By.Caps.bytes(r, big), By.Caps.bytes(s, big), t, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, {==}, (caps.bytes(r, s, big, z), {==}))
    case Con{By.Know.nil{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.nil{}, r}, big), By.Caps.bytes(Con{By.Know.list{c, d}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.lab{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.nil{}, r}, big), By.Caps.bytes(Con{By.Know.lab{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.nil{}, +r} Con{By.Know.nil{}, +s}:
      (_, z) = h
      caps.bytes(r, s, big, z)
    case Con{By.Know.nil{}, +r} Con{By.Know.imm{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.nil{}, r}, big), By.Caps.bytes(Con{By.Know.imm{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.at{+w}, +s}:
      (_, z) = h
      +t = By.Two(big, 7n, 14n)
      Li.lin([By.Caps.bytes(r, big), By.Caps.bytes(s, big), t, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, {==}, (caps.bytes(r, s, big, z), {==}))
    case Con{By.Know.imm{}, +r} Con{By.Know.list{+c, +d}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.imm{}, r}, big), By.Caps.bytes(Con{By.Know.list{c, d}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.lab{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.imm{}, r}, big), By.Caps.bytes(Con{By.Know.lab{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.nil{}, +s}:
      K.ff(Le(By.Caps.bytes(Con{By.Know.imm{}, r}, big), By.Caps.bytes(Con{By.Know.nil{}, s}, big)), K.p2.fst(Ok(False{}), All(r, s, big), h))
    case Con{By.Know.imm{}, +r} Con{By.Know.imm{}, +s}:
      (_, z) = h
      caps.bytes(r, s, big, z)
    case Nil{} Con{+y, +s}:
      K.ff(Le(0n, By.Caps.bytes(Con{y, s}, big)), h)
    case Con{+x, +r} Nil{}:
      K.ff(Le(By.Caps.bytes(Con{x, r}, big), 0n), h)

# Pending cells
# -------------

def L(big: Bool) -> Nat:
  By.Two(big, 4n, 7n)

def implies(l: Bool, m: Bool) -> Data:
  Ok(Bool.or(Bool.not(l), m))

def late.le(l: Bool, m: Bool, +big: Bool, h: implies(l, m)) -> Le(By.Late(l, big), By.Late(m, big)):
  match l m:
    case False{} +m0:
      K.le.of_zero(By.Late(m0, big))
    case True{} True{}:
      K.le.refl(L(big))
    case True{} False{}:
      K.ff(Le(By.Late(True{}, big), By.Late(False{}, big)), h)

def fill.le(l: Bool, m: Bool, +big: Bool, h: implies(l, m)) -> Le(By.Fill(l, big), By.Fill(m, big)):
  match l m:
    case False{} +m0:
      K.le.of_zero(By.Fill(m0, big))
    case True{} True{}:
      K.le.refl(By.Fill(True{}, big))
    case True{} False{}:
      K.ff(Le(By.Fill(True{}, big), By.Fill(False{}, big)), h)

# a list taken apart with pending cells, or with none. s: how often the rest pays for them
def open.late(x: By.Know, big: Bool, +c: Cd.Code, +e: List<&2, By.Know>, +k: Nat, +s: Nat,
  ih: @+a: By.Know -> @+b: By.Know -> Le(By.Code.bytes(c, big, By.Env.with(e, [a, b]), k, True{}), Nat.add(By.Code.bytes(c, big, By.Env.with(e, [a, b]), k, False{}), Nat.mul(L(big), s)))) ->
  Le(By.Open.bytes(x, big, True{}, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), Nat.add(By.Open.bytes(x, big, False{}, x => y => l => By.Code.bytes(c, big, By.Env.with(e, [x, y]), k, l)), Nat.mul(L(big), Nat.max(1n, s)))):
  match x big:
    case By.Know.at{+w} False{}:
      +w0 = By.Know.bytes(By.Know.at{w}, False{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.head(False{}), By.Know.tail()]), k, False{})], [Li.Hy{4n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.list{+a, +b} False{}:
      Li.lin([By.Code.bytes(c, False{}, By.Env.with(e, [a, b]), k, True{}), By.Code.bytes(c, False{}, By.Env.with(e, [a, b]), k, False{}), s, Nat.max(1n, s)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{4n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, {==}, (ih(a, b), (A.max.r(1n, s), {==})))
    case By.Know.lab{} False{}:
      +w0 = By.Know.bytes(By.Know.lab{}, False{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.head(False{}), By.Know.tail()]), k, False{})], [Li.Hy{4n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.nil{} False{}:
      +w0 = By.Know.bytes(By.Know.nil{}, False{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.head(False{}), By.Know.tail()]), k, False{})], [Li.Hy{4n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.imm{} False{}:
      +w0 = By.Know.bytes(By.Know.imm{}, False{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.head(False{}), By.Know.tail()]), k, False{})], [Li.Hy{4n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.at{+w} True{}:
      +w0 = By.Know.bytes(By.Know.at{w}, True{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.head(True{}), By.Know.tail()]), k, False{})], [Li.Hy{7n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.list{+a, +b} True{}:
      Li.lin([By.Code.bytes(c, True{}, By.Env.with(e, [a, b]), k, True{}), By.Code.bytes(c, True{}, By.Env.with(e, [a, b]), k, False{}), s, Nat.max(1n, s)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{7n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{3n}}}, {==}, (ih(a, b), (A.max.r(1n, s), {==})))
    case By.Know.lab{} True{}:
      +w0 = By.Know.bytes(By.Know.lab{}, True{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.head(True{}), By.Know.tail()]), k, False{})], [Li.Hy{7n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.nil{} True{}:
      +w0 = By.Know.bytes(By.Know.nil{}, True{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.head(True{}), By.Know.tail()]), k, False{})], [Li.Hy{7n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))
    case By.Know.imm{} True{}:
      +w0 = By.Know.bytes(By.Know.imm{}, True{})
      Li.lin([Nat.max(1n, s), Nat.double(w0), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.head(True{}), By.Know.tail()]), k, False{})], [Li.Hy{7n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.v{0n}}}, {==}, (A.max.l(1n, s), {==}))

def mat.late(x: By.Know, big: Bool, +h: Nat, +h2: Nat, +m: Nat, +m2: Nat, +s: Nat, +t: Nat, i: Le(h, Nat.add(h2, Nat.mul(L(big), s))), j: Le(m, Nat.add(m2, Nat.mul(L(big), t)))) ->
  Le(By.Mat.bytes(x, big, True{}, h, m), Nat.add(By.Mat.bytes(x, big, False{}, h2, m2), Nat.mul(L(big), 2n+Nat.add(s, t)))):
  match x big:
    case By.Know.at{+w} False{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.at{w}, False{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.list{+a, +b} False{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.list{a, b}, False{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.lab{} False{}:
      +y = Nat.max(h2, m2)
      A.max.le(h, m, Nat.add(y, Nat.mul(4n, 2n+Nat.add(s, t))),
        Li.lin([h, h2, s, y, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}}, {==}, (i, (A.max.l(h2, m2), {==}))),
        Li.lin([m, m2, t, y, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}}}, {==}, (j, (A.max.r(h2, m2), {==}))))
    case By.Know.nil{} False{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.nil{}, False{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.imm{} False{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.imm{}, False{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.at{+w} True{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.at{w}, True{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.list{+a, +b} True{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.list{a, b}, True{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.lab{} True{}:
      +y = Nat.max(h2, m2)
      A.max.le(h, m, Nat.add(y, Nat.mul(7n, 2n+Nat.add(s, t))),
        Li.lin([h, h2, s, y, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}}, {==}, (i, (A.max.l(h2, m2), {==}))),
        Li.lin([m, m2, t, y, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}}}, {==}, (j, (A.max.r(h2, m2), {==}))))
    case By.Know.nil{} True{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.nil{}, True{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.imm{} True{}:
      +w0 = Nat.double(By.Know.bytes(By.Know.imm{}, True{}))
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))

def more.late(x: By.Know, big: Bool, +h: Nat, +h2: Nat, +m: Nat, +m2: Nat, +s: Nat, +t: Nat, i: Le(h, Nat.add(h2, Nat.mul(L(big), s))), j: Le(m, Nat.add(m2, Nat.mul(L(big), t)))) ->
  Le(By.More.bytes(x, big, True{}, h, m), Nat.add(By.More.bytes(x, big, False{}, h2, m2), Nat.mul(L(big), 1n+Nat.add(s, t)))):
  match x big:
    case By.Know.at{+w} False{}:
      +w0 = By.Know.bytes(By.Know.at{w}, False{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.list{+a, +b} False{}:
      Li.lin([h, h2, s, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, {==}, (i, {==}))
    case By.Know.lab{} False{}:
      +w0 = By.Know.bytes(By.Know.lab{}, False{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.nil{} False{}:
      Li.lin([m, m2, t, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}}, {==}, (j, {==}))
    case By.Know.imm{} False{}:
      +w0 = By.Know.bytes(By.Know.imm{}, False{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.at{+w} True{}:
      +w0 = By.Know.bytes(By.Know.at{w}, True{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.list{+a, +b} True{}:
      Li.lin([h, h2, s, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, {==}, (i, {==}))
    case By.Know.lab{} True{}:
      +w0 = By.Know.bytes(By.Know.lab{}, True{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))
    case By.Know.nil{} True{}:
      Li.lin([m, m2, t, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}}, {==}, (j, {==}))
    case By.Know.imm{} True{}:
      +w0 = By.Know.bytes(By.Know.imm{}, True{})
      Li.lin([h, h2, s, m, m2, t, w0], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{7n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}}}, {==}, (i, (j, {==})))

def mul.le(n: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(n, a), Nat.mul(n, b)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      A.le.sum(a, b, Nat.mul(p, a), Nat.mul(p, b), h, mul.le(p, a, b, h))

# a function or a thunk: only one that captures nothing leaves the cells pending
def hold.late(n: Nat, +big: Bool, +c: Cd.Code, +e: List<&2, By.Know>, +k: Nat, +s: Nat,
  ih: Le(By.Code.bytes(c, big, By.Env.with(e, [By.Know.imm{}]), k, True{}), Nat.add(By.Code.bytes(c, big, By.Env.with(e, [By.Know.imm{}]), k, False{}), Nat.mul(L(big), s)))) ->
  Le(By.Code.bytes(c, big, By.Env.with(e, [By.Hold.know(n, big)]), k, By.Hold.late(n, True{})), Nat.add(By.Code.bytes(c, big, By.Env.with(e, [By.Hold.know(n, big)]), k, By.Hold.late(n, False{})), Nat.mul(L(big), Nat.max(1n, s)))):
  match n:
    case 0n:
      +x = By.Code.bytes(c, big, By.Env.with(e, [By.Know.imm{}]), k, True{})
      +y = By.Code.bytes(c, big, By.Env.with(e, [By.Know.imm{}]), k, False{})
      K.le.trans(x, Nat.add(y, Nat.mul(L(big), s)), Nat.add(y, Nat.mul(L(big), Nat.max(1n, s))), ih, K.le.mono(y, Nat.mul(L(big), s), Nat.mul(L(big), Nat.max(1n, s)), mul.le(L(big), s, Nat.max(1n, s), A.max.r(1n, s))))
    case 1n+_:
      K.le.add(By.Code.bytes(c, big, By.Env.with(e, [By.Know.loc(big)]), k, True{}), Nat.mul(L(big), Nat.max(1n, s)))

# what the pending cells add to the bytes of c
def saves.le(c: Cd.Code, big: Bool, +e: List<&2, By.Know>, +k: Nat) -> Le(By.Code.bytes(c, big, e, k, True{}), Nat.add(By.Code.bytes(c, big, e, k, False{}), Nat.mul(L(big), By.Code.saves(c)))):
  match c big:
    case Cd.Code.stuck{} False{}:
      Li.lin([], Nil{}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.k{0n}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.ret{+a} False{}:
      Li.lin([Nat.double(k), By.Atom.bytes(a, e, False{})], Nil{}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.lit{+v} False{}:
      K.le.add(By.Code.bytes(Cd.Code.lit{v}, False{}, e, k, True{}), Nat.mul(4n, 0n))
    case Cd.Code.eval{+a} False{}:
      Li.lin([Nat.mul(4n, k), Nat.mul(8n, By.Atom.bytes(a, e, False{}))], Nil{}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{62n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{3n}}}, {==}, {==})
    case Cd.Code.app{+d, +f, +x} False{}:
      Li.lin([By.Two(d, 39n, 46n), k, Nat.mul(5n, By.Atom.bytes(f, e, False{})), By.Atom.bytes(x, e, False{})], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.mul{4n, Li.Ex.k{2n}}}, {==}, {==})
    case Cd.Code.apply{+t, +f, +p} False{}:
      Li.lin([k, By.Atom.bytes(f, e, False{}), By.Atom.bytes(p, e, False{})], Nil{}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.call{+key, +as} False{}:
      Li.lin([k, By.Args.bytes(as, e, False{})], Nil{}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.jump{+key} False{}:
      Li.lin([k], Nil{}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.min{+a, +b} False{}:
      Li.lin([Nat.double(k), By.Atom.bytes(a, e, False{}), By.Atom.bytes(b, e, False{})], Nil{}, Li.Ex.add{Li.Ex.k{41n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{41n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.push{+f, +as, +c} False{}:
      K.le.add(By.Code.bytes(Cd.Code.push{f, as, c}, False{}, e, k, True{}), Nat.mul(4n, 0n))
    case Cd.Code.pap{+key, +d, +a, +c} False{}:
      K.le.add(By.Code.bytes(Cd.Code.pap{key, d, a, c}, False{}, e, k, True{}), Nat.mul(4n, 0n))
    case Cd.Code.tup{+q, +a, +b, +c} False{}:
      K.le.add(By.Code.bytes(Cd.Code.tup{q, a, b, c}, False{}, e, k, True{}), Nat.mul(4n, 0n))
    case Cd.Code.clo{+d, +f, +as, +c} False{}:
      +xs = By.Atoms.know(as, e)
      +n = By.Caps.count(xs)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +b = By.Block.bytes(f, fe, By.Fun.words(d), 2n, By.Code.bytes(f, False{}, fe, 2n, False{}), By.Code.bytes(f, True{}, fe, 2n, False{}))
      +z = By.Hold.bytes(n, False{}, xs)
      +w = By.Hold.know(n, False{})
      +r = By.Code.bytes(c, False{}, By.Env.with(e, [w]), k, By.Hold.late(n, True{}))
      +r2 = By.Code.bytes(c, False{}, By.Env.with(e, [w]), k, By.Hold.late(n, False{}))
      +s = Nat.max(1n, By.Code.saves(c))
      Li.lin([r, r2, s, z, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}, {==}, (hold.late(n, False{}, c, e, k, By.Code.saves(c), saves.le(c, False{}, By.Env.with(e, [By.Know.imm{}]), k)), {==}))
    case Cd.Code.exp{+f, +as, +c} False{}:
      +xs = By.Atoms.know(as, e)
      +n = By.Caps.count(xs)
      +fe = By.Caps.know(xs, Nil{})
      +b = By.Block.bytes(f, fe, 2n, 2n, By.Code.bytes(f, False{}, fe, 2n, False{}), By.Code.bytes(f, True{}, fe, 2n, False{}))
      +z = By.Hold.bytes(n, False{}, xs)
      +w = By.Hold.know(n, False{})
      +r = By.Code.bytes(c, False{}, By.Env.with(e, [w]), k, By.Hold.late(n, True{}))
      +r2 = By.Code.bytes(c, False{}, By.Env.with(e, [w]), k, By.Hold.late(n, False{}))
      +s = Nat.max(1n, By.Code.saves(c))
      Li.lin([r, r2, s, z, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}, {==}, (hold.late(n, False{}, c, e, k, By.Code.saves(c), saves.le(c, False{}, By.Env.with(e, [By.Know.imm{}]), k)), {==}))
    case Cd.Code.con{+a, +b, +c} False{}:
      Li.lin([By.Atom.bytes(a, e, False{}), By.Atom.bytes(b, e, False{}), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.list{By.Atom.know(a, e), By.Atom.know(b, e)}]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.open{+a, +c} False{}:
      open.late(By.Atom.know(a, e), False{}, c, e, k, By.Code.saves(c), +x => +y => saves.le(c, False{}, By.Env.with(e, [x, y]), k))
    case Cd.Code.split{+d, +a, +c} False{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, False{})), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.load(False{}), By.Know.load(False{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{59n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{59n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.unpair{+a, +c} False{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, False{})), By.Code.bytes(c, False{}, By.Env.with(e, [By.Know.loc(False{}), By.Know.load(False{}), By.Know.load(False{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.data{+a, +c} False{}:
      Li.lin([By.Code.bytes(c, False{}, e, k, True{}), By.Code.bytes(c, False{}, e, k, False{}), By.Code.saves(c), By.Atom.bytes(a, e, False{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{17n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{17n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (saves.le(c, False{}, e, k), {==}))
    case Cd.Code.rfl{+a, +c} False{}:
      Li.lin([By.Code.bytes(c, False{}, e, k, True{}), By.Code.bytes(c, False{}, e, k, False{}), By.Code.saves(c), By.Atom.bytes(a, e, False{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{18n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{18n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (saves.le(c, False{}, e, k), {==}))
    case Cd.Code.mat{+a, +key, +h, +m} False{}:
      mat.late(By.Atom.know(a, e), False{}, By.Code.bytes(h, False{}, e, k, True{}), By.Code.bytes(h, False{}, e, k, False{}), By.Code.bytes(m, False{}, e, k, True{}), By.Code.bytes(m, False{}, e, k, False{}), By.Code.saves(h), By.Code.saves(m), saves.le(h, False{}, e, k), saves.le(m, False{}, e, k))
    case Cd.Code.more{+a, +h, +m} False{}:
      more.late(By.Atom.know(a, e), False{}, By.Code.bytes(h, False{}, e, k, True{}), By.Code.bytes(h, False{}, e, k, False{}), By.Code.bytes(m, False{}, e, k, True{}), By.Code.bytes(m, False{}, e, k, False{}), By.Code.saves(h), By.Code.saves(m), saves.le(h, False{}, e, k), saves.le(m, False{}, e, k))
    case Cd.Code.case{+a, +key, +n, +h, +m} False{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, False{})), Nat.mul(60n, n), By.Code.bytes(h, False{}, By.Env.with(e, Con{By.Know.loc(False{}), By.Loads.know(n, False{})}), k, False{}), By.Code.bytes(m, False{}, By.Env.with(e, [By.Know.loc(False{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{140n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{140n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.mul{4n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.cut{+as, +c} False{}:
      saves.le(c, False{}, By.Atoms.know(as, e), k)
    case Cd.Code.stuck{} True{}:
      Li.lin([], Nil{}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.k{0n}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.ret{+a} True{}:
      Li.lin([Nat.double(k), By.Atom.bytes(a, e, True{})], Nil{}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.lit{+v} True{}:
      K.le.add(By.Code.bytes(Cd.Code.lit{v}, True{}, e, k, True{}), Nat.mul(7n, 0n))
    case Cd.Code.eval{+a} True{}:
      Li.lin([Nat.mul(4n, k), Nat.mul(8n, By.Atom.bytes(a, e, True{}))], Nil{}, Li.Ex.add{Li.Ex.k{74n}, Li.Ex.add{Li.Ex.k{21n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{74n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{3n}}}, {==}, {==})
    case Cd.Code.app{+d, +f, +x} True{}:
      Li.lin([By.Two(d, 47n, 54n), k, Nat.mul(5n, By.Atom.bytes(f, e, True{})), By.Atom.bytes(x, e, True{})], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.mul{7n, Li.Ex.k{2n}}}, {==}, {==})
    case Cd.Code.apply{+t, +f, +p} True{}:
      Li.lin([k, By.Atom.bytes(f, e, True{}), By.Atom.bytes(p, e, True{})], Nil{}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.call{+key, +as} True{}:
      Li.lin([k, By.Args.bytes(as, e, True{})], Nil{}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.jump{+key} True{}:
      Li.lin([k], Nil{}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.min{+a, +b} True{}:
      Li.lin([Nat.double(k), By.Atom.bytes(a, e, True{}), By.Atom.bytes(b, e, True{})], Nil{}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.push{+f, +as, +c} True{}:
      K.le.add(By.Code.bytes(Cd.Code.push{f, as, c}, True{}, e, k, True{}), Nat.mul(7n, 0n))
    case Cd.Code.pap{+key, +d, +a, +c} True{}:
      K.le.add(By.Code.bytes(Cd.Code.pap{key, d, a, c}, True{}, e, k, True{}), Nat.mul(7n, 0n))
    case Cd.Code.tup{+q, +a, +b, +c} True{}:
      K.le.add(By.Code.bytes(Cd.Code.tup{q, a, b, c}, True{}, e, k, True{}), Nat.mul(7n, 0n))
    case Cd.Code.clo{+d, +f, +as, +c} True{}:
      +xs = By.Atoms.know(as, e)
      +n = By.Caps.count(xs)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +b = By.Block.bytes(f, fe, By.Fun.words(d), 2n, By.Code.bytes(f, False{}, fe, 2n, False{}), By.Code.bytes(f, True{}, fe, 2n, False{}))
      +z = By.Hold.bytes(n, True{}, xs)
      +w = By.Hold.know(n, True{})
      +r = By.Code.bytes(c, True{}, By.Env.with(e, [w]), k, By.Hold.late(n, True{}))
      +r2 = By.Code.bytes(c, True{}, By.Env.with(e, [w]), k, By.Hold.late(n, False{}))
      +s = Nat.max(1n, By.Code.saves(c))
      Li.lin([r, r2, s, z, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.mul{7n, Li.Ex.v{2n}}}, {==}, (hold.late(n, True{}, c, e, k, By.Code.saves(c), saves.le(c, True{}, By.Env.with(e, [By.Know.imm{}]), k)), {==}))
    case Cd.Code.exp{+f, +as, +c} True{}:
      +xs = By.Atoms.know(as, e)
      +n = By.Caps.count(xs)
      +fe = By.Caps.know(xs, Nil{})
      +b = By.Block.bytes(f, fe, 2n, 2n, By.Code.bytes(f, False{}, fe, 2n, False{}), By.Code.bytes(f, True{}, fe, 2n, False{}))
      +z = By.Hold.bytes(n, True{}, xs)
      +w = By.Hold.know(n, True{})
      +r = By.Code.bytes(c, True{}, By.Env.with(e, [w]), k, By.Hold.late(n, True{}))
      +r2 = By.Code.bytes(c, True{}, By.Env.with(e, [w]), k, By.Hold.late(n, False{}))
      +s = Nat.max(1n, By.Code.saves(c))
      Li.lin([r, r2, s, z, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.mul{7n, Li.Ex.v{2n}}}, {==}, (hold.late(n, True{}, c, e, k, By.Code.saves(c), saves.le(c, True{}, By.Env.with(e, [By.Know.imm{}]), k)), {==}))
    case Cd.Code.con{+a, +b, +c} True{}:
      Li.lin([By.Atom.bytes(a, e, True{}), By.Atom.bytes(b, e, True{}), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.list{By.Atom.know(a, e), By.Atom.know(b, e)}]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.mul{7n, Li.Ex.k{1n}}}, {==}, {==})
    case Cd.Code.open{+a, +c} True{}:
      open.late(By.Atom.know(a, e), True{}, c, e, k, By.Code.saves(c), +x => +y => saves.le(c, True{}, By.Env.with(e, [x, y]), k))
    case Cd.Code.split{+d, +a, +c} True{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, True{})), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.load(True{}), By.Know.load(True{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{89n}, Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{89n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.unpair{+a, +c} True{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, True{})), By.Code.bytes(c, True{}, By.Env.with(e, [By.Know.loc(True{}), By.Know.load(True{}), By.Know.load(True{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{98n}, Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{98n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.data{+a, +c} True{}:
      Li.lin([By.Code.bytes(c, True{}, e, k, True{}), By.Code.bytes(c, True{}, e, k, False{}), By.Code.saves(c), By.Atom.bytes(a, e, True{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{21n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{21n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (saves.le(c, True{}, e, k), {==}))
    case Cd.Code.rfl{+a, +c} True{}:
      Li.lin([By.Code.bytes(c, True{}, e, k, True{}), By.Code.bytes(c, True{}, e, k, False{}), By.Code.saves(c), By.Atom.bytes(a, e, True{})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{7n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{22n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{22n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (saves.le(c, True{}, e, k), {==}))
    case Cd.Code.mat{+a, +key, +h, +m} True{}:
      mat.late(By.Atom.know(a, e), True{}, By.Code.bytes(h, True{}, e, k, True{}), By.Code.bytes(h, True{}, e, k, False{}), By.Code.bytes(m, True{}, e, k, True{}), By.Code.bytes(m, True{}, e, k, False{}), By.Code.saves(h), By.Code.saves(m), saves.le(h, True{}, e, k), saves.le(m, True{}, e, k))
    case Cd.Code.more{+a, +h, +m} True{}:
      more.late(By.Atom.know(a, e), True{}, By.Code.bytes(h, True{}, e, k, True{}), By.Code.bytes(h, True{}, e, k, False{}), By.Code.bytes(m, True{}, e, k, True{}), By.Code.bytes(m, True{}, e, k, False{}), By.Code.saves(h), By.Code.saves(m), saves.le(h, True{}, e, k), saves.le(m, True{}, e, k))
    case Cd.Code.case{+a, +key, +n, +h, +m} True{}:
      Li.lin([Nat.mul(3n, By.Atom.bytes(a, e, True{})), Nat.mul(84n, n), By.Code.bytes(h, True{}, By.Env.with(e, Con{By.Know.loc(True{}), By.Loads.know(n, True{})}), k, False{}), By.Code.bytes(m, True{}, By.Env.with(e, [By.Know.loc(True{})]), k, False{})], Nil{}, Li.Ex.add{Li.Ex.k{190n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{26n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{190n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.mul{7n, Li.Ex.k{4n}}}, {==}, {==})
    case Cd.Code.cut{+as, +c} True{}:
      saves.le(c, True{}, By.Atoms.know(as, e), k)
