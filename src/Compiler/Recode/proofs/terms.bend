# names for the terms that the proofs of this area write again and again

import Base
import ../../Flow/impl.bend as Im
import ../impl.bend as Im2
import ../../Flow/spec.bend as Sp

def code.wrap(c: Im.Code, w: Im2.Wrap, d0: Im.Code, ls: Im2.Levels(), m: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(c, Im2.Mode.wrap{w}, Im2.Code.one(d0), Im2.Levels.add(ls, None{}), m, ks)

def code.one3(c: Im.Code, t: Im2.Mode, d0: Im.Code, ls: Im2.Levels(), +m: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(c, t, Im2.Code.one(d0), Im2.Levels.more(ls, 2n, m), 2n+m, ks)

def code.more(c: Im.Code, t: Im2.Mode, d0: Im.Code, ls: Im2.Levels(), +n0: Nat, +m: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(c, t, Im2.Code.one(d0), Im2.Levels.more(ls, n0, m), Nat.add(n0, m), ks)

def code.one2(c: Im.Code, t: Im2.Mode, d0: Im.Code, ls: Im2.Levels(), m: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(c, t, Im2.Code.one(d0), ls, m, ks)

def skips.is_nil(k: Im.Atom, +g: Im.Val, b: Im.Atom, x: Im.Atom) -> Bool:
  Im.Val.skips(Im.Atom.is_nil(k), Maybe.default(&2, Im.Val, Im.Atom.val(g, b), Im.Val.nil{}), Im.Atom.val(g, x))

def length.of2(ls: List<&2, Maybe<&2, Nat>>) -> Nat:
  List.length(&2, Maybe<&2, Nat>, ls)

def start.more(b: Im.Atom, x: Im.Atom, +ls: List<&2, Maybe<&2, Nat>>, f: Im.Code, +m: Nat) -> Im2.Wrap:
  Im2.Wrap.start(None{}, b, x, length.of2(ls), f, Im2.Levels.more(ls, 1n, m), 1n+m)

def start.of2(v0: Im.Atom, b: Im.Atom, x: Im.Atom, +ls: List<&2, Maybe<&2, Nat>>, f: Im.Code, +m: Nat) -> Im2.Wrap:
  Im2.Wrap.start(Some{v0}, b, x, length.of2(ls), f, Im2.Levels.more(ls, 1n, m), 1n+m)

def code.same3(d: Im.Code, f9: Im.Code, zs: Im2.Levels(), z: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(d, Im2.Mode.same{}, f9, zs, z, ks)

def code.two(d: Im.Code, t: Im2.Mode, d0: Im.Code, ls: Im2.Levels(), m: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(d, t, Im2.Code.two(d0), ls, m, ks)

def code.same2(c: Im.Code, d0: Im.Code, ls: Im2.Levels(), m: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(c, Im2.Mode.same{}, Im2.Code.one(d0), ls, m, ks)

def words.val(e: Im.Val, a: Im.Atom) -> Nat:
  Sp.Maybe.words(Im.Atom.val(e, a), False{})

def add.val(+e: Im.Val, a: Im.Atom, a2: Im.Atom) -> Nat:
  Nat.add(words.val(e, a), words.val(e, a2))

def code.one(c: Im.Code, d0: Im.Code, ls: Im2.Levels(), +m: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(c, Im2.Mode.same{}, Im2.Code.one(d0), Im2.Levels.more(ls, 1n, m), 1n+m, ks)

def code.add(c: Im.Code, d0: Im.Code, ls: Im2.Levels(), +m: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(c, Im2.Mode.same{}, d0, Im2.Levels.add(ls, Some{m}), 1n+m, ks)

def code.same(d: Im.Code, d0: Im.Code, ls: Im2.Levels(), m: Nat, ks: Im2.Seens()) -> Bool:
  Im2.Same.code(d, Im2.Mode.same{}, Im2.Code.two(d0), ls, m, ks)

