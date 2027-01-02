# Build: blocks that lose nothing in Select
# =========================================
#
# When no constant of a block has a cell, the word that Select writes for it is all of it,
# also the function that it names. And a block that gets its values from a jump gets few of
# them. Both hold for each def of a book, however large it is: a block that fits is such a
# block (block.fits), and so is one of the plain code (goods).

import Base
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/good.bend as Gd
import ../../Drive/impl.bend as Dr
import ../../../Shared/proofs/kit.bend as Ki
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Select/proofs/valid.bend as V
import ../../Select/proofs/valid_head.bend as Vh
import ../../../Shared/proofs/bools.bend as Boo
import ./terms.bend as Te
import ../../Select/proofs/terms.bend as Te2

# The test
# --------


def Val.is_bare(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.tup{_, _, _}:
      False{}
    case Fl.Val.con{_, _}:
      False{}
    case Fl.Val.ctor{_, vs}:
      Fl.Val.is_nil(vs)
    case Fl.Val.fun{_, vs}:
      Fl.Val.is_nil(vs)
    case Fl.Val.exp{_, vs}:
      Fl.Val.is_nil(vs)
    case _:
      True{}

def Atom.is_bare(a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      True{}
    case Fl.Atom.imm{v}:
      Val.is_bare(v)

def and.is_bare2(a: Fl.Atom, b: Fl.Atom) -> Bool:
  Bool.and(Atom.is_bare(a), Atom.is_bare(b))


def Atoms.are_bare(as: List<&2, Fl.Atom>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.is_bare(a), Atoms.are_bare(rest))

def Op.is_bare(o: Fl.Op) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      and.is_bare2(a, b)
    case Fl.Op.con{a, b}:
      and.is_bare2(a, b)
    case Fl.Op.ctor{_, as}:
      Atoms.are_bare(as)
    case Fl.Op.fun{_, as}:
      Atoms.are_bare(as)
    case Fl.Op.exp{_, as}:
      Atoms.are_bare(as)
    case Fl.Op.prim{_, a, b}:
      and.is_bare2(a, b)
    case Fl.Op.pick{_, a, b, x, y}:
      Bool.and(and.is_bare2(a, b), and.is_bare2(x, y))
    case Fl.Op.whole{x}:
      Atom.is_bare(x)

def Code.is_bare(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.op{o, d}:
      Bool.and(Op.is_bare(o), Code.is_bare(d))
    case Fl.Code.push{_, as, d}:
      Bool.and(Atoms.are_bare(as), Code.is_bare(d))
    case Fl.Code.open{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.split{_, a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.unpair{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.pair{_, a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.data{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.rfl{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.mat{a, _, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.norm{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Bool.and(Code.is_bare(o), Code.is_bare(m))))
    case Fl.Code.more{a, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.num{_, a, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.test{_, a, b, h, m}:
      Bool.and(and.is_bare2(a, b), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.len{a, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.at{a, n, i, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Atom.is_bare(n), Bool.and(Atom.is_bare(i), Bool.and(Code.is_bare(h), Code.is_bare(m)))))
    case Fl.Code.put{a, n, i, v, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Atom.is_bare(n), Bool.and(Atom.is_bare(i), Bool.and(Atom.is_bare(v), Bool.and(Code.is_bare(h), Code.is_bare(m))))))
    case Fl.Code.ret{a}:
      Atom.is_bare(a)
    case Fl.Code.eval{a}:
      Atom.is_bare(a)
    case Fl.Code.app{_, f, x}:
      and.is_bare2(f, x)
    case Fl.Code.apply{_, f, p}:
      and.is_bare2(f, p)
    case Fl.Code.jump{_, as}:
      Atoms.are_bare(as)
    case Fl.Code.min{a, b}:
      and.is_bare2(a, b)
    case Fl.Code.stuck{}:
      True{}

def and.is_bare(h: Fl.Code, m: Fl.Code) -> Bool:
  Bool.and(Code.is_bare(h), Code.is_bare(m))

def and.is_bare3(n: Fl.Atom, i: Fl.Atom, h1: Fl.Code, m: Fl.Code) -> Bool:
  Bool.and(Atom.is_bare(n), Bool.and(Atom.is_bare(i), and.is_bare(h1, m)))


def Block.is_bare(b: Fl.Block) -> Bool:
  match b:
    case Fl.Block{_, w, n, c}:
      Bool.and(Fl.Way.fits(w, n), Code.is_bare(c))

def Blocks.are_bare(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.and(Block.is_bare(b), Blocks.are_bare(rest))

def atom.fits(a: Fl.Atom, h: Ki.Yes(Fl.Atom.fits(a))) -> Ki.Yes(Atom.is_bare(a)):
  match a:
    case Fl.Atom.loc{_}:
      {==}
    case Fl.Atom.imm{v}:
      match v:
        case Fl.Val.tup{_, _, _}:
          h
        case Fl.Val.con{_, _}:
          h
        case Fl.Val.ctor{_, _}:
          h
        case Fl.Val.fun{_, _}:
          h
        case Fl.Val.exp{_, _}:
          h
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.nat{_}:
          {==}
        case Fl.Val.u32{_}:
          {==}
        case Fl.Val.word{_, _}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.nil{}:
          {==}

def atoms.fits(as: List<&2, Fl.Atom>, +h: Ki.Yes(Fl.Atoms.fit(as))) -> Ki.Yes(Atoms.are_bare(as)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Ki.and.i(Atom.is_bare(a), Atoms.are_bare(rest), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), h)), atoms.fits(rest, Ki.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), h)))

def hold.fits(as: List<&2, Fl.Atom>, +i: Nat, h: Ki.Yes(Fl.Atoms.hold(as, i))) -> Ki.Yes(Atoms.are_bare(as)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      {\{Tuple: x => _ => atoms.fits(Con{a, rest}, x); \{}} : @h2: Ki.P2(Ki.Yes(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Ki.Yes(Nat.is_le(Nat.add(i, 1n+Te2.length.of3(rest)), Nt.Cell.limit()))) -> Ki.Yes(Atoms.are_bare(Con{a, rest}))}(Vh.hold.con(a, rest, i, h))

def two.fits(+a: Fl.Atom, +b: Fl.Atom, +h: Ki.Yes(Te.and.fits2(a, b))) -> Ki.Yes(and.is_bare2(a, b)):
  Ki.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), h)), atom.fits(b, Ki.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), h)))

def op.fits(o: Fl.Op, +h: Ki.Yes(Fl.Op.fits(o))) -> Ki.Yes(Op.is_bare(o)):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      two.fits(a, b, h)
    case Fl.Op.con{+a, +b}:
      two.fits(a, b, h)
    case Fl.Op.ctor{_, +as}:
      atoms.fits(as, Ki.and.l(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), h))
    case Fl.Op.fun{_, +as}:
      hold.fits(as, 1n, h)
    case Fl.Op.exp{_, +as}:
      hold.fits(as, 1n, h)
    case Fl.Op.prim{+p, +a, +b}:
      +v = Nt.Op.is_valid(Nt.Op.prim{p})
      Ki.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, Ki.and.r(v, Fl.Atom.fits(a), Ki.and.l(Bool.and(v, Fl.Atom.fits(a)), Fl.Atom.fits(b), h))), atom.fits(b, Ki.and.r(Bool.and(v, Fl.Atom.fits(a)), Fl.Atom.fits(b), h)))
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      +t1 = Fl.Atom.fits(x)
      +t = Te.and.fits2(a, b)
      +g = {Ki.and.l(Bool.and(t, t1), Fl.Atom.fits(y), h) : Ki.Yes(Bool.and(t, t1))}
      Ki.and.i(and.is_bare2(a, b), and.is_bare2(x, y), two.fits(a, b, Ki.and.l(t, t1, g)), Ki.and.i(Atom.is_bare(x), Atom.is_bare(y), atom.fits(x, Ki.and.r(t, t1, g)), atom.fits(y, Ki.and.r(Bool.and(t, t1), Fl.Atom.fits(y), h))))
    case Fl.Op.whole{+x}:
      atom.fits(x, h)

# the code c, whose cells take at most left words
def code.fits(c: Fl.Code, +left: Nat, +h: Ki.Yes(Fl.Code.fits(c, left))) -> Ki.Yes(Code.is_bare(c)):
  match c:
    case Fl.Code.op{+o, +d}:
      +n = Fl.Op.room(o)
      +le = Nat.is_le(n, left)
      Ki.and.i(Op.is_bare(o), Code.is_bare(d), op.fits(o, Ki.and.l(Fl.Op.fits(o), le, Ki.and.l(Bool.and(Fl.Op.fits(o), le), Fl.Code.fits(d, Nat.sub(left, n)), h))), code.fits(d, Nat.sub(left, n), Ki.and.r(Bool.and(Fl.Op.fits(o), le), Fl.Code.fits(d, Nat.sub(left, n)), h)))
    case Fl.Code.push{_, +as, +d}:
      +n = Fl.Frame.room(as)
      +le = Nat.is_le(n, left)
      Ki.and.i(Atoms.are_bare(as), Code.is_bare(d), hold.fits(as, 2n, Ki.and.l(Fl.Atoms.hold(as, 2n), le, Ki.and.l(Bool.and(Fl.Atoms.hold(as, 2n), le), Fl.Code.fits(d, Nat.sub(left, n)), h))), code.fits(d, Nat.sub(left, n), Ki.and.r(Bool.and(Fl.Atoms.hold(as, 2n), le), Fl.Code.fits(d, Nat.sub(left, n)), h)))
    case Fl.Code.open{+a, +d}:
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)), code.fits(d, left, Ki.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)))
    case Fl.Code.pair{_, +a, +d}:
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)), code.fits(d, left, Ki.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)))
    case Fl.Code.data{+a, +d}:
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)), code.fits(d, left, Ki.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)))
    case Fl.Code.rfl{+a, +d}:
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)), code.fits(d, left, Ki.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)))
    case Fl.Code.split{_, +a, +d}:
      -t1 = Fl.Code.fits(d, Nat.sub(left, Fl.Split.room()))
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Te2.is_le.of5(left), Ki.and.l(Bool.and(Fl.Atom.fits(a), Te2.is_le.of5(left)), t1, h))), code.fits(d, Nat.sub(left, Fl.Split.room()), Ki.and.r(Bool.and(Fl.Atom.fits(a), Te2.is_le.of5(left)), t1, h)))
    case Fl.Code.unpair{+a, +d}:
      -t2 = Fl.Code.fits(d, Nat.sub(left, Fl.Split.room()))
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Te2.is_le.of5(left), Ki.and.l(Bool.and(Fl.Atom.fits(a), Te2.is_le.of5(left)), t2, h))), code.fits(d, Nat.sub(left, Fl.Split.room()), Ki.and.r(Bool.and(Fl.Atom.fits(a), Te2.is_le.of5(left)), t2, h)))
    case Fl.Code.norm{+a, +d}:
      -t3 = Fl.Code.fits(d, Nat.sub(left, Fl.Norm.room()))
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left), Ki.and.l(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left)), t3, h))), code.fits(d, Nat.sub(left, Fl.Norm.room()), Ki.and.r(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left)), t3, h)))
    case Fl.Code.mat{+a, _, +h1, +m}:
      +t5 = Fl.Atom.fits(a)
      +t4 = Fl.Code.fits(h1, left)
      +g = {Ki.and.l(Bool.and(t5, t4), Fl.Code.fits(m, left), h) : Ki.Yes(Bool.and(t5, t4))}
      Ki.and.i(Atom.is_bare(a), and.is_bare(h1, m), atom.fits(a, Ki.and.l(t5, t4, g)), Ki.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, Ki.and.r(t5, t4, g)), code.fits(m, left, Ki.and.r(Bool.and(t5, t4), Fl.Code.fits(m, left), h))))
    case Fl.Code.more{+a, +h1, +m}:
      +t7 = Fl.Atom.fits(a)
      +t6 = Fl.Code.fits(h1, left)
      +g = {Ki.and.l(Bool.and(t7, t6), Fl.Code.fits(m, left), h) : Ki.Yes(Bool.and(t7, t6))}
      Ki.and.i(Atom.is_bare(a), and.is_bare(h1, m), atom.fits(a, Ki.and.l(t7, t6, g)), Ki.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, Ki.and.r(t7, t6, g)), code.fits(m, left, Ki.and.r(Bool.and(t7, t6), Fl.Code.fits(m, left), h))))
    case Fl.Code.arm{+a, +j, +r, +h1, +o, +m}:
      -t10 = Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r)))
      +t9 = Fl.Code.fits(o, left)
      +t8 = Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r))))
      +f = {Ki.and.l(Bool.and(t8, t9), Fl.Code.fits(m, left), h) : Ki.Yes(Bool.and(t8, t9))}
      +g = {Ki.and.l(t8, t9, f) : Ki.Yes(t8)}
      Ki.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), and.is_bare(o, m)), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left), Ki.and.l(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), t10, g))), Ki.and.i(Code.is_bare(h1), and.is_bare(o, m), code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r)), Ki.and.r(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), t10, g)), Ki.and.i(Code.is_bare(o), Code.is_bare(m), code.fits(o, left, Ki.and.r(t8, t9, f)), code.fits(m, left, Ki.and.r(Bool.and(t8, t9), Fl.Code.fits(m, left), h)))))
    case Fl.Code.num{+t, +a, +h1, +m}:
      +t13 = Fl.Atom.fits(a)
      +t12 = Fl.Code.fits(h1, left)
      +t11 = Nt.Num.is_valid(t)
      +f = {Ki.and.l(Bool.and(Bool.and(t11, t13), t12), Fl.Code.fits(m, left), h) : Ki.Yes(Bool.and(Bool.and(t11, t13), t12))}
      Ki.and.i(Atom.is_bare(a), and.is_bare(h1, m), atom.fits(a, Ki.and.r(t11, t13, Ki.and.l(Bool.and(t11, t13), t12, f))), Ki.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, Ki.and.r(Bool.and(t11, t13), t12, f)), code.fits(m, left, Ki.and.r(Bool.and(Bool.and(t11, t13), t12), Fl.Code.fits(m, left), h))))
    case Fl.Code.test{_, +a, +b, +h1, +m}:
      +t15 = Te.and.fits2(a, b)
      +t14 = Fl.Code.fits(h1, left)
      +f = {Ki.and.l(Bool.and(t15, t14), Fl.Code.fits(m, left), h) : Ki.Yes(Bool.and(t15, t14))}
      Ki.and.i(and.is_bare2(a, b), and.is_bare(h1, m), two.fits(a, b, Ki.and.l(t15, t14, f)), Ki.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, Ki.and.r(t15, t14, f)), code.fits(m, left, Ki.and.r(Bool.and(t15, t14), Fl.Code.fits(m, left), h))))
    case Fl.Code.len{+a, +h1, +m}:
      +t17 = Fl.Code.fits(h1, left)
      +t16 = Ki.and.l(Bool.and(Fl.Atom.fits(a), t17), Fl.Code.fits(m, left), h)
      Ki.and.i(Atom.is_bare(a), and.is_bare(h1, m), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), t17, t16)), Ki.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, Ki.and.r(Fl.Atom.fits(a), t17, t16)), code.fits(m, left, Ki.and.r(Bool.and(Fl.Atom.fits(a), t17), Fl.Code.fits(m, left), h))))
    case Fl.Code.at{+a, +n, +i, +h1, +m}:
      +t22 = Te2.fits.room2(h1, left)
      +t21 = Te2.is_le.of4(left)
      +t20 = Te.and.fits(a, n, i)
      +t19 = Ki.and.l(Bool.and(Bool.and(t20, t21), t22), Te2.fits.room2(m, left), h)
      +t18 = Ki.and.l(t20, t21, Ki.and.l(Bool.and(t20, t21), t22, t19))
      +t23 = Ki.and.l(Te.and.fits2(a, n), Fl.Atom.fits(i), t18)
      Ki.and.i(Atom.is_bare(a), and.is_bare3(n, i, h1, m), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Fl.Atom.fits(n), t23)), Ki.and.i(Atom.is_bare(n), Bool.and(Atom.is_bare(i), and.is_bare(h1, m)), atom.fits(n, Ki.and.r(Fl.Atom.fits(a), Fl.Atom.fits(n), t23)), Ki.and.i(Atom.is_bare(i), and.is_bare(h1, m), atom.fits(i, Ki.and.r(Te.and.fits2(a, n), Fl.Atom.fits(i), t18)), Ki.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, Nat.sub(left, Fl.Row.room()), Ki.and.r(Bool.and(t20, t21), t22, t19)), code.fits(m, Nat.sub(left, Fl.Row.room()), Ki.and.r(Bool.and(Bool.and(t20, t21), t22), Te2.fits.room2(m, left), h))))))
    case Fl.Code.put{+a, +n, +i, +v, +h1, +m}:
      +t27 = Te2.fits.room(h1, left)
      +t26 = Bool.and(Bool.and(Te.and.fits(a, n, i), Fl.Atom.fits(v)), Te2.is_le.of2(left))
      +t28 = Ki.and.l(Bool.and(t26, t27), Te2.fits.room(m, left), h)
      +t24 = Ki.and.l(Bool.and(Te.and.fits(a, n, i), Fl.Atom.fits(v)), Te2.is_le.of2(left), Ki.and.l(t26, t27, t28))
      +t25 = Ki.and.l(Te.and.fits(a, n, i), Fl.Atom.fits(v), t24)
      +t29 = Ki.and.l(Te.and.fits2(a, n), Fl.Atom.fits(i), t25)
      Ki.and.i(Atom.is_bare(a), Bool.and(Atom.is_bare(n), and.is_bare3(i, v, h1, m)), atom.fits(a, Ki.and.l(Fl.Atom.fits(a), Fl.Atom.fits(n), t29)), Ki.and.i(Atom.is_bare(n), and.is_bare3(i, v, h1, m), atom.fits(n, Ki.and.r(Fl.Atom.fits(a), Fl.Atom.fits(n), t29)), Ki.and.i(Atom.is_bare(i), Bool.and(Atom.is_bare(v), and.is_bare(h1, m)), atom.fits(i, Ki.and.r(Te.and.fits2(a, n), Fl.Atom.fits(i), t25)), Ki.and.i(Atom.is_bare(v), and.is_bare(h1, m), atom.fits(v, Ki.and.r(Te.and.fits(a, n, i), Fl.Atom.fits(v), t24)), Ki.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, Nat.sub(left, Fl.Put.room()), Ki.and.r(t26, t27, t28)), code.fits(m, Nat.sub(left, Fl.Put.room()), Ki.and.r(Bool.and(t26, t27), Te2.fits.room(m, left), h)))))))
    case Fl.Code.ret{+a}:
      atom.fits(a, h)
    case Fl.Code.eval{+a}:
      atom.fits(a, h)
    case Fl.Code.app{_, +a, +b}:
      two.fits(a, b, h)
    case Fl.Code.apply{_, +a, +b}:
      two.fits(a, b, h)
    case Fl.Code.min{+a, +b}:
      two.fits(a, b, h)
    case Fl.Code.jump{_, +as}:
      atoms.fits(as, h)
    case Fl.Code.stuck{}:
      {==}

# FACT: a block that fits, in however many words
def block.fits(b: Fl.Block, +most: U32, +h: Ki.Yes(Fl.Block.fits(b, most))) -> Ki.Yes(Block.is_bare(b)):
  match b:
    case Fl.Block{_, +w, +n, +c}:
      Ki.and.i(Fl.Way.fits(w, n), Code.is_bare(c), Ki.and.l(Fl.Way.fits(w, n), Fl.Code.fits(c, U32.to_nat(most)), h), code.fits(c, U32.to_nat(most), Ki.and.r(Fl.Way.fits(w, n), Fl.Code.fits(c, U32.to_nat(most)), h)))

# those that the optimizer keeps
def kept.fits(bs: List<&2, Fl.Block>, +h: Ki.Yes(Dr.Blocks.fit(bs))) -> Ki.Yes(Blocks.are_bare(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Ki.and.i(Block.is_bare(b), Blocks.are_bare(rest), block.fits(b, Dr.Room.limit(), Ki.and.l(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h)), kept.fits(rest, Ki.and.r(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h)))

# bs from the last one on, then r
def rev.bare(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: Ki.Yes(Blocks.are_bare(bs)), g: Ki.Yes(Blocks.are_bare(r))) -> Ki.Yes(Blocks.are_bare(Fa.Blocks.rev(bs, r))):
  match bs:
    case Nil{}:
      g
    case Con{+b, +rest}:
      rev.bare(rest, Con{b, r}, Ki.and.r(Block.is_bare(b), Blocks.are_bare(rest), h), Ki.and.i(Block.is_bare(b), Blocks.are_bare(r), Ki.and.l(Block.is_bare(b), Blocks.are_bare(rest), h), g))

# Plain blocks
# ------------

def good(c: Fl.Code, +sg: Gd.Sigs, +ns: Nm.Trie<Fc.Info>, h: Gd.Good(c, sg, ns)) -> Ki.Yes(Code.is_bare(c)):
  match c:
    case Fl.Code.op{+o, +d}:
      (a1, d1) = h
      Ki.and.i(Op.is_bare(o), Code.is_bare(d), op.fits(o, a1), good(d, sg, ns, d1))
    case Fl.Code.push{_, +as, +d}:
      (a1, d1) = h
      Ki.and.i(Atoms.are_bare(as), Code.is_bare(d), hold.fits(as, 2n, a1), good(d, sg, ns, d1))
    case Fl.Code.open{+a, +d}:
      (a1, d1) = h
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.split{_, +a, +d}:
      (a1, d1) = h
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.unpair{+a, +d}:
      (a1, d1) = h
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.pair{_, +a, +d}:
      (a1, d1) = h
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.data{+a, +d}:
      (a1, d1) = h
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.rfl{+a, +d}:
      (a1, d1) = h
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.norm{+a, +d}:
      (a1, d1) = h
      Ki.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.mat{+a, _, +h1, +m}:
      (a1, (h2, m1)) = h
      Ki.and.i(Atom.is_bare(a), and.is_bare(h1, m), atom.fits(a, a1), Ki.and.i(Code.is_bare(h1), Code.is_bare(m), good(h1, sg, ns, h2), good(m, sg, ns, m1)))
    case Fl.Code.more{+a, +h1, +m}:
      (a1, (h2, m1)) = h
      Ki.and.i(Atom.is_bare(a), and.is_bare(h1, m), atom.fits(a, a1), Ki.and.i(Code.is_bare(h1), Code.is_bare(m), good(h1, sg, ns, h2), good(m, sg, ns, m1)))
    case Fl.Code.arm{+a, _, _, +h1, +o, +m}:
      (a1, (h2, (o1, m1))) = h
      Ki.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), and.is_bare(o, m)), atom.fits(a, a1), Ki.and.i(Code.is_bare(h1), and.is_bare(o, m), good(h1, sg, ns, h2), Ki.and.i(Code.is_bare(o), Code.is_bare(m), good(o, sg, ns, o1), good(m, sg, ns, m1))))
    case Fl.Code.num{_, _, _, _}:
      Ki.ff(Ki.Yes(Code.is_bare(c)), h)
    case Fl.Code.test{_, _, _, _, _}:
      Ki.ff(Ki.Yes(Code.is_bare(c)), h)
    case Fl.Code.len{_, _, _}:
      Ki.ff(Ki.Yes(Code.is_bare(c)), h)
    case Fl.Code.at{_, _, _, _, _}:
      Ki.ff(Ki.Yes(Code.is_bare(c)), h)
    case Fl.Code.put{_, _, _, _, _, _}:
      Ki.ff(Ki.Yes(Code.is_bare(c)), h)
    case Fl.Code.ret{+a}:
      atom.fits(a, h)
    case Fl.Code.eval{+a}:
      atom.fits(a, h)
    case Fl.Code.app{_, +a, +b}:
      (a1, b1) = h
      Ki.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, a1), atom.fits(b, b1))
    case Fl.Code.apply{_, +a, +b}:
      (a1, b1) = h
      Ki.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, a1), atom.fits(b, b1))
    case Fl.Code.min{+a, +b}:
      (a1, b1) = h
      Ki.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, a1), atom.fits(b, b1))
    case Fl.Code.jump{_, +as}:
      (a1, _) = h
      atoms.fits(as, a1)
    case Fl.Code.stuck{}:
      {==}

# FACT: the blocks of the plain code, without a word on the room for their cells
def goods(bs: List<&2, Fl.Block>, +sg: Gd.Sigs, +ns: Nm.Trie<Fc.Info>, h: Gd.Goods(bs, sg, ns)) -> Ki.Yes(Blocks.are_bare(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{_, +w, +n, +c}, +rest}:
      ((a, b), d) = h
      Ki.and.i(Bool.and(Fl.Way.fits(w, n), Code.is_bare(c)), Blocks.are_bare(rest), Ki.and.i(Fl.Way.fits(w, n), Code.is_bare(c), a, good(c, sg, ns, b)), goods(rest, sg, ns, d))
