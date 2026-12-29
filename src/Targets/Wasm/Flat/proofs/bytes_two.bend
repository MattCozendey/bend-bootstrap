# flat: the bounds of the codes that go one of two ways
# =====================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/proofs/locals.bend as Lc
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Flat/impl.bend as Fa
import ./bytes_env.bend as En
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_flat.bend as Ft

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Any two codes
# -------------

# the bytes x1 and x2 of the two codes, whose locals go from l1 to e1 and from l2 to e2. The
# blocks of the second one come after those of the first
def Fork(+z: Fi.Cls, +l: Nat, +l1: Nat, +l2: Nat, +e: Nat, +e1: Nat, +e2: Nat, +t: U32, +w: Pi.Reg, +y: Nat, +x1: Nat, +x2: Nat, +c: Nat) -> Data:
  Fi.Ok(Fi.Imp(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, Fi.Gain(z, l, e)), Nat.add(c, Nat.add(Nat.add(x1, Fi.Gain(z, l1, e1)), Nat.add(x2, Fi.Gain(z, l2, e2)))))))

def within.two(+a: Nat, +m1: Nat, +m2: Nat, +z: Fi.Cls, +l: Nat, +l1: Nat, +l2: Nat, +e: Nat, +e1: Nat, +e2: Nat, +t: U32, +w: Pi.Reg, +y: Nat, +x1: Nat, +x2: Nat, +s1: Nat, +s2: Nat, +c: Nat, +b1: Nat, +b2: Nat,
  h1: Fi.Within(m1, e1, x1, z, l1, t, w, s1, b1), h2: Fi.Within(m2, e2, x2, z, l2, t, w, s2, Nat.add(b2, s1)), +u1: {Nat.is_le(e1, e) == True{} : Bool}, +u2: {Nat.is_le(e2, e) == True{} : Bool},
  +r1: {Nat.is_le(Nat.add(a, Nat.mul(32n, l)), Nat.mul(32n, l1)) == True{} : Bool}, +r2: {Nat.is_le(Nat.add(a, Nat.mul(32n, l)), Nat.mul(32n, l2)) == True{} : Bool}, +st: Fork(z, l, l1, l2, e, e1, e2, t, w, y, x1, x2, c)) ->
  Fi.Within(Nat.add(a, Nat.max(m1, m2)), e, y, z, l, t, w, s2, Nat.add(c, Nat.add(b1, b2))):
  (p1, p2) = h1
  (+p3, p4) = p2
  (q1, q2) = h2
  (q3, q4) = q2
  +g0 = Fi.Gain(z, l, e)
  +g1 = Fi.Gain(z, l1, e1)
  +g2 = Fi.Gain(z, l2, e2)
  (Fi.max.or(v => {Nat.is_le(Nat.add(Nat.add(a, v), Nat.mul(32n, l)), Nat.mul(32n, e)) == True{} : Bool}, m1, m2, Li.lin([a, m1, l, l1, e1, e], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{32n, Li.Ex.v{3n}}}, Li.Ex.mul{32n, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{32n, Li.Ex.v{2n}}}, Li.Ex.mul{32n, Li.Ex.v{3n}}}, Li.Hy{32n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.mul{32n, Li.Ex.v{2n}}}, Li.Ex.mul{32n, Li.Ex.v{5n}}, {==}, (p1, (r1, (u1, {==})))), Li.lin([a, m2, l, l2, e2, e], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{32n, Li.Ex.v{3n}}}, Li.Ex.mul{32n, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{32n, Li.Ex.v{2n}}}, Li.Ex.mul{32n, Li.Ex.v{3n}}}, Li.Hy{32n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.mul{32n, Li.Ex.v{2n}}}, Li.Ex.mul{32n, Li.Ex.v{5n}}, {==}, (q1, (r2, (u2, {==}))))),
    (Li.lin([s1, s2, c, b1, b2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}], Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, (p3, (q3, {==}))),
      Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, g0), s2), Nat.add(c, Nat.add(b1, b2))), +g =>
        Li.lin([y, g0, s2, c, b1, b2, x1, g1, x2, g2, s1], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.v{10n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{10n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, {==}, (Fi.imp.e(Fi.Go(z, e1, t, w), Nat.is_le(Nat.add(Nat.add(x1, g1), s1), b1), p4, Fi.go.less(z, e1, e, t, w, u1, g)), (Fi.imp.e(Fi.Go(z, e2, t, w), Nat.is_le(Nat.add(Nat.add(x2, g2), s2), Nat.add(b2, s1)), q4, Fi.go.less(z, e2, e, t, w, u2, g)), (Fi.imp.e(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, g0), Nat.add(c, Nat.add(Nat.add(x1, g1), Nat.add(x2, g2)))), st, g), {==})))))))

# the choice of Flat between two codes: when both are stuck, what holds of a stuck one is known
def or.any(-A: Fl.Code -> Data, -B: Fl.Code -> Data, -P: Fl.Code -> Data, c: Fl.Code, d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, a: A(c), b: B(d), x: @a: A(Fl.Code.stuck{}) -> @b: B(Fl.Code.stuck{}) -> P(Fl.Code.stuck{}), y: P(f(c, d))) -> P(Fa.Code.or(c, d, f)):
  match c d:
    case Fl.Code.stuck{} Fl.Code.stuck{}:
      x(a, b)
    case Fl.Code.stuck{} Fl.Code.op{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.push{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.open{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.split{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.unpair{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.pair{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.data{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.rfl{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.mat{_, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.norm{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.arm{_, _, _, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.more{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.num{_, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.test{_, _, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.len{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.at{_, _, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.put{_, _, _, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.ret{_}:
      y
    case Fl.Code.stuck{} Fl.Code.eval{_}:
      y
    case Fl.Code.stuck{} Fl.Code.app{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.apply{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.jump{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.min{_, _}:
      y
    case Fl.Code.op{_, _} _:
      y
    case Fl.Code.push{_, _, _} _:
      y
    case Fl.Code.open{_, _} _:
      y
    case Fl.Code.split{_, _, _} _:
      y
    case Fl.Code.unpair{_, _} _:
      y
    case Fl.Code.pair{_, _, _} _:
      y
    case Fl.Code.data{_, _} _:
      y
    case Fl.Code.rfl{_, _} _:
      y
    case Fl.Code.mat{_, _, _, _} _:
      y
    case Fl.Code.norm{_, _} _:
      y
    case Fl.Code.arm{_, _, _, _, _, _} _:
      y
    case Fl.Code.more{_, _, _} _:
      y
    case Fl.Code.num{_, _, _, _} _:
      y
    case Fl.Code.test{_, _, _, _, _} _:
      y
    case Fl.Code.len{_, _, _} _:
      y
    case Fl.Code.at{_, _, _, _, _} _:
      y
    case Fl.Code.put{_, _, _, _, _, _} _:
      y
    case Fl.Code.ret{_} _:
      y
    case Fl.Code.eval{_} _:
      y
    case Fl.Code.app{_, _, _} _:
      y
    case Fl.Code.apply{_, _, _} _:
      y
    case Fl.Code.jump{_, _} _:
      y
    case Fl.Code.min{_, _} _:
      y

def or.of(rr: Fa.Flat, +d1: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +n1: Nat, +es1: List<&2, Nt.Exp>, +l1: Nat, +n2: Nat, +es2: List<&2, Nt.Exp>, +l2: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +p1: Nat, +b: Nat, +b1: Nat, +b2: Nat, +s1: Nat, +h1: Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{n1, es1}, k, l1), z, l1, t, w, p1, s1, b1), +h2: Fi.Fits(rr, z, n2, es2, k, l2, t, w, p1, Nat.add(b2, s1)),
  st: @+s1: Nat -> @+s2: Nat -> @h1: Fi.Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l1, t, w, p1, s1, b1) -> @h2: Fi.Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l2, t, w, p1, s2, Nat.add(b2, s1)) -> Fi.Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s2, b),
  go: @+d1: Fl.Code -> @+d2: Fl.Code -> @+s1: Nat -> @+s2: Nat -> @h1: Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{n1, es1}, k, l1), z, l1, t, w, p1, s1, b1) -> @h2: Fi.Gen.fits(Sl.Code.gen(d2, Sl.Env{n2, es2}, k, l2), z, l2, t, w, p1, s2, Nat.add(b2, s1)) ->
    Fi.Gen.fits(Sl.Code.gen(f(d1, d2), Sl.Env{n, es}, k, l), z, l, t, w, p, s2, b)) ->
  Fi.Fits(Fa.Flat.or.of(rr, d1, f), z, n, es, k, l, t, w, p, b):
  match rr:
    case Fa.Flat{+d2, +bs, _}:
      +s2 = Fi.Load(bs)
      or.any(y => Fi.Gen.fits(Sl.Code.gen(y, Sl.Env{n1, es1}, k, l1), z, l1, t, w, p1, s1, b1), y => Fi.Gen.fits(Sl.Code.gen(y, Sl.Env{n2, es2}, k, l2), z, l2, t, w, p1, s2, Nat.add(b2, s1)), y => Fi.Gen.fits(Sl.Code.gen(y, Sl.Env{n, es}, k, l), z, l, t, w, p, s2, b), d1, d2, f, h1, h2, st(s1, s2), go(d1, d2, s1, s2, h1, h2))

# a code with two others after it: it is stuck when both are
def or.fits(rr: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +n1: Nat, +es1: List<&2, Nt.Exp>, +l1: Nat, +n2: Nat, +es2: List<&2, Nt.Exp>, +l2: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +p1: Nat, +b: Nat, +b1: Nat, +b2: Nat,
  +h1: Fi.Fits(rr, z, n1, es1, k, l1, t, w, p1, b1), h2: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Fi.Fits(next(bs, u), z, n2, es2, k, l2, t, w, p1, Nat.add(b2, Fi.Load(bs))),
  st: @+s1: Nat -> @+s2: Nat -> @h1: Fi.Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l1, t, w, p1, s1, b1) -> @h2: Fi.Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l2, t, w, p1, s2, Nat.add(b2, s1)) -> Fi.Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s2, b),
  go: @+d1: Fl.Code -> @+d2: Fl.Code -> @+s1: Nat -> @+s2: Nat -> @h1: Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{n1, es1}, k, l1), z, l1, t, w, p1, s1, b1) -> @h2: Fi.Gen.fits(Sl.Code.gen(d2, Sl.Env{n2, es2}, k, l2), z, l2, t, w, p1, s2, Nat.add(b2, s1)) ->
    Fi.Gen.fits(Sl.Code.gen(f(d1, d2), Sl.Env{n, es}, k, l), z, l, t, w, p, s2, b)) ->
  Fi.Fits(Fa.Flat.or(rr, next, f), z, n, es, k, l, t, w, p, b):
  match rr:
    case Fa.Flat{+d1, +bs, +u}:
      or.of(next(bs, u), d1, f, z, n, es, k, l, n1, es1, l1, n2, es2, l2, t, w, p, p1, b, b1, b2, Fi.Load(bs), h1, h2(bs, u), st, go)

# two stuck codes at the same place: one of them is enough
def same.stuck(+z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s1: Nat, +s2: Nat, +c: Nat, +b1: Nat, +b2: Nat, h1: Fi.Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s1, b1), h2: Fi.Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s2, Nat.add(b2, s1))) ->
  Fi.Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s2, Nat.add(c, Nat.add(b1, b2))):
  (p1, p2) = h1
  (p3, p4) = p2
  (_, q2) = h2
  (+q3, _) = q2
  +y = In.Z(Em.Ins.put(Sl.Ins.stuck(), U32.from_nat(l), Pi.Here(t, w, p)))
  +e = Fi.Top(Sl.Ins.stuck(), l)
  (p1, (Li.lin([s1, s2, c, b1, b2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}}], Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, (p3, (q3, {==}))), Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, Fi.Gain(z, l, e)), s2), Nat.add(c, Nat.add(b1, b2))), +g =>
    Li.lin([y, Fi.Gain(z, l, e), s1, s2, c, b1, b2], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==}, (Fi.imp.e(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, Fi.Gain(z, l, e)), s1), b1), p4, g), (q3, {==}))))))

# h when the list a has a value, else m
def more.gen(gh: Sl.Gen, gm: Sl.Gen, +z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +na: Nat, +s1: Nat, +s2: Nat, +b1: Nat, +b2: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(a, na, l, Fi.Cls.r(z)),
  h1: Fi.Gen.fits(gh, z, l, t, w, p, s1, b1), h2: Fi.Gen.fits(gm, z, l, t, w, p, s2, Nat.add(b2, s1))) ->
  Fi.Gen.fits(Sl.Gen.or(gh, gm, ch => cm => Nt.Ins.if{Nt.Test.nil{}, a, Sl.Exp.any(), cm, ch}), z, l, t, w, p, s2, Nat.add(Nat.add(13n, na), Nat.add(b1, b2))):
  match gh gm:
    case Sl.Gen{+ch, +m1} Sl.Gen{+cm, +m2}:
      +e1 = Fi.Top(ch, l)
      +e2 = Fi.Top(cm, l)
      +e = Nat.max(e1, e2)
      %Equal.sym(Nat, Fi.Top(Nt.Ins.if{Nt.Test.nil{}, a, Sl.Exp.any(), cm, ch}, l), e, Fi.top.if(Nt.Test.nil{}, a, Sl.Exp.any(), cm, ch, l)) : Fi.Within(Nat.max(m1, m2), _, In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.nil{}, a, Sl.Exp.any(), cm, ch}, U32.from_nat(l), Pi.Here(t, w, p))), z, l, t, w, s2, Nat.add(Nat.add(13n, na), Nat.add(b1, b2)))
      +u1 = Lc.max.l(e1, e2)
      +u2 = Lc.max.r(e1, e2)
      within.two(0n, m1, m2, z, l, l, l, e, e1, e2, t, w, In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.nil{}, a, Sl.Exp.any(), cm, ch}, U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(ch, U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(cm, U32.from_nat(l), Pi.Here(t, w, p))), s1, s2, Nat.add(13n, na), b1, b2, h1, h2, u1, u2, K.le.refl(Nat.mul(32n, l)), K.le.refl(Nat.mul(32n, l)),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.nil{}, a, Sl.Exp.any(), cm, ch}, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, e)), Nat.add(Nat.add(13n, na), Nat.add(Nat.add(In.Z(Em.Ins.put(ch, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, e1)), Nat.add(In.Z(Em.Ins.put(cm, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, e2))))), +g =>
          Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.nil{}, a, Sl.Exp.any(), cm, ch}, U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(ch, U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(cm, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, e), Fi.Gain(z, l, e1), Fi.Gain(z, l, e2)], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, Li.Hy{1n, Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}], Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{9n}}}}, {==}, (In.more(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, a, ch, cm, na, Fi.ctx(z, late, l, e, t, w, p, g, K.le.trans(l, e1, e, Fi.top.ge(ch, l), u1), cs), En.real(a, na, l, z, e, t, w, g, K.le.trans(l, e1, e, Fi.top.ge(ch, l), u1), ha)), (Fi.gain.split(z, l, e1, e2), {==})))))

# h when a is the label j, m when it is another one
def mat.gen(gh: Sl.Gen, gm: Sl.Gen, +z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +j: List<&2, Word(8n)>, +a: Nt.Exp, +na: Nat, +s1: Nat, +s2: Nat, +b1: Nat, +b2: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(a, na, l, Fi.Cls.r(z)),
  h1: Fi.Gen.fits(gh, z, l, t, w, p, s1, b1), h2: Fi.Gen.fits(gm, z, l, t, w, p, s2, Nat.add(b2, s1))) ->
  Fi.Gen.fits(Sl.Gen.or(gh, gm, ch => cm => Nt.Ins.if{Nt.Test.lab{j}, a, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}}), z, l, t, w, p, s2, Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), Nat.add(b1, b2))):
  match gh gm:
    case Sl.Gen{+ch, +m1} Sl.Gen{+cm, +m2}:
      +e1 = Fi.Top(ch, l)
      +e2 = Fi.Top(cm, l)
      +e = Nat.max(e2, e1)
      %Equal.sym(Nat, Fi.Top(Nt.Ins.if{Nt.Test.lab{j}, a, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, l), e, Equal.trans(Nat, Fi.Top(Nt.Ins.if{Nt.Test.lab{j}, a, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, l), Nat.max(Fi.Top(Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}, l), e1), Nat.max(e2, e1), Fi.top.if(Nt.Test.lab{j}, a, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}, l), Equal.cong(Nat, Nat, x => Nat.max(x, e1), Fi.Top(Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}, l), e2, Fi.top.first(Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, l)))) : Fi.Within(Nat.max(m1, m2), _, In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.lab{j}, a, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, U32.from_nat(l), Pi.Here(t, w, p))), z, l, t, w, s2, Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), Nat.add(b1, b2)))
      +u1 = Lc.max.r(e2, e1)
      +u2 = Lc.max.l(e2, e1)
      within.two(0n, m1, m2, z, l, l, l, e, e1, e2, t, w, In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.lab{j}, a, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(ch, U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(cm, U32.from_nat(l), Pi.Here(t, w, p))), s1, s2, Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), b1, b2, h1, h2, u1, u2, K.le.refl(Nat.mul(32n, l)), K.le.refl(Nat.mul(32n, l)),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.lab{j}, a, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, e)), Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), Nat.add(Nat.add(In.Z(Em.Ins.put(ch, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, e1)), Nat.add(In.Z(Em.Ins.put(cm, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, e2))))), +g =>
          Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.lab{j}, a, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(ch, U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(cm, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, e), Fi.Gain(z, l, e1), Fi.Gain(z, l, e2)], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}}, Li.Hy{1n, Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{8n}}}], Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{9n}}}}, {==}, (In.label(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, j, a, ch, cm, na, Fi.ctx(z, late, l, e, t, w, p, g, K.le.trans(l, e1, e, Fi.top.ge(ch, l), u1), cs), En.real(a, na, l, z, e, t, w, g, K.le.trans(l, e1, e, Fi.top.ge(ch, l), u1), ha)), (Fi.gain.split(z, l, e2, e1), {==})))))

# the same in Flat
def more.fits(rr: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Fl.Atom, +na: Nat, +b: Nat, +b1: Nat, +b2: Nat, +e: {Nat.is_le(Nat.add(Nat.add(13n, na), Nat.add(b1, b2)), b) == True{} : Bool}, +cs: Fi.Cells(late, l, p), +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h1: Fi.Fits(rr, z, n, es, k, l, t, w, p, b1), h2: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Fi.Fits(next(bs, u), z, n, es, k, l, t, w, p, Nat.add(b2, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.or(rr, next, ch => cm => Fl.Code.more{a, ch, cm}), z, n, es, k, l, t, w, p, b):
  or.fits(rr, next, ch => cm => Fl.Code.more{a, ch, cm}, z, n, es, k, l, n, es, l, n, es, l, t, w, p, p, b, b1, b2, h1, h2,
    s1 => s2 => g1 => g2 => Fi.gen.up(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s2, Nat.add(Nat.add(13n, na), Nat.add(b1, b2)), b, same.stuck(z, l, t, w, p, s1, s2, Nat.add(13n, na), b1, b2, g1, g2), e),
    d1 => d2 => s1 => s2 => g1 => g2 => Fi.gen.up(Sl.Code.gen(Fl.Code.more{a, d1, d2}, Sl.Env{n, es}, k, l), z, l, t, w, p, s2, Nat.add(Nat.add(13n, na), Nat.add(b1, b2)), b, more.gen(Sl.Code.gen(d1, Sl.Env{n, es}, k, l), Sl.Code.gen(d2, Sl.Env{n, es}, k, l), z, late, l, t, w, p, Ft.Wd(n, es, a), na, s1, s2, b1, b2, cs, ha, g1, g2), e))

def mat.fits(rr: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Fl.Atom, +j: List<&2, Word(8n)>, +na: Nat, +b: Nat, +b1: Nat, +b2: Nat, +e: {Nat.is_le(Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), Nat.add(b1, b2)), b) == True{} : Bool}, +cs: Fi.Cells(late, l, p), +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h1: Fi.Fits(rr, z, n, es, k, l, t, w, p, b1), h2: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Fi.Fits(next(bs, u), z, n, es, k, l, t, w, p, Nat.add(b2, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.or(rr, next, ch => cm => Fl.Code.mat{a, j, ch, cm}), z, n, es, k, l, t, w, p, b):
  or.fits(rr, next, ch => cm => Fl.Code.mat{a, j, ch, cm}, z, n, es, k, l, n, es, l, n, es, l, t, w, p, p, b, b1, b2, h1, h2,
    s1 => s2 => g1 => g2 => Fi.gen.up(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s2, Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), Nat.add(b1, b2)), b, same.stuck(z, l, t, w, p, s1, s2, Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), b1, b2, g1, g2), e),
    d1 => d2 => s1 => s2 => g1 => g2 => Fi.gen.up(Sl.Code.gen(Fl.Code.mat{a, j, d1, d2}, Sl.Env{n, es}, k, l), z, l, t, w, p, s2, Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), Nat.add(b1, b2)), b, mat.gen(Sl.Code.gen(d1, Sl.Env{n, es}, k, l), Sl.Code.gen(d2, Sl.Env{n, es}, k, l), z, late, l, t, w, p, j, Ft.Wd(n, es, a), na, s1, s2, b1, b2, cs, ha, g1, g2), e))
