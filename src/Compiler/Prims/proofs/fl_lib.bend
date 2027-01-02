# Prims: the defs of floats
# =========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/f32.bend as F32
import ../../../Shared/num/float.bend as Fl
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./ctx.bend as C
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./bool.bend as B
import ./nat.bend as Nt
import ./word.bend as Wd
import ./u32.bend as U
import ./sum.bend as Su
import ./divide.bend as Dv
import ./byte.bend as By
import ./count.bend as Cn
import ./fl_enc.bend as En
import ./fl_if.bend as If
import ./fl_base.bend as Ba
import ../../../Shared/proofs/kit.bend as Kit
import ./terms.bend as Te

def tm.add_class(n: List<&2, Word(8n)>, ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  G.tm(Te.flt.add_class(), Con{n, ns})

def put.of3(+n0: Nat, b0: Bool, b1: Bool, w2: Word(n0)) -> Word(n0):
  Word.shl.put(n0, b0, Word.shl.put(n0, b1, w2))

def subst.u32(m: Nat, e: Nat) -> Bk.Term:
  El.Term.subst(Te.shift.nat(m), [Sp.T.u32(Fl.Float.emin(e))], 1n)

def pair.succ(m: Nat, e: Nat) -> Bk.Term:
  E.pair(Bk.Term.Lab{Pm.Name.succ()}, E.pair(E.pair(Bk.Term.Lab{Pm.Name.succ()}, E.pair(E.pair(Bk.Term.Lab{Pm.Name.succ()}, E.pair(El.Term.subst(Te.shift.nat(m), [Sp.T.u32(Fl.Float.emin(e))], 1n), Te.Lab.unit())), Te.Lab.unit())), Te.Lab.unit()))

def shift.word2(m: Nat, g0: Word((3n+m))) -> Bk.Term:
  El.Term.shift(Sp.T.word(3n+m, g0), 1n, 0n)

def Lab.true() -> Bk.Term:
  Bk.Term.Lab{Pg.Program.name.true()}

def normalize.resize(+w: Nat, +m: Nat, b1: Bool, w2: Word(w), q3: U32) -> Fl.Float.Real<( Nat.add(w, Nat.add(m, 3n)))>:
  Fl.Float.normalize(Nat.add(w, Nat.add(m, 3n)), Nat.add(w, Nat.add(m, 3n)), b1, Sd.Word.resize(w, Nat.add(w, Nat.add(m, 3n)), w2), q3)

def c1.fl_class_inf(b2: Bool) -> E.X:
  E.X.c1{Pm.Name.fl_class_inf(), E.b(b2)}

def tm.div_of(n: List<&2, Word(8n)>, ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  G.tm(Pm.Prim.flt{Pm.Flt.div_of{}}, Con{n, ns})

def tm.flt(n: List<&2, Word(8n)>, ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  G.tm(Pm.Prim.flt{Pm.Flt.mul_of{}}, Con{n, ns})

def class.of2(+w: Nat, s: Bool, a: Fl.Float.Class<w>, b: Fl.Float.Class<w>) -> Bk.Term:
  En.T.class(Nat.double(w), Fl.Float.mul.of(w, s, a, b))

def shift.u32(e: Nat) -> Bk.Term:
  El.Term.shift(Sp.T.u32(Fl.Float.emin(e)), 1n, 0n)

def Lab.fl_dir_nearest() -> Bk.Term:
  Bk.Term.Lab{Pm.Name.fl_dir_nearest()}

def shift.bool2(s: Bool) -> Bk.Term:
  El.Term.shift(Sp.T.bool(s), 2n, 0n)

def c1.fl_class_nan(b1: Bool) -> E.X:
  E.X.c1{Pm.Name.fl_class_nan(), E.b(b1)}

def add.of4(w: Nat, m: Nat) -> Nat:
  Nat.add(Nat.add(w, Nat.add(m, 3n)), 2n)

def us.flt() -> List<&2, Pm.Prim>:
  G.us(Pm.Prim.flt{Pm.Flt.real_sqrt{}})

def f.a1(ns: List<&2, List<&2, Word(8n)>>, +m: Nat) -> E.X:
  E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(m), E.a1(E.n(1n), E.X.nil{})), Sp.T.nat(Nat.add(m, 1n))}

def class.class(+w: Nat, a: Fl.Float.Class<w>, b: Fl.Float.Class<w>) -> Bk.Term:
  En.T.class(1n+Nat.add(w, 3n), Fl.Float.add.class(w, a, b))

def f.a2(ns: List<&2, List<&2, Word(8n)>>, +m: Nat, +e: Nat, +a: Word(Fl.Float.width(m, e))) -> E.X:
  E.X.f{Pm.Names.at(ns, 3n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.w(Fl.Float.width(m, e), a), E.X.nil{}))), En.T.class(Nat.add(m, 1n), Fl.Float.classify(m, e, a))}

def f.at(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat) -> E.X:
  E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(w), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(m), E.a1(E.n(2n), E.X.nil{})), Sp.T.nat(Nat.add(m, 2n))}, E.X.nil{})), Sp.T.nat(Nat.add(w, Nat.add(m, 2n)))}

def Ref.at18(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 18n)}

def Ref.at17(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 16n)}

def Ref.at16(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 15n)}

def Ref.at15(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 14n)}

def Ref.at14(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 13n)}

def Ref.at13(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 12n)}

def Ref.at12(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 11n)}

def add.of3(+w: Nat, m: Nat) -> Nat:
  Nat.add(Nat.add(w, Nat.add(m, 2n)), w)

def class.of(+w: Nat, +m: Nat, s: Bool, a: Fl.Float.Class<w>, b: Fl.Float.Class<w>) -> Bk.Term:
  En.T.class(Nat.add(Nat.add(w, Nat.add(m, 2n)), w), Fl.Float.div.of(m, w, s, a, b))

def tup.wnil() -> E.X:
  E.X.tup{E.k(Pg.Program.name.wnil()), E.k(Pg.Program.name.unit())}

def Ref.base_nat_add() -> Bk.Term:
  Bk.Term.Ref{Pm.Name.base_nat_add()}

def Ref.base_nat_double() -> Bk.Term:
  Bk.Term.Ref{Pm.Name.base_nat_double()}

def Ref.at11(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 7n)}

def Ref.at10(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 10n)}

def shift.nat2(m: Nat) -> Bk.Term:
  El.Term.shift(Sp.T.nat(m), 3n, 0n)

def Ref.at9(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 2n)}

def App.pair(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), E.pair(Lab.fl_dir_nearest(), Te.Lab.unit())}

def bool.is_up(s: Bool, b1: Bool, b3: Bool, b5: Bool) -> Bk.Term:
  Sp.T.bool(Fl.Float.Dir.is_up(Fl.Float.Dir.nearest{}, s, b1, b3, b5))

def Ref.at8(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 6n)}

def Ref.at7(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 8n)}

def Ref.at6(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 9n)}

def double.of2(w: Nat, m: Nat) -> Nat:
  Nat.double(Nat.add(w, Nat.add(m, 3n)))

def put.of2(+n0: Nat, w1: Word(n0)) -> Word(n0):
  Word.shl.put(n0, True{}, Word.shl(n0, w1))

def word.of22(+n0: Nat, w1: Word(n0)) -> Bk.Term:
  Sp.T.word(n0, put.of2(n0, w1))

def shift.word(m: Nat, w1: Word(m)) -> Bk.Term:
  El.Term.shift(Sp.T.word(m, w1), 1n, 0n)

def Ref.at5(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 3n)}

def Ref.at4(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 1n)}

def App.Q15(+ns: List<&2, List<&2, Word(8n)>>, q: U32) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), Te.shift.u32(q)}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.Var{0n}}}

def Ref.at3(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 4n)}

def shift.bool(s: Bool) -> Bk.Term:
  El.Term.shift(Sp.T.bool(s), 1n, 0n)

def Ann.word(+n0: Nat, w2: Word(n0)) -> Bk.Term:
  Bk.Term.Ann{Sp.T.word(n0, w2), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Sp.T.nat(n0)}}

def is_ge.of2(+n0: Nat, b0: Bool, b1: Bool, w2: Word(n0), w1: Word(n0)) -> Bool:
  Cmp.is_ge(Word.cmp(n0, put.of3(n0, b0, b1, w2), Word.shl.put(n0, True{}, Word.shl(n0, w1))))

def word.of2(+n0: Nat, b0: Bool, b1: Bool, w2: Word(n0)) -> Bk.Term:
  Sp.T.word(n0, put.of3(n0, b0, b1, w2))

def Ref.at2(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 0n)}

def App.Q110(+ns: List<&2, List<&2, Word(8n)>>, m: Nat, e: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), subst.u32(m, e)}}, Ref.at10(ns)}

def App.at7(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, g0: Word(w)) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.Var{2n}}, shift.nat2(w)}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.Var{2n}}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), Bk.Term.Var{2n}}, shift.nat2(w)}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), Bk.Term.Var{2n}}}, El.Term.shift(Sp.T.word(w, g0), 3n, 0n)}}

def tup.true() -> E.X:
  E.X.tup{E.k(Pg.Program.name.true()), E.k(Pg.Program.name.unit())}

def Ref.at(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.Ref{Pm.Names.at(ns, 5n)}

def App.at5(+ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), Bk.Term.Var{0n}}, Ref.at(ns)}}, Ref.at8(ns)}

def Let.App(+ns: List<&2, List<&2, Word(8n)>>, +n0: Nat, w1: Word(n0)) -> Bk.Term:
  Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), Te.shift.nat(n0)}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}}, E.pair(Bk.Term.Lab{Pm.Name.tuple()}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), shift.nat2(n0)}, Bk.Term.Var{0n}}, El.Term.shift(Sp.T.word(n0, w1), 3n, 0n)}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, shift.nat2(n0)}}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), shift.nat2(n0)}, Bk.Term.Var{2n}}, Bk.Term.Var{1n}}}, Bk.Term.Var{2n}}, Te.Lab.unit())))}

def add.of2(q: U32, m: Nat) -> U32:
  U32.add(U32.add(q, U32.from_nat(m)), 2)

def App.u32(ns: List<&2, List<&2, Word(8n)>>, q: U32, m: Nat, +e: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), El.Term.subst(El.Term.shift(Sp.T.u32(add.of2(q, m)), 1n, 0n), [Sp.T.u32(Fl.Float.emin(e))], 0n)}, Sp.T.u32(Fl.Float.emin(e))}

def App.shift(ns: List<&2, List<&2, Word(8n)>>, q: U32, m: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), El.Term.shift(Sp.T.u32(add.of2(q, m)), 1n, 0n)}, Bk.Term.Var{0n}}

def max.emin(q: U32, m: Nat, e: Nat) -> U32:
  U32.max(add.of2(q, m), Fl.Float.emin(e))

def min.of22(+q: U32, +m: Nat, e: Nat) -> U32:
  U32.min(U32.sub(max.emin(q, m, e), add.of2(q, m)), U32.add(U32.from_nat(m), 3))

def u32.of2(q: U32, m: Nat, e: Nat) -> Bk.Term:
  Sp.T.u32(U32.max(add.of2(q, m), Fl.Float.emin(e)))

def App.at6(ns: List<&2, List<&2, Word(8n)>>, q: U32, m: Nat, e: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), u32.of2(q, m, e)}

def App.at(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 9n)}, Bk.Term.Var{0n}}

def App.Q12(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), Bk.Term.Var{1n}}

def App.at8(+ns: List<&2, List<&2, Word(8n)>>, +q: U32, +m: Nat) -> Bk.Term:
  +t2: Bk.Term = Bk.Term.Lab{Pm.Name.succ()}
  +t1 = El.Term.subst(shift.nat2(m), [Sp.T.u32(add.of2(q, m))], 2n)
  Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), El.Term.shift(Sp.T.u32(add.of2(q, m)), 2n, 0n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), t1}}, Ref.at10(ns)}}}}, E.pair(t2, E.pair(E.pair(t2, E.pair(E.pair(t2, E.pair(t1, Te.Lab.unit())), Te.Lab.unit())), Te.Lab.unit()))}

def App.Ref(+ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 15n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 16n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 1n)}, Bk.Term.Var{2n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 17n)}, Bk.Term.Var{1n}}}}, Bk.Term.Ref{Pm.Names.at(ns, 18n)}}}

def App.at14(+ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  +t1: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.Var{3n}}, Sp.T.nat(2n)}
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), t1}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at13(ns), Bk.Term.Var{3n}}, t1}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at14(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Bk.Term.App{Bk.Quan.Q1{}, Ref.base_nat_double(), Bk.Term.Var{3n}}}}, Bk.Term.Var{1n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at15(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.Var{3n}}}, Bk.Term.Var{0n}}}, Bk.Term.Var{0n}}}}, App.Ref(ns)}

def Let.Q2(+ns: List<&2, List<&2, Word(8n)>>, +q: U32, +m: Nat, e: Nat, s: Bool, g0: Word((3n+m))) -> Bk.Term:
  +t1: Bk.Term = Bk.Term.Lab{Pm.Name.succ()}
  Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), El.Term.shift(Sp.T.u32(add.of2(q, m)), 1n, 0n)}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), Te.shift.nat(m)}, Te.shift.nat(e)}, shift.bool2(s)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 6n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 7n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 8n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 9n)}, Bk.Term.Var{0n}}, El.Term.shift(Sp.T.u32(U32.add(U32.add(q, U32.from_nat(m)), 2)), 2n, 0n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 0n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 1n)}, El.Term.shift(Sp.T.nat(m), 2n, 0n)}}, Bk.Term.Ref{Pm.Names.at(ns, 10n)}}}}}, E.pair(t1, E.pair(E.pair(t1, E.pair(E.pair(t1, E.pair(Te.shift.nat(m), Te.Lab.unit())), Te.Lab.unit())), Te.Lab.unit()))}, El.Term.shift(Sp.T.word(3n+m, g0), 2n, 0n)}}, Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), Bk.Term.Var{1n}}}}

def sub.of2(q: U32, w: Nat, m: Nat) -> U32:
  U32.sub(q, U32.from_nat(Nat.add(w, Nat.add(m, 3n))))

def App.Q14(+ns: List<&2, List<&2, Word(8n)>>, q: U32, w: Nat, m: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), Sp.T.u32(sub.of2(q, w, m))}, Ref.at(ns)}}, Ref.at8(ns)}

def is_ne.of2(q: U32, w: Nat, m: Nat) -> Bool:
  U32.is_ne(U32.and(sub.of2(q, w, m), 1), 0)

def App.at17(+ns: List<&2, List<&2, Word(8n)>>, q: U32, w: Nat, m: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Ref.at16(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at17(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), El.Term.shift(Sp.T.u32(sub.of2(q, w, m)), 2n, 0n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 17n)}, Bk.Term.Var{1n}}}}, Ref.at18(ns)}}

def bool.of2(q: U32, w: Nat, m: Nat) -> Bk.Term:
  Sp.T.bool(U32.is_ne(U32.and(sub.of2(q, w, m), 1), 0))

def App.at16(+ns: List<&2, List<&2, Word(8n)>>, +q: U32, +w: Nat, +m: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Ref.at16(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at17(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), El.Term.shift(Sp.T.u32(sub.of2(q, w, m)), 1n, 0n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 17n)}, El.Term.shift(Sp.T.bool(U32.is_ne(U32.and(sub.of2(q, w, m), 1), 0)), 1n, 0n)}}}, Ref.at18(ns)}}

def nat.of2(w: Nat, m: Nat) -> Bk.Term:
  Sp.T.nat(Nat.add(w, Nat.add(m, 3n)))

def f.arg(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat) -> E.X:
  E.X.f{Pm.Names.at(ns, 5n), E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(w)}, E.X.arg{Bk.Quan.Q1{}, E.X.f{Pm.Names.at(ns, 5n), E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(m)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(3n)}, E.X.nil{}}}, Sp.T.nat(Nat.add(m, 3n))}, E.X.nil{}}}, nat.of2(w, m)}

def shift.of22(w: Nat, m: Nat) -> Bk.Term:
  El.Term.shift(nat.of2(w, m), 1n, 0n)

def subst.of22(+w: Nat, +m: Nat, q: U32) -> Bk.Term:
  El.Term.subst(shift.of22(w, m), [bool.of2(q, w, m)], 0n)

def shift.of2(w: Nat, m: Nat) -> Bk.Term:
  El.Term.shift(nat.of2(w, m), 2n, 0n)

def subst.of2(+w: Nat, +m: Nat, q: U32) -> Bk.Term:
  El.Term.subst(shift.of2(w, m), [Sp.T.u32(sub.of2(q, w, m))], 1n)

def App.of22(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat, +q: U32) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), shift.of22(w, m)}, Sp.T.nat(2n)}}, (+t1 = El.Term.shift(nat.of2(w, m), 1n, 0n); Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at13(ns), t1}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t1}, Sp.T.nat(2n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at14(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Bk.Term.App{Bk.Quan.Q1{}, Ref.base_nat_double(), t1}}}, El.Term.shift(Sp.T.bool(U32.is_ne(U32.and(sub.of2(q, w, m), 1), 0)), 1n, 0n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at15(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t1}}, Bk.Term.Var{0n}}}, Bk.Term.Var{0n}}})}, App.at16(ns, q, w, m)}

def App.at12(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat) -> Bk.Term:
  +t1 = El.Term.shift(nat.of2(w, m), 3n, 0n)
  +t2: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t1}, Sp.T.nat(2n)}
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), t2}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at13(ns), t1}, t2}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at14(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Bk.Term.App{Bk.Quan.Q1{}, Ref.base_nat_double(), t1}}}, Bk.Term.Var{1n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at15(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t1}}, Bk.Term.Var{0n}}}, Bk.Term.Var{0n}}}}

def Let.Let(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat, g0: Word(w)) -> Bk.Term:
  Bk.Term.Let{Bk.Quan.Q2{}, App.at5(ns), Bk.Term.Let{Bk.Quan.Q2{}, (+t1 = El.Term.shift(nat.of2(w, m), 2n, 0n); Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t1}, Te.shift.nat(w)}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t1}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), t1}, Te.shift.nat(w)}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), t1}}, El.Term.shift(Sp.T.word(w, g0), 2n, 0n)}}), Bk.Term.App{Bk.Quan.Q1{}, App.at12(ns, w, m), App.Ref(ns)}}}

def App.App(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat) -> Bk.Term:
  +t1 = El.Term.shift(nat.of2(w, m), 2n, 0n)
  +t2: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t1}, Sp.T.nat(2n)}
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), t2}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at13(ns), t1}, t2}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at14(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Bk.Term.App{Bk.Quan.Q1{}, Ref.base_nat_double(), t1}}}, Bk.Term.Var{1n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at15(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t1}}, Bk.Term.Var{0n}}}, Bk.Term.Var{0n}}}}

def Let.Q1(+ns: List<&2, List<&2, Word(8n)>>, +s: Bool, b1: Bool, b3: Bool, b5: Bool, +m: Nat, e: Nat, base: U32) -> Bk.Term:
  Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), E.pair(Lab.fl_dir_nearest(), Te.Lab.unit())}, shift.bool(s)}, shift.bool(b1)}, shift.bool(b3)}, shift.bool(b5)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), Te.shift.nat(m)}, Te.shift.nat(e)}, shift.bool2(s)}, (+t1 = El.Term.shift(Sp.T.nat(m), 2n, 0n); Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Ref{Pm.Names.at(ns, 4n)}, t1}, Sp.T.nat(2n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{Pm.Names.at(ns, 5n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.base_nat_add()}, t1}, Sp.T.nat(2n)}}}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 6n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 1n)}, t1}, Sp.T.nat(2n)}}, Bk.Term.Var{1n}}}, Bk.Term.Var{1n}}})}, El.Term.shift(Sp.T.u32(base), 2n, 0n)}}

def resize.cat(+w: Nat, +m: Nat, g0: Word(w)) -> Word(( Nat.double(Nat.add(w, Nat.add(m, 3n))))):
  Sd.Word.resize(Nat.add(Nat.add(w, Nat.add(m, 3n)), w), Nat.double(Nat.add(w, Nat.add(m, 3n))), Sd.Word.cat(Nat.add(w, Nat.add(m, 3n)), w, Word.zero(Nat.add(w, Nat.add(m, 3n))), g0))

def pick.of2(+w: Nat, +m: Nat, q: U32, +g0: Word(w)) -> Word(double.of2(w, m)):
  Bool.pick(Word(double.of2(w, m)), is_ne.of2(q, w, m), Word.shl(double.of2(w, m), resize.cat(w, m, g0)), resize.cat(w, m, g0))

def word.cat(+w: Nat, +m: Nat, g0: Word(w)) -> Bk.Term:
  Sp.T.word(double.of2(w, m), resize.cat(w, m, g0))

def subst.cat(+w: Nat, +m: Nat, g0: Word(w)) -> Bk.Term:
  El.Term.subst(shift.of22(w, m), [word.cat(w, m, g0)], 0n)

def pair.Lab(+ns: List<&2, List<&2, Word(8n)>>, +n0: Nat, w1: Word(n0), +b0: Bool, +b1: Bool, +w2: Word(n0)) -> Bk.Term:
  +t2 = El.Term.shift(Sp.T.word(n0, put.of3(n0, b0, b1, w2)), 2n, 0n)
  +t1 = El.Term.shift(Sp.T.nat(n0), 2n, 0n)
  E.pair(Bk.Term.Lab{Pm.Name.tuple()}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 0n)}, t1}, Bk.Term.Var{0n}}, El.Term.shift(Sp.T.word(n0, w1), 2n, 0n)}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{Pm.Names.at(ns, 4n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, t1}}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Names.at(ns, 5n)}, t1}, t2}, Bk.Term.Var{1n}}}, t2}, Bk.Term.Lab{Pg.Program.name.unit()})))

def tup.k() -> E.X:
  E.X.tup{E.k(Pg.Program.name.false()), E.k(Pg.Program.name.unit())}

def c2.true() -> E.X:
  +t1 = Pg.Program.name.wcon()
  E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.k(), tup.wnil()}}}}}}}}}

def c2.wcon() -> E.X:
  +t1 = Pg.Program.name.wcon()
  E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), tup.wnil()}}}}}}}}}}}}}}}

def shift.nat(m: Nat) -> Bk.Term:
  El.Term.shift(Sp.T.nat(m), 1n, 0n)

def App.Q111(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat, +q: U32) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), subst.of22(w, m, q)}, El.Term.subst(shift.nat(w), [bool.of2(q, w, m)], 0n)}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), subst.of22(w, m, q)}}

def App.Q25(ns: List<&2, List<&2, Word(8n)>>, +m: Nat, +q: U32, +e: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), El.Term.subst(shift.nat(m), [u32.of2(q, m, e)], 0n)}, El.Term.subst(shift.nat(e), [u32.of2(q, m, e)], 0n)}

def App.Q18(+ns: List<&2, List<&2, Word(8n)>>, +n0: Nat, +w1: Word(n0), b0: Bool, b1: Bool, w2: Word(n0)) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), El.Term.subst(shift.nat(n0), [word.of22(n0, w1)], 0n)}, El.Term.subst(El.Term.shift(word.of2(n0, b0, b1, w2), 1n, 0n), [word.of22(n0, w1)], 0n)}, word.of22(n0, w1)}}

def App.at10(+ns: List<&2, List<&2, Word(8n)>>, +m: Nat, q: U32, e: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), El.Term.subst(shift.nat(m), [u32.of2(q, m, e)], 0n)}}, Ref.at10(ns)}

def App.Q16(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat, +q: U32) -> Bk.Term:
  +t1 = El.Term.subst(shift.of22(w, m), [bool.of2(q, w, m)], 0n)
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t1}, El.Term.subst(shift.nat(w), [bool.of2(q, w, m)], 0n)}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t1}}

def App.nat2(+ns: List<&2, List<&2, Word(8n)>>, +m: Nat, e: Nat, s: Bool, g0: Word((3n+m))) -> Bk.Term:
  +t1: Bk.Term = Bk.Term.Lab{Pm.Name.succ()}
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), shift.nat2(m)}, shift.nat2(e)}, El.Term.shift(Sp.T.bool(s), 3n, 0n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), Bk.Term.Var{2n}}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), shift.nat2(m)}}, Ref.at10(ns)}}}}, E.pair(t1, E.pair(E.pair(t1, E.pair(E.pair(t1, E.pair(shift.nat2(m), Te.Lab.unit())), Te.Lab.unit())), Te.Lab.unit()))}, El.Term.shift(Sp.T.word(3n+m, g0), 3n, 0n)}}

def App.Q13(ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), Bk.Term.Var{1n}}, Bk.Term.Var{0n}}

def Let.at5(+ns: List<&2, List<&2, Word(8n)>>, +e: Nat, m: Nat, s: Bool, g0: Word((3n+m))) -> Bk.Term:
  Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), shift.nat(e)}, Bk.Term.Let{Bk.Quan.Q2{}, App.Q13(ns), Bk.Term.App{Bk.Quan.Q1{}, App.nat2(ns, m, e, s, g0), App.Q12(ns)}}}

def pair.pair(+m: Nat, q: U32, e: Nat) -> Bk.Term:
  E.pair(Bk.Term.Lab{Pm.Name.succ()}, E.pair(E.pair(Bk.Term.Lab{Pm.Name.succ()}, E.pair(E.pair(Bk.Term.Lab{Pm.Name.succ()}, E.pair(El.Term.subst(shift.nat(m), [u32.of2(q, m, e)], 0n), Te.Lab.unit())), Te.Lab.unit())), Te.Lab.unit()))

def App.Q24(ns: List<&2, List<&2, Word(8n)>>, p_t: Bk.Term, +n0: Nat, +w2: Word(n0)) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at2(ns), El.Term.subst(El.Term.shift(p_t, 1n, 0n), [Ann.word(n0, w2)], 0n)}, El.Term.subst(shift.nat(n0), [Ann.word(n0, w2)], 0n)}

def subst.is_up(m: Nat, s: Bool, b1: Bool, b3: Bool, b5: Bool) -> Bk.Term:
  El.Term.subst(shift.nat(m), [bool.is_up(s, b1, b3, b5)], 0n)

def App.of2(+ns: List<&2, List<&2, Word(8n)>>, +n0: Nat, +b0: Bool, +b1: Bool, +w2: Word(n0), w1: Word(n0)) -> Bk.Term:
  +t1 = El.Term.subst(shift.nat(n0), [word.of2(n0, b0, b1, w2)], 0n)
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t1}, E.pair(Lab.true(), Te.Lab.unit())}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), t1}, El.Term.subst(shift.word(n0, w1), [word.of2(n0, b0, b1, w2)], 0n)}}

def App.true(+ns: List<&2, List<&2, Word(8n)>>, +n0: Nat, w1: Word(n0)) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), shift.nat(n0)}, E.pair(Lab.true(), Te.Lab.unit())}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), shift.nat(n0)}, shift.word(n0, w1)}}

def App.Q22(ns: List<&2, List<&2, Word(8n)>>, m: Nat, e: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), shift.nat(m)}, shift.nat(e)}

def App.at9(+ns: List<&2, List<&2, Word(8n)>>, +m: Nat, +e: Nat, s: Bool, w1: Word(m)) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at9(ns), shift.nat(m)}, shift.nat(e)}, shift.bool(s)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), shift.nat(e)}}}, shift.word(m, w1)}, Bk.Term.Var{0n}}

def Let.at9(+ns: List<&2, List<&2, Word(8n)>>, +n0: Nat, +b0: Bool, +b1: Bool, +w2: Word(n0), w1: Word(n0)) -> Bk.Term:
  Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), shift.nat(n0)}, El.Term.shift(word.of2(n0, b0, b1, w2), 1n, 0n)}, Bk.Term.Var{0n}}}, pair.Lab(ns, n0, w1, b0, b1, w2)}

def subst.nat(p1: Nat) -> Bk.Term:
  El.Term.subst(shift.nat(p1), [If.nothing()], 0n)

def App.Q19(ns: List<&2, List<&2, Word(8n)>>, m: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), subst.nat(m)}, Sp.T.nat(3n)}

def App.subst(+ns: List<&2, List<&2, Word(8n)>>, w: Nat, m: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), El.Term.subst(shift.nat(w), [If.nothing()], 0n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), El.Term.subst(shift.nat(m), [If.nothing()], 0n)}, Sp.T.nat(3n)}}

def App.at2(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat, g0: Word(w)) -> Bk.Term:
  +t1 = El.Term.shift(nat.of2(w, m), 1n, 0n)
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t1}, shift.nat(w)}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t1}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), t1}, shift.nat(w)}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), t1}}, shift.word(w, g0)}}

def inst.Let(+ns: List<&2, List<&2, Word(8n)>>, +w: Nat, +m: Nat, g0: Word(w), +q: U32) -> Bk.Term:
  El.Term.inst(Bk.Term.Let{Bk.Quan.Q2{}, App.at2(ns, w, m, g0), Bk.Term.App{Bk.Quan.Q1{}, App.App(ns, w, m), App.at17(ns, q, w, m)}}, bool.of2(q, w, m))

def pair.tuple(+ns: List<&2, List<&2, Word(8n)>>, +n0: Nat, +w1: Word(n0), +b0: Bool, +b1: Bool, +w2: Word(n0)) -> Bk.Term:
  +t1 = El.Term.shift(word.of2(n0, b0, b1, w2), 1n, 0n)
  E.pair(Bk.Term.Lab{Pm.Name.tuple()}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), shift.nat(n0)}, Bk.Term.Var{0n}}, shift.word(n0, w1)}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, shift.nat(n0)}}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), shift.nat(n0)}, t1}, El.Term.shift(Sp.T.word(n0, put.of2(n0, w1)), 1n, 0n)}}, t1}, Te.Lab.unit())))

def App.Q17(+ns: List<&2, List<&2, Word(8n)>>, +m: Nat, e: Nat, +w: Nat, b1: Bool, w2: Word(w), q3: U32) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, App.Q22(ns, m, e), shift.nat(w)}, (+t1: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), shift.nat(w)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), shift.nat(m)}, Sp.T.nat(3n)}}; Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), t1}, t1}, shift.bool(b1)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), shift.nat(w)}, t1}, shift.word(w, w2)}}, Te.shift.u32(q3)})}

def App.nat(+ns: List<&2, List<&2, Word(8n)>>, +m: Nat, +e: Nat, s: Bool, q: U32, g0: Word((3n+m))) -> Bk.Term:
  +t1: Bk.Term = Bk.Term.Lab{Pm.Name.succ()}
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), shift.nat(m)}, shift.nat(e)}, shift.bool(s)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), El.Term.shift(Sp.T.u32(add.of2(q, m)), 1n, 0n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), shift.nat(m)}}, Ref.at10(ns)}}}}, E.pair(t1, E.pair(E.pair(t1, E.pair(E.pair(t1, E.pair(shift.nat(m), Te.Lab.unit())), Te.Lab.unit())), Te.Lab.unit()))}, shift.word2(m, g0)}}, Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), shift.u32(e)}}

def f32_bits(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_bits{}}, n>, +x: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(x)}], Sp.T.word(32n, F32.Float32.bits(x))>:
  match g x:
    case G.Good.mk{+ns, +hb, _} U32{+w1}:
      E.cn(ds, n, [W.A.l{Sp.T.u32(x)}], Sp.T.word(32n, F32.Float32.bits(x)), G.tm(Pm.Prim.flt{Pm.Flt.f32_bits{}}, Con{n, ns}), E.w(32n, w1), hb, {==}, {==}, Unit{})

def f32_nan(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_nan{}}, n>) -> E.Cl<ds, n, [], Sp.T.word(32n, F32.Float32.nan())>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t3: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_nan{}}
      +t2 = Pm.Names.at(ns, 1n)
      +t1 = Pg.Program.name.wcon()
      +gd0 = Cn.pick(G.us(t3), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t3), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [], Sp.T.word(32n, F32.Float32.nan()), G.tm(t3, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{t2, E.X.nil{}, Sp.T.u32(2143289344)}, E.X.nil{}), Sp.T.word(32n, F32.Float32.bits(2143289344))}, hb, {==}, {==}, ({\{G.Good.mk: ns2 => hb2 => _ => E.cn(ds, t2, [], Sp.T.u32(2143289344), G.tm(Pm.Prim.flt{Pm.Flt.lit_2143289344{}}, Con{t2, ns2}), E.X.c1{Pm.Name.u32(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.true(), c2.true()}}}}}}}}}}}}}}}}}}}}}}}}, hb2, {==}, {==}, Unit{}); \{}} : @+g2: G.Good<ds, Pm.Prim.flt{Pm.Flt.lit_2143289344{}}, t2> -> E.Cl<ds, t2, [], Sp.T.u32(2143289344)>}(gd1), f32_bits(ds, Pm.Names.at(ns, 0n), gd0, 2143289344), Unit{}))

def f32_canon_if(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_canon_if{}}, n>, +w: Word(32n), +is_number: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, w)}, W.A.l{Sp.T.bool(is_number)}], Sp.T.word(32n, F32.Float32.canon.if(w, is_number))>:
  match g is_number:
    case G.Good.mk{+ns, +hb, _} True{}:
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, w)}, W.A.l{Sp.T.bool(True{})}], Sp.T.word(32n, F32.Float32.canon.if(w, True{})), G.tm(Pm.Prim.flt{Pm.Flt.f32_canon_if{}}, Con{n, ns}), E.w(32n, w), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} False{}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.f32_canon_if{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, w)}, W.A.l{Sp.T.bool(False{})}], Sp.T.word(32n, F32.Float32.canon.if(w, False{})), G.tm(Pm.Prim.flt{Pm.Flt.f32_canon_if{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.X.nil{}, Sp.T.word(32n, F32.Float32.nan())}, hb, {==}, {==}, (f32_nan(ds, Pm.Names.at(ns, 0n), gd0), Unit{}))

def f32_out(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_out{}}, n>, +r: Fl.Float.Out<32n>) -> E.Cl<ds, n, [W.A.l{En.T.out(32n, r)}], Sp.T.word(32n, F32.Float32.out(r))>:
  match g r:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Out.val{+w1}:
      +t6 = Pm.Names.at(ns, 0n)
      +t5 = Sp.T.word(32n, F32.Float32.canon(w1))
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_canon{}}
      +t1 = Pg.Program.name.wcon()
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.f32_out{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{En.T.out(32n, r)}], Sp.T.word(32n, F32.Float32.out(r)), G.tm(Pm.Prim.flt{Pm.Flt.f32_out{}}, Con{n, ns}), E.X.f{t6, E.a2(E.w(32n, w1), E.X.nil{}), t5}, hb, {==}, {==}, ({\{G.Good.mk: +ns4 => hb4 => +hg2 => (+t4 = Pm.Names.at(ns4, 4n); (+t3 = Pm.Names.at(ns4, 3n); (+gd02 = Cn.pick(G.us(t2), ns4, 0n, ds, hg2, {==}); +gd12 = Cn.pick(G.us(t2), ns4, 1n, ds, hg2, {==}); +gd2 = Cn.pick(G.us(t2), ns4, 2n, ds, hg2, {==}); +gd3 = Cn.pick(G.us(t2), ns4, 3n, ds, hg2, {==}); +gd4 = Cn.pick(G.us(t2), ns4, 4n, ds, hg2, {==}); E.cn(ds, t6, [W.A.l{Sp.T.word(32n, w1)}], t5, G.tm(t2, Con{t6, ns4}), E.X.f{Pm.Names.at(ns4, 0n), E.a1(E.w(32n, w1), E.a1(E.X.f{Pm.Names.at(ns4, 1n), E.a1(E.X.f{Pm.Names.at(ns4, 2n), E.a1(E.X.c1{Pm.Name.u32(), E.w(32n, w1)}, E.a1(E.X.f{t3, E.X.nil{}, Sp.T.u32(2147483647)}, E.X.nil{})), Sp.T.u32(U32.and(U32{w1}, 2147483647))}, E.a1(E.X.f{t4, E.X.nil{}, Sp.T.u32(2139095041)}, E.X.nil{})), Sp.T.bool(U32.is_lt(U32.and(U32{w1}, 2147483647), 2139095041))}, E.X.nil{})), Sp.T.word(32n, F32.Float32.canon.if(w1, U32.is_lt(U32.and(U32{w1}, 2147483647), 2139095041)))}, hb4, {==}, {==}, ({\{G.Good.mk: ns2 => hb2 => _ => E.cn(ds, t3, [], Sp.T.u32(2147483647), G.tm(Pm.Prim.flt{Pm.Flt.lit_2147483647{}}, Con{t3, ns2}), E.X.c1{Pm.Name.u32(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), c2.true()}}}}}}}}}}}}}}}}}}}}}}}}, hb2, {==}, {==}, Unit{}); \{}} : @+g2: G.Good<ds, Pm.Prim.flt{Pm.Flt.lit_2147483647{}}, t3> -> E.Cl<ds, t3, [], Sp.T.u32(2147483647)>}(gd3), Ba.u32_and(ds, Pm.Names.at(ns4, 2n), gd2, U32{w1}, 2147483647), {\{G.Good.mk: ns3 => hb3 => _ => E.cn(ds, t4, [], Sp.T.u32(2139095041), G.tm(Pm.Prim.flt{Pm.Flt.lit_2139095041{}}, Con{t4, ns3}), E.X.c1{Pm.Name.u32(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), c2.true()}}}}}}}}}}}}}}}}}}}}}}}}, hb3, {==}, {==}, Unit{}); \{}} : @+g3: G.Good<ds, Pm.Prim.flt{Pm.Flt.lit_2139095041{}}, t4> -> E.Cl<ds, t4, [], Sp.T.u32(2139095041)>}(gd4), U.is_lt(ds, Pm.Names.at(ns4, 1n), G.i2(ds, Pm.Names.at(ns4, 1n), Pm.Prim.u32_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.u32_cmp{}, gd12, {==}), U32.and(U32{w1}, 2147483647), 2139095041), f32_canon_if(ds, Pm.Names.at(ns4, 0n), gd02, w1, U32.is_lt(U32.and(U32{w1}, 2147483647), 2139095041)), Unit{}))))); \{}} : @+g4: G.Good<ds, t2, t6> -> E.Cl<ds, t6, [W.A.l{Sp.T.word(32n, w1)}], t5>}(gd0), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Out.nan{+b2}:
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.f32_out{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{En.T.out(32n, r)}], Sp.T.word(32n, F32.Float32.out(r)), G.tm(Pm.Prim.flt{Pm.Flt.f32_out{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 1n), E.X.nil{}, Sp.T.word(32n, F32.Float32.nan())}, hb, {==}, {==}, (f32_nan(ds, Pm.Names.at(ns, 1n), gd1), Unit{}))

def sd_cat(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_cat{}}, n>, +k: Nat, +n0: Nat, +n0_t: Bk.Term, +lo: Word(k), +hi: Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(k)}, W.A.d{n0_t}, W.A.l{Sp.T.word(k, lo)}, W.A.l{Sp.T.word(n0, hi)}], Sp.T.word(Nat.add(k, n0), Sd.Word.cat(k, n0, lo, hi))>:
  match g k lo:
    case G.Good.mk{+ns, +hb, _} 0n WNil{}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.d{n0_t}, W.A.l{Sp.T.word(0n, lo)}, W.A.l{Sp.T.word(n0, hi)}], Sp.T.word(Nat.add(0n, n0), Sd.Word.cat(0n, n0, lo, hi)), G.tm(Pm.Prim.flt{Pm.Flt.sd_cat{}}, Con{n, ns}), E.w(n0, hi), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} 1n++p1 WCon{+b2, +w3}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.d{n0_t}, W.A.l{Sp.T.word(1n+p1, lo)}, W.A.l{Sp.T.word(n0, hi)}], Sp.T.word(Nat.add(1n+p1, n0), Sd.Word.cat(1n+p1, n0, lo, hi)), G.tm(Pm.Prim.flt{Pm.Flt.sd_cat{}}, Con{n, ns}), E.X.c2{Pg.Program.name.wcon(), E.b(b2), E.X.f{n, E.a1(E.n(p1), E.X.dead{n0_t, E.a1(E.w(p1, w3), E.a1(E.w(n0, hi), E.X.nil{}))}), Sp.T.word(Nat.add(p1, n0), Sd.Word.cat(p1, n0, w3, hi))}}, hb, {==}, {==}, (sd_cat(ds, n, g, p1, n0, n0_t, w3, hi), Unit{}))

def sd_high(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_high{}}, n>, +n0: Nat, +m: Nat, +w: Word(Nat.add(n0, m))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(Nat.add(n0, m), w)}], Sp.T.word(m, Sd.Word.high(n0, m, w))>:
  match g n0 w:
    case G.Good.mk{+ns, +hb, _} 0n +w:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(Nat.add(0n, m), w)}], Sp.T.word(m, Sd.Word.high(0n, m, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_high{}}, Con{n, ns}), E.w(Nat.add(0n, m), w), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} 1n++p1 WCon{+b2, +w3}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(Nat.add(1n+p1, m), w)}], Sp.T.word(m, Sd.Word.high(1n+p1, m, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_high{}}, Con{n, ns}), E.X.f{n, E.a1(E.n(p1), E.a1(E.n(m), E.a1(E.w(Nat.add(p1, m), w3), E.X.nil{}))), Sp.T.word(m, Sd.Word.high(p1, m, w3))}, hb, {==}, {==}, (sd_high(ds, n, g, p1, m, w3), Unit{}))

def sd_split(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_split{}}, n>, +n0: Nat, +m: Nat, +w: Word(Nat.add(n0, m))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(Nat.add(n0, m), w)}], En.T.words(n0, m, Sd.Word.split(n0, m, w))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.sd_split{}}
      +t1 = E.a1(E.n(n0), E.a1(E.n(m), E.a1(E.w(Nat.add(n0, m), w), E.X.nil{})))
      +gd0 = Cn.pick(G.us(t2), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t2), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(Nat.add(n0, m), w)}], En.T.words(n0, m, Sd.Word.split(n0, m, w)), G.tm(t2, Con{n, ns}), E.X.c2{Pm.Name.tuple(), E.X.f{Pm.Names.at(ns, 0n), t1, Sp.T.word(n0, Sd.Word.low(n0, m, w))}, E.X.f{Pm.Names.at(ns, 1n), t1, Sp.T.word(m, Sd.Word.high(n0, m, w))}}, hb, {==}, {==}, (By.low(ds, Pm.Names.at(ns, 0n), G.i0(ds, Pm.Names.at(ns, 0n), Pm.Prim.word_low{}, gd0, {==}), n0, m, w), sd_high(ds, Pm.Names.at(ns, 1n), gd1, n0, m, w), Unit{}))

def pack(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.pack{}}, n>, +m: Nat, +e: Nat, +s: Bool, +mag: Word(Nat.add(m, e))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(Nat.add(m, e), mag)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.pack(m, e, s, mag))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t5: Pm.Prim = Pm.Prim.flt{Pm.Flt.pack_of{}}
      +t3 = Pm.Names.at(ns, 0n)
      +t1: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.base_nat_add(), Sp.T.nat(e)}, Sp.T.nat(1n)}
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.pack{}}), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.pack{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(Nat.add(m, e), mag)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.pack(m, e, s, mag)), G.tm(Pm.Prim.flt{Pm.Flt.pack{}}, Con{n, ns}), E.X.f{t3, E.a1(E.n(m), E.a2(E.n(e), E.a1(E.b(s), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(m), E.a2(E.n(e), E.a2(E.w(Nat.add(m, e), mag), E.X.nil{}))), En.T.words(m, e, Sd.Word.split(m, e, mag))}, E.X.nil{})))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.pack.of(m, e, s, Sd.Word.split(m, e, mag)))}, hb, {==}, {==}, (sd_split(ds, Pm.Names.at(ns, 1n), gd1, m, e, mag), {\{G.Good.mk: +ns2 => hb2 => hg2 => (+t4 = Pm.Names.at(ns2, 0n); \{Tuple: +w1 => +w2 => (+t2 = Sd.Word.cat(e, 1n, w2, WCon{s, WNil{}}); (+gd02 = Cn.pick(G.us(t5), ns2, 0n, ds, hg2, {==}); E.cn(ds, t3, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.words(m, e, (w1, w2))}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.pack.of(m, e, s, (w1, w2))), G.tm(t5, Con{t3, ns2}), E.X.f{t4, E.a1(E.n(m), E.X.dead{t1, E.a1(E.w(m, w1), E.a1(E.X.f{t4, E.a1(E.n(e), E.X.dead{Sp.T.nat(1n), E.a1(E.w(e, w2), E.a1(E.X.c2{Pg.Program.name.wcon(), E.b(s), tup.wnil()}, E.X.nil{}))}), Sp.T.word(Nat.add(e, 1n), t2)}, E.X.nil{}))}), Sp.T.word(Nat.add(m, Nat.add(e, 1n)), Sd.Word.cat(m, Nat.add(e, 1n), w1, t2))}, hb2, {==}, {==}, (sd_cat(ds, t4, gd02, e, 1n, Sp.T.nat(1n), w2, WCon{s, WNil{}}), sd_cat(ds, t4, gd02, m, Nat.add(e, 1n), t1, w1, t2), Unit{})))); \{}}); \{}} : @+g2: G.Good<ds, t5, t3> -> @fx2: Word(m) & Word(e) -> E.Cl<ds, t3, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.words(m, e, fx2)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.pack.of(m, e, s, fx2))>}(gd0, Sd.Word.split(m, e, mag)), Unit{}))

def inf(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.inf{}}, n>, +m: Nat, +e: Nat, +s: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.inf(m, e, s))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t3 = Pm.Names.at(ns, 2n)
      +t2 = G.us(Pm.Prim.flt{Pm.Flt.inf{}})
      +t1 = Sd.Word.cat(m, e, Word.zero(m), Word.not(e, Word.zero(e)))
      +gd0 = Cn.pick(t2, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t2, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t2, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t2, ns, 3n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.inf(m, e, s)), G.tm(Pm.Prim.flt{Pm.Flt.inf{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(s), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(m), E.X.dead{Sp.T.nat(e), E.a1(E.X.f{t3, E.a1(E.n(m), E.X.nil{}), Sp.T.word(m, Word.zero(m))}, E.a1(E.X.f{Pm.Names.at(ns, 3n), E.a1(E.n(e), E.a1(E.X.f{t3, E.a1(E.n(e), E.X.nil{}), Sp.T.word(e, Word.zero(e))}, E.X.nil{})), Sp.T.word(e, Word.not(e, Word.zero(e)))}, E.X.nil{}))}), Sp.T.word(Nat.add(m, e), t1)}, E.X.nil{})))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.pack(m, e, s, t1))}, hb, {==}, {==}, (Ba.word_zero(ds, t3, gd2, m), Ba.word_zero(ds, t3, gd2, e), Ba.word_not(ds, Pm.Names.at(ns, 3n), gd3, e, Word.zero(e)), sd_cat(ds, Pm.Names.at(ns, 1n), gd1, m, e, Sp.T.nat(e), Word.zero(m), Word.not(e, Word.zero(e))), pack(ds, Pm.Names.at(ns, 0n), gd0, m, e, s, t1), Unit{}))

def zero(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.zero{}}, n>, +m: Nat, +e: Nat, +s: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.zero(m, e, s))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t1 = G.us(Pm.Prim.flt{Pm.Flt.zero{}})
      +gd0 = Cn.pick(t1, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t1, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t1, ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.zero(m, e, s)), G.tm(Pm.Prim.flt{Pm.Flt.zero{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(s), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a1(E.n(m), E.a1(E.n(e), E.X.nil{})), Sp.T.nat(Nat.add(m, e))}, E.X.nil{}), Sp.T.word(Nat.add(m, e), Word.zero(Nat.add(m, e)))}, E.X.nil{})))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.pack(m, e, s, Word.zero(Nat.add(m, e))))}, hb, {==}, {==}, (Ba.nat_add(ds, Pm.Names.at(ns, 2n), gd2, m, e), Ba.word_zero(ds, Pm.Names.at(ns, 1n), gd1, Nat.add(m, e)), pack(ds, Pm.Names.at(ns, 0n), gd0, m, e, s, Word.zero(Nat.add(m, e))), Unit{}))

def sd_is_zero(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_is_zero{}}, n>, +n0: Nat, +w: Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.bool(Sd.Word.is_zero(n0, w))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t1: Pm.Prim = Pm.Prim.flt{Pm.Flt.sd_is_zero{}}
      +gd0 = Cn.pick(G.us(t1), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t1), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t1), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.bool(Sd.Word.is_zero(n0, w)), G.tm(t1, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(n0), E.a1(E.w(n0, w), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a1(E.n(n0), E.X.nil{}), Sp.T.word(n0, Word.zero(n0))}, E.X.nil{}))), Sp.T.cmp(Word.cmp(n0, w, Word.zero(n0)))}, E.X.nil{}), Sp.T.bool(Cmp.is_eq(Word.cmp(n0, w, Word.zero(n0))))}, hb, {==}, {==}, (Ba.word_zero(ds, Pm.Names.at(ns, 2n), gd2, n0), Ba.word_cmp(ds, Pm.Names.at(ns, 1n), gd1, n0, w, Word.zero(n0)), Ba.cmp_is_eq(ds, Pm.Names.at(ns, 0n), gd0, Word.cmp(n0, w, Word.zero(n0))), Unit{}))

def lit_2(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.lit_2{}}, n>) -> E.Cl<ds, n, [], Sp.T.u32(2)>:
  match g:
    case G.Good.mk{+ns, +hb, _}:
      +t1 = Pg.Program.name.wcon()
      E.cn(ds, n, [], Sp.T.u32(2), G.tm(Pm.Prim.flt{Pm.Flt.lit_2{}}, Con{n, ns}), E.X.c1{Pm.Name.u32(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), c2.wcon()}}}}}}}}}}}}}}}}}}, hb, {==}, {==}, Unit{})

def offset(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.offset{}}, n>) -> E.Cl<ds, n, [], Sp.T.u32(Fl.Float.offset())>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2 = Pm.Names.at(ns, 0n)
      +t1 = Pg.Program.name.wcon()
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.offset{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [], Sp.T.u32(Fl.Float.offset()), G.tm(Pm.Prim.flt{Pm.Flt.offset{}}, Con{n, ns}), E.X.f{t2, E.X.nil{}, Sp.T.u32(65536)}, hb, {==}, {==}, ({\{G.Good.mk: ns2 => hb2 => _ => E.cn(ds, t2, [], Sp.T.u32(65536), G.tm(Pm.Prim.flt{Pm.Flt.lit_65536{}}, Con{t2, ns2}), E.X.c1{Pm.Name.u32(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.true(), c2.wcon()}}}}}}}}}}}}}}}}}}, hb2, {==}, {==}, Unit{}); \{}} : @+g2: G.Good<ds, Pm.Prim.flt{Pm.Flt.lit_65536{}}, t2> -> E.Cl<ds, t2, [], Sp.T.u32(65536)>}(gd0), Unit{}))

def emin(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.emin{}}, n>, +e: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(e)}], Sp.T.u32(Fl.Float.emin(e))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t6 = Fl.Float.bias(e)
      +t4 = Fl.Float.offset()
      +t3 = Pm.Names.at(ns, 4n)
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.bias{}}
      +t1 = G.us(Pm.Prim.flt{Pm.Flt.emin{}})
      +gd0 = Cn.pick(t1, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t1, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t1, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t1, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t1, ns, 4n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(e)}], Sp.T.u32(Fl.Float.emin(e)), G.tm(Pm.Prim.flt{Pm.Flt.emin{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.X.nil{}, Sp.T.u32(t4)}, E.a1(E.X.f{Pm.Names.at(ns, 3n), E.X.nil{}, Sp.T.u32(1)}, E.X.nil{})), Sp.T.u32(U32.add(t4, 1))}, E.a1(E.X.f{t3, E.a1(E.n(e), E.X.nil{}), Sp.T.u32(t6)}, E.X.nil{})), Sp.T.u32(U32.sub(U32.add(t4, 1), t6))}, hb, {==}, {==}, (offset(ds, Pm.Names.at(ns, 2n), gd2), Ba.u32_lit1(ds, Pm.Names.at(ns, 3n), gd3), Ba.u32_add(ds, Pm.Names.at(ns, 1n), gd1, t4, 1), {\{G.Good.mk: +ns2 => hb2 => +hg2 => (+t5 = Pm.Names.at(ns2, 2n); (+gd02 = Cn.pick(G.us(t2), ns2, 0n, ds, hg2, {==}); +gd12 = Cn.pick(G.us(t2), ns2, 1n, ds, hg2, {==}); +gd22 = Cn.pick(G.us(t2), ns2, 2n, ds, hg2, {==}); +gd32 = Cn.pick(G.us(t2), ns2, 3n, ds, hg2, {==}); E.cn(ds, t3, [W.A.l{Sp.T.nat(e)}], Sp.T.u32(t6), G.tm(t2, Con{t3, ns2}), E.X.f{Pm.Names.at(ns2, 0n), E.a1(E.X.f{Pm.Names.at(ns2, 1n), E.a1(E.X.f{t5, E.X.nil{}, Sp.T.u32(1)}, E.a1(E.X.f{Pm.Names.at(ns2, 3n), E.a1(E.n(e), E.a1(E.n(1n), E.X.nil{})), Sp.T.nat(Nat.sub(e, 1n))}, E.X.nil{})), Sp.T.u32(U32.shln(1, Nat.sub(e, 1n)))}, E.a1(E.X.f{t5, E.X.nil{}, Sp.T.u32(1)}, E.X.nil{})), Sp.T.u32(U32.sub(U32.shln(1, Nat.sub(e, 1n)), 1))}, hb2, {==}, {==}, (Ba.u32_lit1(ds, t5, gd22), Nt.sub(ds, Pm.Names.at(ns2, 3n), G.i0(ds, Pm.Names.at(ns2, 3n), Pm.Prim.nat_sub{}, gd32, {==}), e, 1n), Ba.u32_shln(ds, Pm.Names.at(ns2, 1n), gd12, 1, Nat.sub(e, 1n)), Ba.u32_lit1(ds, t5, gd22), Ba.u32_sub(ds, Pm.Names.at(ns2, 0n), gd02, U32.shln(1, Nat.sub(e, 1n)), 1), Unit{})))); \{}} : @+g2: G.Good<ds, t2, t3> -> E.Cl<ds, t3, [W.A.l{Sp.T.nat(e)}], Sp.T.u32(t6)>}(gd4), Ba.u32_sub(ds, Pm.Names.at(ns, 0n), gd0, U32.add(t4, 1), t6), Unit{}))

def sd_resize(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_resize{}}, n>, +n0: Nat, +m: Nat, +w: Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.word(m, Sd.Word.resize(n0, m, w))>:
  match g n0 m w:
    case G.Good.mk{+ns, +hb, _} 0n 0n +w:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.word(0n, w)}], Sp.T.word(0n, Sd.Word.resize(0n, 0n, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_resize{}}, Con{n, ns}), tup.wnil(), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} 0n 1n++p2 +w:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sd_resize{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.nat(1n+p2)}, W.A.l{Sp.T.word(0n, w)}], Sp.T.word(1n+p2, Sd.Word.resize(0n, 1n+p2, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_resize{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.c1{Pm.Name.succ(), E.n(p2)}, E.X.nil{}), Sp.T.word(1n+p2, Word.zero(1n+p2))}, hb, {==}, {==}, (Ba.word_zero(ds, Pm.Names.at(ns, 0n), gd0, 1n+p2), Unit{}))
    case G.Good.mk{+ns, +hb, _} 1n++p1 0n +w:
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.word(1n+p1, w)}], Sp.T.word(0n, Sd.Word.resize(1n+p1, 0n, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_resize{}}, Con{n, ns}), tup.wnil(), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} 1n++p1 1n++p3 WCon{+b4, +w5}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.nat(1n+p3)}, W.A.l{Sp.T.word(1n+p1, w)}], Sp.T.word(1n+p3, Sd.Word.resize(1n+p1, 1n+p3, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_resize{}}, Con{n, ns}), E.X.c2{Pg.Program.name.wcon(), E.b(b4), E.X.f{n, E.a1(E.n(p1), E.a1(E.n(p3), E.a1(E.w(p1, w5), E.X.nil{}))), Sp.T.word(p3, Sd.Word.resize(p1, p3, w5))}}, hb, {==}, {==}, (sd_resize(ds, n, g, p1, p3, w5), Unit{}))

def dir_is_up(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Te.flt.dir_is_up(), n>, +d: Fl.Float.Dir, +s: Bool, +rest: Bool, +half: Bool, +odd: Bool) -> E.Cl<ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.bool(rest)}, W.A.l{Sp.T.bool(half)}, W.A.l{Sp.T.bool(odd)}], Sp.T.bool(Fl.Float.Dir.is_up(d, s, rest, half, odd))>:
  match g d:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Dir.nearest{}:
      +gd0 = Cn.pick(G.us(Te.flt.dir_is_up()), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(Te.flt.dir_is_up()), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.bool(rest)}, W.A.l{Sp.T.bool(half)}, W.A.l{Sp.T.bool(odd)}], Sp.T.bool(Fl.Float.Dir.is_up(d, s, rest, half, odd)), G.tm(Te.flt.dir_is_up(), Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.b(half), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.b(rest), E.a1(E.b(odd), E.X.nil{})), Sp.T.bool(Bool.or(rest, odd))}, E.X.nil{})), Sp.T.bool(Bool.and(half, Bool.or(rest, odd)))}, hb, {==}, {==}, (Ba.bool_or(ds, Pm.Names.at(ns, 1n), gd1, rest, odd), Ba.bool_and(ds, Pm.Names.at(ns, 0n), gd0, half, Bool.or(rest, odd)), Unit{}))
    case G.Good.mk{+ns, +hb, _} Fl.Float.Dir.trunc{}:
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.bool(rest)}, W.A.l{Sp.T.bool(half)}, W.A.l{Sp.T.bool(odd)}], Sp.T.bool(Fl.Float.Dir.is_up(d, s, rest, half, odd)), G.tm(Te.flt.dir_is_up(), Con{n, ns}), tup.k(), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Dir.ceil{}:
      +t1 = Te.flt.dir_is_up()
      +gd0 = Cn.pick(G.us(t1), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t1), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t1), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.bool(rest)}, W.A.l{Sp.T.bool(half)}, W.A.l{Sp.T.bool(odd)}], Sp.T.bool(Fl.Float.Dir.is_up(d, s, rest, half, odd)), G.tm(t1, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a1(E.b(s), E.X.nil{}), Sp.T.bool(Bool.not(s))}, E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.b(rest), E.a1(E.b(half), E.X.nil{})), Sp.T.bool(Bool.or(rest, half))}, E.X.nil{})), Sp.T.bool(Bool.and(Bool.not(s), Bool.or(rest, half)))}, hb, {==}, {==}, (Ba.bool_not(ds, Pm.Names.at(ns, 2n), gd2, s), Ba.bool_or(ds, Pm.Names.at(ns, 1n), gd1, rest, half), Ba.bool_and(ds, Pm.Names.at(ns, 0n), gd0, Bool.not(s), Bool.or(rest, half)), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Dir.floor{}:
      +gd0 = Cn.pick(G.us(Te.flt.dir_is_up()), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(Te.flt.dir_is_up()), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.bool(rest)}, W.A.l{Sp.T.bool(half)}, W.A.l{Sp.T.bool(odd)}], Sp.T.bool(Fl.Float.Dir.is_up(d, s, rest, half, odd)), G.tm(Te.flt.dir_is_up(), Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.b(s), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.b(rest), E.a1(E.b(half), E.X.nil{})), Sp.T.bool(Bool.or(rest, half))}, E.X.nil{})), Sp.T.bool(Bool.and(s, Bool.or(rest, half)))}, hb, {==}, {==}, (Ba.bool_or(ds, Pm.Names.at(ns, 1n), gd1, rest, half), Ba.bool_and(ds, Pm.Names.at(ns, 0n), gd0, s, Bool.or(rest, half)), Unit{}))

def round_bits(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.round_bits{}}, n>, +m: Nat, +e: Nat, +s: Bool, fh: Word(m) & Word(2n), +base: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.words(m, 2n, fh)}, W.A.l{Sp.T.u32(base)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.bits(m, e, s, fh, base))>:
  match g fh:
    case G.Good.mk{+ns, +hb, +hg} Tuple{+w1, +w2}:
      -t19: W.A = W.A.l{Sp.T.bool(s)}
      +t16 = Pm.Names.at(ns, 4n)
      -t15: W.A = W.A.l{Sp.T.nat(e)}
      +t12 = Sp.T.word(m, w1)
      +t11 = Pm.Names.at(ns, 2n)
      +t9: Pm.Prim = Pm.Prim.flt{Pm.Flt.inf_field{}}
      +t8 = Fl.Float.inf_field(e)
      +t4 = G.us(Pm.Prim.flt{Pm.Flt.round_bits{}})
      +t3: Pm.Prim = Pm.Prim.flt{Pm.Flt.round_field{}}
      +t2 = Sd.Word.resize(2n, 32n, w2)
      +t1 = Sp.T.u32(U32.add(base, U32{t2}))
      -t14: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), t1}
      -t13 = El.Term.subst(shift.nat(e), [t1], 0n)
      -t7 = El.Term.inst(App.at9(ns, m, e, s, w1), t1)
      -t6: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, t14, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), t13}}
      -t5: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Ref.at9(ns), El.Term.subst(shift.nat(m), [t1], 0n)}
      +gd0 = Cn.pick(t4, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t4, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t4, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t4, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t4, ns, 4n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, t15, t19, W.A.l{En.T.words(m, 2n, fh)}, W.A.l{Sp.T.u32(base)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.bits(m, e, s, fh, base)), G.tm(Pm.Prim.flt{Pm.Flt.round_bits{}}, Con{n, ns}), E.X.let{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 0n), E.a1(E.u(base), E.a1(E.X.c1{Pm.Name.u32(), E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(2n), E.a1(E.n(32n), E.a1(E.w(2n, w2), E.X.nil{}))), Sp.T.word(32n, t2)}}, E.X.nil{})), t1}, App.at9(ns, m, e, s, w1), E.X.f{t11, E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(s), E.a1(E.X.f{Pm.Names.at(ns, 3n), E.a1(E.u(U32.add(base, U32{t2})), E.a1(E.X.f{t16, E.a1(E.n(e), E.X.nil{}), Sp.T.u32(t8)}, E.X.nil{})), Sp.T.bool(U32.is_ge(U32.add(base, U32{t2}), t8))}, E.a1(E.w(m, w1), E.a1(E.u(U32.add(base, U32{t2})), E.X.nil{})))))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.field(m, e, s, U32.is_ge(U32.add(base, U32{t2}), t8), w1, U32.add(base, U32{t2})))}}, hb, {==}, {==}, (sd_resize(ds, Pm.Names.at(ns, 1n), gd1, 2n, 32n, w2), Ba.u32_add(ds, Pm.Names.at(ns, 0n), gd0, base, U32{t2}), %If.down0(Sp.T.nat(m), t1, P.nat(m)) : {t7 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at9(ns), _}, Sp.T.nat(e)}, Sp.T.bool(s)}, Bk.Term.App{Bk.Quan.Q1{}, t14, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), Sp.T.nat(e)}}}, t12}, t1} : Bk.Term}; %If.down0(Sp.T.nat(e), t1, P.nat(e)) : {t7 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, t5, _}, Sp.T.bool(s)}, Bk.Term.App{Bk.Quan.Q1{}, t14, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), _}}}, t12}, t1} : Bk.Term}; %If.down0(Sp.T.bool(s), t1, P.bool(s)) : {t7 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, t5, t13}, _}, t6}, t12}, t1} : Bk.Term}; %If.down0(t12, t1, P.word(m, w1)) : {t7 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, t5, t13}, El.Term.subst(shift.bool(s), [t1], 0n)}, t6}, _}, t1} : Bk.Term}; {==}, {\{G.Good.mk: +ns3 => hb3 => +hg3 => (+t17 = Pm.Names.at(ns3, 2n); (+gd03 = Cn.pick(G.us(t9), ns3, 0n, ds, hg3, {==}); +gd13 = Cn.pick(G.us(t9), ns3, 1n, ds, hg3, {==}); +gd23 = Cn.pick(G.us(t9), ns3, 2n, ds, hg3, {==}); E.cn(ds, t16, [t15], Sp.T.u32(t8), G.tm(t9, Con{t16, ns3}), E.X.f{Pm.Names.at(ns3, 0n), E.a1(E.X.f{Pm.Names.at(ns3, 1n), E.a1(E.X.f{t17, E.X.nil{}, Sp.T.u32(1)}, E.a1(E.n(e), E.X.nil{})), Sp.T.u32(U32.shln(1, e))}, E.a1(E.X.f{t17, E.X.nil{}, Sp.T.u32(1)}, E.X.nil{})), Sp.T.u32(U32.sub(U32.shln(1, e), 1))}, hb3, {==}, {==}, (Ba.u32_lit1(ds, t17, gd23), Ba.u32_shln(ds, Pm.Names.at(ns3, 1n), gd13, 1, e), Ba.u32_lit1(ds, t17, gd23), Ba.u32_sub(ds, Pm.Names.at(ns3, 0n), gd03, U32.shln(1, e), 1), Unit{})))); \{}} : @+g3: G.Good<ds, t9, t16> -> E.Cl<ds, t16, [t15], Sp.T.u32(t8)>}(gd4), Ba.u32_is_ge(ds, Pm.Names.at(ns, 3n), gd3, U32.add(base, U32{t2}), t8), {\{G.Good.mk: +ns2 => +hb2 => +hg2 => \{True: +x2 => (+gd02 = Cn.pick(G.us(t3), ns2, 0n, ds, hg2, {==}); E.cn(ds, t11, [W.A.l{Sp.T.nat(m)}, t15, t19, W.A.l{Sp.T.bool(True{})}, W.A.l{t12}, W.A.l{Sp.T.u32(x2)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.field(m, e, s, True{}, w1, x2)), G.tm(t3, Con{t11, ns2}), E.X.f{Pm.Names.at(ns2, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(s), E.X.nil{}))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.inf(m, e, s))}, hb2, {==}, {==}, (inf(ds, Pm.Names.at(ns2, 0n), gd02, m, e, s), Unit{}))); \{False: \{U32: +w12 => (+t10 = Sd.Word.resize(32n, e, w12); +t18 = Sd.Word.cat(m, e, w1, t10); (+gd12 = Cn.pick(G.us(t3), ns2, 1n, ds, hg2, {==}); +gd22 = Cn.pick(G.us(t3), ns2, 2n, ds, hg2, {==}); +gd32 = Cn.pick(G.us(t3), ns2, 3n, ds, hg2, {==}); E.cn(ds, t11, [W.A.l{Sp.T.nat(m)}, t15, t19, W.A.l{Sp.T.bool(False{})}, W.A.l{t12}, W.A.l{Sp.T.u32(U32{w12})}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.field(m, e, s, False{}, w1, U32{w12})), G.tm(t3, Con{t11, ns2}), E.X.f{Pm.Names.at(ns2, 1n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(s), E.a1(E.X.f{Pm.Names.at(ns2, 2n), E.a1(E.n(m), E.X.dead{Sp.T.nat(e), E.a1(E.w(m, w1), E.a1(E.X.f{Pm.Names.at(ns2, 3n), E.a1(E.n(32n), E.a1(E.n(e), E.a1(E.w(32n, w12), E.X.nil{}))), Sp.T.word(e, t10)}, E.X.nil{}))}), Sp.T.word(Nat.add(m, e), t18)}, E.X.nil{})))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.pack(m, e, s, t18))}, hb2, {==}, {==}, (sd_resize(ds, Pm.Names.at(ns2, 3n), gd32, 32n, e, w12), sd_cat(ds, Pm.Names.at(ns2, 2n), gd22, m, e, Sp.T.nat(e), w1, t10), pack(ds, Pm.Names.at(ns2, 1n), gd12, m, e, s, t18), Unit{})))); \{}}; \{}}}; \{}} : @+g2: G.Good<ds, t3, t11> -> @+over2: Bool -> @+x3: U32 -> E.Cl<ds, t11, [W.A.l{Sp.T.nat(m)}, t15, t19, W.A.l{Sp.T.bool(over2)}, W.A.l{t12}, W.A.l{Sp.T.u32(x3)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.field(m, e, s, over2, w1, x3))>}(gd2, U32.is_ge(U32.add(base, U32{t2}), t8), U32.add(base, U32{t2})), Unit{}))

def round_up(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.round_up{}}, n>, +m: Nat, +e: Nat, +s: Bool, +t: Word(3n+m), +base: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(3n+m, t)}, W.A.l{Sp.T.u32(base)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.up(m, e, s, t, base))>:
  match g t:
    case G.Good.mk{+ns, +hb, +hg} WCon{+b1, WCon{+b3, WCon{+b5, +w6}}}:
      +t30 = Te.shift.u32(base)
      +t29 = Ref.base_nat_add()
      +t25: Bk.Term = Bk.Term.Ref{Pm.Name.word()}
      +t24 = Sp.T.u32(base)
      -t23 = {Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.base_nat_add(), El.Term.subst(shift.nat(m), [bool.is_up(s, b1, b3, b5)], 0n)}, Sp.T.nat(2n)}}}, bool.is_up(s, b1, b3, b5)} : Bk.Term}
      -t21 = subst.is_up(m, s, b1, b3, b5)
      +t20: E.X = E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(m), E.a1(E.n(2n), E.X.nil{})), Sp.T.nat(Nat.add(m, 2n))}
      +t18: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, t25, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t29, Sp.T.nat(m)}, Sp.T.nat(2n)}}
      +t12 = G.us(Pm.Prim.flt{Pm.Flt.round_up{}})
      -t11: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), t21}, subst.is_up(e, s, b1, b3, b5)}
      -t10: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at3(ns), t21}, Sp.T.nat(2n)}
      +t9 = Fl.Float.Dir.is_up(Fl.Float.Dir.nearest{}, s, b1, b3, b5)
      +t8 = bool.is_up(s, b1, b3, b5)
      -t27: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, t11, El.Term.subst(shift.bool(s), [t8], 0n)}
      -t6: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), t21}, Sp.T.nat(2n)}}
      +t5 = Sd.Word.resize(1n+m, Nat.add(m, 2n), WCon{b5, w6})
      +t31 = E.a1(E.w(Nat.add(m, 2n), t5), E.X.nil{})
      +t1 = Sp.T.word(Nat.add(m, 2n), t5)
      -t17: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, App.pair(ns), El.Term.subst(shift.bool(s), [t1], 0n)}
      -t26: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, t17, El.Term.subst(shift.bool(b1), [t1], 0n)}
      -t16: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, t10, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t23, Bk.Term.App{Bk.Quan.Q1{}, t6, t1}}, t1}}
      +t15 = El.Term.shift(t1, 1n, 0n)
      -t14 = El.Term.subst(Te.shift.nat(m), [t1], 1n)
      -t19: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), t14}, El.Term.subst(Te.shift.nat(e), [t1], 1n)}
      -t7 = El.Term.inst(Let.Q1(ns, s, b1, b3, b5, m, e, base), t1)
      -t4: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, t26, El.Term.subst(shift.bool(b3), [t1], 0n)}
      -t13: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, t4, El.Term.subst(shift.bool(b5), [t1], 0n)}
      -t3: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at3(ns), t14}, Sp.T.nat(2n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at(ns), Bk.Term.App{Bk.Quan.Q1{}, t25, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t29, t14}, Sp.T.nat(2n)}}}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), t14}, Sp.T.nat(2n)}}, t15}}, t15}}
      +t2: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, App.Q22(ns, m, e), shift.bool(s)}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at3(ns), shift.nat(m)}, Sp.T.nat(2n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.base_nat_add(), shift.nat(m)}, Sp.T.nat(2n)}}}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), shift.nat(m)}, Sp.T.nat(2n)}}, t15}}, t15}}}, t30}
      -t22 = El.Term.inst(t2, t8)
      +gd0 = Cn.pick(t12, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t12, ns, 1n, ds, hg, {==})
      +t28 = Ba.nat_add(ds, Pm.Names.at(ns, 1n), gd1, m, 2n)
      +gd2 = Cn.pick(t12, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t12, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t12, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t12, ns, 5n, ds, hg, {==})
      +gd6 = Cn.pick(t12, ns, 6n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(3n+m, t)}, W.A.l{t24}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.up(m, e, s, t, base)), G.tm(Pm.Prim.flt{Pm.Flt.round_up{}}, Con{n, ns}), E.X.let{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.c1{Pm.Name.succ(), E.n(m)}, E.a1(t20, E.a1(E.X.c2{Pg.Program.name.wcon(), E.b(b5), E.w(m, w6)}, E.X.nil{}))), t1}, Let.Q1(ns, s, b1, b3, b5, m, e, base), E.X.let{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 2n), E.a1(E.X.tup{E.k(Pm.Name.fl_dir_nearest()), E.k(Pg.Program.name.unit())}, E.a1(E.b(s), E.a2(E.b(b1), E.a2(E.b(b3), E.a1(E.b(b5), E.X.nil{}))))), t8}, t2, E.X.f{Pm.Names.at(ns, 3n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(s), E.a1(E.X.f{Pm.Names.at(ns, 4n), E.a2(E.n(m), E.a2(E.n(2n), E.a2(E.X.f{Pm.Names.at(ns, 5n), E.X.dead{t18, E.a1(E.b(t9), E.a1(E.X.f{Pm.Names.at(ns, 6n), E.a1(t20, t31), Sp.T.word(Nat.add(m, 2n), Word.inc(Nat.add(m, 2n), t5))}, t31))}, Sp.T.word(Nat.add(m, 2n), Bool.pick(Word(Nat.add(m, 2n)), t9, Word.inc(Nat.add(m, 2n), t5), t5))}, E.X.nil{}))), En.T.words(m, 2n, Sd.Word.split(m, 2n, Bool.pick(Word(Nat.add(m, 2n)), t9, Word.inc(Nat.add(m, 2n), t5), t5)))}, E.a1(E.u(base), E.X.nil{}))))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.bits(m, e, s, Sd.Word.split(m, 2n, Bool.pick(Word(Nat.add(m, 2n)), t9, Word.inc(Nat.add(m, 2n), t5), t5)), base))}}}, hb, {==}, {==}, (t28, sd_resize(ds, Pm.Names.at(ns, 0n), gd0, 1n+m, Nat.add(m, 2n), WCon{b5, w6}), %If.down0(Sp.T.bool(s), t1, P.bool(s)) : {t7 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, App.pair(ns), _}, Sp.T.bool(b1)}, Sp.T.bool(b3)}, Sp.T.bool(b5)}, t2} : Bk.Term}; %If.down0(Sp.T.bool(b1), t1, P.bool(b1)) : {t7 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, t17, _}, Sp.T.bool(b3)}, Sp.T.bool(b5)}, t2} : Bk.Term}; %If.down0(Sp.T.bool(b3), t1, P.bool(b3)) : {t7 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, t26, _}, Sp.T.bool(b5)}, t2} : Bk.Term}; %If.down0(Sp.T.bool(b5), t1, P.bool(b5)) : {t7 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, t4, _}, t2} : Bk.Term}; %If.down(Sp.T.nat(m), t1, 1n, P.nat(m)) : {t7 == Bk.Term.Let{Bk.Quan.Q2{}, t13, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), _}, shift.nat(e)}, shift.bool(s)}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at3(ns), _}, Sp.T.nat(2n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at(ns), Bk.Term.App{Bk.Quan.Q1{}, t25, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t29, _}, Sp.T.nat(2n)}}}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}, Sp.T.nat(2n)}}, t15}}, t15}}}, t30}} : Bk.Term}; %If.down(Sp.T.nat(e), t1, 1n, P.nat(e)) : {t7 == Bk.Term.Let{Bk.Quan.Q2{}, t13, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), t14}, _}, shift.bool(s)}, t3}, t30}} : Bk.Term}; %If.down(Sp.T.bool(s), t1, 1n, P.bool(s)) : {t7 == Bk.Term.Let{Bk.Quan.Q2{}, t13, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t19, _}, t3}, t30}} : Bk.Term}; %If.down(t24, t1, 1n, P.u32(base)) : {t7 == Bk.Term.Let{Bk.Quan.Q2{}, t13, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t19, El.Term.subst(shift.bool2(s), [t1], 1n)}, t3}, _}} : Bk.Term}; {==}, dir_is_up(ds, Pm.Names.at(ns, 2n), gd2, Fl.Float.Dir.nearest{}, s, b1, b3, b5), %If.down0(Sp.T.nat(m), t8, P.nat(m)) : {t22 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), _}, Sp.T.nat(e)}, Sp.T.bool(s)}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at3(ns), _}, Sp.T.nat(2n)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at(ns), Bk.Term.App{Bk.Quan.Q1{}, t25, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t29, _}, Sp.T.nat(2n)}}}, t8}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}, Sp.T.nat(2n)}}, t1}}, t1}}}, t24} : Bk.Term}; %If.down0(Sp.T.nat(e), t8, P.nat(e)) : {t22 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), t21}, _}, Sp.T.bool(s)}, t16}, t24} : Bk.Term}; %If.down0(Sp.T.bool(s), t8, P.bool(s)) : {t22 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t11, _}, t16}, t24} : Bk.Term}; %If.down0(t1, t8, P.word(Nat.add(m, 2n), t5)) : {t22 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t27, Bk.Term.App{Bk.Quan.Q2{}, t10, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t23, Bk.Term.App{Bk.Quan.Q1{}, t6, _}}, _}}}, t24} : Bk.Term}; %If.down0(t24, t8, P.u32(base)) : {t22 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t27, Bk.Term.App{Bk.Quan.Q2{}, t10, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t23, Bk.Term.App{Bk.Quan.Q1{}, t6, El.Term.subst(t15, [t8], 0n)}}, El.Term.subst(t15, [t8], 0n)}}}, _} : Bk.Term}; {==}, t28, Ba.word_inc(ds, Pm.Names.at(ns, 6n), gd6, Nat.add(m, 2n), t5), Ba.pick_word(ds, Pm.Names.at(ns, 5n), gd5, t18, Nat.add(m, 2n), t9, Word.inc(Nat.add(m, 2n), t5), t5), sd_split(ds, Pm.Names.at(ns, 4n), gd4, m, 2n, Bool.pick(Word(Nat.add(m, 2n)), t9, Word.inc(Nat.add(m, 2n), t5), t5)), round_bits(ds, Pm.Names.at(ns, 3n), gd3, m, e, s, Sd.Word.split(m, 2n, Bool.pick(Word(Nat.add(m, 2n)), t9, Word.inc(Nat.add(m, 2n), t5), t5)), base), Unit{}))

def jam(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.jam{}}, n>, +n0: Nat, +w: Word(n0), +inexact: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(n0, w)}, W.A.l{Sp.T.bool(inexact)}], Sp.T.word(n0, Fl.Float.jam(n0, w, inexact))>:
  match g n0 w:
    case G.Good.mk{+ns, +hb, _} 0n WNil{}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.word(0n, w)}, W.A.l{Sp.T.bool(inexact)}], Sp.T.word(0n, Fl.Float.jam(0n, w, inexact)), G.tm(Pm.Prim.flt{Pm.Flt.jam{}}, Con{n, ns}), tup.wnil(), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} 1n++p1 WCon{+b2, +w3}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.jam{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.word(1n+p1, w)}, W.A.l{Sp.T.bool(inexact)}], Sp.T.word(1n+p1, Fl.Float.jam(1n+p1, w, inexact)), G.tm(Pm.Prim.flt{Pm.Flt.jam{}}, Con{n, ns}), E.X.c2{Pg.Program.name.wcon(), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.b(b2), E.a1(E.b(inexact), E.X.nil{})), Sp.T.bool(Bool.or(b2, inexact))}, E.w(p1, w3)}, hb, {==}, {==}, (Ba.bool_or(ds, Pm.Names.at(ns, 0n), gd0, b2, inexact), Unit{}))

def shr_jam_step(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.shr_jam_step{}}, n>, +n0: Nat, +w: Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.word(n0, Fl.Float.shr_jam.step(n0, w))>:
  match g n0 w:
    case G.Good.mk{+ns, +hb, _} 0n WNil{}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.word(0n, w)}], Sp.T.word(0n, Fl.Float.shr_jam.step(0n, w)), G.tm(Pm.Prim.flt{Pm.Flt.shr_jam_step{}}, Con{n, ns}), tup.wnil(), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} 1n++p1 WCon{+b2, +w3}:
      +t1: Pm.Prim = Pm.Prim.flt{Pm.Flt.shr_jam_step{}}
      +gd0 = Cn.pick(G.us(t1), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t1), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.word(1n+p1, w)}], Sp.T.word(1n+p1, Fl.Float.shr_jam.step(1n+p1, w)), G.tm(t1, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.c1{Pm.Name.succ(), E.n(p1)}, E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(p1), E.a1(E.w(p1, w3), E.X.nil{})), Sp.T.word(1n+p1, Word.shr.pad(p1, w3))}, E.a1(E.b(b2), E.X.nil{}))), Sp.T.word(1n+p1, Fl.Float.jam(1n+p1, Word.shr.pad(p1, w3), b2))}, hb, {==}, {==}, (Wd.shr_pad(ds, Pm.Names.at(ns, 1n), G.i0(ds, Pm.Names.at(ns, 1n), Pm.Prim.word_shr_pad{}, gd1, {==}), p1, w3), jam(ds, Pm.Names.at(ns, 0n), gd0, 1n+p1, Word.shr.pad(p1, w3), b2), Unit{}))

def shr_jam(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.shr_jam{}}, n>, +k: Nat, +n0: Nat, +w: Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(k)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.word(n0, Fl.Float.shr_jam(k, n0, w))>:
  match g k:
    case G.Good.mk{+ns, +hb, _} 0n:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.word(n0, Fl.Float.shr_jam(0n, n0, w)), G.tm(Pm.Prim.flt{Pm.Flt.shr_jam{}}, Con{n, ns}), E.w(n0, w), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} 1n++p1:
      +t1 = Fl.Float.shr_jam.step(n0, w)
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.shr_jam{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.word(n0, Fl.Float.shr_jam(1n+p1, n0, w)), G.tm(Pm.Prim.flt{Pm.Flt.shr_jam{}}, Con{n, ns}), E.X.f{n, E.a1(E.n(p1), E.a2(E.n(n0), E.a1(E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(n0), E.a1(E.w(n0, w), E.X.nil{})), Sp.T.word(n0, t1)}, E.X.nil{}))), Sp.T.word(n0, Fl.Float.shr_jam(p1, n0, t1))}, hb, {==}, {==}, (shr_jam_step(ds, Pm.Names.at(ns, 0n), gd0, n0, w), shr_jam(ds, n, g, p1, n0, t1), Unit{}))

def lit_3(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.lit_3{}}, n>) -> E.Cl<ds, n, [], Sp.T.u32(3)>:
  match g:
    case G.Good.mk{+ns, +hb, _}:
      +t1 = Pg.Program.name.wcon()
      E.cn(ds, n, [], Sp.T.u32(3), G.tm(Pm.Prim.flt{Pm.Flt.lit_3{}}, Con{n, ns}), E.X.c1{Pm.Name.u32(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.true(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), E.X.c2{t1, tup.k(), c2.wcon()}}}}}}}}}}}}}}}}}}, hb, {==}, {==}, Unit{})

def round_final(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Te.flt.round_final(), n>, +m: Nat, +e: Nat, +s: Bool, +g0: Word(3n+m), +q: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(3n+m, g0)}, W.A.l{Sp.T.u32(q)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.final(m, e, s, g0, q))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      -t37 = shift.word2(m, g0)
      +t36 = Let.Q2(ns, q, m, e, s, g0)
      +t34 = App.nat(ns, m, e, s, q, g0)
      -t33 = App.shift(ns, q, m)
      +t32 = Pm.Names.at(ns, 9n)
      +t29 = min.of22(q, m, e)
      +t26: E.X = E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(m), E.X.nil{}), Sp.T.u32(U32.from_nat(m))}
      -t25 = App.u32(ns, q, m, e)
      +t24 = Pm.Names.at(ns, 0n)
      -t23 = App.at6(ns, q, m, e)
      +t21 = Fl.Float.emin(e)
      +t20 = max.emin(q, m, e)
      +t19 = Fl.Float.shr_jam(U32.to_nat(t29), 1n+1n+1n+m, g0)
      +t17 = Sp.T.word(3n+m, g0)
      -t28: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, App.at8(ns, q, m), El.Term.shift(t17, 2n, 0n)}
      +t16 = u32.of2(q, m, e)
      -t14: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), shift.u32(e)}
      -t13: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, App.Q25(ns, m, q, e), El.Term.subst(shift.bool(s), [t16], 0n)}
      -t11: Bk.Term = Bk.Term.Lab{Pm.Name.succ()}
      +t7 = G.us(Te.flt.round_final())
      -t6 = El.Term.inst(t34, t16)
      +t2 = Sp.T.u32(t21)
      -t12: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, t23, t2}
      -t10 = El.Term.inst(t36, t2)
      -t8: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), subst.u32(m, e)}, El.Term.subst(Te.shift.nat(e), [t2], 1n)}
      -t31: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, t8, El.Term.subst(shift.bool2(s), [t2], 1n)}
      +t1 = Sp.T.u32(add.of2(q, m))
      -t27: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, t23, t1}}
      -t22: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), El.Term.shift(t1, 1n, 0n)}}
      -t18: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), El.Term.subst(shift.nat2(m), [t1], 2n)}
      -t30: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, t18, El.Term.subst(shift.nat2(e), [t1], 2n)}
      -t15 = El.Term.inst(Let.at5(ns, e, m, s, g0), t1)
      -t9: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), El.Term.subst(shift.nat(e), [t1], 0n)}
      -t5: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, t27, App.at10(ns, m, q, e)}}}, pair.pair(m, q, e)}, t17}
      -t4: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, t22, App.Q110(ns, m, e)}}}, pair.succ(m, e)}, t37}
      -t3: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, t23, El.Term.subst(El.Term.shift(t1, 1n, 0n), [t16], 0n)}}, App.at10(ns, m, q, e)}}}, pair.pair(m, q, e)}
      +gd0 = Cn.pick(t7, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t7, ns, 1n, ds, hg, {==})
      +t35 = Ba.u32_from_nat(ds, Pm.Names.at(ns, 1n), gd1, m)
      +gd2 = Cn.pick(t7, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t7, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t7, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t7, ns, 5n, ds, hg, {==})
      +gd6 = Cn.pick(t7, ns, 6n, ds, hg, {==})
      +gd7 = Cn.pick(t7, ns, 7n, ds, hg, {==})
      +gd8 = Cn.pick(t7, ns, 8n, ds, hg, {==})
      +gd9 = Cn.pick(t7, ns, 9n, ds, hg, {==})
      +gd10 = Cn.pick(t7, ns, 10n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(s)}, W.A.l{t17}, W.A.l{Sp.T.u32(q)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.final(m, e, s, g0, q)), G.tm(Te.flt.round_final(), Con{n, ns}), E.X.let{Bk.Quan.Q2{}, E.X.f{t24, E.a1(E.X.f{t24, E.a1(E.u(q), E.a1(t26, E.X.nil{})), Sp.T.u32(U32.add(q, U32.from_nat(m)))}, E.a1(E.X.f{Pm.Names.at(ns, 2n), E.X.nil{}, Sp.T.u32(2)}, E.X.nil{})), t1}, Let.at5(ns, e, m, s, g0), E.X.let{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 3n), E.a1(E.n(e), E.X.nil{}), t2}, t36, E.X.let{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 4n), E.a1(E.u(add.of2(q, m)), E.a1(E.u(t21), E.X.nil{})), t16}, t34, E.X.f{Pm.Names.at(ns, 5n), E.a2(E.n(m), E.a2(E.n(e), E.a2(E.b(s), E.a1(E.X.f{Pm.Names.at(ns, 6n), E.a1(E.X.f{Pm.Names.at(ns, 7n), E.a1(E.X.f{Pm.Names.at(ns, 8n), E.a1(E.X.f{t32, E.a1(E.u(t20), E.a1(E.u(add.of2(q, m)), E.X.nil{})), Sp.T.u32(U32.sub(t20, add.of2(q, m)))}, E.a1(E.X.f{t24, E.a1(t26, E.a1(E.X.f{Pm.Names.at(ns, 10n), E.X.nil{}, Sp.T.u32(3)}, E.X.nil{})), Sp.T.u32(U32.add(U32.from_nat(m), 3))}, E.X.nil{})), Sp.T.u32(t29)}, E.X.nil{}), Sp.T.nat(U32.to_nat(t29))}, E.a2(E.X.c1{Pm.Name.succ(), E.X.c1{Pm.Name.succ(), E.X.c1{Pm.Name.succ(), E.n(m)}}}, E.a1(E.w(3n+m, g0), E.X.nil{}))), Sp.T.word(1n+1n+1n+m, t19)}, E.a1(E.X.f{t32, E.a1(E.u(t20), E.a1(E.u(t21), E.X.nil{})), Sp.T.u32(U32.sub(t20, t21))}, E.X.nil{}))))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.up(m, e, s, t19, U32.sub(t20, t21)))}}}}, hb, {==}, {==}, (t35, Ba.u32_add(ds, t24, gd0, q, U32.from_nat(m)), lit_2(ds, Pm.Names.at(ns, 2n), gd2), Ba.u32_add(ds, t24, gd0, U32.add(q, U32.from_nat(m)), 2), %If.down0(Sp.T.nat(e), t1, P.nat(e)) : {t15 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), _}, t36} : Bk.Term}; %If.down(Sp.T.nat(m), t1, 2n, P.nat(m)) : {t15 == Bk.Term.Let{Bk.Quan.Q2{}, t9, Bk.Term.Let{Bk.Quan.Q2{}, t33, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), _}, Te.shift.nat(e)}, shift.bool2(s)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), El.Term.shift(t1, 2n, 0n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}}, Ref.at10(ns)}}}}, E.pair(t11, E.pair(E.pair(t11, E.pair(E.pair(t11, E.pair(_, Te.Lab.unit())), Te.Lab.unit())), Te.Lab.unit()))}, El.Term.shift(t17, 2n, 0n)}}, App.Q12(ns)}}} : Bk.Term}; %If.down(Sp.T.nat(e), t1, 2n, P.nat(e)) : {t15 == Bk.Term.Let{Bk.Quan.Q2{}, t9, Bk.Term.Let{Bk.Quan.Q2{}, t33, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, t18, _}, shift.bool2(s)}, t28}, App.Q12(ns)}}} : Bk.Term}; %If.down(Sp.T.bool(s), t1, 2n, P.bool(s)) : {t15 == Bk.Term.Let{Bk.Quan.Q2{}, t9, Bk.Term.Let{Bk.Quan.Q2{}, t33, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, t30, _}, t28}, App.Q12(ns)}}} : Bk.Term}; %If.down(t17, t1, 2n, P.word(3n+m, g0)) : {t15 == Bk.Term.Let{Bk.Quan.Q2{}, t9, Bk.Term.Let{Bk.Quan.Q2{}, t33, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, t30, El.Term.subst(El.Term.shift(Sp.T.bool(s), 3n, 0n), [t1], 2n)}, Bk.Term.App{Bk.Quan.Q1{}, App.at8(ns, q, m), _}}, App.Q12(ns)}}} : Bk.Term}; {==}, emin(ds, Pm.Names.at(ns, 3n), gd3, e), %If.down0(t1, t2, P.u32(add.of2(q, m))) : {t10 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), _}, t2}, t34} : Bk.Term}; %If.down(Sp.T.nat(m), t2, 1n, P.nat(m)) : {t10 == Bk.Term.Let{Bk.Quan.Q2{}, t25, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), _}, shift.nat(e)}, shift.bool(s)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, t22, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}}, Ref.at10(ns)}}}}, E.pair(t11, E.pair(E.pair(t11, E.pair(E.pair(t11, E.pair(_, Te.Lab.unit())), Te.Lab.unit())), Te.Lab.unit()))}, t37}}, t14}} : Bk.Term}; %If.down(Sp.T.nat(e), t2, 1n, P.nat(e)) : {t10 == Bk.Term.Let{Bk.Quan.Q2{}, t25, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), subst.u32(m, e)}, _}, shift.bool(s)}, t4}, t14}} : Bk.Term}; %If.down(Sp.T.bool(s), t2, 1n, P.bool(s)) : {t10 == Bk.Term.Let{Bk.Quan.Q2{}, t25, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, t8, _}, t4}, t14}} : Bk.Term}; %If.down(t1, t2, 1n, P.u32(add.of2(q, m))) : {t10 == Bk.Term.Let{Bk.Quan.Q2{}, t25, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t31, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), _}}, App.Q110(ns, m, e)}}}, pair.succ(m, e)}, t37}}, t14}} : Bk.Term}; %If.down(t17, t2, 1n, P.word(3n+m, g0)) : {t10 == Bk.Term.Let{Bk.Quan.Q2{}, t25, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t31, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, App.at(ns), El.Term.subst(El.Term.shift(t1, 2n, 0n), [t2], 1n)}}, App.Q110(ns, m, e)}}}, pair.succ(m, e)}, _}}, t14}} : Bk.Term}; {==}, U.max(ds, Pm.Names.at(ns, 4n), G.i2(ds, Pm.Names.at(ns, 4n), Pm.Prim.u32_max{}, Pm.Prim.bool_pick{}, Pm.Prim.u32_is_lt{}, gd4, {==}), add.of2(q, m), t21), %If.down0(Sp.T.nat(m), t16, P.nat(m)) : {t6 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), _}, Sp.T.nat(e)}, Sp.T.bool(s)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, t27, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}}, Ref.at10(ns)}}}}, E.pair(t11, E.pair(E.pair(t11, E.pair(E.pair(t11, E.pair(_, Te.Lab.unit())), Te.Lab.unit())), Te.Lab.unit()))}, t17}}, t12} : Bk.Term}; %If.down0(Sp.T.nat(e), t16, P.nat(e)) : {t6 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at(ns), El.Term.subst(shift.nat(m), [t16], 0n)}, _}, Sp.T.bool(s)}, t5}, t12} : Bk.Term}; %If.down0(Sp.T.bool(s), t16, P.bool(s)) : {t6 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, App.Q25(ns, m, q, e), _}, t5}, t12} : Bk.Term}; %If.down0(t1, t16, P.u32(add.of2(q, m))) : {t6 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t13, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), Bk.Term.App{Bk.Quan.Q1{}, t23, _}}, App.at10(ns, m, q, e)}}}, pair.pair(m, q, e)}, t17}}, t12} : Bk.Term}; %If.down0(t17, t16, P.word(3n+m, g0)) : {t6 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t13, Bk.Term.App{Bk.Quan.Q1{}, t3, _}}, t12} : Bk.Term}; %If.down0(t2, t16, P.u32(t21)) : {t6 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t13, Bk.Term.App{Bk.Quan.Q1{}, t3, El.Term.subst(t37, [t16], 0n)}}, Bk.Term.App{Bk.Quan.Q1{}, t23, _}} : Bk.Term}; {==}, Ba.u32_sub(ds, t32, gd9, t20, add.of2(q, m)), t35, lit_3(ds, Pm.Names.at(ns, 10n), gd10), Ba.u32_add(ds, t24, gd0, U32.from_nat(m), 3), Ba.u32_min(ds, Pm.Names.at(ns, 8n), gd8, U32.sub(t20, add.of2(q, m)), U32.add(U32.from_nat(m), 3)), Ba.u32_to_nat(ds, Pm.Names.at(ns, 7n), gd7, t29), shr_jam(ds, Pm.Names.at(ns, 6n), gd6, U32.to_nat(t29), 1n+1n+1n+m, g0), Ba.u32_sub(ds, t32, gd9, t20, t21), round_up(ds, Pm.Names.at(ns, 5n), gd5, m, e, s, t19, U32.sub(t20, t21)), Unit{}))

def round_wide(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.round_wide{}}, n>, +m: Nat, +e: Nat, +w: Nat, +x: Fl.Float.Real<Nat.add(w, Nat.add(m, 3n))>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.real(Nat.add(w, Nat.add(m, 3n)), x)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.wide(m, e, w, x))>:
  match g x:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Real{+b1, +w2, +q3}:
      +t5 = Pm.Names.at(ns, 2n)
      +t4 = Fl.Float.shr_jam(w, Nat.add(w, Nat.add(m, 3n)), w2)
      +t3: E.X = E.X.f{t5, E.a1(E.n(w), E.a1(E.X.f{t5, E.a1(E.n(m), E.a1(E.n(3n), E.X.nil{})), Sp.T.nat(Nat.add(m, 3n))}, E.X.nil{})), nat.of2(w, m)}
      +t2 = G.us(Pm.Prim.flt{Pm.Flt.round_wide{}})
      +t1 = Sd.Word.resize(Nat.add(w, Nat.add(m, 3n)), 1n+1n+1n+m, t4)
      +gd0 = Cn.pick(t2, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t2, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t2, ns, 2n, ds, hg, {==})
      +t6 = Ba.nat_add(ds, t5, gd2, w, Nat.add(m, 3n))
      +gd3 = Cn.pick(t2, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t2, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t2, ns, 5n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.real(Nat.add(w, Nat.add(m, 3n)), x)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.wide(m, e, w, x)), G.tm(Pm.Prim.flt{Pm.Flt.round_wide{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(b1), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(t3, E.a1(E.X.c1{Pm.Name.succ(), E.X.c1{Pm.Name.succ(), E.X.c1{Pm.Name.succ(), E.n(m)}}}, E.a1(E.X.f{Pm.Names.at(ns, 3n), E.a1(E.n(w), E.a2(t3, E.a1(E.w(Nat.add(w, Nat.add(m, 3n)), w2), E.X.nil{}))), Sp.T.word(Nat.add(w, Nat.add(m, 3n)), t4)}, E.X.nil{}))), Sp.T.word(1n+1n+1n+m, t1)}, E.a1(E.X.f{Pm.Names.at(ns, 4n), E.a1(E.u(q3), E.a1(E.X.f{Pm.Names.at(ns, 5n), E.a1(E.n(w), E.X.nil{}), Sp.T.u32(U32.from_nat(w))}, E.X.nil{})), Sp.T.u32(U32.add(q3, U32.from_nat(w)))}, E.X.nil{}))))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.final(m, e, b1, t1, U32.add(q3, U32.from_nat(w))))}, hb, {==}, {==}, (Ba.nat_add(ds, t5, gd2, m, 3n), t6, Ba.nat_add(ds, t5, gd2, m, 3n), t6, shr_jam(ds, Pm.Names.at(ns, 3n), gd3, w, Nat.add(w, Nat.add(m, 3n)), w2), sd_resize(ds, Pm.Names.at(ns, 1n), gd1, Nat.add(w, Nat.add(m, 3n)), 1n+1n+1n+m, t4), Ba.u32_from_nat(ds, Pm.Names.at(ns, 5n), gd5, w), Ba.u32_add(ds, Pm.Names.at(ns, 4n), gd4, q3, U32.from_nat(w)), round_final(ds, Pm.Names.at(ns, 0n), gd0, m, e, b1, t1, U32.add(q3, U32.from_nat(w))), Unit{}))

def sd_msb_go(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_msb_go{}}, n>, +p: Nat, +b: Bool, +t: Word(p)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(p)}, W.A.l{Sp.T.bool(b)}, W.A.l{Sp.T.word(p, t)}], Sp.T.bool(Sd.Word.msb.go(p, b, t))>:
  match g p t:
    case G.Good.mk{+ns, +hb, _} 0n WNil{}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.bool(b)}, W.A.l{Sp.T.word(0n, t)}], Sp.T.bool(Sd.Word.msb.go(0n, b, t)), G.tm(Pm.Prim.flt{Pm.Flt.sd_msb_go{}}, Con{n, ns}), E.b(b), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} 1n++p1 WCon{+b2, +w3}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.bool(b)}, W.A.l{Sp.T.word(1n+p1, t)}], Sp.T.bool(Sd.Word.msb.go(1n+p1, b, t)), G.tm(Pm.Prim.flt{Pm.Flt.sd_msb_go{}}, Con{n, ns}), E.X.f{n, E.a1(E.n(p1), E.a1(E.b(b2), E.a1(E.w(p1, w3), E.X.nil{}))), Sp.T.bool(Sd.Word.msb.go(p1, b2, w3))}, hb, {==}, {==}, (sd_msb_go(ds, n, g, p1, b2, w3), Unit{}))

def sd_msb(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_msb{}}, n>, +n0: Nat, +w: Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.bool(Sd.Word.msb(n0, w))>:
  match g n0 w:
    case G.Good.mk{+ns, +hb, _} 0n WNil{}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.word(0n, w)}], Sp.T.bool(Sd.Word.msb(0n, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_msb{}}, Con{n, ns}), tup.k(), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} 1n++p1 WCon{+b2, +w3}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sd_msb{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.word(1n+p1, w)}], Sp.T.bool(Sd.Word.msb(1n+p1, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_msb{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.n(p1), E.a1(E.b(b2), E.a1(E.w(p1, w3), E.X.nil{}))), Sp.T.bool(Sd.Word.msb.go(p1, b2, w3))}, hb, {==}, {==}, (sd_msb_go(ds, Pm.Names.at(ns, 0n), gd0, p1, b2, w3), Unit{}))

def normalize(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.normalize{}}, n>, +k: Nat, +n0: Nat, +s: Bool, +g0: Word(n0), +q: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(k)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(n0, g0)}, W.A.l{Sp.T.u32(q)}], En.T.real(n0, Fl.Float.normalize(k, n0, s, g0, q))>:
  match g k:
    case G.Good.mk{+ns, +hb, _} 0n:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(n0, g0)}, W.A.l{Sp.T.u32(q)}], En.T.real(n0, Fl.Float.normalize(0n, n0, s, g0, q)), G.tm(Pm.Prim.flt{Pm.Flt.normalize{}}, Con{n, ns}), E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(s), E.X.tup{E.w(n0, g0), E.X.tup{E.u(q), E.k(Pg.Program.name.unit())}}}}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} 1n++p1:
      -t13: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{n}, subst.nat(p1)}
      +t11 = {Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{n}, shift.nat(p1)}, shift.nat(n0)}, shift.bool(s)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), shift.nat(n0)}, shift.word(n0, g0)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), Te.shift.u32(q)}, Ref.at3(ns)}} : Bk.Term}
      -t9: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), subst.nat(n0)}
      +t8 = Sp.T.word(n0, g0)
      +t7 = Fl.Float.normalize(p1, n0, s, Word.shl(n0, g0), U32.sub(q, 1))
      +t6 = G.us(Pm.Prim.flt{Pm.Flt.normalize{}})
      +t5: E.X = E.X.tup{E.X.v{Bk.Term.Lab{Pm.Name.fl_real()}}, E.X.tup{E.X.v{Sp.T.bool(s)}, E.X.tup{E.X.v{t8}, E.X.tup{E.X.v{Sp.T.u32(q)}, E.X.v{Te.Lab.unit()}}}}}
      -t4: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, t13, subst.nat(n0)}
      -t10: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, t4, El.Term.subst(shift.bool(s), [If.nothing()], 0n)}
      +t3: E.X = E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(n0)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{t8}, E.X.nil{}}}
      +t12: E.X = E.X.f{Pm.Names.at(ns, 1n), t3, Sp.T.bool(Sd.Word.msb(n0, g0))}
      -t2 = El.Term.inst(t11, If.nothing())
      -t1: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), Sp.T.u32(q)}, Ref.at3(ns)}
      +gd0 = Cn.pick(t6, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t6, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t6, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t6, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t6, ns, 4n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(s)}, W.A.l{t8}, W.A.l{Sp.T.u32(q)}], En.T.real(n0, Fl.Float.normalize(1n+p1, n0, s, g0, q)), G.tm(Pm.Prim.flt{Pm.Flt.normalize{}}, Con{n, ns}), E.X.run{If.normalize_if.tm(Pm.Names.at(ns, 0n), Sp.T.nat(n0), t12, t5, t11), En.T.real(n0, Fl.Float.normalize.if(n0, Sd.Word.msb(n0, g0), Fl.Float.Real{s, g0, q}, u => t7))}, hb, {==}, {==}, (If.normalize_if(ds, Pm.Names.at(ns, 0n), gd0, Sp.T.nat(n0), t12, t5, t11, E.X.f{n, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(p1)}, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(n0)}, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.bool(s)}, E.X.arg{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 2n), t3, Sp.T.word(n0, Word.shl(n0, g0))}, E.X.arg{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 3n), E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(q)}, E.X.arg{Bk.Quan.Q1{}, E.X.f{Pm.Names.at(ns, 4n), E.X.nil{}, Sp.T.u32(1)}, E.X.nil{}}}, Sp.T.u32(U32.sub(q, 1))}, E.X.nil{}}}}}}, En.T.real(n0, t7)}, n0, Sd.Word.msb(n0, g0), Fl.Float.Real{s, g0, q}, t7, ((({==}, P.nat(n0)), (({==}, P.word(n0, g0)), Unit{})), sd_msb(ds, Pm.Names.at(ns, 1n), gd1, n0, g0)), ({==}, (P.bool(s), (P.word(n0, g0), (P.u32(q), {==})))), (%If.down0(Sp.T.nat(p1), If.nothing(), P.nat(p1)) : {t2 == Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{n}, _}, Sp.T.nat(n0)}, Sp.T.bool(s)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Sp.T.nat(n0)}, t8}}, t1} : Bk.Term}; %If.down0(Sp.T.nat(n0), If.nothing(), P.nat(n0)) : {t2 == Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, t13, _}, Sp.T.bool(s)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), _}, t8}}, t1} : Bk.Term}; %If.down0(Sp.T.bool(s), If.nothing(), P.bool(s)) : {t2 == Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, t4, _}, Bk.Term.App{Bk.Quan.Q1{}, t9, t8}}, t1} : Bk.Term}; %If.down0(t8, If.nothing(), P.word(n0, g0)) : {t2 == Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, t10, Bk.Term.App{Bk.Quan.Q1{}, t9, _}}, t1} : Bk.Term}; %If.down0(Sp.T.u32(q), If.nothing(), P.u32(q)) : {t2 == Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, t10, Bk.Term.App{Bk.Quan.Q1{}, t9, El.Term.subst(shift.word(n0, g0), [If.nothing()], 0n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), _}, Ref.at3(ns)}} : Bk.Term}; {==}), ((({==}, P.nat(p1)), (({==}, P.nat(n0)), (({==}, P.bool(s)), (({==}, ((({==}, P.nat(n0)), (({==}, P.word(n0, g0)), Unit{})), Ba.word_shl(ds, Pm.Names.at(ns, 2n), gd2, n0, g0))), (({==}, ((({==}, P.u32(q)), (({==}, (Unit{}, Ba.u32_lit1(ds, Pm.Names.at(ns, 4n), gd4))), Unit{})), Ba.u32_sub(ds, Pm.Names.at(ns, 3n), gd3, q, 1))), Unit{}))))), normalize(ds, n, g, p1, n0, s, Word.shl(n0, g0), U32.sub(q, 1))), {==}, {==}, {==}), Unit{}))

def round(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.round{}}, n>, +m: Nat, +e: Nat, +w: Nat, +x: Fl.Float.Real<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.real(w, x)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round(m, e, w, x))>:
  match g x:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Real{+b1, +w2, +q3}:
      +t19 = Fl.Float.zero(m, e, b1)
      +t18 = Sd.Word.resize(w, Nat.add(w, Nat.add(m, 3n)), w2)
      +t17 = App.Q17(ns, m, e, w, b1, w2, q3)
      +t12 = Sp.T.word(w, w2)
      +t9 = normalize.resize(w, m, b1, w2, q3)
      +t16 = Fl.Float.round.wide(m, e, w, t9)
      +t8: E.X = E.X.f{Pm.Names.at(ns, 1n), E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(w)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{t12}, E.X.nil{}}}, Sp.T.bool(Sd.Word.is_zero(w, w2))}
      -t7: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), subst.nat(w)}, App.subst(ns, w, m)}
      +t6 = G.us(Pm.Prim.flt{Pm.Flt.round{}})
      -t5: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), App.subst(ns, w, m)}, App.subst(ns, w, m)}
      -t15: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, t5, El.Term.subst(shift.bool(b1), [If.nothing()], 0n)}
      +t4: E.X = E.X.f{Pm.Names.at(ns, 2n), E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(m)}, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(e)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.bool(b1)}, E.X.nil{}}}}, Sp.T.word(Fl.Float.width(m, e), t19)}
      -t3: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), Sp.T.nat(w)}
      -t13: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, t3, App.Q19(ns, m)}
      -t2: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), subst.nat(m)}, subst.nat(e)}
      -t14: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, t2, subst.nat(w)}
      -t1 = El.Term.inst(t17, If.nothing())
      +gd0 = Cn.pick(t6, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t6, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t6, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t6, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t6, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t6, ns, 5n, ds, hg, {==})
      +t11 = Ba.nat_add(ds, Pm.Names.at(ns, 5n), gd5, m, 3n)
      +t10 = Ba.nat_add(ds, Pm.Names.at(ns, 5n), gd5, w, Nat.add(m, 3n))
      +gd6 = Cn.pick(t6, ns, 6n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.real(w, x)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.round(m, e, w, x)), G.tm(Pm.Prim.flt{Pm.Flt.round{}}, Con{n, ns}), E.X.run{If.round_if.tm(Pm.Names.at(ns, 0n), Sp.T.nat(m), Sp.T.nat(e), t8, t4, t17), Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.if(m, e, Sd.Word.is_zero(w, w2), t19, u => t16))}, hb, {==}, {==}, (If.round_if(ds, Pm.Names.at(ns, 0n), gd0, Sp.T.nat(m), Sp.T.nat(e), t8, t4, t17, E.X.f{Pm.Names.at(ns, 3n), E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(m)}, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(e)}, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(w)}, E.X.arg{Bk.Quan.Q1{}, E.X.f{Pm.Names.at(ns, 4n), E.X.arg{Bk.Quan.Q1{}, f.arg(ns, w, m), E.X.arg{Bk.Quan.Q2{}, f.arg(ns, w, m), E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.bool(b1)}, E.X.arg{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 6n), E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(w)}, E.X.arg{Bk.Quan.Q1{}, f.arg(ns, w, m), E.X.arg{Bk.Quan.Q1{}, E.X.v{t12}, E.X.nil{}}}}, Sp.T.word(Nat.add(w, Nat.add(m, 3n)), t18)}, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.u32(q3)}, E.X.nil{}}}}}}, En.T.real(Nat.add(w, Nat.add(m, 3n)), t9)}, E.X.nil{}}}}}, Sp.T.word(Fl.Float.width(m, e), t16)}, m, e, Sd.Word.is_zero(w, w2), t19, t16, ((({==}, P.nat(w)), (({==}, P.word(w, w2)), Unit{})), sd_is_zero(ds, Pm.Names.at(ns, 1n), gd1, w, w2)), ((({==}, P.nat(m)), (({==}, P.nat(e)), (({==}, P.bool(b1)), Unit{}))), zero(ds, Pm.Names.at(ns, 2n), gd2, m, e, b1)), (%If.down0(Sp.T.nat(m), If.nothing(), P.nat(m)) : {t1 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), _}, Sp.T.nat(e)}, Sp.T.nat(w)}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, t3, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), _}, Sp.T.nat(3n)}}}, Bk.Term.App{Bk.Quan.Q1{}, t3, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), _}, Sp.T.nat(3n)}}}, Sp.T.bool(b1)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Sp.T.nat(w)}, Bk.Term.App{Bk.Quan.Q1{}, t3, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), _}, Sp.T.nat(3n)}}}, t12}}, Sp.T.u32(q3)}} : Bk.Term}; %If.down0(Sp.T.nat(e), If.nothing(), P.nat(e)) : {t1 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at5(ns), subst.nat(m)}, _}, Sp.T.nat(w)}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), t13}, t13}, Sp.T.bool(b1)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), Sp.T.nat(w)}, t13}, t12}}, Sp.T.u32(q3)}} : Bk.Term}; %If.down0(Sp.T.nat(w), If.nothing(), P.nat(w)) : {t1 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, t2, _}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), _}, App.Q19(ns, m)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), _}, App.Q19(ns, m)}}, Sp.T.bool(b1)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at8(ns), _}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), _}, App.Q19(ns, m)}}, t12}}, Sp.T.u32(q3)}} : Bk.Term}; %If.down0(Sp.T.bool(b1), If.nothing(), P.bool(b1)) : {t1 == Bk.Term.App{Bk.Quan.Q1{}, t14, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, t5, _}, Bk.Term.App{Bk.Quan.Q1{}, t7, t12}}, Sp.T.u32(q3)}} : Bk.Term}; %If.down0(t12, If.nothing(), P.word(w, w2)) : {t1 == Bk.Term.App{Bk.Quan.Q1{}, t14, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, t15, Bk.Term.App{Bk.Quan.Q1{}, t7, _}}, Sp.T.u32(q3)}} : Bk.Term}; %If.down0(Sp.T.u32(q3), If.nothing(), P.u32(q3)) : {t1 == Bk.Term.App{Bk.Quan.Q1{}, t14, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, t15, Bk.Term.App{Bk.Quan.Q1{}, t7, El.Term.subst(shift.word(w, w2), [If.nothing()], 0n)}}, _}} : Bk.Term}; {==}), ((({==}, P.nat(m)), (({==}, P.nat(e)), (({==}, P.nat(w)), (({==}, ((({==}, ((({==}, P.nat(w)), (({==}, ((({==}, P.nat(m)), (({==}, P.nat(3n)), Unit{})), t11)), Unit{})), t10)), (({==}, ((({==}, P.nat(w)), (({==}, ((({==}, P.nat(m)), (({==}, P.nat(3n)), Unit{})), t11)), Unit{})), t10)), (({==}, P.bool(b1)), (({==}, ((({==}, P.nat(w)), (({==}, ((({==}, P.nat(w)), (({==}, ((({==}, P.nat(m)), (({==}, P.nat(3n)), Unit{})), t11)), Unit{})), t10)), (({==}, P.word(w, w2)), Unit{}))), sd_resize(ds, Pm.Names.at(ns, 6n), gd6, w, Nat.add(w, Nat.add(m, 3n)), w2))), (({==}, P.u32(q3)), Unit{}))))), normalize(ds, Pm.Names.at(ns, 4n), gd4, Nat.add(w, Nat.add(m, 3n)), Nat.add(w, Nat.add(m, 3n)), b1, t18, q3))), Unit{})))), round_wide(ds, Pm.Names.at(ns, 3n), gd3, m, e, w, t9)), {==}, {==}, {==}), Unit{}))

def class_round(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.class_round{}}, n>, +m: Nat, +e: Nat, +w: Nat, +c: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, c)}], En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, w, c))>:
  match g c:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.nan{+b1}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.class_round{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, c)}], En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, w, c)), G.tm(Pm.Prim.flt{Pm.Flt.class_round{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_out_nan(), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.b(b1), E.X.nil{}), Sp.T.bool(Bool.not(b1))}}, hb, {==}, {==}, (Ba.bool_not(ds, Pm.Names.at(ns, 0n), gd0, b1), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.inf{+b2}:
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.class_round{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, c)}], En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, w, c)), G.tm(Pm.Prim.flt{Pm.Flt.class_round{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_out_val(), E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(b2), E.X.nil{}))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.inf(m, e, b2))}}, hb, {==}, {==}, (inf(ds, Pm.Names.at(ns, 1n), gd1, m, e, b2), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.zero{+b3}:
      +gd2 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.class_round{}}), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, c)}], En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, w, c)), G.tm(Pm.Prim.flt{Pm.Flt.class_round{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_out_val(), E.X.f{Pm.Names.at(ns, 2n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(b3), E.X.nil{}))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.zero(m, e, b3))}}, hb, {==}, {==}, (zero(ds, Pm.Names.at(ns, 2n), gd2, m, e, b3), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.num{+x4}:
      +gd3 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.class_round{}}), ns, 3n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, c)}], En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, w, c)), G.tm(Pm.Prim.flt{Pm.Flt.class_round{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_out_val(), E.X.f{Pm.Names.at(ns, 3n), E.a2(E.n(m), E.a2(E.n(e), E.a2(E.n(w), E.a1(E.X.v{En.T.real(w, x4)}, E.X.nil{})))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.round(m, e, w, x4))}}, hb, {==}, {==}, (En.real(w, x4), round(ds, Pm.Names.at(ns, 3n), gd3, m, e, w, x4), Unit{}))

def real_resize(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.real_resize{}}, n>, +a: Nat, +x: Fl.Float.Real<a>, +b: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(a)}, W.A.l{En.T.real(a, x)}, W.A.l{Sp.T.nat(b)}], En.T.real(b, Fl.Float.Real.resize(a, x, b))>:
  match g x:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Real{+b1, +w2, +q3}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.real_resize{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(a)}, W.A.l{En.T.real(a, x)}, W.A.l{Sp.T.nat(b)}], En.T.real(b, Fl.Float.Real.resize(a, x, b)), G.tm(Pm.Prim.flt{Pm.Flt.real_resize{}}, Con{n, ns}), E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(b1), E.X.tup{E.X.f{Pm.Names.at(ns, 0n), E.a1(E.n(a), E.a1(E.n(b), E.a1(E.w(a, w2), E.X.nil{}))), Sp.T.word(b, Sd.Word.resize(a, b, w2))}, E.X.tup{E.u(q3), E.k(Pg.Program.name.unit())}}}}, hb, {==}, {==}, (sd_resize(ds, Pm.Names.at(ns, 0n), gd0, a, b, w2), Unit{}))

def sum_signed(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sum_signed{}}, n>, +n0: Nat, +diff: Bool, +sa: Bool, +sb: Bool, +a: Word(1n+n0), +b: Word(1n+n0), +q: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(diff)}, W.A.l{Sp.T.bool(sa)}, W.A.l{Sp.T.bool(sb)}, W.A.l{Sp.T.word(1n+n0, a)}, W.A.l{Sp.T.word(1n+n0, b)}, W.A.l{Sp.T.u32(q)}], En.T.real(1n+n0, Fl.Float.sum.signed(n0, diff, sa, sb, a, b, q))>:
  match g diff:
    case G.Good.mk{+ns, +hb, +hg} True{}:
      +t13: Pm.Prim = Pm.Prim.flt{Pm.Flt.sum_signed{}}
      +t12: E.X = E.X.c1{Pm.Name.succ(), E.n(n0)}
      -t11: W.A = W.A.l{Sp.T.u32(q)}
      -t9: W.A = W.A.l{Sp.T.nat(n0)}
      -t8: W.A = W.A.l{Sp.T.bool(sb)}
      -t7: W.A = W.A.l{Sp.T.bool(sa)}
      +t6: E.X = E.X.tup{E.u(q), E.k(Pg.Program.name.unit())}
      +t5 = E.a1(t12, E.a1(E.w(1n+n0, a), E.a1(E.w(1n+n0, b), E.X.nil{})))
      -t4: W.A = W.A.l{Sp.T.word(1n+n0, b)}
      -t3: W.A = W.A.l{Sp.T.word(1n+n0, a)}
      +t2 = Pm.Names.at(ns, 1n)
      +t1: Pm.Prim = Pm.Prim.flt{Pm.Flt.sum_diff{}}
      +gd1 = Cn.pick(G.us(t13), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t13), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [t9, W.A.l{Sp.T.bool(diff)}, t7, t8, t3, t4, t11], En.T.real(1n+n0, Fl.Float.sum.signed(n0, diff, sa, sb, a, b, q)), G.tm(t13, Con{n, ns}), E.X.f{t2, E.a2(E.n(n0), E.a1(E.X.f{Pm.Names.at(ns, 2n), t5, Sp.T.cmp(Word.cmp(1n+n0, a, b))}, E.a1(E.b(sa), E.a1(E.b(sb), E.a2(E.w(1n+n0, a), E.a2(E.w(1n+n0, b), E.a1(E.u(q), E.X.nil{}))))))), En.T.real(1n+n0, Fl.Float.sum.diff(n0, Word.cmp(1n+n0, a, b), sa, sb, a, b, q))}, hb, {==}, {==}, (Ba.word_cmp(ds, Pm.Names.at(ns, 2n), gd2, 1n+n0, a, b), {\{G.Good.mk: +ns2 => +hb2 => +hg2 => (+t15 = Cn.pick(G.us(t1), ns2, 0n, ds, hg2, {==}); (+t14 = G.tm(t1, Con{t2, ns2}); (+t10 = Pm.Names.at(ns2, 0n); \{GT: (+gd02 = t15; E.cn(ds, t2, [t9, W.A.l{Sp.T.cmp(GT{})}, t7, t8, t3, t4, t11], En.T.real(1n+n0, Fl.Float.sum.diff(n0, GT{}, sa, sb, a, b, q)), t14, E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(sa), E.X.tup{E.X.f{t10, t5, Sp.T.word(1n+n0, Word.sub(1n+n0, a, b))}, t6}}}, hb2, {==}, {==}, (Ba.word_sub(ds, t10, gd02, 1n+n0, a, b), Unit{}))); \{LT: (+gd02 = t15; E.cn(ds, t2, [t9, W.A.l{Sp.T.cmp(LT{})}, t7, t8, t3, t4, t11], En.T.real(1n+n0, Fl.Float.sum.diff(n0, LT{}, sa, sb, a, b, q)), t14, E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(sb), E.X.tup{E.X.f{t10, E.a1(t12, E.a1(E.w(1n+n0, b), E.a1(E.w(1n+n0, a), E.X.nil{}))), Sp.T.word(1n+n0, Word.sub(1n+n0, b, a))}, t6}}}, hb2, {==}, {==}, (Ba.word_sub(ds, t10, gd02, 1n+n0, b, a), Unit{}))); \{EQ: (+gd12 = Cn.pick(G.us(t1), ns2, 1n, ds, hg2, {==}); E.cn(ds, t2, [t9, W.A.l{Sp.T.cmp(EQ{})}, t7, t8, t3, t4, t11], En.T.real(1n+n0, Fl.Float.sum.diff(n0, EQ{}, sa, sb, a, b, q)), t14, E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{tup.k(), E.X.tup{E.X.f{Pm.Names.at(ns2, 1n), E.a1(t12, E.X.nil{}), Sp.T.word(1n+n0, Word.zero(1n+n0))}, t6}}}, hb2, {==}, {==}, (Ba.word_zero(ds, Pm.Names.at(ns2, 1n), gd12, 1n+n0), Unit{}))); \{}}}}))); \{}} : @+g2: G.Good<ds, t1, t2> -> @+c2: Cmp -> E.Cl<ds, t2, [t9, W.A.l{Sp.T.cmp(c2)}, t7, t8, t3, t4, t11], En.T.real(1n+n0, Fl.Float.sum.diff(n0, c2, sa, sb, a, b, q))>}(gd1, Word.cmp(1n+n0, a, b)), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} False{}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sum_signed{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(diff)}, W.A.l{Sp.T.bool(sa)}, W.A.l{Sp.T.bool(sb)}, W.A.l{Sp.T.word(1n+n0, a)}, W.A.l{Sp.T.word(1n+n0, b)}, W.A.l{Sp.T.u32(q)}], En.T.real(1n+n0, Fl.Float.sum.signed(n0, diff, sa, sb, a, b, q)), G.tm(Pm.Prim.flt{Pm.Flt.sum_signed{}}, Con{n, ns}), E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(sa), E.X.tup{E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.c1{Pm.Name.succ(), E.n(n0)}, E.a1(E.w(1n+n0, a), E.a1(E.w(1n+n0, b), E.X.nil{}))), Sp.T.word(1n+n0, Word.add(1n+n0, a, b))}, E.X.tup{E.u(q), E.k(Pg.Program.name.unit())}}}}, hb, {==}, {==}, (Su.add(ds, Pm.Names.at(ns, 0n), G.i1(ds, Pm.Names.at(ns, 0n), Pm.Prim.word_add{}, Pm.Prim.word_adc{}, gd0, {==}), 1n+n0, a, b), Unit{}))

def sum_align(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sum_align{}}, n>, +n0: Nat, +sa: Bool, +ga: Word(n0), +qa: U32, +sb: Bool, +gb: Word(n0), +qb: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(sa)}, W.A.l{Sp.T.word(n0, ga)}, W.A.l{Sp.T.u32(qa)}, W.A.l{Sp.T.bool(sb)}, W.A.l{Sp.T.word(n0, gb)}, W.A.l{Sp.T.u32(qb)}], En.T.real(1n+n0, Fl.Float.sum.align(n0, sa, ga, qa, sb, gb, qb))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t6 = Pm.Names.at(ns, 2n)
      +t5 = Sd.Word.resize(n0, 1n+n0, ga)
      +t4 = Sd.Word.resize(n0, 1n+n0, gb)
      +t3: E.X = E.X.c1{Pm.Name.succ(), E.n(n0)}
      +t2 = Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(qa, qb), U32.from_nat(1n+n0))), 1n+n0, t4)
      +t1 = G.us(Pm.Prim.flt{Pm.Flt.sum_align{}})
      +gd0 = Cn.pick(t1, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t1, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t1, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t1, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t1, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t1, ns, 5n, ds, hg, {==})
      +gd6 = Cn.pick(t1, ns, 6n, ds, hg, {==})
      +gd7 = Cn.pick(t1, ns, 7n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(sa)}, W.A.l{Sp.T.word(n0, ga)}, W.A.l{Sp.T.u32(qa)}, W.A.l{Sp.T.bool(sb)}, W.A.l{Sp.T.word(n0, gb)}, W.A.l{Sp.T.u32(qb)}], En.T.real(1n+n0, Fl.Float.sum.align(n0, sa, ga, qa, sb, gb, qb)), G.tm(Pm.Prim.flt{Pm.Flt.sum_align{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(n0), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.b(sa), E.a1(E.b(sb), E.X.nil{})), Sp.T.bool(Bool.xor(sa, sb))}, E.a2(E.b(sa), E.a1(E.b(sb), E.a2(E.X.f{t6, E.a1(E.n(n0), E.a1(t3, E.a1(E.w(n0, ga), E.X.nil{}))), Sp.T.word(1n+n0, t5)}, E.a2(E.X.f{Pm.Names.at(ns, 3n), E.a1(E.X.f{Pm.Names.at(ns, 4n), E.a1(E.X.f{Pm.Names.at(ns, 5n), E.a1(E.X.f{Pm.Names.at(ns, 6n), E.a1(E.u(qa), E.a1(E.u(qb), E.X.nil{})), Sp.T.u32(U32.sub(qa, qb))}, E.a1(E.X.f{Pm.Names.at(ns, 7n), E.a1(t3, E.X.nil{}), Sp.T.u32(U32.from_nat(1n+n0))}, E.X.nil{})), Sp.T.u32(U32.min(U32.sub(qa, qb), U32.from_nat(1n+n0)))}, E.X.nil{}), Sp.T.nat(U32.to_nat(U32.min(U32.sub(qa, qb), U32.from_nat(1n+n0))))}, E.a2(t3, E.a1(E.X.f{t6, E.a1(E.n(n0), E.a1(t3, E.a1(E.w(n0, gb), E.X.nil{}))), Sp.T.word(1n+n0, t4)}, E.X.nil{}))), Sp.T.word(1n+n0, t2)}, E.a1(E.u(qa), E.X.nil{}))))))), En.T.real(1n+n0, Fl.Float.sum.signed(n0, Bool.xor(sa, sb), sa, sb, t5, t2, qa))}, hb, {==}, {==}, (Ba.bool_xor(ds, Pm.Names.at(ns, 1n), gd1, sa, sb), sd_resize(ds, t6, gd2, n0, 1n+n0, ga), Ba.u32_sub(ds, Pm.Names.at(ns, 6n), gd6, qa, qb), Ba.u32_from_nat(ds, Pm.Names.at(ns, 7n), gd7, 1n+n0), Ba.u32_min(ds, Pm.Names.at(ns, 5n), gd5, U32.sub(qa, qb), U32.from_nat(1n+n0)), Ba.u32_to_nat(ds, Pm.Names.at(ns, 4n), gd4, U32.min(U32.sub(qa, qb), U32.from_nat(1n+n0))), sd_resize(ds, t6, gd2, n0, 1n+n0, gb), shr_jam(ds, Pm.Names.at(ns, 3n), gd3, U32.to_nat(U32.min(U32.sub(qa, qb), U32.from_nat(1n+n0))), 1n+n0, t4), sum_signed(ds, Pm.Names.at(ns, 0n), gd0, n0, Bool.xor(sa, sb), sa, sb, t5, t2, qa), Unit{}))

def sum_of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sum_of{}}, n>, +n0: Nat, +x: Fl.Float.Real<n0>, +y: Fl.Float.Real<n0>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{En.T.real(n0, x)}, W.A.l{En.T.real(n0, y)}], En.T.real(1n+n0, Fl.Float.sum.of(n0, x, y))>:
  match g x y:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Real{+b1, +w2, +q3} Fl.Float.Real{+b4, +w5, +q6}:
      +t5 = Pm.Names.at(ns, 2n)
      +t4: Pm.Prim = Pm.Prim.flt{Pm.Flt.sum_of{}}
      +t3 = Fl.Float.sum.align(n0, b4, w5, q6, b1, w2, q3)
      +t2 = Fl.Float.sum.align(n0, b1, w2, q3, b4, w5, q6)
      +t1: Bk.Term = Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{Pm.Name.fl_real()}, E.pair(Bk.Term.Lab{Pm.Name.succ()}, E.pair(Sp.T.nat(n0), Te.Lab.unit()))}
      +gd0 = Cn.pick(G.us(t4), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t4), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t4), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{En.T.real(n0, x)}, W.A.l{En.T.real(n0, y)}], En.T.real(1n+n0, Fl.Float.sum.of(n0, x, y)), G.tm(t4, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.X.dead{t1, E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.u(q3), E.a1(E.u(q6), E.X.nil{})), Sp.T.bool(U32.is_ge(q3, q6))}, E.a1(E.X.f{t5, E.a2(E.n(n0), E.a2(E.b(b1), E.a1(E.w(n0, w2), E.a2(E.u(q3), E.a2(E.b(b4), E.a1(E.w(n0, w5), E.a1(E.u(q6), E.X.nil{}))))))), En.T.real(1n+n0, t2)}, E.a1(E.X.f{t5, E.a2(E.n(n0), E.a2(E.b(b4), E.a1(E.w(n0, w5), E.a2(E.u(q6), E.a2(E.b(b1), E.a1(E.w(n0, w2), E.a1(E.u(q3), E.X.nil{}))))))), En.T.real(1n+n0, t3)}, E.X.nil{})))}, En.T.real(1n+n0, Bool.pick(Fl.Float.Real<1n+n0>, U32.is_ge(q3, q6), t2, t3))}, hb, {==}, {==}, (Ba.u32_is_ge(ds, Pm.Names.at(ns, 1n), gd1, q3, q6), sum_align(ds, t5, gd2, n0, b1, w2, q3, b4, w5, q6), sum_align(ds, t5, gd2, n0, b4, w5, q6, b1, w2, q3), Ba.pick_real(ds, Pm.Names.at(ns, 0n), gd0, t1, 1n+n0, U32.is_ge(q3, q6), t2, t3), Unit{}))

def sum(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sum{}}, n>, +n0: Nat, +x: Fl.Float.Real<n0>, +y: Fl.Float.Real<n0>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{En.T.real(n0, x)}, W.A.l{En.T.real(n0, y)}], En.T.real(1n+n0, Fl.Float.sum(n0, x, y))>:
  match g x y:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Real{+b1, +w2, +q3} Fl.Float.Real{+b4, +w5, +q6}:
      +t3 = Pm.Names.at(ns, 1n)
      +t2 = Fl.Float.normalize(n0, n0, b4, w5, q6)
      +t1 = Fl.Float.normalize(n0, n0, b1, w2, q3)
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sum{}}), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sum{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{En.T.real(n0, x)}, W.A.l{En.T.real(n0, y)}], En.T.real(1n+n0, Fl.Float.sum(n0, x, y)), G.tm(Pm.Prim.flt{Pm.Flt.sum{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(n0), E.a1(E.X.f{t3, E.a1(E.n(n0), E.a2(E.n(n0), E.a2(E.b(b1), E.a2(E.w(n0, w2), E.a2(E.u(q3), E.X.nil{}))))), En.T.real(n0, t1)}, E.a1(E.X.f{t3, E.a1(E.n(n0), E.a2(E.n(n0), E.a2(E.b(b4), E.a2(E.w(n0, w5), E.a2(E.u(q6), E.X.nil{}))))), En.T.real(n0, t2)}, E.X.nil{}))), En.T.real(1n+n0, Fl.Float.sum.of(n0, t1, t2))}, hb, {==}, {==}, (normalize(ds, t3, gd1, n0, n0, b1, w2, q3), normalize(ds, t3, gd1, n0, n0, b4, w5, q6), sum_of(ds, Pm.Names.at(ns, 0n), gd0, n0, t1, t2), Unit{}))

def add_class(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Te.flt.add_class(), n>, +w: Nat, +a: Fl.Float.Class<w>, +b: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b)>:
  match g a b:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.nan{+b1} Fl.Float.Class.nan{+b5}:
      +gd0 = Cn.pick(G.us(Te.flt.add_class()), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), E.X.c1{Pm.Name.fl_class_nan(), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.b(b1), E.a1(E.b(b5), E.X.nil{})), Sp.T.bool(Bool.and(b1, b5))}}, hb, {==}, {==}, (Ba.bool_and(ds, Pm.Names.at(ns, 0n), gd0, b1, b5), Unit{}))
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1} Fl.Float.Class.inf{+b6}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1} Fl.Float.Class.zero{+b7}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1} Fl.Float.Class.num{+x8}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.nan{+b9}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_nan(b9), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.inf{+b2} Fl.Float.Class.inf{+b10}:
      +t1: Bk.Term = Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{Pm.Name.fl_class()}, E.pair(Bk.Term.Lab{Pm.Name.succ()}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.base_nat_add(), Sp.T.nat(w)}, Sp.T.nat(3n)}, Te.Lab.unit()))}
      +gd1 = Cn.pick(G.us(Te.flt.add_class()), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(Te.flt.add_class()), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), E.X.f{Pm.Names.at(ns, 1n), E.X.dead{t1, E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a1(E.b(b2), E.a1(E.b(b10), E.X.nil{})), Sp.T.bool(Bool.xor(b2, b10))}, E.a1(E.X.c1{Pm.Name.fl_class_nan(), tup.true()}, E.a1(c1.fl_class_inf(b2), E.X.nil{})))}, En.T.class(1n+Nat.add(w, 3n), Bool.pick(Fl.Float.Class<1n+Nat.add(w, 3n)>, Bool.xor(b2, b10), Fl.Float.Class.nan{True{}}, a))}, hb, {==}, {==}, (Ba.bool_xor(ds, Pm.Names.at(ns, 2n), gd2, b2, b10), Ba.pick_class(ds, Pm.Names.at(ns, 1n), gd1, t1, 1n+Nat.add(w, 3n), Bool.xor(b2, b10), Fl.Float.Class.nan{True{}}, a), Unit{}))
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.zero{+b11}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_inf(b2), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.num{+x12}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_inf(b2), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.nan{+b13}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_nan(b13), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.inf{+b14}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_inf(b14), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.zero{+b3} Fl.Float.Class.zero{+b15}:
      +gd0 = Cn.pick(G.us(Te.flt.add_class()), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), E.X.c1{Pm.Name.fl_class_zero(), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.b(b3), E.a1(E.b(b15), E.X.nil{})), Sp.T.bool(Bool.and(b3, b15))}}, hb, {==}, {==}, (Ba.bool_and(ds, Pm.Names.at(ns, 0n), gd0, b3, b15), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.zero{+b3} Fl.Float.Class.num{+x16}:
      +gd3 = Cn.pick(G.us(Te.flt.add_class()), ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(G.us(Te.flt.add_class()), ns, 4n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), E.X.c1{Pm.Name.fl_class_num(), E.X.f{Pm.Names.at(ns, 3n), E.a1(E.n(w), E.a1(E.X.v{En.T.real(w, x16)}, E.a2(E.X.c1{Pm.Name.succ(), E.X.f{Pm.Names.at(ns, 4n), E.a1(E.n(w), E.a1(E.n(3n), E.X.nil{})), Sp.T.nat(Nat.add(w, 3n))}}, E.X.nil{}))), En.T.real(1n+Nat.add(w, 3n), Fl.Float.Real.resize(w, x16, 1n+Nat.add(w, 3n)))}}, hb, {==}, {==}, (En.real(w, x16), Ba.nat_add(ds, Pm.Names.at(ns, 4n), gd4, w, 3n), real_resize(ds, Pm.Names.at(ns, 3n), gd3, w, x16, 1n+Nat.add(w, 3n)), Unit{}))
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.num{+x4} Fl.Float.Class.nan{+b17}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_nan(b17), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.num{+x4} Fl.Float.Class.inf{+b18}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), c1.fl_class_inf(b18), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.num{+x4} Fl.Float.Class.zero{+b19}:
      +gd3 = Cn.pick(G.us(Te.flt.add_class()), ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(G.us(Te.flt.add_class()), ns, 4n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), E.X.c1{Pm.Name.fl_class_num(), E.X.f{Pm.Names.at(ns, 3n), E.a1(E.n(w), E.a1(E.X.v{En.T.real(w, x4)}, E.a2(E.X.c1{Pm.Name.succ(), E.X.f{Pm.Names.at(ns, 4n), E.a1(E.n(w), E.a1(E.n(3n), E.X.nil{})), Sp.T.nat(Nat.add(w, 3n))}}, E.X.nil{}))), En.T.real(1n+Nat.add(w, 3n), Fl.Float.Real.resize(w, x4, 1n+Nat.add(w, 3n)))}}, hb, {==}, {==}, (En.real(w, x4), Ba.nat_add(ds, Pm.Names.at(ns, 4n), gd4, w, 3n), real_resize(ds, Pm.Names.at(ns, 3n), gd3, w, x4, 1n+Nat.add(w, 3n)), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.num{+x4} Fl.Float.Class.num{+x20}:
      +t7 = G.us(Te.flt.add_class())
      +t6 = Pm.Names.at(ns, 3n)
      +t5 = Fl.Float.Real.resize(w, x4, Nat.add(w, 3n))
      +t4 = Fl.Float.Real.resize(w, x20, Nat.add(w, 3n))
      +t2: E.X = E.X.f{Pm.Names.at(ns, 4n), E.a1(E.n(w), E.a1(E.n(3n), E.X.nil{})), Sp.T.nat(Nat.add(w, 3n))}
      +gd3 = Cn.pick(t7, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t7, ns, 4n, ds, hg, {==})
      +t3 = Ba.nat_add(ds, Pm.Names.at(ns, 4n), gd4, w, 3n)
      +gd5 = Cn.pick(t7, ns, 5n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.class(w, a, b), tm.add_class(n, ns), E.X.c1{Pm.Name.fl_class_num(), E.X.f{Pm.Names.at(ns, 5n), E.a2(t2, E.a1(E.X.f{t6, E.a1(E.n(w), E.a1(E.X.v{En.T.real(w, x4)}, E.a2(t2, E.X.nil{}))), En.T.real(Nat.add(w, 3n), t5)}, E.a1(E.X.f{t6, E.a1(E.n(w), E.a1(E.X.v{En.T.real(w, x20)}, E.a2(t2, E.X.nil{}))), En.T.real(Nat.add(w, 3n), t4)}, E.X.nil{}))), En.T.real(1n+Nat.add(w, 3n), Fl.Float.sum(Nat.add(w, 3n), t5, t4))}}, hb, {==}, {==}, (t3, En.real(w, x4), t3, real_resize(ds, t6, gd3, w, x4, Nat.add(w, 3n)), En.real(w, x20), t3, real_resize(ds, t6, gd3, w, x20, Nat.add(w, 3n)), sum(ds, Pm.Names.at(ns, 5n), gd5, Nat.add(w, 3n), t5, t4), Unit{}))

def sd_push(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_push{}}, n>, +n0: Nat, +c: Bool, +w: Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.word(1n+n0, Sd.Word.push(n0, c, w))>:
  match g n0 w:
    case G.Good.mk{+ns, +hb, _} 0n +w:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.word(0n, w)}], Sp.T.word(1n+0n, Sd.Word.push(0n, c, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_push{}}, Con{n, ns}), E.X.c2{Pg.Program.name.wcon(), E.b(c), tup.wnil()}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} 1n++p1 WCon{+b2, +w3}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.word(1n+p1, w)}], Sp.T.word(1n+1n+p1, Sd.Word.push(1n+p1, c, w)), G.tm(Pm.Prim.flt{Pm.Flt.sd_push{}}, Con{n, ns}), E.X.c2{Pg.Program.name.wcon(), E.b(b2), E.X.f{n, E.a1(E.n(p1), E.a1(E.b(c), E.a1(E.w(p1, w3), E.X.nil{}))), Sp.T.word(1n+p1, Sd.Word.push(p1, c, w3))}}, hb, {==}, {==}, (sd_push(ds, n, g, p1, c, w3), Unit{}))

def sd_top(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_top{}}, n>, +n0: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}], Sp.T.word(n0, Sd.Word.top(n0))>:
  match g n0:
    case G.Good.mk{+ns, +hb, _} 0n:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}], Sp.T.word(0n, Sd.Word.top(0n)), G.tm(Pm.Prim.flt{Pm.Flt.sd_top{}}, Con{n, ns}), tup.wnil(), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} 1n++p1:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sd_top{}}), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sd_top{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}], Sp.T.word(1n+p1, Sd.Word.top(1n+p1)), G.tm(Pm.Prim.flt{Pm.Flt.sd_top{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.n(p1), E.a1(tup.true(), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(p1), E.X.nil{}), Sp.T.word(p1, Word.zero(p1))}, E.X.nil{}))), Sp.T.word(1n+p1, Sd.Word.push(p1, True{}, Word.zero(p1)))}, hb, {==}, {==}, (Ba.word_zero(ds, Pm.Names.at(ns, 1n), gd1, p1), sd_push(ds, Pm.Names.at(ns, 0n), gd0, p1, True{}, Word.zero(p1)), Unit{}))

def classify_of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Te.flt.classify_of(), n>, +m: Nat, +e: Nat, +ones: Bool, +zero: Bool, +none: Bool, +s: Bool, +f: Word(m), +x: Word(e)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(ones)}, W.A.l{Sp.T.bool(zero)}, W.A.l{Sp.T.bool(none)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(m, f)}, W.A.l{Sp.T.word(e, x)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.of(m, e, ones, zero, none, s, f, x))>:
  match g ones zero none:
    case G.Good.mk{+ns, +hb, _} True{} +zero True{}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(ones)}, W.A.l{Sp.T.bool(zero)}, W.A.l{Sp.T.bool(ones)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(m, f)}, W.A.l{Sp.T.word(e, x)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.of(m, e, ones, zero, ones, s, f, x)), G.tm(Te.flt.classify_of(), Con{n, ns}), c1.fl_class_inf(s), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} True{} +zero False{}:
      +t2 = Sd.Word.top(m)
      +t1 = Te.flt.classify_of()
      +gd0 = Cn.pick(G.us(t1), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t1), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t1), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(ones)}, W.A.l{Sp.T.bool(zero)}, W.A.l{Sp.T.bool(none)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(m, f)}, W.A.l{Sp.T.word(e, x)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.of(m, e, ones, zero, none, s, f, x)), G.tm(t1, Con{n, ns}), E.X.c1{Pm.Name.fl_class_nan(), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(m), E.a1(E.w(m, f), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a2(E.n(m), E.X.nil{}), Sp.T.word(m, t2)}, E.X.nil{}))), Sp.T.cmp(Word.cmp(m, f, t2))}, E.X.nil{}), Sp.T.bool(Cmp.is_eq(Word.cmp(m, f, t2)))}}, hb, {==}, {==}, (sd_top(ds, Pm.Names.at(ns, 2n), gd2, m), Ba.word_cmp(ds, Pm.Names.at(ns, 1n), gd1, m, f, t2), Ba.cmp_is_eq(ds, Pm.Names.at(ns, 0n), gd0, Word.cmp(m, f, t2)), Unit{}))
    case G.Good.mk{+ns, +hb, _} False{} True{} True{}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(ones)}, W.A.l{Sp.T.bool(zero)}, W.A.l{Sp.T.bool(zero)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(m, f)}, W.A.l{Sp.T.word(e, x)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.of(m, e, ones, zero, zero, s, f, x)), G.tm(Te.flt.classify_of(), Con{n, ns}), E.X.c1{Pm.Name.fl_class_zero(), E.b(s)}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} False{} True{} False{}:
      +t3 = G.us(Te.flt.classify_of())
      +gd3 = Cn.pick(t3, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t3, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t3, ns, 5n, ds, hg, {==})
      +gd6 = Cn.pick(t3, ns, 6n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(ones)}, W.A.l{Sp.T.bool(zero)}, W.A.l{Sp.T.bool(ones)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(m, f)}, W.A.l{Sp.T.word(e, x)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.of(m, e, ones, zero, ones, s, f, x)), G.tm(Te.flt.classify_of(), Con{n, ns}), E.X.c1{Pm.Name.fl_class_num(), E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(s), E.X.tup{E.X.f{Pm.Names.at(ns, 3n), E.a1(E.n(m), E.X.dead{Sp.T.nat(1n), E.a1(E.w(m, f), E.a1(E.X.c2{Pg.Program.name.wcon(), tup.k(), tup.wnil()}, E.X.nil{}))}), Sp.T.word(Nat.add(m, 1n), Sd.Word.cat(m, 1n, f, WCon{ones, WNil{}}))}, E.X.tup{E.X.f{Pm.Names.at(ns, 4n), E.a1(E.X.f{Pm.Names.at(ns, 5n), E.a1(E.n(e), E.X.nil{}), Sp.T.u32(Fl.Float.emin(e))}, E.a1(E.X.f{Pm.Names.at(ns, 6n), E.a1(E.n(m), E.X.nil{}), Sp.T.u32(U32.from_nat(m))}, E.X.nil{})), Sp.T.u32(U32.sub(Fl.Float.emin(e), U32.from_nat(m)))}, E.k(Pg.Program.name.unit())}}}}}, hb, {==}, {==}, (sd_cat(ds, Pm.Names.at(ns, 3n), gd3, m, 1n, Sp.T.nat(1n), f, WCon{ones, WNil{}}), emin(ds, Pm.Names.at(ns, 5n), gd5, e), Ba.u32_from_nat(ds, Pm.Names.at(ns, 6n), gd6, m), Ba.u32_sub(ds, Pm.Names.at(ns, 4n), gd4, Fl.Float.emin(e), U32.from_nat(m)), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} False{} False{} +none:
      +t7 = Pm.Names.at(ns, 4n)
      +t6 = Fl.Float.emin(e)
      +t5 = Sd.Word.resize(e, 32n, x)
      +t4 = G.us(Te.flt.classify_of())
      +gd3 = Cn.pick(t4, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t4, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t4, ns, 5n, ds, hg, {==})
      +gd6 = Cn.pick(t4, ns, 6n, ds, hg, {==})
      +gd7 = Cn.pick(t4, ns, 7n, ds, hg, {==})
      +gd8 = Cn.pick(t4, ns, 8n, ds, hg, {==})
      +gd9 = Cn.pick(t4, ns, 9n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Sp.T.bool(ones)}, W.A.l{Sp.T.bool(ones)}, W.A.l{Sp.T.bool(none)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(m, f)}, W.A.l{Sp.T.word(e, x)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.of(m, e, ones, ones, none, s, f, x)), G.tm(Te.flt.classify_of(), Con{n, ns}), E.X.c1{Pm.Name.fl_class_num(), E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(s), E.X.tup{E.X.f{Pm.Names.at(ns, 3n), E.a1(E.n(m), E.X.dead{Sp.T.nat(1n), E.a1(E.w(m, f), E.a1(E.X.c2{Pg.Program.name.wcon(), tup.true(), tup.wnil()}, E.X.nil{}))}), Sp.T.word(Nat.add(m, 1n), Sd.Word.cat(m, 1n, f, WCon{True{}, WNil{}}))}, E.X.tup{E.X.f{t7, E.a1(E.X.f{Pm.Names.at(ns, 7n), E.a1(E.X.f{t7, E.a1(E.X.f{Pm.Names.at(ns, 5n), E.a1(E.n(e), E.X.nil{}), Sp.T.u32(t6)}, E.a1(E.X.f{Pm.Names.at(ns, 6n), E.a1(E.n(m), E.X.nil{}), Sp.T.u32(U32.from_nat(m))}, E.X.nil{})), Sp.T.u32(U32.sub(t6, U32.from_nat(m)))}, E.a1(E.X.c1{Pm.Name.u32(), E.X.f{Pm.Names.at(ns, 8n), E.a1(E.n(e), E.a1(E.n(32n), E.a1(E.w(e, x), E.X.nil{}))), Sp.T.word(32n, t5)}}, E.X.nil{})), Sp.T.u32(U32.add(U32.sub(t6, U32.from_nat(m)), U32{t5}))}, E.a1(E.X.f{Pm.Names.at(ns, 9n), E.X.nil{}, Sp.T.u32(1)}, E.X.nil{})), Sp.T.u32(U32.sub(U32.add(U32.sub(t6, U32.from_nat(m)), U32{t5}), 1))}, E.k(Pg.Program.name.unit())}}}}}, hb, {==}, {==}, (sd_cat(ds, Pm.Names.at(ns, 3n), gd3, m, 1n, Sp.T.nat(1n), f, WCon{True{}, WNil{}}), emin(ds, Pm.Names.at(ns, 5n), gd5, e), Ba.u32_from_nat(ds, Pm.Names.at(ns, 6n), gd6, m), Ba.u32_sub(ds, t7, gd4, t6, U32.from_nat(m)), sd_resize(ds, Pm.Names.at(ns, 8n), gd8, e, 32n, x), Ba.u32_add(ds, Pm.Names.at(ns, 7n), gd7, U32.sub(t6, U32.from_nat(m)), U32{t5}), Ba.u32_lit1(ds, Pm.Names.at(ns, 9n), gd9), Ba.u32_sub(ds, t7, gd4, U32.add(U32.sub(t6, U32.from_nat(m)), U32{t5}), 1), Unit{}))

def unpack_sign(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.unpack_sign{}}, n>, +m: Nat, +e: Nat, +e_t: Bk.Term, +f: Word(m), xs: Word(e) & Word(1n)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.d{e_t}, W.A.l{Sp.T.word(m, f)}, W.A.l{En.T.words(e, 1n, xs)}], En.T.sign(Nat.add(m, e), Fl.Float.unpack.sign(m, e, f, xs))>:
  match g xs:
    case G.Good.mk{+ns, +hb, +hg} Tuple{+w1, WCon{+b3, +w4}}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.unpack_sign{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.d{e_t}, W.A.l{Sp.T.word(m, f)}, W.A.l{En.T.words(e, 1n, xs)}], En.T.sign(Nat.add(m, e), Fl.Float.unpack.sign(m, e, f, xs)), G.tm(Pm.Prim.flt{Pm.Flt.unpack_sign{}}, Con{n, ns}), E.X.c2{Pm.Name.tuple(), E.b(b3), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.n(m), E.X.dead{e_t, E.a1(E.w(m, f), E.a1(E.w(e, w1), E.X.nil{}))}), Sp.T.word(Nat.add(m, e), Sd.Word.cat(m, e, f, w1))}}, hb, {==}, {==}, (sd_cat(ds, Pm.Names.at(ns, 0n), gd0, m, e, e_t, f, w1), Unit{}))

def unpack(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.unpack{}}, n>, +m: Nat, +e: Nat, +w: Word(Fl.Float.width(m, e))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, w)}], En.T.sign(Nat.add(m, e), Fl.Float.unpack(m, e, w))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t3: Pm.Prim = Pm.Prim.flt{Pm.Flt.unpack{}}
      +t2 = Pm.Names.at(ns, 0n)
      +t1: Pm.Prim = Pm.Prim.flt{Pm.Flt.unpack_of{}}
      +gd0 = Cn.pick(G.us(t3), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t3), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t3), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, w)}], En.T.sign(Nat.add(m, e), Fl.Float.unpack(m, e, w)), G.tm(t3, Con{n, ns}), E.X.f{t2, E.a2(E.n(m), E.a2(E.n(e), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(m), E.a2(E.X.f{Pm.Names.at(ns, 2n), E.a1(E.n(e), E.a1(E.n(1n), E.X.nil{})), Sp.T.nat(Nat.add(e, 1n))}, E.a2(E.w(Fl.Float.width(m, e), w), E.X.nil{}))), En.T.words(m, Nat.add(e, 1n), Sd.Word.split(m, Nat.add(e, 1n), w))}, E.X.nil{}))), En.T.sign(Nat.add(m, e), Fl.Float.unpack.of(m, e, Sd.Word.split(m, Nat.add(e, 1n), w)))}, hb, {==}, {==}, (Ba.nat_add(ds, Pm.Names.at(ns, 2n), gd2, e, 1n), sd_split(ds, Pm.Names.at(ns, 1n), gd1, m, Nat.add(e, 1n), w), {\{G.Good.mk: +ns2 => hb2 => +hg2 => \{Tuple: +w1 => +w2 => (+gd02 = Cn.pick(G.us(t1), ns2, 0n, ds, hg2, {==}); +gd12 = Cn.pick(G.us(t1), ns2, 1n, ds, hg2, {==}); E.cn(ds, t2, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{En.T.words(m, Nat.add(e, 1n), (w1, w2))}], En.T.sign(Nat.add(m, e), Fl.Float.unpack.of(m, e, (w1, w2))), G.tm(t1, Con{t2, ns2}), E.X.f{Pm.Names.at(ns2, 0n), E.a1(E.n(m), E.X.dead{Sp.T.nat(e), E.a1(E.w(m, w1), E.a1(E.X.f{Pm.Names.at(ns2, 1n), E.a2(E.n(e), E.a2(E.n(1n), E.a2(E.w(Nat.add(e, 1n), w2), E.X.nil{}))), En.T.words(e, 1n, Sd.Word.split(e, 1n, w2))}, E.X.nil{}))}), En.T.sign(Nat.add(m, e), Fl.Float.unpack.sign(m, e, w1, Sd.Word.split(e, 1n, w2)))}, hb2, {==}, {==}, (sd_split(ds, Pm.Names.at(ns2, 1n), gd12, e, 1n, w2), unpack_sign(ds, Pm.Names.at(ns2, 0n), gd02, m, e, Sp.T.nat(e), w1, Sd.Word.split(e, 1n, w2)), Unit{}))); \{}}; \{}} : @+g2: G.Good<ds, t1, t2> -> @fr2: Word(m) & Word(Nat.add(e, 1n)) -> E.Cl<ds, t2, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{En.T.words(m, Nat.add(e, 1n), fr2)}], En.T.sign(Nat.add(m, e), Fl.Float.unpack.of(m, e, fr2))>}(gd0, Sd.Word.split(m, Nat.add(e, 1n), w)), Unit{}))

def classify(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.classify{}}, n>, +m: Nat, +e: Nat, +w: Word(Fl.Float.width(m, e))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, w)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify(m, e, w))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t13: Pm.Prim = Pm.Prim.flt{Pm.Flt.classify{}}
      -t10: W.A = W.A.l{Sp.T.nat(m)}
      +t8 = Pm.Names.at(ns, 0n)
      +t5: Pm.Prim = Pm.Prim.flt{Pm.Flt.classify_sign{}}
      -t3: W.A = W.A.l{Sp.T.nat(e)}
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.classify_mag{}}
      +t1: Pm.Prim = Pm.Prim.flt{Pm.Flt.sd_is_ones{}}
      +gd0 = Cn.pick(G.us(t13), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t13), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [t10, t3, W.A.l{Te.word.width(m, e, w)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify(m, e, w)), G.tm(t13, Con{n, ns}), E.X.f{t8, E.a2(E.n(m), E.a2(E.n(e), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.w(Fl.Float.width(m, e), w), E.X.nil{}))), En.T.sign(Nat.add(m, e), Fl.Float.unpack(m, e, w))}, E.X.nil{}))), En.T.class(Nat.add(m, 1n), Fl.Float.classify.sign(m, e, Fl.Float.unpack(m, e, w)))}, hb, {==}, {==}, (unpack(ds, Pm.Names.at(ns, 1n), gd1, m, e, w), {\{G.Good.mk: +ns4 => hb4 => +hg4 => (+t6 = Pm.Names.at(ns4, 0n); \{Tuple: +b1 => +w2 => (+gd04 = Cn.pick(G.us(t5), ns4, 0n, ds, hg4, {==}); +gd14 = Cn.pick(G.us(t5), ns4, 1n, ds, hg4, {==}); E.cn(ds, t8, [t10, t3, W.A.l{En.T.sign(Nat.add(m, e), (b1, w2))}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.sign(m, e, (b1, w2))), G.tm(t5, Con{t8, ns4}), E.X.f{t6, E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(b1), E.a1(E.X.f{Pm.Names.at(ns4, 1n), E.a2(E.n(m), E.a2(E.n(e), E.a2(E.w(Nat.add(m, e), w2), E.X.nil{}))), En.T.words(m, e, Sd.Word.split(m, e, w2))}, E.X.nil{})))), En.T.class(Nat.add(m, 1n), Fl.Float.classify.mag(m, e, b1, Sd.Word.split(m, e, w2)))}, hb4, {==}, {==}, (sd_split(ds, Pm.Names.at(ns4, 1n), gd14, m, e, w2), {\{G.Good.mk: +ns3 => hb3 => +hg3 => (+t9 = Pm.Names.at(ns3, 2n); (+t7 = Pm.Names.at(ns3, 1n); \{Tuple: +w1 => +w22 => (+t14 = Sd.Word.is_zero(m, w1); (+t12 = Sd.Word.is_zero(e, w22); (+t11 = E.a1(E.w(e, w22), E.X.nil{}); (+t4 = Sd.Word.is_ones(e, w22); (+gd03 = Cn.pick(G.us(t2), ns3, 0n, ds, hg3, {==}); +gd13 = Cn.pick(G.us(t2), ns3, 1n, ds, hg3, {==}); +gd2 = Cn.pick(G.us(t2), ns3, 2n, ds, hg3, {==}); E.cn(ds, t6, [t10, t3, W.A.l{Sp.T.bool(b1)}, W.A.l{En.T.words(m, e, (w1, w22))}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.mag(m, e, b1, (w1, w22))), G.tm(t2, Con{t6, ns3}), E.X.f{Pm.Names.at(ns3, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.X.f{t7, E.a2(E.n(e), t11), Sp.T.bool(t4)}, E.a1(E.X.f{t9, E.a2(E.n(e), t11), Sp.T.bool(t12)}, E.a1(E.X.f{t9, E.a2(E.n(m), E.a1(E.w(m, w1), E.X.nil{})), Sp.T.bool(t14)}, E.a1(E.b(b1), E.a2(E.w(m, w1), t11))))))), En.T.class(Nat.add(m, 1n), Fl.Float.classify.of(m, e, t4, t12, t14, b1, w1, w22))}, hb3, {==}, {==}, ({\{G.Good.mk: +ns2 => hb2 => +hg2 => (+gd02 = Cn.pick(G.us(t1), ns2, 0n, ds, hg2, {==}); +gd12 = Cn.pick(G.us(t1), ns2, 1n, ds, hg2, {==}); +gd22 = Cn.pick(G.us(t1), ns2, 2n, ds, hg2, {==}); +gd3 = Cn.pick(G.us(t1), ns2, 3n, ds, hg2, {==}); E.cn(ds, t7, [t3, W.A.l{Sp.T.word(e, w22)}], Sp.T.bool(t4), G.tm(t1, Con{t7, ns2}), E.X.f{Pm.Names.at(ns2, 0n), E.a1(E.X.f{Pm.Names.at(ns2, 1n), E.a1(E.n(e), E.a1(E.w(e, w22), E.a1(E.X.f{Pm.Names.at(ns2, 2n), E.a1(E.n(e), E.a1(E.X.f{Pm.Names.at(ns2, 3n), E.a1(E.n(e), E.X.nil{}), Sp.T.word(e, Word.zero(e))}, E.X.nil{})), Sp.T.word(e, Word.not(e, Word.zero(e)))}, E.X.nil{}))), Sp.T.cmp(Word.cmp(e, w22, Word.not(e, Word.zero(e))))}, E.X.nil{}), Sp.T.bool(Cmp.is_eq(Word.cmp(e, w22, Word.not(e, Word.zero(e)))))}, hb2, {==}, {==}, (Ba.word_zero(ds, Pm.Names.at(ns2, 3n), gd3, e), Ba.word_not(ds, Pm.Names.at(ns2, 2n), gd22, e, Word.zero(e)), Ba.word_cmp(ds, Pm.Names.at(ns2, 1n), gd12, e, w22, Word.not(e, Word.zero(e))), Ba.cmp_is_eq(ds, Pm.Names.at(ns2, 0n), gd02, Word.cmp(e, w22, Word.not(e, Word.zero(e)))), Unit{}))); \{}} : @+g2: G.Good<ds, t1, t7> -> E.Cl<ds, t7, [t3, W.A.l{Sp.T.word(e, w22)}], Sp.T.bool(t4)>}(gd13), sd_is_zero(ds, t9, gd2, e, w22), sd_is_zero(ds, t9, gd2, m, w1), classify_of(ds, Pm.Names.at(ns3, 0n), gd03, m, e, t4, t12, t14, b1, w1, w22), Unit{}))))))); \{}})); \{}} : @+g3: G.Good<ds, t2, t6> -> @fx2: Word(m) & Word(e) -> E.Cl<ds, t6, [t10, t3, W.A.l{Sp.T.bool(b1)}, W.A.l{En.T.words(m, e, fx2)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.mag(m, e, b1, fx2))>}(gd04, Sd.Word.split(m, e, w2)), Unit{}))); \{}}); \{}} : @+g4: G.Good<ds, t5, t8> -> @sm2: Bool & Word(Nat.add(m, e)) -> E.Cl<ds, t8, [t10, t3, W.A.l{En.T.sign(Nat.add(m, e), sm2)}], En.T.class(Nat.add(m, 1n), Fl.Float.classify.sign(m, e, sm2))>}(gd0, Fl.Float.unpack(m, e, w)), Unit{}))

def add(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.add{}}, n>, +m: Nat, +e: Nat, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}, W.A.l{Te.word.width(m, e, b)}], En.T.out(Fl.Float.width(m, e), Fl.Float.add(m, e, a, b))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t3 = Pm.Names.at(ns, 1n)
      +t2 = G.us(Pm.Prim.flt{Pm.Flt.add{}})
      +t1 = Fl.Float.add.class(Nat.add(m, 1n), Fl.Float.classify(m, e, a), Fl.Float.classify(m, e, b))
      +gd0 = Cn.pick(t2, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t2, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t2, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t2, ns, 3n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}, W.A.l{Te.word.width(m, e, b)}], En.T.out(Fl.Float.width(m, e), Fl.Float.add(m, e, a, b)), G.tm(Pm.Prim.flt{Pm.Flt.add{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a2(E.X.c1{Pm.Name.succ(), E.X.f{t3, E.a1(f.a1(ns, m), E.a1(E.n(3n), E.X.nil{})), Sp.T.nat(Nat.add(Nat.add(m, 1n), 3n))}}, E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a2(f.a1(ns, m), E.a1(f.a2(ns, m, e, a), E.a1(f.a2(ns, m, e, b), E.X.nil{}))), En.T.class(1n+Nat.add(Nat.add(m, 1n), 3n), t1)}, E.X.nil{})))), En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, 1n+Nat.add(Nat.add(m, 1n), 3n), t1))}, hb, {==}, {==}, (Ba.nat_add(ds, t3, gd1, m, 1n), Ba.nat_add(ds, t3, gd1, Nat.add(m, 1n), 3n), Ba.nat_add(ds, t3, gd1, m, 1n), classify(ds, Pm.Names.at(ns, 3n), gd3, m, e, a), classify(ds, Pm.Names.at(ns, 3n), gd3, m, e, b), add_class(ds, Pm.Names.at(ns, 2n), gd2, Nat.add(m, 1n), Fl.Float.classify(m, e, a), Fl.Float.classify(m, e, b)), class_round(ds, Pm.Names.at(ns, 0n), gd0, m, e, 1n+Nat.add(Nat.add(m, 1n), 3n), t1), Unit{}))

def f32_add(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_add{}}, n>, +x: Word(32n), +y: Word(32n)) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, x)}, W.A.l{Sp.T.word(32n, y)}], Sp.T.word(32n, F32.Float32.add(x, y))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_add{}}
      +t1 = Fl.Float.add(23n, 8n, x, y)
      +gd0 = Cn.pick(G.us(t2), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t2), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, x)}, W.A.l{Sp.T.word(32n, y)}], Sp.T.word(32n, F32.Float32.add(x, y)), G.tm(t2, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(23n), E.a2(E.n(8n), E.a1(E.w(32n, x), E.a1(E.w(32n, y), E.X.nil{})))), En.T.out(Fl.Float.width(23n, 8n), t1)}, E.X.nil{}), Sp.T.word(32n, F32.Float32.out(t1))}, hb, {==}, {==}, (add(ds, Pm.Names.at(ns, 1n), gd1, 23n, 8n, x, y), f32_out(ds, Pm.Names.at(ns, 0n), gd0, t1), Unit{}))

def with_sign(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.with_sign{}}, n>, +m: Nat, +e: Nat, a: Bool & Word(Nat.add(m, e)), +s: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{En.T.sign(Nat.add(m, e), a)}, W.A.l{Sp.T.bool(s)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.with_sign(m, e, a, s))>:
  match g a:
    case G.Good.mk{+ns, +hb, +hg} Tuple{+b1, +w2}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.with_sign{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{En.T.sign(Nat.add(m, e), a)}, W.A.l{Sp.T.bool(s)}], Sp.T.word(Fl.Float.width(m, e), Fl.Float.with_sign(m, e, a, s)), G.tm(Pm.Prim.flt{Pm.Flt.with_sign{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.b(s), E.a1(E.w(Nat.add(m, e), w2), E.X.nil{})))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.pack(m, e, s, w2))}, hb, {==}, {==}, (pack(ds, Pm.Names.at(ns, 0n), gd0, m, e, s, w2), Unit{}))

def sub(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sub{}}, n>, +m: Nat, +e: Nat, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}, W.A.l{Te.word.width(m, e, b)}], En.T.out(Fl.Float.width(m, e), Fl.Float.sub(m, e, a, b))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      -t11: W.A = W.A.l{Te.word.width(m, e, b)}
      +t10 = E.w(Fl.Float.width(m, e), b)
      +t9 = Sp.T.nat(Fl.Float.width(m, e))
      -t8: W.A = W.A.l{Sp.T.nat(e)}
      -t7: W.A = W.A.l{Sp.T.nat(m)}
      +t5 = Pm.Names.at(ns, 1n)
      +t3 = Sp.T.word(Fl.Float.width(m, e), Fl.Float.neg(m, e, b))
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.neg{}}
      +t1 = Sd.Word.msb(Fl.Float.width(m, e), b)
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sub{}}), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sub{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [t7, t8, W.A.l{Te.word.width(m, e, a)}, t11], En.T.out(Fl.Float.width(m, e), Fl.Float.sub(m, e, a, b)), G.tm(Pm.Prim.flt{Pm.Flt.sub{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.w(Fl.Float.width(m, e), a), E.a1(E.X.f{t5, E.a2(E.n(m), E.a2(E.n(e), E.a2(t10, E.X.nil{}))), t3}, E.X.nil{})))), En.T.out(Fl.Float.width(m, e), Fl.Float.add(m, e, a, Fl.Float.neg(m, e, b)))}, hb, {==}, {==}, ({\{G.Good.mk: +ns3 => hb3 => +hg3 => (+t4 = Pm.Names.at(ns3, 4n); (+gd03 = Cn.pick(G.us(t2), ns3, 0n, ds, hg3, {==}); +gd12 = Cn.pick(G.us(t2), ns3, 1n, ds, hg3, {==}); +gd2 = Cn.pick(G.us(t2), ns3, 2n, ds, hg3, {==}); +gd3 = Cn.pick(G.us(t2), ns3, 3n, ds, hg3, {==}); +gd4 = Cn.pick(G.us(t2), ns3, 4n, ds, hg3, {==}); E.cn(ds, t5, [t7, t8, t11], t3, G.tm(t2, Con{t5, ns3}), E.X.f{Pm.Names.at(ns3, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a1(E.X.f{Pm.Names.at(ns3, 1n), E.a2(E.n(m), E.a2(E.n(e), E.a1(t10, E.X.nil{}))), En.T.sign(Nat.add(m, e), Fl.Float.unpack(m, e, b))}, E.a1(E.X.f{Pm.Names.at(ns3, 2n), E.a1(E.X.f{Pm.Names.at(ns3, 3n), E.a1(E.X.f{t4, E.a1(E.n(m), E.a1(E.n(e), E.X.nil{})), t9}, E.a1(t10, E.X.nil{})), Sp.T.bool(t1)}, E.X.nil{}), Sp.T.bool(Bool.not(t1))}, E.X.nil{})))), Sp.T.word(Fl.Float.width(m, e), Fl.Float.with_sign(m, e, Fl.Float.unpack(m, e, b), Bool.not(t1)))}, hb3, {==}, {==}, (unpack(ds, Pm.Names.at(ns3, 1n), gd12, m, e, b), {\{G.Good.mk: +ns2 => hb2 => hg2 => (+t6 = Pm.Names.at(ns2, 0n); (+gd02 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.width{}}), ns2, 0n, ds, hg2, {==}); E.cn(ds, t4, [t7, t8], t9, G.tm(Pm.Prim.flt{Pm.Flt.width{}}, Con{t4, ns2}), E.X.f{t6, E.a1(E.n(m), E.a1(E.X.f{t6, E.a1(E.n(e), E.a1(E.n(1n), E.X.nil{})), Sp.T.nat(Nat.add(e, 1n))}, E.X.nil{})), Sp.T.nat(Nat.add(m, Nat.add(e, 1n)))}, hb2, {==}, {==}, (Ba.nat_add(ds, t6, gd02, e, 1n), Ba.nat_add(ds, t6, gd02, m, Nat.add(e, 1n)), Unit{})))); \{}} : @+g2: G.Good<ds, Pm.Prim.flt{Pm.Flt.width{}}, t4> -> E.Cl<ds, t4, [t7, t8], t9>}(gd4), sd_msb(ds, Pm.Names.at(ns3, 3n), gd3, Fl.Float.width(m, e), b), Ba.bool_not(ds, Pm.Names.at(ns3, 2n), gd2, t1), with_sign(ds, Pm.Names.at(ns3, 0n), gd03, m, e, Fl.Float.unpack(m, e, b), Bool.not(t1)), Unit{})))); \{}} : @+g3: G.Good<ds, t2, t5> -> E.Cl<ds, t5, [t7, t8, t11], t3>}(gd1), add(ds, Pm.Names.at(ns, 0n), gd0, m, e, a, Fl.Float.neg(m, e, b)), Unit{}))

def f32_sub(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_sub{}}, n>, +x: Word(32n), +y: Word(32n)) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, x)}, W.A.l{Sp.T.word(32n, y)}], Sp.T.word(32n, F32.Float32.sub(x, y))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_sub{}}
      +t1 = Fl.Float.sub(23n, 8n, x, y)
      +gd0 = Cn.pick(G.us(t2), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t2), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, x)}, W.A.l{Sp.T.word(32n, y)}], Sp.T.word(32n, F32.Float32.sub(x, y)), G.tm(t2, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(23n), E.a2(E.n(8n), E.a1(E.w(32n, x), E.a1(E.w(32n, y), E.X.nil{})))), En.T.out(Fl.Float.width(23n, 8n), t1)}, E.X.nil{}), Sp.T.word(32n, F32.Float32.out(t1))}, hb, {==}, {==}, (sub(ds, Pm.Names.at(ns, 1n), gd1, 23n, 8n, x, y), f32_out(ds, Pm.Names.at(ns, 0n), gd0, t1), Unit{}))

def real_mul(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.real_mul{}}, n>, +w: Nat, +s: Bool, +x: Fl.Float.Real<w>, +y: Fl.Float.Real<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.real(w, x)}, W.A.l{En.T.real(w, y)}], En.T.real(Nat.double(w), Fl.Float.Real.mul(w, s, x, y))>:
  match g x y:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Real{+b1, +w2, +q3} Fl.Float.Real{+b4, +w5, +q6}:
      +t6 = Pm.Names.at(ns, 2n)
      +t5 = Sd.Word.resize(w, Nat.double(w), w5)
      +t4 = Sd.Word.resize(w, Nat.double(w), w2)
      +t2: E.X = E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(w), E.X.nil{}), Sp.T.nat(Nat.double(w))}
      +t1 = G.us(Pm.Prim.flt{Pm.Flt.real_mul{}})
      +gd0 = Cn.pick(t1, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t1, ns, 1n, ds, hg, {==})
      +t3 = Ba.nat_double(ds, Pm.Names.at(ns, 1n), gd1, w)
      +gd2 = Cn.pick(t1, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t1, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t1, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t1, ns, 5n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.real(w, x)}, W.A.l{En.T.real(w, y)}], En.T.real(Nat.double(w), Fl.Float.Real.mul(w, s, x, y)), G.tm(Pm.Prim.flt{Pm.Flt.real_mul{}}, Con{n, ns}), E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(s), E.X.tup{E.X.f{Pm.Names.at(ns, 0n), E.a2(t2, E.a1(E.X.f{t6, E.a1(E.n(w), E.a1(t2, E.a1(E.w(w, w2), E.X.nil{}))), Sp.T.word(Nat.double(w), t4)}, E.a1(E.X.f{t6, E.a1(E.n(w), E.a1(t2, E.a1(E.w(w, w5), E.X.nil{}))), Sp.T.word(Nat.double(w), t5)}, E.X.nil{}))), Sp.T.word(Nat.double(w), Word.mul(Nat.double(w), t4, t5))}, E.X.tup{E.X.f{Pm.Names.at(ns, 3n), E.a1(E.X.f{Pm.Names.at(ns, 4n), E.a1(E.u(q3), E.a1(E.u(q6), E.X.nil{})), Sp.T.u32(U32.add(q3, q6))}, E.a1(E.X.f{Pm.Names.at(ns, 5n), E.X.nil{}, Sp.T.u32(Fl.Float.offset())}, E.X.nil{})), Sp.T.u32(U32.sub(U32.add(q3, q6), Fl.Float.offset()))}, E.k(Pg.Program.name.unit())}}}}, hb, {==}, {==}, (t3, t3, sd_resize(ds, t6, gd2, w, Nat.double(w), w2), t3, sd_resize(ds, t6, gd2, w, Nat.double(w), w5), Su.mul(ds, Pm.Names.at(ns, 0n), G.i2(ds, Pm.Names.at(ns, 0n), Pm.Prim.word_mul{}, Pm.Prim.word_mul_go{}, Pm.Prim.word_zero{}, gd0, {==}), Nat.double(w), t4, t5), Ba.u32_add(ds, Pm.Names.at(ns, 4n), gd4, q3, q6), offset(ds, Pm.Names.at(ns, 5n), gd5), Ba.u32_sub(ds, Pm.Names.at(ns, 3n), gd3, U32.add(q3, q6), Fl.Float.offset()), Unit{}))

def mul_of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.mul_of{}}, n>, +w: Nat, +s: Bool, +a: Fl.Float.Class<w>, +b: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b)>:
  match g a b:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.nan{+b1} Fl.Float.Class.nan{+b5}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.mul_of{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), E.X.c1{Pm.Name.fl_class_nan(), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.b(b1), E.a1(E.b(b5), E.X.nil{})), Sp.T.bool(Bool.and(b1, b5))}}, hb, {==}, {==}, (Ba.bool_and(ds, Pm.Names.at(ns, 0n), gd0, b1, b5), Unit{}))
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1} Fl.Float.Class.inf{+b6}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1} Fl.Float.Class.zero{+b7}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1} Fl.Float.Class.num{+x8}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.nan{+b9}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), c1.fl_class_nan(b9), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.inf{+b10}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), c1.fl_class_inf(s), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.zero{+b11}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), E.X.c1{Pm.Name.fl_class_nan(), tup.true()}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.num{+x12}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), c1.fl_class_inf(s), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.nan{+b13}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), c1.fl_class_nan(b13), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.inf{+b14}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), E.X.c1{Pm.Name.fl_class_nan(), tup.true()}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.zero{+b15}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), E.X.c1{Pm.Name.fl_class_zero(), E.b(s)}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.num{+x16}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), E.X.c1{Pm.Name.fl_class_zero(), E.b(s)}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.num{+x4} Fl.Float.Class.nan{+b17}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), c1.fl_class_nan(b17), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.num{+x4} Fl.Float.Class.inf{+b18}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), c1.fl_class_inf(s), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.num{+x4} Fl.Float.Class.zero{+b19}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), E.X.c1{Pm.Name.fl_class_zero(), E.b(s)}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.num{+x4} Fl.Float.Class.num{+x20}:
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.mul_of{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of2(w, s, a, b), tm.flt(n, ns), E.X.c1{Pm.Name.fl_class_num(), E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(w), E.a1(E.b(s), E.a1(E.X.v{En.T.real(w, x4)}, E.a1(E.X.v{En.T.real(w, x20)}, E.X.nil{})))), En.T.real(Nat.double(w), Fl.Float.Real.mul(w, s, x4, x20))}}, hb, {==}, {==}, (En.real(w, x4), En.real(w, x20), real_mul(ds, Pm.Names.at(ns, 1n), gd1, w, s, x4, x20), Unit{}))

def class_sign(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.class_sign{}}, n>, +w: Nat, +w_t: Bk.Term, +c: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.d{w_t}, W.A.l{En.T.class(w, c)}], Sp.T.bool(Fl.Float.Class.sign(w, c))>:
  match g c:
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1}:
      E.cn(ds, n, [W.A.d{w_t}, W.A.l{En.T.class(w, c)}], Sp.T.bool(Fl.Float.Class.sign(w, c)), G.tm(Pm.Prim.flt{Pm.Flt.class_sign{}}, Con{n, ns}), tup.k(), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2}:
      E.cn(ds, n, [W.A.d{w_t}, W.A.l{En.T.class(w, c)}], Sp.T.bool(Fl.Float.Class.sign(w, c)), G.tm(Pm.Prim.flt{Pm.Flt.class_sign{}}, Con{n, ns}), E.b(b2), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3}:
      E.cn(ds, n, [W.A.d{w_t}, W.A.l{En.T.class(w, c)}], Sp.T.bool(Fl.Float.Class.sign(w, c)), G.tm(Pm.Prim.flt{Pm.Flt.class_sign{}}, Con{n, ns}), E.b(b3), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.num{Fl.Float.Real{+b5, +w6, +q7}}:
      E.cn(ds, n, [W.A.d{w_t}, W.A.l{En.T.class(w, c)}], Sp.T.bool(Fl.Float.Class.sign(w, c)), G.tm(Pm.Prim.flt{Pm.Flt.class_sign{}}, Con{n, ns}), E.b(b5), hb, {==}, {==}, Unit{})

def mul_class(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.mul_class{}}, n>, +w: Nat, +a: Fl.Float.Class<w>, +b: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], En.T.class(Nat.double(w), Fl.Float.mul.class(w, a, b))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t4 = Pm.Names.at(ns, 2n)
      +t3: Pm.Prim = Pm.Prim.flt{Pm.Flt.mul_class{}}
      +t2 = Fl.Float.Class.sign(w, b)
      +t1 = Fl.Float.Class.sign(w, a)
      +gd0 = Cn.pick(G.us(t3), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t3), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t3), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], En.T.class(Nat.double(w), Fl.Float.mul.class(w, a, b)), G.tm(t3, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(w), E.a2(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.f{t4, E.X.dead{Sp.T.nat(w), E.a1(E.X.v{En.T.class(w, a)}, E.X.nil{})}, Sp.T.bool(t1)}, E.a1(E.X.f{t4, E.X.dead{Sp.T.nat(w), E.a1(E.X.v{En.T.class(w, b)}, E.X.nil{})}, Sp.T.bool(t2)}, E.X.nil{})), Sp.T.bool(Bool.xor(t1, t2))}, E.a1(E.X.v{En.T.class(w, a)}, E.a1(E.X.v{En.T.class(w, b)}, E.X.nil{})))), En.T.class(Nat.double(w), Fl.Float.mul.of(w, Bool.xor(t1, t2), a, b))}, hb, {==}, {==}, (En.class(w, a), class_sign(ds, t4, gd2, w, Sp.T.nat(w), a), En.class(w, b), class_sign(ds, t4, gd2, w, Sp.T.nat(w), b), Ba.bool_xor(ds, Pm.Names.at(ns, 1n), gd1, t1, t2), En.class(w, a), En.class(w, b), mul_of(ds, Pm.Names.at(ns, 0n), gd0, w, Bool.xor(t1, t2), a, b), Unit{}))

def mul(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.mul{}}, n>, +m: Nat, +e: Nat, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}, W.A.l{Te.word.width(m, e, b)}], En.T.out(Fl.Float.width(m, e), Fl.Float.mul(m, e, a, b))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t7 = Fl.Float.classify(m, e, b)
      +t6 = Fl.Float.classify(m, e, a)
      +t4 = Pm.Names.at(ns, 4n)
      +t3: E.X = E.X.f{Pm.Names.at(ns, 2n), E.a1(E.n(m), E.a1(E.n(1n), E.X.nil{})), Sp.T.nat(Nat.add(m, 1n))}
      +t2 = G.us(Pm.Prim.flt{Pm.Flt.mul{}})
      +t1 = Fl.Float.mul.class(Nat.add(m, 1n), t6, t7)
      +gd0 = Cn.pick(t2, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t2, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t2, ns, 2n, ds, hg, {==})
      +t5 = Ba.nat_add(ds, Pm.Names.at(ns, 2n), gd2, m, 1n)
      +gd3 = Cn.pick(t2, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t2, ns, 4n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}, W.A.l{Te.word.width(m, e, b)}], En.T.out(Fl.Float.width(m, e), Fl.Float.mul(m, e, a, b)), G.tm(Pm.Prim.flt{Pm.Flt.mul{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a2(E.X.f{Pm.Names.at(ns, 1n), E.a1(t3, E.X.nil{}), Sp.T.nat(Nat.double(Nat.add(m, 1n)))}, E.a1(E.X.f{Pm.Names.at(ns, 3n), E.a2(t3, E.a2(E.X.f{t4, E.a2(E.n(m), E.a2(E.n(e), E.a1(E.w(Fl.Float.width(m, e), a), E.X.nil{}))), En.T.class(Nat.add(m, 1n), t6)}, E.a2(E.X.f{t4, E.a2(E.n(m), E.a2(E.n(e), E.a1(E.w(Fl.Float.width(m, e), b), E.X.nil{}))), En.T.class(Nat.add(m, 1n), t7)}, E.X.nil{}))), En.T.class(Nat.double(Nat.add(m, 1n)), t1)}, E.X.nil{})))), En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, Nat.double(Nat.add(m, 1n)), t1))}, hb, {==}, {==}, (t5, Ba.nat_double(ds, Pm.Names.at(ns, 1n), gd1, Nat.add(m, 1n)), t5, classify(ds, t4, gd4, m, e, a), classify(ds, t4, gd4, m, e, b), mul_class(ds, Pm.Names.at(ns, 3n), gd3, Nat.add(m, 1n), t6, t7), class_round(ds, Pm.Names.at(ns, 0n), gd0, m, e, Nat.double(Nat.add(m, 1n)), t1), Unit{}))

def f32_mul(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_mul{}}, n>, +x: Word(32n), +y: Word(32n)) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, x)}, W.A.l{Sp.T.word(32n, y)}], Sp.T.word(32n, F32.Float32.mul(x, y))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_mul{}}
      +t1 = Fl.Float.mul(23n, 8n, x, y)
      +gd0 = Cn.pick(G.us(t2), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t2), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, x)}, W.A.l{Sp.T.word(32n, y)}], Sp.T.word(32n, F32.Float32.mul(x, y)), G.tm(t2, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(23n), E.a2(E.n(8n), E.a1(E.w(32n, x), E.a1(E.w(32n, y), E.X.nil{})))), En.T.out(Fl.Float.width(23n, 8n), t1)}, E.X.nil{}), Sp.T.word(32n, F32.Float32.out(t1))}, hb, {==}, {==}, (mul(ds, Pm.Names.at(ns, 1n), gd1, 23n, 8n, x, y), f32_out(ds, Pm.Names.at(ns, 0n), gd0, t1), Unit{}))

def real_div_of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.real_div_of{}}, n>, +k: Nat, +w: Nat, +s: Bool, qr: Word(k) & Word(w), +q: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(k)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.words(k, w, qr)}, W.A.l{Sp.T.u32(q)}], En.T.real(k, Fl.Float.Real.div.of(k, w, s, qr, q))>:
  match g qr:
    case G.Good.mk{+ns, +hb, +hg} Tuple{+w1, +w2}:
      +t2 = Sd.Word.is_zero(w, w2)
      +t1: Pm.Prim = Pm.Prim.flt{Pm.Flt.real_div_of{}}
      +gd0 = Cn.pick(G.us(t1), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t1), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t1), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(k)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.words(k, w, qr)}, W.A.l{Sp.T.u32(q)}], En.T.real(k, Fl.Float.Real.div.of(k, w, s, qr, q)), G.tm(t1, Con{n, ns}), E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(s), E.X.tup{E.X.f{Pm.Names.at(ns, 0n), E.a1(E.n(k), E.a1(E.w(k, w1), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a2(E.n(w), E.a1(E.w(w, w2), E.X.nil{})), Sp.T.bool(t2)}, E.X.nil{}), Sp.T.bool(Bool.not(t2))}, E.X.nil{}))), Sp.T.word(k, Fl.Float.jam(k, w1, Bool.not(t2)))}, E.X.tup{E.u(q), E.k(Pg.Program.name.unit())}}}}, hb, {==}, {==}, (sd_is_zero(ds, Pm.Names.at(ns, 2n), gd2, w, w2), Ba.bool_not(ds, Pm.Names.at(ns, 1n), gd1, t2), jam(ds, Pm.Names.at(ns, 0n), gd0, k, w1, Bool.not(t2)), Unit{}))

def sd_divmod_fin(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_divmod_fin{}}, n>, +p: Nat, +p_t: Bk.Term, +n0: Nat, +q: Word(p), +s: Word(n0), +b: Word(n0), +g0: Bool) -> E.Cl<ds, n, [W.A.d{p_t}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(p, q)}, W.A.l{Sp.T.word(n0, s)}, W.A.l{Sp.T.word(n0, b)}, W.A.l{Sp.T.bool(g0)}], En.T.words(1n+p, n0, Sd.Word.divmod.fin(p, n0, q, s, b, g0))>:
  match g g0:
    case G.Good.mk{+ns, +hb, +hg} True{}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sd_divmod_fin{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.d{p_t}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(p, q)}, W.A.l{Sp.T.word(n0, s)}, W.A.l{Sp.T.word(n0, b)}, W.A.l{Sp.T.bool(g0)}], En.T.words(1n+p, n0, Sd.Word.divmod.fin(p, n0, q, s, b, g0)), G.tm(Pm.Prim.flt{Pm.Flt.sd_divmod_fin{}}, Con{n, ns}), E.X.c2{Pm.Name.tuple(), E.X.c2{Pg.Program.name.wcon(), tup.true(), E.w(p, q)}, E.X.f{Pm.Names.at(ns, 0n), E.a1(E.n(n0), E.a1(E.w(n0, s), E.a1(E.w(n0, b), E.X.nil{}))), Sp.T.word(n0, Word.sub(n0, s, b))}}, hb, {==}, {==}, (Ba.word_sub(ds, Pm.Names.at(ns, 0n), gd0, n0, s, b), Unit{}))
    case G.Good.mk{+ns, +hb, _} False{}:
      E.cn(ds, n, [W.A.d{p_t}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(p, q)}, W.A.l{Sp.T.word(n0, s)}, W.A.l{Sp.T.word(n0, b)}, W.A.l{Sp.T.bool(g0)}], En.T.words(1n+p, n0, Sd.Word.divmod.fin(p, n0, q, s, b, g0)), G.tm(Pm.Prim.flt{Pm.Flt.sd_divmod_fin{}}, Con{n, ns}), E.X.c2{Pm.Name.tuple(), E.X.c2{Pg.Program.name.wcon(), tup.k(), E.w(p, q)}, E.w(n0, s)}, hb, {==}, {==}, Unit{})

def sd_divmod_shl(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_divmod_shl{}}, n>, +p: Nat, +p_t: Bk.Term, +p_h: C.Pl(p_t), +n0: Nat, +q: Word(p), +b: Word(n0), ts: Bool & Word(n0)) -> E.Cl<ds, n, [W.A.d{p_t}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(p, q)}, W.A.l{Sp.T.word(n0, b)}, W.A.l{En.T.sign(n0, ts)}], En.T.words(1n+p, n0, Sd.Word.divmod.shl(p, n0, q, b, ts))>:
  match g ts:
    case G.Good.mk{+ns, +hb, +hg} Tuple{+b1, +w2}:
      +t12 = Sp.T.word(p, q)
      +t11 = {Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at2(ns), El.Term.shift(p_t, 1n, 0n)}, shift.nat(n0)}, shift.word(p, q)}, shift.word(n0, w2)}, shift.word(n0, b)}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), shift.bool(b1)}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), shift.nat(n0)}, shift.word(n0, w2)}, shift.word(n0, b)}}}} : Bk.Term}
      +t10: Pm.Prim = Pm.Prim.flt{Pm.Flt.sd_divmod_shl{}}
      +t9 = Sp.T.word(n0, w2)
      +t7 = Sp.T.word(n0, b)
      -t5: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), Sp.T.bool(b1)}
      +t2 = Ann.word(n0, w2)
      -t13 = El.Term.subst(shift.word(n0, b), [t2], 0n)
      -t8 = El.Term.subst(shift.word(n0, w2), [t2], 0n)
      -t6: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, App.Q24(ns, p_t, n0, w2), El.Term.subst(shift.word(p, q), [t2], 0n)}
      -t4: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), El.Term.subst(shift.nat(n0), [t2], 0n)}
      -t3 = El.Term.inst(t11, t2)
      +t1: E.X = E.X.f{Pm.Names.at(ns, 0n), E.X.dead{p_t, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(n0)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{t12}, E.X.arg{Bk.Quan.Q1{}, E.X.v{t9}, E.X.arg{Bk.Quan.Q1{}, E.X.v{t7}, E.X.arg{Bk.Quan.Q1{}, E.X.f{Pm.Names.at(ns, 1n), E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.bool(b1)}, E.X.arg{Bk.Quan.Q1{}, E.X.f{Pm.Names.at(ns, 2n), E.X.arg{Bk.Quan.Q1{}, E.X.f{Pm.Names.at(ns, 3n), E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(n0)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{t9}, E.X.arg{Bk.Quan.Q1{}, E.X.v{t7}, E.X.nil{}}}}, Sp.T.cmp(Word.cmp(n0, w2, b))}, E.X.nil{}}, Sp.T.bool(Cmp.is_ge(Word.cmp(n0, w2, b)))}, E.X.nil{}}}, Sp.T.bool(Bool.or(b1, Cmp.is_ge(Word.cmp(n0, w2, b))))}, E.X.nil{}}}}}}}, En.T.words(1n+p, n0, Sd.Word.divmod.fin(p, n0, q, w2, b, Bool.or(b1, Cmp.is_ge(Word.cmp(n0, w2, b)))))}
      +gd0 = Cn.pick(G.us(t10), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t10), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t10), ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(G.us(t10), ns, 3n, ds, hg, {==})
      E.cn(ds, n, [W.A.d{p_t}, W.A.l{Sp.T.nat(n0)}, W.A.l{t12}, W.A.l{t7}, W.A.l{En.T.sign(n0, ts)}], En.T.words(1n+p, n0, Sd.Word.divmod.shl(p, n0, q, b, ts)), G.tm(t10, Con{n, ns}), E.X.run{Bk.Term.Let{Bk.Quan.Q0{}, t2, t11}, E.X.res(t1)}, hb, {==}, {==}, (Kit.both(K.Rn(ds, E.X.tm(t1, Bk.Term.Efq{}), E.X.res(t1)), C.Pl(E.X.res(t1)), E.Ev(ds, Bk.Term.Let{Bk.Quan.Q0{}, t2, t11}, E.X.res(t1)), E.ev(t1, True{}, ds, ((({==}, P.nat(n0)), (({==}, P.word(p, q)), (({==}, P.word(n0, w2)), (({==}, P.word(n0, b)), (({==}, ((({==}, P.bool(b1)), (({==}, ((({==}, ((({==}, P.nat(n0)), (({==}, P.word(n0, w2)), (({==}, P.word(n0, b)), Unit{}))), Ba.word_cmp(ds, Pm.Names.at(ns, 3n), gd3, n0, w2, b))), Unit{}), Ba.cmp_is_ge(ds, Pm.Names.at(ns, 2n), gd2, Word.cmp(n0, w2, b)))), Unit{})), Ba.bool_or(ds, Pm.Names.at(ns, 1n), gd1, b1, Cmp.is_ge(Word.cmp(n0, w2, b))))), Unit{}))))), sd_divmod_fin(ds, Pm.Names.at(ns, 0n), gd0, p, p_t, n0, q, w2, b, Bool.or(b1, Cmp.is_ge(Word.cmp(n0, w2, b)))))), r => p2 => (K.rn.step(ds, Bk.Term.Let{Bk.Quan.Q0{}, t2, t11}, E.X.tm(t1, Bk.Term.Efq{}), E.X.res(t1), (%{(%If.down0(p_t, t2, p_h) : {t3 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at2(ns), _}, Sp.T.nat(n0)}, t12}, t9}, t7}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), Sp.T.nat(n0)}, t9}, t7}}}} : Bk.Term}; %If.down0(Sp.T.nat(n0), t2, P.nat(n0)) : {t3 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at2(ns), El.Term.subst(El.Term.shift(p_t, 1n, 0n), [t2], 0n)}, _}, t12}, t9}, t7}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), _}, t9}, t7}}}} : Bk.Term}; %If.down0(t12, t2, P.word(p, q)) : {t3 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, App.Q24(ns, p_t, n0, w2), _}, t9}, t7}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t4, t9}, t7}}}} : Bk.Term}; %If.down0(t9, t2, P.word(n0, w2)) : {t3 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t6, _}, t7}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t4, _}, t7}}}} : Bk.Term}; %If.down0(t7, t2, P.word(n0, b)) : {t3 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t6, t8}, _}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t4, t8}, _}}}} : Bk.Term}; %If.down0(Sp.T.bool(b1), t2, P.bool(b1)) : {t3 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t6, t8}, t13}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t4, t8}, t13}}}} : Bk.Term}; {==}) : {El.Term.inst(t11, t2) == E.X.tm(t1, Bk.Term.Efq{}) : Bk.Term}} : {Some{El.Term.inst(t11, t2)} == Some{_} : Maybe<Bk.Term>}; {==}), r), p2)), Unit{}))

def sd_divmod(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sd_divmod{}}, n>, +n0: Nat, +m: Nat, +a: Word(m), +b: Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}, W.A.l{Sp.T.word(n0, b)}], En.T.words(m, n0, Sd.Word.divmod(n0, m, a, b))>:
  match g m a:
    case G.Good.mk{+ns, +hb, +hg} 0n WNil{}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sd_divmod{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.word(0n, a)}, W.A.l{Sp.T.word(n0, b)}], En.T.words(0n, n0, Sd.Word.divmod(n0, 0n, a, b)), G.tm(Pm.Prim.flt{Pm.Flt.sd_divmod{}}, Con{n, ns}), E.X.c2{Pm.Name.tuple(), tup.wnil(), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.n(n0), E.X.nil{}), Sp.T.word(n0, Word.zero(n0))}}, hb, {==}, {==}, (Ba.word_zero(ds, Pm.Names.at(ns, 0n), gd0, n0), Unit{}))
    case G.Good.mk{+ns, +hb, +hg} 1n++p1 WCon{+b2, +w3}:
      +t2 = Pm.Names.at(ns, 1n)
      +t1: Pm.Prim = Pm.Prim.flt{Pm.Flt.sd_divmod_rec{}}
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sd_divmod{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.word(1n+p1, a)}, W.A.l{Sp.T.word(n0, b)}], En.T.words(1n+p1, n0, Sd.Word.divmod(n0, 1n+p1, a, b)), G.tm(Pm.Prim.flt{Pm.Flt.sd_divmod{}}, Con{n, ns}), E.X.f{t2, E.X.dead{Sp.T.nat(p1), E.a2(E.n(n0), E.a1(E.b(b2), E.a2(E.w(n0, b), E.a1(E.X.f{n, E.a2(E.n(n0), E.a1(E.n(p1), E.a1(E.w(p1, w3), E.a2(E.w(n0, b), E.X.nil{})))), En.T.words(p1, n0, Sd.Word.divmod(n0, p1, w3, b))}, E.X.nil{}))))}, En.T.words(1n+p1, n0, Sd.Word.divmod.rec(p1, n0, b2, b, Sd.Word.divmod(n0, p1, w3, b)))}, hb, {==}, {==}, (sd_divmod(ds, n, g, n0, p1, w3, b), {\{G.Good.mk: +ns2 => hb2 => +hg2 => \{Tuple: +w1 => +w2 => (+gd02 = Cn.pick(G.us(t1), ns2, 0n, ds, hg2, {==}); +gd12 = Cn.pick(G.us(t1), ns2, 1n, ds, hg2, {==}); E.cn(ds, t2, [W.A.d{Sp.T.nat(p1)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(b2)}, W.A.l{Sp.T.word(n0, b)}, W.A.l{En.T.words(p1, n0, (w1, w2))}], En.T.words(1n+p1, n0, Sd.Word.divmod.rec(p1, n0, b2, b, (w1, w2))), G.tm(t1, Con{t2, ns2}), E.X.f{Pm.Names.at(ns2, 0n), E.X.dead{Sp.T.nat(p1), E.a2(E.n(n0), E.a1(E.w(p1, w1), E.a2(E.w(n0, b), E.a1(E.X.f{Pm.Names.at(ns2, 1n), E.a1(E.n(n0), E.a1(E.b(b2), E.a1(E.w(n0, w2), E.X.nil{}))), En.T.sign(n0, Word.shl.out(n0, b2, w2))}, E.X.nil{}))))}, En.T.words(1n+p1, n0, Sd.Word.divmod.shl(p1, n0, w1, b, Word.shl.out(n0, b2, w2)))}, hb2, {==}, {==}, (Dv.shl_out(ds, Pm.Names.at(ns2, 1n), G.i1(ds, Pm.Names.at(ns2, 1n), Pm.Prim.word_shl_out{}, Pm.Prim.word_shl_out_con{}, gd12, {==}), n0, b2, w2), sd_divmod_shl(ds, Pm.Names.at(ns2, 0n), gd02, p1, Sp.T.nat(p1), P.nat(p1), n0, w1, b, Word.shl.out(n0, b2, w2)), Unit{}))); \{}}; \{}} : @+g2: G.Good<ds, t1, t2> -> @qr2: Word(p1) & Word(n0) -> E.Cl<ds, t2, [W.A.d{Sp.T.nat(p1)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(b2)}, W.A.l{Sp.T.word(n0, b)}, W.A.l{En.T.words(p1, n0, qr2)}], En.T.words(1n+p1, n0, Sd.Word.divmod.rec(p1, n0, b2, b, qr2))>}(gd1, Sd.Word.divmod(n0, p1, w3, b)), Unit{}))

def real_div(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Te.flt.real_div(), n>, +m: Nat, +w: Nat, +s: Bool, +x: Fl.Float.Real<w>, +y: Fl.Float.Real<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.real(w, x)}, W.A.l{En.T.real(w, y)}], En.T.real(add.of3(w, m), Fl.Float.Real.div(m, w, s, x, y))>:
  match g x y:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Real{+b1, +w2, +q3} Fl.Float.Real{+b4, +w5, +q6}:
      +t9 = Pm.Names.at(ns, 6n)
      +t8 = Pm.Names.at(ns, 1n)
      +t7 = Fl.Float.offset()
      +t5: E.X = E.X.f{t8, E.a1(f.at(ns, w, m), E.a1(E.n(w), E.X.nil{})), Sp.T.nat(add.of3(w, m))}
      +t4 = G.us(Te.flt.real_div())
      +t1 = Sd.Word.cat(Nat.add(w, Nat.add(m, 2n)), w, Word.zero(Nat.add(w, Nat.add(m, 2n))), w2)
      +gd0 = Cn.pick(t4, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t4, ns, 1n, ds, hg, {==})
      +t6 = Ba.nat_add(ds, t8, gd1, Nat.add(w, Nat.add(m, 2n)), w)
      +t3 = Ba.nat_add(ds, t8, gd1, m, 2n)
      +t2 = Ba.nat_add(ds, t8, gd1, w, Nat.add(m, 2n))
      +gd2 = Cn.pick(t4, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t4, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t4, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t4, ns, 5n, ds, hg, {==})
      +gd6 = Cn.pick(t4, ns, 6n, ds, hg, {==})
      +gd7 = Cn.pick(t4, ns, 7n, ds, hg, {==})
      +gd8 = Cn.pick(t4, ns, 8n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.real(w, x)}, W.A.l{En.T.real(w, y)}], En.T.real(add.of3(w, m), Fl.Float.Real.div(m, w, s, x, y)), G.tm(Te.flt.real_div(), Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(t5, E.a2(E.n(w), E.a1(E.b(s), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a2(E.n(w), E.a1(t5, E.a1(E.X.f{Pm.Names.at(ns, 3n), E.a1(f.at(ns, w, m), E.X.dead{Sp.T.nat(w), E.a1(E.X.f{Pm.Names.at(ns, 4n), E.a1(f.at(ns, w, m), E.X.nil{}), Sp.T.word(Nat.add(w, Nat.add(m, 2n)), Word.zero(Nat.add(w, Nat.add(m, 2n))))}, E.a1(E.w(w, w2), E.X.nil{}))}), Sp.T.word(add.of3(w, m), t1)}, E.a2(E.w(w, w5), E.X.nil{})))), En.T.words(add.of3(w, m), w, Sd.Word.divmod(w, add.of3(w, m), t1, w5))}, E.a1(E.X.f{Pm.Names.at(ns, 5n), E.a1(E.X.f{t9, E.a1(E.X.f{t9, E.a1(E.u(q3), E.a1(E.u(q6), E.X.nil{})), Sp.T.u32(U32.sub(q3, q6))}, E.a1(E.X.f{Pm.Names.at(ns, 7n), E.a1(f.at(ns, w, m), E.X.nil{}), Sp.T.u32(U32.from_nat(Nat.add(w, Nat.add(m, 2n))))}, E.X.nil{})), Sp.T.u32(U32.sub(U32.sub(q3, q6), U32.from_nat(Nat.add(w, Nat.add(m, 2n)))))}, E.a1(E.X.f{Pm.Names.at(ns, 8n), E.X.nil{}, Sp.T.u32(t7)}, E.X.nil{})), Sp.T.u32(U32.add(U32.sub(U32.sub(q3, q6), U32.from_nat(Nat.add(w, Nat.add(m, 2n)))), t7))}, E.X.nil{}))))), En.T.real(add.of3(w, m), Fl.Float.Real.div.of(add.of3(w, m), w, s, Sd.Word.divmod(w, add.of3(w, m), t1, w5), U32.add(U32.sub(U32.sub(q3, q6), U32.from_nat(Nat.add(w, Nat.add(m, 2n)))), t7)))}, hb, {==}, {==}, (t3, t2, t6, t3, t2, t6, t3, t2, t3, t2, Ba.word_zero(ds, Pm.Names.at(ns, 4n), gd4, Nat.add(w, Nat.add(m, 2n))), sd_cat(ds, Pm.Names.at(ns, 3n), gd3, Nat.add(w, Nat.add(m, 2n)), w, Sp.T.nat(w), Word.zero(Nat.add(w, Nat.add(m, 2n))), w2), sd_divmod(ds, Pm.Names.at(ns, 2n), gd2, w, add.of3(w, m), t1, w5), Ba.u32_sub(ds, t9, gd6, q3, q6), t3, t2, Ba.u32_from_nat(ds, Pm.Names.at(ns, 7n), gd7, Nat.add(w, Nat.add(m, 2n))), Ba.u32_sub(ds, t9, gd6, U32.sub(q3, q6), U32.from_nat(Nat.add(w, Nat.add(m, 2n)))), offset(ds, Pm.Names.at(ns, 8n), gd8), Ba.u32_add(ds, Pm.Names.at(ns, 5n), gd5, U32.sub(U32.sub(q3, q6), U32.from_nat(Nat.add(w, Nat.add(m, 2n)))), t7), real_div_of(ds, Pm.Names.at(ns, 0n), gd0, add.of3(w, m), w, s, Sd.Word.divmod(w, add.of3(w, m), t1, w5), U32.add(U32.sub(U32.sub(q3, q6), U32.from_nat(Nat.add(w, Nat.add(m, 2n)))), t7)), Unit{}))

def div_of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.div_of{}}, n>, +m: Nat, +w: Nat, +s: Bool, +a: Fl.Float.Class<w>, +b: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b)>:
  match g a b:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.nan{+b1} Fl.Float.Class.nan{+b5}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.div_of{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), E.X.c1{Pm.Name.fl_class_nan(), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.b(b1), E.a1(E.b(b5), E.X.nil{})), Sp.T.bool(Bool.and(b1, b5))}}, hb, {==}, {==}, (Ba.bool_and(ds, Pm.Names.at(ns, 0n), gd0, b1, b5), Unit{}))
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1} Fl.Float.Class.inf{+b6}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1} Fl.Float.Class.zero{+b7}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1} Fl.Float.Class.num{+x8}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.nan{+b9}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), c1.fl_class_nan(b9), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.inf{+b10}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), E.X.c1{Pm.Name.fl_class_nan(), tup.true()}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.zero{+b11}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), c1.fl_class_inf(s), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2} Fl.Float.Class.num{+x12}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), c1.fl_class_inf(s), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.nan{+b13}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), c1.fl_class_nan(b13), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.inf{+b14}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), E.X.c1{Pm.Name.fl_class_zero(), E.b(s)}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.zero{+b15}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), E.X.c1{Pm.Name.fl_class_nan(), tup.true()}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3} Fl.Float.Class.num{+x16}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), E.X.c1{Pm.Name.fl_class_zero(), E.b(s)}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.num{+x4} Fl.Float.Class.nan{+b17}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), c1.fl_class_nan(b17), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.num{+x4} Fl.Float.Class.inf{+b18}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), E.X.c1{Pm.Name.fl_class_zero(), E.b(s)}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.num{+x4} Fl.Float.Class.zero{+b19}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), c1.fl_class_inf(s), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.num{+x4} Fl.Float.Class.num{+x20}:
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.div_of{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], class.of(w, m, s, a, b), tm.div_of(n, ns), E.X.c1{Pm.Name.fl_class_num(), E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(m), E.a2(E.n(w), E.a1(E.b(s), E.a1(E.X.v{En.T.real(w, x4)}, E.a1(E.X.v{En.T.real(w, x20)}, E.X.nil{}))))), En.T.real(add.of3(w, m), Fl.Float.Real.div(m, w, s, x4, x20))}}, hb, {==}, {==}, (En.real(w, x4), En.real(w, x20), real_div(ds, Pm.Names.at(ns, 1n), gd1, m, w, s, x4, x20), Unit{}))

def div_class(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.div_class{}}, n>, +m: Nat, +w: Nat, +a: Fl.Float.Class<w>, +b: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], En.T.class(add.of3(w, m), Fl.Float.div.class(m, w, a, b))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t4 = Pm.Names.at(ns, 2n)
      +t3: Pm.Prim = Pm.Prim.flt{Pm.Flt.div_class{}}
      +t2 = Fl.Float.Class.sign(w, b)
      +t1 = Fl.Float.Class.sign(w, a)
      +gd0 = Cn.pick(G.us(t3), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t3), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t3), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], En.T.class(add.of3(w, m), Fl.Float.div.class(m, w, a, b)), G.tm(t3, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(w), E.a2(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.f{t4, E.X.dead{Sp.T.nat(w), E.a1(E.X.v{En.T.class(w, a)}, E.X.nil{})}, Sp.T.bool(t1)}, E.a1(E.X.f{t4, E.X.dead{Sp.T.nat(w), E.a1(E.X.v{En.T.class(w, b)}, E.X.nil{})}, Sp.T.bool(t2)}, E.X.nil{})), Sp.T.bool(Bool.xor(t1, t2))}, E.a1(E.X.v{En.T.class(w, a)}, E.a1(E.X.v{En.T.class(w, b)}, E.X.nil{}))))), En.T.class(add.of3(w, m), Fl.Float.div.of(m, w, Bool.xor(t1, t2), a, b))}, hb, {==}, {==}, (En.class(w, a), class_sign(ds, t4, gd2, w, Sp.T.nat(w), a), En.class(w, b), class_sign(ds, t4, gd2, w, Sp.T.nat(w), b), Ba.bool_xor(ds, Pm.Names.at(ns, 1n), gd1, t1, t2), En.class(w, a), En.class(w, b), div_of(ds, Pm.Names.at(ns, 0n), gd0, m, w, Bool.xor(t1, t2), a, b), Unit{}))

def div(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.div{}}, n>, +m: Nat, +e: Nat, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}, W.A.l{Te.word.width(m, e, b)}], En.T.out(Fl.Float.width(m, e), Fl.Float.div(m, e, a, b))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t3 = G.us(Pm.Prim.flt{Pm.Flt.div{}})
      +t2 = Pm.Names.at(ns, 1n)
      +t1 = Fl.Float.div.class(m, Nat.add(m, 1n), Fl.Float.classify(m, e, a), Fl.Float.classify(m, e, b))
      +gd0 = Cn.pick(t3, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t3, ns, 1n, ds, hg, {==})
      +t4 = Ba.nat_add(ds, t2, gd1, m, 1n)
      +gd2 = Cn.pick(t3, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t3, ns, 3n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}, W.A.l{Te.word.width(m, e, b)}], En.T.out(Fl.Float.width(m, e), Fl.Float.div(m, e, a, b)), G.tm(Pm.Prim.flt{Pm.Flt.div{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a2(E.X.f{t2, E.a1(E.X.f{t2, E.a1(f.a1(ns, m), E.a1(E.X.f{t2, E.a1(E.n(m), E.a1(E.n(2n), E.X.nil{})), Sp.T.nat(Nat.add(m, 2n))}, E.X.nil{})), Sp.T.nat(Nat.add(Nat.add(m, 1n), Nat.add(m, 2n)))}, E.a1(f.a1(ns, m), E.X.nil{})), Sp.T.nat(Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 2n)), Nat.add(m, 1n)))}, E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a2(E.n(m), E.a2(f.a1(ns, m), E.a2(f.a2(ns, m, e, a), E.a2(f.a2(ns, m, e, b), E.X.nil{})))), En.T.class(Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 2n)), Nat.add(m, 1n)), t1)}, E.X.nil{})))), En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 2n)), Nat.add(m, 1n)), t1))}, hb, {==}, {==}, (t4, Ba.nat_add(ds, t2, gd1, m, 2n), Ba.nat_add(ds, t2, gd1, Nat.add(m, 1n), Nat.add(m, 2n)), t4, Ba.nat_add(ds, t2, gd1, Nat.add(Nat.add(m, 1n), Nat.add(m, 2n)), Nat.add(m, 1n)), t4, classify(ds, Pm.Names.at(ns, 3n), gd3, m, e, a), classify(ds, Pm.Names.at(ns, 3n), gd3, m, e, b), div_class(ds, Pm.Names.at(ns, 2n), gd2, m, Nat.add(m, 1n), Fl.Float.classify(m, e, a), Fl.Float.classify(m, e, b)), class_round(ds, Pm.Names.at(ns, 0n), gd0, m, e, Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 2n)), Nat.add(m, 1n)), t1), Unit{}))

def f32_div(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_div{}}, n>, +x: Word(32n), +y: Word(32n)) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, x)}, W.A.l{Sp.T.word(32n, y)}], Sp.T.word(32n, F32.Float32.div(x, y))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_div{}}
      +t1 = Fl.Float.div(23n, 8n, x, y)
      +gd0 = Cn.pick(G.us(t2), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t2), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, x)}, W.A.l{Sp.T.word(32n, y)}], Sp.T.word(32n, F32.Float32.div(x, y)), G.tm(t2, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(23n), E.a2(E.n(8n), E.a1(E.w(32n, x), E.a1(E.w(32n, y), E.X.nil{})))), En.T.out(Fl.Float.width(23n, 8n), t1)}, E.X.nil{}), Sp.T.word(32n, F32.Float32.out(t1))}, hb, {==}, {==}, (div(ds, Pm.Names.at(ns, 1n), gd1, 23n, 8n, x, y), f32_out(ds, Pm.Names.at(ns, 0n), gd0, t1), Unit{}))

def real_sqrt_of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.real_sqrt_of{}}, n>, +n0: Nat, rt: Word(n0) & Word(n0), +q: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{En.T.words(n0, n0, rt)}, W.A.l{Sp.T.u32(q)}], En.T.real(n0, Fl.Float.Real.sqrt.of(n0, rt, q))>:
  match g rt:
    case G.Good.mk{+ns, +hb, +hg} Tuple{+w1, +w2}:
      +t2 = Sd.Word.is_zero(n0, w2)
      +t1: Pm.Prim = Pm.Prim.flt{Pm.Flt.real_sqrt_of{}}
      +gd0 = Cn.pick(G.us(t1), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t1), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(G.us(t1), ns, 2n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{En.T.words(n0, n0, rt)}, W.A.l{Sp.T.u32(q)}], En.T.real(n0, Fl.Float.Real.sqrt.of(n0, rt, q)), G.tm(t1, Con{n, ns}), E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{tup.k(), E.X.tup{E.X.f{Pm.Names.at(ns, 0n), E.a1(E.n(n0), E.a1(E.w(n0, w1), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a2(E.n(n0), E.a1(E.w(n0, w2), E.X.nil{})), Sp.T.bool(t2)}, E.X.nil{}), Sp.T.bool(Bool.not(t2))}, E.X.nil{}))), Sp.T.word(n0, Fl.Float.jam(n0, w1, Bool.not(t2)))}, E.X.tup{E.u(q), E.k(Pg.Program.name.unit())}}}}, hb, {==}, {==}, (sd_is_zero(ds, Pm.Names.at(ns, 2n), gd2, n0, w2), Ba.bool_not(ds, Pm.Names.at(ns, 1n), gd1, t2), jam(ds, Pm.Names.at(ns, 0n), gd0, n0, w1, Bool.not(t2)), Unit{}))

def isqrt_step(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.isqrt_step{}}, n>, +n0: Nat, +b0: Bool, +b1: Bool, rt: Word(n0) & Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(b0)}, W.A.l{Sp.T.bool(b1)}, W.A.l{En.T.words(n0, n0, rt)}], En.T.words(n0, n0, Fl.Float.isqrt.step(n0, b0, b1, rt))>:
  match g rt:
    case G.Good.mk{+ns, +hb, +hg} Tuple{+w1, +w2}:
      +t33: Bk.Term = Bk.Term.Let{Bk.Quan.Q2{}, App.true(ns, n0, w1), Let.App(ns, n0, w1)}
      -t32 = App.Q18(ns, n0, w1, b0, b1, w2)
      -t31 = App.of2(ns, n0, b0, b1, w2, w1)
      +t21 = Sp.T.word(n0, w1)
      +t20 = put.of2(n0, w1)
      +t19 = Pm.Names.at(ns, 0n)
      -t18: Bk.Term = Bk.Term.Var{0n}
      +t16 = is_ge.of2(n0, b0, b1, w2, w1)
      +t14 = G.us(Pm.Prim.flt{Pm.Flt.isqrt_step{}})
      +t13: Bk.Term = Bk.Term.Ref{Pm.Name.word()}
      +t12 = pair.tuple(ns, n0, w1, b0, b1, w2)
      -t11: Bk.Term = Bk.Term.Lab{Pm.Name.tuple()}
      +t9 = Let.at9(ns, n0, b0, b1, w2, w1)
      +t6 = put.of3(n0, b0, b1, w2)
      +t27 = E.a1(E.n(n0), E.a1(E.w(n0, t6), E.a1(E.w(n0, t20), E.X.nil{})))
      +t3 = word.of22(n0, w1)
      -t34 = El.Term.shift(t3, 1n, 0n)
      -t24 = El.Term.inst(t9, t3)
      -t10 = El.Term.subst(Te.shift.nat(n0), [t3], 1n)
      -t28: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t10}, t18}
      -t22: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, t13, t10}}, t18}
      +t2 = word.of2(n0, b0, b1, w2)
      -t25 = El.Term.shift(t2, 2n, 0n)
      -t23 = El.Term.subst(shift.nat2(n0), [t2], 2n)
      -t15 = El.Term.shift(t2, 1n, 0n)
      -t8: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), El.Term.subst(Te.shift.nat(n0), [t2], 1n)}, t15}, t18}}
      -t4 = El.Term.inst(t33, t2)
      +t1 = Sp.T.bool(t16)
      -t30 = El.Term.inst(t12, t1)
      -t7 = El.Term.subst(shift.nat(n0), [t1], 0n)
      -t29: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t7}, t1}
      -t26: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), t7}
      -t17: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, t29, El.Term.subst(shift.word(n0, w1), [t1], 0n)}
      -t5: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, t13, t7}}, t1}
      +gd0 = Cn.pick(t14, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t14, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t14, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t14, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t14, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t14, ns, 5n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.bool(b0)}, W.A.l{Sp.T.bool(b1)}, W.A.l{En.T.words(n0, n0, rt)}], En.T.words(n0, n0, Fl.Float.isqrt.step(n0, b0, b1, rt)), G.tm(Pm.Prim.flt{Pm.Flt.isqrt_step{}}, Con{n, ns}), E.X.let{Bk.Quan.Q2{}, E.X.f{t19, E.a1(E.n(n0), E.a1(E.b(b0), E.a1(E.X.f{t19, E.a1(E.n(n0), E.a1(E.b(b1), E.a1(E.w(n0, w2), E.X.nil{}))), Sp.T.word(n0, Word.shl.put(n0, b1, w2))}, E.X.nil{}))), t2}, t33, E.X.let{Bk.Quan.Q2{}, E.X.f{t19, E.a1(E.n(n0), E.a1(tup.true(), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.n(n0), E.a1(E.w(n0, w1), E.X.nil{})), Sp.T.word(n0, Word.shl(n0, w1))}, E.X.nil{}))), t3}, t9, E.X.let{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 2n), E.a1(E.X.f{Pm.Names.at(ns, 3n), t27, Sp.T.cmp(Word.cmp(n0, t6, t20))}, E.X.nil{}), t1}, t12, E.X.c2{Pm.Name.tuple(), E.X.f{t19, E.a1(E.n(n0), E.a1(E.b(t16), E.a1(E.w(n0, w1), E.X.nil{}))), Sp.T.word(n0, Word.shl.put(n0, t16, w1))}, E.X.f{Pm.Names.at(ns, 4n), E.X.dead{Bk.Term.App{Bk.Quan.Q1{}, t13, Sp.T.nat(n0)}, E.a1(E.b(t16), E.a1(E.X.f{Pm.Names.at(ns, 5n), t27, Sp.T.word(n0, Word.sub(n0, t6, t20))}, E.a1(E.w(n0, t6), E.X.nil{})))}, Sp.T.word(n0, Bool.pick(Word(n0), t16, Word.sub(n0, t6, t20), t6))}}}}}, hb, {==}, {==}, (Ba.word_shl_put(ds, t19, gd0, n0, b1, w2), Ba.word_shl_put(ds, t19, gd0, n0, b0, Word.shl.put(n0, b1, w2)), %If.down0(Sp.T.nat(n0), t2, P.nat(n0)) : {t4 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, E.pair(Lab.true(), Te.Lab.unit())}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}, t21}}, t9} : Bk.Term}; %If.down0(t21, t2, P.word(n0, w1)) : {t4 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), El.Term.subst(shift.nat(n0), [t2], 0n)}, E.pair(Lab.true(), Te.Lab.unit())}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), El.Term.subst(shift.nat(n0), [t2], 0n)}, _}}, t9} : Bk.Term}; %If.down(Sp.T.nat(n0), t2, 1n, P.nat(n0)) : {t4 == Bk.Term.Let{Bk.Quan.Q2{}, t31, Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), _}, t15}, t18}}, pair.Lab(ns, n0, w1, b0, b1, w2)}} : Bk.Term}; %If.down(Sp.T.nat(n0), t2, 2n, P.nat(n0)) : {t4 == Bk.Term.Let{Bk.Quan.Q2{}, t31, Bk.Term.Let{Bk.Quan.Q2{}, t8, E.pair(t11, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, t18}, El.Term.shift(t21, 2n, 0n)}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, t13, _}}, t18}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), _}, t25}, Bk.Term.Var{1n}}}, t25}, Te.Lab.unit())))}} : Bk.Term}; %If.down(t21, t2, 2n, P.word(n0, w1)) : {t4 == Bk.Term.Let{Bk.Quan.Q2{}, t31, Bk.Term.Let{Bk.Quan.Q2{}, t8, E.pair(t11, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t23}, t18}, _}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, t13, t23}}, t18}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), t23}, t25}, Bk.Term.Var{1n}}}, t25}, Te.Lab.unit())))}} : Bk.Term}; {==}, Ba.word_shl(ds, Pm.Names.at(ns, 1n), gd1, n0, w1), Ba.word_shl_put(ds, t19, gd0, n0, True{}, Word.shl(n0, w1)), %If.down0(Sp.T.nat(n0), t3, P.nat(n0)) : {t24 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), _}, t2}, t3}}, t12} : Bk.Term}; %If.down0(t2, t3, P.word(n0, t6)) : {t24 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at5(ns), El.Term.subst(shift.nat(n0), [t3], 0n)}, _}, t3}}, t12} : Bk.Term}; %If.down(Sp.T.nat(n0), t3, 1n, P.nat(n0)) : {t24 == Bk.Term.Let{Bk.Quan.Q2{}, t32, E.pair(t11, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, t18}, shift.word(n0, w1)}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, t13, _}}, t18}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), _}, t15}, t34}}, t15}, Te.Lab.unit())))} : Bk.Term}; %If.down(t21, t3, 1n, P.word(n0, w1)) : {t24 == Bk.Term.Let{Bk.Quan.Q2{}, t32, E.pair(t11, E.pair(Bk.Term.App{Bk.Quan.Q1{}, t28, _}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t22, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), t10}, t15}, t34}}, t15}, Te.Lab.unit())))} : Bk.Term}; %If.down(t2, t3, 1n, P.word(n0, t6)) : {t24 == Bk.Term.Let{Bk.Quan.Q2{}, t32, E.pair(t11, E.pair(Bk.Term.App{Bk.Quan.Q1{}, t28, El.Term.subst(El.Term.shift(t21, 2n, 0n), [t3], 1n)}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t22, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), t10}, _}, t34}}, _}, Te.Lab.unit())))} : Bk.Term}; {==}, Ba.word_cmp(ds, Pm.Names.at(ns, 3n), gd3, n0, t6, t20), Ba.cmp_is_ge(ds, Pm.Names.at(ns, 2n), gd2, Word.cmp(n0, t6, t20)), %If.down0(Sp.T.nat(n0), t1, P.nat(n0)) : {t30 == E.pair(t11, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, t1}, t21}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at3(ns), Bk.Term.App{Bk.Quan.Q1{}, t13, _}}, t1}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at(ns), _}, t2}, t3}}, t2}, Te.Lab.unit()))) : Bk.Term}; %If.down0(t21, t1, P.word(n0, w1)) : {t30 == E.pair(t11, E.pair(Bk.Term.App{Bk.Quan.Q1{}, t29, _}, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t26, t2}, t3}}, t2}, Te.Lab.unit()))) : Bk.Term}; %If.down0(t2, t1, P.word(n0, t6)) : {t30 == E.pair(t11, E.pair(t17, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t26, _}, t3}}, _}, Te.Lab.unit()))) : Bk.Term}; %If.down0(t3, t1, P.word(n0, t20)) : {t30 == E.pair(t11, E.pair(t17, E.pair(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t26, El.Term.subst(t15, [t1], 0n)}, _}}, El.Term.subst(t15, [t1], 0n)}, Te.Lab.unit()))) : Bk.Term}; {==}, Ba.word_shl_put(ds, t19, gd0, n0, t16, w1), Ba.word_sub(ds, Pm.Names.at(ns, 5n), gd5, n0, t6, t20), Ba.pick_word(ds, Pm.Names.at(ns, 4n), gd4, Bk.Term.App{Bk.Quan.Q1{}, t13, Sp.T.nat(n0)}, n0, t16, Word.sub(n0, t6, t20), t6), Unit{}))

def isqrt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.isqrt{}}, n>, +k: Nat, +n0: Nat, +x: Word(Nat.double(k))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(k)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(Nat.double(k), x)}], En.T.words(n0, n0, Fl.Float.isqrt(k, n0, x))>:
  match g k x:
    case G.Good.mk{+ns, +hb, +hg} 0n WNil{}:
      +t1: E.X = E.X.f{Pm.Names.at(ns, 0n), E.a1(E.n(n0), E.X.nil{}), Sp.T.word(n0, Word.zero(n0))}
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.isqrt{}}), ns, 0n, ds, hg, {==})
      +t2 = Ba.word_zero(ds, Pm.Names.at(ns, 0n), gd0, n0)
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(Nat.double(0n), x)}], En.T.words(n0, n0, Fl.Float.isqrt(0n, n0, x)), G.tm(Pm.Prim.flt{Pm.Flt.isqrt{}}, Con{n, ns}), E.X.c2{Pm.Name.tuple(), t1, t1}, hb, {==}, {==}, (t2, t2, Unit{}))
    case G.Good.mk{+ns, +hb, +hg} 1n++p1 WCon{+b2, WCon{+b4, +w5}}:
      +gd1 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.isqrt{}}), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(Nat.double(1n+p1), x)}], En.T.words(n0, n0, Fl.Float.isqrt(1n+p1, n0, x)), G.tm(Pm.Prim.flt{Pm.Flt.isqrt{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(n0), E.a1(E.b(b2), E.a1(E.b(b4), E.a1(E.X.f{n, E.a1(E.n(p1), E.a2(E.n(n0), E.a1(E.w(Nat.double(p1), w5), E.X.nil{}))), En.T.words(n0, n0, Fl.Float.isqrt(p1, n0, w5))}, E.X.nil{})))), En.T.words(n0, n0, Fl.Float.isqrt.step(n0, b2, b4, Fl.Float.isqrt(p1, n0, w5)))}, hb, {==}, {==}, (isqrt(ds, n, g, p1, n0, w5), isqrt_step(ds, Pm.Names.at(ns, 1n), gd1, n0, b2, b4, Fl.Float.isqrt(p1, n0, w5)), Unit{}))

def real_sqrt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.real_sqrt{}}, n>, +m: Nat, +w: Nat, +g0: Word(w), +q: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.word(w, g0)}, W.A.l{Sp.T.u32(q)}], En.T.real(add.of4(w, m), Fl.Float.Real.sqrt(m, w, g0, q))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      -t48: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, App.at12(ns, w, m), App.Ref(ns)}
      -t46 = El.Term.subst(shift.nat2(w), [nat.of2(w, m)], 2n)
      -t45 = subst.of22(w, m, q)
      +t44 = Pm.Names.at(ns, 1n)
      -t43 = subst.cat(w, m, g0)
      -t41: Bk.Term = Bk.Term.Var{0n}
      -t40 = App.Q14(ns, q, w, m)
      +t32 = pick.of2(w, m, q, g0)
      +t30 = Sd.Word.cat(Nat.add(w, Nat.add(m, 3n)), w, Word.zero(Nat.add(w, Nat.add(m, 3n))), g0)
      +t29 = Fl.Float.offset()
      +t28 = Pm.Names.at(ns, 17n)
      +t27 = resize.cat(w, m, g0)
      +t47 = E.a1(E.w(double.of2(w, m), t27), E.X.nil{})
      -t26 = inst.Let(ns, w, m, g0, q)
      +t24 = Sp.T.word(w, g0)
      -t22 = subst.of2(w, m, q)
      +t20 = App.of22(ns, w, m, q)
      +t18 = P.nat(Nat.add(w, Nat.add(m, 3n)))
      +t16 = Ref.base_nat_double()
      +t14 = Pm.Names.at(ns, 0n)
      -t13 = shift.of2(w, m)
      -t12: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), El.Term.subst(Te.shift.u32(q), [nat.of2(w, m)], 0n)}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), nat.of2(w, m)}}
      +t11: Bk.Term = Bk.Term.Ref{Pm.Name.word()}
      +t36: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, t11, Bk.Term.App{Bk.Quan.Q1{}, t16, nat.of2(w, m)}}
      -t21: Bk.Term = Bk.Term.App{Bk.Quan.Q0{}, Ref.at14(ns), Bk.Term.App{Bk.Quan.Q1{}, t11, Bk.Term.App{Bk.Quan.Q1{}, t16, t43}}}
      +t10: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, App.App(ns, w, m), App.at17(ns, q, w, m)}
      +t9 = is_ne.of2(q, w, m)
      +t7 = word.cat(w, m, g0)
      -t49 = El.Term.inst(t20, t7)
      -t19: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at15(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t43}}, t7}
      +t6 = E.n(Nat.add(w, Nat.add(m, 3n)))
      +t37: E.X = E.X.f{t14, E.a1(t6, E.a1(E.n(2n), E.X.nil{})), Sp.T.nat(add.of4(w, m))}
      +t35: E.X = E.X.f{Pm.Names.at(ns, 8n), E.a1(t6, E.X.nil{}), Sp.T.nat(double.of2(w, m))}
      -t4: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t43}, Sp.T.nat(2n)}
      -t31: Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at13(ns), t43}, t4}
      +t3 = bool.of2(q, w, m)
      -t25 = El.Term.shift(t3, 1n, 0n)
      -t23 = El.Term.subst(t13, [t3], 1n)
      -t33: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t23}, Sp.T.nat(2n)}
      -t17: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, App.Q16(ns, w, m, q), Bk.Term.App{Bk.Quan.Q1{}, App.Q111(ns, w, m, q), El.Term.subst(shift.word(w, g0), [t3], 0n)}}
      +t2: Bk.Term = Bk.Term.Let{Bk.Quan.Q2{}, App.Q15(ns, q), Bk.Term.Let{Bk.Quan.Q2{}, App.at5(ns), Bk.Term.Let{Bk.Quan.Q2{}, App.at7(ns, w, g0), App.at14(ns)}}}
      -t38 = El.Term.inst(t2, nat.of2(w, m))
      +t1 = sub.of2(q, w, m)
      -t50: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), Sp.T.u32(t1)}
      -t42 = El.Term.subst(Te.shift.nat(w), [Sp.T.u32(t1)], 1n)
      -t15 = El.Term.inst(Let.Let(ns, w, m, g0), Sp.T.u32(t1))
      -t8: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), t22}, t42}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), t22}}
      -t5: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t22}, t42}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t22}}
      +gd0 = Cn.pick(us.flt(), ns, 0n, ds, hg, {==})
      +t39 = Ba.nat_add(ds, t14, gd0, Nat.add(w, Nat.add(m, 3n)), 2n)
      +gd1 = Cn.pick(us.flt(), ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(us.flt(), ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(us.flt(), ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(us.flt(), ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(us.flt(), ns, 5n, ds, hg, {==})
      +gd6 = Cn.pick(us.flt(), ns, 6n, ds, hg, {==})
      +gd7 = Cn.pick(us.flt(), ns, 7n, ds, hg, {==})
      +gd8 = Cn.pick(us.flt(), ns, 8n, ds, hg, {==})
      +t34 = Ba.nat_double(ds, Pm.Names.at(ns, 8n), gd8, Nat.add(w, Nat.add(m, 3n)))
      +gd9 = Cn.pick(us.flt(), ns, 9n, ds, hg, {==})
      +gd10 = Cn.pick(us.flt(), ns, 10n, ds, hg, {==})
      +gd11 = Cn.pick(us.flt(), ns, 11n, ds, hg, {==})
      +gd12 = Cn.pick(us.flt(), ns, 12n, ds, hg, {==})
      +gd13 = Cn.pick(us.flt(), ns, 13n, ds, hg, {==})
      +gd14 = Cn.pick(us.flt(), ns, 14n, ds, hg, {==})
      +gd15 = Cn.pick(us.flt(), ns, 15n, ds, hg, {==})
      +gd16 = Cn.pick(us.flt(), ns, 16n, ds, hg, {==})
      +gd17 = Cn.pick(us.flt(), ns, 17n, ds, hg, {==})
      +gd18 = Cn.pick(us.flt(), ns, 18n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{t24}, W.A.l{Sp.T.u32(q)}], En.T.real(add.of4(w, m), Fl.Float.Real.sqrt(m, w, g0, q)), G.tm(Pm.Prim.flt{Pm.Flt.real_sqrt{}}, Con{n, ns}), E.X.let{Bk.Quan.Q2{}, E.X.f{t14, E.a1(E.n(w), E.a1(E.X.f{t14, E.a1(E.n(m), E.a1(E.n(3n), E.X.nil{})), Sp.T.nat(Nat.add(m, 3n))}, E.X.nil{})), nat.of2(w, m)}, t2, E.X.let{Bk.Quan.Q2{}, E.X.f{t44, E.a1(E.u(q), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a1(t6, E.X.nil{}), Sp.T.u32(U32.from_nat(Nat.add(w, Nat.add(m, 3n))))}, E.X.nil{})), Sp.T.u32(t1)}, Let.Let(ns, w, m, g0), E.X.let{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 3n), E.a1(E.X.f{Pm.Names.at(ns, 4n), E.a1(E.u(t1), E.a1(E.X.f{Pm.Names.at(ns, 5n), E.X.nil{}, Sp.T.u32(1)}, E.X.nil{})), Sp.T.u32(U32.and(t1, 1))}, E.a1(E.X.f{Pm.Names.at(ns, 6n), E.X.nil{}, Sp.T.u32(0)}, E.X.nil{})), t3}, Bk.Term.Let{Bk.Quan.Q2{}, App.at2(ns, w, m, g0), t10}, E.X.let{Bk.Quan.Q2{}, E.X.f{Pm.Names.at(ns, 7n), E.a1(E.X.f{t14, E.a1(t6, E.a1(E.n(w), E.X.nil{})), Sp.T.nat(Nat.add(Nat.add(w, Nat.add(m, 3n)), w))}, E.a1(t35, E.a1(E.X.f{Pm.Names.at(ns, 9n), E.a1(t6, E.X.dead{Sp.T.nat(w), E.a1(E.X.f{Pm.Names.at(ns, 10n), E.a1(t6, E.X.nil{}), Sp.T.word(Nat.add(w, Nat.add(m, 3n)), Word.zero(Nat.add(w, Nat.add(m, 3n))))}, E.a1(E.w(w, g0), E.X.nil{}))}), Sp.T.word(Nat.add(Nat.add(w, Nat.add(m, 3n)), w), t30)}, E.X.nil{}))), t7}, t20, E.X.f{Pm.Names.at(ns, 11n), E.a2(t37, E.a1(E.X.f{Pm.Names.at(ns, 12n), E.a1(t6, E.a2(t37, E.a1(E.X.f{Pm.Names.at(ns, 13n), E.X.dead{t36, E.a1(E.b(t9), E.a1(E.X.f{Pm.Names.at(ns, 14n), E.a1(t35, t47), Sp.T.word(double.of2(w, m), Word.shl(double.of2(w, m), t27))}, t47))}, Sp.T.word(double.of2(w, m), t32)}, E.X.nil{}))), En.T.words(add.of4(w, m), add.of4(w, m), Fl.Float.isqrt(Nat.add(w, Nat.add(m, 3n)), add.of4(w, m), t32))}, E.a1(E.X.f{Pm.Names.at(ns, 15n), E.a1(E.X.f{Pm.Names.at(ns, 16n), E.a1(E.X.f{t44, E.a1(E.u(t1), E.a1(E.X.f{t28, E.a1(E.b(t9), E.X.nil{}), Sp.T.u32(Bool.to_u32(t9))}, E.X.nil{})), Sp.T.u32(U32.sub(t1, Bool.to_u32(t9)))}, E.a1(E.X.f{Pm.Names.at(ns, 18n), E.X.nil{}, Sp.T.u32(t29)}, E.X.nil{})), Sp.T.u32(U32.add(U32.sub(t1, Bool.to_u32(t9)), t29))}, E.X.nil{}), Sp.T.u32(U32.shr(U32.add(U32.sub(t1, Bool.to_u32(t9)), t29)))}, E.X.nil{}))), En.T.real(add.of4(w, m), Fl.Float.Real.sqrt.of(add.of4(w, m), Fl.Float.isqrt(Nat.add(w, Nat.add(m, 3n)), add.of4(w, m), t32), U32.shr(U32.add(U32.sub(t1, Bool.to_u32(t9)), t29))))}}}}}, hb, {==}, {==}, (Ba.nat_add(ds, t14, gd0, m, 3n), Ba.nat_add(ds, t14, gd0, w, Nat.add(m, 3n)), %If.down0(Sp.T.u32(q), nat.of2(w, m), P.u32(q)) : {t38 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at9(ns), nat.of2(w, m)}}, Let.Let(ns, w, m, g0)} : Bk.Term}; %If.down(Sp.T.nat(w), nat.of2(w, m), 2n, P.nat(w)) : {t38 == Bk.Term.Let{Bk.Quan.Q2{}, t12, Bk.Term.Let{Bk.Quan.Q2{}, App.at5(ns), Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t13}, _}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t13}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), t13}, _}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), t13}}, El.Term.shift(t24, 2n, 0n)}}, t48}}} : Bk.Term}; %If.down(t24, nat.of2(w, m), 2n, P.word(w, g0)) : {t38 == Bk.Term.Let{Bk.Quan.Q2{}, t12, Bk.Term.Let{Bk.Quan.Q2{}, App.at5(ns), Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t13}, t46}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t13}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), t13}, t46}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), t13}}, _}}, t48}}} : Bk.Term}; {==}, Ba.u32_from_nat(ds, Pm.Names.at(ns, 2n), gd2, Nat.add(w, Nat.add(m, 3n))), Ba.u32_sub(ds, t44, gd1, q, U32.from_nat(Nat.add(w, Nat.add(m, 3n)))), %If.down(nat.of2(w, m), Sp.T.u32(t1), 1n, t18) : {t15 == Bk.Term.Let{Bk.Quan.Q2{}, t40, Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, shift.nat(w)}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), _}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), _}, shift.nat(w)}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), _}}, shift.word(w, g0)}}, t10}} : Bk.Term}; %If.down(Sp.T.nat(w), Sp.T.u32(t1), 1n, P.nat(w)) : {t15 == Bk.Term.Let{Bk.Quan.Q2{}, t40, Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t22}, _}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t22}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), t22}, _}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), t22}}, shift.word(w, g0)}}, t10}} : Bk.Term}; %If.down(t24, Sp.T.u32(t1), 1n, P.word(w, g0)) : {t15 == Bk.Term.Let{Bk.Quan.Q2{}, t40, Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, t8, _}}, t10}} : Bk.Term}; %If.down(nat.of2(w, m), Sp.T.u32(t1), 2n, t18) : {t15 == Bk.Term.Let{Bk.Quan.Q2{}, t40, Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, t5, Bk.Term.App{Bk.Quan.Q1{}, t8, El.Term.subst(El.Term.shift(t24, 2n, 0n), [Sp.T.u32(t1)], 1n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, Sp.T.nat(2n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at13(ns), _}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, Sp.T.nat(2n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at14(ns), Bk.Term.App{Bk.Quan.Q1{}, t11, Bk.Term.App{Bk.Quan.Q1{}, t16, _}}}, Bk.Term.Var{1n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at15(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), _}}, t41}}, t41}}}, App.at17(ns, q, w, m)}}} : Bk.Term}; {==}, Ba.u32_lit1(ds, Pm.Names.at(ns, 5n), gd5), Ba.u32_and(ds, Pm.Names.at(ns, 4n), gd4, t1, 1), U.lit0(ds, Pm.Names.at(ns, 6n), G.i0(ds, Pm.Names.at(ns, 6n), Pm.Prim.u32_lit0{}, gd6, {==})), U.is_ne(ds, Pm.Names.at(ns, 3n), G.i3(ds, Pm.Names.at(ns, 3n), Pm.Prim.u32_is_ne{}, Pm.Prim.bool_not{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}, gd3, {==}), U32.and(t1, 1), 0), %If.down0(nat.of2(w, m), t3, t18) : {t26 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, Sp.T.nat(w)}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), _}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), _}, Sp.T.nat(w)}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), _}}, t24}}, t20} : Bk.Term}; %If.down0(Sp.T.nat(w), t3, P.nat(w)) : {t26 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at11(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), t45}, _}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t45}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at6(ns), t45}, _}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at10(ns), t45}}, t24}}, t20} : Bk.Term}; %If.down0(t24, t3, P.word(w, g0)) : {t26 == Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, App.Q16(ns, w, m, q), Bk.Term.App{Bk.Quan.Q1{}, App.Q111(ns, w, m, q), _}}, t20} : Bk.Term}; %If.down(nat.of2(w, m), t3, 1n, t18) : {t26 == Bk.Term.Let{Bk.Quan.Q2{}, t17, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, Sp.T.nat(2n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at13(ns), _}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, Sp.T.nat(2n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at14(ns), Bk.Term.App{Bk.Quan.Q1{}, t11, Bk.Term.App{Bk.Quan.Q1{}, t16, _}}}, t25}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at15(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), _}}, t41}}, t41}}}, App.at16(ns, q, w, m)}} : Bk.Term}; %If.down(Sp.T.u32(t1), t3, 1n, P.u32(t1)) : {t26 == Bk.Term.Let{Bk.Quan.Q2{}, t17, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), t33}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at13(ns), t23}, t33}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at14(ns), Bk.Term.App{Bk.Quan.Q1{}, t11, Bk.Term.App{Bk.Quan.Q1{}, t16, t23}}}, t25}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at15(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), t23}}, t41}}, t41}}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at16(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at17(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{t28}, t25}}}, Ref.at18(ns)}}}} : Bk.Term}; {==}, Ba.nat_add(ds, t14, gd0, Nat.add(w, Nat.add(m, 3n)), w), t34, Ba.word_zero(ds, Pm.Names.at(ns, 10n), gd10, Nat.add(w, Nat.add(m, 3n))), sd_cat(ds, Pm.Names.at(ns, 9n), gd9, Nat.add(w, Nat.add(m, 3n)), w, Sp.T.nat(w), Word.zero(Nat.add(w, Nat.add(m, 3n))), g0), sd_resize(ds, Pm.Names.at(ns, 7n), gd7, Nat.add(Nat.add(w, Nat.add(m, 3n)), w), double.of2(w, m), t30), %If.down0(nat.of2(w, m), t7, t18) : {t49 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, Sp.T.nat(2n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at13(ns), _}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at2(ns), _}, Sp.T.nat(2n)}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Ref.at14(ns), Bk.Term.App{Bk.Quan.Q1{}, t11, Bk.Term.App{Bk.Quan.Q1{}, t16, _}}}, t3}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at15(ns), Bk.Term.App{Bk.Quan.Q1{}, Ref.at7(ns), _}}, t7}}, t7}}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at16(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at17(ns), Bk.Term.App{Bk.Quan.Q1{}, t50, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{t28}, t3}}}, Ref.at18(ns)}}} : Bk.Term}; %If.down0(t3, t7, P.bool(t9)) : {t49 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), t4}, Bk.Term.App{Bk.Quan.Q1{}, t31, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t21, _}, t19}, t7}}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at16(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at17(ns), Bk.Term.App{Bk.Quan.Q1{}, t50, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{t28}, _}}}, Ref.at18(ns)}}} : Bk.Term}; %If.down0(Sp.T.u32(t1), t7, P.u32(t1)) : {t49 == Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Ref.at12(ns), t4}, Bk.Term.App{Bk.Quan.Q1{}, t31, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t21, El.Term.subst(t25, [t7], 0n)}, t19}, t7}}}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at16(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at17(ns), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Ref.at4(ns), _}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{t28}, El.Term.subst(t25, [t7], 0n)}}}, Ref.at18(ns)}}} : Bk.Term}; {==}, t39, t39, t34, Ba.word_shl(ds, Pm.Names.at(ns, 14n), gd14, double.of2(w, m), t27), Ba.pick_word(ds, Pm.Names.at(ns, 13n), gd13, t36, double.of2(w, m), t9, Word.shl(double.of2(w, m), t27), t27), isqrt(ds, Pm.Names.at(ns, 12n), gd12, Nat.add(w, Nat.add(m, 3n)), add.of4(w, m), t32), Cn.to_u32(ds, t28, gd17, t9), Ba.u32_sub(ds, t44, gd1, t1, Bool.to_u32(t9)), offset(ds, Pm.Names.at(ns, 18n), gd18), Ba.u32_add(ds, Pm.Names.at(ns, 16n), gd16, U32.sub(t1, Bool.to_u32(t9)), t29), U.shr(ds, Pm.Names.at(ns, 15n), G.i1(ds, Pm.Names.at(ns, 15n), Pm.Prim.u32_shr{}, Pm.Prim.word_shr{}, gd15, {==}), U32.add(U32.sub(t1, Bool.to_u32(t9)), t29)), real_sqrt_of(ds, Pm.Names.at(ns, 11n), gd11, add.of4(w, m), Fl.Float.isqrt(Nat.add(w, Nat.add(m, 3n)), add.of4(w, m), t32), U32.shr(U32.add(U32.sub(t1, Bool.to_u32(t9)), t29))), Unit{}))

def sqrt_num(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sqrt_num{}}, n>, +m: Nat, +w: Nat, +s: Bool, +g0: Word(w), +q: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(w, g0)}, W.A.l{Sp.T.u32(q)}], En.T.class(add.of4(w, m), Fl.Float.sqrt.num(m, w, s, g0, q))>:
  match g s:
    case G.Good.mk{+ns, +hb, _} True{}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(w, g0)}, W.A.l{Sp.T.u32(q)}], En.T.class(add.of4(w, m), Fl.Float.sqrt.num(m, w, s, g0, q)), G.tm(Pm.Prim.flt{Pm.Flt.sqrt_num{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_class_nan(), tup.true()}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} False{}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sqrt_num{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(w, g0)}, W.A.l{Sp.T.u32(q)}], En.T.class(add.of4(w, m), Fl.Float.sqrt.num(m, w, s, g0, q)), G.tm(Pm.Prim.flt{Pm.Flt.sqrt_num{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_class_num(), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(w), E.a1(E.w(w, g0), E.a1(E.u(q), E.X.nil{})))), En.T.real(add.of4(w, m), Fl.Float.Real.sqrt(m, w, g0, q))}}, hb, {==}, {==}, (real_sqrt(ds, Pm.Names.at(ns, 0n), gd0, m, w, g0, q), Unit{}))

def sqrt_class(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sqrt_class{}}, n>, +m: Nat, +w: Nat, +a: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(add.of4(w, m), Fl.Float.sqrt.class(m, w, a))>:
  match g a:
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(add.of4(w, m), Fl.Float.sqrt.class(m, w, a)), G.tm(Pm.Prim.flt{Pm.Flt.sqrt_class{}}, Con{n, ns}), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{True{}}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(add.of4(w, m), Fl.Float.sqrt.class(m, w, a)), G.tm(Pm.Prim.flt{Pm.Flt.sqrt_class{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_class_nan(), tup.true()}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{False{}}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(add.of4(w, m), Fl.Float.sqrt.class(m, w, a)), G.tm(Pm.Prim.flt{Pm.Flt.sqrt_class{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_class_inf(), tup.k()}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(add.of4(w, m), Fl.Float.sqrt.class(m, w, a)), G.tm(Pm.Prim.flt{Pm.Flt.sqrt_class{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_class_zero(), E.b(b3)}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.num{Fl.Float.Real{+b5, +w6, +q7}}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.sqrt_class{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(add.of4(w, m), Fl.Float.sqrt.class(m, w, a)), G.tm(Pm.Prim.flt{Pm.Flt.sqrt_class{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(w), E.a1(E.b(b5), E.a1(E.w(w, w6), E.a1(E.u(q7), E.X.nil{}))))), En.T.class(add.of4(w, m), Fl.Float.sqrt.num(m, w, b5, w6, q7))}, hb, {==}, {==}, (sqrt_num(ds, Pm.Names.at(ns, 0n), gd0, m, w, b5, w6, q7), Unit{}))

def sqrt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.sqrt{}}, n>, +m: Nat, +e: Nat, +a: Word(Fl.Float.width(m, e))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}], En.T.out(Fl.Float.width(m, e), Fl.Float.sqrt(m, e, a))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t3 = G.us(Pm.Prim.flt{Pm.Flt.sqrt{}})
      +t2 = Pm.Names.at(ns, 1n)
      +t1 = Fl.Float.sqrt.class(m, Nat.add(m, 1n), Fl.Float.classify(m, e, a))
      +gd0 = Cn.pick(t3, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t3, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t3, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t3, ns, 3n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}], En.T.out(Fl.Float.width(m, e), Fl.Float.sqrt(m, e, a)), G.tm(Pm.Prim.flt{Pm.Flt.sqrt{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a2(E.X.f{t2, E.a1(E.X.f{t2, E.a1(f.a1(ns, m), E.a1(E.X.f{t2, E.a1(E.n(m), E.a1(E.n(3n), E.X.nil{})), Sp.T.nat(Nat.add(m, 3n))}, E.X.nil{})), Sp.T.nat(Nat.add(Nat.add(m, 1n), Nat.add(m, 3n)))}, E.a1(E.n(2n), E.X.nil{})), Sp.T.nat(Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 3n)), 2n))}, E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a2(E.n(m), E.a2(f.a1(ns, m), E.a1(f.a2(ns, m, e, a), E.X.nil{}))), En.T.class(Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 3n)), 2n), t1)}, E.X.nil{})))), En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 3n)), 2n), t1))}, hb, {==}, {==}, (Ba.nat_add(ds, t2, gd1, m, 1n), Ba.nat_add(ds, t2, gd1, m, 3n), Ba.nat_add(ds, t2, gd1, Nat.add(m, 1n), Nat.add(m, 3n)), Ba.nat_add(ds, t2, gd1, Nat.add(Nat.add(m, 1n), Nat.add(m, 3n)), 2n), Ba.nat_add(ds, t2, gd1, m, 1n), classify(ds, Pm.Names.at(ns, 3n), gd3, m, e, a), sqrt_class(ds, Pm.Names.at(ns, 2n), gd2, m, Nat.add(m, 1n), Fl.Float.classify(m, e, a)), class_round(ds, Pm.Names.at(ns, 0n), gd0, m, e, Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 3n)), 2n), t1), Unit{}))

def f32_sqrt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_sqrt{}}, n>, +x: Word(32n)) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.sqrt(x))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_sqrt{}}
      +t1 = Fl.Float.sqrt(23n, 8n, x)
      +gd0 = Cn.pick(G.us(t2), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t2), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.sqrt(x)), G.tm(t2, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a2(E.n(23n), E.a2(E.n(8n), E.a1(E.w(32n, x), E.X.nil{}))), En.T.out(Fl.Float.width(23n, 8n), t1)}, E.X.nil{}), Sp.T.word(32n, F32.Float32.out(t1))}, hb, {==}, {==}, (sqrt(ds, Pm.Names.at(ns, 1n), gd1, 23n, 8n, x), f32_out(ds, Pm.Names.at(ns, 0n), gd0, t1), Unit{}))

def lsb(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.lsb{}}, n>, +n0: Nat, +w: Word(n0)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(n0)}, W.A.l{Sp.T.word(n0, w)}], Sp.T.bool(Fl.Float.lsb(n0, w))>:
  match g n0 w:
    case G.Good.mk{+ns, +hb, _} 0n WNil{}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.word(0n, w)}], Sp.T.bool(Fl.Float.lsb(0n, w)), G.tm(Pm.Prim.flt{Pm.Flt.lsb{}}, Con{n, ns}), tup.k(), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} 1n++p1 WCon{+b2, +w3}:
      E.cn(ds, n, [W.A.l{Sp.T.nat(1n+p1)}, W.A.l{Sp.T.word(1n+p1, w)}], Sp.T.bool(Fl.Float.lsb(1n+p1, w)), G.tm(Pm.Prim.flt{Pm.Flt.lsb{}}, Con{n, ns}), E.b(b2), hb, {==}, {==}, Unit{})

def real_integral_of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.real_integral_of{}}, n>, +d: Fl.Float.Dir, +w: Nat, +s: Bool, +t: Word(2n+w)) -> E.Cl<ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(2n+w, t)}], En.T.real(w, Fl.Float.Real.integral.of(d, w, s, t))>:
  match g t:
    case G.Good.mk{+ns, +hb, +hg} WCon{+b1, WCon{+b3, +w4}}:
      +t4 = E.a1(E.w(w, w4), E.X.nil{})
      +t3: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Sp.T.nat(w)}
      +t2 = Fl.Float.Dir.is_up(d, s, b1, b3, Fl.Float.lsb(w, w4))
      +t1 = G.us(Pm.Prim.flt{Pm.Flt.real_integral_of{}})
      +gd0 = Cn.pick(t1, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t1, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t1, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t1, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t1, ns, 4n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.bool(s)}, W.A.l{Sp.T.word(2n+w, t)}], En.T.real(w, Fl.Float.Real.integral.of(d, w, s, t)), G.tm(Pm.Prim.flt{Pm.Flt.real_integral_of{}}, Con{n, ns}), E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(s), E.X.tup{E.X.f{Pm.Names.at(ns, 0n), E.X.dead{t3, E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.v{En.T.dir(d)}, E.a1(E.b(s), E.a2(E.b(b1), E.a2(E.b(b3), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a1(E.n(w), t4), Sp.T.bool(Fl.Float.lsb(w, w4))}, E.X.nil{}))))), Sp.T.bool(t2)}, E.a1(E.X.f{Pm.Names.at(ns, 3n), E.a1(E.n(w), t4), Sp.T.word(w, Word.inc(w, w4))}, t4))}, Sp.T.word(w, Bool.pick(Word(w), t2, Word.inc(w, w4), w4))}, E.X.tup{E.X.f{Pm.Names.at(ns, 4n), E.X.nil{}, Sp.T.u32(Fl.Float.offset())}, E.k(Pg.Program.name.unit())}}}}, hb, {==}, {==}, (En.dir(d), lsb(ds, Pm.Names.at(ns, 2n), gd2, w, w4), dir_is_up(ds, Pm.Names.at(ns, 1n), gd1, d, s, b1, b3, Fl.Float.lsb(w, w4)), Ba.word_inc(ds, Pm.Names.at(ns, 3n), gd3, w, w4), Ba.pick_word(ds, Pm.Names.at(ns, 0n), gd0, t3, w, t2, Word.inc(w, w4), w4), offset(ds, Pm.Names.at(ns, 4n), gd4), Unit{}))

def real_integral(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Te.flt.real_integral(), n>, +d: Fl.Float.Dir, +w: Nat, +x: Fl.Float.Real<w>) -> E.Cl<ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.real(w, x)}], En.T.real(w, Fl.Float.Real.integral(d, w, x))>:
  match g x:
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Real{+b1, +w2, +q3}:
      +t8: E.X = E.X.c1{Pm.Name.succ(), E.X.c1{Pm.Name.succ(), E.n(w)}}
      +t7 = U32.min(U32.sub(Fl.Float.offset(), q3), U32.from_nat(1n+1n+w))
      +t6 = Pm.Names.at(ns, 2n)
      +t5: Bk.Term = Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{Pm.Name.fl_real()}, Sp.T.nat(w)}
      +t3 = Fl.Float.offset()
      +t2 = G.us(Te.flt.real_integral())
      +t1 = Fl.Float.shr_jam(U32.to_nat(t7), 1n+1n+w, WCon{False{}, WCon{False{}, w2}})
      +t4 = Fl.Float.Real.integral.of(d, w, b1, t1)
      +gd0 = Cn.pick(t2, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t2, ns, 1n, ds, hg, {==})
      +gd2 = Cn.pick(t2, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t2, ns, 3n, ds, hg, {==})
      +gd4 = Cn.pick(t2, ns, 4n, ds, hg, {==})
      +gd5 = Cn.pick(t2, ns, 5n, ds, hg, {==})
      +gd6 = Cn.pick(t2, ns, 6n, ds, hg, {==})
      +gd7 = Cn.pick(t2, ns, 7n, ds, hg, {==})
      +gd8 = Cn.pick(t2, ns, 8n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.real(w, x)}], En.T.real(w, Fl.Float.Real.integral(d, w, x)), G.tm(Te.flt.real_integral(), Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.X.dead{t5, E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.u(q3), E.a1(E.X.f{t6, E.X.nil{}, Sp.T.u32(t3)}, E.X.nil{})), Sp.T.bool(U32.is_ge(q3, t3))}, E.a1(E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{E.b(b1), E.X.tup{E.w(w, w2), E.X.tup{E.u(q3), E.k(Pg.Program.name.unit())}}}}, E.a1(E.X.f{Pm.Names.at(ns, 3n), E.a1(E.X.v{En.T.dir(d)}, E.a2(E.n(w), E.a2(E.b(b1), E.a1(E.X.f{Pm.Names.at(ns, 4n), E.a1(E.X.f{Pm.Names.at(ns, 5n), E.a1(E.X.f{Pm.Names.at(ns, 6n), E.a1(E.X.f{Pm.Names.at(ns, 7n), E.a1(E.X.f{t6, E.X.nil{}, Sp.T.u32(t3)}, E.a1(E.u(q3), E.X.nil{})), Sp.T.u32(U32.sub(t3, q3))}, E.a1(E.X.f{Pm.Names.at(ns, 8n), E.a1(t8, E.X.nil{}), Sp.T.u32(U32.from_nat(1n+1n+w))}, E.X.nil{})), Sp.T.u32(t7)}, E.X.nil{}), Sp.T.nat(U32.to_nat(t7))}, E.a2(t8, E.a1(E.X.c2{Pg.Program.name.wcon(), tup.k(), E.X.c2{Pg.Program.name.wcon(), tup.k(), E.w(w, w2)}}, E.X.nil{}))), Sp.T.word(1n+1n+w, t1)}, E.X.nil{})))), En.T.real(w, t4)}, E.X.nil{})))}, En.T.real(w, Bool.pick(Fl.Float.Real<w>, U32.is_ge(q3, t3), x, t4))}, hb, {==}, {==}, (offset(ds, t6, gd2), Ba.u32_is_ge(ds, Pm.Names.at(ns, 1n), gd1, q3, t3), En.dir(d), offset(ds, t6, gd2), Ba.u32_sub(ds, Pm.Names.at(ns, 7n), gd7, t3, q3), Ba.u32_from_nat(ds, Pm.Names.at(ns, 8n), gd8, 1n+1n+w), Ba.u32_min(ds, Pm.Names.at(ns, 6n), gd6, U32.sub(t3, q3), U32.from_nat(1n+1n+w)), Ba.u32_to_nat(ds, Pm.Names.at(ns, 5n), gd5, t7), shr_jam(ds, Pm.Names.at(ns, 4n), gd4, U32.to_nat(t7), 1n+1n+w, WCon{False{}, WCon{False{}, w2}}), real_integral_of(ds, Pm.Names.at(ns, 3n), gd3, d, w, b1, t1), Ba.pick_real(ds, Pm.Names.at(ns, 0n), gd0, t5, w, U32.is_ge(q3, t3), x, t4), Unit{}))

def integral_class(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.integral_class{}}, n>, +d: Fl.Float.Dir, +w: Nat, +a: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(w, Fl.Float.integral.class(d, w, a))>:
  match g a:
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.nan{+b1}:
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(w, Fl.Float.integral.class(d, w, a)), G.tm(Pm.Prim.flt{Pm.Flt.integral_class{}}, Con{n, ns}), c1.fl_class_nan(b1), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.inf{+b2}:
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(w, Fl.Float.integral.class(d, w, a)), G.tm(Pm.Prim.flt{Pm.Flt.integral_class{}}, Con{n, ns}), c1.fl_class_inf(b2), hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, _} Fl.Float.Class.zero{+b3}:
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(w, Fl.Float.integral.class(d, w, a)), G.tm(Pm.Prim.flt{Pm.Flt.integral_class{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_class_zero(), E.b(b3)}, hb, {==}, {==}, Unit{})
    case G.Good.mk{+ns, +hb, +hg} Fl.Float.Class.num{+x4}:
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.integral_class{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(w)}, W.A.l{En.T.class(w, a)}], En.T.class(w, Fl.Float.integral.class(d, w, a)), G.tm(Pm.Prim.flt{Pm.Flt.integral_class{}}, Con{n, ns}), E.X.c1{Pm.Name.fl_class_num(), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.v{En.T.dir(d)}, E.a2(E.n(w), E.a1(E.X.v{En.T.real(w, x4)}, E.X.nil{}))), En.T.real(w, Fl.Float.Real.integral(d, w, x4))}}, hb, {==}, {==}, (En.dir(d), En.real(w, x4), real_integral(ds, Pm.Names.at(ns, 0n), gd0, d, w, x4), Unit{}))

def integral(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.integral{}}, n>, +d: Fl.Float.Dir, +m: Nat, +e: Nat, +a: Word(Fl.Float.width(m, e))) -> E.Cl<ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}], En.T.out(Fl.Float.width(m, e), Fl.Float.integral(d, m, e, a))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2 = G.us(Pm.Prim.flt{Pm.Flt.integral{}})
      +t1 = Fl.Float.integral.class(d, Nat.add(m, 1n), Fl.Float.classify(m, e, a))
      +gd0 = Cn.pick(t2, ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(t2, ns, 1n, ds, hg, {==})
      +t3 = Ba.nat_add(ds, Pm.Names.at(ns, 1n), gd1, m, 1n)
      +gd2 = Cn.pick(t2, ns, 2n, ds, hg, {==})
      +gd3 = Cn.pick(t2, ns, 3n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{En.T.dir(d)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.nat(e)}, W.A.l{Te.word.width(m, e, a)}], En.T.out(Fl.Float.width(m, e), Fl.Float.integral(d, m, e, a)), G.tm(Pm.Prim.flt{Pm.Flt.integral{}}, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a2(E.n(m), E.a2(E.n(e), E.a2(f.a1(ns, m), E.a1(E.X.f{Pm.Names.at(ns, 2n), E.a1(E.X.v{En.T.dir(d)}, E.a2(f.a1(ns, m), E.a1(f.a2(ns, m, e, a), E.X.nil{}))), En.T.class(Nat.add(m, 1n), t1)}, E.X.nil{})))), En.T.out(Fl.Float.width(m, e), Fl.Float.Class.round(m, e, Nat.add(m, 1n), t1))}, hb, {==}, {==}, (t3, En.dir(d), t3, classify(ds, Pm.Names.at(ns, 3n), gd3, m, e, a), integral_class(ds, Pm.Names.at(ns, 2n), gd2, d, Nat.add(m, 1n), Fl.Float.classify(m, e, a)), class_round(ds, Pm.Names.at(ns, 0n), gd0, m, e, Nat.add(m, 1n), t1), Unit{}))

def f32_floor(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_floor{}}, n>, +x: Word(32n)) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.floor(x))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_floor{}}
      +t1 = Fl.Float.integral(Fl.Float.Dir.floor{}, 23n, 8n, x)
      +gd0 = Cn.pick(G.us(t2), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t2), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.floor(x)), G.tm(t2, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.tup{E.k(Pm.Name.fl_dir_floor()), E.k(Pg.Program.name.unit())}, E.a2(E.n(23n), E.a2(E.n(8n), E.a1(E.w(32n, x), E.X.nil{})))), En.T.out(Fl.Float.width(23n, 8n), t1)}, E.X.nil{}), Sp.T.word(32n, F32.Float32.out(t1))}, hb, {==}, {==}, (integral(ds, Pm.Names.at(ns, 1n), gd1, Fl.Float.Dir.floor{}, 23n, 8n, x), f32_out(ds, Pm.Names.at(ns, 0n), gd0, t1), Unit{}))

def f32_ceil(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_ceil{}}, n>, +x: Word(32n)) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.ceil(x))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_ceil{}}
      +t1 = Fl.Float.integral(Fl.Float.Dir.ceil{}, 23n, 8n, x)
      +gd0 = Cn.pick(G.us(t2), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t2), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.ceil(x)), G.tm(t2, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.tup{E.k(Pm.Name.fl_dir_ceil()), E.k(Pg.Program.name.unit())}, E.a2(E.n(23n), E.a2(E.n(8n), E.a1(E.w(32n, x), E.X.nil{})))), En.T.out(Fl.Float.width(23n, 8n), t1)}, E.X.nil{}), Sp.T.word(32n, F32.Float32.out(t1))}, hb, {==}, {==}, (integral(ds, Pm.Names.at(ns, 1n), gd1, Fl.Float.Dir.ceil{}, 23n, 8n, x), f32_out(ds, Pm.Names.at(ns, 0n), gd0, t1), Unit{}))

def f32_trunc(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_trunc{}}, n>, +x: Word(32n)) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.trunc(x))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.f32_trunc{}}
      +t1 = Fl.Float.integral(Fl.Float.Dir.trunc{}, 23n, 8n, x)
      +gd0 = Cn.pick(G.us(t2), ns, 0n, ds, hg, {==})
      +gd1 = Cn.pick(G.us(t2), ns, 1n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.trunc(x)), G.tm(t2, Con{n, ns}), E.X.f{Pm.Names.at(ns, 0n), E.a1(E.X.f{Pm.Names.at(ns, 1n), E.a1(E.X.tup{E.k(Pm.Name.fl_dir_trunc()), E.k(Pg.Program.name.unit())}, E.a2(E.n(23n), E.a2(E.n(8n), E.a1(E.w(32n, x), E.X.nil{})))), En.T.out(Fl.Float.width(23n, 8n), t1)}, E.X.nil{}), Sp.T.word(32n, F32.Float32.out(t1))}, hb, {==}, {==}, (integral(ds, Pm.Names.at(ns, 1n), gd1, Fl.Float.Dir.trunc{}, 23n, 8n, x), f32_out(ds, Pm.Names.at(ns, 0n), gd0, t1), Unit{}))

def f32_convert(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +g: G.Good<ds, Pm.Prim.flt{Pm.Flt.f32_convert{}}, n>, +x: Word(32n)) -> E.Cl<ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.convert(x))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +t3 = Pm.Names.at(ns, 0n)
      +t2: Pm.Prim = Pm.Prim.flt{Pm.Flt.convert_u{}}
      +t1 = Sp.T.word(Fl.Float.width(23n, 8n), Fl.Float.convert_u(23n, 8n, 32n, x))
      +gd0 = Cn.pick(G.us(Pm.Prim.flt{Pm.Flt.f32_convert{}}), ns, 0n, ds, hg, {==})
      E.cn(ds, n, [W.A.l{Sp.T.word(32n, x)}], Sp.T.word(32n, F32.Float32.convert(x)), G.tm(Pm.Prim.flt{Pm.Flt.f32_convert{}}, Con{n, ns}), E.X.f{t3, E.a2(E.n(23n), E.a2(E.n(8n), E.a2(E.n(32n), E.a1(E.w(32n, x), E.X.nil{})))), t1}, hb, {==}, {==}, ({\{G.Good.mk: +ns2 => hb2 => +hg2 => (+gd02 = Cn.pick(G.us(t2), ns2, 0n, ds, hg2, {==}); +gd1 = Cn.pick(G.us(t2), ns2, 1n, ds, hg2, {==}); E.cn(ds, t3, [W.A.l{Sp.T.nat(23n)}, W.A.l{Sp.T.nat(8n)}, W.A.l{Sp.T.nat(32n)}, W.A.l{Sp.T.word(32n, x)}], t1, G.tm(t2, Con{t3, ns2}), E.X.f{Pm.Names.at(ns2, 0n), E.a2(E.n(23n), E.a2(E.n(8n), E.a2(E.n(32n), E.a1(E.X.tup{E.k(Pm.Name.fl_real()), E.X.tup{tup.k(), E.X.tup{E.w(32n, x), E.X.tup{E.X.f{Pm.Names.at(ns2, 1n), E.X.nil{}, Sp.T.u32(Fl.Float.offset())}, E.k(Pg.Program.name.unit())}}}}, E.X.nil{})))), Sp.T.word(Fl.Float.width(23n, 8n), Fl.Float.round(23n, 8n, 32n, Fl.Float.Real{False{}, x, Fl.Float.offset()}))}, hb2, {==}, {==}, (offset(ds, Pm.Names.at(ns2, 1n), gd1), round(ds, Pm.Names.at(ns2, 0n), gd02, 23n, 8n, 32n, Fl.Float.Real{False{}, x, Fl.Float.offset()}), Unit{}))); \{}} : @+g2: G.Good<ds, t2, t3> -> E.Cl<ds, t3, [W.A.l{Sp.T.nat(23n)}, W.A.l{Sp.T.nat(8n)}, W.A.l{Sp.T.nat(32n)}, W.A.l{Sp.T.word(32n, x)}], t1>}(gd0), Unit{}))
