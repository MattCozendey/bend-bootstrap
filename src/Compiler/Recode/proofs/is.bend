# recode: when d is the instruction, it has these parts
# =====================================================

import Base
import ../../../Shared/proofs/cases.bend as Z
import ../../Flow/proofs/code_cases.bend as C
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./eq.bend as Q
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K

def op(+d0: Fl.Code, +ls: Rc.Levels(), +o0: Fl.Op, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.op(ls, o0, d0)), k: @+o01: Fl.Op -> @+c2: Fl.Code -> @+t0: K.Yes(Rc.Op.is(ls, o0, o01)) -> G(Fl.Code.op{o01, c2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.op(ls, o0, D)), G, [0n], C.off(Z.Off.ff{}, [0n]), (k, Unit{}), h)

def push(+d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.push(ls, f, l, d0)), k: @+f1: Nt.Fn -> @+l1: Y.Atms() -> @+c2: Fl.Code -> @+t0: K.Yes(Nt.Fn.is_eq(f, f1) && (Rc.Atoms.are(ls, l, l1))) -> G(Fl.Code.push{f1, l1, c2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.push(ls, f, l, D)), G, [1n], C.off(Z.Off.ff{}, [1n]), (k, Unit{}), h)

def open(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.open(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.open{a1, c2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.open(ls, a, D)), G, [2n], C.off(Z.Off.ff{}, [2n]), (k, Unit{}), h)

def split(+d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.split(ls, q, a, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: K.Yes(Sd.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1))) -> G(Fl.Code.split{q1, a1, c2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.split(ls, q, a, D)), G, [3n], C.off(Z.Off.ff{}, [3n]), (k, Unit{}), h)

def unpair(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.unpair(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.unpair{a1, c2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.unpair(ls, a, D)), G, [4n], C.off(Z.Off.ff{}, [4n]), (k, Unit{}), h)

def pair(+d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.pair(ls, q, a, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: K.Yes(Sd.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1))) -> G(Fl.Code.pair{q1, a1, c2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.pair(ls, q, a, D)), G, [5n], C.off(Z.Off.ff{}, [5n]), (k, Unit{}), h)

def data(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.data(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.data{a1, c2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.data(ls, a, D)), G, [6n], C.off(Z.Off.ff{}, [6n]), (k, Unit{}), h)

def rfl(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.rfl(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.rfl{a1, c2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.rfl(ls, a, D)), G, [7n], C.off(Z.Off.ff{}, [7n]), (k, Unit{}), h)

def mat(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +k: List<&2, Word(8n)>, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.mat(ls, a, k, d0)), go: @+a1: Fl.Atom -> @+k1: List<&2, Word(8n)> -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1) && (Nm.Name.same(k, k1))) -> G(Fl.Code.mat{a1, k1, c2, d2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.mat(ls, a, k, D)), G, [8n], C.off(Z.Off.ff{}, [8n]), (go, Unit{}), h)

def norm(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.norm(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.norm{a1, c2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.norm(ls, a, D)), G, [9n], C.off(Z.Off.ff{}, [9n]), (k, Unit{}), h)

def arm(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +k: List<&2, Word(8n)>, +n0: Nat, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.arm(ls, a, k, n0, d0)), go: @+a1: Fl.Atom -> @+k1: List<&2, Word(8n)> -> @+n01: Nat -> @+c2: Fl.Code -> @+o2: Fl.Code -> @+d2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1) && (Nm.Name.same(k, k1) && (Nat.is_eq(n0, n01)))) -> G(Fl.Code.arm{a1, k1, n01, c2, o2, d2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.arm(ls, a, k, n0, D)), G, [10n], C.off(Z.Off.ff{}, [10n]), (go, Unit{}), h)

def more(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.more(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.more{a1, c2, d2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.more(ls, a, D)), G, [11n], C.off(Z.Off.ff{}, [11n]), (k, Unit{}), h)

def num(+d0: Fl.Code, +ls: Rc.Levels(), +t: Nt.Num, +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.num(ls, t, a, d0)), k: @+t1: Nt.Num -> @+a1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: K.Yes(Nt.Num.is_eq(t, t1) && (Rc.Atom.is(ls, a, a1))) -> G(Fl.Code.num{t1, a1, c2, d2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.num(ls, t, a, D)), G, [12n], C.off(Z.Off.ff{}, [12n]), (k, Unit{}), h)

def test(+d0: Fl.Code, +ls: Rc.Levels(), +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.test(ls, r, a, b, d0)), k: @+r1: Nt.Rel -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: K.Yes(Rc.Rel.same(r, r1) && (Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1)))) -> G(Fl.Code.test{r1, a1, b1, c2, d2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.test(ls, r, a, b, D)), G, [13n], C.off(Z.Off.ff{}, [13n]), (k, Unit{}), h)

def len(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.len(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.len{a1, c2, d2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.len(ls, a, D)), G, [14n], C.off(Z.Off.ff{}, [14n]), (k, Unit{}), h)

def at(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.at(ls, a, b, b2, d0)), k: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+b21: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21)))) -> G(Fl.Code.at{a1, b1, b21, c2, d2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.at(ls, a, b, b2, D)), G, [15n], C.off(Z.Off.ff{}, [15n]), (k, Unit{}), h)

def put(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.put(ls, a, b, b2, x, d0)), k: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+b21: Fl.Atom -> @+x1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21) && (Rc.Atom.is(ls, x, x1))))) -> G(Fl.Code.put{a1, b1, b21, x1, c2, d2})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.put(ls, a, b, b2, x, D)), G, [16n], C.off(Z.Off.ff{}, [16n]), (k, Unit{}), h)

def ret(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.ret(ls, a, d0)), k: @+a1: Fl.Atom -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.ret{a1})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.ret(ls, a, D)), G, [17n], C.off(Z.Off.ff{}, [17n]), (k, Unit{}), h)

def eval(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.eval(ls, a, d0)), k: @+a1: Fl.Atom -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.eval{a1})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.eval(ls, a, D)), G, [18n], C.off(Z.Off.ff{}, [18n]), (k, Unit{}), h)

def app(+d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.app(ls, q, a, b, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+t0: K.Yes(Sd.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1)))) -> G(Fl.Code.app{q1, a1, b1})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.app(ls, q, a, b, D)), G, [19n], C.off(Z.Off.ff{}, [19n]), (k, Unit{}), h)

def apply(+d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.apply(ls, q, a, b, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+t0: K.Yes(Sd.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1)))) -> G(Fl.Code.apply{q1, a1, b1})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.apply(ls, q, a, b, D)), G, [20n], C.off(Z.Off.ff{}, [20n]), (k, Unit{}), h)

def jump(+d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.jump(ls, f, l, d0)), k: @+f1: Nt.Fn -> @+l1: Y.Atms() -> @+t0: K.Yes(Nt.Fn.is_eq(f, f1) && (Rc.Atoms.are(ls, l, l1))) -> G(Fl.Code.jump{f1, l1})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.jump(ls, f, l, D)), G, [21n], C.off(Z.Off.ff{}, [21n]), (k, Unit{}), h)

def min(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.min(ls, a, b, d0)), k: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+t0: K.Yes(Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1))) -> G(Fl.Code.min{a1, b1})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.min(ls, a, b, D)), G, [22n], C.off(Z.Off.ff{}, [22n]), (k, Unit{}), h)

def stuck(+d0: Fl.Code, -G: Fl.Code -> Type, +h: K.Yes(Rc.Is.stuck(d0)), k: @+t0: K.Yes(True{}) -> G(Fl.Code.stuck{})) -> G(d0):
  C.only(d0, D => K.Yes(Rc.Is.stuck(D)), G, [23n], C.off(Z.Off.ff{}, [23n]), (k, Unit{}), h)
