# recode: when d is the instruction, it has these parts
# =====================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./eq.bend as Q

def op(d0: Fl.Code, +ls: Rc.Levels(), +o0: Fl.Op, -G: Fl.Code -> Type, h: Q.T(Rc.Is.op(ls, o0, d0)), k: @+o01: Fl.Op -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Op.is(ls, o0, o01)) -> G(Fl.Code.op{o01, c2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01, +c2}:
      k(o01, c2, h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def push(d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), -G: Fl.Code -> Type, h: Q.T(Rc.Is.push(ls, f, l, d0)), k: @+f1: Nt.Fn -> @+l1: Y.Atms() -> @+c2: Fl.Code -> @+t0: Q.T(Nt.Fn.is_eq(f, f1) && (Rc.Atoms.are(ls, l, l1))) -> G(Fl.Code.push{f1, l1, c2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1, +l1, +c2}:
      k(f1, l1, c2, h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def open(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.open(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.open{a1, c2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1, +c2}:
      k(a1, c2, h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def split(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.split(ls, q, a, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Nt.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1))) -> G(Fl.Code.split{q1, a1, c2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1, +a1, +c2}:
      k(q1, a1, c2, h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def unpair(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.unpair(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.unpair{a1, c2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1, +c2}:
      k(a1, c2, h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def pair(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.pair(ls, q, a, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Nt.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1))) -> G(Fl.Code.pair{q1, a1, c2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1, +a1, +c2}:
      k(q1, a1, c2, h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def data(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.data(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.data{a1, c2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1, +c2}:
      k(a1, c2, h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def rfl(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.rfl(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.rfl{a1, c2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1, +c2}:
      k(a1, c2, h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def mat(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +k: List<&2, Word(8n)>, -G: Fl.Code -> Type, h: Q.T(Rc.Is.mat(ls, a, k, d0)), k: @+a1: Fl.Atom -> @+k1: List<&2, Word(8n)> -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Nm.Name.same(k, k1))) -> G(Fl.Code.mat{a1, k1, c2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1, +k1, +c2, +d2}:
      k(a1, k1, c2, d2, h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def norm(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.norm(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.norm{a1, c2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1, +c2}:
      k(a1, c2, h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def arm(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +k: List<&2, Word(8n)>, +n0: Nat, -G: Fl.Code -> Type, h: Q.T(Rc.Is.arm(ls, a, k, n0, d0)), k: @+a1: Fl.Atom -> @+k1: List<&2, Word(8n)> -> @+n01: Nat -> @+c2: Fl.Code -> @+o2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Nm.Name.same(k, k1) && (Nat.is_eq(n0, n01)))) -> G(Fl.Code.arm{a1, k1, n01, c2, o2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1, +k1, +n01, +c2, +o2, +d2}:
      k(a1, k1, n01, c2, o2, d2, h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def more(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.more(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.more{a1, c2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1, +c2, +d2}:
      k(a1, c2, d2, h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def num(d0: Fl.Code, +ls: Rc.Levels(), +t: Nt.Num, +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.num(ls, t, a, d0)), k: @+t1: Nt.Num -> @+a1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Nt.Num.is_eq(t, t1) && (Rc.Atom.is(ls, a, a1))) -> G(Fl.Code.num{t1, a1, c2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1, +a1, +c2, +d2}:
      k(t1, a1, c2, d2, h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def test(d0: Fl.Code, +ls: Rc.Levels(), +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.test(ls, r, a, b, d0)), k: @+r1: Nt.Rel -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Rel.same(r, r1) && (Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1)))) -> G(Fl.Code.test{r1, a1, b1, c2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1, +a1, +b1, +c2, +d2}:
      k(r1, a1, b1, c2, d2, h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def len(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.len(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.len{a1, c2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1, +c2, +d2}:
      k(a1, c2, d2, h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def at(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.at(ls, a, b, b2, d0)), k: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+b21: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21)))) -> G(Fl.Code.at{a1, b1, b21, c2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1, +b1, +b21, +c2, +d2}:
      k(a1, b1, b21, c2, d2, h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def put(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.put(ls, a, b, b2, x, d0)), k: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+b21: Fl.Atom -> @+x1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21) && (Rc.Atom.is(ls, x, x1))))) -> G(Fl.Code.put{a1, b1, b21, x1, c2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1, +b1, +b21, +x1, +c2, +d2}:
      k(a1, b1, b21, x1, c2, d2, h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def ret(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.ret(ls, a, d0)), k: @+a1: Fl.Atom -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.ret{a1})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1}:
      k(a1, h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def eval(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.eval(ls, a, d0)), k: @+a1: Fl.Atom -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.eval{a1})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1}:
      k(a1, h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def app(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.app(ls, q, a, b, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+t0: Q.T(Nt.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1)))) -> G(Fl.Code.app{q1, a1, b1})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1, +a1, +b1}:
      k(q1, a1, b1, h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def apply(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.apply(ls, q, a, b, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+t0: Q.T(Nt.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1)))) -> G(Fl.Code.apply{q1, a1, b1})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1, +a1, +b1}:
      k(q1, a1, b1, h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def jump(d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), -G: Fl.Code -> Type, h: Q.T(Rc.Is.jump(ls, f, l, d0)), k: @+f1: Nt.Fn -> @+l1: Y.Atms() -> @+t0: Q.T(Nt.Fn.is_eq(f, f1) && (Rc.Atoms.are(ls, l, l1))) -> G(Fl.Code.jump{f1, l1})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1, +l1}:
      k(f1, l1, h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def min(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.min(ls, a, b, d0)), k: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1))) -> G(Fl.Code.min{a1, b1})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1, +b1}:
      k(a1, b1, h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def stuck(d0: Fl.Code, -G: Fl.Code -> Type, h: Q.T(Rc.Is.stuck(d0)), k: @+t0: Q.T(True{}) -> G(Fl.Code.stuck{})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      k(h)

