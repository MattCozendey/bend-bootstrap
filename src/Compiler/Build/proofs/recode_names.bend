# Build: a better code names what the old one names
# =================================================
#
# When Rc.Same.code takes d for c, each home that c names d names too. An operation that d leaves
# out names nothing (Rc.Op.is_plain).

import Base
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Recode/impl.bend as Rc
import ../../Recode/proofs/eq.bend as Q
import ../../Recode/proofs/is.bend as Is
import ../../Recode/proofs/shape.bend as Sh
import ../../Select/impl.bend as Sl
import ../../Select/proofs/join_sym.bend as Y
import ./walk_sel.bend as S
import ./fun_names.bend as Fun
import ../../../Shared/proofs/bools.bend as Boo
import ../../Native/proofs/same.bend as Sam
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/shared.bend as Sd
import ../../Recode/proofs/terms.bend as Te
import ./terms.bend as Te2

# Atoms and operations
# --------------------

def r.l(a: Fl.Atom, s: Nt.Side, k: Fun.Name(), -c: Fl.Code, -d: Fl.Code, h: K1.Yes(S.Code.has(c, s, k))) -> K1.Yes(Bool.or(S.Atom.has(a, s, k), ( S.or.has(c, s, k, d)))):
  Boo.or.r(S.Atom.has(a, s, k), S.or.has(c, s, k, d), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))

def r.has(a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), c: Fl.Code, -d: Fl.Code, h: K1.Yes(S.Code.has(d, s, k))) -> K1.Yes(Bool.or(S.Atom.has(a, s, k), ( S.or.has(c, s, k, d)))):
  Boo.or.r(S.Atom.has(a, s, k), S.or.has(c, s, k, d), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))

def or.has(d13: Fl.Code, +s: Nt.Side, +k: Fun.Name(), a23: Fl.Atom, f3: Fl.Code, d24: Fl.Code) -> Bool:
  Bool.or(S.Code.has(d13, s, k), S.Code.has(Fl.Code.len{a23, f3, d24}, s, k))

def ff.has(-d: Fl.Code, -s: Nt.Side, -k: Fun.Name(), h: {False{} == True{} : Bool}) -> K1.Yes(S.Code.has(d, s, k)):
  K1.ff(K1.Yes(S.Code.has(d, s, k)), h)

def ff.Yes(-p: Fl.Op, -s: Nt.Side, -k: Fun.Name(), t: {False{} == True{} : Bool}) -> K1.Yes(S.Op.has(p, s, k)):
  K1.ff(K1.Yes(S.Op.has(p, s, k)), t)

def atom(+ls: Rc.Levels(), a: Fl.Atom, b: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), t: K1.Yes(Rc.Atom.is(ls, a, b)), h: K1.Yes(S.Atom.has(a, s, k))) -> K1.Yes(S.Atom.has(b, s, k)):
  match a b:
    case Fl.Atom.imm{+v} Fl.Atom.imm{+w}:
      %Q.val.eq(v, w, t) : K1.Yes(S.Atom.has(Fl.Atom.imm{_}, s, k))
      h
    case Fl.Atom.imm{_} Fl.Atom.loc{_}:
      K1.ff(K1.Yes(S.Atom.has(b, s, k)), t)
    case Fl.Atom.loc{_} Fl.Atom.imm{_}:
      K1.ff(K1.Yes(S.Atom.has(b, s, k)), h)
    case Fl.Atom.loc{_} Fl.Atom.loc{_}:
      h

def atoms(+ls: Rc.Levels(), as: Y.Atms(), bs: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), +t: K1.Yes(Rc.Atoms.are(ls, as, bs)), h: K1.Yes(S.Atoms.has(as, s, k))) -> K1.Yes(S.Atoms.has(bs, s, k)):
  match as bs:
    case Nil{} Nil{}:
      h
    case Con{+a, +r} Con{+b, +q}:
      Boo.or.map(S.Atom.has(a, s, k), S.Atoms.has(r, s, k), S.Atom.has(b, s, k), S.Atoms.has(q, s, k), h, x => atom(ls, a, b, s, k, K1.and.l(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, q), t), x), x => atoms(ls, r, q, s, k, K1.and.r(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, q), t), x))
    case Nil{} Con{_, _}:
      K1.ff(K1.Yes(S.Atoms.has(bs, s, k)), t)
    case Con{_, _} Nil{}:
      K1.ff(K1.Yes(S.Atoms.has(bs, s, k)), t)

def fn(+f: Nt.Fn, +g: Nt.Fn, +s: Nt.Side, +k: Fun.Name(), t: K1.Yes(Nt.Fn.is_eq(f, g)), h: K1.Yes(Fun.Fn.is(f, s, k))) -> K1.Yes(Fun.Fn.is(g, s, k)):
  %Sam.fn.eq(f, g, t) : K1.Yes(Fun.Fn.is(_, s, k))
  h

def atom.two(+ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +a1: Fl.Atom, +b1: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), +t: K1.Yes(Rc.Atom.is(ls, a, a1) && Rc.Atom.is(ls, b, b1)), h: K1.Yes(Bool.or(S.Atom.has(a, s, k), S.Atom.has(b, s, k)))) -> K1.Yes(Bool.or(S.Atom.has(a1, s, k), S.Atom.has(b1, s, k))):
  Boo.or.map(S.Atom.has(a, s, k), S.Atom.has(b, s, k), S.Atom.has(a1, s, k), S.Atom.has(b1, s, k), h, x => atom(ls, a, a1, s, k, K1.and.l(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), t), x), x => atom(ls, b, b1, s, k, K1.and.r(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), t), x))

def fn.atoms(+ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), +f1: Nt.Fn, +l1: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), +t: K1.Yes(Nt.Fn.is_eq(f, f1) && Rc.Atoms.are(ls, l, l1)), h: K1.Yes(Bool.or(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k)))) -> K1.Yes(Bool.or(Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k))):
  Boo.or.map(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k), h, x => fn(f, f1, s, k, K1.and.l(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t), x), x => atoms(ls, l, l1, s, k, K1.and.r(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t), x))

def op(+ls: Rc.Levels(), o: Fl.Op, p: Fl.Op, +s: Nt.Side, +k: Fun.Name(), +t: K1.Yes(Rc.Op.is(ls, o, p)), h: K1.Yes(S.Op.has(o, s, k))) -> K1.Yes(S.Op.has(p, s, k)):
  match o p:
    case Fl.Op.tup{+q, +a, +b} Fl.Op.tup{+q1, +a1, +b1}:
      atom.two(ls, a, b, a1, b1, s, k, K1.and.r(Nt.Quan.is_eq(q, q1), Rc.Atom.is(ls, a, a1) && Rc.Atom.is(ls, b, b1), t), h)
    case Fl.Op.tup{_, _, _} Fl.Op.con{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.tup{_, _, _} Fl.Op.ctor{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.tup{_, _, _} Fl.Op.fun{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.tup{_, _, _} Fl.Op.exp{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.tup{_, _, _} Fl.Op.prim{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.tup{_, _, _} Fl.Op.pick{_, _, _, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.tup{_, _, _} Fl.Op.whole{_}:
      ff.Yes(p, s, k, t)
    case Fl.Op.con{_, _} Fl.Op.tup{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.con{+a, +b} Fl.Op.con{+a1, +b1}:
      atom.two(ls, a, b, a1, b1, s, k, t, h)
    case Fl.Op.con{_, _} Fl.Op.ctor{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.con{_, _} Fl.Op.fun{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.con{_, _} Fl.Op.exp{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.con{_, _} Fl.Op.prim{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.con{_, _} Fl.Op.pick{_, _, _, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.con{_, _} Fl.Op.whole{_}:
      ff.Yes(p, s, k, t)
    case Fl.Op.ctor{_, _} Fl.Op.tup{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.ctor{_, _} Fl.Op.con{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.ctor{+j, +l} Fl.Op.ctor{+j1, +l1}:
      atoms(ls, l, l1, s, k, K1.and.r(Nm.Name.same(j, j1), Rc.Atoms.are(ls, l, l1), t), h)
    case Fl.Op.ctor{_, _} Fl.Op.fun{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.ctor{_, _} Fl.Op.exp{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.ctor{_, _} Fl.Op.prim{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.ctor{_, _} Fl.Op.pick{_, _, _, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.ctor{_, _} Fl.Op.whole{_}:
      ff.Yes(p, s, k, t)
    case Fl.Op.fun{_, _} Fl.Op.tup{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.fun{_, _} Fl.Op.con{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.fun{_, _} Fl.Op.ctor{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.fun{+f, +l} Fl.Op.fun{+f1, +l1}:
      fn.atoms(ls, f, l, f1, l1, s, k, t, h)
    case Fl.Op.fun{_, _} Fl.Op.exp{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.fun{_, _} Fl.Op.prim{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.fun{_, _} Fl.Op.pick{_, _, _, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.fun{_, _} Fl.Op.whole{_}:
      ff.Yes(p, s, k, t)
    case Fl.Op.exp{_, _} Fl.Op.tup{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.exp{_, _} Fl.Op.con{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.exp{_, _} Fl.Op.ctor{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.exp{_, _} Fl.Op.fun{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.exp{+f, +l} Fl.Op.exp{+f1, +l1}:
      fn.atoms(ls, f, l, f1, l1, s, k, t, h)
    case Fl.Op.exp{_, _} Fl.Op.prim{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.exp{_, _} Fl.Op.pick{_, _, _, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.exp{_, _} Fl.Op.whole{_}:
      ff.Yes(p, s, k, t)
    case Fl.Op.prim{_, _, _} Fl.Op.tup{+q1, +a1, +b1}:
      ff.Yes(p, s, k, t)
    case Fl.Op.prim{_, _, _} Fl.Op.con{+a1, +b1}:
      ff.Yes(p, s, k, t)
    case Fl.Op.prim{_, _, _} Fl.Op.ctor{+j1, +l1}:
      ff.Yes(p, s, k, t)
    case Fl.Op.prim{_, _, _} Fl.Op.fun{+f1, +l1}:
      ff.Yes(p, s, k, t)
    case Fl.Op.prim{_, _, _} Fl.Op.exp{+f1, +l1}:
      ff.Yes(p, s, k, t)
    case Fl.Op.prim{_, _, _} Fl.Op.prim{_, _, _}:
      h
    case Fl.Op.prim{_, _, _} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      ff.Yes(p, s, k, t)
    case Fl.Op.prim{_, _, _} Fl.Op.whole{+x1}:
      ff.Yes(p, s, k, t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.tup{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.con{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.ctor{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.fun{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.exp{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.prim{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.pick{+r, +a, +b, +x, +y} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      atom.two(ls, x, y, x1, y1, s, k, K1.and.r(Rc.Atom.is(ls, b, b1), Rc.Atom.is(ls, x, x1) && Rc.Atom.is(ls, y, y1), K1.and.r(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, x, x1) && Rc.Atom.is(ls, y, y1)), K1.and.r(Rc.Rel.same(r, r1), Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, x, x1) && Rc.Atom.is(ls, y, y1))), t))), h)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.whole{_}:
      ff.Yes(p, s, k, t)
    case Fl.Op.whole{_} Fl.Op.tup{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.whole{_} Fl.Op.con{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.whole{_} Fl.Op.ctor{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.whole{_} Fl.Op.fun{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.whole{_} Fl.Op.exp{_, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.whole{_} Fl.Op.prim{_, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.whole{_} Fl.Op.pick{_, _, _, _, _}:
      ff.Yes(p, s, k, t)
    case Fl.Op.whole{+x} Fl.Op.whole{+x1}:
      atom(ls, x, x1, s, k, t, h)

def atom.plain(a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), -G: Type, t: K1.Yes(Rc.Atom.is_plain(a)), h: K1.Yes(S.Atom.has(a, s, k))) -> G:
  match a:
    case Fl.Atom.loc{_}:
      K1.ff(G, h)
    case Fl.Atom.imm{Fl.Val.lab{_}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.opq{}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.lab{_}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.rfl{}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.opq{}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nat{_}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.u32{_}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.word{_, _}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.odd{_}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.fun{_, _}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.exp{_, _}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}}:
      K1.ff(G, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.con{_, _}}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      K1.ff(G, h)
    case Fl.Atom.imm{Fl.Val.u32{U32{_}}}:
      K1.ff(G, h)
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.nil{}}:
      K1.ff(G, t)
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      K1.ff(G, t)

# an operation that may be left out names nothing
def op.plain(o: Fl.Op, +s: Nt.Side, +k: Fun.Name(), -G: Data, +t: K1.Yes(Rc.Op.is_plain(o)), h: K1.Yes(S.Op.has(o, s, k))) -> G:
  match o:
    case Fl.Op.prim{_, _, _}:
      K1.ff(G, h)
    case Fl.Op.pick{_, _, _, +x, +y}:
      Boo.or.case(S.Atom.has(x, s, k), S.Atom.has(y, s, k), G, h, q => atom.plain(x, s, k, G, K1.and.l(Rc.Atom.is_plain(x), Rc.Atom.is_plain(y), t), q), q => atom.plain(y, s, k, G, K1.and.r(Rc.Atom.is_plain(x), Rc.Atom.is_plain(y), t), q))
    case Fl.Op.tup{_, _, _}:
      K1.ff(G, t)
    case Fl.Op.con{_, _}:
      K1.ff(G, t)
    case Fl.Op.whole{_}:
      K1.ff(G, t)
    case Fl.Op.ctor{_, _}:
      K1.ff(G, t)
    case Fl.Op.fun{_, _}:
      K1.ff(G, t)
    case Fl.Op.exp{_, _}:
      K1.ff(G, t)

# The codes in an instruction
# ---------------------------

def one(d: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(S.Code.has(Rc.Code.one(d), s, k))) -> K1.Yes(S.Code.has(d, s, k)):
  match d:
    case Fl.Code.op{+o0, +c}:
      Boo.or.r(S.Op.has(o0, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.push{+f, +l, +c}:
      Boo.or.r(Fun.Fn.is(f, s, k), Bool.or(S.Atoms.has(l, s, k), S.Code.has(c, s, k)), Boo.or.r(S.Atoms.has(l, s, k), S.Code.has(c, s, k), h))
    case Fl.Code.open{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.split{_, +a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.unpair{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.pair{_, +a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.data{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.rfl{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.mat{+a, _, +c, +d}:
      r.l(a, s, k, c, d, h)
    case Fl.Code.norm{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.arm{+a, _, _, +c, +o, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.or.has(o, s, k, d)), Boo.or.l(S.Code.has(c, s, k), S.or.has(o, s, k, d), h))
    case Fl.Code.more{+a, +c, +d}:
      r.l(a, s, k, c, d, h)
    case Fl.Code.num{_, +a, +c, +d}:
      r.l(a, s, k, c, d, h)
    case Fl.Code.test{_, _, _, +c, +d}:
      Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h)
    case Fl.Code.len{+a, +c, +d}:
      r.l(a, s, k, c, d, h)
    case Fl.Code.at{+a, _, _, +c, +d}:
      r.l(a, s, k, c, d, h)
    case Fl.Code.put{+a, _, _, +x, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Atom.has(x, s, k), S.or.has(c, s, k, d)), r.l(x, s, k, c, d, h))
    case Fl.Code.ret{_}:
      ff.has(d, s, k, h)
    case Fl.Code.eval{_}:
      ff.has(d, s, k, h)
    case Fl.Code.app{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.apply{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.jump{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.min{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.stuck{}:
      ff.has(d, s, k, h)

def two(d: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(S.Code.has(Rc.Code.two(d), s, k))) -> K1.Yes(S.Code.has(d, s, k)):
  match d:
    case Fl.Code.op{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.push{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.open{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.split{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.unpair{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.pair{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.data{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.rfl{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.mat{+a, _, +c, +d}:
      r.has(a, s, k, c, d, h)
    case Fl.Code.norm{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.arm{+a, _, _, +c, +o, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.or.has(o, s, k, d)), Boo.or.r(S.Code.has(c, s, k), S.or.has(o, s, k, d), Boo.or.l(S.Code.has(o, s, k), S.Code.has(d, s, k), h)))
    case Fl.Code.more{+a, +c, +d}:
      r.has(a, s, k, c, d, h)
    case Fl.Code.num{_, +a, +c, +d}:
      r.has(a, s, k, c, d, h)
    case Fl.Code.test{_, _, _, +c, +d}:
      Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h)
    case Fl.Code.len{+a, +c, +d}:
      r.has(a, s, k, c, d, h)
    case Fl.Code.at{+a, _, _, +c, +d}:
      r.has(a, s, k, c, d, h)
    case Fl.Code.put{+a, _, _, +x, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Atom.has(x, s, k), S.or.has(c, s, k, d)), r.has(x, s, k, c, d, h))
    case Fl.Code.ret{_}:
      ff.has(d, s, k, h)
    case Fl.Code.eval{_}:
      ff.has(d, s, k, h)
    case Fl.Code.app{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.apply{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.jump{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.min{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.stuck{}:
      ff.has(d, s, k, h)

def three(d: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(S.Code.has(Rc.Code.three(d), s, k))) -> K1.Yes(S.Code.has(d, s, k)):
  match d:
    case Fl.Code.op{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.push{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.open{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.split{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.unpair{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.pair{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.data{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.rfl{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.mat{+a, +j2, +c, +d}:
      K1.ff(K1.Yes(S.Code.has(Fl.Code.mat{a, j2, c, d}, s, k)), h)
    case Fl.Code.norm{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.arm{+a, _, _, +c, +o, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.or.has(o, s, k, d)), Boo.or.r(S.Code.has(c, s, k), S.or.has(o, s, k, d), Boo.or.r(S.Code.has(o, s, k), S.Code.has(d, s, k), h)))
    case Fl.Code.more{+a, +c, +d}:
      K1.ff(K1.Yes(S.Code.has(Fl.Code.more{a, c, d}, s, k)), h)
    case Fl.Code.num{+t, +a, +c, +d}:
      K1.ff(K1.Yes(S.Code.has(Fl.Code.num{t, a, c, d}, s, k)), h)
    case Fl.Code.test{+r, +a, +b, +c, +d}:
      K1.ff(K1.Yes(S.Code.has(Fl.Code.test{r, a, b, c, d}, s, k)), h)
    case Fl.Code.len{+a, +c, +d}:
      K1.ff(K1.Yes(S.Code.has(Fl.Code.len{a, c, d}, s, k)), h)
    case Fl.Code.at{+a, +b, +b2, +c, +d}:
      K1.ff(K1.Yes(S.Code.has(Fl.Code.at{a, b, b2, c, d}, s, k)), h)
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      K1.ff(K1.Yes(S.Code.has(Fl.Code.put{a, b, b2, x, c, d}, s, k)), h)
    case Fl.Code.ret{_}:
      ff.has(d, s, k, h)
    case Fl.Code.eval{_}:
      ff.has(d, s, k, h)
    case Fl.Code.app{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.apply{_, _, _}:
      ff.has(d, s, k, h)
    case Fl.Code.jump{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.min{_, _}:
      ff.has(d, s, k, h)
    case Fl.Code.stuck{}:
      ff.has(d, s, k, h)

# what an instruction itself names
def u.op(d0: Fl.Code, +ls: Rc.Levels(), +o0: Fl.Op, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Rc.Is.op(ls, o0, d0)), g: K1.Yes(S.Op.has(o0, s, k))) -> K1.Yes(S.Code.has(d0, s, k)):
  Is.op(d0, ls, o0, D => (@g: K1.Yes(S.Op.has(o0, s, k)) -> K1.Yes(S.Code.has(D, s, k))), h, +o01 => c2 => t0 => g => Boo.or.l(S.Op.has(o01, s, k), S.Code.has(c2, s, k), op(ls, o0, o01, s, k, t0, g)))(g)

def u.push(d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Rc.Is.push(ls, f, l, d0)), g: K1.Yes(Bool.or(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k)))) -> K1.Yes(S.Code.has(d0, s, k)):
  Is.push(d0, ls, f, l, D => (@g: K1.Yes(Bool.or(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k))) -> K1.Yes(S.Code.has(D, s, k))), h, +f1 => +l1 => +c2 => +t0 => g => (-t1 = Bool.or(S.Atoms.has(l1, s, k), S.Code.has(c2, s, k)); Boo.or.case(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), K1.Yes(S.Code.has(Fl.Code.push{f1, l1, c2}, s, k)), g, y0 => Boo.or.l(Fun.Fn.is(f1, s, k), t1, fn(f, f1, s, k, K1.and.l(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t0), y0)), y0 => Boo.or.r(Fun.Fn.is(f1, s, k), t1, Boo.or.l(S.Atoms.has(l1, s, k), S.Code.has(c2, s, k), atoms(ls, l, l1, s, k, K1.and.r(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t0), y0))))))(g)

def u.put(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Rc.Is.put(ls, a, b, b2, x, d0)), g: K1.Yes(Bool.or(S.Atom.has(a, s, k), S.Atom.has(x, s, k)))) -> K1.Yes(S.Code.has(d0, s, k)):
  Is.put(d0, ls, a, b, b2, x, D => (@g: K1.Yes(Bool.or(S.Atom.has(a, s, k), S.Atom.has(x, s, k))) -> K1.Yes(S.Code.has(D, s, k))), h, +a1 => +b1 => +b21 => +x1 => +c2 => +d2 => +t0 => g => (+t4 = Rc.Atom.is(ls, b, b1); (-t3 = Bool.or(S.Atom.has(x1, s, k), S.or.has(c2, s, k, d2)); (-t2 = Rc.Atom.is(ls, x, x1); (+t1 = Rc.Atom.is(ls, b2, b21); Boo.or.case(S.Atom.has(a, s, k), S.Atom.has(x, s, k), K1.Yes(S.Code.has(Fl.Code.put{a1, b1, b21, x1, c2, d2}, s, k)), g, y0 => Boo.or.l(S.Atom.has(a1, s, k), t3, atom(ls, a, a1, s, k, K1.and.l(Rc.Atom.is(ls, a, a1), t4 && (t1 && (t2)), t0), y0)), y0 => Boo.or.r(S.Atom.has(a1, s, k), t3, Boo.or.l(S.Atom.has(x1, s, k), S.or.has(c2, s, k, d2), atom(ls, x, x1, s, k, K1.and.r(t1, t2, K1.and.r(t4, t1 && (t2), K1.and.r(Rc.Atom.is(ls, a, a1), t4 && (t1 && (t2)), t0))), y0)))))))))(g)

# The walk
# --------

def V.has(v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match v:
    case Some{b}:
      S.Atom.has(b, s, k)
    case None{}:
      False{}

def or.has2(f: Fl.Code, +s: Nt.Side, +k: Fun.Name(), a: Fl.Atom, v: Maybe<&2, Fl.Atom>) -> Bool:
  Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)))


# what the new code names in a wrap
def Four(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  Bool.or(S.Code.has(d, s, k), or.has2(f, s, k, a, v))

def Out(t: Rc.Mode, +d: Fl.Code, +s: Nt.Side, +k: Fun.Name()) -> Data:
  match t:
    case Rc.Mode.same{}:
      K1.Yes(S.Code.has(d, s, k))
    case Rc.Mode.wrap{Rc.Wrap{+v, _, +a, _, _, _, _, _, +f, _, _}}:
      K1.Yes(Four(d, f, a, v, s, k))

def Go(+c: Fl.Code, +s: Nt.Side, +k: Fun.Name()) -> Type:
  @+t: Rc.Mode -> @+d: Fl.Code -> @+ls: Rc.Levels() -> @+m: Nat -> @+ks: Rc.Seens() -> @+h: K1.Yes(Rc.Same.code(c, t, d, ls, m, ks)) -> @g: K1.Yes(S.Code.has(c, s, k)) -> Out(t, d, s, k)

def four.sub(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Four(d, Rc.Code.one(f), a, v, s, k))) -> K1.Yes(Four(d, f, a, v, s, k)):
  +t4 = S.Atom.has(a, s, k)
  +t3 = S.Code.has(d, s, k)
  -t2 = or.has2(f, s, k, a, v)
  -t5 = K1.Yes(Bool.or(t3, t2))
  -t1 = Bool.or(t4, V.has(v, s, k))
  Boo.or.case(t3, Bool.or(S.Code.has(Rc.Code.one(f), s, k), t1), t5, h, y0 => Boo.or.l(t3, t2, y0), y0 => Boo.or.case(S.Code.has(Rc.Code.one(f), s, k), t1, t5, y0, y1 => Boo.or.r(t3, t2, Boo.or.l(S.Code.has(f, s, k), t1, one(f, s, k, y1))), y1 => Boo.or.case(t4, V.has(v, s, k), t5, y1, y2 => Boo.or.r(t3, t2, Boo.or.r(S.Code.has(f, s, k), t1, Boo.or.l(t4, V.has(v, s, k), y2))), y2 => Boo.or.r(t3, t2, Boo.or.r(S.Code.has(f, s, k), t1, Boo.or.r(t4, V.has(v, s, k), y2))))))

def four.d(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(S.Code.has(d, s, k))) -> K1.Yes(Four(d, f, a, v, s, k)):
  Boo.or.l(S.Code.has(d, s, k), or.has2(f, s, k, a, v), h)

def four.f(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(S.Code.has(f, s, k))) -> K1.Yes(Four(d, f, a, v, s, k)):
  Boo.or.r(S.Code.has(d, s, k), or.has2(f, s, k, a, v), Boo.or.l(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), h))

def four.a(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(S.Atom.has(a, s, k))) -> K1.Yes(Four(d, f, a, v, s, k)):
  Boo.or.r(S.Code.has(d, s, k), or.has2(f, s, k, a, v), Boo.or.r(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), Boo.or.l(S.Atom.has(a, s, k), V.has(v, s, k), h)))

def g.len(mo: Maybe<&2, Rc.Wrap>, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, +s: Nt.Side, +k: Fun.Name(), ihc: Go(c, s, k), ihd: Go(d, s, k), +q: {Rc.Mode.near(ls, a, d0, m) == mo : Maybe<&2, Rc.Wrap>}, +h: K1.Yes(Rc.Near.if(mo, u => Rc.Is.len(ls, a, d0) && (Te.code.one(c, d0, ls, m, ks) && Te.code.same(d, d0, ls, m, ks)), w => Te.code.wrap(c, w, d0, ls, m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks))), g: K1.Yes(Bool.or(S.Atom.has(a, s, k), S.or.has(c, s, k, d)))) -> K1.Yes(S.Code.has(d0, s, k)):
  match mo:
    case Some{+w}:
      -t9 = Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks)
      Boo.or.case(S.Atom.has(a, s, k), S.or.has(c, s, k, d), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Sh.near(d0, D4 => (@h4: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D4, s, k))), ls, a, m, w, q, +b3 => +k03 => +x3 => +d13 => +a23 => +f3 => +d24 => +t3 => u4 => h4 => Boo.or.l(S.Atom.has(b3, s, k), or.has(d13, s, k, a23, f3, d24), atom(ls, a, b3, s, k, K1.and.l(Rc.Atom.is(ls, a, b3), Fl.Atom.is_nil(k03) && (Rc.Atom.is(ls, a, a23) && (Rc.Atom.is_there(x3, m))), t3), h4)), +b3 => k03 => x3 => +v03 => d13 => +a23 => f3 => d24 => t3 => u4 => h4 => Boo.or.l(S.Atom.has(b3, s, k), Bool.or(S.Atom.has(v03, s, k), or.has(d13, s, k, a23, f3, d24)), atom(ls, a, b3, s, k, K1.and.l(Rc.Atom.is(ls, a, b3), Fl.Atom.is_nil(k03) && (Rc.Atom.is(ls, a, a23) && (Rc.Atom.is_there(x3, m) && (Rc.Atom.is_there(v03, m)))), t3), h4)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), K1.Yes(S.Code.has(d0, s, k)), y0, y1 => Sh.near(d0, D2 => (@h2: Out(Rc.Mode.wrap{w}, Rc.Code.one(D2), s, k) -> K1.Yes(S.Code.has(D2, s, k))), ls, a, m, w, q, +b => +k0 => +x => +d1 => +a2 => +f => +d22 => t => +u2 => h2 => (-t12 = S.Code.has(Fl.Code.len{a2, f, d22}, s, k); (-t11 = or.has(d1, s, k, a2, f, d22); (+t7 = S.Atom.has(b, s, k); (-t1 = K1.Yes(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d22}}, s, k)); Boo.or.case(S.Code.has(d1, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(t7, V.has(None{}, s, k))), t1, (%Equal.sym(Rc.Wrap, Te.start.more(b, x, ls, f, m), w, u2) : Out(Rc.Mode.wrap{_}, d1, s, k); h2), y03 => Boo.or.r(t7, t11, Boo.or.l(S.Code.has(d1, s, k), t12, y03)), y03 => Boo.or.case(S.Code.has(f, s, k), Bool.or(t7, V.has(None{}, s, k)), t1, y03, y13 => Boo.or.r(t7, t11, Boo.or.r(S.Code.has(d1, s, k), t12, r.l(a2, s, k, f, d22, y13))), y13 => Boo.or.case(t7, V.has(None{}, s, k), t1, y13, y2 => Boo.or.l(t7, t11, y2), y2 => K1.ff(t1, y2)))))))), +b => +k0 => +x => +v0 => +d1 => +a2 => +f => +d22 => t => u2 => h2 => (-t14 = V.has(Some{v0}, s, k); (-t13 = S.Code.has(Fl.Code.len{a2, f, d22}, s, k); (+t10 = S.Atom.has(v0, s, k); (-t8 = or.has(d1, s, k, a2, f, d22); (+t6 = S.Atom.has(b, s, k); (-t5 = K1.Yes(S.Code.has(Fl.Code.put{b, k0, x, v0, d1, Fl.Code.len{a2, f, d22}}, s, k)); (-t4 = Bool.or(t10, t8); Boo.or.case(S.Code.has(d1, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(t6, t14)), t5, (%Equal.sym(Rc.Wrap, Te.start.of2(v0, b, x, ls, f, m), w, u2) : Out(Rc.Mode.wrap{_}, d1, s, k); h2), y02 => Boo.or.r(t6, t4, Boo.or.r(t10, t8, Boo.or.l(S.Code.has(d1, s, k), t13, y02))), y02 => Boo.or.case(S.Code.has(f, s, k), Bool.or(t6, t14), t5, y02, y12 => Boo.or.r(t6, t4, Boo.or.r(t10, t8, Boo.or.r(S.Code.has(d1, s, k), t13, r.l(a2, s, k, f, d22, y12)))), y12 => Boo.or.case(t6, t14, t5, y12, y22 => Boo.or.l(t6, t4, y22), y22 => Boo.or.r(t6, t4, Boo.or.l(t10, t8, y22)))))))))))))(ihc(Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks, K1.and.l(Te.code.wrap(c, w, d0, ls, m, ks), t9, h), y1)), y1 => Sh.near(d0, D3 => (@h3: K1.Yes(S.Code.has(Rc.Code.two(Rc.Code.two(D3)), s, k)) -> K1.Yes(S.Code.has(D3, s, k))), ls, a, m, w, q, +b2 => k02 => x2 => +d12 => +a22 => +f2 => +d23 => t2 => u3 => h3 => Boo.or.r(S.Atom.has(b2, s, k), or.has(d12, s, k, a22, f2, d23), Boo.or.r(S.Code.has(d12, s, k), S.Code.has(Fl.Code.len{a22, f2, d23}, s, k), r.has(a22, s, k, f2, d23, h3))), b2 => k02 => x2 => +v02 => +d12 => +a22 => +f2 => +d23 => t2 => u3 => h3 => Boo.or.r(S.Atom.has(b2, s, k), Bool.or(S.Atom.has(v02, s, k), or.has(d12, s, k, a22, f2, d23)), Boo.or.r(S.Atom.has(v02, s, k), or.has(d12, s, k, a22, f2, d23), Boo.or.r(S.Code.has(d12, s, k), S.Code.has(Fl.Code.len{a22, f2, d23}, s, k), r.has(a22, s, k, f2, d23, h3)))))(ihd(Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks, K1.and.r(Te.code.wrap(c, w, d0, ls, m, ks), t9, h), y1))))
    case None{}:
      +t16 = Te.code.one(c, d0, ls, m, ks)
      -t15 = Te.code.same(d, d0, ls, m, ks)
      Boo.or.case(S.Atom.has(a, s, k), S.or.has(c, s, k, d), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.len(d0, ls, a, D => (@g2: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D, s, k))), K1.and.l(Rc.Is.len(ls, a, d0), t16 && t15, h), +a1 => c2 => d2 => t0 => g2 => Boo.or.l(S.Atom.has(a1, s, k), S.or.has(c2, s, k, d2), atom(ls, a, a1, s, k, t0, g2)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), K1.Yes(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, K1.and.l(t16, t15, K1.and.r(Rc.Is.len(ls, a, d0), t16 && (t15), h)), y1)), y1 => two(d0, s, k, ihd(Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, K1.and.r(t16, t15, K1.and.r(Rc.Is.len(ls, a, d0), t16 && (t15), h)), y1))))

def g.op(z: Bool, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +o: Fl.Op, +c: Fl.Code, +d0: Fl.Code, +s: Nt.Side, +k: Fun.Name(), ihc: Go(c, s, k), +q: {Rc.Is.op(ls, o, d0) == z : Bool}, +h: K1.Yes(Rc.Bool.if(z, u => Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m)), u => Rc.Op.is_plain(o) && Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks))), g: K1.Yes(Bool.or(S.Op.has(o, s, k), S.Code.has(c, s, k)))) -> K1.Yes(S.Code.has(d0, s, k)):
  match z:
    case True{}:
      Boo.or.case(S.Op.has(o, s, k), S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => u.op(d0, ls, o, s, k, q, y0), y0 => one(d0, s, k, ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m), h, y0)))
    case False{}:
      -t1 = Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks)
      Boo.or.case(S.Op.has(o, s, k), S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => op.plain(o, s, k, K1.Yes(S.Code.has(d0, s, k)), K1.and.l(Rc.Op.is_plain(o), t1, h), y0), y0 => ihc(Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks, K1.and.r(Rc.Op.is_plain(o), t1, h), y0))

def walk(c0: Fl.Code, t: Rc.Mode, +d0: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +s: Nt.Side, +k: Fun.Name(), +h: K1.Yes(Rc.Same.code(c0, t, d0, ls, m, ks)), g: K1.Yes(S.Code.has(c0, s, k))) -> Out(t, d0, s, k):
  match c0 t:
    case Fl.Code.op{+o0, +c} Rc.Mode.same{}:
      g.op(Rc.Is.op(ls, o0, d0), ls, m, ks, o0, c, d0, s, k, (t9 => d9 => l9 => m9 => k9 => h9 => g9 => walk(c, t9, d9, l9, m9, k9, s, k, h9, g9)), {==}, h, g)
    case Fl.Code.op{+o0, +c} Rc.Mode.wrap{Rc.Wrap{+v9, +got, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      +t2: Rc.Mode = Rc.Mode.wrap{Rc.Wrap{v9, got, a9, x9, n9, Rc.Wrap.sub(n9, s9, l9, o0), Rc.Wrap.and(s9, x9, ls, i9, l9, o0), 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}
      -t3 = Rc.Same.code(c, t2, d0, Rc.Levels.add(ls, None{}), m, ks)
      Boo.or.case(S.Op.has(o0, s, k), S.Code.has(c, s, k), K1.Yes(Four(d0, f9, a9, v9, s, k)), g, y0 => four.f(d0, f9, a9, v9, s, k, u.op(f9, zs, o0, s, k, K1.and.l(Rc.Is.op(zs, o0, f9), t3, h), y0)), y0 => four.sub(d0, f9, a9, v9, s, k, walk(c, t2, d0, Rc.Levels.add(ls, None{}), m, ks, s, k, K1.and.r(Rc.Is.op(zs, o0, f9), t3, h), y0)))
    case Fl.Code.push{+f, +l, +c} Rc.Mode.same{}:
      +t5 = S.Atoms.has(l, s, k)
      +t4 = K1.and.l(Rc.Is.push(ls, f, l, d0), Te.code.one2(c, t, d0, ls, m, ks), h)
      Boo.or.case(Fun.Fn.is(f, s, k), Bool.or(t5, S.Code.has(c, s, k)), K1.Yes(S.Code.has(d0, s, k)), g, y0 => u.push(d0, ls, f, l, s, k, t4, Boo.or.l(Fun.Fn.is(f, s, k), t5, y0)), y0 => Boo.or.case(t5, S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), y0, y1 => u.push(d0, ls, f, l, s, k, t4, Boo.or.r(Fun.Fn.is(f, s, k), t5, y1)), y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K1.and.r(Rc.Is.push(ls, f, l, d0), Te.code.one2(c, t, d0, ls, m, ks), h), y1))))
    case Fl.Code.push{_, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.open{+a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.open(d0, ls, a, D => (@g2: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D, s, k))), K1.and.l(Rc.Is.open(ls, a, d0), Te.code.one3(c, t, d0, ls, m, ks), h), +a1 => c2 => t0 => g2 => Boo.or.l(S.Atom.has(a1, s, k), S.Code.has(c2, s, k), atom(ls, a, a1, s, k, t0, g2)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, K1.and.r(Rc.Is.open(ls, a, d0), Te.code.one3(c, t, d0, ls, m, ks), h), y0)))
    case Fl.Code.open{_, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.split{+q, +a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.split(d0, ls, q, a, D2 => (@g3: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D2, s, k))), K1.and.l(Rc.Is.split(ls, q, a, d0), Te.code.one3(c, t, d0, ls, m, ks), h), q1 => +a12 => c22 => t02 => g3 => Boo.or.l(S.Atom.has(a12, s, k), S.Code.has(c22, s, k), atom(ls, a, a12, s, k, K1.and.r(Sd.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a12), t02), g3)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, K1.and.r(Rc.Is.split(ls, q, a, d0), Te.code.one3(c, t, d0, ls, m, ks), h), y0)))
    case Fl.Code.split{_, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.unpair{+a, +c} Rc.Mode.same{}:
      -t6 = Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks)
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.unpair(d0, ls, a, D3 => (@g4: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D3, s, k))), K1.and.l(Rc.Is.unpair(ls, a, d0), t6, h), +a13 => c23 => t03 => g4 => Boo.or.l(S.Atom.has(a13, s, k), S.Code.has(c23, s, k), atom(ls, a, a13, s, k, t03, g4)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks, s, k, K1.and.r(Rc.Is.unpair(ls, a, d0), t6, h), y0)))
    case Fl.Code.unpair{_, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.pair{+q, +a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.pair(d0, ls, q, a, D4 => (@g5: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D4, s, k))), K1.and.l(Rc.Is.pair(ls, q, a, d0), Te.code.one3(c, t, d0, ls, m, ks), h), q12 => +a14 => c24 => t04 => g5 => Boo.or.l(S.Atom.has(a14, s, k), S.Code.has(c24, s, k), atom(ls, a, a14, s, k, K1.and.r(Sd.Bool.is_eq(q, q12), Rc.Atom.is(ls, a, a14), t04), g5)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, K1.and.r(Rc.Is.pair(ls, q, a, d0), Te.code.one3(c, t, d0, ls, m, ks), h), y0)))
    case Fl.Code.pair{_, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.data{+a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.data(d0, ls, a, D5 => (@g6: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D5, s, k))), K1.and.l(Rc.Is.data(ls, a, d0), Te.code.one2(c, t, d0, ls, m, ks), h), +a15 => c25 => t05 => g6 => Boo.or.l(S.Atom.has(a15, s, k), S.Code.has(c25, s, k), atom(ls, a, a15, s, k, t05, g6)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K1.and.r(Rc.Is.data(ls, a, d0), Te.code.one2(c, t, d0, ls, m, ks), h), y0)))
    case Fl.Code.data{_, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.rfl{+a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.rfl(d0, ls, a, D6 => (@g7: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D6, s, k))), K1.and.l(Rc.Is.rfl(ls, a, d0), Te.code.one2(c, t, d0, ls, m, ks), h), +a16 => c26 => t06 => g7 => Boo.or.l(S.Atom.has(a16, s, k), S.Code.has(c26, s, k), atom(ls, a, a16, s, k, t06, g7)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K1.and.r(Rc.Is.rfl(ls, a, d0), Te.code.one2(c, t, d0, ls, m, ks), h), y0)))
    case Fl.Code.rfl{_, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.mat{+a, +j2, +c, +d} Rc.Mode.same{}:
      +t10 = Rc.Is.mat(ls, a, j2, d0)
      -t8 = Te.code.two(d, t, d0, ls, m, ks)
      +t7 = Te.code.one2(c, t, d0, ls, m, ks)
      Boo.or.case(S.Atom.has(a, s, k), S.or.has(c, s, k, d), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.mat(d0, ls, a, j2, D7 => (@g8: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D7, s, k))), K1.and.l(t10, t7 && (t8), h), +a17 => k1 => c27 => d2 => t07 => g8 => Boo.or.l(S.Atom.has(a17, s, k), S.or.has(c27, s, k, d2), atom(ls, a, a17, s, k, K1.and.l(Rc.Atom.is(ls, a, a17), Nm.Name.same(j2, k1), t07), g8)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), K1.Yes(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K1.and.l(t7, t8, K1.and.r(t10, t7 && (t8), h)), y1)), y1 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K1.and.r(t7, t8, K1.and.r(t10, t7 && (t8), h)), y1))))
    case Fl.Code.mat{_, _, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.norm{+a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.norm(d0, ls, a, D8 => (@g10: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D8, s, k))), K1.and.l(Rc.Is.norm(ls, a, d0), Te2.code.one(c, t, d0, ls, m, ks), h), +a18 => c28 => t08 => g10 => Boo.or.l(S.Atom.has(a18, s, k), S.Code.has(c28, s, k), atom(ls, a, a18, s, k, t08, g10)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, K1.and.r(Rc.Is.norm(ls, a, d0), Te2.code.one(c, t, d0, ls, m, ks), h), y0)))
    case Fl.Code.norm{_, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.arm{+a, +j2, +n0, +c, +o, +d} Rc.Mode.same{}:
      -t15 = K1.Yes(S.Code.has(d0, s, k))
      +t14 = Rc.Is.arm(ls, a, j2, n0, d0)
      +t13 = Te.code.more(c, t, d0, ls, n0, m, ks)
      +t12 = Te.code.two(o, t, d0, ls, m, ks)
      -t11 = Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks)
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.or.has(o, s, k, d)), t15, g, y0 => Is.arm(d0, ls, a, j2, n0, D9 => (@g11: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D9, s, k))), K1.and.l(t14, t13 && (t12 && (t11)), h), +a19 => k12 => n01 => c29 => o2 => d22 => t09 => g11 => Boo.or.l(S.Atom.has(a19, s, k), Bool.or(S.Code.has(c29, s, k), S.or.has(o2, s, k, d22)), atom(ls, a, a19, s, k, K1.and.l(Rc.Atom.is(ls, a, a19), Nm.Name.same(j2, k12) && (Nat.is_eq(n0, n01)), t09), g11)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.or.has(o, s, k, d), t15, y0, y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks, s, k, K1.and.l(t13, t12 && (t11), K1.and.r(t14, t13 && (t12 && (t11)), h)), y1)), y1 => Boo.or.case(S.Code.has(o, s, k), S.Code.has(d, s, k), t15, y1, y2 => two(d0, s, k, walk(o, t, Rc.Code.two(d0), ls, m, ks, s, k, K1.and.l(t12, t11, K1.and.r(t13, t12 && (t11), K1.and.r(t14, t13 && (t12 && (t11)), h))), y2)), y2 => three(d0, s, k, walk(d, t, Rc.Code.three(d0), ls, m, ks, s, k, K1.and.r(t12, t11, K1.and.r(t13, t12 && (t11), K1.and.r(t14, t13 && (t12 && (t11)), h))), y2)))))
    case Fl.Code.arm{_, _, _, _, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.more{+a, +c, +d} Rc.Mode.same{}:
      -t17 = Te.code.two(d, t, d0, ls, m, ks)
      +t16 = Te.code.one2(c, t, d0, ls, m, ks)
      Boo.or.case(S.Atom.has(a, s, k), S.or.has(c, s, k, d), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.more(d0, ls, a, D10 => (@g12: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D10, s, k))), K1.and.l(Rc.Is.more(ls, a, d0), t16 && (t17), h), +a110 => c210 => d23 => t010 => g12 => Boo.or.l(S.Atom.has(a110, s, k), S.or.has(c210, s, k, d23), atom(ls, a, a110, s, k, t010, g12)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), K1.Yes(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K1.and.l(t16, t17, K1.and.r(Rc.Is.more(ls, a, d0), t16 && (t17), h)), y1)), y1 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K1.and.r(t16, t17, K1.and.r(Rc.Is.more(ls, a, d0), t16 && (t17), h)), y1))))
    case Fl.Code.more{_, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.num{+t, +a, +c, +d} Rc.Mode.same{}:
      +t20 = Rc.Is.num(ls, t, a, d0)
      -t19 = Te.code.same(d, d0, ls, m, ks)
      +t18 = Te.code.same2(c, d0, ls, m, ks)
      Boo.or.case(S.Atom.has(a, s, k), S.or.has(c, s, k, d), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.num(d0, ls, t, a, D11 => (@g13: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D11, s, k))), K1.and.l(t20, t18 && (t19), h), t1 => +a111 => c211 => d24 => t011 => g13 => Boo.or.l(S.Atom.has(a111, s, k), S.or.has(c211, s, k, d24), atom(ls, a, a111, s, k, K1.and.r(Nt.Num.is_eq(t, t1), Rc.Atom.is(ls, a, a111), t011), g13)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), K1.Yes(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks, s, k, K1.and.l(t18, t19, K1.and.r(t20, t18 && (t19), h)), y1)), y1 => two(d0, s, k, walk(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, s, k, K1.and.r(t18, t19, K1.and.r(t20, t18 && (t19), h)), y1))))
    case Fl.Code.num{_, _, _, _} Rc.Mode.wrap{+w8}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.test{+r, +a, +b, +c, +d} Rc.Mode.same{}:
      -t23 = Te.code.two(d, t, d0, ls, m, ks)
      +t22 = Te.code.one2(c, t, d0, ls, m, ks)
      +t21 = K1.and.r(Rc.Is.test(ls, r, a, b, d0), t22 && (t23), h)
      Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), K1.Yes(S.Code.has(d0, s, k)), g, y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K1.and.l(t22, t23, t21), y0)), y0 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K1.and.r(t22, t23, t21), y0)))
    case Fl.Code.test{_, _, _, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.len{+a, +c, +d} Rc.Mode.same{}:
      g.len(Rc.Mode.near(ls, a, d0, m), ls, m, ks, a, c, d, d0, s, k, (t9 => d9 => l9 => m9 => k9 => h9 => g9 => walk(c, t9, d9, l9, m9, k9, s, k, h9, g9)), (t9 => d9 => l9 => m9 => k9 => h9 => g9 => walk(d, t9, d9, l9, m9, k9, s, k, h9, g9)), {==}, h, g)
    case Fl.Code.len{_, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.same{}:
      +t26 = Rc.Is.at(ls, a, b, b2, d0)
      -t25 = Te.code.two(d, t, d0, ls, m, ks)
      +t24 = Te2.code.one(c, t, d0, ls, m, ks)
      Boo.or.case(S.Atom.has(a, s, k), S.or.has(c, s, k, d), K1.Yes(S.Code.has(d0, s, k)), g, y0 => Is.at(d0, ls, a, b, b2, D12 => (@g14: K1.Yes(S.Atom.has(a, s, k)) -> K1.Yes(S.Code.has(D12, s, k))), K1.and.l(t26, t24 && (t25), h), +a112 => b1 => b21 => c212 => d25 => t012 => g14 => Boo.or.l(S.Atom.has(a112, s, k), S.or.has(c212, s, k, d25), atom(ls, a, a112, s, k, K1.and.l(Rc.Atom.is(ls, a, a112), Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21)), t012), g14)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), K1.Yes(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, K1.and.l(t24, t25, K1.and.r(t26, t24 && (t25), h)), y1)), y1 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K1.and.r(t24, t25, K1.and.r(t26, t24 && (t25), h)), y1))))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, _, +a9, _, +n9, _, +i9, _, +f9, +zs, +z}}:
      +t29 = Rc.Wrap.is(ls, a9, n9, i9, a, b, b2)
      +t28 = Te.code.add(c, d0, ls, m, ks)
      -t27 = Te.code.same3(d, f9, zs, z, ks)
      Boo.or.case(S.Atom.has(a, s, k), S.or.has(c, s, k, d), K1.Yes(Four(d0, f9, a9, None{}, s, k)), g, y0 => four.a(d0, f9, a9, None{}, s, k, atom(ls, a, a9, s, k, K1.and.l(Rc.Atom.is(ls, a, a9), Rc.Atom.is_loc(b, n9) && Rc.Level.has(i9, b2), K1.and.l(t29, t28 && (t27), h)), y0)), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), K1.Yes(Four(d0, f9, a9, None{}, s, k)), y0, y1 => four.d(d0, f9, a9, None{}, s, k, walk(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, s, k, K1.and.l(t28, t27, K1.and.r(t29, t28 && (t27), h)), y1)), y1 => four.f(d0, f9, a9, None{}, s, k, walk(d, Rc.Mode.same{}, f9, zs, z, ks, s, k, K1.and.r(t28, t27, K1.and.r(t29, t28 && (t27), h)), y1))))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      +t34 = Rc.Is.at(zs, a, b, b2, f9)
      +t33: Rc.Mode = Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}
      -t32 = Te.code.same(d, f9, zs, z, ks)
      +t30 = Rc.Same.code(c, t33, d0, Rc.Levels.add(ls, None{}), m, ks)
      +t31 = K1.and.r(t34, t30 && (t32), K1.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), t34 && (t30 && (t32)), h))
      Boo.or.case(S.Atom.has(a, s, k), S.or.has(c, s, k, d), K1.Yes(Four(d0, f9, a9, Some{v9}, s, k)), g, y0 => four.a(d0, f9, a9, Some{v9}, s, k, atom(ls, a, a9, s, k, K1.and.l(Rc.Atom.is(ls, a, a9), Rc.Atom.is_loc(b, n9) && Rc.Level.has(i9, b2), K1.and.l(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), t34 && (t30 && (t32)), h)), y0)), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), K1.Yes(Four(d0, f9, a9, Some{v9}, s, k)), y0, y1 => four.sub(d0, f9, a9, Some{v9}, s, k, walk(c, t33, d0, Rc.Levels.add(ls, None{}), m, ks, s, k, K1.and.l(t30, t32, t31), y1)), y1 => four.f(d0, f9, a9, Some{v9}, s, k, two(f9, s, k, walk(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks, s, k, K1.and.r(t30, t32, t31), y1)))))
    case Fl.Code.at{_, _, _, _, _} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K1.ff(Out(Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), h)
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.same{}:
      +t39 = S.Atom.has(x, s, k)
      -t38 = K1.Yes(S.Code.has(d0, s, k))
      +t37 = Rc.Is.put(ls, a, b, b2, x, d0)
      -t36 = Te.code.two(d, t, d0, ls, m, ks)
      +t35 = Te2.code.one(c, t, d0, ls, m, ks)
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(t39, S.or.has(c, s, k, d)), t38, g, y0 => u.put(d0, ls, a, b, b2, x, s, k, K1.and.l(t37, t35 && (t36), h), Boo.or.l(S.Atom.has(a, s, k), t39, y0)), y0 => Boo.or.case(t39, S.or.has(c, s, k, d), t38, y0, y1 => u.put(d0, ls, a, b, b2, x, s, k, K1.and.l(t37, t35 && (t36), h), Boo.or.r(S.Atom.has(a, s, k), t39, y1)), y1 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), t38, y1, y2 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, K1.and.l(t35, t36, K1.and.r(t37, t35 && (t36), h)), y2)), y2 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K1.and.r(t35, t36, K1.and.r(t37, t35 && (t36), h)), y2)))))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, _, +n9, _, +i9, _, +f9, +zs, +z}}:
      -t45 = Bool.or(S.Atom.has(a9, s, k), V.has(Some{v9}, s, k))
      -t44 = K1.Yes(Four(d0, f9, a9, Some{v9}, s, k))
      +t43 = Rc.Atom.is(ls, x, v9)
      +t42 = Te.code.add(c, d0, ls, m, ks)
      -t41 = Te.code.same3(d, f9, zs, z, ks)
      +t40 = K1.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), t43 && (t42 && (t41)), h)
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Atom.has(x, s, k), S.or.has(c, s, k, d)), t44, g, y0 => four.a(d0, f9, a9, Some{v9}, s, k, atom(ls, a, a9, s, k, K1.and.l(Rc.Atom.is(ls, a, a9), Rc.Atom.is_loc(b, n9) && Rc.Level.has(i9, b2), K1.and.l(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), t43 && (t42 && (t41)), h)), y0)), y0 => Boo.or.case(S.Atom.has(x, s, k), S.or.has(c, s, k, d), t44, y0, y1 => Boo.or.r(S.Code.has(d0, s, k), Bool.or(S.Code.has(f9, s, k), t45), Boo.or.r(S.Code.has(f9, s, k), t45, Boo.or.r(S.Atom.has(a9, s, k), V.has(Some{v9}, s, k), atom(ls, x, v9, s, k, K1.and.l(t43, t42 && (t41), t40), y1)))), y1 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), t44, y1, y2 => four.d(d0, f9, a9, Some{v9}, s, k, walk(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, s, k, K1.and.l(t42, t41, K1.and.r(t43, t42 && (t41), t40)), y2)), y2 => four.f(d0, f9, a9, Some{v9}, s, k, walk(d, Rc.Mode.same{}, f9, zs, z, ks, s, k, K1.and.r(t42, t41, K1.and.r(t43, t42 && (t41), t40)), y2)))))
    case Fl.Code.put{+a, +b, +b2, _, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K1.ff(Out(Rc.Mode.wrap{Rc.Wrap{None{}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), K1.and.l(False{}, Te.code.add(c, d0, ls, m, ks) && (Te.code.same3(d, f9, zs, z, ks)), K1.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), False{} && (Te.code.add(c, d0, ls, m, ks) && (Te.code.same3(d, f9, zs, z, ks))), h)))
    case Fl.Code.put{_, _, _, _, _, _} Rc.Mode.wrap{Rc.Wrap{+v9, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K1.ff(Out(Rc.Mode.wrap{Rc.Wrap{v9, False{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), h)
    case Fl.Code.ret{+a} Rc.Mode.same{}:
      Is.ret(d0, ls, a, D13 => (@g15: K1.Yes(S.Code.has(Fl.Code.ret{a}, s, k)) -> K1.Yes(S.Code.has(D13, s, k))), h, a113 => t013 => g15 => atom(ls, a, a113, s, k, t013, g15))(g)
    case Fl.Code.ret{_} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.eval{+a} Rc.Mode.same{}:
      Is.eval(d0, ls, a, D14 => (@g16: K1.Yes(S.Code.has(Fl.Code.eval{a}, s, k)) -> K1.Yes(S.Code.has(D14, s, k))), h, a114 => t014 => g16 => atom(ls, a, a114, s, k, t014, g16))(g)
    case Fl.Code.eval{_} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.app{+q, +a, +b} Rc.Mode.same{}:
      Is.app(d0, ls, q, a, b, D15 => (@g17: K1.Yes(S.Code.has(Fl.Code.app{q, a, b}, s, k)) -> K1.Yes(S.Code.has(D15, s, k))), h, +q13 => +a115 => +b12 => +t015 => g17 => (-t48 = Rc.Atom.is(ls, b, b12); (+t47 = Rc.Atom.is(ls, a, a115); (+t46 = K1.and.r(Sd.Bool.is_eq(q, q13), t47 && (t48), t015); Boo.or.case(S.Atom.has(a, s, k), S.Atom.has(b, s, k), K1.Yes(S.Code.has(Fl.Code.app{q13, a115, b12}, s, k)), g17, y02 => Boo.or.l(S.Atom.has(a115, s, k), S.Atom.has(b12, s, k), atom(ls, a, a115, s, k, K1.and.l(t47, t48, t46), y02)), y02 => Boo.or.r(S.Atom.has(a115, s, k), S.Atom.has(b12, s, k), atom(ls, b, b12, s, k, K1.and.r(t47, t48, t46), y02)))))))(g)
    case Fl.Code.app{_, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.apply{+q, +a, +b} Rc.Mode.same{}:
      Is.apply(d0, ls, q, a, b, D16 => (@g18: K1.Yes(S.Code.has(Fl.Code.apply{q, a, b}, s, k)) -> K1.Yes(S.Code.has(D16, s, k))), h, +q14 => +a116 => +b13 => +t016 => g18 => (-t51 = Rc.Atom.is(ls, b, b13); (+t50 = Rc.Atom.is(ls, a, a116); (+t49 = K1.and.r(Sd.Bool.is_eq(q, q14), t50 && (t51), t016); Boo.or.case(S.Atom.has(a, s, k), S.Atom.has(b, s, k), K1.Yes(S.Code.has(Fl.Code.apply{q14, a116, b13}, s, k)), g18, y03 => Boo.or.l(S.Atom.has(a116, s, k), S.Atom.has(b13, s, k), atom(ls, a, a116, s, k, K1.and.l(t50, t51, t49), y03)), y03 => Boo.or.r(S.Atom.has(a116, s, k), S.Atom.has(b13, s, k), atom(ls, b, b13, s, k, K1.and.r(t50, t51, t49), y03)))))))(g)
    case Fl.Code.apply{_, _, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.jump{+f, +l} Rc.Mode.same{}:
      Is.jump(d0, ls, f, l, D17 => (@g19: K1.Yes(S.Code.has(Fl.Code.jump{f, l}, s, k)) -> K1.Yes(S.Code.has(D17, s, k))), h, +f1 => +l1 => +t017 => g19 => Boo.or.case(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), K1.Yes(S.Code.has(Fl.Code.jump{f1, l1}, s, k)), g19, y04 => Boo.or.l(Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k), fn(f, f1, s, k, K1.and.l(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t017), y04)), y04 => Boo.or.r(Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k), atoms(ls, l, l1, s, k, K1.and.r(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t017), y04))))(g)
    case Fl.Code.jump{_, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.min{+a, +b} Rc.Mode.same{}:
      Is.min(d0, ls, a, b, D18 => (@g20: K1.Yes(S.Code.has(Fl.Code.min{a, b}, s, k)) -> K1.Yes(S.Code.has(D18, s, k))), h, +a117 => +b14 => +t018 => g20 => Boo.or.case(S.Atom.has(a, s, k), S.Atom.has(b, s, k), K1.Yes(S.Code.has(Fl.Code.min{a117, b14}, s, k)), g20, y05 => Boo.or.l(S.Atom.has(a117, s, k), S.Atom.has(b14, s, k), atom(ls, a, a117, s, k, K1.and.l(Rc.Atom.is(ls, a, a117), Rc.Atom.is(ls, b, b14), t018), y05)), y05 => Boo.or.r(S.Atom.has(a117, s, k), S.Atom.has(b14, s, k), atom(ls, b, b14, s, k, K1.and.r(Rc.Atom.is(ls, a, a117), Rc.Atom.is(ls, b, b14), t018), y05))))(g)
    case Fl.Code.min{_, _} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
    case Fl.Code.stuck{} Rc.Mode.same{}:
      ff.has(d0, s, k, g)
    case Fl.Code.stuck{} Rc.Mode.wrap{_}:
      K1.ff(Out(t, d0, s, k), h)
