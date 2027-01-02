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
import ./kit.bend as K
import ./walk_sel.bend as S
import ./fun_names.bend as Fun
import ../../../Shared/proofs/bools.bend as Boo
import ../../Native/proofs/same.bend as Sam

# Atoms and operations
# --------------------

def atom(+ls: Rc.Levels(), a: Fl.Atom, b: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), t: Q.T(Rc.Atom.is(ls, a, b)), h: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Atom.has(b, s, k)):
  match a b:
    case Fl.Atom.imm{+v} Fl.Atom.imm{+w}:
      %Q.val.eq(v, w, t) : Boo.True(S.Atom.has(Fl.Atom.imm{_}, s, k))
      h
    case Fl.Atom.imm{_} Fl.Atom.loc{_}:
      K.ff(Boo.True(S.Atom.has(b, s, k)), t)
    case Fl.Atom.loc{_} Fl.Atom.imm{_}:
      K.ff(Boo.True(S.Atom.has(b, s, k)), h)
    case Fl.Atom.loc{_} Fl.Atom.loc{_}:
      h

def atoms(+ls: Rc.Levels(), as: Y.Atms(), bs: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Rc.Atoms.are(ls, as, bs)), h: Boo.True(S.Atoms.has(as, s, k))) -> Boo.True(S.Atoms.has(bs, s, k)):
  match as bs:
    case Nil{} Nil{}:
      h
    case Con{+a, +r} Con{+b, +q}:
      Boo.or.map(S.Atom.has(a, s, k), S.Atoms.has(r, s, k), S.Atom.has(b, s, k), S.Atoms.has(q, s, k), h, x => atom(ls, a, b, s, k, K.and.l(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, q), t), x), x => atoms(ls, r, q, s, k, K.and.r(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, q), t), x))
    case Nil{} Con{_, _}:
      K.ff(Boo.True(S.Atoms.has(bs, s, k)), t)
    case Con{_, _} Nil{}:
      K.ff(Boo.True(S.Atoms.has(bs, s, k)), t)

def fn(+f: Nt.Fn, +g: Nt.Fn, +s: Nt.Side, +k: Fun.Name(), t: Q.T(Nt.Fn.is_eq(f, g)), h: Boo.True(Fun.Fn.is(f, s, k))) -> Boo.True(Fun.Fn.is(g, s, k)):
  %Sam.fn.eq(f, g, t) : Boo.True(Fun.Fn.is(_, s, k))
  h

def atom.two(+ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +a1: Fl.Atom, +b1: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Rc.Atom.is(ls, a, a1) && Rc.Atom.is(ls, b, b1)), h: Boo.True(Bool.or(S.Atom.has(a, s, k), S.Atom.has(b, s, k)))) -> Boo.True(Bool.or(S.Atom.has(a1, s, k), S.Atom.has(b1, s, k))):
  Boo.or.map(S.Atom.has(a, s, k), S.Atom.has(b, s, k), S.Atom.has(a1, s, k), S.Atom.has(b1, s, k), h, x => atom(ls, a, a1, s, k, K.and.l(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), t), x), x => atom(ls, b, b1, s, k, K.and.r(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), t), x))

def fn.atoms(+ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), +f1: Nt.Fn, +l1: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Nt.Fn.is_eq(f, f1) && Rc.Atoms.are(ls, l, l1)), h: Boo.True(Bool.or(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k)))) -> Boo.True(Bool.or(Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k))):
  Boo.or.map(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k), h, x => fn(f, f1, s, k, K.and.l(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t), x), x => atoms(ls, l, l1, s, k, K.and.r(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t), x))

def op(+ls: Rc.Levels(), o: Fl.Op, p: Fl.Op, +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Rc.Op.is(ls, o, p)), h: Boo.True(S.Op.has(o, s, k))) -> Boo.True(S.Op.has(p, s, k)):
  match o p:
    case Fl.Op.tup{+q, +a, +b} Fl.Op.tup{+q1, +a1, +b1}:
      atom.two(ls, a, b, a1, b1, s, k, K.and.r(Nt.Quan.is_eq(q, q1), Rc.Atom.is(ls, a, a1) && Rc.Atom.is(ls, b, b1), t), h)
    case Fl.Op.tup{_, _, _} Fl.Op.con{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.tup{_, _, _} Fl.Op.ctor{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.tup{_, _, _} Fl.Op.fun{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.tup{_, _, _} Fl.Op.exp{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.tup{_, _, _} Fl.Op.prim{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.tup{_, _, _} Fl.Op.pick{_, _, _, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.tup{_, _, _} Fl.Op.whole{_}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.con{_, _} Fl.Op.tup{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.con{+a, +b} Fl.Op.con{+a1, +b1}:
      atom.two(ls, a, b, a1, b1, s, k, t, h)
    case Fl.Op.con{_, _} Fl.Op.ctor{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.con{_, _} Fl.Op.fun{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.con{_, _} Fl.Op.exp{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.con{_, _} Fl.Op.prim{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.con{_, _} Fl.Op.pick{_, _, _, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.con{_, _} Fl.Op.whole{_}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.ctor{_, _} Fl.Op.tup{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.ctor{_, _} Fl.Op.con{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.ctor{+j, +l} Fl.Op.ctor{+j1, +l1}:
      atoms(ls, l, l1, s, k, K.and.r(Nm.Name.same(j, j1), Rc.Atoms.are(ls, l, l1), t), h)
    case Fl.Op.ctor{_, _} Fl.Op.fun{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.ctor{_, _} Fl.Op.exp{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.ctor{_, _} Fl.Op.prim{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.ctor{_, _} Fl.Op.pick{_, _, _, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.ctor{_, _} Fl.Op.whole{_}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.fun{_, _} Fl.Op.tup{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.fun{_, _} Fl.Op.con{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.fun{_, _} Fl.Op.ctor{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.fun{+f, +l} Fl.Op.fun{+f1, +l1}:
      fn.atoms(ls, f, l, f1, l1, s, k, t, h)
    case Fl.Op.fun{_, _} Fl.Op.exp{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.fun{_, _} Fl.Op.prim{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.fun{_, _} Fl.Op.pick{_, _, _, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.fun{_, _} Fl.Op.whole{_}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.exp{_, _} Fl.Op.tup{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.exp{_, _} Fl.Op.con{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.exp{_, _} Fl.Op.ctor{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.exp{_, _} Fl.Op.fun{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.exp{+f, +l} Fl.Op.exp{+f1, +l1}:
      fn.atoms(ls, f, l, f1, l1, s, k, t, h)
    case Fl.Op.exp{_, _} Fl.Op.prim{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.exp{_, _} Fl.Op.pick{_, _, _, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.exp{_, _} Fl.Op.whole{_}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.prim{_, _, _} Fl.Op.tup{+q1, +a1, +b1}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.prim{_, _, _} Fl.Op.con{+a1, +b1}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.prim{_, _, _} Fl.Op.ctor{+j1, +l1}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.prim{_, _, _} Fl.Op.fun{+f1, +l1}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.prim{_, _, _} Fl.Op.exp{+f1, +l1}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.prim{_, _, _} Fl.Op.prim{_, _, _}:
      h
    case Fl.Op.prim{_, _, _} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.prim{_, _, _} Fl.Op.whole{+x1}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.tup{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.con{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.ctor{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.fun{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.exp{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.prim{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.pick{+r, +a, +b, +x, +y} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      atom.two(ls, x, y, x1, y1, s, k, K.and.r(Rc.Atom.is(ls, b, b1), Rc.Atom.is(ls, x, x1) && Rc.Atom.is(ls, y, y1), K.and.r(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, x, x1) && Rc.Atom.is(ls, y, y1)), K.and.r(Rc.Rel.same(r, r1), Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, x, x1) && Rc.Atom.is(ls, y, y1))), t))), h)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.whole{_}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.whole{_} Fl.Op.tup{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.whole{_} Fl.Op.con{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.whole{_} Fl.Op.ctor{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.whole{_} Fl.Op.fun{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.whole{_} Fl.Op.exp{_, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.whole{_} Fl.Op.prim{_, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.whole{_} Fl.Op.pick{_, _, _, _, _}:
      K.ff(Boo.True(S.Op.has(p, s, k)), t)
    case Fl.Op.whole{+x} Fl.Op.whole{+x1}:
      atom(ls, x, x1, s, k, t, h)

def atom.plain(a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), -G: Type, t: Q.T(Rc.Atom.is_plain(a)), h: Boo.True(S.Atom.has(a, s, k))) -> G:
  match a:
    case Fl.Atom.loc{_}:
      K.ff(G, h)
    case Fl.Atom.imm{Fl.Val.lab{_}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.opq{}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.lab{_}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.rfl{}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.opq{}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nat{_}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.u32{_}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.word{_, _}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.odd{_}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.fun{_, _}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.exp{_, _}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}}:
      K.ff(G, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.con{_, _}}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      K.ff(G, h)
    case Fl.Atom.imm{Fl.Val.u32{U32{_}}}:
      K.ff(G, h)
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.nil{}}:
      K.ff(G, t)
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      K.ff(G, t)

# an operation that may be left out names nothing
def op.plain(o: Fl.Op, +s: Nt.Side, +k: Fun.Name(), -G: Data, +t: Q.T(Rc.Op.is_plain(o)), h: Boo.True(S.Op.has(o, s, k))) -> G:
  match o:
    case Fl.Op.prim{_, _, _}:
      K.ff(G, h)
    case Fl.Op.pick{_, _, _, +x, +y}:
      Boo.or.case(S.Atom.has(x, s, k), S.Atom.has(y, s, k), G, h, q => atom.plain(x, s, k, G, K.and.l(Rc.Atom.is_plain(x), Rc.Atom.is_plain(y), t), q), q => atom.plain(y, s, k, G, K.and.r(Rc.Atom.is_plain(x), Rc.Atom.is_plain(y), t), q))
    case Fl.Op.tup{_, _, _}:
      K.ff(G, t)
    case Fl.Op.con{_, _}:
      K.ff(G, t)
    case Fl.Op.whole{_}:
      K.ff(G, t)
    case Fl.Op.ctor{_, _}:
      K.ff(G, t)
    case Fl.Op.fun{_, _}:
      K.ff(G, t)
    case Fl.Op.exp{_, _}:
      K.ff(G, t)

# The codes in an instruction
# ---------------------------

def one(d: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(Rc.Code.one(d), s, k))) -> Boo.True(S.Code.has(d, s, k)):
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
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.norm{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.arm{+a, _, _, +c, +o, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k))), Boo.or.l(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k)), h))
    case Fl.Code.more{+a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.num{_, +a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.test{_, _, _, +c, +d}:
      Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h)
    case Fl.Code.len{+a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.at{+a, _, _, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.put{+a, _, _, +x, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k))), Boo.or.r(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h)))
    case Fl.Code.ret{_}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.eval{_}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.app{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.apply{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.jump{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.min{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.stuck{}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)

def two(d: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(Rc.Code.two(d), s, k))) -> Boo.True(S.Code.has(d, s, k)):
  match d:
    case Fl.Code.op{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.push{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.open{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.split{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.unpair{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.pair{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.data{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.rfl{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.mat{+a, _, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.norm{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.arm{+a, _, _, +c, +o, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k))), Boo.or.r(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(o, s, k), S.Code.has(d, s, k), h)))
    case Fl.Code.more{+a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.num{_, +a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.test{_, _, _, +c, +d}:
      Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h)
    case Fl.Code.len{+a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.at{+a, _, _, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.put{+a, _, _, +x, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k))), Boo.or.r(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h)))
    case Fl.Code.ret{_}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.eval{_}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.app{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.apply{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.jump{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.min{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.stuck{}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)

def three(d: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(Rc.Code.three(d), s, k))) -> Boo.True(S.Code.has(d, s, k)):
  match d:
    case Fl.Code.op{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.push{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.open{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.split{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.unpair{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.pair{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.data{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.rfl{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.mat{+a, +j2, +c, +d}:
      K.ff(Boo.True(S.Code.has(Fl.Code.mat{a, j2, c, d}, s, k)), h)
    case Fl.Code.norm{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.arm{+a, _, _, +c, +o, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k))), Boo.or.r(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(o, s, k), S.Code.has(d, s, k), h)))
    case Fl.Code.more{+a, +c, +d}:
      K.ff(Boo.True(S.Code.has(Fl.Code.more{a, c, d}, s, k)), h)
    case Fl.Code.num{+t, +a, +c, +d}:
      K.ff(Boo.True(S.Code.has(Fl.Code.num{t, a, c, d}, s, k)), h)
    case Fl.Code.test{+r, +a, +b, +c, +d}:
      K.ff(Boo.True(S.Code.has(Fl.Code.test{r, a, b, c, d}, s, k)), h)
    case Fl.Code.len{+a, +c, +d}:
      K.ff(Boo.True(S.Code.has(Fl.Code.len{a, c, d}, s, k)), h)
    case Fl.Code.at{+a, +b, +b2, +c, +d}:
      K.ff(Boo.True(S.Code.has(Fl.Code.at{a, b, b2, c, d}, s, k)), h)
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      K.ff(Boo.True(S.Code.has(Fl.Code.put{a, b, b2, x, c, d}, s, k)), h)
    case Fl.Code.ret{_}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.eval{_}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.app{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.apply{_, _, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.jump{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.min{_, _}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)
    case Fl.Code.stuck{}:
      K.ff(Boo.True(S.Code.has(d, s, k)), h)

# what an instruction itself names
def u.op(d0: Fl.Code, +ls: Rc.Levels(), +o0: Fl.Op, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.op(ls, o0, d0)), g: Boo.True(S.Op.has(o0, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.op(d0, ls, o0, D => (@g: Boo.True(S.Op.has(o0, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +o01 => +c2 => +t0 => g => Boo.or.l(S.Op.has(o01, s, k), S.Code.has(c2, s, k), op(ls, o0, o01, s, k, t0, g)))(g)

def u.push(d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.push(ls, f, l, d0)), g: Boo.True(Bool.or(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k)))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.push(d0, ls, f, l, D => (@g: Boo.True(Bool.or(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k))) -> Boo.True(S.Code.has(D, s, k))), h, +f1 => +l1 => +c2 => +t0 => g => Boo.or.case(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), Boo.True(S.Code.has(Fl.Code.push{f1, l1, c2}, s, k)), g, y0 => Boo.or.l(Fun.Fn.is(f1, s, k), Bool.or(S.Atoms.has(l1, s, k), S.Code.has(c2, s, k)), fn(f, f1, s, k, K.and.l(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t0), y0)), y0 => Boo.or.r(Fun.Fn.is(f1, s, k), Bool.or(S.Atoms.has(l1, s, k), S.Code.has(c2, s, k)), Boo.or.l(S.Atoms.has(l1, s, k), S.Code.has(c2, s, k), atoms(ls, l, l1, s, k, K.and.r(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t0), y0)))))(g)

def u.put(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.put(ls, a, b, b2, x, d0)), g: Boo.True(Bool.or(S.Atom.has(a, s, k), S.Atom.has(x, s, k)))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.put(d0, ls, a, b, b2, x, D => (@g: Boo.True(Bool.or(S.Atom.has(a, s, k), S.Atom.has(x, s, k))) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +b1 => +b21 => +x1 => +c2 => +d2 => +t0 => g => Boo.or.case(S.Atom.has(a, s, k), S.Atom.has(x, s, k), Boo.True(S.Code.has(Fl.Code.put{a1, b1, b21, x1, c2, d2}, s, k)), g, y0 => Boo.or.l(S.Atom.has(a1, s, k), Bool.or(S.Atom.has(x1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k))), atom(ls, a, a1, s, k, K.and.l(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21) && (Rc.Atom.is(ls, x, x1))), t0), y0)), y0 => Boo.or.r(S.Atom.has(a1, s, k), Bool.or(S.Atom.has(x1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k))), Boo.or.l(S.Atom.has(x1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k)), atom(ls, x, x1, s, k, K.and.r(Rc.Atom.is(ls, b2, b21), Rc.Atom.is(ls, x, x1), K.and.r(Rc.Atom.is(ls, b, b1), Rc.Atom.is(ls, b2, b21) && (Rc.Atom.is(ls, x, x1)), K.and.r(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21) && (Rc.Atom.is(ls, x, x1))), t0))), y0)))))(g)

# The walk
# --------

def V.has(v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match v:
    case Some{b}:
      S.Atom.has(b, s, k)
    case None{}:
      False{}

# what the new code names in a wrap
def Four(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  Bool.or(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))))

def Out(t: Rc.Mode, +d: Fl.Code, +s: Nt.Side, +k: Fun.Name()) -> Data:
  match t:
    case Rc.Mode.same{}:
      Boo.True(S.Code.has(d, s, k))
    case Rc.Mode.wrap{Rc.Wrap{+v, _, +a, _, _, _, _, _, +f, _, _}}:
      Boo.True(Four(d, f, a, v, s, k))

def Go(+c: Fl.Code, +s: Nt.Side, +k: Fun.Name()) -> Type:
  @+t: Rc.Mode -> @+d: Fl.Code -> @+ls: Rc.Levels() -> @+m: Nat -> @+ks: Rc.Seens() -> @+h: Q.T(Rc.Same.code(c, t, d, ls, m, ks)) -> @g: Boo.True(S.Code.has(c, s, k)) -> Out(t, d, s, k)

def four.sub(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Four(d, Rc.Code.one(f), a, v, s, k))) -> Boo.True(Four(d, f, a, v, s, k)):
  Boo.or.case(S.Code.has(d, s, k), Bool.or(S.Code.has(Rc.Code.one(f), s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), Boo.True(Bool.or(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))))), h, y0 => Boo.or.l(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), y0), y0 => Boo.or.case(S.Code.has(Rc.Code.one(f), s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), Boo.True(Bool.or(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))))), y0, y1 => Boo.or.r(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), Boo.or.l(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), one(f, s, k, y1))), y1 => Boo.or.case(S.Atom.has(a, s, k), V.has(v, s, k), Boo.True(Bool.or(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))))), y1, y2 => Boo.or.r(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), Boo.or.r(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), Boo.or.l(S.Atom.has(a, s, k), V.has(v, s, k), y2))), y2 => Boo.or.r(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), Boo.or.r(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), Boo.or.r(S.Atom.has(a, s, k), V.has(v, s, k), y2))))))

def four.d(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(d, s, k))) -> Boo.True(Four(d, f, a, v, s, k)):
  Boo.or.l(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), h)

def four.f(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(f, s, k))) -> Boo.True(Four(d, f, a, v, s, k)):
  Boo.or.r(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), Boo.or.l(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), h))

def four.a(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(Four(d, f, a, v, s, k)):
  Boo.or.r(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), Boo.or.r(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), Boo.or.l(S.Atom.has(a, s, k), V.has(v, s, k), h)))

def g.len(mo: Maybe<&2, Rc.Wrap>, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, +s: Nt.Side, +k: Fun.Name(), ihc: Go(c, s, k), ihd: Go(d, s, k), +q: {Rc.Mode.near(ls, a, d0, m) == mo : Maybe<&2, Rc.Wrap>}, +h: Q.T(Rc.Near.if(mo, u => Rc.Is.len(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), w => Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks))), g: Boo.True(Bool.or(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k))))) -> Boo.True(S.Code.has(d0, s, k)):
  match mo:
    case Some{+w}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(S.Code.has(d0, s, k)), g, y0 => Sh.near(d0, D4 => (@h4: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D4, s, k))), ls, a, m, w, q, +b3 => +k03 => +x3 => +d13 => +a23 => +f3 => +d24 => +t3 => +u4 => h4 => Boo.or.l(S.Atom.has(b3, s, k), Bool.or(S.Code.has(d13, s, k), S.Code.has(Fl.Code.len{a23, f3, d24}, s, k)), atom(ls, a, b3, s, k, K.and.l(Rc.Atom.is(ls, a, b3), Fl.Atom.is_nil(k03) && (Rc.Atom.is(ls, a, a23) && (Rc.Atom.is_there(x3, m))), t3), h4)), +b3 => +k03 => +x3 => +v03 => +d13 => +a23 => +f3 => +d24 => +t3 => +u4 => h4 => Boo.or.l(S.Atom.has(b3, s, k), Bool.or(S.Atom.has(v03, s, k), Bool.or(S.Code.has(d13, s, k), S.Code.has(Fl.Code.len{a23, f3, d24}, s, k))), atom(ls, a, b3, s, k, K.and.l(Rc.Atom.is(ls, a, b3), Fl.Atom.is_nil(k03) && (Rc.Atom.is(ls, a, a23) && (Rc.Atom.is_there(x3, m) && (Rc.Atom.is_there(v03, m)))), t3), h4)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), y0, y1 => Sh.near(d0, D2 => (@h2: Out(Rc.Mode.wrap{w}, Rc.Code.one(D2), s, k) -> Boo.True(S.Code.has(D2, s, k))), ls, a, m, w, q, +b => +k0 => +x => +d1 => +a2 => +f => +d22 => +t => +u2 => h2 => Boo.or.case(S.Code.has(d1, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(b, s, k), V.has(None{}, s, k))), Boo.True(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d22}}, s, k)), (%Equal.sym(Rc.Wrap, Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, u2) : Out(Rc.Mode.wrap{_}, d1, s, k); h2), y03 => Boo.or.r(S.Atom.has(b, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k)), Boo.or.l(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k), y03)), y03 => Boo.or.case(S.Code.has(f, s, k), Bool.or(S.Atom.has(b, s, k), V.has(None{}, s, k)), Boo.True(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d22}}, s, k)), y03, y13 => Boo.or.r(S.Atom.has(b, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k)), Boo.or.r(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k), Boo.or.r(S.Atom.has(a2, s, k), Bool.or(S.Code.has(f, s, k), S.Code.has(d22, s, k)), Boo.or.l(S.Code.has(f, s, k), S.Code.has(d22, s, k), y13)))), y13 => Boo.or.case(S.Atom.has(b, s, k), V.has(None{}, s, k), Boo.True(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d22}}, s, k)), y13, y2 => Boo.or.l(S.Atom.has(b, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k)), y2), y2 => K.ff(Boo.True(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d22}}, s, k)), y2)))), +b => +k0 => +x => +v0 => +d1 => +a2 => +f => +d22 => +t => +u2 => h2 => Boo.or.case(S.Code.has(d1, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(b, s, k), V.has(Some{v0}, s, k))), Boo.True(S.Code.has(Fl.Code.put{b, k0, x, v0, d1, Fl.Code.len{a2, f, d22}}, s, k)), (%Equal.sym(Rc.Wrap, Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, u2) : Out(Rc.Mode.wrap{_}, d1, s, k); h2), y02 => Boo.or.r(S.Atom.has(b, s, k), Bool.or(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k))), Boo.or.r(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k)), Boo.or.l(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k), y02))), y02 => Boo.or.case(S.Code.has(f, s, k), Bool.or(S.Atom.has(b, s, k), V.has(Some{v0}, s, k)), Boo.True(S.Code.has(Fl.Code.put{b, k0, x, v0, d1, Fl.Code.len{a2, f, d22}}, s, k)), y02, y12 => Boo.or.r(S.Atom.has(b, s, k), Bool.or(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k))), Boo.or.r(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k)), Boo.or.r(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k), Boo.or.r(S.Atom.has(a2, s, k), Bool.or(S.Code.has(f, s, k), S.Code.has(d22, s, k)), Boo.or.l(S.Code.has(f, s, k), S.Code.has(d22, s, k), y12))))), y12 => Boo.or.case(S.Atom.has(b, s, k), V.has(Some{v0}, s, k), Boo.True(S.Code.has(Fl.Code.put{b, k0, x, v0, d1, Fl.Code.len{a2, f, d22}}, s, k)), y12, y22 => Boo.or.l(S.Atom.has(b, s, k), Bool.or(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k))), y22), y22 => Boo.or.r(S.Atom.has(b, s, k), Bool.or(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k))), Boo.or.l(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d22}, s, k)), y22))))))(ihc(Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks, K.and.l(Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks), h), y1)), y1 => Sh.near(d0, D3 => (@h3: Boo.True(S.Code.has(Rc.Code.two(Rc.Code.two(D3)), s, k)) -> Boo.True(S.Code.has(D3, s, k))), ls, a, m, w, q, +b2 => +k02 => +x2 => +d12 => +a22 => +f2 => +d23 => +t2 => +u3 => h3 => Boo.or.r(S.Atom.has(b2, s, k), Bool.or(S.Code.has(d12, s, k), S.Code.has(Fl.Code.len{a22, f2, d23}, s, k)), Boo.or.r(S.Code.has(d12, s, k), S.Code.has(Fl.Code.len{a22, f2, d23}, s, k), Boo.or.r(S.Atom.has(a22, s, k), Bool.or(S.Code.has(f2, s, k), S.Code.has(d23, s, k)), Boo.or.r(S.Code.has(f2, s, k), S.Code.has(d23, s, k), h3)))), +b2 => +k02 => +x2 => +v02 => +d12 => +a22 => +f2 => +d23 => +t2 => +u3 => h3 => Boo.or.r(S.Atom.has(b2, s, k), Bool.or(S.Atom.has(v02, s, k), Bool.or(S.Code.has(d12, s, k), S.Code.has(Fl.Code.len{a22, f2, d23}, s, k))), Boo.or.r(S.Atom.has(v02, s, k), Bool.or(S.Code.has(d12, s, k), S.Code.has(Fl.Code.len{a22, f2, d23}, s, k)), Boo.or.r(S.Code.has(d12, s, k), S.Code.has(Fl.Code.len{a22, f2, d23}, s, k), Boo.or.r(S.Atom.has(a22, s, k), Bool.or(S.Code.has(f2, s, k), S.Code.has(d23, s, k)), Boo.or.r(S.Code.has(f2, s, k), S.Code.has(d23, s, k), h3))))))(ihd(Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks, K.and.r(Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks), h), y1))))
    case None{}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.len(d0, ls, a, D => (@g2: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), K.and.l(Rc.Is.len(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), h), +a1 => +c2 => +d2 => +t0 => g2 => Boo.or.l(S.Atom.has(a1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k)), atom(ls, a, a1, s, k, t0, g2)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.len(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h)), y1)), y1 => two(d0, s, k, ihd(Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, K.and.r(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.len(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h)), y1))))

def g.op(z: Bool, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +o: Fl.Op, +c: Fl.Code, +d0: Fl.Code, +s: Nt.Side, +k: Fun.Name(), ihc: Go(c, s, k), +q: {Rc.Is.op(ls, o, d0) == z : Bool}, +h: Q.T(Rc.Bool.if(z, u => Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m)), u => Rc.Op.is_plain(o) && Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks))), g: Boo.True(Bool.or(S.Op.has(o, s, k), S.Code.has(c, s, k)))) -> Boo.True(S.Code.has(d0, s, k)):
  match z:
    case True{}:
      Boo.or.case(S.Op.has(o, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => u.op(d0, ls, o, s, k, q, y0), y0 => one(d0, s, k, ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m), h, y0)))
    case False{}:
      Boo.or.case(S.Op.has(o, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => op.plain(o, s, k, Boo.True(S.Code.has(d0, s, k)), K.and.l(Rc.Op.is_plain(o), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks), h), y0), y0 => ihc(Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks, K.and.r(Rc.Op.is_plain(o), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks), h), y0))

def walk(c0: Fl.Code, t: Rc.Mode, +d0: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +s: Nt.Side, +k: Fun.Name(), +h: Q.T(Rc.Same.code(c0, t, d0, ls, m, ks)), g: Boo.True(S.Code.has(c0, s, k))) -> Out(t, d0, s, k):
  match c0 t:
    case Fl.Code.op{+o0, +c} Rc.Mode.same{}:
      g.op(Rc.Is.op(ls, o0, d0), ls, m, ks, o0, c, d0, s, k, (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => g9 => walk(c, t9, d9, l9, m9, k9, s, k, h9, g9)), {==}, h, g)
    case Fl.Code.op{+o0, +c} Rc.Mode.wrap{Rc.Wrap{+v9, +got, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      Boo.or.case(S.Op.has(o0, s, k), S.Code.has(c, s, k), Boo.True(Four(d0, f9, a9, v9, s, k)), g, y0 => four.f(d0, f9, a9, v9, s, k, u.op(f9, zs, o0, s, k, K.and.l(Rc.Is.op(zs, o0, f9), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v9, got, a9, x9, n9, Rc.Wrap.sub(n9, s9, l9, o0), Rc.Wrap.and(s9, x9, ls, i9, l9, o0), 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks), h), y0)), y0 => four.sub(d0, f9, a9, v9, s, k, walk(c, Rc.Mode.wrap{Rc.Wrap{v9, got, a9, x9, n9, Rc.Wrap.sub(n9, s9, l9, o0), Rc.Wrap.and(s9, x9, ls, i9, l9, o0), 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks, s, k, K.and.r(Rc.Is.op(zs, o0, f9), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v9, got, a9, x9, n9, Rc.Wrap.sub(n9, s9, l9, o0), Rc.Wrap.and(s9, x9, ls, i9, l9, o0), 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks), h), y0)))
    case Fl.Code.push{+f, +l, +c} Rc.Mode.same{}:
      Boo.or.case(Fun.Fn.is(f, s, k), Bool.or(S.Atoms.has(l, s, k), S.Code.has(c, s, k)), Boo.True(S.Code.has(d0, s, k)), g, y0 => u.push(d0, ls, f, l, s, k, K.and.l(Rc.Is.push(ls, f, l, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), Boo.or.l(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), y0)), y0 => Boo.or.case(S.Atoms.has(l, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), y0, y1 => u.push(d0, ls, f, l, s, k, K.and.l(Rc.Is.push(ls, f, l, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), Boo.or.r(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), y1)), y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K.and.r(Rc.Is.push(ls, f, l, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), y1))))
    case Fl.Code.push{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.open{+a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.open(d0, ls, a, D => (@g2: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), K.and.l(Rc.Is.open(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), +a1 => +c2 => +t0 => g2 => Boo.or.l(S.Atom.has(a1, s, k), S.Code.has(c2, s, k), atom(ls, a, a1, s, k, t0, g2)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, K.and.r(Rc.Is.open(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), y0)))
    case Fl.Code.open{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.split{+q, +a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.split(d0, ls, q, a, D2 => (@g3: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D2, s, k))), K.and.l(Rc.Is.split(ls, q, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), +q1 => +a12 => +c22 => +t02 => g3 => Boo.or.l(S.Atom.has(a12, s, k), S.Code.has(c22, s, k), atom(ls, a, a12, s, k, K.and.r(Nt.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a12), t02), g3)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, K.and.r(Rc.Is.split(ls, q, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), y0)))
    case Fl.Code.split{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.unpair{+a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.unpair(d0, ls, a, D3 => (@g4: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D3, s, k))), K.and.l(Rc.Is.unpair(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks), h), +a13 => +c23 => +t03 => g4 => Boo.or.l(S.Atom.has(a13, s, k), S.Code.has(c23, s, k), atom(ls, a, a13, s, k, t03, g4)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks, s, k, K.and.r(Rc.Is.unpair(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks), h), y0)))
    case Fl.Code.unpair{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.pair{+q, +a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.pair(d0, ls, q, a, D4 => (@g5: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D4, s, k))), K.and.l(Rc.Is.pair(ls, q, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), +q12 => +a14 => +c24 => +t04 => g5 => Boo.or.l(S.Atom.has(a14, s, k), S.Code.has(c24, s, k), atom(ls, a, a14, s, k, K.and.r(Nt.Bool.is_eq(q, q12), Rc.Atom.is(ls, a, a14), t04), g5)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, K.and.r(Rc.Is.pair(ls, q, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), y0)))
    case Fl.Code.pair{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.data{+a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.data(d0, ls, a, D5 => (@g6: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D5, s, k))), K.and.l(Rc.Is.data(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), +a15 => +c25 => +t05 => g6 => Boo.or.l(S.Atom.has(a15, s, k), S.Code.has(c25, s, k), atom(ls, a, a15, s, k, t05, g6)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K.and.r(Rc.Is.data(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), y0)))
    case Fl.Code.data{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.rfl{+a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.rfl(d0, ls, a, D6 => (@g7: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D6, s, k))), K.and.l(Rc.Is.rfl(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), +a16 => +c26 => +t06 => g7 => Boo.or.l(S.Atom.has(a16, s, k), S.Code.has(c26, s, k), atom(ls, a, a16, s, k, t06, g7)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K.and.r(Rc.Is.rfl(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), y0)))
    case Fl.Code.rfl{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.mat{+a, +j2, +c, +d} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.mat(d0, ls, a, j2, D7 => (@g8: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D7, s, k))), K.and.l(Rc.Is.mat(ls, a, j2, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), +a17 => +k1 => +c27 => +d2 => +t07 => g8 => Boo.or.l(S.Atom.has(a17, s, k), Bool.or(S.Code.has(c27, s, k), S.Code.has(d2, s, k)), atom(ls, a, a17, s, k, K.and.l(Rc.Atom.is(ls, a, a17), Nm.Name.same(j2, k1), t07), g8)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.mat(ls, a, j2, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y1)), y1 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.mat(ls, a, j2, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y1))))
    case Fl.Code.mat{_, _, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.norm{+a, +c} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.norm(d0, ls, a, D8 => (@g10: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D8, s, k))), K.and.l(Rc.Is.norm(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), h), +a18 => +c28 => +t08 => g10 => Boo.or.l(S.Atom.has(a18, s, k), S.Code.has(c28, s, k), atom(ls, a, a18, s, k, t08, g10)))(y0), y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, K.and.r(Rc.Is.norm(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), h), y0)))
    case Fl.Code.norm{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.arm{+a, +j2, +n0, +c, +o, +d} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k))), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.arm(d0, ls, a, j2, n0, D9 => (@g11: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D9, s, k))), K.and.l(Rc.Is.arm(ls, a, j2, n0, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks) && (Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks))), h), +a19 => +k12 => +n01 => +c29 => +o2 => +d22 => +t09 => g11 => Boo.or.l(S.Atom.has(a19, s, k), Bool.or(S.Code.has(c29, s, k), Bool.or(S.Code.has(o2, s, k), S.Code.has(d22, s, k))), atom(ls, a, a19, s, k, K.and.l(Rc.Atom.is(ls, a, a19), Nm.Name.same(j2, k12) && (Nat.is_eq(n0, n01)), t09), g11)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k)), Boo.True(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks, s, k, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks), Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks)), K.and.r(Rc.Is.arm(ls, a, j2, n0, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks) && (Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks))), h)), y1)), y1 => Boo.or.case(S.Code.has(o, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), y1, y2 => two(d0, s, k, walk(o, t, Rc.Code.two(d0), ls, m, ks, s, k, K.and.l(Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks), K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks), Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks)), K.and.r(Rc.Is.arm(ls, a, j2, n0, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks) && (Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks))), h))), y2)), y2 => three(d0, s, k, walk(d, t, Rc.Code.three(d0), ls, m, ks, s, k, K.and.r(Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks), K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks), Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks)), K.and.r(Rc.Is.arm(ls, a, j2, n0, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks) && (Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks))), h))), y2)))))
    case Fl.Code.arm{_, _, _, _, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.more{+a, +c, +d} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.more(d0, ls, a, D10 => (@g12: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D10, s, k))), K.and.l(Rc.Is.more(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), +a110 => +c210 => +d23 => +t010 => g12 => Boo.or.l(S.Atom.has(a110, s, k), Bool.or(S.Code.has(c210, s, k), S.Code.has(d23, s, k)), atom(ls, a, a110, s, k, t010, g12)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.more(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y1)), y1 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.more(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y1))))
    case Fl.Code.more{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.num{+t, +a, +c, +d} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.num(d0, ls, t, a, D11 => (@g13: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D11, s, k))), K.and.l(Rc.Is.num(ls, t, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h), +t1 => +a111 => +c211 => +d24 => +t011 => g13 => Boo.or.l(S.Atom.has(a111, s, k), Bool.or(S.Code.has(c211, s, k), S.Code.has(d24, s, k)), atom(ls, a, a111, s, k, K.and.r(Nt.Num.is_eq(t, t1), Rc.Atom.is(ls, a, a111), t011), g13)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks, s, k, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.num(ls, t, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h)), y1)), y1 => two(d0, s, k, walk(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, s, k, K.and.r(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.num(ls, t, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h)), y1))))
    case Fl.Code.num{_, _, _, _} Rc.Mode.wrap{+w8}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.test{+r, +a, +b, +c, +d} Rc.Mode.same{}:
      Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), g, y0 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), ls, m, ks, s, k, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.test(ls, r, a, b, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y0)), y0 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.test(ls, r, a, b, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y0)))
    case Fl.Code.test{_, _, _, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.len{+a, +c, +d} Rc.Mode.same{}:
      g.len(Rc.Mode.near(ls, a, d0, m), ls, m, ks, a, c, d, d0, s, k, (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => g9 => walk(c, t9, d9, l9, m9, k9, s, k, h9, g9)), (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => g9 => walk(d, t9, d9, l9, m9, k9, s, k, h9, g9)), {==}, h, g)
    case Fl.Code.len{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(S.Code.has(d0, s, k)), g, y0 => Is.at(d0, ls, a, b, b2, D12 => (@g14: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D12, s, k))), K.and.l(Rc.Is.at(ls, a, b, b2, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), +a112 => +b1 => +b21 => +c212 => +d25 => +t012 => g14 => Boo.or.l(S.Atom.has(a112, s, k), Bool.or(S.Code.has(c212, s, k), S.Code.has(d25, s, k)), atom(ls, a, a112, s, k, K.and.l(Rc.Atom.is(ls, a, a112), Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21)), t012), g14)))(y0), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), y0, y1 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.at(ls, a, b, b2, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y1)), y1 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.at(ls, a, b, b2, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y1))))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, _, +a9, _, +n9, _, +i9, _, +f9, +zs, +z}}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(Four(d0, f9, a9, None{}, s, k)), g, y0 => four.a(d0, f9, a9, None{}, s, k, atom(ls, a, a9, s, k, K.and.l(Rc.Atom.is(ls, a, a9), Rc.Atom.is_loc(b, n9) && Rc.Level.has(i9, b2), K.and.l(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), h)), y0)), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(Four(d0, f9, a9, None{}, s, k)), y0, y1 => four.d(d0, f9, a9, None{}, s, k, walk(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, s, k, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), h)), y1)), y1 => four.f(d0, f9, a9, None{}, s, k, walk(d, Rc.Mode.same{}, f9, zs, z, ks, s, k, K.and.r(Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), h)), y1))))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(Four(d0, f9, a9, Some{v9}, s, k)), g, y0 => four.a(d0, f9, a9, Some{v9}, s, k, atom(ls, a, a9, s, k, K.and.l(Rc.Atom.is(ls, a, a9), Rc.Atom.is_loc(b, n9) && Rc.Level.has(i9, b2), K.and.l(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Is.at(zs, a, b, b2, f9) && (Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks))), h)), y0)), y0 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(Four(d0, f9, a9, Some{v9}, s, k)), y0, y1 => four.sub(d0, f9, a9, Some{v9}, s, k, walk(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks, s, k, K.and.l(Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks), K.and.r(Rc.Is.at(zs, a, b, b2, f9), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Is.at(zs, a, b, b2, f9) && (Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks))), h))), y1)), y1 => four.f(d0, f9, a9, Some{v9}, s, k, two(f9, s, k, walk(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks, s, k, K.and.r(Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks), K.and.r(Rc.Is.at(zs, a, b, b2, f9), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Is.at(zs, a, b, b2, f9) && (Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks))), h))), y1)))))
    case Fl.Code.at{_, _, _, _, _} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), h)
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.same{}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k))), Boo.True(S.Code.has(d0, s, k)), g, y0 => u.put(d0, ls, a, b, b2, x, s, k, K.and.l(Rc.Is.put(ls, a, b, b2, x, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), Boo.or.l(S.Atom.has(a, s, k), S.Atom.has(x, s, k), y0)), y0 => Boo.or.case(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(S.Code.has(d0, s, k)), y0, y1 => u.put(d0, ls, a, b, b2, x, s, k, K.and.l(Rc.Is.put(ls, a, b, b2, x, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), Boo.or.r(S.Atom.has(a, s, k), S.Atom.has(x, s, k), y1)), y1 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), y1, y2 => one(d0, s, k, walk(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.put(ls, a, b, b2, x, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y2)), y2 => two(d0, s, k, walk(d, t, Rc.Code.two(d0), ls, m, ks, s, k, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.put(ls, a, b, b2, x, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), y2)))))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, _, +n9, _, +i9, _, +f9, +zs, +z}}:
      Boo.or.case(S.Atom.has(a, s, k), Bool.or(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k))), Boo.True(Four(d0, f9, a9, Some{v9}, s, k)), g, y0 => four.a(d0, f9, a9, Some{v9}, s, k, atom(ls, a, a9, s, k, K.and.l(Rc.Atom.is(ls, a, a9), Rc.Atom.is_loc(b, n9) && Rc.Level.has(i9, b2), K.and.l(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Atom.is(ls, x, v9) && (Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks))), h)), y0)), y0 => Boo.or.case(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.True(Four(d0, f9, a9, Some{v9}, s, k)), y0, y1 => Boo.or.r(S.Code.has(d0, s, k), Bool.or(S.Code.has(f9, s, k), Bool.or(S.Atom.has(a9, s, k), V.has(Some{v9}, s, k))), Boo.or.r(S.Code.has(f9, s, k), Bool.or(S.Atom.has(a9, s, k), V.has(Some{v9}, s, k)), Boo.or.r(S.Atom.has(a9, s, k), V.has(Some{v9}, s, k), atom(ls, x, v9, s, k, K.and.l(Rc.Atom.is(ls, x, v9), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Atom.is(ls, x, v9) && (Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks))), h)), y1)))), y1 => Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(Four(d0, f9, a9, Some{v9}, s, k)), y1, y2 => four.d(d0, f9, a9, Some{v9}, s, k, walk(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, s, k, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), K.and.r(Rc.Atom.is(ls, x, v9), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Atom.is(ls, x, v9) && (Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks))), h))), y2)), y2 => four.f(d0, f9, a9, Some{v9}, s, k, walk(d, Rc.Mode.same{}, f9, zs, z, ks, s, k, K.and.r(Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), K.and.r(Rc.Atom.is(ls, x, v9), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Atom.is(ls, x, v9) && (Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks))), h))), y2)))))
    case Fl.Code.put{+a, +b, +b2, _, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{None{}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), K.and.l(False{}, Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), False{} && (Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks))), h)))
    case Fl.Code.put{_, _, _, _, _, _} Rc.Mode.wrap{Rc.Wrap{+v9, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{v9, False{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), h)
    case Fl.Code.ret{+a} Rc.Mode.same{}:
      Is.ret(d0, ls, a, D13 => (@g15: Boo.True(S.Code.has(Fl.Code.ret{a}, s, k)) -> Boo.True(S.Code.has(D13, s, k))), h, +a113 => +t013 => g15 => atom(ls, a, a113, s, k, t013, g15))(g)
    case Fl.Code.ret{_} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.eval{+a} Rc.Mode.same{}:
      Is.eval(d0, ls, a, D14 => (@g16: Boo.True(S.Code.has(Fl.Code.eval{a}, s, k)) -> Boo.True(S.Code.has(D14, s, k))), h, +a114 => +t014 => g16 => atom(ls, a, a114, s, k, t014, g16))(g)
    case Fl.Code.eval{_} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.app{+q, +a, +b} Rc.Mode.same{}:
      Is.app(d0, ls, q, a, b, D15 => (@g17: Boo.True(S.Code.has(Fl.Code.app{q, a, b}, s, k)) -> Boo.True(S.Code.has(D15, s, k))), h, +q13 => +a115 => +b12 => +t015 => g17 => Boo.or.case(S.Atom.has(a, s, k), S.Atom.has(b, s, k), Boo.True(S.Code.has(Fl.Code.app{q13, a115, b12}, s, k)), g17, y02 => Boo.or.l(S.Atom.has(a115, s, k), S.Atom.has(b12, s, k), atom(ls, a, a115, s, k, K.and.l(Rc.Atom.is(ls, a, a115), Rc.Atom.is(ls, b, b12), K.and.r(Nt.Bool.is_eq(q, q13), Rc.Atom.is(ls, a, a115) && (Rc.Atom.is(ls, b, b12)), t015)), y02)), y02 => Boo.or.r(S.Atom.has(a115, s, k), S.Atom.has(b12, s, k), atom(ls, b, b12, s, k, K.and.r(Rc.Atom.is(ls, a, a115), Rc.Atom.is(ls, b, b12), K.and.r(Nt.Bool.is_eq(q, q13), Rc.Atom.is(ls, a, a115) && (Rc.Atom.is(ls, b, b12)), t015)), y02))))(g)
    case Fl.Code.app{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.apply{+q, +a, +b} Rc.Mode.same{}:
      Is.apply(d0, ls, q, a, b, D16 => (@g18: Boo.True(S.Code.has(Fl.Code.apply{q, a, b}, s, k)) -> Boo.True(S.Code.has(D16, s, k))), h, +q14 => +a116 => +b13 => +t016 => g18 => Boo.or.case(S.Atom.has(a, s, k), S.Atom.has(b, s, k), Boo.True(S.Code.has(Fl.Code.apply{q14, a116, b13}, s, k)), g18, y03 => Boo.or.l(S.Atom.has(a116, s, k), S.Atom.has(b13, s, k), atom(ls, a, a116, s, k, K.and.l(Rc.Atom.is(ls, a, a116), Rc.Atom.is(ls, b, b13), K.and.r(Nt.Bool.is_eq(q, q14), Rc.Atom.is(ls, a, a116) && (Rc.Atom.is(ls, b, b13)), t016)), y03)), y03 => Boo.or.r(S.Atom.has(a116, s, k), S.Atom.has(b13, s, k), atom(ls, b, b13, s, k, K.and.r(Rc.Atom.is(ls, a, a116), Rc.Atom.is(ls, b, b13), K.and.r(Nt.Bool.is_eq(q, q14), Rc.Atom.is(ls, a, a116) && (Rc.Atom.is(ls, b, b13)), t016)), y03))))(g)
    case Fl.Code.apply{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.jump{+f, +l} Rc.Mode.same{}:
      Is.jump(d0, ls, f, l, D17 => (@g19: Boo.True(S.Code.has(Fl.Code.jump{f, l}, s, k)) -> Boo.True(S.Code.has(D17, s, k))), h, +f1 => +l1 => +t017 => g19 => Boo.or.case(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), Boo.True(S.Code.has(Fl.Code.jump{f1, l1}, s, k)), g19, y04 => Boo.or.l(Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k), fn(f, f1, s, k, K.and.l(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t017), y04)), y04 => Boo.or.r(Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k), atoms(ls, l, l1, s, k, K.and.r(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t017), y04))))(g)
    case Fl.Code.jump{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.min{+a, +b} Rc.Mode.same{}:
      Is.min(d0, ls, a, b, D18 => (@g20: Boo.True(S.Code.has(Fl.Code.min{a, b}, s, k)) -> Boo.True(S.Code.has(D18, s, k))), h, +a117 => +b14 => +t018 => g20 => Boo.or.case(S.Atom.has(a, s, k), S.Atom.has(b, s, k), Boo.True(S.Code.has(Fl.Code.min{a117, b14}, s, k)), g20, y05 => Boo.or.l(S.Atom.has(a117, s, k), S.Atom.has(b14, s, k), atom(ls, a, a117, s, k, K.and.l(Rc.Atom.is(ls, a, a117), Rc.Atom.is(ls, b, b14), t018), y05)), y05 => Boo.or.r(S.Atom.has(a117, s, k), S.Atom.has(b14, s, k), atom(ls, b, b14, s, k, K.and.r(Rc.Atom.is(ls, a, a117), Rc.Atom.is(ls, b, b14), t018), y05))))(g)
    case Fl.Code.min{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
    case Fl.Code.stuck{} Rc.Mode.same{}:
      K.ff(Boo.True(S.Code.has(d0, s, k)), g)
    case Fl.Code.stuck{} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, s, k), h)
