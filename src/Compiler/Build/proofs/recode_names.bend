# Build: a better code names what the old one names
# =================================================
#
# When Rc.Same.code takes d for c, each home that c names d names too. An operation that d leaves
# out names nothing (Rc.Op.is_plain).

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Vf
import ../../Recode/impl.bend as Rc
import ../../Recode/proofs/eq.bend as Q
import ../../Recode/proofs/is.bend as Is
import ../../Recode/proofs/shape.bend as Sh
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
    case Fl.Atom.imm{+v} Fl.Atom.loc{+j}:
      K.ff(Boo.True(S.Atom.has(Fl.Atom.loc{j}, s, k)), t)
    case Fl.Atom.loc{+i} Fl.Atom.imm{+w}:
      K.ff(Boo.True(S.Atom.has(Fl.Atom.imm{w}, s, k)), h)
    case Fl.Atom.loc{+i} Fl.Atom.loc{+j}:
      h

def atoms(+ls: Rc.Levels(), as: Y.Atms(), bs: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Rc.Atoms.are(ls, as, bs)), h: Boo.True(S.Atoms.has(as, s, k))) -> Boo.True(S.Atoms.has(bs, s, k)):
  match as bs:
    case Nil{} Nil{}:
      h
    case Con{+a, +r} Con{+b, +q}:
      Boo.or.map(S.Atom.has(a, s, k), S.Atoms.has(r, s, k), S.Atom.has(b, s, k), S.Atoms.has(q, s, k), h, x => atom(ls, a, b, s, k, Kt.and.l(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, q), t), x), x => atoms(ls, r, q, s, k, K.and.r(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, q), t), x))
    case Nil{} Con{+b, +q}:
      K.ff(Boo.True(S.Atoms.has(Con{b, q}, s, k)), t)
    case Con{+a, +r} Nil{}:
      K.ff(Boo.True(S.Atoms.has(Nil{}, s, k)), t)

def fn(+f: Nt.Fn, +g: Nt.Fn, +s: Nt.Side, +k: Fun.Name(), t: Q.T(Nt.Fn.is_eq(f, g)), h: Boo.True(Fun.Fn.is(f, s, k))) -> Boo.True(Fun.Fn.is(g, s, k)):
  %Sam.fn.eq(f, g, t) : Boo.True(Fun.Fn.is(_, s, k))
  h

def atom.two(+ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +a1: Fl.Atom, +b1: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Rc.Atom.is(ls, a, a1) && Rc.Atom.is(ls, b, b1)), h: Boo.True(Bool.or(S.Atom.has(a, s, k), S.Atom.has(b, s, k)))) -> Boo.True(Bool.or(S.Atom.has(a1, s, k), S.Atom.has(b1, s, k))):
  Boo.or.map(S.Atom.has(a, s, k), S.Atom.has(b, s, k), S.Atom.has(a1, s, k), S.Atom.has(b1, s, k), h, x => atom(ls, a, a1, s, k, Kt.and.l(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), t), x), x => atom(ls, b, b1, s, k, K.and.r(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), t), x))

def fn.atoms(+ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), +f1: Nt.Fn, +l1: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Nt.Fn.is_eq(f, f1) && Rc.Atoms.are(ls, l, l1)), h: Boo.True(Bool.or(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k)))) -> Boo.True(Bool.or(Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k))):
  Boo.or.map(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k), h, x => fn(f, f1, s, k, Kt.and.l(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t), x), x => atoms(ls, l, l1, s, k, K.and.r(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t), x))

def op(+ls: Rc.Levels(), o: Fl.Op, p: Fl.Op, +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Rc.Op.is(ls, o, p)), h: Boo.True(S.Op.has(o, s, k))) -> Boo.True(S.Op.has(p, s, k)):
  Vf.op.diag(o, p, o0 => p0 => Rc.Op.is(ls, o0, p0), o0 => p0 => Boo.True(S.Op.has(o0, s, k)) -> Boo.True(S.Op.has(p0, s, k)), t, {==},
    +q => +a => +b => +q1 => +a1 => +b1 => +t0 => h0 => atom.two(ls, a, b, a1, b1, s, k, K.and.r(Nt.Quan.is_eq(q, q1), Rc.Atom.is(ls, a, a1) && Rc.Atom.is(ls, b, b1), t0), h0),
    +a => +b => +a1 => +b1 => +t0 => h0 => atom.two(ls, a, b, a1, b1, s, k, t0, h0),
    +j => +l => +j1 => +l1 => +t0 => h0 => atoms(ls, l, l1, s, k, K.and.r(Sd.Name.is_eq(j, j1), Rc.Atoms.are(ls, l, l1), t0), h0),
    +f => +l => +f1 => +l1 => +t0 => h0 => fn.atoms(ls, f, l, f1, l1, s, k, t0, h0),
    +f => +l => +f1 => +l1 => +t0 => h0 => fn.atoms(ls, f, l, f1, l1, s, k, t0, h0),
    _ => _ => _ => _ => _ => _ => _ => h0 => h0,
    +r => +a => +b => +x => +y => +r1 => +a1 => +b1 => +x1 => +y1 => +t0 => h0 => atom.two(ls, x, y, x1, y1, s, k, K.and.r(Rc.Atom.is(ls, b, b1), Rc.Atom.is(ls, x, x1) && Rc.Atom.is(ls, y, y1), K.and.r(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, x, x1) && Rc.Atom.is(ls, y, y1)), K.and.r(Rc.Rel.same(r, r1), Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, x, x1) && Rc.Atom.is(ls, y, y1))), t0))), h0),
    +x => +x1 => +t0 => h0 => atom(ls, x, x1, s, k, t0, h0))(h)

def ctor.plain(v: Fl.Val, +j: List<&2, Word(8n)>, +s: Nt.Side, +k: Fun.Name(), -G: Type, t: Q.T(Rc.Atom.is_plain(Fl.Atom.imm{Fl.Val.ctor{j, v}})), h: Boo.True(S.Atom.has(Fl.Atom.imm{Fl.Val.ctor{j, v}}, s, k))) -> G:
  Vf.val.at(11n, v, u => Rc.Atom.is_plain(Fl.Atom.imm{Fl.Val.ctor{j, u}}), u => Boo.True(S.Atom.has(Fl.Atom.imm{Fl.Val.ctor{j, u}}, s, k)) -> G, t, {==}, _ => h0 => K.ff(G, h0))(h)

def val.plain.d(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.nat{_}:
      True{}
    case Fl.Val.u32{_}:
      True{}
    case _:
      False{}

def u32.no(x: U32, -s: Nt.Side, -k: Fun.Name(), -G: Type, h: Boo.True(S.Atom.has(Fl.Atom.imm{Fl.Val.u32{x}}, s, k))) -> G:
  match x:
    case U32{_}:
      K.ff(G, h)

def val.plain(v: Fl.Val, +s: Nt.Side, +k: Fun.Name(), -G: Type, t: Q.T(Rc.Atom.is_plain(Fl.Atom.imm{v})), h: Boo.True(S.Atom.has(Fl.Atom.imm{v}, s, k))) -> G:
  Vf.val.at.f(4n, Bool, v, u => Rc.Atom.is_plain(Fl.Atom.imm{u}), val.plain.d,
    u => b => Q.T(b) -> Boo.True(S.Atom.has(Fl.Atom.imm{u}, s, k)) -> G,
    +u => t0 => h0 => Vf.val.at.f2(5n, 6n, Bool, u, val.plain.d, _ => False{},
      w => b => Q.T(b) -> Boo.True(S.Atom.has(Fl.Atom.imm{w}, s, k)) -> G,
      _ => t1 => _ => K.ff(G, t1), {==}, _ => _ => h1 => K.ff(G, h1), +x => _ => h1 => u32.no(x, s, k, G, h1))(t0, h0),
    {==}, +j => +vs => t0 => h0 => ctor.plain(vs, j, s, k, G, t0, h0))(t, h)

def atom.plain(a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), -G: Type, t: Q.T(Rc.Atom.is_plain(a)), h: Boo.True(S.Atom.has(a, s, k))) -> G:
  match a:
    case Fl.Atom.loc{_}:
      K.ff(G, h)
    case Fl.Atom.imm{v}:
      val.plain(v, s, k, G, t, h)

# an operation that may be left out names nothing
def op.plain(o: Fl.Op, +s: Nt.Side, +k: Fun.Name(), -G: Data, +t: Q.T(Rc.Op.is_plain(o)), h: Boo.True(S.Op.has(o, s, k))) -> G:
  Vf.op.at2(5n, 6n, o, Rc.Op.is_plain, u => Boo.True(S.Op.has(u, s, k)) -> G, t, {==},
    _ => _ => _ => _ => h0 => K.ff(G, h0),
    _ => _ => _ => +x => +y => +t0 => h0 => Boo.or.case(S.Atom.has(x, s, k), S.Atom.has(y, s, k), G, h0, q => atom.plain(x, s, k, G, Kt.and.l(Rc.Atom.is_plain(x), Rc.Atom.is_plain(y), t0), q), q => atom.plain(y, s, k, G, K.and.r(Rc.Atom.is_plain(x), Rc.Atom.is_plain(y), t0), q)))(h)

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
    case Fl.Code.split{+q, +a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.unpair{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.pair{+q, +a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.data{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.rfl{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.mat{+a, +j2, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.norm{+a, +c}:
      Boo.or.r(S.Atom.has(a, s, k), S.Code.has(c, s, k), h)
    case Fl.Code.arm{+a, +j2, +n0, +c, +o, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k))), Boo.or.l(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k)), h))
    case Fl.Code.more{+a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.num{+t, +a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.test{+r, +a, +b, +c, +d}:
      Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h)
    case Fl.Code.len{+a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.at{+a, +b, +b2, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k))), Boo.or.r(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(c, s, k), S.Code.has(d, s, k), h)))
    case Fl.Code.ret{+a}:
      K.ff(Boo.True(S.Code.has(Fl.Code.ret{a}, s, k)), h)
    case Fl.Code.eval{+a}:
      K.ff(Boo.True(S.Code.has(Fl.Code.eval{a}, s, k)), h)
    case Fl.Code.app{+q, +a, +b}:
      K.ff(Boo.True(S.Code.has(Fl.Code.app{q, a, b}, s, k)), h)
    case Fl.Code.apply{+q, +a, +b}:
      K.ff(Boo.True(S.Code.has(Fl.Code.apply{q, a, b}, s, k)), h)
    case Fl.Code.jump{+f, +l}:
      K.ff(Boo.True(S.Code.has(Fl.Code.jump{f, l}, s, k)), h)
    case Fl.Code.min{+a, +b}:
      K.ff(Boo.True(S.Code.has(Fl.Code.min{a, b}, s, k)), h)
    case Fl.Code.stuck{}:
      K.ff(Boo.True(S.Code.has(Fl.Code.stuck{}, s, k)), h)

def two(d: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(Rc.Code.two(d), s, k))) -> Boo.True(S.Code.has(d, s, k)):
  match d:
    case Fl.Code.op{+o0, +c}:
      K.ff(Boo.True(S.Code.has(Fl.Code.op{o0, c}, s, k)), h)
    case Fl.Code.push{+f, +l, +c}:
      K.ff(Boo.True(S.Code.has(Fl.Code.push{f, l, c}, s, k)), h)
    case Fl.Code.open{+a, +c}:
      K.ff(Boo.True(S.Code.has(Fl.Code.open{a, c}, s, k)), h)
    case Fl.Code.split{+q, +a, +c}:
      K.ff(Boo.True(S.Code.has(Fl.Code.split{q, a, c}, s, k)), h)
    case Fl.Code.unpair{+a, +c}:
      K.ff(Boo.True(S.Code.has(Fl.Code.unpair{a, c}, s, k)), h)
    case Fl.Code.pair{+q, +a, +c}:
      K.ff(Boo.True(S.Code.has(Fl.Code.pair{q, a, c}, s, k)), h)
    case Fl.Code.data{+a, +c}:
      K.ff(Boo.True(S.Code.has(Fl.Code.data{a, c}, s, k)), h)
    case Fl.Code.rfl{+a, +c}:
      K.ff(Boo.True(S.Code.has(Fl.Code.rfl{a, c}, s, k)), h)
    case Fl.Code.mat{+a, +j2, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.norm{+a, +c}:
      K.ff(Boo.True(S.Code.has(Fl.Code.norm{a, c}, s, k)), h)
    case Fl.Code.arm{+a, +j2, +n0, +c, +o, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k))), Boo.or.r(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d, s, k)), Boo.or.l(S.Code.has(o, s, k), S.Code.has(d, s, k), h)))
    case Fl.Code.more{+a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.num{+t, +a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.test{+r, +a, +b, +c, +d}:
      Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h)
    case Fl.Code.len{+a, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.at{+a, +b, +b2, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k))), Boo.or.r(S.Atom.has(x, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)), Boo.or.r(S.Code.has(c, s, k), S.Code.has(d, s, k), h)))
    case Fl.Code.ret{+a}:
      K.ff(Boo.True(S.Code.has(Fl.Code.ret{a}, s, k)), h)
    case Fl.Code.eval{+a}:
      K.ff(Boo.True(S.Code.has(Fl.Code.eval{a}, s, k)), h)
    case Fl.Code.app{+q, +a, +b}:
      K.ff(Boo.True(S.Code.has(Fl.Code.app{q, a, b}, s, k)), h)
    case Fl.Code.apply{+q, +a, +b}:
      K.ff(Boo.True(S.Code.has(Fl.Code.apply{q, a, b}, s, k)), h)
    case Fl.Code.jump{+f, +l}:
      K.ff(Boo.True(S.Code.has(Fl.Code.jump{f, l}, s, k)), h)
    case Fl.Code.min{+a, +b}:
      K.ff(Boo.True(S.Code.has(Fl.Code.min{a, b}, s, k)), h)
    case Fl.Code.stuck{}:
      K.ff(Boo.True(S.Code.has(Fl.Code.stuck{}, s, k)), h)

def three(d: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(Rc.Code.three(d), s, k))) -> Boo.True(S.Code.has(d, s, k)):
  Vf.code.at.f(10n, Bool, d, c => S.Code.has(Rc.Code.three(c), s, k), _ => False{}, c => b => Boo.True(b) -> Boo.True(S.Code.has(c, s, k)),
    +c => h0 => K.ff(Boo.True(S.Code.has(c, s, k)), h0), {==},
    +a => _ => _ => +c => +o => +d2 => h0 => Boo.or.r(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d2, s, k))), Boo.or.r(S.Code.has(c, s, k), Bool.or(S.Code.has(o, s, k), S.Code.has(d2, s, k)), Boo.or.r(S.Code.has(o, s, k), S.Code.has(d2, s, k), h0))))(h)

# Boolean splitters
# -----------------

def sp2(+a: Bool, +b: Bool, -R: Type, +h: Q.T(a && b), k: @+ha: Q.T(a) -> Q.T(b) -> R) -> R:
  k(Kt.and.l(a, b, h), K.and.r(a, b, h))

def sp3(+a: Bool, +b: Bool, +c: Bool, -R: Type, +h: Q.T(a && (b && c)), k: @+ha: Q.T(a) -> Q.T(b) -> Q.T(c) -> R) -> R:
  sp2(b, c, R, K.and.r(a, b && c, h), hb => hc => k(Kt.and.l(a, b && c, h), hb, hc))

def sp4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, -R: Type, +h: Q.T(a && (b && (c && d))), k: Q.T(a) -> Q.T(b) -> Q.T(c) -> Q.T(d) -> R) -> R:
  sp3(b, c, d, R, K.and.r(a, b && (c && d), h), hb => hc => hd => k(Kt.and.l(a, b && (c && d), h), hb, hc, hd))

def or3(+a: Bool, +b: Bool, +c: Bool, -R: Data, h: Boo.True(Bool.or(a, Bool.or(b, c))), fa: Boo.True(a) -> R, fb: Boo.True(b) -> R, fc: Boo.True(c) -> R) -> R:
  Boo.or.case(a, Bool.or(b, c), R, h, fa, y => Boo.or.case(b, c, R, y, fb, fc))

def or4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, -R: Data, h: Boo.True(Bool.or(a, Bool.or(b, Bool.or(c, d)))), fa: Boo.True(a) -> R, fb: Boo.True(b) -> R, fc: Boo.True(c) -> R, fd: Boo.True(d) -> R) -> R:
  Boo.or.case(a, Bool.or(b, Bool.or(c, d)), R, h, fa, y => or3(b, c, d, R, y, fb, fc, fd))

# what an instruction itself names
def u.op(d0: Fl.Code, +ls: Rc.Levels(), +o0: Fl.Op, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.op(ls, o0, d0)), g: Boo.True(S.Op.has(o0, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.op(d0, ls, o0, D => (@g: Boo.True(S.Op.has(o0, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +o01 => +c2 => +t0 => g => Boo.or.l(S.Op.has(o01, s, k), S.Code.has(c2, s, k), op(ls, o0, o01, s, k, t0, g)))(g)

def u.push(d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.push(ls, f, l, d0)), g: Boo.True(Bool.or(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k)))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.push(d0, ls, f, l, D => (@g: Boo.True(Bool.or(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k))) -> Boo.True(S.Code.has(D, s, k))), h, +f1 => +l1 => +c2 => +t0 => g =>
    Boo.or.case(Fun.Fn.is(f1, s, k), S.Atoms.has(l1, s, k), Boo.True(S.Code.has(Fl.Code.push{f1, l1, c2}, s, k)), fn.atoms(ls, f, l, f1, l1, s, k, t0, g),
      y => Boo.or.l(Fun.Fn.is(f1, s, k), Bool.or(S.Atoms.has(l1, s, k), S.Code.has(c2, s, k)), y),
      y => Boo.or.r(Fun.Fn.is(f1, s, k), Bool.or(S.Atoms.has(l1, s, k), S.Code.has(c2, s, k)), Boo.or.l(S.Atoms.has(l1, s, k), S.Code.has(c2, s, k), y))))(g)

def u.open(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.open(ls, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.open(d0, ls, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +c2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), S.Code.has(c2, s, k), atom(ls, a, a1, s, k, t0, g)))(g)

def u.split(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.split(ls, q, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.split(d0, ls, q, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +q1 => +a1 => +c2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), S.Code.has(c2, s, k), atom(ls, a, a1, s, k, K.and.r(Nt.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a1), t0), g)))(g)

def u.unpair(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.unpair(ls, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.unpair(d0, ls, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +c2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), S.Code.has(c2, s, k), atom(ls, a, a1, s, k, t0, g)))(g)

def u.pair(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.pair(ls, q, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.pair(d0, ls, q, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +q1 => +a1 => +c2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), S.Code.has(c2, s, k), atom(ls, a, a1, s, k, K.and.r(Nt.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a1), t0), g)))(g)

def u.data(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.data(ls, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.data(d0, ls, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +c2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), S.Code.has(c2, s, k), atom(ls, a, a1, s, k, t0, g)))(g)

def u.rfl(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.rfl(ls, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.rfl(d0, ls, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +c2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), S.Code.has(c2, s, k), atom(ls, a, a1, s, k, t0, g)))(g)

def u.mat(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +j2: List<&2, Word(8n)>, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.mat(ls, a, j2, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.mat(d0, ls, a, j2, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +k1 => +c2 => +d2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k)), atom(ls, a, a1, s, k, Kt.and.l(Rc.Atom.is(ls, a, a1), Sd.Name.is_eq(j2, k1), t0), g)))(g)

def u.norm(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.norm(ls, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.norm(d0, ls, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +c2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), S.Code.has(c2, s, k), atom(ls, a, a1, s, k, t0, g)))(g)

def u.arm(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +j2: List<&2, Word(8n)>, +n0: Nat, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.arm(ls, a, j2, n0, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.arm(d0, ls, a, j2, n0, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +k1 => +n01 => +c2 => +o2 => +d2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), Bool.or(S.Code.has(c2, s, k), Bool.or(S.Code.has(o2, s, k), S.Code.has(d2, s, k))), atom(ls, a, a1, s, k, Kt.and.l(Rc.Atom.is(ls, a, a1), Sd.Name.is_eq(j2, k1) && (Nat.is_eq(n0, n01)), t0), g)))(g)

def u.more(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.more(ls, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.more(d0, ls, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +c2 => +d2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k)), atom(ls, a, a1, s, k, t0, g)))(g)

def u.num(d0: Fl.Code, +ls: Rc.Levels(), +t: Nt.Num, +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.num(ls, t, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.num(d0, ls, t, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +t1 => +a1 => +c2 => +d2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k)), atom(ls, a, a1, s, k, K.and.r(Nt.Num.is_eq(t, t1), Rc.Atom.is(ls, a, a1), t0), g)))(g)

def u.len(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.len(ls, a, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.len(d0, ls, a, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +c2 => +d2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k)), atom(ls, a, a1, s, k, t0, g)))(g)

def u.at(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.at(ls, a, b, b2, d0)), g: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.at(d0, ls, a, b, b2, D => (@g: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +b1 => +b21 => +c2 => +d2 => +t0 => g => Boo.or.l(S.Atom.has(a1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k)), atom(ls, a, a1, s, k, Kt.and.l(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1) && Rc.Atom.is(ls, b2, b21), t0), g)))(g)

def u.put(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.put(ls, a, b, b2, x, d0)), g: Boo.True(Bool.or(S.Atom.has(a, s, k), S.Atom.has(x, s, k)))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.put(d0, ls, a, b, b2, x, D => (@g: Boo.True(Bool.or(S.Atom.has(a, s, k), S.Atom.has(x, s, k))) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +b1 => +b21 => +x1 => +c2 => +d2 => +t0 => g =>
    sp4(Rc.Atom.is(ls, a, a1), Rc.Atom.is(ls, b, b1), Rc.Atom.is(ls, b2, b21), Rc.Atom.is(ls, x, x1), Boo.True(S.Code.has(Fl.Code.put{a1, b1, b21, x1, c2, d2}, s, k)), t0, ta => _ => _ => tx =>
      Boo.or.case(S.Atom.has(a, s, k), S.Atom.has(x, s, k), Boo.True(S.Code.has(Fl.Code.put{a1, b1, b21, x1, c2, d2}, s, k)), g,
        y => Boo.or.l(S.Atom.has(a1, s, k), Bool.or(S.Atom.has(x1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k))), atom(ls, a, a1, s, k, ta, y)),
        y => Boo.or.r(S.Atom.has(a1, s, k), Bool.or(S.Atom.has(x1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k))), Boo.or.l(S.Atom.has(x1, s, k), Bool.or(S.Code.has(c2, s, k), S.Code.has(d2, s, k)), atom(ls, x, x1, s, k, tx, y))))))(g)

def u.ret(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.ret(ls, a, d0)), g: Boo.True(S.Code.has(Fl.Code.ret{a}, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.ret(d0, ls, a, D => (@g: Boo.True(S.Code.has(Fl.Code.ret{a}, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +t0 => g => atom(ls, a, a1, s, k, t0, g))(g)

def u.eval(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.eval(ls, a, d0)), g: Boo.True(S.Code.has(Fl.Code.eval{a}, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.eval(d0, ls, a, D => (@g: Boo.True(S.Code.has(Fl.Code.eval{a}, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +t0 => g => atom(ls, a, a1, s, k, t0, g))(g)

def u.app(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.app(ls, q, a, b, d0)), g: Boo.True(S.Code.has(Fl.Code.app{q, a, b}, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.app(d0, ls, q, a, b, D => (@g: Boo.True(S.Code.has(Fl.Code.app{q, a, b}, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +q1 => +a1 => +b1 => +t0 => g => atom.two(ls, a, b, a1, b1, s, k, K.and.r(Nt.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a1) && Rc.Atom.is(ls, b, b1), t0), g))(g)

def u.apply(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.apply(ls, q, a, b, d0)), g: Boo.True(S.Code.has(Fl.Code.apply{q, a, b}, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.apply(d0, ls, q, a, b, D => (@g: Boo.True(S.Code.has(Fl.Code.apply{q, a, b}, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +q1 => +a1 => +b1 => +t0 => g => atom.two(ls, a, b, a1, b1, s, k, K.and.r(Nt.Bool.is_eq(q, q1), Rc.Atom.is(ls, a, a1) && Rc.Atom.is(ls, b, b1), t0), g))(g)

def u.jump(d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.jump(ls, f, l, d0)), g: Boo.True(S.Code.has(Fl.Code.jump{f, l}, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.jump(d0, ls, f, l, D => (@g: Boo.True(S.Code.has(Fl.Code.jump{f, l}, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +f1 => +l1 => +t0 => g => fn.atoms(ls, f, l, f1, l1, s, k, t0, g))(g)

def u.min(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), h: Q.T(Rc.Is.min(ls, a, b, d0)), g: Boo.True(S.Code.has(Fl.Code.min{a, b}, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Is.min(d0, ls, a, b, D => (@g: Boo.True(S.Code.has(Fl.Code.min{a, b}, s, k)) -> Boo.True(S.Code.has(D, s, k))), h, +a1 => +b1 => +t0 => g => atom.two(ls, a, b, a1, b1, s, k, t0, g))(g)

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
    case Rc.Mode.wrap{Rc.Wrap{+v, got, +a, x, n, s0, i, l, +f, zs, z}}:
      Boo.True(Four(d, f, a, v, s, k))

def Go(+c: Fl.Code, +s: Nt.Side, +k: Fun.Name()) -> Type:
  @+t: Rc.Mode -> @+d: Fl.Code -> @+ls: Rc.Levels() -> @+m: Nat -> @+ks: Rc.Seens() -> @+h: Q.T(Rc.Same.code(c, t, d, ls, m, ks)) -> @g: Boo.True(S.Code.has(c, s, k)) -> Out(t, d, s, k)

def four.d(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(d, s, k))) -> Boo.True(Four(d, f, a, v, s, k)):
  Boo.or.l(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), h)

def four.f(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(f, s, k))) -> Boo.True(Four(d, f, a, v, s, k)):
  Boo.or.r(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), Boo.or.l(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), h))

def four.a(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(Four(d, f, a, v, s, k)):
  Boo.or.r(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), Boo.or.r(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), Boo.or.l(S.Atom.has(a, s, k), V.has(v, s, k), h)))

def four.v(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(V.has(v, s, k))) -> Boo.True(Four(d, f, a, v, s, k)):
  Boo.or.r(S.Code.has(d, s, k), Bool.or(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k))), Boo.or.r(S.Code.has(f, s, k), Bool.or(S.Atom.has(a, s, k), V.has(v, s, k)), Boo.or.r(S.Atom.has(a, s, k), V.has(v, s, k), h)))

def four.sub(+d: Fl.Code, +f: Fl.Code, +a: Fl.Atom, +v: Maybe<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Four(d, Rc.Code.one(f), a, v, s, k))) -> Boo.True(Four(d, f, a, v, s, k)):
  or4(S.Code.has(d, s, k), S.Code.has(Rc.Code.one(f), s, k), S.Atom.has(a, s, k), V.has(v, s, k), Boo.True(Four(d, f, a, v, s, k)), h,
    y => four.d(d, f, a, v, s, k, y),
    y => four.f(d, f, a, v, s, k, one(f, s, k, y)),
    y => four.a(d, f, a, v, s, k, y),
    y => four.v(d, f, a, v, s, k, y))

def read.four(+b: Fl.Atom, +k0: Fl.Atom, +x: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Four(d1, f, b, None{}, s, k))) -> Boo.True(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d2}}, s, k)):
  +hb = S.Atom.has(b, s, k)
  +hd1 = S.Code.has(d1, s, k)
  +hl = S.Code.has(Fl.Code.len{a2, f, d2}, s, k)
  or4(hd1, S.Code.has(f, s, k), hb, False{}, Boo.True(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d2}}, s, k)), h,
    y => Boo.or.r(hb, Bool.or(hd1, hl), Boo.or.l(hd1, hl, y)),
    y => Boo.or.r(hb, Bool.or(hd1, hl), Boo.or.r(hd1, hl, Boo.or.r(S.Atom.has(a2, s, k), Bool.or(S.Code.has(f, s, k), S.Code.has(d2, s, k)), Boo.or.l(S.Code.has(f, s, k), S.Code.has(d2, s, k), y)))),
    y => Boo.or.l(hb, Bool.or(hd1, hl), y),
    y => K.ff(Boo.True(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d2}}, s, k)), y))

def read.last(+b: Fl.Atom, +k0: Fl.Atom, +x: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(d2, s, k))) -> Boo.True(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d2}}, s, k)):
  +hl = S.Code.has(Fl.Code.len{a2, f, d2}, s, k)
  Boo.or.r(S.Atom.has(b, s, k), Bool.or(S.Code.has(d1, s, k), hl), Boo.or.r(S.Code.has(d1, s, k), hl, Boo.or.r(S.Atom.has(a2, s, k), Bool.or(S.Code.has(f, s, k), S.Code.has(d2, s, k)), Boo.or.r(S.Code.has(f, s, k), S.Code.has(d2, s, k), h))))

def read.atom(+b: Fl.Atom, +k0: Fl.Atom, +x: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Rc.Atom.is(ls, a, b)), h: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(Fl.Code.at{b, k0, x, d1, Fl.Code.len{a2, f, d2}}, s, k)):
  Boo.or.l(S.Atom.has(b, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d2}, s, k)), atom(ls, a, b, s, k, t, h))

def write.four(+b: Fl.Atom, +k0: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Four(d1, f, b, Some{v0}, s, k))) -> Boo.True(S.Code.has(Fl.Code.put{b, k0, x, v0, d1, Fl.Code.len{a2, f, d2}}, s, k)):
  +hb = S.Atom.has(b, s, k)
  +hv = S.Atom.has(v0, s, k)
  +hd1 = S.Code.has(d1, s, k)
  +hl = S.Code.has(Fl.Code.len{a2, f, d2}, s, k)
  or4(hd1, S.Code.has(f, s, k), hb, hv, Boo.True(S.Code.has(Fl.Code.put{b, k0, x, v0, d1, Fl.Code.len{a2, f, d2}}, s, k)), h,
    y => Boo.or.r(hb, Bool.or(hv, Bool.or(hd1, hl)), Boo.or.r(hv, Bool.or(hd1, hl), Boo.or.l(hd1, hl, y))),
    y => Boo.or.r(hb, Bool.or(hv, Bool.or(hd1, hl)), Boo.or.r(hv, Bool.or(hd1, hl), Boo.or.r(hd1, hl, Boo.or.r(S.Atom.has(a2, s, k), Bool.or(S.Code.has(f, s, k), S.Code.has(d2, s, k)), Boo.or.l(S.Code.has(f, s, k), S.Code.has(d2, s, k), y))))),
    y => Boo.or.l(hb, Bool.or(hv, Bool.or(hd1, hl)), y),
    y => Boo.or.r(hb, Bool.or(hv, Bool.or(hd1, hl)), Boo.or.l(hv, Bool.or(hd1, hl), y)))

def write.last(+b: Fl.Atom, +k0: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Code.has(d2, s, k))) -> Boo.True(S.Code.has(Fl.Code.put{b, k0, x, v0, d1, Fl.Code.len{a2, f, d2}}, s, k)):
  +hl = S.Code.has(Fl.Code.len{a2, f, d2}, s, k)
  Boo.or.r(S.Atom.has(b, s, k), Bool.or(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), hl)), Boo.or.r(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), hl), Boo.or.r(S.Code.has(d1, s, k), hl, Boo.or.r(S.Atom.has(a2, s, k), Bool.or(S.Code.has(f, s, k), S.Code.has(d2, s, k)), Boo.or.r(S.Code.has(f, s, k), S.Code.has(d2, s, k), h)))))

def write.atom(+b: Fl.Atom, +k0: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), +t: Q.T(Rc.Atom.is(ls, a, b)), h: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(Fl.Code.put{b, k0, x, v0, d1, Fl.Code.len{a2, f, d2}}, s, k)):
  Boo.or.l(S.Atom.has(b, s, k), Bool.or(S.Atom.has(v0, s, k), Bool.or(S.Code.has(d1, s, k), S.Code.has(Fl.Code.len{a2, f, d2}, s, k))), atom(ls, a, b, s, k, t, h))

def near.four(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +s: Nt.Side, +k: Fun.Name(), q: {Rc.Mode.near(ls, a, d0, m) == Some{w} : Maybe<&2, Rc.Wrap>}, h: Out(Rc.Mode.wrap{w}, Rc.Code.one(d0), s, k)) -> Boo.True(S.Code.has(d0, s, k)):
  Sh.near(d0, D => (@h: Out(Rc.Mode.wrap{w}, Rc.Code.one(D), s, k) -> Boo.True(S.Code.has(D, s, k))), ls, a, m, w, q,
    +b => +k0 => +x => +d1 => +a2 => +f => +d2 => +t => +u => h => read.four(b, k0, x, d1, a2, f, d2, s, k, (%Equal.sym(Rc.Wrap, Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, u) : Out(Rc.Mode.wrap{_}, d1, s, k); h)),
    +b => +k0 => +x => +v0 => +d1 => +a2 => +f => +d2 => +t => +u => h => write.four(b, k0, x, v0, d1, a2, f, d2, s, k, (%Equal.sym(Rc.Wrap, Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, u) : Out(Rc.Mode.wrap{_}, d1, s, k); h)))(h)

def near.last(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +s: Nt.Side, +k: Fun.Name(), q: {Rc.Mode.near(ls, a, d0, m) == Some{w} : Maybe<&2, Rc.Wrap>}, h: Boo.True(S.Code.has(Rc.Code.two(Rc.Code.two(d0)), s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Sh.near(d0, D => (@h: Boo.True(S.Code.has(Rc.Code.two(Rc.Code.two(D)), s, k)) -> Boo.True(S.Code.has(D, s, k))), ls, a, m, w, q,
    +b => +k0 => +x => +d1 => +a2 => +f => +d2 => +t => +u => h => read.last(b, k0, x, d1, a2, f, d2, s, k, h),
    +b => +k0 => +x => +v0 => +d1 => +a2 => +f => +d2 => +t => +u => h => write.last(b, k0, x, v0, d1, a2, f, d2, s, k, h))(h)

def near.atom(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +s: Nt.Side, +k: Fun.Name(), q: {Rc.Mode.near(ls, a, d0, m) == Some{w} : Maybe<&2, Rc.Wrap>}, h: Boo.True(S.Atom.has(a, s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  Sh.near(d0, D => (@h: Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(D, s, k))), ls, a, m, w, q,
    +b => +k0 => +x => +d1 => +a2 => +f => +d2 => +t => +u => h => read.atom(b, k0, x, d1, a2, f, d2, ls, a, s, k, Kt.and.l(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k0) && (Rc.Atom.is(ls, a, a2) && Rc.Atom.is_there(x, m)), t), h),
    +b => +k0 => +x => +v0 => +d1 => +a2 => +f => +d2 => +t => +u => h => write.atom(b, k0, x, v0, d1, a2, f, d2, ls, a, s, k, Kt.and.l(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k0) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && Rc.Atom.is_there(v0, m))), t), h))(h)

def g.len(mo: Maybe<&2, Rc.Wrap>, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, +s: Nt.Side, +k: Fun.Name(), ihc: Go(c, s, k), ihd: Go(d, s, k), +q: {Rc.Mode.near(ls, a, d0, m) == mo : Maybe<&2, Rc.Wrap>}, +h: Q.T(Rc.Near.if(mo, u => Rc.Is.len(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), w => Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks))), g: Boo.True(Bool.or(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k))))) -> Boo.True(S.Code.has(d0, s, k)):
  match mo:
    case Some{+w}:
      sp2(Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks), Boo.True(S.Code.has(d0, s, k)), h, hc => hd =>
        or3(S.Atom.has(a, s, k), S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), g,
          y => near.atom(d0, ls, a, m, w, s, k, q, y),
          y => near.four(d0, ls, a, m, w, s, k, q, ihc(Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks, hc, y)),
          y => near.last(d0, ls, a, m, w, s, k, q, ihd(Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks, hd, y))))
    case None{}:
      sp3(Rc.Is.len(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Boo.True(S.Code.has(d0, s, k)), h, hi => hc => hd =>
        or3(S.Atom.has(a, s, k), S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), g,
          y => u.len(d0, ls, a, s, k, hi, y),
          y => one(d0, s, k, ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, hc, y)),
          y => two(d0, s, k, ihd(Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, hd, y))))

def g.op(z: Bool, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +o: Fl.Op, +c: Fl.Code, +d0: Fl.Code, +s: Nt.Side, +k: Fun.Name(), ihc: Go(c, s, k), +q: {Rc.Is.op(ls, o, d0) == z : Bool}, +h: Q.T(Rc.Bool.if(z, u => Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m)), u => Rc.Op.is_plain(o) && Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks))), g: Boo.True(Bool.or(S.Op.has(o, s, k), S.Code.has(c, s, k)))) -> Boo.True(S.Code.has(d0, s, k)):
  match z:
    case True{}:
      Boo.or.case(S.Op.has(o, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g,
        y => u.op(d0, ls, o, s, k, q, y),
        y => one(d0, s, k, ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m), h, y)))
    case False{}:
      +ls1 = Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o))
      sp2(Rc.Op.is_plain(o), Rc.Same.code(c, Rc.Mode.same{}, d0, ls1, m, ks), Boo.True(S.Code.has(d0, s, k)), h, +hp => hc =>
        Boo.or.case(S.Op.has(o, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g,
          y => op.plain(o, s, k, Boo.True(S.Code.has(d0, s, k)), hp, y),
          y => ihc(Rc.Mode.same{}, d0, ls1, m, ks, hc, y)))

def step1(+p: Bool, +a: Fl.Atom, +c: Fl.Code, +d0: Fl.Code, +ls1: Rc.Levels(), +m1: Nat, +ks: Rc.Seens(), +s: Nt.Side, +k: Fun.Name(),
  +h: Q.T(p && Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks)), g: Boo.True(Bool.or(S.Atom.has(a, s, k), S.Code.has(c, s, k))),
  fu: Q.T(p) -> Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(d0, s, k)),
  fc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks)) -> Boo.True(S.Code.has(c, s, k)) -> Boo.True(S.Code.has(Rc.Code.one(d0), s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  sp2(p, Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks), Boo.True(S.Code.has(d0, s, k)), h, +hp => hc =>
    Boo.or.case(S.Atom.has(a, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g, y => fu(hp, y), y => one(d0, s, k, fc(hc, y))))

def step2(+p: Bool, +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, +ls1: Rc.Levels(), +m1: Nat, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +s: Nt.Side, +k: Fun.Name(),
  +h: Q.T(p && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks))), g: Boo.True(Bool.or(S.Atom.has(a, s, k), Bool.or(S.Code.has(c, s, k), S.Code.has(d, s, k)))),
  fu: Q.T(p) -> Boo.True(S.Atom.has(a, s, k)) -> Boo.True(S.Code.has(d0, s, k)),
  fc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks)) -> Boo.True(S.Code.has(c, s, k)) -> Boo.True(S.Code.has(Rc.Code.one(d0), s, k)),
  fd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)) -> Boo.True(S.Code.has(d, s, k)) -> Boo.True(S.Code.has(Rc.Code.two(d0), s, k))) -> Boo.True(S.Code.has(d0, s, k)):
  sp3(p, Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Boo.True(S.Code.has(d0, s, k)), h, +hp => hc => hd =>
    or3(S.Atom.has(a, s, k), S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), g, y => fu(hp, y), y => one(d0, s, k, fc(hc, y)), y => two(d0, s, k, fd(hd, y))))

def walk(c0: Fl.Code, t: Rc.Mode, +d0: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +s: Nt.Side, +k: Fun.Name(), +h: Q.T(Rc.Same.code(c0, t, d0, ls, m, ks)), g: Boo.True(S.Code.has(c0, s, k))) -> Out(t, d0, s, k):
  match c0 t:
    case Fl.Code.op{+o0, +c} Rc.Mode.same{}:
      g.op(Rc.Is.op(ls, o0, d0), ls, m, ks, o0, c, d0, s, k, (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => g9 => walk(c, t9, d9, l9, m9, k9, s, k, h9, g9)), {==}, h, g)
    case Fl.Code.op{+o0, +c} Rc.Mode.wrap{Rc.Wrap{+v9, +got, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      +w1 = {Rc.Wrap{v9, got, a9, x9, n9, Rc.Wrap.sub(n9, s9, l9, o0), Rc.Wrap.and(s9, x9, ls, i9, l9, o0), 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z} : Rc.Wrap}
      sp2(Rc.Is.op(zs, o0, f9), Rc.Same.code(c, Rc.Mode.wrap{w1}, d0, Rc.Levels.add(ls, None{}), m, ks), Boo.True(Four(d0, f9, a9, v9, s, k)), h, ho => hc =>
        Boo.or.case(S.Op.has(o0, s, k), S.Code.has(c, s, k), Boo.True(Four(d0, f9, a9, v9, s, k)), g,
          y => four.f(d0, f9, a9, v9, s, k, u.op(f9, zs, o0, s, k, ho, y)),
          y => four.sub(d0, f9, a9, v9, s, k, walk(c, Rc.Mode.wrap{w1}, d0, Rc.Levels.add(ls, None{}), m, ks, s, k, hc, y))))
    case Fl.Code.push{+f, +l, +c} Rc.Mode.same{}:
      sp2(Rc.Is.push(ls, f, l, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Boo.True(S.Code.has(d0, s, k)), h, +hp => hc =>
        or3(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), S.Code.has(c, s, k), Boo.True(S.Code.has(d0, s, k)), g,
          y => u.push(d0, ls, f, l, s, k, hp, Boo.or.l(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), y)),
          y => u.push(d0, ls, f, l, s, k, hp, Boo.or.r(Fun.Fn.is(f, s, k), S.Atoms.has(l, s, k), y)),
          y => one(d0, s, k, walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks, s, k, hc, y))))
    case Fl.Code.open{+a, +c} Rc.Mode.same{}:
      step1(Rc.Is.open(ls, a, d0), a, c, d0, Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, h, g, hp => y => u.open(d0, ls, a, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, hc, y))
    case Fl.Code.split{+q, +a, +c} Rc.Mode.same{}:
      step1(Rc.Is.split(ls, q, a, d0), a, c, d0, Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, h, g, hp => y => u.split(d0, ls, q, a, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, hc, y))
    case Fl.Code.unpair{+a, +c} Rc.Mode.same{}:
      step1(Rc.Is.unpair(ls, a, d0), a, c, d0, Rc.Levels.more(ls, 3n, m), 3n+m, ks, s, k, h, g, hp => y => u.unpair(d0, ls, a, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks, s, k, hc, y))
    case Fl.Code.pair{+q, +a, +c} Rc.Mode.same{}:
      step1(Rc.Is.pair(ls, q, a, d0), a, c, d0, Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, h, g, hp => y => u.pair(d0, ls, q, a, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, s, k, hc, y))
    case Fl.Code.data{+a, +c} Rc.Mode.same{}:
      step1(Rc.Is.data(ls, a, d0), a, c, d0, ls, m, ks, s, k, h, g, hp => y => u.data(d0, ls, a, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks, s, k, hc, y))
    case Fl.Code.rfl{+a, +c} Rc.Mode.same{}:
      step1(Rc.Is.rfl(ls, a, d0), a, c, d0, ls, m, ks, s, k, h, g, hp => y => u.rfl(d0, ls, a, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks, s, k, hc, y))
    case Fl.Code.mat{+a, +j2, +c, +d} Rc.Mode.same{}:
      step2(Rc.Is.mat(ls, a, j2, d0), a, c, d, d0, ls, m, ls, m, ks, s, k, h, g, hp => y => u.mat(d0, ls, a, j2, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks, s, k, hc, y), hd => y => walk(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, s, k, hd, y))
    case Fl.Code.norm{+a, +c} Rc.Mode.same{}:
      step1(Rc.Is.norm(ls, a, d0), a, c, d0, Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, h, g, hp => y => u.norm(d0, ls, a, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, hc, y))
    case Fl.Code.arm{+a, +j2, +n0, +c, +o, +d} Rc.Mode.same{}:
      +ls1 = Rc.Levels.more(ls, n0, m)
      +m1 = Nat.add(n0, m)
      sp4(Rc.Is.arm(ls, a, j2, n0, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks), Rc.Same.code(o, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.three(d0), ls, m, ks), Boo.True(S.Code.has(d0, s, k)), h, +hp => hc => ho => hd =>
        or4(S.Atom.has(a, s, k), S.Code.has(c, s, k), S.Code.has(o, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), g,
          y => u.arm(d0, ls, a, j2, n0, s, k, hp, y),
          y => one(d0, s, k, walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks, s, k, hc, y)),
          y => two(d0, s, k, walk(o, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, s, k, ho, y)),
          y => three(d0, s, k, walk(d, Rc.Mode.same{}, Rc.Code.three(d0), ls, m, ks, s, k, hd, y))))
    case Fl.Code.more{+a, +c, +d} Rc.Mode.same{}:
      step2(Rc.Is.more(ls, a, d0), a, c, d, d0, ls, m, ls, m, ks, s, k, h, g, hp => y => u.more(d0, ls, a, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks, s, k, hc, y), hd => y => walk(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, s, k, hd, y))
    case Fl.Code.num{+t, +a, +c, +d} Rc.Mode.same{}:
      step2(Rc.Is.num(ls, t, a, d0), a, c, d, d0, ls, m, ls, m, ks, s, k, h, g, hp => y => u.num(d0, ls, t, a, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks, s, k, hc, y), hd => y => walk(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, s, k, hd, y))
    case Fl.Code.test{+r, +a, +b, +c, +d} Rc.Mode.same{}:
      sp3(Rc.Is.test(ls, r, a, b, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Boo.True(S.Code.has(d0, s, k)), h, _ => hc => hd =>
        Boo.or.case(S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), g,
          y => one(d0, s, k, walk(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks, s, k, hc, y)),
          y => two(d0, s, k, walk(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, s, k, hd, y))))
    case Fl.Code.len{+a, +c, +d} Rc.Mode.same{}:
      g.len(Rc.Mode.near(ls, a, d0, m), ls, m, ks, a, c, d, d0, s, k, (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => g9 => walk(c, t9, d9, l9, m9, k9, s, k, h9, g9)), (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => g9 => walk(d, t9, d9, l9, m9, k9, s, k, h9, g9)), {==}, h, g)
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.same{}:
      step2(Rc.Is.at(ls, a, b, b2, d0), a, c, d, d0, Rc.Levels.more(ls, 1n, m), 1n+m, ls, m, ks, s, k, h, g, hp => y => u.at(d0, ls, a, b, b2, s, k, hp, y), hc => y => walk(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, hc, y), hd => y => walk(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, s, k, hd, y))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, +got, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      sp3(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), Boo.True(Four(d0, f9, a9, None{}, s, k)), h, hw => hc => hd =>
        or3(S.Atom.has(a, s, k), S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(Four(d0, f9, a9, None{}, s, k)), g,
          y => four.a(d0, f9, a9, None{}, s, k, atom(ls, a, a9, s, k, Kt.and.l(Rc.Atom.is(ls, a, a9), Rc.Atom.is_loc(b, n9) && Rc.Level.has(i9, b2), hw), y)),
          y => four.d(d0, f9, a9, None{}, s, k, walk(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, s, k, hc, y)),
          y => four.f(d0, f9, a9, None{}, s, k, walk(d, Rc.Mode.same{}, f9, zs, z, ks, s, k, hd, y))))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      +w1 = {Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z} : Rc.Wrap}
      sp4(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Is.at(zs, a, b, b2, f9), Rc.Same.code(c, Rc.Mode.wrap{w1}, d0, Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks), Boo.True(Four(d0, f9, a9, Some{v9}, s, k)), h, hw => _ => hc => hd =>
        or3(S.Atom.has(a, s, k), S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(Four(d0, f9, a9, Some{v9}, s, k)), g,
          y => four.a(d0, f9, a9, Some{v9}, s, k, atom(ls, a, a9, s, k, Kt.and.l(Rc.Atom.is(ls, a, a9), Rc.Atom.is_loc(b, n9) && Rc.Level.has(i9, b2), hw), y)),
          y => four.sub(d0, f9, a9, Some{v9}, s, k, walk(c, Rc.Mode.wrap{w1}, d0, Rc.Levels.add(ls, None{}), m, ks, s, k, hc, y)),
          y => four.f(d0, f9, a9, Some{v9}, s, k, two(f9, s, k, walk(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks, s, k, hd, y)))))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), h)
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.same{}:
      sp3(Rc.Is.put(ls, a, b, b2, x, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Boo.True(S.Code.has(d0, s, k)), h, +hp => hc => hd =>
        or4(S.Atom.has(a, s, k), S.Atom.has(x, s, k), S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(S.Code.has(d0, s, k)), g,
          y => u.put(d0, ls, a, b, b2, x, s, k, hp, Boo.or.l(S.Atom.has(a, s, k), S.Atom.has(x, s, k), y)),
          y => u.put(d0, ls, a, b, b2, x, s, k, hp, Boo.or.r(S.Atom.has(a, s, k), S.Atom.has(x, s, k), y)),
          y => one(d0, s, k, walk(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, s, k, hc, y)),
          y => two(d0, s, k, walk(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, s, k, hd, y))))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      sp4(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Atom.is(ls, x, v9), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), Boo.True(Four(d0, f9, a9, Some{v9}, s, k)), h, hw => hx => hc => hd =>
        or4(S.Atom.has(a, s, k), S.Atom.has(x, s, k), S.Code.has(c, s, k), S.Code.has(d, s, k), Boo.True(Four(d0, f9, a9, Some{v9}, s, k)), g,
          y => four.a(d0, f9, a9, Some{v9}, s, k, atom(ls, a, a9, s, k, Kt.and.l(Rc.Atom.is(ls, a, a9), Rc.Atom.is_loc(b, n9) && Rc.Level.has(i9, b2), hw), y)),
          y => four.v(d0, f9, a9, Some{v9}, s, k, atom(ls, x, v9, s, k, hx, y)),
          y => four.d(d0, f9, a9, Some{v9}, s, k, walk(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, s, k, hc, y)),
          y => four.f(d0, f9, a9, Some{v9}, s, k, walk(d, Rc.Mode.same{}, f9, zs, z, ks, s, k, hd, y))))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      sp3(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), False{}, Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), Out(Rc.Mode.wrap{Rc.Wrap{None{}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), h, _ => hf => _ => K.ff(Out(Rc.Mode.wrap{Rc.Wrap{None{}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), hf))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{+v9, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{v9, False{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, s, k), h)
    case Fl.Code.ret{+a} Rc.Mode.same{}:
      u.ret(d0, ls, a, s, k, h, g)
    case Fl.Code.eval{+a} Rc.Mode.same{}:
      u.eval(d0, ls, a, s, k, h, g)
    case Fl.Code.app{+q, +a, +b} Rc.Mode.same{}:
      u.app(d0, ls, q, a, b, s, k, h, g)
    case Fl.Code.apply{+q, +a, +b} Rc.Mode.same{}:
      u.apply(d0, ls, q, a, b, s, k, h, g)
    case Fl.Code.jump{+f, +l} Rc.Mode.same{}:
      u.jump(d0, ls, f, l, s, k, h, g)
    case Fl.Code.min{+a, +b} Rc.Mode.same{}:
      u.min(d0, ls, a, b, s, k, h, g)
    case Fl.Code.stuck{} Rc.Mode.same{}:
      K.ff(Boo.True(S.Code.has(d0, s, k)), g)
    case _ Rc.Mode.wrap{+w8}:
      K.ff(Out(Rc.Mode.wrap{w8}, d0, s, k), h)
