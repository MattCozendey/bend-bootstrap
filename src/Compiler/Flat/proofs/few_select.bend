# flat: Select names the labels of the plain blocks
# =================================================
#
# When the code of a block has only labels of xs (Code.only), so has the function that
# Select makes of it. Plain code has no numbers and no operations on them, and makes no
# constructors: it makes pairs. To take a pair apart with its label (unpair) names Q0 and Q1.

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/proofs/object.bend as Oj
import ./few_names.bend as N
import ./few_object.bend as O
import ./few_emit.bend as E

# The labels of plain blocks
# --------------------------

def Val.only(v: Fl.Val, +xs: N.Keys()) -> Data:
  match v:
    case Fl.Val.lab{+k}:
      N.In(xs, k)
    case Fl.Val.ctor{+k, _}:
      N.In(xs, k)
    case Fl.Val.odd{+k}:
      N.In(xs, k)
    case _:
      Unit

def Atom.only(a: Fl.Atom, +xs: N.Keys()) -> Data:
  match a:
    case Fl.Atom.loc{_}:
      Unit
    case Fl.Atom.imm{v}:
      Val.only(v, xs)

def Atoms.only(as: List<&2, Fl.Atom>, +xs: N.Keys()) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{a, rest}:
      K.P2(Atom.only(a, xs), Atoms.only(rest, xs))

def Op.only(o: Fl.Op, +xs: N.Keys()) -> Data:
  match o:
    case Fl.Op.tup{_, a, b}:
      K.P2(Atom.only(a, xs), Atom.only(b, xs))
    case Fl.Op.con{a, b}:
      K.P2(Atom.only(a, xs), Atom.only(b, xs))
    case Fl.Op.fun{_, as}:
      Atoms.only(as, xs)
    case Fl.Op.exp{_, as}:
      Atoms.only(as, xs)
    case Fl.Op.ctor{_, _}:
      E.No()
    case Fl.Op.prim{_, _, _}:
      E.No()
    case Fl.Op.pick{_, _, _, _, _}:
      E.No()

# the names of the two quantities
    case Fl.Op.whole{x}:
      Atom.only(x, xs)


def Quans(+xs: N.Keys()) -> Data:
  K.P2(N.In(xs, Cd.Name.quan(True{})), N.In(xs, Cd.Name.quan(False{})))

# the labels that the code of an array names
def Seen.only(t: Sl.Tree, +xs: N.Keys()) -> Data:
  match t:
    case Sl.Tree.none{}:
      Unit
    case _:
      K.P2(N.In(xs, Sl.Name.leaf()), N.In(xs, Sl.Name.node()))

# those that the case of the constructor k names in the code of its fields and its test
def Arm.only(+k: N.Key(), +xs: N.Keys()) -> Data:
  K.P2(E.Field.only(Nt.Special.of(k), xs), Seen.only(Sl.Tree.named(k), xs))

def Code.only(c: Fl.Code, +xs: N.Keys()) -> Data:
  match c:
    case Fl.Code.op{o, d}:
      K.P2(Op.only(o, xs), Code.only(d, xs))
    case Fl.Code.push{_, as, d}:
      K.P2(Atoms.only(as, xs), Code.only(d, xs))
    case Fl.Code.open{a, d}:
      K.P2(Atom.only(a, xs), Code.only(d, xs))
    case Fl.Code.split{_, a, d}:
      K.P2(Atom.only(a, xs), Code.only(d, xs))
    case Fl.Code.unpair{a, d}:
      K.P2(Quans(xs), K.P2(Atom.only(a, xs), Code.only(d, xs)))
    case Fl.Code.pair{_, a, d}:
      K.P2(Atom.only(a, xs), Code.only(d, xs))
    case Fl.Code.data{a, d}:
      K.P2(Atom.only(a, xs), Code.only(d, xs))
    case Fl.Code.rfl{a, d}:
      K.P2(Atom.only(a, xs), Code.only(d, xs))
    case Fl.Code.norm{a, d}:
      K.P2(Atom.only(a, xs), Code.only(d, xs))
    case Fl.Code.mat{a, +k, h, m}:
      K.P2(Atom.only(a, xs), K.P2(N.In(xs, k), K.P2(Code.only(h, xs), Code.only(m, xs))))
    case Fl.Code.arm{a, +k, _, h, o, m}:
      K.P2(Atom.only(a, xs), K.P2(N.In(xs, k), K.P2(Arm.only(k, xs), K.P2(Code.only(h, xs), K.P2(Code.only(o, xs), Code.only(m, xs))))))
    case Fl.Code.more{a, h, m}:
      K.P2(Atom.only(a, xs), K.P2(Code.only(h, xs), Code.only(m, xs)))
    case Fl.Code.num{_, _, _, _}:
      E.No()
    case Fl.Code.test{_, _, _, _, _}:
      E.No()
    case Fl.Code.len{_, _, _}:
      E.No()
    case Fl.Code.at{_, _, _, _, _}:
      E.No()
    case Fl.Code.put{_, _, _, _, _, _}:
      E.No()
    case Fl.Code.ret{a}:
      Atom.only(a, xs)
    case Fl.Code.eval{a}:
      Atom.only(a, xs)
    case Fl.Code.app{_, f, x}:
      K.P2(Atom.only(f, xs), Atom.only(x, xs))
    case Fl.Code.apply{_, f, p}:
      K.P2(Atom.only(f, xs), Atom.only(p, xs))
    case Fl.Code.min{a, b}:
      K.P2(Atom.only(a, xs), Atom.only(b, xs))
    case Fl.Code.jump{f, as}:
      K.P2(E.Far(f), Atoms.only(as, xs))
    case Fl.Code.stuck{}:
      Unit

def Blocks.only(bs: List<&2, Fl.Block>, +xs: N.Keys()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Fl.Block{_, _, _, c}, rest}:
      K.P2(Code.only(c, xs), Blocks.only(rest, xs))

# Words
# -----

def wd.fun(vs: Fl.Val, -w: Nt.Wd, -xs: N.Keys(), h: E.Wd.only(w, xs)) -> E.Wd.only(Sl.Wd.fun(vs, w), xs):
  match vs:
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      h
    case Fl.Val.con{_, _}:
      Unit{}

def wd(v: Fl.Val, -xs: N.Keys(), h: Val.only(v, xs)) -> E.Wd.only(Sl.Wd.of(v), xs):
  match v:
    case Fl.Val.lab{_}:
      h
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.ctor{+k, vs}:
      wd.fun(vs, Nt.Wd.ctor{k}, xs, h)
    case Fl.Val.odd{_}:
      h
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.fun{+f, vs}:
      wd.fun(vs, Nt.Wd.fun{f}, xs, Unit{})
    case Fl.Val.exp{+f, vs}:
      wd.fun(vs, Nt.Wd.exp{f}, xs, Unit{})
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

# Environments
# ------------

def Opt.only(m: Maybe<&2, Nt.Exp>, +xs: N.Keys()) -> Data:
  match m:
    case Some{e}:
      E.Exp.only(e, xs)
    case None{}:
      Unit

def or.any(m: Maybe<&2, Nt.Exp>, -xs: N.Keys(), h: Opt.only(m, xs)) -> E.Exp.only(Sl.Exp.or(m), xs):
  match m:
    case Some{_}:
      h
    case None{}:
      Unit{}

def get(es: List<&2, Nt.Exp>, i: Nat, -xs: N.Keys(), h: E.Exps.only(es, xs)) -> Opt.only(List.get(&2, Nt.Exp, es, i), xs):
  match es i:
    case Nil{} 0n:
      Unit{}
    case Nil{} 1n+_:
      Unit{}
    case Con{_, _} 0n:
      (a, _) = h
      a
    case Con{_, +rest} 1n+p:
      (_, b) = h
      get(rest, p, xs, b)

def Env.only(env: Sl.Env, +xs: N.Keys()) -> Data:
  match env:
    case Sl.Env{_, es}:
      E.Exps.only(es, xs)

def at(env: Sl.Env, +i: Nat, -xs: N.Keys(), h: Env.only(env, xs)) -> E.Exp.only(Sl.Env.at(env, i), xs):
  match env:
    case Sl.Env{+n, +es}:
      or.any(List.get(&2, Nt.Exp, es, Nat.sub(n, 1n+i)), xs, get(es, Nat.sub(n, 1n+i), xs, h))

def snoc(env: Sl.Env, -e: Nt.Exp, -xs: N.Keys(), h: Env.only(env, xs), g: E.Exp.only(e, xs)) -> Env.only(Sl.Env.snoc(env, e), xs):
  match env:
    case Sl.Env{_, _}:
      (g, h)

def with(es: List<&2, Nt.Exp>, +env: Sl.Env, -xs: N.Keys(), a: E.Exps.only(es, xs), h: Env.only(env, xs)) -> Env.only(Sl.Env.with(es, env), xs):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      (i, j) = a
      with(rest, Sl.Env.snoc(env, e), xs, j, snoc(env, e, xs, h, i))

def env.of(+es: List<&2, Nt.Exp>, -xs: N.Keys(), a: E.Exps.only(es, xs)) -> Env.only(Sl.Env.of(es), xs):
  with(es, Sl.Env{0n, Nil{}}, xs, a, Unit{})

def atom(+env: Sl.Env, a: Fl.Atom, -xs: N.Keys(), h: Env.only(env, xs), g: Atom.only(a, xs)) -> E.Exp.only(Sl.Atom.exp(env, a), xs):
  match a:
    case Fl.Atom.loc{+i}:
      at(env, i, xs, h)
    case Fl.Atom.imm{v}:
      wd(v, xs, g)

def atoms(+env: Sl.Env, as: List<&2, Fl.Atom>, -xs: N.Keys(), +h: Env.only(env, xs), g: Atoms.only(as, xs)) -> E.Exps.only(Sl.Atom.exps(env, as), xs):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      (i, j) = g
      (atom(env, a, xs, h, i), atoms(env, rest, xs, h, j))

def append(es: List<&2, Nt.Exp>, -fs: List<&2, Nt.Exp>, -xs: N.Keys(), h: E.Exps.only(es, xs), g: E.Exps.only(fs, xs)) -> E.Exps.only(List.append(&2, Nt.Exp, es, fs), xs):
  match es:
    case Nil{}:
      g
    case Con{_, +rest}:
      (i, j) = h
      (i, append(rest, fs, xs, j, g))

def locs(n: Nat, +i: Nat, -es: List<&2, Nt.Exp>, -xs: N.Keys(), h: E.Exps.only(es, xs)) -> E.Exps.only(Sl.Exp.locs(n, i, es), xs):
  match n:
    case 0n:
      h
    case 1n+p:
      (Unit{}, locs(p, 1n+i, es, xs, h))

def loads(n: Nat, +l: Nat, +i: Nat, -xs: N.Keys()) -> E.Exps.only(Sl.Exp.loads(n, l, i), xs):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (Unit{}, loads(p, l, 1n+i, xs))

# Instructions
# ------------

def exp.code(-e: Nt.Exp, -xs: N.Keys(), +h: E.Exp.only(e, xs)) -> E.Exp.only(Sl.Exp.code(e), xs):
  (Unit{}, (h, (Unit{}, (h, h))))

def give(-e: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), h: E.Exp.only(e, xs), +g: E.Exp.only(k, xs)) -> E.Ins.only(Sl.Ins.give(e, k), xs):
  (g, (h, (g, Unit{})))

def words(d: Bool, -f: Nt.Exp, -x: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), hf: E.Exp.only(f, xs), hx: E.Exp.only(x, xs), hk: E.Exp.only(k, xs)) -> E.Exps.only(Sl.Call.words(d, f, x, k), xs):
  match d:
    case False{}:
      (hf, (hx, (hk, Unit{})))
    case True{}:
      (hf, (hx, (hk, (Unit{}, Unit{}))))

def app.any(+d: Bool, -f: Nt.Exp, -x: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), +hf: E.Exp.only(f, xs), hx: E.Exp.only(x, xs), hk: E.Exp.only(k, xs)) ->
  E.Ins.only(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, k)}, Sl.Ins.stuck()}, xs):
  (Unit{}, (hf, (Unit{}, ((exp.code(f, xs, hf), words(d, f, x, k, xs, hf, hx, hk)), Unit{}))))

def app(+d: Bool, f: Nt.Exp, -x: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), hf: E.Exp.only(f, xs), hx: E.Exp.only(x, xs), hk: E.Exp.only(k, xs)) -> E.Ins.only(Sl.Ins.app(d, f, x, k), xs):
  match f:
    case Nt.Exp.imm{Nt.Wd.fun{+g}}:
      (Unit{}, words(d, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k, xs, Unit{}, hx, hk))
    case Nt.Exp.loc{+a}:
      app.any(d, Nt.Exp.loc{a}, x, k, xs, hf, hx, hk)
    case Nt.Exp.reg{+a}:
      app.any(d, Nt.Exp.reg{a}, x, k, xs, hf, hx, hk)
    case Nt.Exp.load{+a, +b}:
      app.any(d, Nt.Exp.load{a, b}, x, k, xs, hf, hx, hk)
    case Nt.Exp.field{+a, +b, +c}:
      app.any(d, Nt.Exp.field{a, b, c}, x, k, xs, hf, hx, hk)
    case Nt.Exp.byte{+a, +b}:
      app.any(d, Nt.Exp.byte{a, b}, x, k, xs, hf, hx, hk)
    case Nt.Exp.op{+a, +b, +c}:
      app.any(d, Nt.Exp.op{a, b, c}, x, k, xs, hf, hx, hk)
    case Nt.Exp.if{+a, +b, +c, +i, +j}:
      app.any(d, Nt.Exp.if{a, b, c, i, j}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.ptr{+a, +b, +c, +uw19}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.ptr{a, b, c, uw19}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.ctor{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.ctor{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.odd{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.odd{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.lab{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.lab{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.rfl{}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.opq{}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.nil{}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.nat{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.nat{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.word{+a, +b}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.word{a, b}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.u32{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.u32{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.exp{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.exp{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.none{}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.none{}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.hdr{+a, +b}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.hdr{a, b}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.fwd{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.fwd{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.adr{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.adr{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.num{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.num{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.slot{+a, +b}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.slot{a, b}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.raw{+a}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.raw{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw20}}:
      app.any(d, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw20}}, x, k, xs, hf, hx, hk)

def eval(-e: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), +h: E.Exp.only(e, xs), +g: E.Exp.only(k, xs)) -> E.Ins.only(Sl.Ins.eval(e, k), xs):
  (Unit{}, (h, (Unit{}, (give(e, k, xs, h, g), (Unit{}, (h, (Unit{}, ((exp.code(e, xs, h), (h, (g, Unit{}))), (Unit{}, (h, (g, Unit{})))))))))))

def pair(-e: Nt.Exp, -c: Nt.Ins, -xs: N.Keys(), +h: E.Exp.only(e, xs), g: E.Ins.only(c, xs)) -> E.Ins.only(Sl.Ins.pair(e, c), xs):
  (Unit{}, (h, (Unit{}, (h, ((h, Unit{}), g)))))

def norm(-e: Nt.Exp, -c: Nt.Ins, -xs: N.Keys(), +h: E.Exp.only(e, xs), g: E.Ins.only(c, xs)) -> E.Ins.only(Sl.Ins.norm(e, c), xs):
  (Unit{}, (h, (Unit{}, (h, ((h, Unit{}), g)))))

def first(d: Bool, -xs: N.Keys()) -> E.Test.only(Sl.Test.first(d), xs):
  match d:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def fields(n: Nat, +k: N.Key(), -e: Nt.Exp, +i: Nat, -c: Nt.Ins, -xs: N.Keys(), +f: E.Field.only(Nt.Special.of(k), xs), +h: E.Exp.only(e, xs), g: E.Ins.only(c, xs)) -> E.Ins.only(Sl.Ins.fields(n, k, e, i, c), xs):
  match n:
    case 0n:
      g
    case 1n+p:
      ((f, h), fields(p, k, e, 1n+i, c, xs, f, h, g))

def hold(es: List<&2, Nt.Exp>, -w: Nt.Wd, -t: Nt.Cell, -f: Nt.Fn, -c: Nt.Ins, -xs: N.Keys(), h: E.Exps.only(es, xs), a: E.Wd.only(w, xs), b: E.Cell.only(t, xs), g: E.Ins.only(c, xs)) -> E.Ins.only(Sl.Hold.cell(es, w, t, f, c), xs):
  match es:
    case Nil{}:
      (a, g)
    case Con{_, _}:
      (b, ((Unit{}, h), g))

def op(o: Fl.Op, +env: Sl.Env, +l: Nat, -c: Nt.Ins, -xs: N.Keys(), +h: Env.only(env, xs), a: Op.only(o, xs), g: E.Ins.only(c, xs)) -> E.Ins.only(Sl.Op.ins(o, env, l, c), xs):
  match o:
    case Fl.Op.tup{_, +x, +y}:
      (i, j) = a
      (Unit{}, ((atom(env, x, xs, h, i), (atom(env, y, xs, h, j), Unit{})), g))
    case Fl.Op.con{+x, +y}:
      (i, j) = a
      ((atom(env, x, xs, h, i), (atom(env, y, xs, h, j), Unit{})), g)
    case Fl.Op.fun{+f, +as}:
      hold(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, xs, atoms(env, as, xs, h, a), Unit{}, Unit{}, g)
    case Fl.Op.exp{+f, +as}:
      hold(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, xs, atoms(env, as, xs, h, a), Unit{}, Unit{}, g)
    case Fl.Op.ctor{+k, +as}:
      K.ff(E.Ins.only(Sl.Op.ins(Fl.Op.ctor{k, as}, env, l, c), xs), a)
    case Fl.Op.prim{+p, +x, +y}:
      K.ff(E.Ins.only(Sl.Op.ins(Fl.Op.prim{p, x, y}, env, l, c), xs), a)
    case Fl.Op.pick{+r, +x, +y, +u, +v}:
      K.ff(E.Ins.only(Sl.Op.ins(Fl.Op.pick{r, x, y, u, v}, env, l, c), xs), a)
    case Fl.Op.whole{+x}:
      +ax = atom(env, x, xs, h, a)
      (Unit{}, (((Unit{}, (ax, (Unit{}, (ax, ax)))), ((Unit{}, (ax, (Unit{}, (ax, ax)))), Unit{})), ((Unit{}, (ax, (Unit{}, (Unit{}, ax)))), g)))

# Codes
# -----

def Gen.only(g: Sl.Gen, +xs: N.Keys()) -> Data:
  match g:
    case Sl.Gen{c, _}:
      E.Ins.only(c, xs)

def gen.with(g: Sl.Gen, -m: Nat, -f: Nt.Ins -> Nt.Ins, -xs: N.Keys(), h: Gen.only(g, xs), k: @+c: Nt.Ins -> E.Ins.only(c, xs) -> E.Ins.only(f(c), xs)) -> Gen.only(Sl.Gen.with(g, m, f), xs):
  match g:
    case Sl.Gen{+c, _}:
      k(c, h)

def gen.twice.at(-m: Nat, g: Sl.Gen, -f: Nt.Ins -> Nt.Ins, -d: Nt.Ins -> Nt.Ins, -xs: N.Keys(), h: Gen.only(g, xs), k: @+c: Nt.Ins -> E.Ins.only(c, xs) -> E.Ins.only(d(f(c)), xs)) -> Gen.only(Sl.Gen.with(Sl.Gen.with(g, m, f), 0n, d), xs):
  match g:
    case Sl.Gen{+c, _}:
      k(c, h)

def gen.twice(g: Sl.Gen, -f: Nt.Ins -> Nt.Ins, -d: Nt.Ins -> Nt.Ins, -xs: N.Keys(), h: Gen.only(g, xs), k: @+c: Nt.Ins -> E.Ins.only(c, xs) -> E.Ins.only(d(f(c)), xs)) -> Gen.only(Sl.Gen.with(Sl.Gen.with(g, 0n, f), 0n, d), xs):
  gen.twice.at(0n, g, f, d, xs, h, k)

def gen.or(g: Sl.Gen, h: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, -xs: N.Keys(), a: Gen.only(g, xs), b: Gen.only(h, xs), k: @+c: Nt.Ins -> @+d: Nt.Ins -> E.Ins.only(c, xs) -> E.Ins.only(d, xs) -> E.Ins.only(f(c, d), xs)) -> Gen.only(Sl.Gen.or(g, h, f), xs):
  match g h:
    case Sl.Gen{+c, _} Sl.Gen{+d, _}:
      k(c, d, a, b)

def gen.or3(g: Sl.Gen, h: Sl.Gen, i: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, -xs: N.Keys(), a: Gen.only(g, xs), b: Gen.only(h, xs), c: Gen.only(i, xs),
  k: @+x: Nt.Ins -> @+y: Nt.Ins -> @+z: Nt.Ins -> E.Ins.only(x, xs) -> E.Ins.only(y, xs) -> E.Ins.only(z, xs) -> E.Ins.only(f(x, y, z), xs)) -> Gen.only(Sl.Gen.or3(g, h, i, f), xs):
  match g h i:
    case Sl.Gen{+x, _} Sl.Gen{+y, _} Sl.Gen{+z, _}:
      k(x, y, z, a, b, c)

def Go() -> Type:
  Sl.Env -> Nat -> Sl.Gen

def arm.let(+r: Nat, +k: N.Key(), +e: Nt.Exp, +n: Nat, +env: Sl.Env, go: Go(), -xs: N.Keys(), h: Env.only(env, xs), he: E.Exp.only(e, xs), hf: E.Field.only(Nt.Special.of(k), xs), hg: @+v: Sl.Env -> @+m: Nat -> Env.only(v, xs) -> Gen.only(go(v, m), xs)) ->
  Gen.only(Sl.Gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e, 0n, c)), xs):
  +v = Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env)
  gen.with(go(v, Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e, 0n, c), xs, hg(v, Nat.add(r, n), with(Sl.Exp.locs(r, n, Nil{}), env, xs, locs(r, n, Nil{}, xs, Unit{}), h)), +c => g => fields(r, k, e, 0n, c, xs, hf, he, g))

def arm.none(s: Sl.Fields, +r: Nat, +k: N.Key(), e: Nt.Exp, +n: Nat, +env: Sl.Env, go: Go(), -xs: N.Keys(), h: Env.only(env, xs), he: E.Exp.only(e, xs), hf: E.Field.only(Nt.Special.of(k), xs), hg: @+v: Sl.Env -> @+m: Nat -> Env.only(v, xs) -> Gen.only(go(v, m), xs)) ->
  Gen.only(Sl.Arm.gen(s, Sl.Tree.none{}, r, k, e, n, env, go), xs):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      hg(Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), n, with(Sl.Exp.loads(r, l, 0n), env, xs, loads(r, l, 0n, xs), h))
    case Sl.Fields.load{} Nt.Exp.reg{+a}:
      arm.let(r, k, Nt.Exp.reg{a}, n, env, go, xs, h, he, hf, hg)
    case Sl.Fields.load{} Nt.Exp.load{+a, +b}:
      arm.let(r, k, Nt.Exp.load{a, b}, n, env, go, xs, h, he, hf, hg)
    case Sl.Fields.load{} Nt.Exp.field{+a, +b, +c}:
      arm.let(r, k, Nt.Exp.field{a, b, c}, n, env, go, xs, h, he, hf, hg)
    case Sl.Fields.load{} Nt.Exp.byte{+a, +b}:
      arm.let(r, k, Nt.Exp.byte{a, b}, n, env, go, xs, h, he, hf, hg)
    case Sl.Fields.load{} Nt.Exp.op{+a, +b, +c}:
      arm.let(r, k, Nt.Exp.op{a, b, c}, n, env, go, xs, h, he, hf, hg)
    case Sl.Fields.load{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      arm.let(r, k, Nt.Exp.if{a, b, c, i, j}, n, env, go, xs, h, he, hf, hg)
    case Sl.Fields.load{} Nt.Exp.imm{+a}:
      arm.let(r, k, Nt.Exp.imm{a}, n, env, go, xs, h, he, hf, hg)
    case Sl.Fields.let{} +e0:
      arm.let(r, k, e0, n, env, go, xs, h, he, hf, hg)

def half(d: Bool, +l: Nat, -xs: N.Keys()) -> E.Exp.only(Sl.Exp.half(l, d), xs):
  match d:
    case True{}:
      (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))
    case False{}:
      (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))

def Halves(+l: Nat) -> Nt.Ins -> Nt.Ins:
  c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}

def Leaf(+l: Nat) -> Nt.Ins -> Nt.Ins:
  c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}

def env.two(+env: Sl.Env, +n: Nat, -xs: N.Keys(), h: Env.only(env, xs)) -> Env.only(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), xs):
  with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env, xs, (Unit{}, (Unit{}, Unit{})), h)

def arm.node(s: Sl.Fields, +r: Nat, +k: N.Key(), e: Nt.Exp, +n: Nat, +env: Sl.Env, go: Go(), -xs: N.Keys(), h: Env.only(env, xs), he: E.Exp.only(e, xs), hg: @+v: Sl.Env -> @+m: Nat -> Env.only(v, xs) -> Gen.only(go(v, m), xs)) ->
  Gen.only(Sl.Arm.gen(s, Sl.Tree.node{}, r, k, e, n, env, go), xs):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      gen.with(go(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n), 0n, Halves(l), xs, hg(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n, env.two(env, n, xs, h)), +c => g => (half(True{}, l, xs), (half(False{}, l, xs), g)))
    case Sl.Fields.load{} Nt.Exp.imm{+a}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.imm{a}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.load{} Nt.Exp.reg{+a}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.reg{a}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.load{} Nt.Exp.load{+a, +b}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.load{a, b}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.load{} Nt.Exp.field{+a, +b, +c}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.field{a, b, c}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.load{} Nt.Exp.byte{+a, +b}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.byte{a, b}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.load{} Nt.Exp.op{+a, +b, +c}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.op{a, b, c}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.load{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.if{a, b, c, i, j}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      gen.with(go(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n), 0n, Halves(l), xs, hg(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n, env.two(env, n, xs, h)), +c => g => (half(True{}, l, xs), (half(False{}, l, xs), g)))
    case Sl.Fields.let{} Nt.Exp.imm{+a}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.imm{a}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.let{} Nt.Exp.reg{+a}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.reg{a}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.let{} Nt.Exp.load{+a, +b}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.load{a, b}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.let{} Nt.Exp.field{+a, +b, +c}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.field{a, b, c}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.let{} Nt.Exp.byte{+a, +b}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.byte{a, b}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.let{} Nt.Exp.op{+a, +b, +c}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.op{a, b, c}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))
    case Sl.Fields.let{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      gen.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Halves(n), c0 => Nt.Ins.let{Nt.Exp.if{a, b, c, i, j}, c0}, xs, hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.two(env, 1n+n, xs, h)), +c0 => g => (he, (half(True{}, n, xs), (half(False{}, n, xs), g))))

def arm.leaf(s: Sl.Fields, +r: Nat, +k: N.Key(), e: Nt.Exp, +n: Nat, +env: Sl.Env, go: Go(), -xs: N.Keys(), h: Env.only(env, xs), he: E.Exp.only(e, xs), hg: @+v: Sl.Env -> @+m: Nat -> Env.only(v, xs) -> Gen.only(go(v, m), xs)) ->
  Gen.only(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, k, e, n, env, go), xs):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n), Sl.Row.most(), Leaf(l), xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{})), +c => g => (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g))))))
    case Sl.Fields.load{} Nt.Exp.imm{+a}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.imm{a}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.load{} Nt.Exp.reg{+a}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.reg{a}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.load{} Nt.Exp.load{+a, +b}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.load{a, b}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.load{} Nt.Exp.field{+a, +b, +c}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.field{a, b, c}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.load{} Nt.Exp.byte{+a, +b}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.byte{a, b}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.load{} Nt.Exp.op{+a, +b, +c}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.op{a, b, c}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.load{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.if{a, b, c, i, j}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n), Sl.Row.most(), Leaf(l), xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{})), +c => g => (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g))))))
    case Sl.Fields.let{} Nt.Exp.imm{+a}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.imm{a}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.let{} Nt.Exp.reg{+a}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.reg{a}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.let{} Nt.Exp.load{+a, +b}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.load{a, b}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.let{} Nt.Exp.field{+a, +b, +c}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.field{a, b, c}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.let{} Nt.Exp.byte{+a, +b}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.byte{a, b}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.let{} Nt.Exp.op{+a, +b, +c}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.op{a, b, c}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))
    case Sl.Fields.let{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      gen.twice.at(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Leaf(n), c0 => Nt.Ins.let{Nt.Exp.if{a, b, c, i, j}, c0}, xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})), +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))

def arm(t: Sl.Tree, +s: Sl.Fields, +r: Nat, +k: N.Key(), e: Nt.Exp, +n: Nat, +env: Sl.Env, go: Go(), -xs: N.Keys(), h: Env.only(env, xs), he: E.Exp.only(e, xs), hf: E.Field.only(Nt.Special.of(k), xs), hg: @+v: Sl.Env -> @+m: Nat -> Env.only(v, xs) -> Gen.only(go(v, m), xs)) ->
  Gen.only(Sl.Arm.gen(s, t, r, k, e, n, env, go), xs):
  match t:
    case Sl.Tree.none{}:
      arm.none(s, r, k, e, n, env, go, xs, h, he, hf, hg)
    case Sl.Tree.node{}:
      arm.node(s, r, k, e, n, env, go, xs, h, he, hg)
    case Sl.Tree.leaf{}:
      arm.leaf(s, r, k, e, n, env, go, xs, h, he, hg)

def seen(t: Sl.Tree, +e: Nt.Exp, -xs: N.Keys(), h: Seen.only(t, xs), +he: E.Exp.only(e, xs)) -> E.Exp.only(Sl.Exp.seen(t, e), xs):
  match t:
    case Sl.Tree.none{}:
      he
    case Sl.Tree.leaf{}:
      (a, b) = h
      (Unit{}, (he, (Unit{}, ((Unit{}, (he, (Unit{}, (a, b)))), he))))
    case Sl.Tree.node{}:
      (a, b) = h
      (Unit{}, (he, (Unit{}, ((Unit{}, (he, (Unit{}, (a, b)))), he))))

def arm.ins(only: Bool, -k: N.Key(), -n: Nat, -e: Nt.Exp, -a: Nt.Ins, -b: Nt.Ins, -c: Nt.Ins, -xs: N.Keys(), +hk: N.In(xs, k), +he: E.Exp.only(e, xs), ha: E.Ins.only(a, xs), hb: E.Ins.only(b, xs), hc: E.Ins.only(c, xs)) -> E.Ins.only(Sl.Arm.ins(only, k, n, e, a, b, c), xs):
  match only:
    case True{}:
      (hk, (he, (Unit{}, (ha, hc))))
    case False{}:
      (hk, (he, (Unit{}, ((hk, (he, (Unit{}, (ha, hb)))), hc))))

def code(c: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +n: Nat, -xs: N.Keys(), +h: Env.only(env, xs), +hk: E.Exp.only(k, xs), g: Code.only(c, xs)) -> Gen.only(Sl.Code.gen(c, env, k, n), xs):
  match c:
    case Fl.Code.op{Fl.Op.whole{+x}, +d}:
      (a, b) = g
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{1n+n})
      gen.with(Sl.Code.gen(d, env2, k, 2n+n), 2n, i => Sl.Whole.ins(Sl.Atom.exp(env, x), n, i), xs, code(d, env2, k, 2n+n, xs, snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{}), hk, b), +i => j => op(Fl.Op.whole{x}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.tup{+q_o, +a_o, +b_o}, +d}:
      (a, b) = g
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.tup{q_o, a_o, b_o}), i => Sl.Op.ins(Fl.Op.tup{q_o, a_o, b_o}, env, n, i), xs, code(d, env2, k, 1n+n, xs, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => op(Fl.Op.tup{q_o, a_o, b_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.con{+a_o, +b_o}, +d}:
      (a, b) = g
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.con{a_o, b_o}), i => Sl.Op.ins(Fl.Op.con{a_o, b_o}, env, n, i), xs, code(d, env2, k, 1n+n, xs, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => op(Fl.Op.con{a_o, b_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.ctor{+k_o, +as_o}, +d}:
      (a, b) = g
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.ctor{k_o, as_o}), i => Sl.Op.ins(Fl.Op.ctor{k_o, as_o}, env, n, i), xs, code(d, env2, k, 1n+n, xs, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => op(Fl.Op.ctor{k_o, as_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.fun{+f_o, +as_o}, +d}:
      (a, b) = g
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.fun{f_o, as_o}), i => Sl.Op.ins(Fl.Op.fun{f_o, as_o}, env, n, i), xs, code(d, env2, k, 1n+n, xs, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => op(Fl.Op.fun{f_o, as_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.exp{+f_o, +as_o}, +d}:
      (a, b) = g
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.exp{f_o, as_o}), i => Sl.Op.ins(Fl.Op.exp{f_o, as_o}, env, n, i), xs, code(d, env2, k, 1n+n, xs, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => op(Fl.Op.exp{f_o, as_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.prim{+p_o, +a_o, +b_o}, +d}:
      (a, b) = g
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.prim{p_o, a_o, b_o}), i => Sl.Op.ins(Fl.Op.prim{p_o, a_o, b_o}, env, n, i), xs, code(d, env2, k, 1n+n, xs, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => op(Fl.Op.prim{p_o, a_o, b_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.pick{+r_o, +a_o, +b_o, +x_o, +y_o}, +d}:
      (a, b) = g
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}), i => Sl.Op.ins(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, i), xs, code(d, env2, k, 1n+n, xs, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => op(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, i, xs, h, a, j))
    case Fl.Code.push{+f, +as, +d}:
      (a, b) = g
      +m = Nat.add(2n, List.length(&2, Fl.Atom, as))
      gen.with(Sl.Code.gen(d, env, Nt.Exp.loc{n}, 1n+n), m, i => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{m, f}}, Con{k, Sl.Atom.exps(env, as)}}, i}, xs, code(d, env, Nt.Exp.loc{n}, 1n+n, xs, h, Unit{}, b),
        +i => j => (Unit{}, ((Unit{}, (hk, atoms(env, as, xs, h, a))), j)))
    case Fl.Code.open{+a, +d}:
      (a1, b) = g
      +e = Sl.Atom.exp(env, a)
      +he = atom(env, a, xs, h, a1)
      +env2 = Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env)
      gen.with(Sl.Code.gen(d, env2, k, 2n+n), 0n, i => Nt.Ins.call{Sl.Rt.head(), [e], Nt.Ins.call{Sl.Rt.tail(), [e], i}}, xs, code(d, env2, k, 2n+n, xs, with(Sl.Exp.locs(2n, n, Nil{}), env, xs, locs(2n, n, Nil{}, xs, Unit{}), h), hk, b),
        +i => j => ((he, Unit{}), ((he, Unit{}), j)))
    case Fl.Code.more{+a, +c1, +c2}:
      (a1, b) = g
      (b1, b2) = b
      gen.or(Sl.Code.gen(c1, env, k, n), Sl.Code.gen(c2, env, k, n), i => j => Nt.Ins.if{Nt.Test.nil{}, Sl.Atom.exp(env, a), Sl.Exp.any(), j, i}, xs, code(c1, env, k, n, xs, h, hk, b1), code(c2, env, k, n, xs, h, hk, b2),
        +i => +j => p => q => (Unit{}, (atom(env, a, xs, h, a1), (Unit{}, (q, p)))))
    case Fl.Code.split{+q, +a, +d}:
      (a1, b) = g
      +env2 = Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env)
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}), xs, code(d, env2, k, 1n+n, xs, with(Sl.Exp.loads(2n, n, 0n), env, xs, loads(2n, n, 0n, xs), h), hk, b),
        +i => j => pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}, xs, atom(env, a, xs, h, a1), (first(q, xs), (Unit{}, (Unit{}, (j, Unit{}))))))
    case Fl.Code.unpair{+a, +d}:
      (qs, g2) = g
      (q0, q1) = qs
      (a1, b) = g2
      +ls = {Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)} : List<&2, Nt.Exp>}
      +env2 = Sl.Env.with(ls, env)
      gen.with(Sl.Code.gen(d, env2, k, 2n+n), Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), i}), xs, code(d, env2, k, 2n+n, xs, with(ls, env, xs, (Unit{}, loads(2n, n, 0n, xs)), h), hk, b),
        +i => j => pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), i}, xs, atom(env, a, xs, h, a1), ((Unit{}, (Unit{}, (Unit{}, (q0, q1)))), j)))
    case Fl.Code.pair{+q, +a, +d}:
      (a1, b) = g
      +env2 = Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env)
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), 0n, i => Nt.Ins.let{Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}}, xs, code(d, env2, k, 1n+n, xs, with(Sl.Exp.loads(2n, n, 0n), env, xs, loads(2n, n, 0n, xs), h), hk, b),
        +i => j => (atom(env, a, xs, h, a1), (first(q, xs), (Unit{}, (Unit{}, (j, Unit{}))))))
    case Fl.Code.data{+a, +d}:
      (a1, b) = g
      gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(env, a), Sl.Exp.any(), i, Sl.Ins.stuck()}, xs, code(d, env, k, n, xs, h, hk, b), +i => j => (Unit{}, (atom(env, a, xs, h, a1), (Unit{}, (j, Unit{})))))
    case Fl.Code.rfl{+a, +d}:
      (a1, b) = g
      gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(env, a), Sl.Exp.any(), i, Sl.Ins.stuck()}, xs, code(d, env, k, n, xs, h, hk, b), +i => j => (Unit{}, (atom(env, a, xs, h, a1), (Unit{}, (j, Unit{})))))
    case Fl.Code.mat{+a, +l, +c1, +c2}:
      (a1, g2) = g
      (hl, b) = g2
      (b1, b2) = b
      +e = Sl.Atom.exp(env, a)
      +he = atom(env, a, xs, h, a1)
      gen.or(Sl.Code.gen(c1, env, k, n), Sl.Code.gen(c2, env, k, n), i => j => Nt.Ins.if{Nt.Test.lab{l}, e, Sl.Exp.any(), i, Nt.Ins.if{Nt.Test.is_lab{}, e, Sl.Exp.any(), j, Sl.Ins.stuck()}}, xs, code(c1, env, k, n, xs, h, hk, b1), code(c2, env, k, n, xs, h, hk, b2),
        +i => +j => p => q => (hl, (he, (Unit{}, (p, (Unit{}, (he, (Unit{}, (q, Unit{})))))))))
    case Fl.Code.norm{+a, +d}:
      (a1, b) = g
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Norm.room(), i => Sl.Ins.norm(Sl.Atom.exp(env, a), i), xs, code(d, env2, k, 1n+n, xs, snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => norm(Sl.Atom.exp(env, a), i, xs, atom(env, a, xs, h, a1), j))
    case Fl.Code.arm{+a, +l, +r, +c1, +c2, +c3}:
      (a1, g2) = g
      (hl, g3) = g2
      (hs, b) = g3
      (hf, ht) = hs
      (b1, b4) = b
      (b2, b3) = b4
      +e = Sl.Atom.exp(env, a)
      +he = atom(env, a, xs, h, a1)
      +e2 = Sl.Exp.seen(Sl.Tree.named(l), e)
      +only = Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(l)), c2, c3, a, l, r)
      gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(l)), Sl.Tree.of(l, r), r, l, e, n, env, v => m => Sl.Code.gen(c1, v, k, m)), Sl.Code.gen(c2, env, k, n), Sl.Code.gen(c3, env, k, n), i => j => m => Sl.Arm.ins(only, l, r, e2, i, j, m), xs,
        arm(Sl.Tree.of(l, r), Sl.Fields.of(Nt.Special.of(l)), r, l, e, n, env, v => m => Sl.Code.gen(c1, v, k, m), xs, h, he, hf, +v => +m => hv => code(c1, v, k, m, xs, hv, hk, b1)), code(c2, env, k, n, xs, h, hk, b2), code(c3, env, k, n, xs, h, hk, b3),
        +i => +j => +m => p => q => s => arm.ins(only, l, r, e2, i, j, m, xs, hl, seen(Sl.Tree.named(l), e, xs, ht, he), p, q, s))
    case Fl.Code.num{+t, +a, +c1, +c2}:
      K.ff(Gen.only(Sl.Code.gen(Fl.Code.num{t, a, c1, c2}, env, k, n), xs), g)
    case Fl.Code.test{+r, +a, +b, +c1, +c2}:
      K.ff(Gen.only(Sl.Code.gen(Fl.Code.test{r, a, b, c1, c2}, env, k, n), xs), g)
    case Fl.Code.len{+za, +zx, +zy}:
      K.ff(Gen.only(Sl.Code.gen(Fl.Code.len{za, zx, zy}, env, k, n), xs), g)
    case Fl.Code.at{+za, +zv, +zi, +zx, +zy}:
      K.ff(Gen.only(Sl.Code.gen(Fl.Code.at{za, zv, zi, zx, zy}, env, k, n), xs), g)
    case Fl.Code.put{+za, +zv, +zi, +zw, +zx, +zy}:
      K.ff(Gen.only(Sl.Code.gen(Fl.Code.put{za, zv, zi, zw, zx, zy}, env, k, n), xs), g)
    case Fl.Code.ret{+a}:
      give(Sl.Atom.exp(env, a), k, xs, atom(env, a, xs, h, g), hk)
    case Fl.Code.eval{+a}:
      eval(Sl.Atom.exp(env, a), k, xs, atom(env, a, xs, h, g), hk)
    case Fl.Code.app{+d, +f, +x}:
      (i, j) = g
      app(d, Sl.Atom.exp(env, f), Sl.Atom.exp(env, x), k, xs, atom(env, f, xs, h, i), atom(env, x, xs, h, j), hk)
    case Fl.Code.apply{_, +f, +p}:
      (i, j) = g
      (Unit{}, (atom(env, f, xs, h, i), (atom(env, p, xs, h, j), (hk, Unit{}))))
    case Fl.Code.min{+a, +b}:
      (i, j) = g
      ((atom(env, a, xs, h, i), (atom(env, b, xs, h, j), Unit{})), (Unit{}, (Unit{}, (Unit{}, (Unit{}, give(Nt.Exp.loc{n}, k, xs, Unit{}, hk))))))
    case Fl.Code.jump{_, +as}:
      (i, j) = g
      (i, append(Sl.Atom.exps(env, as), [k], xs, atoms(env, as, xs, h, j), (hk, Unit{})))
    case Fl.Code.stuck{}:
      Unit{}

# Functions
# ---------

def fun.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +xs: N.Keys(), h: E.Ins.only(c, xs)) -> O.Bodies.only([Em.Fun.put(Sl.Fun.of(m, f, n, c))], xs):
  match m:
    case 0n:
      E.fun(f, n, c, xs, h)
    case 1n+(+p):
      +ls = {[Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}] : List<&2, Nt.Exp>}
      E.fun.room(f, n, Nt.Reg.lim(), Nt.Reg.hp(), 1n+p, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, ls)}, c, xs, (Unit{}, locs(n, 0n, ls, xs, (Unit{}, (Unit{}, Unit{})))), h)

def gen.fun(g: Sl.Gen, +f: Nt.Fn, +n: Nat, +xs: N.Keys(), h: Gen.only(g, xs)) -> O.Bodies.only([Em.Fun.put(Sl.Gen.fun(g, f, n))], xs):
  match g:
    case Sl.Gen{+c, +m}:
      fun.of(m, f, n, c, xs, h)

def held(n: Nat, -x: Nt.Exp, +l: Nat, +i: Nat, -xs: N.Keys(), h: E.Exp.only(x, xs)) -> E.Exps.only(Sl.Held.env(n, x, l, i), xs):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (h, loads(p, l, i, xs))

def block(+f: Nt.Fn, w: Fl.Way, +n: Nat, +c: Fl.Code, +xs: N.Keys(), h: Code.only(c, xs)) -> O.Bodies.only([Em.Fun.put(Sl.Block.fun(Fl.Block{f, w, n, c}))], xs):
  match w:
    case Fl.Way.run{}:
      +es = Sl.Exp.locs(n, 0n, Nil{})
      gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n), f, 1n+n, xs, code(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n, xs, env.of(es, xs, locs(n, 0n, Nil{}, xs, Unit{})), Unit{}, h))
    case Fl.Way.fun{+d}:
      +es = Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)
      +m = Sl.Fun.words(d)
      gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m), f, m, xs, code(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m, xs, env.of(es, xs, held(n, Nt.Exp.loc{1n}, 0n, 1n, xs, Unit{})), Unit{}, h))
    case Fl.Way.exp{}:
      +es = Sl.Exp.loads(n, 0n, 1n)
      gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n), f, 2n, xs, code(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n, xs, env.of(es, xs, loads(n, 0n, 1n, xs)), Unit{}, h))
    case Fl.Way.frame{}:
      +es = Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)
      +k = {Nt.Exp.load{Nt.Exp.loc{1n}, 1n} : Nt.Exp}
      gen.fun(Sl.Code.gen(c, Sl.Env.of(es), k, 2n), f, 2n, xs, code(c, Sl.Env.of(es), k, 2n, xs, env.of(es, xs, held(n, Nt.Exp.loc{0n}, 1n, 2n, xs, Unit{})), Unit{}, h))

def bodies.con(b: Em.Body, -rest: List<&2, Em.Body>, -xs: N.Keys(), h: O.Bodies.only([b], xs), g: O.Bodies.only(rest, xs)) -> O.Bodies.only(Con{b, rest}, xs):
  match b:
    case Em.Body{_, _, _}:
      (i, _) = h
      (i, g)

# FACT: the functions of blocks name only labels of xs when the blocks do
def funs(bs: List<&2, Fl.Block>, +xs: N.Keys(), h: Blocks.only(bs, xs)) -> O.Bodies.only(Oj.Funs.put(Sl.Blocks.each(bs)), xs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (i, j) = h
      bodies.con(Em.Fun.put(Sl.Block.fun(Fl.Block{f, w, n, c})), Oj.Funs.put(Sl.Blocks.each(rest)), xs, block(f, w, n, c, xs, i), funs(rest, xs, j))

# FACT: there is one function for each block
def funs.count(bs: List<&2, Fl.Block>) -> {List.length(&2, Nt.Fun, Sl.Blocks.each(bs)) == List.length(&2, Fl.Block, bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Fun, Sl.Blocks.each(rest)), List.length(&2, Fl.Block, rest), funs.count(rest))
