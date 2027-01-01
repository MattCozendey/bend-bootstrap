# The functions that the code of a program names
# =============================================
#
# refs: each function that a code jumps to is one of the runtime, or has a block in bs. LEMMA sel: so it is for the code that selection makes of blocks whose jumps are in bs. With it a program stays valid when functions go that no block names
# (./lanes_old.bend).

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/lanes.bend as Rl

def T(+b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Low() -> List<&2, Nt.Fun>:
  Rl.Runtime.funs(Tune.layout())

def is_low(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.rt{_}:
      True{}
    case Nt.Fn.def{_, _, _}:
      False{}

def Ref(+bs: Bls(), +f: Nt.Fn) -> Bool:
  Bool.or(is_low(f), Maybe.is_some(&2, Fl.Block, Fl.Block.find(bs, f)))

def refs(+bs: Bls(), c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.let{_, c}:
      refs(bs, c)
    case Nt.Ins.if{_, _, _, h, m}:
      Bool.and(refs(bs, h), refs(bs, m))
    case Nt.Ins.cell{_, _, c}:
      refs(bs, c)
    case Nt.Ins.call{_, _, c}:
      refs(bs, c)
    case Nt.Ins.fix{_, _, _, _, _, _, c}:
      refs(bs, c)
    case Nt.Ins.store{_, _, _, c}:
      refs(bs, c)
    case Nt.Ins.set{_, _, c}:
      refs(bs, c)
    case Nt.Ins.put{_, _, _, c}:
      refs(bs, c)
    case Nt.Ins.grow{_, c}:
      refs(bs, c)
    case Nt.Ins.flat_get{_, c}:
      refs(bs, c)
    case Nt.Ins.flat_set{_, _, c}:
      refs(bs, c)
    case Nt.Ins.flat_grow{_, c}:
      refs(bs, c)
    case Nt.Ins.jump{+f, _}:
      Ref(bs, f)
    case Nt.Ins.goto{_, es}:
      Nt.Fun.any_takes(Low(), List.length(&2, Nt.Exp, es))
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

def A(+bs: Bls(), +c: Nt.Ins) -> Data:
  {refs(bs, c) == True{} : Bool}

def Each(+bs: Bls(), fs: List<&2, Nt.Fun>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{_, _, c}, rest}:
      Bool.and(refs(bs, c), Each(bs, rest))

def All(+bs: Bls(), +fs: List<&2, Nt.Fun>) -> Data:
  {Each(bs, fs) == True{} : Bool}

def app(+bs: Bls(), fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +h: All(bs, fs), +k: All(bs, gs)) -> All(bs, List.append(&2, Nt.Fun, fs, gs)):
  match fs:
    case Nil{}:
      k
    case Con{Nt.Fun{_, _, +c}, +rest}:
      K.and.i(refs(bs, c), Each(bs, List.append(&2, Nt.Fun, rest, gs)), K.and.l(refs(bs, c), Each(bs, rest), h), app(bs, rest, gs, K.and.r(refs(bs, c), Each(bs, rest), h), k))

def takes.some(m: Maybe<&2, Fl.Block>, +n: Nat, h: T(Fs.Block.takes(m, n))) -> T(Maybe.is_some(&2, Fl.Block, m)):
  match m:
    case Some{+x}:
      {==}
    case None{}:
      h

def jump.known(+bs: Bls(), +f: Nt.Fn, +n: Nat, h: T(Fs.Block.takes(Fl.Block.find(bs, f), n))) -> T(Ref(bs, f)):
  %Equal.sym(Bool, Maybe.is_some(&2, Fl.Block, Fl.Block.find(bs, f)), True{}, takes.some(Fl.Block.find(bs, f), n, h)) : T(Bool.or(is_low(f), _))
  K.or.t(is_low(f))

# What selection makes
# --------------------

def G(+bs9: Bls(), +g: Sl.Gen) -> Data:
  Sigma<&2, &2, Nt.Ins, c => Sigma<&2, &2, Nat, m => K.P2({g == Sl.Gen{c, m} : Sl.Gen}, A(bs9, c))>>

def give(+bs9: Bls(), +c: Nt.Ins, +m: Nat, +a: A(bs9, c)) -> G(bs9, Sl.Gen{c, m}):
  (c, (m, ({==}, a)))

def and.two(+bs9: Bls(), +h: Nt.Ins, +m: Nt.Ins, a: A(bs9, h), b: A(bs9, m)) -> {Bool.and(refs(bs9, h), refs(bs9, m)) == True{} : Bool}:
  K.and.i(refs(bs9, h), refs(bs9, m), a, b)

def gen.with(+bs9: Bls(), -g: Sl.Gen, +m: Nat, f: Nt.Ins -> Nt.Ins, k: @+c: Nt.Ins -> A(bs9, c) -> A(bs9, f(c)), h: G(bs9, g)) -> G(bs9, Sl.Gen.with(g, m, f)):
  (+c, h1) = h
  (+m0, h2) = h1
  (e, a) = h2
  %Equal.sym(Sl.Gen, g, Sl.Gen{c, m0}, e) : G(bs9, Sl.Gen.with(_, m, f))
  (f(c), (Nat.add(m, m0), ({==}, k(c)(a))))

def gen.or(+bs9: Bls(), -g: Sl.Gen, -h: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins, k: @+c: Nt.Ins -> @+d: Nt.Ins -> A(bs9, c) -> A(bs9, d) -> A(bs9, f(c)(d)), a: G(bs9, g), b: G(bs9, h)) -> G(bs9, Sl.Gen.or(g, h, f)):
  (+c, a1) = a
  (+m, a2) = a1
  (e, pa) = a2
  (+d, b1) = b
  (+n, b2) = b1
  (e2, pb) = b2
  %Equal.sym(Sl.Gen, g, Sl.Gen{c, m}, e) : G(bs9, Sl.Gen.or(_, h, f))
  %Equal.sym(Sl.Gen, h, Sl.Gen{d, n}, e2) : G(bs9, Sl.Gen.or(Sl.Gen{c, m}, _, f))
  (f(c)(d), (Nat.max(m, n), ({==}, k(c)(d)(pa)(pb))))

def gen.or3(+bs9: Bls(), -g: Sl.Gen, -h: Sl.Gen, -i: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, k: @+c: Nt.Ins -> @+d: Nt.Ins -> @+e: Nt.Ins -> A(bs9, c) -> A(bs9, d) -> A(bs9, e) -> A(bs9, f(c)(d)(e)), a: G(bs9, g), b: G(bs9, h), z: G(bs9, i)) -> G(bs9, Sl.Gen.or3(g, h, i, f)):
  (+c, a1) = a
  (+m, a2) = a1
  (e, pa) = a2
  (+d, b1) = b
  (+n, b2) = b1
  (e2, pb) = b2
  (+y, z1) = z
  (+o, z2) = z1
  (e3, pz) = z2
  %Equal.sym(Sl.Gen, g, Sl.Gen{c, m}, e) : G(bs9, Sl.Gen.or3(_, h, i, f))
  %Equal.sym(Sl.Gen, h, Sl.Gen{d, n}, e2) : G(bs9, Sl.Gen.or3(Sl.Gen{c, m}, _, i, f))
  %Equal.sym(Sl.Gen, i, Sl.Gen{y, o}, e3) : G(bs9, Sl.Gen.or3(Sl.Gen{c, m}, Sl.Gen{d, n}, _, f))
  (f(c)(d)(y), (Nat.max(m, Nat.max(n, o)), ({==}, k(c)(d)(y)(pa)(pb)(pz))))

def stuck(+bs9: Bls()) -> A(bs9, Sl.Ins.stuck()):
  {==}

def ins.app(+bs9: Bls(), d: Bool, f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp) -> A(bs9, Sl.Ins.app(d, f, x, k)):
  match d f:
    case True{} Nt.Exp.loc{_}:
      {==}
    case True{} Nt.Exp.reg{_}:
      {==}
    case True{} Nt.Exp.load{_, _}:
      {==}
    case True{} Nt.Exp.field{_, _, _}:
      {==}
    case True{} Nt.Exp.byte{_, _}:
      {==}
    case True{} Nt.Exp.op{_, _, _}:
      {==}
    case True{} Nt.Exp.if{_, _, _, _, _}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.ctor{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.odd{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.lab{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.opq{}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.nil{}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.nat{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.word{_, _}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.u32{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.fun{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.exp{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.none{}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.fwd{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.adr{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.num{_}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      {==}
    case True{} Nt.Exp.imm{Nt.Wd.raw{_}}:
      {==}
    case False{} Nt.Exp.loc{_}:
      {==}
    case False{} Nt.Exp.reg{_}:
      {==}
    case False{} Nt.Exp.load{_, _}:
      {==}
    case False{} Nt.Exp.field{_, _, _}:
      {==}
    case False{} Nt.Exp.byte{_, _}:
      {==}
    case False{} Nt.Exp.op{_, _, _}:
      {==}
    case False{} Nt.Exp.if{_, _, _, _, _}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.ctor{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.odd{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.lab{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.opq{}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.nil{}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.nat{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.word{_, _}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.u32{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.fun{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.exp{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.none{}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.fwd{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.adr{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.num{_}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      {==}
    case False{} Nt.Exp.imm{Nt.Wd.raw{_}}:
      {==}

def fields(+bs9: Bls(), n: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +i: Nat, +c: Nt.Ins, +h: A(bs9, c)) -> A(bs9, Sl.Ins.fields(n, k, e, i, c)):
  match n:
    case 0n:
      h
    case 1n+p:
      fields(bs9, p, k, e, 1n+i, c, h)

def hold(+bs9: Bls(), es: List<&2, Nt.Exp>, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins, +h: A(bs9, c)) -> A(bs9, Sl.Hold.cell(es, w, t, f, c)):
  match es:
    case Nil{}:
      h
    case Con{_, _}:
      h

def special(+bs9: Bls(), s: Nt.Special, +k: List<&2, Word(8n)>, es: List<&2, Nt.Exp>, +c: Nt.Ins, +h: A(bs9, c)) -> A(bs9, Sl.Ctor.special(s, k, es, c)):
  match s es:
    case Nt.Special.zero{} Nil{}:
      h
    case Nt.Special.zero{} Con{_, Nil{}}:
      h
    case Nt.Special.zero{} Con{_, Con{_, Nil{}}}:
      h
    case Nt.Special.zero{} Con{_, Con{_, Con{_, _}}}:
      h
    case Nt.Special.succ{} Nil{}:
      h
    case Nt.Special.succ{} Con{_, Nil{}}:
      h
    case Nt.Special.succ{} Con{_, Con{_, Nil{}}}:
      h
    case Nt.Special.succ{} Con{_, Con{_, Con{_, _}}}:
      h
    case Nt.Special.wnil{} Nil{}:
      h
    case Nt.Special.wnil{} Con{_, Nil{}}:
      h
    case Nt.Special.wnil{} Con{_, Con{_, Nil{}}}:
      h
    case Nt.Special.wnil{} Con{_, Con{_, Con{_, _}}}:
      h
    case Nt.Special.wcon{} Nil{}:
      h
    case Nt.Special.wcon{} Con{_, Nil{}}:
      h
    case Nt.Special.wcon{} Con{_, Con{_, Nil{}}}:
      h
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      h
    case Nt.Special.u32{} Nil{}:
      h
    case Nt.Special.u32{} Con{_, Nil{}}:
      h
    case Nt.Special.u32{} Con{_, Con{_, Nil{}}}:
      h
    case Nt.Special.u32{} Con{_, Con{_, Con{_, _}}}:
      h
    case Nt.Special.none{} Nil{}:
      h
    case Nt.Special.none{} Con{_, Nil{}}:
      h
    case Nt.Special.none{} Con{_, Con{_, Nil{}}}:
      h
    case Nt.Special.none{} Con{_, Con{_, Con{_, _}}}:
      h

def ctor(+bs9: Bls(), t: Sl.Tree, +k: List<&2, Word(8n)>, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +h: A(bs9, c)) -> A(bs9, Sl.Ctor.ins(t, k, es, c)):
  match t:
    case Sl.Tree.node{}:
      h
    case Sl.Tree.leaf{}:
      special(bs9, Nt.Special.of(k), k, es, c, h)
    case Sl.Tree.none{}:
      special(bs9, Nt.Special.of(k), k, es, c, h)

def prim(+bs9: Bls(), b: Bool, +l: Nat, +c: Nt.Ins, +h: A(bs9, c)) -> A(bs9, Sl.Prim.ins(b, l, c)):
  match b:
    case True{}:
      h
    case False{}:
      h

def op(+bs9: Bls(), o: Fl.Op, +env: Sl.Env, +l: Nat, +c: Nt.Ins, +h: A(bs9, c)) -> A(bs9, Sl.Op.ins(o, env, l, c)):
  match o:
    case Fl.Op.tup{_, _, _}:
      h
    case Fl.Op.con{_, _}:
      h
    case Fl.Op.ctor{+k, +as}:
      ctor(bs9, Sl.Tree.of(k, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as))), k, Sl.Atom.exps(env, as), c, h)
    case Fl.Op.fun{+f, +as}:
      hold(bs9, Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, h)
    case Fl.Op.exp{+f, +as}:
      hold(bs9, Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, h)
    case Fl.Op.prim{+p, _, _}:
      prim(bs9, Sl.Prim.grows(p), l, c, h)
    case Fl.Op.pick{_, _, _, _, _}:
      h
    case Fl.Op.whole{_}:
      h

def arm.ins(+bs9: Bls(), b: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Nt.Exp, +h: Nt.Ins, +o: Nt.Ins, +m: Nt.Ins, +a: A(bs9, h), +c: A(bs9, o), +d: A(bs9, m)) -> A(bs9, Sl.Arm.ins(b, k, n, e, h, o, m)):
  match b:
    case True{}:
      and.two(bs9, h, m, a, d)
    case False{}:
      K.and.i(Bool.and(refs(bs9, h), refs(bs9, o)), refs(bs9, m), and.two(bs9, h, o, a, c), d)

def look(+bs9: Bls(), x: Fl.Atom, +env: Sl.Env, +a: Fl.Atom, +i: Fl.Atom, +c: Nt.Ins, +h: A(bs9, c)) -> A(bs9, Sl.Look.call(x, env, a, i, c)):
  match x:
    case Fl.Atom.loc{_}:
      h
    case Fl.Atom.imm{Fl.Val.lab{_}}:
      h
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      h
    case Fl.Atom.imm{Fl.Val.opq{}}:
      h
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      h
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      h
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      h
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      h
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      h
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      h
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      h
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      h
    case Fl.Atom.imm{Fl.Val.nil{}}:
      h
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      h

def write(+bs9: Bls(), x: Fl.Atom, +env: Sl.Env, +a: Fl.Atom, +i: Fl.Atom, +v: Fl.Atom, +c: Nt.Ins, +h: A(bs9, c)) -> A(bs9, Sl.Write.call(x, env, a, i, v, c)):
  match x:
    case Fl.Atom.loc{_}:
      h
    case Fl.Atom.imm{Fl.Val.lab{_}}:
      h
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      h
    case Fl.Atom.imm{Fl.Val.opq{}}:
      h
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      h
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      h
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      h
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      h
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      h
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      h
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      h
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      h
    case Fl.Atom.imm{Fl.Val.nil{}}:
      h
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      h

def bind(+bs9: Bls(), e: Nt.Exp, +n: Nat, -go: Nat -> Nat -> Sl.Gen, h: @+l: Nat -> @+m: Nat -> G(bs9, go(l)(m))) -> G(bs9, Sl.Exp.bind(e, n, go)):
  match e:
    case Nt.Exp.loc{+l}:
      h(l)(n)
    case Nt.Exp.imm{+x1}:
      gen.with(bs9, go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.imm{x1}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.reg{+x1}:
      gen.with(bs9, go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.reg{x1}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.load{+x1, +x2}:
      gen.with(bs9, go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x1, x2}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.field{+x1, +x2, +x3}:
      gen.with(bs9, go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.field{x1, x2, x3}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.byte{+x1, +x2}:
      gen.with(bs9, go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.byte{x1, x2}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.op{+x1, +x2, +x3}:
      gen.with(bs9, go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.op{x1, x2, x3}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.if{+x1, +x2, +x3, +x4, +x5}:
      gen.with(bs9, go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.if{x1, x2, x3, x4, x5}, c}, +c => a => a, h(n)(1n+n))

def local(+bs9: Bls(), e: Nt.Exp, +i: Nat, +env: Sl.Env, +n: Nat, -go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, h: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+m: Nat -> G(bs9, go(e2)(env2)(m))) -> G(bs9, Sl.Exp.local(e, i, env, n, go)):
  match e:
    case Nt.Exp.loc{+x1}:
      h(Nt.Exp.loc{x1})(env)(n)
    case Nt.Exp.imm{+x1}:
      h(Nt.Exp.imm{x1})(env)(n)
    case Nt.Exp.reg{+x1}:
      h(Nt.Exp.reg{x1})(env)(n)
    case Nt.Exp.load{+x1, +x2}:
      gen.with(bs9, go(Nt.Exp.loc{n})(Sl.Env.set(env, i, Nt.Exp.loc{n}))(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x1, x2}, c}, +c => a => a, h(Nt.Exp.loc{n})(Sl.Env.set(env, i, Nt.Exp.loc{n}))(1n+n))
    case Nt.Exp.field{+x1, +x2, +x3}:
      h(Nt.Exp.field{x1, x2, x3})(env)(n)
    case Nt.Exp.byte{+x1, +x2}:
      h(Nt.Exp.byte{x1, x2})(env)(n)
    case Nt.Exp.op{+x1, +x2, +x3}:
      h(Nt.Exp.op{x1, x2, x3})(env)(n)
    case Nt.Exp.if{+x1, +x2, +x3, +x4, +x5}:
      h(Nt.Exp.if{x1, x2, x3, x4, x5})(env)(n)

def atom(+bs9: Bls(), a: Fl.Atom, +env: Sl.Env, +n: Nat, -go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, h: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+m: Nat -> G(bs9, go(e2)(env2)(m))) -> G(bs9, Sl.Atom.local(a, env, n, go)):
  match a:
    case Fl.Atom.loc{+i}:
      local(bs9, Sl.Env.at(env, i), i, env, n, go, h)
    case Fl.Atom.imm{+v}:
      h(Nt.Exp.imm{Sl.Wd.of(v)})(env)(n)

def arm(+bs9: Bls(), s: Sl.Fields, t: Sl.Tree, +r: Nat, +k: List<&2, Word(8n)>, e: Nt.Exp, +n: Nat, +env: Sl.Env, -go: Sl.Env -> Nat -> Sl.Gen, h: @+env2: Sl.Env -> @+m: Nat -> G(bs9, go(env2)(m))) -> G(bs9, Sl.Arm.gen(s, t, r, k, e, n, env, go)):
  match s t e:
    case Sl.Fields.load{} Sl.Tree.node{} +e0:
      bind(bs9, e0, n, +l => +n2 => Sl.Gen.with(go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2), 0n, c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}),
        +l => +n2 => gen.with(bs9, go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2), 0n, c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}, +c => a => a, h(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2)))
    case Sl.Fields.load{} Sl.Tree.leaf{} +e0:
      bind(bs9, e0, n, +l => +n2 => Sl.Gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}),
        +l => +n2 => gen.with(bs9, go(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}, +c => a => a, h(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2)))
    case Sl.Fields.let{} Sl.Tree.node{} +e0:
      bind(bs9, e0, n, +l => +n2 => Sl.Gen.with(go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2), 0n, c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}),
        +l => +n2 => gen.with(bs9, go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2), 0n, c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}, +c => a => a, h(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2)))
    case Sl.Fields.let{} Sl.Tree.leaf{} +e0:
      bind(bs9, e0, n, +l => +n2 => Sl.Gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}),
        +l => +n2 => gen.with(bs9, go(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}, +c => a => a, h(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.loc{+x1}:
      h(Sl.Env.with(Sl.Exp.loads(r, x1, 0n), env))(n)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.imm{+x1}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.imm{x1}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.imm{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.reg{+x1}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.reg{x1}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.reg{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.load{+x1, +x2}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.load{x1, x2}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.load{x1, x2}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.field{+x1, +x2, +x3}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.field{x1, x2, x3}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.field{x1, x2, x3}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.byte{+x1, +x2}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.byte{x1, x2}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.byte{x1, x2}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.op{+x1, +x2, +x3}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.op{x1, x2, x3}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.op{x1, x2, x3}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.if{+x1, +x2, +x3, +x4, +x5}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.if{x1, x2, x3, x4, x5}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.if{x1, x2, x3, x4, x5}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.loc{+x1}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.loc{x1}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.loc{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.imm{+x1}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.imm{x1}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.imm{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.reg{+x1}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.reg{x1}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.reg{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.load{+x1, +x2}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.load{x1, x2}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.load{x1, x2}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.field{+x1, +x2, +x3}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.field{x1, x2, x3}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.field{x1, x2, x3}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.byte{+x1, +x2}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.byte{x1, x2}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.byte{x1, x2}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.op{+x1, +x2, +x3}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.op{x1, x2, x3}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.op{x1, x2, x3}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.if{+x1, +x2, +x3, +x4, +x5}:
      gen.with(bs9, go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.if{x1, x2, x3, x4, x5}, 0n, c), +c => +a => fields(bs9, r, k, Nt.Exp.if{x1, x2, x3, x4, x5}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))

def gen(+bs9: Bls(), c: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +n: Nat, +j9: T(Fs.Code.jumps(c, bs9))) -> G(bs9, Sl.Code.gen(c, env, k, n)):
  match c:
    case Fl.Code.op{Fl.Op.tup{+x1, +x2, +x3}, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.tup{x1, x2, x3}), d => Sl.Op.ins(Fl.Op.tup{x1, x2, x3}, env, n, d), +d => +a => op(bs9, Fl.Op.tup{x1, x2, x3}, env, n, d, a), gen(bs9, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, j9))
    case Fl.Code.op{Fl.Op.con{+x1, +x2}, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.con{x1, x2}), d => Sl.Op.ins(Fl.Op.con{x1, x2}, env, n, d), +d => +a => op(bs9, Fl.Op.con{x1, x2}, env, n, d, a), gen(bs9, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, j9))
    case Fl.Code.op{Fl.Op.ctor{+x1, +x2}, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.ctor{x1, x2}), d => Sl.Op.ins(Fl.Op.ctor{x1, x2}, env, n, d), +d => +a => op(bs9, Fl.Op.ctor{x1, x2}, env, n, d, a), gen(bs9, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, j9))
    case Fl.Code.op{Fl.Op.fun{+x1, +x2}, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.fun{x1, x2}), d => Sl.Op.ins(Fl.Op.fun{x1, x2}, env, n, d), +d => +a => op(bs9, Fl.Op.fun{x1, x2}, env, n, d, a), gen(bs9, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, j9))
    case Fl.Code.op{Fl.Op.exp{+x1, +x2}, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.exp{x1, x2}), d => Sl.Op.ins(Fl.Op.exp{x1, x2}, env, n, d), +d => +a => op(bs9, Fl.Op.exp{x1, x2}, env, n, d, a), gen(bs9, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, j9))
    case Fl.Code.op{Fl.Op.prim{+x1, +x2, +x3}, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.prim{x1, x2, x3}), d => Sl.Op.ins(Fl.Op.prim{x1, x2, x3}, env, n, d), +d => +a => op(bs9, Fl.Op.prim{x1, x2, x3}, env, n, d, a), gen(bs9, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, j9))
    case Fl.Code.op{Fl.Op.pick{+x1, +x2, +x3, +x4, +x5}, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.pick{x1, x2, x3, x4, x5}), d => Sl.Op.ins(Fl.Op.pick{x1, x2, x3, x4, x5}, env, n, d), +d => +a => op(bs9, Fl.Op.pick{x1, x2, x3, x4, x5}, env, n, d, a), gen(bs9, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, j9))
    case Fl.Code.op{Fl.Op.whole{+x}, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n), 2n, d => Sl.Whole.ins(Sl.Atom.exp(env, x), n, d), +d => a => a, gen(bs9, c2, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n, j9))
    case Fl.Code.push{+f, +as, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, env, Nt.Exp.loc{n}, 1n+n), Nat.add(2n, List.length(&2, Fl.Atom, as)), d => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, d}, +d => a => a, gen(bs9, c2, env, Nt.Exp.loc{n}, 1n+n, j9))
    case Fl.Code.open{+a, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), k, 2n+n), 0n, d => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, a)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, a)], d}}, +d => a => a, gen(bs9, c2, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), k, 2n+n, j9))
    case Fl.Code.split{+d, +a, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), Fl.Split.room(), c3 => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(d), Nt.Exp.loc{n}, Sl.Exp.any(), c3, Sl.Ins.stuck()}), +c => a => K.and.i(refs(bs9, c), True{}, a, {==}), gen(bs9, c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n, j9))
    case Fl.Code.pair{+d, +a, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), 0n, c3 => Nt.Ins.let{Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(d), Nt.Exp.loc{n}, Sl.Exp.any(), c3, Sl.Ins.stuck()}}, +c => a => K.and.i(refs(bs9, c), True{}, a, {==}), gen(bs9, c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n, j9))
    case Fl.Code.unpair{+a, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), k, 2n+n), Fl.Split.room(), c3 => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), c3}), +d => a => a, gen(bs9, c2, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), k, 2n+n, j9))
    case Fl.Code.data{+a, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(env, a), Sl.Exp.any(), d, Sl.Ins.stuck()}, +c => a => K.and.i(refs(bs9, c), True{}, a, {==}), gen(bs9, c2, env, k, n, j9))
    case Fl.Code.rfl{+a, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(env, a), Sl.Exp.any(), d, Sl.Ins.stuck()}, +c => a => K.and.i(refs(bs9, c), True{}, a, {==}), gen(bs9, c2, env, k, n, j9))
    case Fl.Code.norm{+a, +c2}:
      gen.with(bs9, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Norm.room(), d => Sl.Ins.norm(Sl.Atom.exp(env, a), d), +d => a => a, gen(bs9, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, j9))
    case Fl.Code.more{+a, +h, +m}:
      gen.or(bs9, Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, Sl.Atom.exp(env, a), Sl.Exp.any(), cm, ch}, +ch => +cm => a => b => and.two(bs9, cm, ch, b, a), gen(bs9, h, env, k, n, K.and.l(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)), gen(bs9, m, env, k, n, K.and.r(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)))
    case Fl.Code.mat{+a, +j, +h, +m}:
      gen.or(bs9, Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.lab{j}, Sl.Atom.exp(env, a), Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, Sl.Atom.exp(env, a), Sl.Exp.any(), cm, Sl.Ins.stuck()}}, +ch => +cm => a => b => K.and.i(refs(bs9, ch), Bool.and(refs(bs9, cm), True{}), a, K.and.i(refs(bs9, cm), True{}, b, {==})), gen(bs9, h, env, k, n, K.and.l(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)), gen(bs9, m, env, k, n, K.and.r(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)))
    case Fl.Code.test{+r, +a, +b, +h, +m}:
      gen.or(bs9, Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ch, cm}, +ch => +cm => a => b => and.two(bs9, ch, cm, a, b), gen(bs9, h, env, k, n, K.and.l(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)), gen(bs9, m, env, k, n, K.and.r(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)))
    case Fl.Code.len{+a, +h, +m}:
      gen.or(bs9, Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Size.ins(Sl.Atom.exp(env, a), Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), +ch => +cm => a => b => and.two(bs9, cm, ch, b, a), gen(bs9, h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, K.and.l(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)), gen(bs9, m, env, k, 1n+n, K.and.r(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)))
    case Fl.Code.at{+a, +x, +i, +h, +m}:
      gen.with(bs9, Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Sl.Row.most(), d => d, +d => a2 => a2, gen.or(bs9, Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), +ch => +cm => a1 => b => look(bs9, x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}, and.two(bs9, cm, ch, b, a1)), gen(bs9, h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, K.and.l(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)), gen(bs9, m, env, k, 1n+n, K.and.r(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9))))
    case Fl.Code.put{+a, +x, +i, +v, +h, +m}:
      gen.with(bs9, Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Fl.Put.room(), d => d, +d => a2 => a2, gen.or(bs9, Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), +ch => +cm => a1 => b => write(bs9, x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}, and.two(bs9, cm, ch, b, a1)), gen(bs9, h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, K.and.l(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)), gen(bs9, m, env, k, 1n+n, K.and.r(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9))))
    case Fl.Code.num{+t, +a, +h, +m}:
      atom(bs9, a, env, n, +e => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(h, env2, k, n2), Sl.Code.gen(m, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), ch, cm}),
        +e => +env2 => +n2 => gen.or(bs9, Sl.Code.gen(h, env2, k, n2), Sl.Code.gen(m, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), ch, cm}, +ch => +cm => a => b => and.two(bs9, ch, cm, a, b), gen(bs9, h, env2, k, n2, K.and.l(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9)), gen(bs9, m, env2, k, n2, K.and.r(Fs.Code.jumps(h, bs9), Fs.Code.jumps(m, bs9), j9))))
    case Fl.Code.arm{+a, +j, +r, +h, +o, +m}:
      gen.or3(bs9, Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, a), n, env, env2 => n2 => Sl.Code.gen(h, env2, k, n2)), Sl.Code.gen(o, env, k, n), Sl.Code.gen(m, env, k, n), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), ch, co, cm), +ch => +co => +cm => +x => +y => +z => arm.ins(bs9, Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), ch, co, cm, x, y, z),
        arm(bs9, Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, a), n, env, env2 => n2 => Sl.Code.gen(h, env2, k, n2), +env2 => +n2 => gen(bs9, h, env2, k, n2, K.and.l(Fs.Code.jumps(h, bs9), Fs.Code.jumps(o, bs9), K.and.l(Fs.Code.jumps(h, bs9) && Fs.Code.jumps(o, bs9), Fs.Code.jumps(m, bs9), j9)))), gen(bs9, o, env, k, n, K.and.r(Fs.Code.jumps(h, bs9), Fs.Code.jumps(o, bs9), K.and.l(Fs.Code.jumps(h, bs9) && Fs.Code.jumps(o, bs9), Fs.Code.jumps(m, bs9), j9))), gen(bs9, m, env, k, n, K.and.r(Fs.Code.jumps(h, bs9) && Fs.Code.jumps(o, bs9), Fs.Code.jumps(m, bs9), j9)))
    case Fl.Code.ret{+a}:
      give(bs9, Sl.Ins.give(Sl.Atom.exp(env, a), k), 0n, {==})
    case Fl.Code.eval{+a}:
      give(bs9, Sl.Ins.eval(Sl.Atom.exp(env, a), k), 0n, {==})
    case Fl.Code.app{+d, +f, +x}:
      give(bs9, Sl.Ins.app(d, Sl.Atom.exp(env, f), Sl.Atom.exp(env, x), k), 0n, ins.app(bs9, d, Sl.Atom.exp(env, f), Sl.Atom.exp(env, x), k))
    case Fl.Code.apply{+t, +f, +p}:
      give(bs9, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(t)}, [Sl.Atom.exp(env, f), Sl.Atom.exp(env, p), k]}, 0n, {==})
    case Fl.Code.jump{+f, +as}:
      give(bs9, Nt.Ins.jump{f, Sl.Atom.exps.then(env, as, [k])}, 0n, jump.known(bs9, f, List.length(&2, Fl.Atom, as), j9))
    case Fl.Code.min{+a, +b}:
      give(bs9, Nt.Ins.call{Sl.Rt.min(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{n}, k)}}, 0n, {==})
    case Fl.Code.stuck{}:
      give(bs9, Sl.Ins.stuck(), 0n, {==})

# The functions
# -------------

def F(+bs9: Bls(), f: Nt.Fun) -> Data:
  match f:
    case Nt.Fun{_, _, c}:
      A(bs9, c)

def fun.of(+bs9: Bls(), m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: A(bs9, c)) -> F(bs9, Sl.Fun.of(m, f, n, c)):
  match m:
    case 0n:
      h
    case 1n+_:
      h

def gen.fun(+bs9: Bls(), -g: Sl.Gen, +f: Nt.Fn, +n: Nat, h: G(bs9, g)) -> F(bs9, Sl.Gen.fun(g, f, n)):
  (+c, h1) = h
  (+m, h2) = h1
  (e, a) = h2
  %Equal.sym(Sl.Gen, g, Sl.Gen{c, m}, e) : F(bs9, Sl.Gen.fun(_, f, n))
  fun.of(bs9, m, f, n, c, a)

def block(+bs9: Bls(), b: Fl.Block, +j9: T(Fs.Block.jumps(b, bs9))) -> F(bs9, Sl.Block.fun(b)):
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.fun(bs9, Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n, gen(bs9, c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n, j9))
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      gen.fun(bs9, Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d), gen(bs9, c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), j9))
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      gen.fun(bs9, Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n, gen(bs9, c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n, j9))
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      gen.fun(bs9, Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n, gen(bs9, c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, j9))

def fast(+bs9: Bls(), b: Fl.Block, +j9: T(Fs.Block.jumps(b, bs9))) -> F(bs9, Sl.Fun.fast(b)):
  match b:
    case Fl.Block{+f, _, +n, +c}:
      gen.fun(bs9, Sl.Gen.or(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, 1n+n,
        gen.or(bs9, Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j), +i => +j => a => b => K.and.i(refs(bs9, i), Bool.and(refs(bs9, j), True{}), a, K.and.i(refs(bs9, j), True{}, b, {==})), gen(bs9, c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n, j9), gen(bs9, c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 2n+n, j9)))

def walk(+bs9: Bls(), t: Sl.Walk, +b: Fl.Block, +j9: T(Fs.Block.jumps(b, bs9))) -> F(bs9, Sl.Fun.walk(t, b)):
  match t:
    case Sl.Walk.new{_, _}:
      fast(bs9, b, j9)
    case Sl.Walk.size{_, _}:
      block(bs9, b, j9)
    case Sl.Walk.get{_, _}:
      block(bs9, b, j9)
    case Sl.Walk.set{_, _}:
      block(bs9, b, j9)
    case Sl.Walk.none{}:
      block(bs9, b, j9)

def push(+bs9: Bls(), f: Nt.Fun, +fs: List<&2, Nt.Fun>, h: F(bs9, f), k: All(bs9, fs)) -> All(bs9, Con{f, fs}):
  match f h:
    case Nt.Fun{_, _, +c} h0:
      K.and.i(refs(bs9, c), Each(bs9, fs), h0, k)

# LEMMA
def each(+bs9: Bls(), bs: List<&2, Fl.Block>, +j9: T(Fs.Blocks.are_ok(bs, bs9))) -> All(bs9, Sl.Blocks.each(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      push(bs9, Sl.Block.fun(b), Sl.Blocks.each(rest), block(bs9, b, K.and.r(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, bs9), K.and.l(Fs.Block.is_ok(b, bs9), Fs.Blocks.are_ok(rest, bs9), j9))), each(bs9, rest, K.and.r(Fs.Block.is_ok(b, bs9), Fs.Blocks.are_ok(rest, bs9), j9)))

def walks(+bs9: Bls(), bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>, +j9: T(Fs.Blocks.are_ok(bs, bs9))) -> All(bs9, Sl.Funs.walk(bs, h, all)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      push(bs9, Sl.Fun.walk(Sl.Walk.of(h, all, b), b), Sl.Funs.walk(rest, h, all), walk(bs9, Sl.Walk.of(h, all, b), b, K.and.r(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, bs9), K.and.l(Fs.Block.is_ok(b, bs9), Fs.Blocks.are_ok(rest, bs9), j9))), walks(bs9, rest, h, all, K.and.r(Fs.Block.is_ok(b, bs9), Fs.Blocks.are_ok(rest, bs9), j9)))

def sel.if(+bs9: Bls(), b: Bool, +bs: List<&2, Fl.Block>, +j9: T(Fs.Blocks.are_ok(bs, bs9))) -> All(bs9, Sl.Funs.if(b, bs)):
  match b:
    case True{}:
      walks(bs9, bs, Sl.Blocks.home(bs), bs, j9)
    case False{}:
      each(bs9, bs, j9)

# LEMMA
def sel(+bs9: Bls(), +bs: List<&2, Fl.Block>, +j9: T(Fs.Blocks.are_ok(bs, bs9))) -> All(bs9, Sl.Blocks.sel(bs)):
  sel.if(bs9, Sl.Blocks.are_open(bs), bs, j9)
