# The functions of a home of a main
# =================================
#
# Ma.Funs.site gives a function that has a site a second code, with the sites, under a name past those of the home; its first code goes there when only the mark
# is in the way (mark.bend). FACT home: when Select makes the function of the code c under the name f of a home, then a main has this function there, or
# both codes of it (There). A code that asks for no room is never taken for one that does: Is.lim.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Select/proofs/valid_code.bend as Vc
import ../main.bend as Ma
import ./mark.bend as Mk
import ./valid_grow.bend as G
import ./valid_role.bend as R
import ./valid_sited.bend as Sd

def Funs() -> Data:
  List<&2, Nt.Fun>

def Ws() -> Data:
  List<&2, Ma.Waiter>

def MF() -> Data:
  Maybe<&2, Nt.Fun>

# The start of a code
# -------------------

# a code that looks at the limit first, as Ma.Fun.site finds it
def Is.lim(c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, _, _, _}:
      True{}
    case _:
      False{}

def No.lim(+c: Nt.Ins) -> Data:
  {Is.lim(c) == False{} : Bool}

def with.head(+g: Sl.Gen, +m: Nat, -f: Nt.Ins -> Nt.Ins, h: @+c: Nt.Ins -> No.lim(f(c))) -> No.lim(Sn.Gen.code(Sl.Gen.with(g, m, f))):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.with(g, m, f)), f(Sn.Gen.code(g)), Sn.code.with(g, m, f)) : No.lim(_)
  h(Sn.Gen.code(g))

def or.head(+g: Sl.Gen, +i: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, h: @+c: Nt.Ins -> @+d: Nt.Ins -> No.lim(f(c, d))) -> No.lim(Sn.Gen.code(Sl.Gen.or(g, i, f))):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or(g, i, f)), f(Sn.Gen.code(g), Sn.Gen.code(i)), Sn.code.or(g, i, f)) : No.lim(_)
  h(Sn.Gen.code(g), Sn.Gen.code(i))

def or3.head(+g: Sl.Gen, +i: Sl.Gen, +j: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, h: @+c: Nt.Ins -> @+d: Nt.Ins -> @+e: Nt.Ins -> No.lim(f(c, d, e))) -> No.lim(Sn.Gen.code(Sl.Gen.or3(g, i, j, f))):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or3(g, i, j, f)), f(Sn.Gen.code(g), Sn.Gen.code(i), Sn.Gen.code(j)), Sn.code.or3(g, i, j, f)) : No.lim(_)
  h(Sn.Gen.code(g), Sn.Gen.code(i), Sn.Gen.code(j))

def special.head(s: Nt.Special, +k: List<&2, Word(8n)>, es: List<&2, Nt.Exp>, +c: Nt.Ins) -> No.lim(Sl.Ctor.special(s, k, es, c)):
  match s es:
    case Nt.Special.zero{} _:
      {==}
    case Nt.Special.wnil{} _:
      {==}
    case Nt.Special.none{} _:
      {==}
    case Nt.Special.succ{} Nil{}:
      {==}
    case Nt.Special.succ{} Con{_, Nil{}}:
      {==}
    case Nt.Special.succ{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.u32{} Nil{}:
      {==}
    case Nt.Special.u32{} Con{_, Nil{}}:
      {==}
    case Nt.Special.u32{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.wcon{} Nil{}:
      {==}
    case Nt.Special.wcon{} Con{_, Nil{}}:
      {==}
    case Nt.Special.wcon{} Con{_, Con{_, Nil{}}}:
      {==}
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      {==}

def ctor.head(t: Sl.Tree, +k: List<&2, Word(8n)>, +es: List<&2, Nt.Exp>, +c: Nt.Ins) -> No.lim(Sl.Ctor.ins(t, k, es, c)):
  match t:
    case Sl.Tree.node{}:
      {==}
    case Sl.Tree.leaf{}:
      special.head(Nt.Special.of(k), k, es, c)
    case Sl.Tree.none{}:
      special.head(Nt.Special.of(k), k, es, c)

def hold.head(es: List<&2, Nt.Exp>, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins) -> No.lim(Sl.Hold.cell(es, w, t, f, c)):
  match es:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def op.head(o: Fl.Op, +env: Sl.Env, +l: Nat, +c: Nt.Ins) -> No.lim(Sl.Op.ins(o, env, l, c)):
  match o:
    case Fl.Op.tup{_, _, _}:
      {==}
    case Fl.Op.con{_, _}:
      {==}
    case Fl.Op.ctor{+k, +as}:
      +es = Sl.Atom.exps(env, as)
      ctor.head(Sl.Tree.of(k, List.length(&2, Nt.Exp, es)), k, es, c)
    case Fl.Op.fun{+f, +as}:
      hold.head(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c)
    case Fl.Op.exp{+f, +as}:
      hold.head(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c)
    case Fl.Op.prim{_, _, _}:
      {==}
    case Fl.Op.pick{_, _, _, _, _}:
      {==}
    case Fl.Op.whole{_}:
      {==}

def arm.head(only: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Nt.Exp, +h: Nt.Ins, +o: Nt.Ins, +m: Nt.Ins) -> No.lim(Sl.Arm.ins(only, k, n, e, h, o, m)):
  match only:
    case True{}:
      {==}
    case False{}:
      {==}

def look.head(x: Fl.Atom, +env: Sl.Env, +a: Fl.Atom, +i: Fl.Atom, +c: Nt.Ins) -> No.lim(Sl.Look.call(x, env, a, i, c)):
  match x:
    case Fl.Atom.loc{_}:
      {==}
    case Fl.Atom.imm{Fl.Val.lab{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      {==}
    case Fl.Atom.imm{Fl.Val.opq{}}:
      {==}
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.nil{}}:
      {==}
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      {==}

def write.head(x: Fl.Atom, +env: Sl.Env, +a: Fl.Atom, +i: Fl.Atom, +v: Fl.Atom, +c: Nt.Ins) -> No.lim(Sl.Write.call(x, env, a, i, v, c)):
  match x:
    case Fl.Atom.loc{_}:
      {==}
    case Fl.Atom.imm{Fl.Val.lab{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      {==}
    case Fl.Atom.imm{Fl.Val.opq{}}:
      {==}
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.nil{}}:
      {==}
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      {==}

def app.view(+d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, v: Vc.App.view(f, d, x, k)) -> No.lim(Sl.Ins.app(d, f, x, k)):
  match v:
    case Inl{Tuple{+g, e}}:
      %Equal.sym(Nt.Exp, f, Nt.Exp.imm{Nt.Wd.fun{g}}, e) : No.lim(Sl.Ins.app(d, _, x, k))
      {==}
    case Inr{e}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d, f, x, k), Vc.App.any(d, f, x, k), e) : No.lim(_)
      {==}

def app.head(+d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp) -> No.lim(Sl.Ins.app(d, f, x, k)):
  app.view(d, f, x, k, Vc.app.view(f, d, x, k))

def num.local(e: Nt.Exp, +i: Nat, +t: Nt.Num, +h: Fl.Code, +m: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +n: Nat) -> No.lim(Sn.Gen.code(Sl.Exp.local(e, i, env, n, +e2 => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(h, env2, k, n2), Sl.Code.gen(m, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, e2, Sl.Exp.any(), ch, cm})))):
  match e:
    case Nt.Exp.loc{+y0}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.loc{y0}, Sl.Exp.any(), ch, cm}, +c0 => +c1 => {==})
    case Nt.Exp.reg{+y0}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.reg{y0}, Sl.Exp.any(), ch, cm}, +c0 => +c1 => {==})
    case Nt.Exp.load{+x, +j}:
      with.head(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.set(env, i, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, Sl.Env.set(env, i, Nt.Exp.loc{n}), k, 1n+n), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.loc{n}, Sl.Exp.any(), ch, cm}), 0n, c => Nt.Ins.let{Nt.Exp.load{x, j}, c}, +c0 => {==})
    case Nt.Exp.field{+y0, +y1, +y2}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.field{y0, y1, y2}, Sl.Exp.any(), ch, cm}, +c0 => +c1 => {==})
    case Nt.Exp.byte{+y0, +y1}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.byte{y0, y1}, Sl.Exp.any(), ch, cm}, +c0 => +c1 => {==})
    case Nt.Exp.op{+y0, +y1, +y2}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.op{y0, y1, y2}, Sl.Exp.any(), ch, cm}, +c0 => +c1 => {==})
    case Nt.Exp.if{+y0, +y1, +y2, +y3, +y4}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.if{y0, y1, y2, y3, y4}, Sl.Exp.any(), ch, cm}, +c0 => +c1 => {==})
    case Nt.Exp.imm{+y0}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.imm{y0}, Sl.Exp.any(), ch, cm}, +c0 => +c1 => {==})

def num.head(a: Fl.Atom, +t: Nt.Num, +h: Fl.Code, +m: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +n: Nat) -> No.lim(Sn.Gen.code(Sl.Atom.local(a, env, n, +e2 => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(h, env2, k, n2), Sl.Code.gen(m, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, e2, Sl.Exp.any(), ch, cm})))):
  match a:
    case Fl.Atom.loc{+i}:
      num.local(Sl.Env.at(env, i), i, t, h, m, env, k, n)
    case Fl.Atom.imm{+v}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.imm{Sl.Wd.of(v)}, Sl.Exp.any(), ch, cm}, +c0 => +c1 => {==})

# FACT: no code of Flow starts so
def gen.head(c: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +n: Nat) -> No.lim(Sn.Gen.code(Sl.Code.gen(c, env, k, n))):
  match c:
    case Fl.Code.op{Fl.Op.whole{+a}, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n), 2n, d => Sl.Whole.ins(Sl.Atom.exp(env, a), n, d), +c0 => {==})
    case Fl.Code.op{Fl.Op.tup{+q, +a, +b}, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.tup{q, a, b}), d => Sl.Op.ins(Fl.Op.tup{q, a, b}, env, n, d), +c0 => op.head(Fl.Op.tup{q, a, b}, env, n, c0))
    case Fl.Code.op{Fl.Op.con{+a, +b}, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.con{a, b}), d => Sl.Op.ins(Fl.Op.con{a, b}, env, n, d), +c0 => op.head(Fl.Op.con{a, b}, env, n, c0))
    case Fl.Code.op{Fl.Op.ctor{+a, +b}, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.ctor{a, b}), d => Sl.Op.ins(Fl.Op.ctor{a, b}, env, n, d), +c0 => op.head(Fl.Op.ctor{a, b}, env, n, c0))
    case Fl.Code.op{Fl.Op.fun{+a, +b}, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.fun{a, b}), d => Sl.Op.ins(Fl.Op.fun{a, b}, env, n, d), +c0 => op.head(Fl.Op.fun{a, b}, env, n, c0))
    case Fl.Code.op{Fl.Op.exp{+a, +b}, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.exp{a, b}), d => Sl.Op.ins(Fl.Op.exp{a, b}, env, n, d), +c0 => op.head(Fl.Op.exp{a, b}, env, n, c0))
    case Fl.Code.op{Fl.Op.prim{+p, +a, +b}, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.prim{p, a, b}), d => Sl.Op.ins(Fl.Op.prim{p, a, b}, env, n, d), +c0 => op.head(Fl.Op.prim{p, a, b}, env, n, c0))
    case Fl.Code.op{Fl.Op.pick{+r, +a, +b, +x, +y}, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.pick{r, a, b, x, y}), d => Sl.Op.ins(Fl.Op.pick{r, a, b, x, y}, env, n, d), +c0 => op.head(Fl.Op.pick{r, a, b, x, y}, env, n, c0))
    case Fl.Code.push{+f, +as, +c2}:
      with.head(Sl.Code.gen(c2, env, Nt.Exp.loc{n}, 1n+n), Nat.add(2n, List.length(&2, Fl.Atom, as)), d => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, d}, +c0 => {==})
    case Fl.Code.open{+a, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), k, 2n+n), 0n, d => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, a)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, a)], d}}, +c0 => {==})
    case Fl.Code.more{+a, +h, +m}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, Sl.Atom.exp(env, a), Sl.Exp.any(), cm, ch}, +c0 => +c1 => {==})
    case Fl.Code.split{+d, +a, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), Fl.Split.room(), c3 => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(d), Nt.Exp.loc{n}, Sl.Exp.any(), c3, Sl.Ins.stuck()}), +c0 => {==})
    case Fl.Code.unpair{+a, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), k, 2n+n), Fl.Split.room(), c3 => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), c3}), +c0 => {==})
    case Fl.Code.pair{+d, +a, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), 0n, c3 => Nt.Ins.let{Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(d), Nt.Exp.loc{n}, Sl.Exp.any(), c3, Sl.Ins.stuck()}}, +c0 => {==})
    case Fl.Code.data{+a, +c2}:
      with.head(Sl.Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(env, a), Sl.Exp.any(), d, Sl.Ins.stuck()}, +c0 => {==})
    case Fl.Code.rfl{+a, +c2}:
      with.head(Sl.Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(env, a), Sl.Exp.any(), d, Sl.Ins.stuck()}, +c0 => {==})
    case Fl.Code.mat{+a, +j, +h, +m}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.lab{j}, Sl.Atom.exp(env, a), Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, Sl.Atom.exp(env, a), Sl.Exp.any(), cm, Sl.Ins.stuck()}}, +c0 => +c1 => {==})
    case Fl.Code.norm{+a, +c2}:
      with.head(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Norm.room(), d => Sl.Ins.norm(Sl.Atom.exp(env, a), d), +c0 => {==})
    case Fl.Code.arm{+a, +j, +r, +h, +o, +m}:
      or3.head(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, a), n, env, env2 => n2 => Sl.Code.gen(h, env2, k, n2)), Sl.Code.gen(o, env, k, n), Sl.Code.gen(m, env, k, n), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), ch, co, cm), +c0 => +c1 => +c3 => arm.head(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), c0, c1, c3))
    case Fl.Code.num{+t, +a, +h, +m}:
      num.head(a, t, h, m, env, k, n)
    case Fl.Code.test{+r, +a, +b, +h, +m}:
      or.head(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ch, cm}, +c0 => +c1 => {==})
    case Fl.Code.len{+a, +h, +m}:
      or.head(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Size.ins(Sl.Atom.exp(env, a), Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), +c0 => +c1 => {==})
    case Fl.Code.at{+a, +x, +i, +h, +m}:
      %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.with(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Sl.Row.most(), d => d)), Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}))), Sn.code.with(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Sl.Row.most(), d => d)) : No.lim(_)
      or.head(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), +ch => +cm => look.head(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}))
    case Fl.Code.put{+a, +x, +i, +v, +h, +m}:
      %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.with(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Fl.Put.room(), d => d)), Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}))), Sn.code.with(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Fl.Put.room(), d => d)) : No.lim(_)
      or.head(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), +ch => +cm => write.head(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}))
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{+d, +f, +a}:
      app.head(d, Sl.Atom.exp(env, f), Sl.Atom.exp(env, a), k)
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.jump{_, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}

# One function
# ------------

# the function that Select makes of c, with room for a words, is with its sites one function, or two
def Codes(+a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +k: Nt.Fn, +b: Nat, +bs: Nat, +ws: Ws(), r: Ma.Sited) -> Data:
  Gc.Alt({r == Ma.Sited{[Sl.Fun.of(a, f, n, c)], Nil{}} : Ma.Sited}, Hp.Ex(Nat, a0 => Gc.And({a == 1n+a0 : Nat}, {r == Ma.Sited{[Nt.Fun{f, n, Mk.First(a0, f, n, k, c)}], [Nt.Fun{k, n, Ma.Site.ins(c, b, bs, ws, n, Nil{})}]} : Ma.Sited})))

def codes.if(z: Bool, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +k: Nt.Fn, +b: Nat, +bs: Nat, +ws: Ws(), +e: {Ma.Site.has(c, ws, n, Nil{}) == z : Bool}) -> Codes(1n+a, f, n, c, k, b, bs, ws, Ma.Fun.site(Sl.Fun.of(1n+a, f, n, c), k, b, bs, ws)):
  match z:
    case True{}:
      Inr{(a, ({==}, Mk.is_first(a, f, n, k, c, b, bs, ws, e)))}
    case False{}:
      Inl{Mk.is_plain(a, f, n, k, c, b, bs, ws, e)}

def none.lim(+f: Nt.Fn, +n: Nat, c: Nt.Ins, +k: Nt.Fn, +b: Nat, +bs: Nat, +ws: Ws(), no: No.lim(c)) -> {Ma.Fun.site(Nt.Fun{f, n, c}, k, b, bs, ws) == Ma.Sited{[Nt.Fun{f, n, c}], Nil{}} : Ma.Sited}:
  Sd.cases(c, c => r => No.lim(c) -> {r == Ma.Sited{[Nt.Fun{f, n, c}], Nil{}} : Ma.Sited}, f, n, k, b, bs, ws, +c => _ => {==}, +m => +h => +c => z => K.ft({Ma.Fun.site.if(Ma.Site.has(c, ws, n, Nil{}), f, n, m, h, c, k, b, bs, ws) == Ma.Sited{[Nt.Fun{f, n, Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, m, h, c}}], Nil{}} : Ma.Sited}, z))(no)

def codes(a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +k: Nt.Fn, +b: Nat, +bs: Nat, +ws: Ws(), no: No.lim(c)) -> Codes(a, f, n, c, k, b, bs, ws, Ma.Fun.site(Sl.Fun.of(a, f, n, c), k, b, bs, ws)):
  match a:
    case 0n:
      Inl{none.lim(f, n, c, k, b, bs, ws, no)}
    case 1n+(+a0):
      codes.if(Ma.Site.has(c, ws, n, Nil{}), a0, f, n, c, k, b, bs, ws, {==})

# The functions of a home
# -----------------------

def Is(+gs: Funs(), +f: Nt.Fn, +g: Nt.Fun) -> Data:
  {Nt.Fun.find(gs, f) == Some{g} : MF()}

# r: functions with their second codes, which have names from the number u on. It has the function f of c, or both its codes
def Part(+a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), r: Ma.Sited) -> Data:
  match r:
    case Ma.Sited{+fs, +gs}:
      Gc.Alt(Is(fs, f, Sl.Fun.of(a, f, n, c)), Hp.Ex(Nat, a0 => Hp.Ex(Nat, j => Hp.Ex(Funs(), s => Gc.And({a == 1n+a0 : Nat}, Gc.And(Is(fs, f, Nt.Fun{f, n, Mk.First(a0, f, n, Nt.Home.fn(h, Nat.add(j, u)), c)}),
        {G.Drop(j, gs) == Con{Nt.Fun{Nt.Home.fn(h, Nat.add(j, u)), n, Ma.Site.ins(c, b, bs, ws, n, Nil{})}, s} : Funs()}))))))

def hit(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs()) -> Is(Con{Nt.Fun{f, n, c}, rest}, f, Nt.Fun{f, n, c}):
  %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Same.fn.refl(f)) : {Nt.Fun.find.if(_, Nt.Fun{f, n, c}, _ => Nt.Fun.find(rest, f)) == Some{Nt.Fun{f, n, c}} : MF()}
  {==}

def hit.of(a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs()) -> Is(Con{Sl.Fun.of(a, f, n, c), rest}, f, Sl.Fun.of(a, f, n, c)):
  match a:
    case 0n:
      hit(f, n, c, rest)
    case 1n+(+p):
      hit(f, n, Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Mk.Exp.need(p), Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c}, rest)

# the function f is the first one
def here.both(+a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), r: Ma.Sited) -> Part(a, f, n, c, h, u, b, bs, ws, Ma.Sited.both(Ma.Sited{[Sl.Fun.of(a, f, n, c)], Nil{}}, r)):
  match r:
    case Ma.Sited{+fs, +gs}:
      Inl{hit.of(a, f, n, c, fs)}

def here.two(+a0: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), r: Ma.Sited) ->
  Part(1n+a0, f, n, c, h, u, b, bs, ws, Ma.Sited.both(Ma.Sited{[Nt.Fun{f, n, Mk.First(a0, f, n, Nt.Home.fn(h, u), c)}], [Nt.Fun{Nt.Home.fn(h, u), n, Ma.Site.ins(c, b, bs, ws, n, Nil{})}]}, r)):
  match r:
    case Ma.Sited{+fs, +gs}:
      Inr{(a0, (0n, (gs, ({==}, (hit(f, n, Mk.First(a0, f, n, Nt.Home.fn(h, u), c), fs), {==})))))}

def here.of(s: Ma.Sited, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), more: Nat -> Ma.Sited, e: Codes(a, f, n, c, Nt.Home.fn(h, u), b, bs, ws, s)) -> Part(a, f, n, c, h, u, b, bs, ws, Ma.Sited.add(s, u, more)):
  match e:
    case Inl{e}:
      %Equal.sym(Ma.Sited, s, Ma.Sited{[Sl.Fun.of(a, f, n, c)], Nil{}}, e) : Part(a, f, n, c, h, u, b, bs, ws, Ma.Sited.add(_, u, more))
      here.both(a, f, n, c, h, u, b, bs, ws, more(u))
    case Inr{Tuple{+a0, Tuple{ea, e}}}:
      %Equal.sym(Nat, a, 1n+a0, ea) : Part(_, f, n, c, h, u, b, bs, ws, Ma.Sited.add(s, u, more))
      %Equal.sym(Ma.Sited, s, Ma.Sited{[Nt.Fun{f, n, Mk.First(a0, f, n, Nt.Home.fn(h, u), c)}], [Nt.Fun{Nt.Home.fn(h, u), n, Ma.Site.ins(c, b, bs, ws, n, Nil{})}]}, e) : Part(1n+a0, f, n, c, h, u, b, bs, ws, Ma.Sited.add(_, u, more))
      here.two(a0, f, n, c, h, u, b, bs, ws, more(1n+u))

# the function f is not the first one
def drop.app(xs: Funs(), +ys: Funs(), +j: Nat) -> {G.Drop(Nat.add(j, R.Len(xs)), R.Cat(xs, ys)) == G.Drop(j, ys) : Funs()}:
  match xs:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(j, 0n), j, G.add.zero(j)) : {G.Drop(_, ys) == G.Drop(j, ys) : Funs()}
      {==}
    case Con{+x, +rest}:
      %G.add.succ(j, R.Len(rest)) : {G.Drop(_, Con{x, R.Cat(rest, ys)}) == G.Drop(j, ys) : Funs()}
      drop.app(rest, ys, j)

def same.if(z: Bool, +f: Nt.Fn, +g: Nt.Fn, +g2: Nt.Fn, +n: Nat, +m: Nat, +c: Nt.Ins, +d: Nt.Ins, +rest: Funs(), +rest2: Funs(), +e: {Nt.Fn.is_eq(g, f) == z : Bool}, +eg: {g == g2 : Nt.Fn}, +h: {Nt.Fun.find.if(z, Nt.Fun{g, n, c}, _ => Nt.Fun.find(rest, f)) == None{} : MF()},
  more: {Nt.Fun.find(rest, f) == None{} : MF()} -> {Nt.Fun.find(rest2, f) == None{} : MF()}) -> {Nt.Fun.find(Con{Nt.Fun{g2, m, d}, rest2}, f) == None{} : MF()}:
  match z:
    case True{}:
      K.none.some(Nt.Fun, {Nt.Fun.find(Con{Nt.Fun{g2, m, d}, rest2}, f) == None{} : MF()}, Nt.Fun{g, n, c}, Equal.sym(MF(), Some{Nt.Fun{g, n, c}}, None{}, h))
    case False{}:
      %eg : {Nt.Fun.find.if(Nt.Fn.is_eq(_, f), Nt.Fun{_, m, d}, _ => Nt.Fun.find(rest2, f)) == None{} : MF()}
      %Equal.sym(Bool, Nt.Fn.is_eq(g, f), False{}, e) : {Nt.Fun.find.if(_, Nt.Fun{g, m, d}, _ => Nt.Fun.find(rest2, f)) == None{} : MF()}
      more(h)

# lists with the same names have the same functions
def same.none(xs: Funs(), ys: Funs(), +f: Nt.Fn, +s: V.T(R.are.same(xs, ys)), +e: {Nt.Fun.find(xs, f) == None{} : MF()}) -> {Nt.Fun.find(ys, f) == None{} : MF()}:
  match xs ys s e:
    case Nil{} Nil{} _ _:
      {==}
    case Con{Nt.Fun{+g, +n, +c}, +r} Con{Nt.Fun{+g2, +m, +d}, +r2} +s +e:
      +x = Nt.Fn.is_eq(g, g2) && Nat.is_eq(n, m)
      same.if(Nt.Fn.is_eq(g, f), f, g, g2, n, m, c, d, r, r2, {==}, Same.fn.eq(g, g2, K.and.l(Nt.Fn.is_eq(g, g2), Nat.is_eq(n, m), K.and.l(x, R.are.same(r, r2), s))), e, i => same.none(r, r2, f, K.and.r(x, R.are.same(r, r2), s), i))
    case Nil{} Con{Nt.Fun{+g, +m, +d}, +r} s _:
      K.ff({Nt.Fun.find(Con{Nt.Fun{g, m, d}, r}, f) == None{} : MF()}, s)
    case Con{Nt.Fun{+g, +n, +c}, +r} Nil{} s _:
      {==}

def same.len(xs: Funs(), ys: Funs(), +s: V.T(R.are.same(xs, ys))) -> {R.Len(ys) == R.Len(xs) : Nat}:
  match xs ys s:
    case Nil{} Nil{} _:
      {==}
    case Con{Nt.Fun{+g, +n, +c}, +r} Con{Nt.Fun{+g2, +m, +d}, +r2} +s:
      Equal.cong(Nat, Nat, x => 1n+x, R.Len(r2), R.Len(r), same.len(r, r2, K.and.r(Nt.Fn.is_eq(g, g2) && Nat.is_eq(n, m), R.are.same(r, r2), s)))
    case Nil{} Con{Nt.Fun{+g, +m, +d}, +r} s:
      K.ff({1n+R.Len(r) == 0n : Nat}, s)
    case Con{Nt.Fun{+g, +n, +c}, +r} Nil{} s:
      K.ff({0n == 1n+R.Len(r) : Nat}, s)

def skip.find(+xs: Funs(), +ys: Funs(), +f: Nt.Fn, +g: Nt.Fun, +no: {Nt.Fun.find(xs, f) == None{} : MF()}, e: Is(ys, f, g)) -> Is(R.Cat(xs, ys), f, g):
  %Equal.sym(MF(), Nt.Fun.find(R.Cat(xs, ys), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(xs, f), Nt.Fun.find(ys, f)), F.fun.app(xs, ys, f)) : {_ == Some{g} : MF()}
  %Equal.sym(MF(), Nt.Fun.find(xs, f), None{}, no) : {Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(ys, f)) == Some{g} : MF()}
  e

def add.at(+j: Nat, +l: Nat, +u: Nat) -> {Nat.add(j, Nat.add(l, u)) == Nat.add(Nat.add(j, l), u) : Nat}:
  Equal.sym(Nat, Nat.add(Nat.add(j, l), u), Nat.add(j, Nat.add(l, u)), K.add.assoc(j, l, u))

def next.both(+fs: Funs(), +gs: Funs(), r: Ma.Sited, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), +no: {Nt.Fun.find(fs, f) == None{} : MF()}, p: Part(a, f, n, c, h, Nat.add(R.Len(gs), u), b, bs, ws, r)) -> Part(a, f, n, c, h, u, b, bs, ws, Ma.Sited.both(Ma.Sited{fs, gs}, r)):
  match r p:
    case Ma.Sited{+fs2, +gs2} Inl{e}:
      Inl{skip.find(fs, fs2, f, Sl.Fun.of(a, f, n, c), no, e)}
    case Ma.Sited{+fs2, +gs2} Inr{Tuple{+a0, Tuple{+j, Tuple{+s, Tuple{ea, Tuple{+e, +d}}}}}}:
      +l = R.Len(gs)
      +q = add.at(j, l, u)
      +y = Ma.Site.ins(c, b, bs, ws, n, Nil{})
      Inr{(a0, (Nat.add(j, l), (s, (ea, (skip.find(fs, fs2, f, Nt.Fun{f, n, Mk.First(a0, f, n, Nt.Home.fn(h, Nat.add(Nat.add(j, l), u)), c)}, no, (%q : Is(fs2, f, Nt.Fun{f, n, Mk.First(a0, f, n, Nt.Home.fn(h, _), c)}); e)),
        (%q : {G.Drop(Nat.add(j, l), R.Cat(gs, gs2)) == Con{Nt.Fun{Nt.Home.fn(h, _), n, y}, s} : Funs()};
          Equal.trans(Funs(), G.Drop(Nat.add(j, l), R.Cat(gs, gs2)), G.Drop(j, gs2), Con{Nt.Fun{Nt.Home.fn(h, Nat.add(j, Nat.add(l, u))), n, y}, s}, drop.app(gs, gs2, j), d)))))))}

def next.add(s: Ma.Sited, +g: Nt.Fun, more: Nat -> Ma.Sited, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), m: Sd.Names([g], h, u, s), +no: {Nt.Fun.find([g], f) == None{} : MF()}, p: @+v: Nat -> Part(a, f, n, c, h, v, b, bs, ws, more(v))) -> Part(a, f, n, c, h, u, b, bs, ws, Ma.Sited.add(s, u, more)):
  match s m:
    case Ma.Sited{+fs, +gs} Tuple{+m, _}:
      +v = Nat.add(R.Len(gs), u)
      next.both(fs, gs, more(v), a, f, n, c, h, u, b, bs, ws, same.none([g], fs, f, m, no), p(v))

# Its list
# --------

def parts.if(z: Bool, +x: Nt.Fun, +rest: Funs(), +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), +no: No.lim(c), +q: {Nt.Fun.is_at(x, f) == z : Bool}, +e: {Nt.Fun.find.if(z, x, _ => Nt.Fun.find(rest, f)) == Some{Sl.Fun.of(a, f, n, c)} : MF()},
  more: @+v: Nat -> Is(rest, f, Sl.Fun.of(a, f, n, c)) -> Part(a, f, n, c, h, v, b, bs, ws, Ma.Funs.site(rest, h, v, b, bs, ws))) -> Part(a, f, n, c, h, u, b, bs, ws, Ma.Funs.site(Con{x, rest}, h, u, b, bs, ws)):
  match z:
    case True{}:
      %Equal.sym(Nt.Fun, x, Sl.Fun.of(a, f, n, c), K.some.inj(Nt.Fun, x, Sl.Fun.of(a, f, n, c), e)) : Part(a, f, n, c, h, u, b, bs, ws, Ma.Funs.site(Con{_, rest}, h, u, b, bs, ws))
      here.of(Ma.Fun.site(Sl.Fun.of(a, f, n, c), Nt.Home.fn(h, u), b, bs, ws), a, f, n, c, h, u, b, bs, ws, v => Ma.Funs.site(rest, h, v, b, bs, ws), codes(a, f, n, c, Nt.Home.fn(h, u), b, bs, ws, no))
    case False{}:
      next.add(Ma.Fun.site(x, Nt.Home.fn(h, u), b, bs, ws), x, v => Ma.Funs.site(rest, h, v, b, bs, ws), a, f, n, c, h, u, b, bs, ws, Sd.names.one(x, h, u, b, bs, ws), (%Equal.sym(Bool, Nt.Fun.is_at(x, f), False{}, q) : {Nt.Fun.find.if(_, x, _ => None{}) == None{} : MF()}; {==}), +v => more(v)(e))

def parts(xs: Funs(), +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), +no: No.lim(c), +e: Is(xs, f, Sl.Fun.of(a, f, n, c))) -> Part(a, f, n, c, h, u, b, bs, ws, Ma.Funs.site(xs, h, u, b, bs, ws)):
  match xs:
    case Nil{}:
      K.none.some(Nt.Fun, Part(a, f, n, c, h, u, b, bs, ws, Ma.Funs.site(Nil{}, h, u, b, bs, ws)), Sl.Fun.of(a, f, n, c), e)
    case Con{+x, +rest}:
      parts.if(Nt.Fun.is_at(x, f), x, rest, a, f, n, c, h, u, b, bs, ws, no, {==}, e, +v => i => parts(rest, a, f, n, c, h, v, b, bs, ws, no, i))

# THE FUNCTION f OF THE CODE c, with room for a words and n locals, in the functions gs of a main: Select's, or two codes, the second with the sites ws
def There(+gs: Funs(), +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +b: Nat, +bs: Nat, +ws: Ws()) -> Data:
  Gc.Alt(Is(gs, f, Sl.Fun.of(a, f, n, c)), Hp.Ex(Nat, a0 => Hp.Ex(Nat, v => Gc.And({a == 1n+a0 : Nat}, Gc.And(Is(gs, f, Nt.Fun{f, n, Mk.First(a0, f, n, Nt.Home.fn(h, v), c)}), Is(gs, Nt.Home.fn(h, v), Nt.Fun{Nt.Home.fn(h, v), n, Ma.Site.ins(c, b, bs, ws, n, Nil{})}))))))

def find.app(+xs: Funs(), +ys: Funs(), +f: Nt.Fn, +g: Nt.Fun, +e: Is(xs, f, g)) -> Is(R.Cat(xs, ys), f, g):
  %Equal.sym(MF(), Nt.Fun.find(R.Cat(xs, ys), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(xs, f), Nt.Fun.find(ys, f)), F.fun.app(xs, ys, f)) : {_ == Some{g} : MF()}
  %Equal.sym(MF(), Nt.Fun.find(xs, f), Some{g}, e) : {Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(ys, f)) == Some{g} : MF()}
  {==}

def home.of(+xs: Funs(), r: Ma.Sited, +t: Funs(), +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +b: Nat, +bs: Nat, +ws: Ws(), m: Sd.Names(xs, h, R.Len(xs), r), +nm: G.Named(Ma.Sited.all(r), h, 0n), p: Part(a, f, n, c, h, R.Len(xs), b, bs, ws, r)) -> There(R.Cat(Ma.Sited.all(r), t), f, a, n, c, h, b, bs, ws):
  match r m nm p:
    case Ma.Sited{+fs, +gs} _ _ Inl{+e}:
      Inl{find.app(R.Cat(fs, gs), t, f, Sl.Fun.of(a, f, n, c), find.app(fs, gs, f, Sl.Fun.of(a, f, n, c), e))}
    case Ma.Sited{+fs, +gs} Tuple{+m, _} +nm Inr{Tuple{+a0, Tuple{+j, Tuple{+s, Tuple{ea, Tuple{+e, +d}}}}}}:
      +v = Nat.add(j, R.Len(xs))
      +g1 = {Nt.Fun{f, n, Mk.First(a0, f, n, Nt.Home.fn(h, v), c)} : Nt.Fun}
      +g2 = {Nt.Fun{Nt.Home.fn(h, v), n, Ma.Site.ins(c, b, bs, ws, n, Nil{})} : Nt.Fun}
      Inr{(a0, (v, (ea, (find.app(R.Cat(fs, gs), t, f, g1, find.app(fs, gs, f, g1, e)), G.find.at(R.Cat(fs, gs), v, t, h, g2, s, nm,
        (%same.len(xs, fs, m) : {G.Drop(Nat.add(j, _), R.Cat(fs, gs)) == Con{g2, s} : Funs()}; Equal.trans(Funs(), G.Drop(Nat.add(j, R.Len(fs)), R.Cat(fs, gs)), G.Drop(j, gs), Con{g2, s}, drop.app(fs, gs, j), d)))))))}

# FACT home: t: the functions after those of the home
def home(+xs: Funs(), +t: Funs(), +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: Nt.Home, +b: Nat, +bs: Nat, +ws: Ws(), +no: No.lim(c), +nm: G.Named(Ma.Sited.all(Ma.Funs.site(xs, h, R.Len(xs), b, bs, ws)), h, 0n), +e: Is(xs, f, Sl.Fun.of(a, f, n, c))) ->
  There(R.Cat(Ma.Sited.all(Ma.Funs.site(xs, h, R.Len(xs), b, bs, ws)), t), f, a, n, c, h, b, bs, ws):
  home.of(xs, Ma.Funs.site(xs, h, R.Len(xs), b, bs, ws), t, a, f, n, c, h, b, bs, ws, Sd.names(xs, h, R.Len(xs), b, bs, ws), nm, parts(xs, a, f, n, c, h, R.Len(xs), b, bs, ws, no, e))
