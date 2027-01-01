# No code of a program asks for pages that it has not counted
# ==========================================================
#
# ../../Link/proofs/valid.bend asks more of a program for a lane without a host: each Ins.grow and Ins.flat_grow asks for a fixed count, and for some pages. LEMMA strict: that is all that it asks more. LEMMA sel, each: no code that selection makes has such an instruction.
# LEMMA lane: the runtime of a lane asks for fixed counts, when its layout says how many pages a grow has.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Link/proofs/valid.bend as Va

def asks(c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.let{_, c}:
      asks(c)
    case Nt.Ins.if{_, _, _, h, m}:
      Bool.and(asks(h), asks(m))
    case Nt.Ins.cell{_, _, c}:
      asks(c)
    case Nt.Ins.call{_, _, c}:
      asks(c)
    case Nt.Ins.fix{_, _, _, _, _, _, c}:
      asks(c)
    case Nt.Ins.store{_, _, _, c}:
      asks(c)
    case Nt.Ins.set{_, _, c}:
      asks(c)
    case Nt.Ins.put{_, _, _, c}:
      asks(c)
    case Nt.Ins.grow{e, c}:
      Bool.and(Va.Exp.is_some(e), asks(c))
    case Nt.Ins.flat_get{_, c}:
      asks(c)
    case Nt.Ins.flat_set{_, _, c}:
      asks(c)
    case Nt.Ins.flat_grow{e, c}:
      Bool.and(Va.Exp.is_some(e), asks(c))
    case Nt.Ins.jump{_, _}:
      True{}
    case Nt.Ins.goto{_, _}:
      True{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

def A(+c: Nt.Ins) -> Data:
  {asks(c) == True{} : Bool}

def Each(fs: List<&2, Nt.Fun>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{_, _, c}, rest}:
      Bool.and(asks(c), Each(rest))

def All(+fs: List<&2, Nt.Fun>) -> Data:
  {Each(fs) == True{} : Bool}

# A code that asks so is valid without a host too
# -----------------------------------------------

def V(+w: Bool, +c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat) -> Bool:
  Va.Ins.is_valid(w, c, n, fs, ds, d)

def Same(+c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat) -> Data:
  {V(False{}, c, n, fs, ds, d) == V(True{}, c, n, fs, ds, d) : Bool}

def and.same(+a: Bool, +x: Bool, +y: Bool, e: {x == y : Bool}) -> {Bool.and(a, x) == Bool.and(a, y) : Bool}:
  Equal.cong(Bool, Bool, v => Bool.and(a, v), x, y, e)

def and.both(+a: Bool, +b: Bool, +x: Bool, +y: Bool, d: {a == b : Bool}, e: {x == y : Bool}) -> {Bool.and(a, x) == Bool.and(b, y) : Bool}:
  %d : {Bool.and(a, x) == Bool.and(_, y) : Bool}
  and.same(a, x, y, e)

def strict(c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +h: A(c)) -> Same(c, n, fs, ds, d):
  match c:
    case Nt.Ins.let{+e, +c2}:
      and.same(Va.Exp.is_valid(e, n), V(False{}, c2, 1n+n, fs, ds, d), V(True{}, c2, 1n+n, fs, ds, d), strict(c2, 1n+n, fs, ds, d, h))
    case Nt.Ins.if{+o, +x, +y, +h1, +m}:
      and.both(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, n) && Va.Exp.is_valid(y, n) && V(False{}, h1, n, fs, ds, d), Nt.Test.is_valid(o) && Va.Exp.is_valid(x, n) && Va.Exp.is_valid(y, n) && V(True{}, h1, n, fs, ds, d), V(False{}, m, n, fs, ds, d), V(True{}, m, n, fs, ds, d),
        and.same(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, n) && Va.Exp.is_valid(y, n), V(False{}, h1, n, fs, ds, d), V(True{}, h1, n, fs, ds, d), strict(h1, n, fs, ds, d, K.and.l(asks(h1), asks(m), h))), strict(m, n, fs, ds, d, K.and.r(asks(h1), asks(m), h)))
    case Nt.Ins.cell{_, +es, +c2}:
      and.same(Va.Exp.all_valid(es, n), V(False{}, c2, 1n+n, fs, ds, d), V(True{}, c2, 1n+n, fs, ds, d), strict(c2, 1n+n, fs, ds, d, h))
    case Nt.Ins.call{+u, +es, +c2}:
      and.same(Va.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), V(False{}, c2, 1n+n, fs, ds, d), V(True{}, c2, 1n+n, fs, ds, d), strict(c2, 1n+n, fs, ds, d, h))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2}:
      and.same(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, n) && Va.Exp.is_valid(y, n) && Va.Exp.is_valid(a, n) && Va.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), V(False{}, c2, 1n+n, fs, ds, d), V(True{}, c2, 1n+n, fs, ds, d), strict(c2, 1n+n, fs, ds, d, h))
    case Nt.Ins.store{+a, _, +e, +c2}:
      and.same(Va.Exp.is_valid(a, n) && Va.Exp.is_valid(e, n), V(False{}, c2, n, fs, ds, d), V(True{}, c2, n, fs, ds, d), strict(c2, n, fs, ds, d, h))
    case Nt.Ins.set{+i, +e, +c2}:
      and.same(Va.Reg.is_set(i) && Va.Exp.is_valid(e, n), V(False{}, c2, n, fs, ds, d), V(True{}, c2, n, fs, ds, d), strict(c2, n, fs, ds, d, h))
    case Nt.Ins.put{+a, +x, +e, +c2}:
      and.same(Va.Exp.is_valid(a, n) && Va.Exp.is_valid(x, n) && Va.Exp.is_valid(e, n), V(False{}, c2, n, fs, ds, d), V(True{}, c2, n, fs, ds, d), strict(c2, n, fs, ds, d, h))
    case Nt.Ins.grow{+e, +c2}:
      and.both(Va.Exp.is_valid(e, n) && Va.Exp.is_some(e), Va.Exp.is_valid(e, n) && True{}, V(False{}, c2, 1n+n, fs, ds, d), V(True{}, c2, 1n+n, fs, ds, d), and.same(Va.Exp.is_valid(e, n), Va.Exp.is_some(e), True{}, K.and.l(Va.Exp.is_some(e), asks(c2), h)), strict(c2, 1n+n, fs, ds, d, K.and.r(Va.Exp.is_some(e), asks(c2), h)))
    case Nt.Ins.flat_grow{+e, +c2}:
      and.both(Va.Exp.is_valid(e, n) && Va.Exp.is_some(e), Va.Exp.is_valid(e, n) && True{}, V(False{}, c2, 1n+n, fs, ds, d), V(True{}, c2, 1n+n, fs, ds, d), and.same(Va.Exp.is_valid(e, n), Va.Exp.is_some(e), True{}, K.and.l(Va.Exp.is_some(e), asks(c2), h)), strict(c2, 1n+n, fs, ds, d, K.and.r(Va.Exp.is_some(e), asks(c2), h)))
    case Nt.Ins.flat_get{+e, +c2}:
      and.same(Va.Exp.is_valid(e, n), V(False{}, c2, 1n+n, fs, ds, d), V(True{}, c2, 1n+n, fs, ds, d), strict(c2, 1n+n, fs, ds, d, h))
    case Nt.Ins.flat_set{+a, +e, +c2}:
      and.same(Va.Exp.is_valid(a, n) && Va.Exp.is_valid(e, n), V(False{}, c2, n, fs, ds, d), V(True{}, c2, n, fs, ds, d), strict(c2, n, fs, ds, d, h))
    case Nt.Ins.jump{_, _}:
      {==}
    case Nt.Ins.goto{_, _}:
      {==}
    case Nt.Ins.ret{_}:
      {==}
    case Nt.Ins.trap{}:
      {==}

def strict.all(gs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +h: All(gs)) -> {Va.Fun.all_valid(False{}, gs, fs, ds) == Va.Fun.all_valid(True{}, gs, fs, ds) : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      +d = Nt.Fn.depth(f, ds)
      +l = Nat.is_lt(n, Nt.Fun.limit())
      and.both(l && V(False{}, c, n, fs, ds, d), l && V(True{}, c, n, fs, ds, d), Va.Fun.all_valid(False{}, rest, fs, ds), Va.Fun.all_valid(True{}, rest, fs, ds), and.same(l, V(False{}, c, n, fs, ds, d), V(True{}, c, n, fs, ds, d), strict(c, n, fs, ds, d, K.and.l(asks(c), Each(rest), h))), strict.all(rest, fs, ds, K.and.r(asks(c), Each(rest), h)))

def app(fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +h: All(fs), +k: All(gs)) -> All(List.append(&2, Nt.Fun, fs, gs)):
  match fs:
    case Nil{}:
      k
    case Con{Nt.Fun{_, _, +c}, +rest}:
      K.and.i(asks(c), Each(List.append(&2, Nt.Fun, rest, gs)), K.and.l(asks(c), Each(rest), h), app(rest, gs, K.and.r(asks(c), Each(rest), h), k))

# What selection makes
# --------------------

def G(+g: Sl.Gen) -> Data:
  Sigma<&2, &2, Nt.Ins, c => Sigma<&2, &2, Nat, m => K.P2({g == Sl.Gen{c, m} : Sl.Gen}, A(c))>>

def give(+c: Nt.Ins, +m: Nat, +a: A(c)) -> G(Sl.Gen{c, m}):
  (c, (m, ({==}, a)))

def and.two(+h: Nt.Ins, +m: Nt.Ins, a: A(h), b: A(m)) -> {Bool.and(asks(h), asks(m)) == True{} : Bool}:
  K.and.i(asks(h), asks(m), a, b)

def gen.with(-g: Sl.Gen, +m: Nat, f: Nt.Ins -> Nt.Ins, k: @+c: Nt.Ins -> A(c) -> A(f(c)), h: G(g)) -> G(Sl.Gen.with(g, m, f)):
  (+c, h1) = h
  (+m0, h2) = h1
  (e, a) = h2
  %Equal.sym(Sl.Gen, g, Sl.Gen{c, m0}, e) : G(Sl.Gen.with(_, m, f))
  (f(c), (Nat.add(m, m0), ({==}, k(c)(a))))

def gen.or(-g: Sl.Gen, -h: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins, k: @+c: Nt.Ins -> @+d: Nt.Ins -> A(c) -> A(d) -> A(f(c)(d)), a: G(g), b: G(h)) -> G(Sl.Gen.or(g, h, f)):
  (+c, a1) = a
  (+m, a2) = a1
  (e, pa) = a2
  (+d, b1) = b
  (+n, b2) = b1
  (e2, pb) = b2
  %Equal.sym(Sl.Gen, g, Sl.Gen{c, m}, e) : G(Sl.Gen.or(_, h, f))
  %Equal.sym(Sl.Gen, h, Sl.Gen{d, n}, e2) : G(Sl.Gen.or(Sl.Gen{c, m}, _, f))
  (f(c)(d), (Nat.max(m, n), ({==}, k(c)(d)(pa)(pb))))

def gen.or3(-g: Sl.Gen, -h: Sl.Gen, -i: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, k: @+c: Nt.Ins -> @+d: Nt.Ins -> @+e: Nt.Ins -> A(c) -> A(d) -> A(e) -> A(f(c)(d)(e)), a: G(g), b: G(h), z: G(i)) -> G(Sl.Gen.or3(g, h, i, f)):
  (+c, a1) = a
  (+m, a2) = a1
  (e, pa) = a2
  (+d, b1) = b
  (+n, b2) = b1
  (e2, pb) = b2
  (+y, z1) = z
  (+o, z2) = z1
  (e3, pz) = z2
  %Equal.sym(Sl.Gen, g, Sl.Gen{c, m}, e) : G(Sl.Gen.or3(_, h, i, f))
  %Equal.sym(Sl.Gen, h, Sl.Gen{d, n}, e2) : G(Sl.Gen.or3(Sl.Gen{c, m}, _, i, f))
  %Equal.sym(Sl.Gen, i, Sl.Gen{y, o}, e3) : G(Sl.Gen.or3(Sl.Gen{c, m}, Sl.Gen{d, n}, _, f))
  (f(c)(d)(y), (Nat.max(m, Nat.max(n, o)), ({==}, k(c)(d)(y)(pa)(pb)(pz))))

def stuck() -> A(Sl.Ins.stuck()):
  {==}

def ins.app(+d: Bool, f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp) -> A(Sl.Ins.app(d, f, x, k)):
  match f:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{_, _}:
      {==}
    case Nt.Exp.field{_, _, _}:
      {==}
    case Nt.Exp.byte{_, _}:
      {==}
    case Nt.Exp.op{_, _, _}:
      {==}
    case Nt.Exp.if{_, _, _, _, _}:
      {==}
    case Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.ctor{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.odd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.lab{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nat{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.word{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.u32{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fun{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.exp{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.none{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fwd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.adr{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.num{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.raw{_}}:
      {==}

def fields(n: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +i: Nat, +c: Nt.Ins, +h: A(c)) -> A(Sl.Ins.fields(n, k, e, i, c)):
  match n:
    case 0n:
      h
    case 1n+p:
      fields(p, k, e, 1n+i, c, h)

def hold(es: List<&2, Nt.Exp>, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins, +h: A(c)) -> A(Sl.Hold.cell(es, w, t, f, c)):
  match es:
    case Nil{}:
      h
    case Con{_, _}:
      h

def special(s: Nt.Special, +k: List<&2, Word(8n)>, es: List<&2, Nt.Exp>, +c: Nt.Ins, +h: A(c)) -> A(Sl.Ctor.special(s, k, es, c)):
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

def ctor(t: Sl.Tree, +k: List<&2, Word(8n)>, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +h: A(c)) -> A(Sl.Ctor.ins(t, k, es, c)):
  match t:
    case Sl.Tree.node{}:
      h
    case Sl.Tree.leaf{}:
      special(Nt.Special.of(k), k, es, c, h)
    case Sl.Tree.none{}:
      special(Nt.Special.of(k), k, es, c, h)

def prim(b: Bool, +l: Nat, +c: Nt.Ins, +h: A(c)) -> A(Sl.Prim.ins(b, l, c)):
  match b:
    case True{}:
      h
    case False{}:
      h

def op(o: Fl.Op, +env: Sl.Env, +l: Nat, +c: Nt.Ins, +h: A(c)) -> A(Sl.Op.ins(o, env, l, c)):
  match o:
    case Fl.Op.tup{_, _, _}:
      h
    case Fl.Op.con{_, _}:
      h
    case Fl.Op.ctor{+k, +as}:
      ctor(Sl.Tree.of(k, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as))), k, Sl.Atom.exps(env, as), c, h)
    case Fl.Op.fun{+f, +as}:
      hold(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, h)
    case Fl.Op.exp{+f, +as}:
      hold(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, h)
    case Fl.Op.prim{+p, _, _}:
      prim(Sl.Prim.grows(p), l, c, h)
    case Fl.Op.pick{_, _, _, _, _}:
      h
    case Fl.Op.whole{_}:
      h

def arm.ins(b: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Nt.Exp, +h: Nt.Ins, +o: Nt.Ins, +m: Nt.Ins, +a: A(h), +c: A(o), +d: A(m)) -> A(Sl.Arm.ins(b, k, n, e, h, o, m)):
  match b:
    case True{}:
      and.two(h, m, a, d)
    case False{}:
      K.and.i(Bool.and(asks(h), asks(o)), asks(m), and.two(h, o, a, c), d)

def look(x: Fl.Atom, +env: Sl.Env, +a: Fl.Atom, +i: Fl.Atom, +c: Nt.Ins, +h: A(c)) -> A(Sl.Look.call(x, env, a, i, c)):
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

def write(x: Fl.Atom, +env: Sl.Env, +a: Fl.Atom, +i: Fl.Atom, +v: Fl.Atom, +c: Nt.Ins, +h: A(c)) -> A(Sl.Write.call(x, env, a, i, v, c)):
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

def bind(e: Nt.Exp, +n: Nat, -go: Nat -> Nat -> Sl.Gen, h: @+l: Nat -> @+m: Nat -> G(go(l)(m))) -> G(Sl.Exp.bind(e, n, go)):
  match e:
    case Nt.Exp.loc{+l}:
      h(l)(n)
    case Nt.Exp.imm{+x1}:
      gen.with(go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.imm{x1}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.reg{+x1}:
      gen.with(go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.reg{x1}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.load{+x1, +x2}:
      gen.with(go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x1, x2}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.field{+x1, +x2, +x3}:
      gen.with(go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.field{x1, x2, x3}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.byte{+x1, +x2}:
      gen.with(go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.byte{x1, x2}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.op{+x1, +x2, +x3}:
      gen.with(go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.op{x1, x2, x3}, c}, +c => a => a, h(n)(1n+n))
    case Nt.Exp.if{+x1, +x2, +x3, +x4, +x5}:
      gen.with(go(n)(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.if{x1, x2, x3, x4, x5}, c}, +c => a => a, h(n)(1n+n))

def local(e: Nt.Exp, +i: Nat, +env: Sl.Env, +n: Nat, -go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, h: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+m: Nat -> G(go(e2)(env2)(m))) -> G(Sl.Exp.local(e, i, env, n, go)):
  match e:
    case Nt.Exp.loc{+x1}:
      h(Nt.Exp.loc{x1})(env)(n)
    case Nt.Exp.imm{+x1}:
      h(Nt.Exp.imm{x1})(env)(n)
    case Nt.Exp.reg{+x1}:
      h(Nt.Exp.reg{x1})(env)(n)
    case Nt.Exp.load{+x1, +x2}:
      gen.with(go(Nt.Exp.loc{n})(Sl.Env.set(env, i, Nt.Exp.loc{n}))(1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x1, x2}, c}, +c => a => a, h(Nt.Exp.loc{n})(Sl.Env.set(env, i, Nt.Exp.loc{n}))(1n+n))
    case Nt.Exp.field{+x1, +x2, +x3}:
      h(Nt.Exp.field{x1, x2, x3})(env)(n)
    case Nt.Exp.byte{+x1, +x2}:
      h(Nt.Exp.byte{x1, x2})(env)(n)
    case Nt.Exp.op{+x1, +x2, +x3}:
      h(Nt.Exp.op{x1, x2, x3})(env)(n)
    case Nt.Exp.if{+x1, +x2, +x3, +x4, +x5}:
      h(Nt.Exp.if{x1, x2, x3, x4, x5})(env)(n)

def atom(a: Fl.Atom, +env: Sl.Env, +n: Nat, -go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, h: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+m: Nat -> G(go(e2)(env2)(m))) -> G(Sl.Atom.local(a, env, n, go)):
  match a:
    case Fl.Atom.loc{+i}:
      local(Sl.Env.at(env, i), i, env, n, go, h)
    case Fl.Atom.imm{+v}:
      h(Nt.Exp.imm{Sl.Wd.of(v)})(env)(n)

def arm(s: Sl.Fields, t: Sl.Tree, +r: Nat, +k: List<&2, Word(8n)>, e: Nt.Exp, +n: Nat, +env: Sl.Env, -go: Sl.Env -> Nat -> Sl.Gen, h: @+env2: Sl.Env -> @+m: Nat -> G(go(env2)(m))) -> G(Sl.Arm.gen(s, t, r, k, e, n, env, go)):
  match s t e:
    case Sl.Fields.load{} Sl.Tree.node{} +e0:
      bind(e0, n, +l => +n2 => Sl.Gen.with(go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2), 0n, c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}),
        +l => +n2 => gen.with(go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2), 0n, c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}, +c => a => a, h(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2)))
    case Sl.Fields.load{} Sl.Tree.leaf{} +e0:
      bind(e0, n, +l => +n2 => Sl.Gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}),
        +l => +n2 => gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}, +c => a => a, h(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2)))
    case Sl.Fields.let{} Sl.Tree.node{} +e0:
      bind(e0, n, +l => +n2 => Sl.Gen.with(go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2), 0n, c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}),
        +l => +n2 => gen.with(go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2), 0n, c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}, +c => a => a, h(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env))(2n+n2)))
    case Sl.Fields.let{} Sl.Tree.leaf{} +e0:
      bind(e0, n, +l => +n2 => Sl.Gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}),
        +l => +n2 => gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}, +c => a => a, h(Sl.Env.snoc(env, Nt.Exp.loc{n2}))(1n+n2)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.loc{+x1}:
      h(Sl.Env.with(Sl.Exp.loads(r, x1, 0n), env))(n)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.imm{+x1}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.imm{x1}, 0n, c), +c => +a => fields(r, k, Nt.Exp.imm{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.reg{+x1}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.reg{x1}, 0n, c), +c => +a => fields(r, k, Nt.Exp.reg{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.load{+x1, +x2}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.load{x1, x2}, 0n, c), +c => +a => fields(r, k, Nt.Exp.load{x1, x2}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.field{+x1, +x2, +x3}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.field{x1, x2, x3}, 0n, c), +c => +a => fields(r, k, Nt.Exp.field{x1, x2, x3}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.byte{+x1, +x2}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.byte{x1, x2}, 0n, c), +c => +a => fields(r, k, Nt.Exp.byte{x1, x2}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.op{+x1, +x2, +x3}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.op{x1, x2, x3}, 0n, c), +c => +a => fields(r, k, Nt.Exp.op{x1, x2, x3}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.if{+x1, +x2, +x3, +x4, +x5}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.if{x1, x2, x3, x4, x5}, 0n, c), +c => +a => fields(r, k, Nt.Exp.if{x1, x2, x3, x4, x5}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.loc{+x1}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.loc{x1}, 0n, c), +c => +a => fields(r, k, Nt.Exp.loc{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.imm{+x1}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.imm{x1}, 0n, c), +c => +a => fields(r, k, Nt.Exp.imm{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.reg{+x1}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.reg{x1}, 0n, c), +c => +a => fields(r, k, Nt.Exp.reg{x1}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.load{+x1, +x2}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.load{x1, x2}, 0n, c), +c => +a => fields(r, k, Nt.Exp.load{x1, x2}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.field{+x1, +x2, +x3}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.field{x1, x2, x3}, 0n, c), +c => +a => fields(r, k, Nt.Exp.field{x1, x2, x3}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.byte{+x1, +x2}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.byte{x1, x2}, 0n, c), +c => +a => fields(r, k, Nt.Exp.byte{x1, x2}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.op{+x1, +x2, +x3}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.op{x1, x2, x3}, 0n, c), +c => +a => fields(r, k, Nt.Exp.op{x1, x2, x3}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))
    case Sl.Fields.let{} Sl.Tree.none{} Nt.Exp.if{+x1, +x2, +x3, +x4, +x5}:
      gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.if{x1, x2, x3, x4, x5}, 0n, c), +c => +a => fields(r, k, Nt.Exp.if{x1, x2, x3, x4, x5}, 0n, c, a), h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env))(Nat.add(r, n)))

def gen(c: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +n: Nat) -> G(Sl.Code.gen(c, env, k, n)):
  match c:
    case Fl.Code.op{Fl.Op.tup{+x1, +x2, +x3}, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.tup{x1, x2, x3}), d => Sl.Op.ins(Fl.Op.tup{x1, x2, x3}, env, n, d), +d => +a => op(Fl.Op.tup{x1, x2, x3}, env, n, d, a), gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.con{+x1, +x2}, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.con{x1, x2}), d => Sl.Op.ins(Fl.Op.con{x1, x2}, env, n, d), +d => +a => op(Fl.Op.con{x1, x2}, env, n, d, a), gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.ctor{+x1, +x2}, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.ctor{x1, x2}), d => Sl.Op.ins(Fl.Op.ctor{x1, x2}, env, n, d), +d => +a => op(Fl.Op.ctor{x1, x2}, env, n, d, a), gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.fun{+x1, +x2}, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.fun{x1, x2}), d => Sl.Op.ins(Fl.Op.fun{x1, x2}, env, n, d), +d => +a => op(Fl.Op.fun{x1, x2}, env, n, d, a), gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.exp{+x1, +x2}, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.exp{x1, x2}), d => Sl.Op.ins(Fl.Op.exp{x1, x2}, env, n, d), +d => +a => op(Fl.Op.exp{x1, x2}, env, n, d, a), gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.prim{+x1, +x2, +x3}, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.prim{x1, x2, x3}), d => Sl.Op.ins(Fl.Op.prim{x1, x2, x3}, env, n, d), +d => +a => op(Fl.Op.prim{x1, x2, x3}, env, n, d, a), gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.pick{+x1, +x2, +x3, +x4, +x5}, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.pick{x1, x2, x3, x4, x5}), d => Sl.Op.ins(Fl.Op.pick{x1, x2, x3, x4, x5}, env, n, d), +d => +a => op(Fl.Op.pick{x1, x2, x3, x4, x5}, env, n, d, a), gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.whole{+x}, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n), 2n, d => Sl.Whole.ins(Sl.Atom.exp(env, x), n, d), +d => a => a, gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n))
    case Fl.Code.push{+f, +as, +c2}:
      gen.with(Sl.Code.gen(c2, env, Nt.Exp.loc{n}, 1n+n), Nat.add(2n, List.length(&2, Fl.Atom, as)), d => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, d}, +d => a => a, gen(c2, env, Nt.Exp.loc{n}, 1n+n))
    case Fl.Code.open{+a, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), k, 2n+n), 0n, d => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, a)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, a)], d}}, +d => a => a, gen(c2, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), k, 2n+n))
    case Fl.Code.split{+d, +a, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), Fl.Split.room(), c3 => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(d), Nt.Exp.loc{n}, Sl.Exp.any(), c3, Sl.Ins.stuck()}), +c => a => K.and.i(asks(c), True{}, a, {==}), gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n))
    case Fl.Code.pair{+d, +a, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), 0n, c3 => Nt.Ins.let{Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(d), Nt.Exp.loc{n}, Sl.Exp.any(), c3, Sl.Ins.stuck()}}, +c => a => K.and.i(asks(c), True{}, a, {==}), gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n))
    case Fl.Code.unpair{+a, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), k, 2n+n), Fl.Split.room(), c3 => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), c3}), +d => a => a, gen(c2, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), k, 2n+n))
    case Fl.Code.data{+a, +c2}:
      gen.with(Sl.Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(env, a), Sl.Exp.any(), d, Sl.Ins.stuck()}, +c => a => K.and.i(asks(c), True{}, a, {==}), gen(c2, env, k, n))
    case Fl.Code.rfl{+a, +c2}:
      gen.with(Sl.Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(env, a), Sl.Exp.any(), d, Sl.Ins.stuck()}, +c => a => K.and.i(asks(c), True{}, a, {==}), gen(c2, env, k, n))
    case Fl.Code.norm{+a, +c2}:
      gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Norm.room(), d => Sl.Ins.norm(Sl.Atom.exp(env, a), d), +d => a => a, gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.more{+a, +h, +m}:
      gen.or(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, Sl.Atom.exp(env, a), Sl.Exp.any(), cm, ch}, +ch => +cm => a => b => and.two(cm, ch, b, a), gen(h, env, k, n), gen(m, env, k, n))
    case Fl.Code.mat{+a, +j, +h, +m}:
      gen.or(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.lab{j}, Sl.Atom.exp(env, a), Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, Sl.Atom.exp(env, a), Sl.Exp.any(), cm, Sl.Ins.stuck()}}, +ch => +cm => a => b => K.and.i(asks(ch), Bool.and(asks(cm), True{}), a, K.and.i(asks(cm), True{}, b, {==})), gen(h, env, k, n), gen(m, env, k, n))
    case Fl.Code.test{+r, +a, +b, +h, +m}:
      gen.or(Sl.Code.gen(h, env, k, n), Sl.Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ch, cm}, +ch => +cm => a => b => and.two(ch, cm, a, b), gen(h, env, k, n), gen(m, env, k, n))
    case Fl.Code.len{+a, +h, +m}:
      gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Size.ins(Sl.Atom.exp(env, a), Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), +ch => +cm => a => b => and.two(cm, ch, b, a), gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), gen(m, env, k, 1n+n))
    case Fl.Code.at{+a, +x, +i, +h, +m}:
      gen.with(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Sl.Row.most(), d => d, +d => a2 => a2, gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), +ch => +cm => a1 => b => look(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}, and.two(cm, ch, b, a1)), gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), gen(m, env, k, 1n+n)))
    case Fl.Code.put{+a, +x, +i, +v, +h, +m}:
      gen.with(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Fl.Put.room(), d => d, +d => a2 => a2, gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Sl.Code.gen(m, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), +ch => +cm => a1 => b => write(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}, and.two(cm, ch, b, a1)), gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), gen(m, env, k, 1n+n)))
    case Fl.Code.num{+t, +a, +h, +m}:
      atom(a, env, n, +e => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(h, env2, k, n2), Sl.Code.gen(m, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), ch, cm}),
        +e => +env2 => +n2 => gen.or(Sl.Code.gen(h, env2, k, n2), Sl.Code.gen(m, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), ch, cm}, +ch => +cm => a => b => and.two(ch, cm, a, b), gen(h, env2, k, n2), gen(m, env2, k, n2)))
    case Fl.Code.arm{+a, +j, +r, +h, +o, +m}:
      gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, a), n, env, env2 => n2 => Sl.Code.gen(h, env2, k, n2)), Sl.Code.gen(o, env, k, n), Sl.Code.gen(m, env, k, n), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), ch, co, cm), +ch => +co => +cm => +x => +y => +z => arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), ch, co, cm, x, y, z),
        arm(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, a), n, env, env2 => n2 => Sl.Code.gen(h, env2, k, n2), +env2 => +n2 => gen(h, env2, k, n2)), gen(o, env, k, n), gen(m, env, k, n))
    case Fl.Code.ret{+a}:
      give(Sl.Ins.give(Sl.Atom.exp(env, a), k), 0n, {==})
    case Fl.Code.eval{+a}:
      give(Sl.Ins.eval(Sl.Atom.exp(env, a), k), 0n, {==})
    case Fl.Code.app{+d, +f, +x}:
      give(Sl.Ins.app(d, Sl.Atom.exp(env, f), Sl.Atom.exp(env, x), k), 0n, ins.app(d, Sl.Atom.exp(env, f), Sl.Atom.exp(env, x), k))
    case Fl.Code.apply{+t, +f, +p}:
      give(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(t)}, [Sl.Atom.exp(env, f), Sl.Atom.exp(env, p), k]}, 0n, {==})
    case Fl.Code.jump{+f, +as}:
      give(Nt.Ins.jump{f, Sl.Atom.exps.then(env, as, [k])}, 0n, {==})
    case Fl.Code.min{+a, +b}:
      give(Nt.Ins.call{Sl.Rt.min(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{n}, k)}}, 0n, {==})
    case Fl.Code.stuck{}:
      give(Sl.Ins.stuck(), 0n, {==})

# The functions
# -------------

def F(f: Nt.Fun) -> Data:
  match f:
    case Nt.Fun{_, _, c}:
      A(c)

def fun.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +h: A(c)) -> F(Sl.Fun.of(m, f, n, c)):
  match m:
    case 0n:
      h
    case 1n+_:
      h

def gen.fun(-g: Sl.Gen, +f: Nt.Fn, +n: Nat, h: G(g)) -> F(Sl.Gen.fun(g, f, n)):
  (+c, h1) = h
  (+m, h2) = h1
  (e, a) = h2
  %Equal.sym(Sl.Gen, g, Sl.Gen{c, m}, e) : F(Sl.Gen.fun(_, f, n))
  fun.of(m, f, n, c, a)

def block(b: Fl.Block) -> F(Sl.Block.fun(b)):
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.fun(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n, gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n))
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      gen.fun(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d), gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d)))
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      gen.fun(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n, gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n))
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      gen.fun(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n, gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n))

def fast(b: Fl.Block) -> F(Sl.Fun.fast(b)):
  match b:
    case Fl.Block{+f, _, +n, +c}:
      gen.fun(Sl.Gen.or(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, 1n+n,
        gen.or(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j), +i => +j => a => b => K.and.i(asks(i), Bool.and(asks(j), True{}), a, K.and.i(asks(j), True{}, b, {==})), gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 2n+n)))

def walk(t: Sl.Walk, +b: Fl.Block) -> F(Sl.Fun.walk(t, b)):
  match t:
    case Sl.Walk.new{_, _}:
      fast(b)
    case Sl.Walk.size{_, _}:
      block(b)
    case Sl.Walk.get{_, _}:
      block(b)
    case Sl.Walk.set{_, _}:
      block(b)
    case Sl.Walk.none{}:
      block(b)

def push(f: Nt.Fun, +fs: List<&2, Nt.Fun>, h: F(f), k: All(fs)) -> All(Con{f, fs}):
  match f h:
    case Nt.Fun{_, _, +c} h0:
      K.and.i(asks(c), Each(fs), h0, k)

# LEMMA
def each(bs: List<&2, Fl.Block>) -> All(Sl.Blocks.each(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      push(Sl.Block.fun(b), Sl.Blocks.each(rest), block(b), each(rest))

def walks(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> All(Sl.Funs.walk(bs, h, all)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      push(Sl.Fun.walk(Sl.Walk.of(h, all, b), b), Sl.Funs.walk(rest, h, all), walk(Sl.Walk.of(h, all, b), b), walks(rest, h, all))

def sel.if(b: Bool, +bs: List<&2, Fl.Block>) -> All(Sl.Funs.if(b, bs)):
  match b:
    case True{}:
      walks(bs, Sl.Blocks.home(bs), bs)
    case False{}:
      each(bs)

# LEMMA
def sel(+bs: List<&2, Fl.Block>) -> All(Sl.Blocks.sel(bs)):
  sel.if(Sl.Blocks.are_open(bs), bs)
