# roles: the test of the runtime needs only names and sizes
# =========================================================
#
# Runs of valid_base.bend looks 49 functions up in the runtime of a role, and the kernel would make that runtime again for each. LEMMA runs: the test says the
# same of any functions with the same names and sizes. FACT plain: it holds for the runtime of the ordinary program.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/valid.bend as V
import ./valid_deep.bend as D
import ./valid_need.bend as N
import ./valid_role.bend as R
import ./valid_base.bend as Ba

def Fs() -> Data:
  List<&2, Nt.Fun>

def Ds() -> Data:
  List<&2, Nat>

# the three parts of are.same for one function
def eq.name(+f: Nt.Fn, +g: Nt.Fn, +n: Nat, +m: Nat, +r: Fs(), +s: Fs(), +e: V.T((Nt.Fn.is_eq(f, g) && Nat.is_eq(n, m)) && R.are.same(r, s))) -> {f == g : Nt.Fn}:
  Same.fn.eq(f, g, K.and.l(Nt.Fn.is_eq(f, g), Nat.is_eq(n, m), K.and.l(Nt.Fn.is_eq(f, g) && Nat.is_eq(n, m), R.are.same(r, s), e)))

def eq.size(+f: Nt.Fn, +g: Nt.Fn, +n: Nat, +m: Nat, +r: Fs(), +s: Fs(), +e: V.T((Nt.Fn.is_eq(f, g) && Nat.is_eq(n, m)) && R.are.same(r, s))) -> {n == m : Nat}:
  K.eq.nat(n, m, K.and.r(Nt.Fn.is_eq(f, g), Nat.is_eq(n, m), K.and.l(Nt.Fn.is_eq(f, g) && Nat.is_eq(n, m), R.are.same(r, s), e)))

def eq.rest(+f: Nt.Fn, +g: Nt.Fn, +n: Nat, +m: Nat, +r: Fs(), +s: Fs(), +e: V.T((Nt.Fn.is_eq(f, g) && Nat.is_eq(n, m)) && R.are.same(r, s))) -> V.T(R.are.same(r, s)):
  K.and.r(Nt.Fn.is_eq(f, g) && Nat.is_eq(n, m), R.are.same(r, s), e)

# One test after the other
# ------------------------

def code.if(ok: Bool, +c: Nt.Ins, +d: Nt.Ins) -> {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(ok, c)) == Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(ok, d)) : Bool}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def Hit(hit: Bool, +n: Nat, +c: Nt.Ins, +g: Nt.Fn, +r: Fs(), +x: Nt.Fn, +k: Nat) -> Bool:
  Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(hit, Nt.Fun{g, n, c}, u => Nt.Fun.find(r, x)), k))

def hit(b: Bool, +g: Nt.Fn, +n: Nat, +c: Nt.Ins, +d: Nt.Ins, +r: Fs(), +s: Fs(), +x: Nt.Fn, +k: Nat, ih: {Nt.Fun.is_in(r, x, k) == Nt.Fun.is_in(s, x, k) : Bool}) -> {Hit(b, n, c, g, r, x, k) == Hit(b, n, d, g, s, x, k) : Bool}:
  match b:
    case True{}: code.if(Nat.is_eq(n, k), c, d)
    case False{}: ih

def in.same(fs: Fs(), gs: Fs(), +x: Nt.Fn, +k: Nat, +e: V.T(R.are.same(fs, gs))) -> {Nt.Fun.is_in(fs, x, k) == Nt.Fun.is_in(gs, x, k) : Bool}:
  match fs gs e:
    case Nil{} Nil{} _: {==}
    case Con{Nt.Fun{+f, +n, +c}, +r} Con{Nt.Fun{+g, +m, +d}, +s} +e:
      %eq.name(f, g, n, m, r, s, e) : {Nt.Fun.is_in(Con{Nt.Fun{f, n, c}, r}, x, k) == Nt.Fun.is_in(Con{Nt.Fun{_, m, d}, s}, x, k) : Bool}
      %eq.size(f, g, n, m, r, s, e) : {Nt.Fun.is_in(Con{Nt.Fun{f, n, c}, r}, x, k) == Nt.Fun.is_in(Con{Nt.Fun{f, _, d}, s}, x, k) : Bool}
      hit(Nt.Fn.is_eq(f, x), f, n, c, d, r, s, x, k, in.same(r, s, x, k, eq.rest(f, g, n, m, r, s, e)))
    case Nil{} Con{Nt.Fun{+g, +m, +d}, +s} e: K.ff({Nt.Fun.is_in(Nil{}, x, k) == Nt.Fun.is_in(Con{Nt.Fun{g, m, d}, s}, x, k) : Bool}, e)
    case Con{Nt.Fun{+f, +n, +c}, +r} Nil{} e: K.ff({Nt.Fun.is_in(Con{Nt.Fun{f, n, c}, r}, x, k) == Nt.Fun.is_in(Nil{}, x, k) : Bool}, e)

def takes.same(fs: Fs(), gs: Fs(), +k: Nat, +e: V.T(R.are.same(fs, gs))) -> {Nt.Fun.any_takes(fs, k) == Nt.Fun.any_takes(gs, k) : Bool}:
  match fs gs e:
    case Nil{} Nil{} _: {==}
    case Con{Nt.Fun{+f, +n, +c}, +r} Con{Nt.Fun{+g, +m, +d}, +s} +e:
      %eq.size(f, g, n, m, r, s, e) : {Nt.Fun.any_takes(Con{Nt.Fun{f, n, c}, r}, k) == Nt.Fun.any_takes(Con{Nt.Fun{g, _, d}, s}, k) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(Nat.is_le(k, n), x), Nt.Fun.any_takes(r, k), Nt.Fun.any_takes(s, k), takes.same(r, s, k, eq.rest(f, g, n, m, r, s, e)))
    case Nil{} Con{Nt.Fun{+g, +m, +d}, +s} e: K.ff({False{} == Nt.Fun.any_takes(Con{Nt.Fun{g, m, d}, s}, k) : Bool}, e)
    case Con{Nt.Fun{+f, +n, +c}, +r} Nil{} e: K.ff({Nt.Fun.any_takes(Con{Nt.Fun{f, n, c}, r}, k) == False{} : Bool}, e)

def these.same(fs: Fs(), gs: Fs(), es: Ds(), +ds: Ds(), +e: V.T(R.are.same(fs, gs))) -> {D.are.these(fs, es, ds) == D.are.these(gs, es, ds) : Bool}:
  match fs gs es e:
    case Nil{} Nil{} _ _: {==}
    case Con{Nt.Fun{+f, +n, +c}, +r} Con{Nt.Fun{+g, +m, +d}, +s} Con{+x, +xs} +e:
      %eq.name(f, g, n, m, r, s, e) : {D.are.these(Con{Nt.Fun{f, n, c}, r}, Con{x, xs}, ds) == D.are.these(Con{Nt.Fun{_, m, d}, s}, Con{x, xs}, ds) : Bool}
      Equal.cong(Bool, Bool, y => Nat.is_eq(Nt.Fn.depth(f, ds), x) && y, D.are.these(r, xs, ds), D.are.these(s, xs, ds), these.same(r, s, xs, ds, eq.rest(f, g, n, m, r, s, e)))
    case Con{Nt.Fun{_, _, _}, _} Con{Nt.Fun{_, _, _}, _} Nil{} _: {==}
    case Nil{} Con{Nt.Fun{+g, +m, +d}, +s} +es e: K.ff({D.are.these(Nil{}, es, ds) == D.are.these(Con{Nt.Fun{g, m, d}, s}, es, ds) : Bool}, e)
    case Con{Nt.Fun{+f, +n, +c}, +r} Nil{} +es e: K.ff({D.are.these(Con{Nt.Fun{f, n, c}, r}, es, ds) == D.are.these(Nil{}, es, ds) : Bool}, e)

def len.same(fs: Fs(), gs: Fs(), +e: V.T(R.are.same(fs, gs))) -> {R.Len(fs) == R.Len(gs) : Nat}:
  match fs gs e:
    case Nil{} Nil{} _: {==}
    case Con{Nt.Fun{+f, +n, +c}, +r} Con{Nt.Fun{+g, +m, +d}, +s} +e:
      Equal.cong(Nat, Nat, x => 1n+x, R.Len(r), R.Len(s), len.same(r, s, eq.rest(f, g, n, m, r, s, e)))
    case Nil{} Con{Nt.Fun{+g, +m, +d}, +s} e: K.ff({0n == R.Len(Con{Nt.Fun{g, m, d}, s}) : Nat}, e)
    case Con{Nt.Fun{+f, +n, +c}, +r} Nil{} e: K.ff({R.Len(Con{Nt.Fun{f, n, c}, r}) == 0n : Nat}, e)

def sig.same(t: N.Sig, +fs: Fs(), +gs: Fs(), +ds: Ds(), +e: V.T(R.are.same(fs, gs))) -> {Ba.Sig.test(t, fs, ds) == Ba.Sig.test(t, gs, ds) : Bool}:
  match t:
    case N.Sig{+u, +m, +x}:
      Equal.cong(Bool, Bool, y => y && Nat.is_eq(Nt.Fn.depth(Nt.Fn.rt{u}, ds), x), Nt.Fun.is_in(fs, Nt.Fn.rt{u}, m), Nt.Fun.is_in(gs, Nt.Fn.rt{u}, m), in.same(fs, gs, Nt.Fn.rt{u}, m, e))
    case N.Def{_, _}: {==}

def sigs.same(ts: N.Sigs(), +fs: Fs(), +gs: Fs(), +ds: Ds(), +e: V.T(R.are.same(fs, gs))) -> {Ba.Sigs.test(ts, fs, ds) == Ba.Sigs.test(ts, gs, ds) : Bool}:
  match ts:
    case Nil{}: {==}
    case Con{+t, +rest}:
      %sig.same(t, fs, gs, ds, e) : {Ba.Sigs.test(Con{t, rest}, fs, ds) == (_ && Ba.Sigs.test(rest, gs, ds)) : Bool}
      Equal.cong(Bool, Bool, y => Ba.Sig.test(t, fs, ds) && y, Ba.Sigs.test(rest, fs, ds), Ba.Sigs.test(rest, gs, ds), sigs.same(rest, fs, gs, ds, e))

# The test
# --------

# the six parts, as values: the kernel does not run them here
def All6(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, n: Nat) -> Bool:
  a && b && c && d && e && Nat.is_eq(n, 127n)

# LEMMA
def runs(+fs: Fs(), +gs: Fs(), +ds: Ds(), +e: V.T(R.are.same(fs, gs)), h: V.T(Ba.Runs(fs, ds))) -> V.T(Ba.Runs(gs, ds)):
  %sigs.same(Ba.Low(), fs, gs, ds, e) : V.T(All6(_, Nt.Fun.any_takes(gs, N.Goto.most()), Nt.Fun.is_in(gs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n), Nt.Fun.is_in(gs, Nt.Fn.rt{Rt.Rt.run()}, 2n), D.are.these(gs, R.First(), ds), R.Len(gs)))
  %takes.same(fs, gs, N.Goto.most(), e) : V.T(All6(Ba.Sigs.test(Ba.Low(), fs, ds), _, Nt.Fun.is_in(gs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n), Nt.Fun.is_in(gs, Nt.Fn.rt{Rt.Rt.run()}, 2n), D.are.these(gs, R.First(), ds), R.Len(gs)))
  %in.same(fs, gs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, e) : V.T(All6(Ba.Sigs.test(Ba.Low(), fs, ds), Nt.Fun.any_takes(fs, N.Goto.most()), _, Nt.Fun.is_in(gs, Nt.Fn.rt{Rt.Rt.run()}, 2n), D.are.these(gs, R.First(), ds), R.Len(gs)))
  %in.same(fs, gs, Nt.Fn.rt{Rt.Rt.run()}, 2n, e) : V.T(All6(Ba.Sigs.test(Ba.Low(), fs, ds), Nt.Fun.any_takes(fs, N.Goto.most()), Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n), _, D.are.these(gs, R.First(), ds), R.Len(gs)))
  %these.same(fs, gs, R.First(), ds, e) : V.T(All6(Ba.Sigs.test(Ba.Low(), fs, ds), Nt.Fun.any_takes(fs, N.Goto.most()), Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n), Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n), _, R.Len(gs)))
  %len.same(fs, gs, e) : V.T(All6(Ba.Sigs.test(Ba.Low(), fs, ds), Nt.Fun.any_takes(fs, N.Goto.most()), Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n), Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n), D.are.these(fs, R.First(), ds), _))
  h

# FACT
def plain(+z: Rt.Layout, +ss: Fs(), +es: Ds()) -> V.T(Ba.Runs(Rt.Runtime.funs.of(z), R.Deep(ss, es))):
  {==}
