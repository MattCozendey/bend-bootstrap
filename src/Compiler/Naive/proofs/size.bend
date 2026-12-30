# Naive: the size of what a code captures
# =======================================
#
# Each variable that the code of a term needs occurs in the term. So Eval's term,
# with the values put in, has room for each value that the code captures (vars).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./nodes.bend as N
import ./mask.bend as Mk
import ../../../Shared/proofs/lin.bend as Li

def sz(t: Bk.Term) -> Nat:
  Pg.Term.size(t)

def szs(e: List<&2, Bk.Term>) -> List<&2, Nat>:
  match e:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Con{sz(x), szs(r)}

# Sums over a mask
# ----------------

# the size of the first variable; one with no binder is a node
def hz(zs: List<&2, Nat>) -> Nat:
  match zs:
    case Nil{}:
      1n
    case Con{z, _}:
      z

def tz(zs: List<&2, Nat>) -> List<&2, Nat>:
  match zs:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def bz(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      n
    case False{}:
      0n

# the sizes of the variables that s has
def msum(s: List<&2, Bool>, +zs: List<&2, Nat>) -> Nat:
  match s:
    case Nil{}:
      0n
    case Con{b, r}:
      Nat.add(bz(b, hz(zs)), msum(r, tz(zs)))

def nz(i: Nat, zs: List<&2, Nat>) -> Nat:
  match i:
    case 0n:
      hz(zs)
    case 1n+j:
      nz(j, tz(zs))

def le.refl(a: Nat) -> Li.Le(a, a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      le.refl(p)

def le.trans(+a: Nat, +b: Nat, +c: Nat, p: Li.Le(a, b), q: Li.Le(b, c)) -> Li.Le(a, c):
  Li.le.of(a, c, Li.d.trans(a, b, c, Li.d.of(a, b, p), Li.d.of(b, c, q)))

def le.eq(-a: Nat, +b: Nat, e: {a == b : Nat}) -> Li.Le(a, b):
  %Equal.sym(Nat, a, b, e) : Li.Le(_, b)
  le.refl(b)

def le.add2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, p: Li.Le(a, b), q: Li.Le(c, d)) -> Li.Le(Nat.add(a, c), Nat.add(b, d)):
  Li.lin([a, b, c, d], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (p, q, {==}))

def bz.or(x: Bool, y: Bool, +n: Nat) -> Li.Le(bz(Bool.or(x, y), n), Nat.add(bz(x, n), bz(y, n))):
  match x y:
    case True{} True{}:
      Li.le.add(n, n)
    case True{} False{}:
      Li.le.add(n, 0n)
    case False{} True{}:
      le.refl(n)
    case False{} False{}:
      {==}

def sum.or(a: List<&2, Bool>, b: List<&2, Bool>, +zs: List<&2, Nat>) -> Li.Le(msum(Nv.Mask.or(a, b), zs), Nat.add(msum(a, zs), msum(b, zs))):
  match a b:
    case Nil{} +b0:
      le.refl(msum(b0, zs))
    case Con{+x, +r} Nil{}:
      Li.le.add(msum(Con{x, r}, zs), 0n)
    case Con{+x, +r} Con{+y, +t}:
      +h = hz(zs)
      +w = tz(zs)
      Li.lin([bz(Bool.or(x, y), h), bz(x, h), bz(y, h), msum(Nv.Mask.or(r, t), w), msum(r, w), msum(t, w)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}, {==}, (bz.or(x, y, h), sum.or(r, t, w), {==}))

# n is room for the variables of s
def Rm(+s: List<&2, Bool>, +zs: List<&2, Nat>, -n: Nat) -> Data:
  Li.Le(msum(s, zs), n)

def rm.or(+a: List<&2, Bool>, +b: List<&2, Bool>, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(a, zs, n), hb: Rm(b, zs, m)) -> Rm(Nv.Mask.or(a, b), zs, Nat.add(n, m)):
  le.trans(msum(Nv.Mask.or(a, b), zs), Nat.add(msum(a, zs), msum(b, zs)), Nat.add(n, m), sum.or(a, b, zs), le.add2(msum(a, zs), n, msum(b, zs), m, ha, hb))

def rm.l(+s: List<&2, Bool>, +zs: List<&2, Nat>, +n: Nat, +m: Nat, h: Rm(s, zs, n)) -> Rm(s, zs, Nat.add(n, m)):
  le.trans(msum(s, zs), n, Nat.add(n, m), h, Li.le.add(n, m))

def rm.r(+s: List<&2, Bool>, +zs: List<&2, Nat>, +n: Nat, +m: Nat, h: Rm(s, zs, m)) -> Rm(s, zs, Nat.add(n, m)):
  Li.lin([msum(s, zs), n, m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (h, {==}))

# a variable of size 0
def rm.tail(s: List<&2, Bool>, -zs: List<&2, Nat>, -n: Nat, h: Rm(s, Con{0n, zs}, n)) -> Rm(Nv.Mask.tail(s), zs, n):
  match s:
    case Nil{}:
      h
    case Con{True{}, _}:
      h
    case Con{False{}, _}:
      h

def one.nz(i: Nat, +zs: List<&2, Nat>) -> {msum(Nv.Mask.one(i), zs) == nz(i, zs) : Nat}:
  match i:
    case 0n:
      K.add_zero(hz(zs))
    case 1n+j:
      one.nz(j, tz(zs))

def rm.one(+i: Nat, +zs: List<&2, Nat>, -n: Nat, h: Li.Le(nz(i, zs), n)) -> Rm(Nv.Mask.one(i), zs, n):
  %Equal.sym(Nat, msum(Nv.Mask.one(i), zs), nz(i, zs), one.nz(i, zs)) : Li.Le(_, n)
  h

# Codes
# -----

def rm.leaf(+ds: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, +o: Nv.Out, -zs: List<&2, Nat>, -n: Nat, h: Rm(N.ms(o), zs, n)) -> Rm(N.ms(Nv.Out.leaf(ds, me, o)), zs, n):
  %Mk.ms.leaf(ds, me, o) : Rm(_, zs, n)
  h

def rm.fun(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -dead: Bool, -s: List<&2, Bool>, -c: Cd.Code, -zs: List<&2, Nat>, -n: Nat, h: Rm(s, zs, n)) -> Rm(N.ms(Nv.Fun.out(ds, me, dead, s, c)), zs, n):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{_, _} _:
      h

def rm.var(+i: Nat, +zs: List<&2, Nat>, t: Maybe<&2, Bool>, +n: Nat, h: Li.Le(nz(i, zs), n)) -> Rm(N.ms(Nv.Var.out(i, t)), zs, n):
  match t:
    case Some{False{}}:
      rm.one(i, zs, n, h)
    case Some{True{}}:
      rm.one(i, zs, n, h)
    case None{}:
      Li.le.zero(n)

def rm.ref(-k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>, -zs: List<&2, Nat>, +n: Nat) -> Rm(N.ms(Nv.Ref.out(k, g)), zs, n):
  match g:
    case Some{Nv.Sig.fun{_}}:
      Li.le.zero(n)
    case Some{Nv.Sig.run{}}:
      Li.le.zero(n)
    case None{}:
      Li.le.zero(n)

def rm.ann(x: Nv.Out, -zs: List<&2, Nat>, -n: Nat, h: Rm(N.ms(x), zs, n)) -> Rm(N.ms(Nv.Ann.out(x)), zs, n):
  match x:
    case Nv.Out{_, _, _, _, _}:
      h

def sw(+a: Nat, +n: Nat, +m: Nat, h: Li.Le(a, Nat.add(m, n))) -> Li.Le(a, Nat.add(n, m)):
  Li.lin([a, n, m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (h, {==}))

def rm.let.d(has: Bool, +sf: List<&2, Bool>, -cf: Cd.Code, +sv: List<&2, Bool>, -rv: Cd.Code, +zs: List<&2, Nat>, +n: Nat, +m: Nat, hv: Rm(sv, zs, n), +hf: Rm(sf, Con{0n, zs}, m)) -> Rm(N.ms(Nv.Let.dead(has, sf, cf, sv, rv)), zs, Nat.add(n, m)):
  match has:
    case True{}:
      sw(msum(Nv.Mask.or(Nv.Mask.tail(sf), sv), zs), n, m, rm.or(Nv.Mask.tail(sf), sv, zs, m, n, rm.tail(sf, zs, m, hf), hv))
    case False{}:
      rm.r(Nv.Mask.tail(sf), zs, n, m, rm.tail(sf, zs, m, hf))

def rm.let(q: Bk.Quan, v: Nv.Out, f: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, hv: Rm(N.ms(v), zs, n), hf: Rm(N.ms(f), Con{0n, zs}, m)) -> Rm(N.ms(Nv.Let.out(q, v, f)), zs, Nat.add(n, m)):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, rv, _, _} Nv.Out{+sf, cf, _, _, _}:
      rm.let.d(Nv.Mask.head(sf), sf, cf, sv, rv, zs, n, m, hv, hf)
    case Bk.Quan.Q1{} Nv.Out{+sv, _, _, _, _} Nv.Out{+sf, _, _, _, _}:
      sw(msum(Nv.Mask.or(Nv.Mask.tail(sf), sv), zs), n, m, rm.or(Nv.Mask.tail(sf), sv, zs, m, n, rm.tail(sf, zs, m, hf), hv))
    case Bk.Quan.Q2{} Nv.Out{+sv, _, _, _, _} Nv.Out{+sf, _, _, _, _}:
      sw(msum(Nv.Mask.or(Nv.Mask.tail(sf), sv), zs), n, m, rm.or(Nv.Mask.tail(sf), sv, zs, m, n, rm.tail(sf, zs, m, hf), hv))

def rm.min(a: Nv.Out, b: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(N.ms(a), zs, n), hb: Rm(N.ms(b), zs, m)) -> Rm(N.ms(Nv.Min.out(a, b)), zs, Nat.add(n, m)):
  match a b:
    case Nv.Out{+sa, _, _, _, _} Nv.Out{+sb, _, _, _, _}:
      rm.or(sa, sb, zs, n, m, ha, hb)

def rm.rwt(a: Nv.Out, b: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(N.ms(a), zs, n), hb: Rm(N.ms(b), zs, m)) -> Rm(N.ms(Nv.Rwt.out(a, b)), zs, Nat.add(n, m)):
  match a b:
    case Nv.Out{+sa, _, _, _, _} Nv.Out{+sb, _, _, _, _}:
      rm.or(sa, sb, zs, n, m, ha, hb)

def rm.tup.of(c: Maybe<&2, Cd.Val>, -q: Bk.Quan, +sa: List<&2, Bool>, -ca: Cd.Code, -ra: Cd.Code, +sb: List<&2, Bool>, -cb: Cd.Code, -rb: Cd.Code, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(sa, zs, n), hb: Rm(sb, zs, m)) ->
  Rm(N.ms(Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb)), zs, Nat.add(n, m)):
  match c:
    case Some{_}:
      Li.le.zero(Nat.add(n, m))
    case None{}:
      rm.or(sa, sb, zs, n, m, ha, hb)

def rm.tup(+q: Bk.Quan, a: Nv.Out, b: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(N.ms(a), zs, n), hb: Rm(N.ms(b), zs, m)) -> Rm(N.ms(Nv.Tup.out(q, a, b)), zs, Nat.add(n, m)):
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      rm.tup.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, zs, n, m, ha, hb)

def rm.lam(+me: Maybe<&2, List<&2, Word(8n)>>, ds: List<&2, Nv.Pend>, -q: Bk.Quan, b: Nv.Out, -zs: List<&2, Nat>, -n: Nat, h: Rm(N.ms(b), Con{0n, zs}, n)) -> Rm(N.ms(Nv.Lam.out(me, ds, q, b)), zs, n):
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      rm.fun(ds, me, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ds), s, c), zs, n, rm.tail(s, zs, n, h))

def rm.prj(+me: Maybe<&2, List<&2, Word(8n)>>, ds: List<&2, Nv.Pend>, b: Nv.Out, -zs: List<&2, Nat>, -n: Nat, h: Rm(N.ms(b), zs, n)) -> Rm(N.ms(Nv.Prj.out(me, ds, b)), zs, n):
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      rm.fun(ds, me, False{}, s, Nv.Prj.code(Nv.Pend.some(ds), c), zs, n, h)

def rm.needs(o: Nv.Mode, +sh: List<&2, Bool>, +sm: List<&2, Bool>, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(sh, zs, n), hb: Rm(sm, zs, m)) -> Rm(Nv.Mat.needs(o, sh, sm), zs, Nat.add(n, m)):
  match o:
    case Nv.Mode.one{}:
      rm.or(sh, sm, zs, n, m, ha, hb)
    case Nv.Mode.two{}:
      rm.or(sh, sm, zs, n, m, ha, hb)
    case Nv.Mode.case{_}:
      rm.or(sh, sm, zs, n, m, ha, hb)
    case Nv.Mode.unit{}:
      rm.l(sh, zs, n, m, ha)
    case Nv.Mode.none{}:
      Li.le.zero(Nat.add(n, m))

def rm.mat(+me: Maybe<&2, List<&2, Word(8n)>>, ds: List<&2, Nv.Pend>, +o: Nv.Mode, -k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(N.ms(a), zs, n), hb: Rm(N.ms(b), zs, m)) -> Rm(N.ms(Nv.Mat.out(me, ds, o, k, a, b)), zs, Nat.add(n, m)):
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      rm.fun(ds, me, False{}, Nv.Mat.needs(o, sa, sb), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sa, ca, sb, cb), zs, Nat.add(n, m), rm.needs(o, sa, sb, zs, n, m, ha, hb))

def rm.run.p(p: Nv.Spine, -dead: Bool, +sf: List<&2, Bool>, -cf: Cd.Code, -af: Cd.Code, +sx: List<&2, Bool>, -x: Cd.Code, +zs: List<&2, Nat>, +n: Nat, +m: Nat, hf: Rm(sf, zs, n), hx: Rm(sx, zs, m)) -> Rm(N.ms(Nv.Call.run.out(dead, p, sf, cf, af, sx, x)), zs, Nat.add(n, m)):
  match p:
    case Nv.Spine.of{_, _, 1n+_}:
      rm.or(sf, sx, zs, n, m, hf, hx)
    case Nv.Spine.of{_, _, 0n}:
      rm.or(sf, sx, zs, n, m, hf, hx)
    case Nv.Spine.none{}:
      rm.or(sf, sx, zs, n, m, hf, hx)

def rm.run(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, +dead: Bool, f: Nv.Out, x: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, hf: Rm(N.ms(f), zs, n), hx: Rm(N.ms(x), zs, m)) -> Rm(N.ms(Nv.App.out(me, Nv.Call.run{}, dead, ds, f, x)), zs, Nat.add(n, m)):
  match f x:
    case Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      rm.leaf(ds, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), zs, Nat.add(n, m), rm.run.p(p, dead, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), zs, n, m, hf, hx))

def rm.arg(+me: Maybe<&2, List<&2, Word(8n)>>, t: Maybe<&2, Bool>, +v: Nat, +ds: List<&2, Nv.Pend>, +dead: Bool, f: Nv.Out, x: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, hf: Rm(N.ms(f), zs, n), hx: Li.Le(nz(v, zs), m)) -> Rm(N.ms(Nv.App.out(me, Mk.cva(v, t), dead, ds, f, x)), zs, Nat.add(n, m)):
  match t f:
    case Some{+b} Nv.Out{+s, +c, _, _, _}:
      %Mk.ms.arg(ds, me, Nv.Mask.or(s, Nv.Mask.one(v)), Nv.Call.arg.code(me, Some{v}, dead, s, b, ds, c)) : Rm(_, zs, Nat.add(n, m))
      rm.or(s, Nv.Mask.one(v), zs, n, m, hf, rm.one(v, zs, m, hx))
    case None{} Nv.Out{+s, +c, _, _, _}:
      %Mk.ms.arg(ds, me, s, Nv.Call.arg.code(me, None{}, dead, s, True{}, ds, c)) : Rm(_, zs, Nat.add(n, m))
      rm.l(s, zs, n, m, hf)

# Terms
# -----

def pad(d: Nat, zs: List<&2, Nat>) -> List<&2, Nat>:
  match d:
    case 0n:
      zs
    case 1n+p:
      Con{0n, pad(p, zs)}

def add.eq(-a: Nat, -b: Nat, -c: Nat, -d: Nat, p: {a == b : Nat}, q: {c == d : Nat}) -> {Nat.add(a, c) == Nat.add(b, d) : Nat}:
  %p : {Nat.add(a, c) == Nat.add(_, d) : Nat}
  %q : {Nat.add(a, c) == Nat.add(a, _) : Nat}
  {==}

def suc(-a: Nat, -b: Nat, p: {a == b : Nat}) -> {1n+a == 1n+b : Nat}:
  Equal.cong(Nat, Nat, n => 1n+n, a, b, p)

def shift.sz(t: Bk.Term, +d: Nat, +c: Nat) -> {sz(El.Term.shift(t, d, c)) == sz(t) : Nat}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      suc(Nat.add(sz(El.Term.shift(x, d, c)), sz(El.Term.shift(T, d, c))), Nat.add(sz(x), sz(T)), add.eq(sz(El.Term.shift(x, d, c)), sz(x), sz(El.Term.shift(T, d, c)), sz(T), shift.sz(x, d, c), shift.sz(T, d, c)))
    case Bk.Term.Let{+q, +v, +f}:
      suc(Nat.add(sz(El.Term.shift(v, d, c)), sz(El.Term.shift(f, d, 1n+c))), Nat.add(sz(v), sz(f)), add.eq(sz(El.Term.shift(v, d, c)), sz(v), sz(El.Term.shift(f, d, 1n+c)), sz(f), shift.sz(v, d, c), shift.sz(f, d, 1n+c)))
    case Bk.Term.Typ{+q}:
      suc(sz(El.Term.shift(q, d, c)), sz(q), shift.sz(q, d, c))
    case Bk.Term.Min{+a, +b}:
      suc(Nat.add(sz(El.Term.shift(a, d, c)), sz(El.Term.shift(b, d, c))), Nat.add(sz(a), sz(b)), add.eq(sz(El.Term.shift(a, d, c)), sz(a), sz(El.Term.shift(b, d, c)), sz(b), shift.sz(a, d, c), shift.sz(b, d, c)))
    case Bk.Term.All{+q, +A, +B}:
      suc(Nat.add(sz(El.Term.shift(A, d, c)), sz(El.Term.shift(B, d, 1n+c))), Nat.add(sz(A), sz(B)), add.eq(sz(El.Term.shift(A, d, c)), sz(A), sz(El.Term.shift(B, d, 1n+c)), sz(B), shift.sz(A, d, c), shift.sz(B, d, 1n+c)))
    case Bk.Term.Lam{+q, +f}:
      suc(sz(El.Term.shift(f, d, 1n+c)), sz(f), shift.sz(f, d, 1n+c))
    case Bk.Term.App{+q, +f, +x}:
      suc(Nat.add(sz(El.Term.shift(f, d, c)), sz(El.Term.shift(x, d, c))), Nat.add(sz(f), sz(x)), add.eq(sz(El.Term.shift(f, d, c)), sz(f), sz(El.Term.shift(x, d, c)), sz(x), shift.sz(f, d, c), shift.sz(x, d, c)))
    case Bk.Term.Sig{+q, +A, +B}:
      suc(Nat.add(sz(El.Term.shift(A, d, c)), sz(El.Term.shift(B, d, 1n+c))), Nat.add(sz(A), sz(B)), add.eq(sz(El.Term.shift(A, d, c)), sz(A), sz(El.Term.shift(B, d, 1n+c)), sz(B), shift.sz(A, d, c), shift.sz(B, d, 1n+c)))
    case Bk.Term.Tup{+q, +a, +b}:
      suc(Nat.add(sz(El.Term.shift(a, d, c)), sz(El.Term.shift(b, d, c))), Nat.add(sz(a), sz(b)), add.eq(sz(El.Term.shift(a, d, c)), sz(a), sz(El.Term.shift(b, d, c)), sz(b), shift.sz(a, d, c), shift.sz(b, d, c)))
    case Bk.Term.Prj{+h}:
      suc(sz(El.Term.shift(h, d, c)), sz(h), shift.sz(h, d, c))
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      suc(Nat.add(sz(El.Term.shift(h, d, c)), sz(El.Term.shift(m, d, c))), Nat.add(sz(h), sz(m)), add.eq(sz(El.Term.shift(h, d, c)), sz(h), sz(El.Term.shift(m, d, c)), sz(m), shift.sz(h, d, c), shift.sz(m, d, c)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      suc(Nat.add(sz(El.Term.shift(a, d, c)), Nat.add(sz(El.Term.shift(b, d, c)), sz(El.Term.shift(T, d, c)))), Nat.add(sz(a), Nat.add(sz(b), sz(T))), add.eq(sz(El.Term.shift(a, d, c)), sz(a), Nat.add(sz(El.Term.shift(b, d, c)), sz(El.Term.shift(T, d, c))), Nat.add(sz(b), sz(T)), shift.sz(a, d, c), add.eq(sz(El.Term.shift(b, d, c)), sz(b), sz(El.Term.shift(T, d, c)), sz(T), shift.sz(b, d, c), shift.sz(T, d, c))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      suc(Nat.add(sz(El.Term.shift(e, d, c)), Nat.add(sz(El.Term.shift(P, d, 2n+c)), sz(El.Term.shift(f, d, c)))), Nat.add(sz(e), Nat.add(sz(P), sz(f))), add.eq(sz(El.Term.shift(e, d, c)), sz(e), Nat.add(sz(El.Term.shift(P, d, 2n+c)), sz(El.Term.shift(f, d, c))), Nat.add(sz(P), sz(f)), shift.sz(e, d, c), add.eq(sz(El.Term.shift(P, d, 2n+c)), sz(P), sz(El.Term.shift(f, d, c)), sz(f), shift.sz(P, d, 2n+c), shift.sz(f, d, c))))

def nil.nz(j: Nat) -> {nz(j, Nil{}) == 1n : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      nil.nz(p)

def sub.nz(e: List<&2, Bk.Term>, i: Nat) -> {nz(i, szs(e)) == sz(El.Env.sub(e, i)) : Nat}:
  match e i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n++j:
      nil.nz(j)
    case Con{_, _} 0n:
      {==}
    case Con{_, r} 1n+j:
      sub.nz(r, j)

# a variable under the binders
def pad.lt(d: Nat, i: Nat, -zs: List<&2, Nat>, h: {Nat.is_lt(i, d) == True{} : Bool}) -> {0n == nz(i, pad(d, zs)) : Nat}:
  match d i:
    case 0n 0n:
      K.ff({0n == nz(0n, zs) : Nat}, h)
    case 0n 1n+j:
      K.ff({0n == nz(1n+j, zs) : Nat}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+j:
      pad.lt(p, j, zs, h)

def pad.ge(d: Nat, i: Nat, -zs: List<&2, Nat>, h: {Nat.is_lt(i, d) == False{} : Bool}) -> {nz(Nat.sub(i, d), zs) == nz(i, pad(d, zs)) : Nat}:
  match d i:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      K.ft({nz(Nat.sub(0n, 1n+p), zs) == 0n : Nat}, h)
    case 1n+p 1n+j:
      pad.ge(p, j, zs, h)

def lift.at(b: Bool, +e: List<&2, Bk.Term>, +d: Nat, +i: Nat, +h: {Nat.is_lt(i, d) == b : Bool}) -> Li.Le(nz(i, pad(d, szs(e))), sz(El.Term.lift.at(b, i, El.Term.shift(El.Env.sub(e, Nat.sub(i, d)), d, 0n)))):
  match b:
    case True{}:
      %pad.lt(d, i, szs(e), h) : Li.Le(_, 1n)
      {==}
    case False{}:
      %pad.ge(d, i, szs(e), h) : Li.Le(_, sz(El.Term.shift(El.Env.sub(e, Nat.sub(i, d)), d, 0n)))
      %Equal.sym(Nat, sz(El.Term.shift(El.Env.sub(e, Nat.sub(i, d)), d, 0n)), sz(El.Env.sub(e, Nat.sub(i, d))), shift.sz(El.Env.sub(e, Nat.sub(i, d)), d, 0n)) : Li.Le(nz(Nat.sub(i, d), szs(e)), _)
      le.eq(nz(Nat.sub(i, d), szs(e)), sz(El.Env.sub(e, Nat.sub(i, d))), sub.nz(e, Nat.sub(i, d)))

def lift.sz(+e: List<&2, Bk.Term>, d: Nat, +i: Nat) -> Li.Le(nz(i, pad(d, szs(e))), sz(El.Term.lift(e, d, i))):
  match d:
    case 0n:
      le.eq(nz(i, szs(e)), sz(El.Env.sub(e, i)), sub.nz(e, i))
    case 1n++p:
      lift.at(Nat.is_lt(i, 1n+p), e, 1n+p, i, {==})

def rm.app(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, +dead: Bool, +f: Nv.Out, +x: Nv.Out, -tk: Bool, -raw: Bool, +y: Bk.Term, -tn: List<&2, Bool>, c: Mk.CV<tk, raw, y, tn>, +e: List<&2, Bk.Term>, +d: Nat, +n: Nat, hf: Rm(N.ms(f), pad(d, szs(e)), n), hx: Rm(N.ms(x), pad(d, szs(e)), sz(El.Term.subst(y, e, d)))) ->
  Rm(N.ms(Nv.App.out(me, Nv.Call.mode(tk, raw, y, tn), dead, ds, f, x)), pad(d, szs(e)), Nat.add(n, sz(El.Term.subst(y, e, d)))):
  match c:
    case Mk.CV.run{h, _}:
      %Equal.sym(Nv.Call, Nv.Call.mode(tk, raw, y, tn), Nv.Call.run{}, h) : Rm(N.ms(Nv.App.out(me, _, dead, ds, f, x)), pad(d, szs(e)), Nat.add(n, sz(El.Term.subst(y, e, d))))
      rm.run(me, ds, dead, f, x, pad(d, szs(e)), n, sz(El.Term.subst(y, e, d)), hf, hx)
    case Mk.CV.arg{+v, +t, ex, _, _, _, h}:
      %Equal.sym(Nv.Call, Nv.Call.mode(tk, raw, y, tn), Mk.cva(v, t), h) : Rm(N.ms(Nv.App.out(me, _, dead, ds, f, x)), pad(d, szs(e)), Nat.add(n, sz(El.Term.subst(y, e, d))))
      %ex : Rm(N.ms(Nv.App.out(me, Mk.cva(v, t), dead, ds, f, x)), pad(d, szs(e)), Nat.add(n, sz(El.Term.subst(_, e, d))))
      rm.arg(me, t, v, ds, dead, f, x, pad(d, szs(e)), n, sz(El.Term.lift(e, d, v)), hf, lift.sz(e, d, v))

# a term that is no variable is a node itself
def nv(u: Bk.Term) -> Nat:
  match u:
    case Bk.Term.Var{_}:
      0n
    case _:
      1n

def drop(+a: Nat, +b: Nat, +c: Nat, h: Li.Le(Nat.add(a, b), c)) -> Li.Le(b, c):
  Li.lin([a, b, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (h, {==}))

def rwt3(+a: Nat, +n: Nat, +p: Nat, +m: Nat, h: Li.Le(a, Nat.add(n, m))) -> Li.Le(a, Nat.add(n, Nat.add(p, m))):
  Li.lin([a, n, p, m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (h, {==}))

# the code of u: the size of u, with e put in, has room for the variables that it needs
def out.sz(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>, +e: List<&2, Bk.Term>, +d: Nat) ->
  Li.Le(Nat.add(nv(u), msum(N.ms(Nv.Term.out(sg, u, tn, me, hd, ds)), pad(d, szs(e)))), sz(El.Term.subst(u, e, d))):
  match u:
    case Bk.Term.Var{+i}:
      rm.leaf(ds, me, Nv.Var.out(i, List.get(&2, Bool, tn, i)), pad(d, szs(e)), sz(El.Term.lift(e, d, i)), rm.var(i, pad(d, szs(e)), List.get(&2, Bool, tn, i), sz(El.Term.lift(e, d, i)), lift.sz(e, d, i)))
    case Bk.Term.Ref{+k}:
      rm.leaf(ds, me, Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, sg)), pad(d, szs(e)), 0n, rm.ref(k, Nm.Trie.get(Nv.Sig, k, sg), pad(d, szs(e)), 0n))
    case Bk.Term.Ann{+x, +T}:
      +o = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +n = sz(El.Term.subst(x, e, d))
      +m = sz(El.Term.subst(T, e, d))
      rm.leaf(ds, me, Nv.Ann.out(o), pad(d, szs(e)), Nat.add(n, m), rm.ann(o, pad(d, szs(e)), Nat.add(n, m), rm.l(N.ms(o), pad(d, szs(e)), n, m, drop(nv(x), msum(N.ms(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), pad(d, szs(e))), sz(El.Term.subst(x, e, d)), out.sz(x, sg, tn, None{}, None{}, Nil{}, e, d)))))
    case Bk.Term.Let{+q, +v, +f}:
      +ov = Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})
      +of = Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})
      +n = sz(El.Term.subst(v, e, d))
      +m = sz(El.Term.subst(f, e, 1n+d))
      rm.leaf(ds, me, Nv.Let.out(q, ov, of), pad(d, szs(e)), Nat.add(n, m), rm.let(q, ov, of, pad(d, szs(e)), n, m, drop(nv(v), msum(N.ms(Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})), pad(d, szs(e))), sz(El.Term.subst(v, e, d)), out.sz(v, sg, tn, None{}, None{}, Nil{}, e, d)), drop(nv(f), msum(N.ms(Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})), pad(1n+d, szs(e))), sz(El.Term.subst(f, e, 1n+d)), out.sz(f, sg, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{}, e, 1n+d))))
    case Bk.Term.Min{+a, +b}:
      +oa = Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})
      +n = sz(El.Term.subst(a, e, d))
      +m = sz(El.Term.subst(b, e, d))
      rm.leaf(ds, me, Nv.Min.out(oa, ob), pad(d, szs(e)), Nat.add(n, m), rm.min(oa, ob, pad(d, szs(e)), n, m, drop(nv(a), msum(N.ms(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})), pad(d, szs(e))), sz(El.Term.subst(a, e, d)), out.sz(a, sg, tn, None{}, None{}, Nil{}, e, d)), drop(nv(b), msum(N.ms(Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), pad(d, szs(e))), sz(El.Term.subst(b, e, d)), out.sz(b, sg, tn, None{}, None{}, Nil{}, e, d))))
    case Bk.Term.Rwt{+a, +P0, +b}:
      +oa = Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})
      +n = sz(El.Term.subst(a, e, d))
      +p = sz(El.Term.subst(P0, e, 2n+d))
      +m = sz(El.Term.subst(b, e, d))
      rm.leaf(ds, me, Nv.Rwt.out(oa, ob), pad(d, szs(e)), Nat.add(n, Nat.add(p, m)), rwt3(msum(N.ms(Nv.Rwt.out(oa, ob)), pad(d, szs(e))), n, p, m, rm.rwt(oa, ob, pad(d, szs(e)), n, m, drop(nv(a), msum(N.ms(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})), pad(d, szs(e))), sz(El.Term.subst(a, e, d)), out.sz(a, sg, tn, None{}, None{}, Nil{}, e, d)), drop(nv(b), msum(N.ms(Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), pad(d, szs(e))), sz(El.Term.subst(b, e, d)), out.sz(b, sg, tn, None{}, None{}, Nil{}, e, d)))))
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})
      +n = sz(El.Term.subst(a, e, d))
      +m = sz(El.Term.subst(b, e, d))
      rm.leaf(ds, me, Nv.Tup.out(q, oa, ob), pad(d, szs(e)), Nat.add(n, m), rm.tup(q, oa, ob, pad(d, szs(e)), n, m, drop(nv(a), msum(N.ms(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})), pad(d, szs(e))), sz(El.Term.subst(a, e, d)), out.sz(a, sg, tn, None{}, None{}, Nil{}, e, d)), drop(nv(b), msum(N.ms(Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), pad(d, szs(e))), sz(El.Term.subst(b, e, d)), out.sz(b, sg, tn, None{}, None{}, Nil{}, e, d))))
    case Bk.Term.Lam{+q, +b}:
      +d1 = Nv.Pend.some(ds)
      +t = Nv.Lam.is_raw(Cd.Quan.is_dead(q), d1)
      rm.lam(me, ds, q, Nv.Term.out(sg, b, Con{t, tn}, me, None{}, Nv.Lam.rest(d1)), pad(d, szs(e)), sz(El.Term.subst(b, e, 1n+d)), drop(nv(b), msum(N.ms(Nv.Term.out(sg, b, Con{t, tn}, me, None{}, Nv.Lam.rest(d1))), pad(1n+d, szs(e))), sz(El.Term.subst(b, e, 1n+d)), out.sz(b, sg, Con{t, tn}, me, None{}, Nv.Lam.rest(d1), e, 1n+d)))
    case Bk.Term.Prj{+h}:
      +d1 = Nv.Prj.rest(Nv.Pend.some(ds))
      rm.prj(me, ds, Nv.Term.out(sg, h, tn, me, None{}, d1), pad(d, szs(e)), sz(El.Term.subst(h, e, d)), drop(nv(h), msum(N.ms(Nv.Term.out(sg, h, tn, me, None{}, d1)), pad(d, szs(e))), sz(El.Term.subst(h, e, d)), out.sz(h, sg, tn, me, None{}, d1, e, d)))
    case Bk.Term.Mat{+k, +h, +m}:
      +d1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(d1, Nv.Mat.fields(h))
      rm.mat(me, ds, o, k, Nv.Term.out(sg, h, tn, me, None{}, Nv.Mat.hit(o, d1)), Nv.Term.out(sg, m, tn, me, None{}, Nv.Mat.miss(o, d1)), pad(d, szs(e)), sz(El.Term.subst(h, e, d)), sz(El.Term.subst(m, e, d)),
        drop(nv(h), msum(N.ms(Nv.Term.out(sg, h, tn, me, None{}, Nv.Mat.hit(o, d1))), pad(d, szs(e))), sz(El.Term.subst(h, e, d)), out.sz(h, sg, tn, me, None{}, Nv.Mat.hit(o, d1), e, d)), drop(nv(m), msum(N.ms(Nv.Term.out(sg, m, tn, me, None{}, Nv.Mat.miss(o, d1))), pad(d, szs(e))), sz(El.Term.subst(m, e, d)), out.sz(m, sg, tn, me, None{}, Nv.Mat.miss(o, d1), e, d)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +raw = Bool.or(Nv.Me.tree(me), dead)
      +o = Nv.Call.mode(tk, raw, x, tn)
      +of = Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds))
      +n = sz(El.Term.subst(f, e, d))
      rm.app(me, ds, dead, of, Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), tk, raw, x, tn, Mk.cv(tk, raw, x, tn), e, d, n,
        drop(nv(f), msum(N.ms(of), pad(d, szs(e))), n, out.sz(f, sg, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds), e, d)), drop(nv(x), msum(N.ms(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), pad(d, szs(e))), sz(El.Term.subst(x, e, d)), out.sz(x, sg, tn, None{}, None{}, Nil{}, e, d)))
    case Bk.Term.Efq{}:
      rm.fun(ds, me, False{}, Nil{}, Cd.Code.stuck{}, pad(d, szs(e)), 0n, {==})
    case Bk.Term.Lab{+k}:
      rm.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}), pad(d, szs(e)), 0n, {==})
    case Bk.Term.Rfl{}:
      rm.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), pad(d, szs(e)), 0n, {==})
    case Bk.Term.Enu{+ks}:
      rm.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), pad(d, szs(e)), 0n, {==})
    case Bk.Term.Typ{+T}:
      +n = sz(El.Term.subst(T, e, d))
      rm.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), pad(d, szs(e)), n, Li.le.zero(n))
    case Bk.Term.All{+q, +A, +B}:
      +n = Nat.add(sz(El.Term.subst(A, e, d)), sz(El.Term.subst(B, e, 1n+d)))
      rm.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), pad(d, szs(e)), n, Li.le.zero(n))
    case Bk.Term.Sig{+q, +A, +B}:
      +n = Nat.add(sz(El.Term.subst(A, e, d)), sz(El.Term.subst(B, e, 1n+d)))
      rm.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), pad(d, szs(e)), n, Li.le.zero(n))
    case Bk.Term.Eql{+a, +b, +T}:
      +n = Nat.add(sz(El.Term.subst(a, e, d)), Nat.add(sz(El.Term.subst(b, e, d)), sz(El.Term.subst(T, e, d))))
      rm.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), pad(d, szs(e)), n, Li.le.zero(n))
