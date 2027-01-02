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
import ./nodes.bend as N
import ./mask.bend as Mk
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/arith.bend as A1
import ../../Flat/proofs/terms.bend as Te

def sz(t: Bk.Term) -> Nat:
  Pg.Term.size(t)

def szs(e: List<&2, Bk.Term>) -> List<&2, Nat>:
  match e:
    case Nil{}:
      e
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
      zs
    case Con{_, r}:
      r

# the sizes of the variables that s has
def msum(s: List<&2, Bool>, +zs: List<&2, Nat>) -> Nat:
  match s:
    case Nil{}:
      0n
    case Con{b, r}:
      Nat.add(Sd.Nat.only_if(b, hz(zs)), msum(r, tz(zs)))

def nz(i: Nat, zs: List<&2, Nat>) -> Nat:
  match i:
    case 0n:
      hz(zs)
    case 1n+j:
      nz(j, tz(zs))

def le.trans(+a: Nat, +b: Nat, +c: Nat, p: L.Le(a, b), q: L.Le(b, c)) -> L.Le(a, c):
  Kt.le.trans(a, b, c, p, q)

def le.eq(-a: Nat, +b: Nat, e: {a == b : Nat}) -> L.Le(a, b):
  %Equal.sym(Nat, a, b, e) : L.Le(_, b)
  Kt.le.refl(b)
def sum.or(a: List<&2, Bool>, b: List<&2, Bool>, +zs: List<&2, Nat>) -> L.Le(msum(Nv.Mask.or(a, b), zs), Nat.add(msum(a, zs), msum(b, zs))):
  match a b:
    case Nil{} +b0:
      Kt.le.refl(msum(b0, zs))
    case Con{+x, +r} Nil{}:
      Kt.le.add(msum(a, zs), 0n)
    case Con{+x, +r} Con{+y, +t}:
      +h = hz(zs)
      +w = tz(zs)
      L.le([Sd.Nat.only_if(Bool.or(x, y), h), Sd.Nat.only_if(x, h), Sd.Nat.only_if(y, h), msum(Nv.Mask.or(r, t), w), msum(r, w), msum(t, w)], [L.f.V2(), L.F{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}], L.P{L.V{0n}, L.V{3n}}, L.P{L.P{L.V{1n}, L.V{4n}}, L.P{L.V{2n}, L.V{5n}}}, ({\{True: \{True: Kt.le.add(h, h); \{False: Kt.le.add(h, 0n); \{}}}; \{False: \{True: Kt.le.refl(h); \{False: {==}; \{}}}; \{}}} : @x2: Bool -> @y2: Bool -> L.Le(Sd.Nat.only_if(Bool.or(x2, y2), h), Nat.add(Sd.Nat.only_if(x2, h), Sd.Nat.only_if(y2, h)))}(x, y), sum.or(r, t, w), {==}))

# n is room for the variables of s
def Rm(+s: List<&2, Bool>, +zs: List<&2, Nat>, -n: Nat) -> Data:
  L.Le(msum(s, zs), n)

def rm.or(+a: List<&2, Bool>, +b: List<&2, Bool>, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(a, zs, n), hb: Rm(b, zs, m)) -> Rm(Nv.Mask.or(a, b), zs, Nat.add(n, m)):
  le.trans(msum(Nv.Mask.or(a, b), zs), Nat.add(msum(a, zs), msum(b, zs)), Nat.add(n, m), sum.or(a, b, zs), L.le.sum(msum(a, zs), n, msum(b, zs), m, ha, hb))

def rm.l(+s: List<&2, Bool>, +zs: List<&2, Nat>, +n: Nat, +m: Nat, h: Rm(s, zs, n)) -> Rm(s, zs, Nat.add(n, m)):
  le.trans(msum(s, zs), n, Nat.add(n, m), h, Kt.le.add(n, m))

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
      Kt.add.zero(hz(zs))
    case 1n+j:
      one.nz(j, tz(zs))

def rm.one(+i: Nat, +zs: List<&2, Nat>, -n: Nat, h: L.Le(nz(i, zs), n)) -> Rm(Nv.Mask.one(i), zs, n):
  %Equal.sym(Nat, msum(Nv.Mask.one(i), zs), nz(i, zs), one.nz(i, zs)) : L.Le(_, n)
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

def sw(+a: Nat, +n: Nat, +m: Nat, h: L.Le(a, Nat.add(m, n))) -> L.Le(a, Nat.add(n, m)):
  L.le([a, n, m], [L.f.V4()], L.V{0n}, L.P{L.V{1n}, L.V{2n}}, (h, {==}))

def rm.let(q: Bk.Quan, v: Nv.Out, f: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, hv: Rm(N.ms(v), zs, n), +hf: Rm(N.ms(f), Con{0n, zs}, m)) -> Rm(N.ms(Nv.Let.out(q, v, f)), zs, Nat.add(n, m)):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, rv, _, _} Nv.Out{+sf, cf, _, _, _}:
      By.bool(Nv.Mask.head(sf), has => Rm(N.ms(Nv.Let.dead(has, sf, cf, sv, rv)), zs, Nat.add(n, m)), sw(msum(Nv.Mask.or(Nv.Mask.tail(sf), sv), zs), n, m, rm.or(Nv.Mask.tail(sf), sv, zs, m, n, rm.tail(sf, zs, m, hf), hv)), L.le([msum(Nv.Mask.tail(sf), zs), n, m], [L.F{L.V{0n}, L.V{2n}}], L.V{0n}, L.P{L.V{1n}, L.V{2n}}, (rm.tail(sf, zs, m, hf), {==})))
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

def rm.tup(+q: Bk.Quan, a: Nv.Out, b: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(N.ms(a), zs, n), hb: Rm(N.ms(b), zs, m)) -> Rm(N.ms(Nv.Tup.out(q, a, b)), zs, Nat.add(n, m)):
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      By.maybe(Cd.Val, Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), c => Rm(N.ms(Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb)), zs, Nat.add(n, m)), rm.or(sa, sb, zs, n, m, ha, hb), _ => Kt.le.of_zero(Nat.add(n, m)))

def rm.mat(+me: Maybe<&2, List<&2, Word(8n)>>, ds: List<&2, Nv.Pend>, +o: Nv.Mode, -k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, ha: Rm(N.ms(a), zs, n), hb: Rm(N.ms(b), zs, m)) -> Rm(N.ms(Nv.Mat.out(me, ds, o, k, a, b)), zs, Nat.add(n, m)):
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      rm.fun(ds, me, False{}, Nv.Mat.needs(o, sa, sb), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sa, ca, sb, cb), zs, Nat.add(n, m), {\{Nv.Mode.one: rm.or(sa, sb, zs, n, m, ha, hb); \{Nv.Mode.two: rm.or(sa, sb, zs, n, m, ha, hb); \{Nv.Mode.case: _ => rm.or(sa, sb, zs, n, m, ha, hb); \{Nv.Mode.unit: rm.l(sa, zs, n, m, ha); \{Nv.Mode.none: Kt.le.of_zero(Nat.add(n, m)); \{}}}}}} : @o2: Nv.Mode -> Rm(Nv.Mat.needs(o2, sa, sb), zs, Nat.add(n, m))}(o))

def rm.run(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, +dead: Bool, f: Nv.Out, x: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, hf: Rm(N.ms(f), zs, n), hx: Rm(N.ms(x), zs, m)) -> Rm(N.ms(Nv.App.out(me, Nv.Call.run{}, dead, ds, f, x)), zs, Nat.add(n, m)):
  match f x:
    case Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      rm.leaf(ds, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), zs, Nat.add(n, m), {\{Nv.Spine.of: _ => _ => \{Succ: _ => rm.or(sf, sx, zs, n, m, hf, hx); \{Zero: rm.or(sf, sx, zs, n, m, hf, hx); \{}}}; \{Nv.Spine.none: rm.or(sf, sx, zs, n, m, hf, hx); \{}}} : @p2: Nv.Spine -> Rm(N.ms(Nv.Call.run.out(dead, p2, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx))), zs, Nat.add(n, m))}(p))

def rm.arg(+me: Maybe<&2, List<&2, Word(8n)>>, t: Maybe<&2, Bool>, +v: Nat, +ds: List<&2, Nv.Pend>, +dead: Bool, f: Nv.Out, x: Nv.Out, +zs: List<&2, Nat>, +n: Nat, +m: Nat, hf: Rm(N.ms(f), zs, n), hx: L.Le(nz(v, zs), m)) -> Rm(N.ms(Nv.App.out(me, Mk.cva(v, t), dead, ds, f, x)), zs, Nat.add(n, m)):
  match t f:
    case Some{+b} Nv.Out{+s, +c, _, _, _}:
      %Mk.ms.arg(ds, me, Nv.Mask.or(s, Nv.Mask.one(v)), Nv.Call.arg.code(me, Some{v}, dead, s, b, ds, c)) : Rm(_, zs, Nat.add(n, m))
      rm.or(s, Nv.Mask.one(v), zs, n, m, hf, rm.one(v, zs, m, hx))
    case None{} Nv.Out{+s, +c, _, _, _}:
      %Mk.ms.arg(ds, me, s, Nv.Call.arg.code(me, t, dead, s, True{}, ds, c)) : Rm(_, zs, Nat.add(n, m))
      rm.l(s, zs, n, m, hf)

# Terms
# -----

def pad(d: Nat, zs: List<&2, Nat>) -> List<&2, Nat>:
  match d:
    case 0n:
      zs
    case 1n+p:
      Con{0n, pad(p, zs)}

def suc(-a: Nat, -b: Nat, p: {a == b : Nat}) -> {1n+a == 1n+b : Nat}:
  %p : {1n+a == 1n+_ : Nat}
  {==}

def shift.sz(t: Bk.Term, +d: Nat, +c: Nat) -> {sz(El.Term.shift(t, d, c)) == sz(t) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      suc(Nat.add(sz(El.Term.shift(x, d, c)), sz(El.Term.shift(T, d, c))), Nat.add(sz(x), sz(T)), A1.add.both(sz(El.Term.shift(x, d, c)), sz(El.Term.shift(T, d, c)), sz(x), sz(T), shift.sz(x, d, c), shift.sz(T, d, c)))
    case Bk.Term.Let{_, +v, +f}:
      suc(Nat.add(sz(El.Term.shift(v, d, c)), sz(El.Term.shift(f, d, 1n+c))), Nat.add(sz(v), sz(f)), A1.add.both(sz(El.Term.shift(v, d, c)), sz(El.Term.shift(f, d, 1n+c)), sz(v), sz(f), shift.sz(v, d, c), shift.sz(f, d, 1n+c)))
    case Bk.Term.Typ{+q}:
      suc(sz(El.Term.shift(q, d, c)), sz(q), shift.sz(q, d, c))
    case Bk.Term.Min{+a, +b}:
      suc(Nat.add(sz(El.Term.shift(a, d, c)), sz(El.Term.shift(b, d, c))), Nat.add(sz(a), sz(b)), A1.add.both(sz(El.Term.shift(a, d, c)), sz(El.Term.shift(b, d, c)), sz(a), sz(b), shift.sz(a, d, c), shift.sz(b, d, c)))
    case Bk.Term.All{_, +A, +B}:
      suc(Nat.add(sz(El.Term.shift(A, d, c)), sz(El.Term.shift(B, d, 1n+c))), Nat.add(sz(A), sz(B)), A1.add.both(sz(El.Term.shift(A, d, c)), sz(El.Term.shift(B, d, 1n+c)), sz(A), sz(B), shift.sz(A, d, c), shift.sz(B, d, 1n+c)))
    case Bk.Term.Lam{_, +f}:
      suc(sz(El.Term.shift(f, d, 1n+c)), sz(f), shift.sz(f, d, 1n+c))
    case Bk.Term.App{_, +f, +x}:
      suc(Nat.add(sz(El.Term.shift(f, d, c)), sz(El.Term.shift(x, d, c))), Nat.add(sz(f), sz(x)), A1.add.both(sz(El.Term.shift(f, d, c)), sz(El.Term.shift(x, d, c)), sz(f), sz(x), shift.sz(f, d, c), shift.sz(x, d, c)))
    case Bk.Term.Sig{_, +A, +B}:
      suc(Nat.add(sz(El.Term.shift(A, d, c)), sz(El.Term.shift(B, d, 1n+c))), Nat.add(sz(A), sz(B)), A1.add.both(sz(El.Term.shift(A, d, c)), sz(El.Term.shift(B, d, 1n+c)), sz(A), sz(B), shift.sz(A, d, c), shift.sz(B, d, 1n+c)))
    case Bk.Term.Tup{_, +a, +b}:
      suc(Nat.add(sz(El.Term.shift(a, d, c)), sz(El.Term.shift(b, d, c))), Nat.add(sz(a), sz(b)), A1.add.both(sz(El.Term.shift(a, d, c)), sz(El.Term.shift(b, d, c)), sz(a), sz(b), shift.sz(a, d, c), shift.sz(b, d, c)))
    case Bk.Term.Prj{+h}:
      suc(sz(El.Term.shift(h, d, c)), sz(h), shift.sz(h, d, c))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      suc(Nat.add(sz(El.Term.shift(h, d, c)), sz(El.Term.shift(m, d, c))), Nat.add(sz(h), sz(m)), A1.add.both(sz(El.Term.shift(h, d, c)), sz(El.Term.shift(m, d, c)), sz(h), sz(m), shift.sz(h, d, c), shift.sz(m, d, c)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      -t1 = Nat.add(sz(El.Term.shift(b, d, c)), sz(El.Term.shift(T, d, c)))
      suc(Nat.add(sz(El.Term.shift(a, d, c)), t1), Nat.add(sz(a), Nat.add(sz(b), sz(T))), A1.add.both(sz(El.Term.shift(a, d, c)), t1, sz(a), Nat.add(sz(b), sz(T)), shift.sz(a, d, c), A1.add.both(sz(El.Term.shift(b, d, c)), sz(El.Term.shift(T, d, c)), sz(b), sz(T), shift.sz(b, d, c), shift.sz(T, d, c))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      -t2 = Nat.add(sz(El.Term.shift(P, d, 2n+c)), sz(El.Term.shift(f, d, c)))
      suc(Nat.add(sz(El.Term.shift(e, d, c)), t2), Nat.add(sz(e), Nat.add(sz(P), sz(f))), A1.add.both(sz(El.Term.shift(e, d, c)), t2, sz(e), Nat.add(sz(P), sz(f)), shift.sz(e, d, c), A1.add.both(sz(El.Term.shift(P, d, 2n+c)), sz(El.Term.shift(f, d, c)), sz(P), sz(f), shift.sz(P, d, 2n+c), shift.sz(f, d, c))))

def nil.nz(j: Nat) -> {nz(j, Nil{}) == 1n : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      nil.nz(p)

def sub.nz(e: List<&2, Bk.Term>, i: Nat) -> {nz(i, szs(e)) == sz(El.Env.sub(e, i)) : Nat}:
  match e i:
    case _ 0n:
      {==}
    case Nil{} 1n++j:
      nil.nz(j)
    case Con{_, r} 1n+j:
      sub.nz(r, j)

# a variable under the binders
def pad.lt(d: Nat, i: Nat, -zs: List<&2, Nat>, h: Kt.Yes(Nat.is_lt(i, d))) -> {0n == nz(i, pad(d, zs)) : Nat}:
  match d i:
    case 0n 0n:
      Kt.ff({0n == nz(0n, zs) : Nat}, h)
    case 0n 1n+j:
      Kt.ff({0n == nz(1n+j, zs) : Nat}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+j:
      pad.lt(p, j, zs, h)

def pad.ge(d: Nat, i: Nat, -zs: List<&2, Nat>, h: Kt.No(Nat.is_lt(i, d))) -> {nz(Nat.sub(i, d), zs) == nz(i, pad(d, zs)) : Nat}:
  match d i:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Kt.ft({nz(Nat.sub(0n, 1n+p), zs) == 0n : Nat}, h)
    case 1n+p 1n+j:
      pad.ge(p, j, zs, h)

def lift.sz(+e: List<&2, Bk.Term>, d: Nat, +i: Nat) -> L.Le(nz(i, pad(d, szs(e))), sz(El.Term.lift(e, d, i))):
  match d:
    case 0n:
      le.eq(nz(i, szs(e)), sz(El.Env.sub(e, i)), sub.nz(e, i))
    case 1n++p:
      +t1 = El.Env.sub(e, Nat.sub(i, 1n+p))
      -t2 = El.Term.shift(t1, 1n+p, 0n)
      By.bool.of(Nat.is_lt(i, 1n+p), b => L.Le(nz(i, pad(1n+p, szs(e))), sz(El.Term.lift.at(b, i, t2))), +h => (%pad.lt(1n+p, i, szs(e), h) : L.Le(_, 1n); {==}), h => (%pad.ge(1n+p, i, szs(e), h) : L.Le(_, sz(t2)); %Equal.sym(Nat, sz(t2), sz(t1), shift.sz(t1, 1n+p, 0n)) : L.Le(nz(Nat.sub(i, 1n+p), szs(e)), _); le.eq(nz(Nat.sub(i, 1n+p), szs(e)), sz(t1), sub.nz(e, Nat.sub(i, 1n+p)))))

# a term that is no variable is a node itself
def nv(u: Bk.Term) -> Nat:
  match u:
    case Bk.Term.Var{_}:
      0n
    case _:
      1n

# the code of u: the size of u, with e put in, has room for the variables that it needs
def out.sz(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>, +e: List<&2, Bk.Term>, +d: Nat) ->
  L.Le(Nat.add(nv(u), msum(N.ms(Nv.Term.out(sg, u, tn, me, hd, ds)), pad(d, szs(e)))), sz(El.Term.subst(u, e, d))):
  match u:
    case Bk.Term.Var{+i}:
      +t1 = El.Term.lift(e, d, i)
      +t4 = rm.one(i, pad(d, szs(e)), sz(t1), lift.sz(e, d, i))
      rm.leaf(ds, me, Nv.Var.out(i, List.get(&2, Bool, tn, i)), pad(d, szs(e)), sz(t1), {\{Some: \{False: t4; \{True: t4; \{}}}; \{None: Kt.le.of_zero(sz(t1)); \{}}} : @t2: Maybe<&2, Bool> -> Rm(N.ms(Nv.Var.out(i, t2)), pad(d, szs(e)), sz(t1))}(List.get(&2, Bool, tn, i)))
    case Bk.Term.Ref{+k}:
      rm.leaf(ds, me, Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, sg)), pad(d, szs(e)), 0n, {\{Some: \{Nv.Sig.fun: _ => Kt.le.of_zero(0n); \{Nv.Sig.run: Kt.le.of_zero(0n); \{}}}; \{None: Kt.le.of_zero(0n); \{}}} : @g2: Maybe<&2, Nv.Sig> -> Rm(N.ms(Nv.Ref.out(k, g2)), pad(d, szs(e)), 0n)}(Nm.Trie.get(Nv.Sig, k, sg)))
    case Bk.Term.Ann{+x, +T}:
      +t5 = pad(d, szs(e))
      +o = Te.out.of2(sg, x, tn)
      +n = sz(El.Term.subst(x, e, d))
      +m = sz(El.Term.subst(T, e, d))
      rm.leaf(ds, me, Nv.Ann.out(o), t5, Nat.add(n, m), {\{Nv.Out: _ => _ => _ => _ => _ => h2 => h2; \{}} : @x2: Nv.Out -> @h2: Rm(N.ms(x2), t5, Nat.add(n, m)) -> Rm(N.ms(Nv.Ann.out(x2)), t5, Nat.add(n, m))}(o, rm.l(N.ms(o), t5, n, m, A1.le.back(nv(x), msum(N.ms(Te.out.of2(sg, x, tn)), t5), sz(El.Term.subst(x, e, d)), out.sz(x, sg, tn, None{}, None{}, Nil{}, e, d)))))
    case Bk.Term.Let{+q, +v, +f}:
      +t6 = Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})
      +ov = Te.out.of2(sg, v, tn)
      +of = t6
      +n = sz(El.Term.subst(v, e, d))
      +m = sz(El.Term.subst(f, e, 1n+d))
      rm.leaf(ds, me, Nv.Let.out(q, ov, of), pad(d, szs(e)), Nat.add(n, m), rm.let(q, ov, of, pad(d, szs(e)), n, m, A1.le.back(nv(v), msum(N.ms(Te.out.of2(sg, v, tn)), pad(d, szs(e))), sz(El.Term.subst(v, e, d)), out.sz(v, sg, tn, None{}, None{}, Nil{}, e, d)), A1.le.back(nv(f), msum(N.ms(t6), pad(1n+d, szs(e))), sz(El.Term.subst(f, e, 1n+d)), out.sz(f, sg, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{}, e, 1n+d))))
    case Bk.Term.Min{+a, +b}:
      +oa = Te.out.of2(sg, a, tn)
      +ob = Te.out.of2(sg, b, tn)
      +n = sz(El.Term.subst(a, e, d))
      +m = sz(El.Term.subst(b, e, d))
      rm.leaf(ds, me, Nv.Min.out(oa, ob), pad(d, szs(e)), Nat.add(n, m), rm.min(oa, ob, pad(d, szs(e)), n, m, A1.le.back(nv(a), msum(N.ms(Te.out.of2(sg, a, tn)), pad(d, szs(e))), sz(El.Term.subst(a, e, d)), out.sz(a, sg, tn, None{}, None{}, Nil{}, e, d)), A1.le.back(nv(b), msum(N.ms(Te.out.of2(sg, b, tn)), pad(d, szs(e))), sz(El.Term.subst(b, e, d)), out.sz(b, sg, tn, None{}, None{}, Nil{}, e, d))))
    case Bk.Term.Rwt{+a, +P0, +b}:
      +t7 = pad(d, szs(e))
      +oa = Te.out.of2(sg, a, tn)
      +ob = Te.out.of2(sg, b, tn)
      +n = sz(El.Term.subst(a, e, d))
      +p = sz(El.Term.subst(P0, e, 2n+d))
      +m = sz(El.Term.subst(b, e, d))
      rm.leaf(ds, me, Nv.Rwt.out(oa, ob), t7, Nat.add(n, Nat.add(p, m)), L.le([msum(N.ms(Nv.Rwt.out(oa, ob)), t7), n, p, m], [L.F{L.V{0n}, L.P{L.V{1n}, L.V{3n}}}], L.V{0n}, L.p.V3(), (rm.rwt(oa, ob, t7, n, m, A1.le.back(nv(a), msum(N.ms(Te.out.of2(sg, a, tn)), t7), sz(El.Term.subst(a, e, d)), out.sz(a, sg, tn, None{}, None{}, Nil{}, e, d)), A1.le.back(nv(b), msum(N.ms(Te.out.of2(sg, b, tn)), t7), sz(El.Term.subst(b, e, d)), out.sz(b, sg, tn, None{}, None{}, Nil{}, e, d))), {==})))
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Te.out.of2(sg, a, tn)
      +ob = Te.out.of2(sg, b, tn)
      +n = sz(El.Term.subst(a, e, d))
      +m = sz(El.Term.subst(b, e, d))
      rm.leaf(ds, me, Nv.Tup.out(q, oa, ob), pad(d, szs(e)), Nat.add(n, m), rm.tup(q, oa, ob, pad(d, szs(e)), n, m, A1.le.back(nv(a), msum(N.ms(Te.out.of2(sg, a, tn)), pad(d, szs(e))), sz(El.Term.subst(a, e, d)), out.sz(a, sg, tn, None{}, None{}, Nil{}, e, d)), A1.le.back(nv(b), msum(N.ms(Te.out.of2(sg, b, tn)), pad(d, szs(e))), sz(El.Term.subst(b, e, d)), out.sz(b, sg, tn, None{}, None{}, Nil{}, e, d))))
    case Bk.Term.Lam{+q, +b}:
      +t8 = El.Term.subst(b, e, 1n+d)
      +d1 = Nv.Pend.some(ds)
      +t = Nv.Lam.is_raw(Cd.Quan.is_dead(q), d1)
      +t9 = Nv.Term.out(sg, b, Con{t, tn}, me, None{}, Nv.Lam.rest(d1))
      {\{Nv.Out: +s => c => _ => _ => _ => h3 => rm.fun(ds, me, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ds), s, c), pad(d, szs(e)), sz(t8), rm.tail(s, pad(d, szs(e)), sz(t8), h3)); \{}} : @b2: Nv.Out -> @h3: Rm(N.ms(b2), Con{0n, pad(d, szs(e))}, sz(t8)) -> Rm(N.ms(Nv.Lam.out(me, ds, q, b2)), pad(d, szs(e)), sz(t8))}(t9, A1.le.back(nv(b), msum(N.ms(t9), pad(1n+d, szs(e))), sz(t8), out.sz(b, sg, Con{t, tn}, me, None{}, Nv.Lam.rest(d1), e, 1n+d)))
    case Bk.Term.Prj{+h}:
      +t10 = El.Term.subst(h, e, d)
      +d1 = Nv.Prj.rest(Nv.Pend.some(ds))
      {\{Nv.Out: s2 => c2 => _ => _ => _ => h4 => rm.fun(ds, me, False{}, s2, Nv.Prj.code(Nv.Pend.some(ds), c2), pad(d, szs(e)), sz(t10), h4); \{}} : @b3: Nv.Out -> @h4: Rm(N.ms(b3), pad(d, szs(e)), sz(t10)) -> Rm(N.ms(Nv.Prj.out(me, ds, b3)), pad(d, szs(e)), sz(t10))}(Nv.Term.out(sg, h, tn, me, None{}, d1), A1.le.back(nv(h), msum(N.ms(Nv.Term.out(sg, h, tn, me, None{}, d1)), pad(d, szs(e))), sz(t10), out.sz(h, sg, tn, me, None{}, d1, e, d)))
    case Bk.Term.Mat{+k, +h, +m}:
      +d1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(d1, Nv.Mat.fields(h))
      +t12 = Nv.Term.out(sg, h, tn, me, None{}, Nv.Mat.hit(o, d1))
      +t11 = Nv.Term.out(sg, m, tn, me, None{}, Nv.Mat.miss(o, d1))
      rm.mat(me, ds, o, k, t12, t11, pad(d, szs(e)), sz(El.Term.subst(h, e, d)), sz(El.Term.subst(m, e, d)),
        A1.le.back(nv(h), msum(N.ms(t12), pad(d, szs(e))), sz(El.Term.subst(h, e, d)), out.sz(h, sg, tn, me, None{}, Nv.Mat.hit(o, d1), e, d)), A1.le.back(nv(m), msum(N.ms(t11), pad(d, szs(e))), sz(El.Term.subst(m, e, d)), out.sz(m, sg, tn, me, None{}, Nv.Mat.miss(o, d1), e, d)))
    case Bk.Term.App{+q, +f, +x}:
      +t17 = El.Term.subst(x, e, d)
      +t15 = pad(d, szs(e))
      +t14 = Te.out.of2(sg, x, tn)
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +raw = Bool.or(Nv.Me.tree(me), dead)
      +t16 = Nv.Call.mode(tk, raw, x, tn)
      +o = t16
      +of = Te.out.in_tree(sg, f, tn, o, me, tk, ds)
      +n = sz(El.Term.subst(f, e, d))
      +t13 = A1.le.back(nv(f), msum(N.ms(of), t15), n, out.sz(f, sg, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds), e, d))
      {\{Mk.CV.run: h5 => _ => (%Equal.sym(Nv.Call, t16, Nv.Call.run{}, h5) : Rm(N.ms(Nv.App.out(me, _, dead, ds, of, t14)), t15, Nat.add(n, sz(t17))); rm.run(me, ds, dead, of, t14, t15, n, sz(t17), t13, A1.le.back(nv(x), msum(N.ms(t14), t15), sz(t17), out.sz(x, sg, tn, None{}, None{}, Nil{}, e, d)))); \{Mk.CV.arg: +v2 => +t3 => ex => _ => _ => _ => h5 => (%Equal.sym(Nv.Call, t16, Mk.cva(v2, t3), h5) : Rm(N.ms(Nv.App.out(me, _, dead, ds, of, t14)), t15, Nat.add(n, sz(t17))); %ex : Rm(N.ms(Nv.App.out(me, Mk.cva(v2, t3), dead, ds, of, t14)), t15, Nat.add(n, sz(El.Term.subst(_, e, d)))); rm.arg(me, t3, v2, ds, dead, of, t14, t15, n, sz(El.Term.lift(e, d, v2)), t13, lift.sz(e, d, v2))); \{}}} : @c3: Mk.CV<tk, raw, x, tn> -> Rm(N.ms(Nv.App.out(me, t16, dead, ds, of, t14)), t15, Nat.add(n, sz(t17)))}(Mk.cv(tk, raw, x, tn))
    case Bk.Term.Efq{}:
      rm.fun(ds, me, False{}, Nil{}, Cd.Code.stuck{}, pad(d, szs(e)), 0n, {==})
    case Bk.Term.Lab{+k}:
      rm.leaf(ds, me, Te.value.lab(k), pad(d, szs(e)), 0n, {==})
    case Bk.Term.Rfl{}:
      rm.leaf(ds, me, Te.value.rfl(), pad(d, szs(e)), 0n, {==})
    case Bk.Term.Enu{_}:
      rm.leaf(ds, me, Te.value.ret(), pad(d, szs(e)), 0n, {==})
    case Bk.Term.Typ{+T}:
      +n = sz(El.Term.subst(T, e, d))
      rm.leaf(ds, me, Te.value.ret(), pad(d, szs(e)), n, Kt.le.of_zero(n))
    case Bk.Term.All{_, +A, +B}:
      +n = Nat.add(sz(El.Term.subst(A, e, d)), sz(El.Term.subst(B, e, 1n+d)))
      rm.leaf(ds, me, Te.value.ret(), pad(d, szs(e)), n, Kt.le.of_zero(n))
    case Bk.Term.Sig{_, +A, +B}:
      +n = Nat.add(sz(El.Term.subst(A, e, d)), sz(El.Term.subst(B, e, 1n+d)))
      rm.leaf(ds, me, Te.value.ret(), pad(d, szs(e)), n, Kt.le.of_zero(n))
    case Bk.Term.Eql{+a, +b, +T}:
      +n = Nat.add(sz(El.Term.subst(a, e, d)), Nat.add(sz(El.Term.subst(b, e, d)), sz(El.Term.subst(T, e, d))))
      rm.leaf(ds, me, Te.value.ret(), pad(d, szs(e)), n, Kt.le.of_zero(n))
