# Naive: the words of the frames and the size of Eval's context
# ==============================================================
#
# K's frames hold at most 5/2 of a word for each node that they add to Eval's
# term (frames). So the words at the end of a block follow from those of the
# values that it hands on (room).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./pend.bend as Pd
import ./ctx.bend as Cx
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ./size.bend as Sz
import ./words.bend as Wd
import ./peak.bend as Pk
import ./state.bend as S
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1

def f.M() -> L.Hy:
  L.F{L.M{2n, L.V{1n}}, L.P{L.M{5n, L.V{3n}}, L.V{4n}}}

def p.M() -> L.E:
  L.P{L.M{5n, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}}, L.V{4n}}

def m.P() -> L.E:
  L.M{2n, L.P{L.P{L.C{2n}, L.C{0n}}, L.V{0n}}}

def Fw(fs: List<&2, Cd.Frame>) -> Nat:
  Sp.Frames.words(fs)

# Contexts
# --------

# the nodes of the arguments xs, with their calls
def asz(xs: List<&2, El.Arg>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{El.Arg{_, x}, rest}:
      1n+Nat.add(Sz.sz(x), asz(rest))

# the nodes that a context adds
def cn(c: Cx.C) -> Nat:
  match c:
    case Cx.C.arg{_, x}:
      1n+Sz.sz(x)
    case Cx.C.fun{_, f}:
      1n+Sz.sz(f)
    case Cx.C.let{_, f}:
      1n+Sz.sz(f)
    case Cx.C.tupb{_, b}:
      1n+Sz.sz(b)
    case Cx.C.tupa{_, a}:
      1n+Sz.sz(a)
    case Cx.C.rwt{P0, f}:
      1n+Nat.add(Sz.sz(P0), Sz.sz(f))
    case Cx.C.minb{b}:
      1n+Sz.sz(b)
    case Cx.C.mina{a}:
      1n+Sz.sz(a)
    case Cx.C.args{xs}:
      asz(xs)

def cns(cs: List<&2, Cx.C>) -> Nat:
  match cs:
    case Nil{}:
      0n
    case Con{c, rest}:
      Nat.add(cn(c), cns(rest))

def spine.sz(xs: List<&2, El.Arg>, +t: Bk.Term) -> {Sz.sz(El.Term.spine(xs, t)) == Nat.add(asz(xs), Sz.sz(t)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      %L.eq([asz(rest), Sz.sz(t), Sz.sz(x)], [], L.P{L.V{0n}, L.p.C11()}, L.P{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}, {==}) : {Sz.sz(El.Term.spine(rest, Bk.Term.App{q, t, x})) == _ : Nat}
      spine.sz(rest, Bk.Term.App{q, t, x})

def plugs.sz(cs: List<&2, Cx.C>, +t: Bk.Term) -> {Sz.sz(Cx.plugs(cs, t)) == Nat.add(cns(cs), Sz.sz(t)) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +t1: L.E = L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}
      %L.eq([cns(rest), cn(c), Sz.sz(t)], [], L.p.V(), L.p.P13(), {==}) : {Sz.sz(Cx.plugs(rest, Cx.plug(c, t))) == _ : Nat}
      %Equal.cong(Nat, Nat, n => Nat.add(cns(rest), n), Sz.sz(Cx.plug(c, t)), Nat.add(cn(c), Sz.sz(t)), {\{Cx.C.arg: _ => x => L.eq([Sz.sz(t), Sz.sz(x)], [], L.p.C(), t1, {==}); \{Cx.C.fun: _ => _ => {==}; \{Cx.C.let: _ => x => L.eq([Sz.sz(t), Sz.sz(x)], [], L.p.C(), t1, {==}); \{Cx.C.tupb: _ => x => L.eq([Sz.sz(t), Sz.sz(x)], [], L.p.C(), t1, {==}); \{Cx.C.tupa: _ => _ => {==}; \{Cx.C.rwt: x => y => L.eq([Sz.sz(t), Sz.sz(x), Sz.sz(y)], [], L.P{L.C{1n}, L.p.V()}, L.P{L.p.C11(), L.V{0n}}, {==}); \{Cx.C.minb: x => L.eq([Sz.sz(t), Sz.sz(x)], [], L.p.C(), t1, {==}); \{Cx.C.mina: _ => {==}; \{Cx.C.args: xs => spine.sz(xs, t); \{}}}}}}}}}} : @c2: Cx.C -> {Sz.sz(Cx.plug(c2, t)) == Nat.add(cn(c2), Sz.sz(t)) : Nat}}(c)) : {Sz.sz(Cx.plugs(rest, Cx.plug(c, t))) == _ : Nat}
      plugs.sz(rest, Cx.plug(c, t))

# Captured values
# ---------------

def one.b(+v: Cd.Val, +t: Bk.Term, h: Wd.Vb(v, t)) -> L.Le(Nat.add(Nat.mul(2n, Wd.ew(P.en1(v))), 3n), Nat.mul(5n, Sz.sz(t))):
  L.le([Wd.ew(P.en1(v)), Wd.w(v), Sz.sz(t)], [L.W{2n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.F{L.P{L.M{2n, L.V{1n}}, L.C{5n}}, L.M{5n, L.V{2n}}}], L.P{L.M{2n, L.V{0n}}, L.C{3n}}, L.M{5n, L.V{2n}}, (Wd.ew.one(v), h, {==}))

# the environment of the code of x
def xe.b(+x: Bk.Term, +es: Gh.G, +sg: Nm.Trie<Nv.Sig>, h: Wd.En(es, sg)) -> L.Le(Nat.mul(2n, Wd.ew(S.xe(S.xo(sg, x, es), Gh.val(sg, es)))), Nat.mul(5n, Sz.sz(Gh.subst.te(x, es)))):
  +s = N.ms(S.xo(sg, x, es))
  +m = Sz.msum(s, Sz.szs(Gh.te(es)))
  L.le([Wd.ew(P.en1(P.pick(s, Gh.val(sg, es)))), m, Sz.nv(x), Sz.sz(Gh.subst.te(x, es))], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{1n}}}, L.W{5n, L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], L.M{2n, L.V{0n}}, L.M{5n, L.V{3n}}, (Wd.lb.env(P.pick(s, Gh.val(sg, es)), m, Wd.pick.lb(s, es, sg, h)), Sz.out.sz(x, sg, Gh.tns(es), None{}, None{}, Nil{}, Gh.te(es), 0n), {==}))

# the environment of a term f under one binder
def let.b(+dead: Bool, +f: Bk.Term, +es: Gh.G, +sg: Nm.Trie<Nv.Sig>, h: Wd.En(es, sg)) ->
  L.Le(Nat.mul(2n, Wd.ew(P.en1(P.pick(Nv.Mask.tail(N.ms(Nv.Term.out(sg, f, Con{dead, Gh.tns(es)}, None{}, None{}, Nil{}))), Gh.val(sg, es))))), Nat.mul(5n, Sz.sz(El.Term.subst(f, Gh.te(es), 1n)))):
  +o = Nv.Term.out(sg, f, Con{dead, Gh.tns(es)}, None{}, None{}, Nil{})
  +s = Nv.Mask.tail(N.ms(o))
  +zs = Sz.szs(Gh.te(es))
  +n = Sz.sz(El.Term.subst(f, Gh.te(es), 1n))
  +m = Sz.msum(s, zs)
  L.le([Wd.ew(P.en1(P.pick(s, Gh.val(sg, es)))), m, n], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{1n}}}, L.W{5n, L.V{1n}, L.V{2n}}], L.M{2n, L.V{0n}}, L.M{5n, L.V{2n}}, (Wd.lb.env(P.pick(s, Gh.val(sg, es)), m, Wd.pick.lb(s, es, sg, h)), Sz.rm.tail(N.ms(o), zs, n, A1.le.back(Sz.nv(f), Sz.msum(N.ms(o), Con{0n, zs}), n, Sz.out.sz(f, sg, Con{dead, Gh.tns(es)}, None{}, None{}, Nil{}, Gh.te(es), 1n))), {==}))

# Lists of arguments
# ------------------

# the values of the arguments xs
def Av(xs: List<&2, Pd.AI>, +sg: Nm.Trie<Nv.Sig>) -> Data:
  match xs:
    case Nil{}:
      Gh.Tt()
    case Con{Pd.AI{_, _, x}, rest}:
      Kt.P2(Wd.Vb(Gh.val(sg, x), Gh.tm(x)), Av(rest, sg))

def plx.con(+d: Bool, +x: Cd.Val, +l: Cd.Val) -> {Wd.pw(N.ar(d, x, l)) == Nat.add(4n+Wd.w(x), Wd.pw(l)) : Nat}:
  %Wd.pw.con(x, l) : {Wd.pw(N.ar(d, x, l)) == 2n+_ : Nat}
  Wd.pw.con(N.fl(d), Cd.Val.con{x, l})

def plx.b(xs: List<&2, Pd.AI>, +sg: Nm.Trie<Nv.Sig>, h: Av(xs, sg)) -> L.Le(Nat.mul(2n, Wd.pw(Pd.plx(sg, xs))), Nat.mul(5n, asz(Pd.agx(xs)))):
  match xs:
    case Nil{}:
      {==}
    case Con{Pd.AI{_, +q, +x}, +rest}:
      (h1, h2) = h
      +l = Pd.plx(sg, rest)
      %Equal.sym(Nat, Wd.pw(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), l)), Nat.add(4n+Wd.w(Gh.val(sg, x)), Wd.pw(l)), plx.con(Cd.Quan.is_dead(q), Gh.val(sg, x), l)) : L.Le(Nat.mul(2n, _), Nat.mul(5n, 1n+Nat.add(Sz.sz(Gh.tm(x)), asz(Pd.agx(rest)))))
      L.le([Wd.w(Gh.val(sg, x)), Wd.pw(l), Sz.sz(Gh.tm(x)), asz(Pd.agx(rest))], [L.f.M22(), L.F{L.M{2n, L.V{1n}}, L.M{5n, L.V{3n}}}], L.M{2n, L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}}, L.M{5n, L.p.C10()}, (h1, plx.b(rest, sg, h2), {==}))

# the arguments of a call that have a value, the last one first
def lst.b(R: Gh.G, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, h: Wd.An(R, sg)) -> L.Le(Nat.add(Nat.mul(2n, Wd.pw(S.lst(sg, R))), 5n), Nat.mul(5n, Sz.sz(Gh.rt(Gh.xa(R), k)))):
  match R:
    case Gh.G.arg{_, +a, +b}:
      (h1, h2) = h
      %Equal.sym(Nat, Wd.pw(Cd.Val.con{Gh.val(sg, a), S.lst(sg, b)}), Nat.add(2n+Wd.w(Gh.val(sg, a)), Wd.pw(S.lst(sg, b))), Wd.pw.con(Gh.val(sg, a), S.lst(sg, b))) : L.Le(Nat.add(Nat.mul(2n, _), 5n), Nat.mul(5n, 1n+Nat.add(Sz.sz(Gh.rt(Gh.xa(b), k)), Sz.sz(Gh.tm(a)))))
      L.le([Wd.w(Gh.val(sg, a)), Wd.pw(S.lst(sg, b)), Sz.sz(Gh.tm(a)), Sz.sz(Gh.rt(Gh.xa(b), k))], [L.f.M22(), L.f.M()], L.P{L.M{2n, L.p.P9()}, L.C{5n}}, L.M{5n, L.P{L.C{1n}, L.P{L.V{3n}, L.V{2n}}}}, (h1, lst.b(b, sg, k, h2), {==}))
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}

# the arguments that have not run, and the call
def spf.b(rest: List<&2, S.SI>, +sg: Nm.Trie<Nv.Sig>, +es: Gh.G, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +kf: List<&2, Cd.Frame>, +h: Wd.En(es, sg)) ->
  L.Le(Nat.mul(2n, Fw(S.spf(sg, rest, es, k, ds, kf))), Nat.add(Nat.mul(5n, asz(S.agS(rest, Gh.te(es)))), Nat.add(4n, Nat.mul(2n, Fw(kf))))):
  match rest:
    case Nil{}:
      L.le([Fw(kf)], rest, m.P(), L.P{L.M{5n, L.C{0n}}, L.P{L.C{4n}, L.M{2n, L.V{0n}}}}, {==})
    case Con{S.SI{+q, +x}, +r}:
      +F = S.spf(sg, r, es, k, Con{Cd.Quan.is_dead(q), ds}, kf)
      L.le([Wd.ew(S.xe(S.xo(sg, x, es), Gh.val(sg, es))), Fw(F), Sz.sz(Gh.subst.te(x, es)), asz(S.agS(r, Gh.te(es))), Fw(kf)], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{2n}}}, L.F{L.M{2n, L.V{1n}}, L.P{L.M{5n, L.V{3n}}, L.P{L.C{4n}, L.M{2n, L.V{4n}}}}}], L.M{2n, L.p.P9()}, L.P{L.M{5n, L.p.C10()}, L.P{L.C{4n}, L.M{2n, L.V{4n}}}}, (xe.b(x, es, sg, h), spf.b(r, sg, es, k, Con{Cd.Quan.is_dead(q), ds}, kf, h), {==}))

# Frames
# ------

def av.of(xs: List<&2, Pd.AI>, +t: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: S.AOk(xs, t, ds)) -> Av(xs, sg):
  match xs:
    case Nil{}:
      {==}
    case Con{Pd.AI{_, _, +x}, +rest}:
      ((_, hx), hr) = h
      (Wd.val(x, ds, sg, hx), av.of(rest, t, ds, sg, hr))

# a frame on the frames kf; cs, N: the context and the words of those below
def fr.b(f: S.Fr, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +cs: List<&2, Cx.C>, +kf: List<&2, Cd.Frame>, +N0: Nat, h: S.FrOk(f, ds), ih: L.Le(Nat.mul(2n, Fw(kf)), Nat.add(Nat.mul(5n, cns(cs)), N0))) ->
  L.Le(Nat.mul(2n, Fw(S.kfr(sg, f, kf))), Nat.add(Nat.mul(5n, cns(S.cxf(f, cs))), N0)):
  match f:
    case S.Fr.arg{_, +x, +es}:
      L.le([Wd.ew(S.xe(S.xo(sg, x, es), Gh.val(sg, es))), Fw(kf), Sz.sz(Gh.subst.te(x, es)), cns(cs), N0], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{2n}}}, f.M()], L.M{2n, L.p.P9()}, p.M(), (xe.b(x, es, sg, Wd.env(es, ds, sg, h)), ih, {==}))
    case S.Fr.fun{_, +f0}:
      (_, _, hw) = h
      L.le([Wd.ew(P.en1(Gh.val(sg, f0))), Fw(kf), Sz.sz(Gh.tm(f0)), cns(cs), N0], [L.F{L.P{L.M{2n, L.V{0n}}, L.C{3n}}, L.M{5n, L.V{2n}}}, f.M()], L.M{2n, L.p.P9()}, p.M(), (one.b(Gh.val(sg, f0), Gh.tm(f0), Wd.val(f0, ds, sg, hw)), ih, {==}))
    case S.Fr.fun0{_, _, _}:
      L.le([Fw(kf), cns(cs), N0], [L.F{L.M{2n, L.V{0n}}, L.P{L.M{5n, L.V{1n}}, L.V{2n}}}], m.P(), L.P{L.M{5n, L.P{L.P{L.C{1n}, L.C{1n}}, L.V{1n}}}, L.V{2n}}, (ih, {==}))
    case S.Fr.app{+t, +q, +x, +xs}:
      +t1 = P.en1(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), Pd.plx(sg, xs)))
      L.le([Wd.ew(t1), Fw(kf), Sz.sz(Gh.tm(x)), asz(Pd.agx(xs)), cns(cs), N0], [L.F{L.M{2n, L.P{L.C{2n}, L.V{0n}}}, L.M{5n, L.p.C10()}}, L.F{L.M{2n, L.V{1n}}, L.P{L.M{5n, L.V{4n}}, L.V{5n}}}], L.M{2n, L.p.P9()}, L.P{L.M{5n, L.P{L.p.C10(), L.V{4n}}}, L.V{5n}}, ({\{Tuple: h1 => h2 => (+l = Pd.plx(sg, xs); +W = Wd.w(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), l)); +e = {plx.con(Cd.Quan.is_dead(q), Gh.val(sg, x), l) : {2n+W == Nat.add(4n+Wd.w(Gh.val(sg, x)), Wd.pw(l)) : Nat}}; L.le([W, Wd.w(Gh.val(sg, x)), Wd.pw(l), Sz.sz(Gh.tm(x)), asz(Pd.agx(xs))], [L.W{2n, L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{4n}, L.V{1n}}, L.V{2n}}}, L.f.M(), L.F{L.M{2n, L.V{2n}}, L.M{5n, L.V{4n}}}], L.M{2n, L.P{L.C{2n}, L.p.C5()}}, L.M{5n, L.P{L.C{1n}, L.P{L.V{3n}, L.V{4n}}}}, (Sz.le.eq(2n+W, Nat.add(4n+Wd.w(Gh.val(sg, x)), Wd.pw(l)), e), h1, plx.b(xs, sg, h2), {==}))); \{}} : @h3: Av(Con{Pd.AI{t, q, x}, xs}, sg) -> L.Le(Nat.mul(2n, 2n+Wd.ew(t1)), Nat.mul(5n, asz(Pd.agx(Con{Pd.AI{t, q, x}, xs}))))}(av.of(Con{Pd.AI{t, q, x}, xs}, t, ds, sg, h)), ih, {==}))
    case S.Fr.sl{+k, _, +R, +q, +rest, +es}:
      (_, _, hR, hs, _) = h
      +F = S.spf(sg, rest, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, kf)
      +t2 = L.le([Fw(F)], Nil{}, m.P(), L.P{L.M{5n, L.C{1n}}, L.M{2n, L.V{0n}}}, {==})
      L.le([Fw(Con{S.kf.slot(R, sg), F}), Fw(F), Fw(kf), Sz.sz(Gh.rt(Gh.xa(R), k)), asz(S.agS(rest, Gh.te(es))), cns(cs), N0], [L.F{L.M{2n, L.V{0n}}, L.P{L.M{5n, L.V{3n}}, L.M{2n, L.V{1n}}}}, L.F{L.M{2n, L.V{1n}}, L.P{L.M{5n, L.V{4n}}, L.P{L.C{4n}, L.M{2n, L.V{2n}}}}}, L.F{L.M{2n, L.V{2n}}, L.P{L.M{5n, L.V{5n}}, L.V{6n}}}], L.M{2n, L.V{0n}}, L.P{L.M{5n, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.V{4n}, L.V{5n}}}}, L.V{6n}}, ({\{Gh.G.arg: +q2 => +a2 => +b2 => h4 => L.le([Wd.w(Cd.Val.con{Gh.val(sg, a2), S.lst(sg, b2)}), Fw(F), Sz.sz(Gh.rt(Gh.xa(Gh.G.arg{q2, a2, b2}), k))], [L.F{L.P{L.M{2n, L.P{L.C{2n}, L.V{0n}}}, L.C{5n}}, L.M{5n, L.V{2n}}}], L.M{2n, L.P{L.P{L.C{2n}, L.p.C5()}, L.V{1n}}}, L.P{L.M{5n, L.V{2n}}, L.M{2n, L.V{1n}}}, (lst.b(Gh.G.arg{q2, a2, b2}, sg, k, h4), {==})); \{Gh.G.lab: _ => h4 => t2; \{Gh.G.rfl: h4 => t2; \{Gh.G.opq: _ => h4 => t2; \{Gh.G.tup: _ => _ => _ => h4 => t2; \{Gh.G.bad: _ => h4 => t2; \{Gh.G.ref: _ => _ => h4 => t2; \{Gh.G.fun: _ => _ => h4 => t2; \{Gh.G.par: _ => _ => _ => _ => _ => h4 => t2; \{Gh.G.thk: _ => _ => h4 => t2; \{Gh.G.nil: h4 => t2; \{Gh.G.con: _ => _ => _ => h4 => t2; \{}}}}}}}}}}}}} : @R2: Gh.G -> @+h4: Wd.An(R2, sg) -> L.Le(Nat.mul(2n, Fw(Con{S.kf.slot(R2, sg), F})), Nat.add(Nat.mul(5n, Sz.sz(Gh.rt(Gh.xa(R2), k))), Nat.mul(2n, Fw(F))))}(R, Wd.args(R, ds, sg, hR)), spf.b(rest, sg, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, kf, Wd.env(es, ds, sg, hs)), ih, {==}))
    case S.Fr.let{+q, +f0, +es}:
      (_, hs) = h
      L.le([Wd.ew(P.en1(P.pick(Nv.Mask.tail(N.ms(Nv.Term.out(sg, f0, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{}))), Gh.val(sg, es)))), Fw(kf), Sz.sz(El.Term.subst(f0, Gh.te(es), 1n)), cns(cs), N0], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{2n}}}, f.M()], L.M{2n, L.p.P9()}, p.M(), (let.b(Cd.Quan.is_dead(q), f0, es, sg, Wd.env(es, ds, sg, hs)), ih, {==}))
    case S.Fr.tupb{_, +b, +es}:
      (_, hs) = h
      L.le([Wd.ew(S.xe(S.xo(sg, b, es), Gh.val(sg, es))), Fw(kf), Sz.sz(Gh.subst.te(b, es)), cns(cs), N0], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{2n}}}, f.M()], L.M{2n, L.p.P9()}, p.M(), (xe.b(b, es, sg, Wd.env(es, ds, sg, hs)), ih, {==}))
    case S.Fr.tupa{_, +a}:
      (_, hw) = h
      L.le([Wd.ew(P.en1(Gh.val(sg, a))), Fw(kf), Sz.sz(Gh.tm(a)), cns(cs), N0], [L.F{L.P{L.M{2n, L.V{0n}}, L.C{3n}}, L.M{5n, L.V{2n}}}, f.M()], L.M{2n, L.p.P9()}, p.M(), (one.b(Gh.val(sg, a), Gh.tm(a), Wd.val(a, ds, sg, hw)), ih, {==}))
    case S.Fr.rawb{_, +b}:
      (_, hw) = h
      L.le([Wd.ew(P.en1(Gh.val(sg, b))), Fw(kf), Sz.sz(Gh.tm(b)), cns(cs), N0], [L.F{L.P{L.M{2n, L.V{0n}}, L.C{3n}}, L.M{5n, L.V{2n}}}, f.M()], L.M{2n, L.p.P9()}, p.M(), (one.b(Gh.val(sg, b), Gh.tm(b), Wd.val(b, ds, sg, hw)), ih, {==}))
    case S.Fr.rwt{+P0, +f0, +es}:
      L.le([Wd.ew(S.xe(S.xo(sg, f0, es), Gh.val(sg, es))), Fw(kf), Sz.sz(Gh.subst.te(f0, es)), Sz.sz(El.Term.subst(P0, Gh.te(es), 2n)), cns(cs), N0], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{2n}}}, L.F{L.M{2n, L.V{1n}}, L.P{L.M{5n, L.V{4n}}, L.V{5n}}}], L.M{2n, L.p.P9()}, L.P{L.M{5n, L.P{L.P{L.C{1n}, L.P{L.V{3n}, L.V{2n}}}, L.V{4n}}}, L.V{5n}}, (xe.b(f0, es, sg, Wd.env(es, ds, sg, h)), ih, {==}))
    case S.Fr.minb{+b, +es}:
      L.le([Wd.ew(S.xe(S.xo(sg, b, es), Gh.val(sg, es))), Fw(kf), Sz.sz(Gh.subst.te(b, es)), cns(cs), N0], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{2n}}}, f.M()], L.M{2n, L.p.P9()}, p.M(), (xe.b(b, es, sg, Wd.env(es, ds, sg, h)), ih, {==}))
    case S.Fr.mina{+a}:
      (_, hw) = h
      L.le([Wd.ew(P.en1(Gh.val(sg, a))), Fw(kf), Sz.sz(Gh.tm(a)), cns(cs), N0], [L.F{L.P{L.M{2n, L.V{0n}}, L.C{3n}}, L.M{5n, L.V{2n}}}, f.M()], L.M{2n, L.p.P9()}, p.M(), (one.b(Gh.val(sg, a), Gh.tm(a), Wd.val(a, ds, sg, hw)), ih, {==}))
    case S.Fr.start{+x}:
      (_, hw) = h
      L.le([Wd.ew(P.en1(Gh.val(sg, x))), Fw(kf), Sz.sz(Gh.tm(x)), cns(cs), N0], [L.F{L.P{L.M{2n, L.V{0n}}, L.C{3n}}, L.M{5n, L.V{2n}}}, f.M()], L.M{2n, L.p.P9()}, p.M(), (one.b(Gh.val(sg, x), Gh.tm(x), Wd.val(x, ds, sg, hw)), ih, {==}))

def frames(fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kf: List<&2, Cd.Frame>, h: S.FsOk(fs, ds)) -> L.Le(Nat.mul(2n, Fw(S.kfs(sg, fs, kf))), Nat.add(Nat.mul(5n, cns(S.cx(fs))), Nat.mul(2n, Fw(kf)))):
  match fs:
    case Nil{}:
      Kt.le.refl(Nat.mul(2n, Fw(kf)))
    case Con{+f, +rest}:
      (h1, h2) = h
      fr.b(f, ds, sg, S.cx(rest), S.kfs(sg, rest, kf), Nat.mul(2n, Fw(kf)), h1, frames(rest, ds, sg, kf, h2))

# n words that have room in the term t have room with the frames fs too
def room(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kf: List<&2, Cd.Frame>, +n: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), r: L.Le(Nat.mul(2n, n), Nat.mul(5n, Sz.sz(t)))) ->
  L.Le(Nat.mul(2n, Nat.add(n, Fw(S.kfs(sg, fs, kf)))), Nat.add(Nat.mul(5n, Sz.sz(Cx.plugs(S.cx(fs), t))), Nat.mul(2n, Fw(kf)))):
  %Equal.sym(Nat, Sz.sz(Cx.plugs(S.cx(fs), t)), Nat.add(cns(S.cx(fs)), Sz.sz(t)), plugs.sz(S.cx(fs), t)) : L.Le(Nat.mul(2n, Nat.add(n, Fw(S.kfs(sg, fs, kf)))), Nat.add(Nat.mul(5n, _), Nat.mul(2n, Fw(kf))))
  L.le([n, Fw(S.kfs(sg, fs, kf)), cns(S.cx(fs)), Sz.sz(t), Fw(kf)], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{3n}}}, L.F{L.M{2n, L.V{1n}}, L.P{L.M{5n, L.V{2n}}, L.M{2n, L.V{4n}}}}], L.m.P2(), L.P{L.M{5n, L.P{L.V{2n}, L.V{3n}}}, L.M{2n, L.V{4n}}}, (r, frames(fs, ds, sg, kf, h), {==}))

# the term of s has room
def bl(+w: Nat, +ds: List<&2, Bk.Def>, +s: S.Cf, +s2: S.Cf, +kf: List<&2, Cd.Frame>, h: Pk.Hw(w, S.Bo(S.tms(s), kf))) -> Gh.Imp(S.als(s) && S.als(s2), S.Rm(w, ds, S.tms(s), kf)):
  By.bool(S.als(s) && S.als(s2), b => Gh.Imp(b, S.Rm(w, ds, S.tms(s), kf)), (0n, S.tms(s), {==}, h), {==})

# no block ends
def bz(+ds: List<&2, Bk.Def>, +s: S.Cf, +s2: S.Cf, +kf: List<&2, Cd.Frame>) -> Gh.Imp(S.als(s) && S.als(s2), S.Rm(0n, ds, S.tms(s), kf)):
  bl(0n, ds, s, s2, kf, Kt.le.of_zero(S.Bo(S.tms(s), kf)))

# Eval gets from t to u, and from u to a term with room
def pre(a: Bool, c: Bool, +w: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, -m: Nat, +u: Bk.Term, -n: Nat, +kf: List<&2, Cd.Frame>, p: S.Rv(a, a, ds, t, m, u, n), h: Gh.Imp(a && c, S.Rm(w, ds, u, kf))) -> Gh.Imp(a && c, S.Rm(w, ds, t, kf)):
  match a c:
    case True{} True{}:
      (+i, +x, +e, +hw) = h
      {\{Cx.Pg.steps: +j => ej => (-t1 = El.Eval.run(1n+j, ds, Some{t}); (Nat.add(1n+j, i), x, Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(1n+j, i), ds, Some{t}), El.Eval.run(i, ds, t1), Some{x}, Cx.run.add(1n+j, i, ds, Some{t}), (%Equal.sym(Maybe<Bk.Term>, t1, Some{u}, ej) : {El.Eval.run(i, ds, _) == Some{x} : Maybe<Bk.Term>}; e : {El.Eval.run(i, ds, t1) == Some{x} : Maybe<Bk.Term>})), hw)); \{Cx.Pg.same: e0 => _ => _ => (i, x, (%Equal.sym(Bk.Term, t, u, e0) : {El.Eval.run(i, ds, Some{_}) == Some{x} : Maybe<Bk.Term>}; e : {El.Eval.run(i, ds, Some{t}) == Some{x} : Maybe<Bk.Term>}), hw); \{}}} : @p2: Cx.Pg<ds, t, m, u, n> -> S.Rm(w, ds, t, kf)}(p)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

# a block that ends with the value v of the term t
def ret(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +v: Cd.Val, +t: Bk.Term, h: S.FsOk(fs, ds), r: Wd.Vb(v, t)) -> Pk.Hw(K.rw(v, S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), t), kf)):
  room(fs, ds, Nv.Sigs.of(ds), kf, Wd.w(v), t, h, L.le([Wd.w(v), Sz.sz(t)], [L.f.M2()], L.M{2n, L.V{0n}}, L.M{5n, L.V{1n}}, (r, {==})))

# a block that ends with two values, whose terms are parts of the term t
def ret2(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +a: Cd.Val, +b: Cd.Val, +ta: Bk.Term, +tb: Bk.Term, +t: Bk.Term, h: S.FsOk(fs, ds), ha: Wd.Vb(a, ta), hb: Wd.Vb(b, tb), l: L.Le(Nat.add(Sz.sz(ta), Sz.sz(tb)), Sz.sz(t))) ->
  Pk.Hw(K.rw2(a, b, S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), t), kf)):
  room(fs, ds, Nv.Sigs.of(ds), kf, Nat.add(Wd.w(a), Wd.w(b)), t, h, L.le([Wd.w(a), Wd.w(b), Sz.sz(ta), Sz.sz(tb), Sz.sz(t)], [L.f.M22(), L.f.M(), L.W{5n, L.P{L.V{2n}, L.V{3n}}, L.V{4n}}], L.m.P2(), L.M{5n, L.V{4n}}, (ha, hb, l, {==})))

# the arguments A of a call of k
def call(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +A: Gh.G, +k: List<&2, Word(8n)>, h: S.FsOk(fs, ds), ha: Gh.wa(A, ds)) -> Pk.Hw(K.rw(Gh.vl(Nv.Sigs.of(ds), A), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), kf)):
  +sg = Nv.Sigs.of(ds)
  room(fs, ds, sg, kf, Wd.w(Gh.vl(sg, A)), Gh.rt(Gh.xa(A), k), h, L.le([Wd.w(Gh.vl(sg, A)), Wd.pw(Gh.vl(sg, A)), Sz.sz(Gh.rt(Gh.xa(A), k))], [L.W{2n, L.V{0n}, L.V{1n}}, L.F{L.P{L.M{2n, L.V{1n}}, L.C{5n}}, L.M{5n, L.V{2n}}}], L.M{2n, L.V{0n}}, L.M{5n, L.V{2n}}, (Wd.list.pw(Gh.vl(sg, A)), Wd.args.pw(A, sg, k, Wd.args(A, ds, sg, ha)), {==})))

# a raw run of a term of a nodes under a frame that holds e words
def under(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +a: Nat, +e: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), r: L.Le(Nat.add(Nat.mul(5n, a), Nat.mul(2n, 2n+e)), Nat.mul(5n, Sz.sz(t)))) ->
  L.Le(Nat.add(Nat.mul(5n, a), Nat.mul(2n, Nat.add(2n+e, Fw(S.kfs(Nv.Sigs.of(ds), fs, kf))))), S.Bo(Cx.plugs(S.cx(fs), t), kf)):
  %Equal.sym(Nat, Sz.sz(Cx.plugs(S.cx(fs), t)), Nat.add(cns(S.cx(fs)), Sz.sz(t)), plugs.sz(S.cx(fs), t)) : L.Le(Nat.add(Nat.mul(5n, a), Nat.mul(2n, Nat.add(2n+e, Fw(S.kfs(Nv.Sigs.of(ds), fs, kf))))), Nat.add(Nat.mul(5n, _), Nat.mul(2n, Fw(kf))))
  L.le([a, e, Fw(S.kfs(Nv.Sigs.of(ds), fs, kf)), cns(S.cx(fs)), Sz.sz(t), Fw(kf)], [L.F{L.P{L.M{5n, L.V{0n}}, L.M{2n, L.P{L.C{2n}, L.V{1n}}}}, L.M{5n, L.V{4n}}}, L.F{L.M{2n, L.V{2n}}, L.P{L.M{5n, L.V{3n}}, L.M{2n, L.V{5n}}}}], L.P{L.M{5n, L.V{0n}}, L.M{2n, L.P{L.P{L.C{2n}, L.V{1n}}, L.V{2n}}}}, L.P{L.M{5n, L.P{L.V{3n}, L.V{4n}}}, L.M{2n, L.V{5n}}}, (r, frames(fs, ds, Nv.Sigs.of(ds), kf, h), {==}))

# a term t on the frames fs
def rb(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +t: Bk.Term, h: S.FsOk(fs, ds)) -> L.Le(S.Bo(t, S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), t), kf)):
  %Equal.sym(Nat, Sz.sz(Cx.plugs(S.cx(fs), t)), Nat.add(cns(S.cx(fs)), Sz.sz(t)), plugs.sz(S.cx(fs), t)) : L.Le(S.Bo(t, S.kfs(Nv.Sigs.of(ds), fs, kf)), Nat.add(Nat.mul(5n, _), Nat.mul(2n, Fw(kf))))
  L.le([Fw(S.kfs(Nv.Sigs.of(ds), fs, kf)), cns(S.cx(fs)), Sz.sz(t), Fw(kf)], [L.F{L.M{2n, L.V{0n}}, L.P{L.M{5n, L.V{1n}}, L.M{2n, L.V{3n}}}}], L.P{L.M{5n, L.V{2n}}, L.M{2n, L.V{0n}}}, L.P{L.M{5n, L.P{L.V{1n}, L.V{2n}}}, L.M{2n, L.V{3n}}}, (frames(fs, ds, Nv.Sigs.of(ds), kf, h), {==}))

# The frames of a call
# --------------------

# X words, twice, with the frames of the arguments that have not run; the term t has room for them
def spx(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +rest: List<&2, S.SI>, +es: Gh.G, +k: List<&2, Word(8n)>, +dd: List<&2, Bool>, +X: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), hs: Gh.we(es, ds), r: L.Le(Nat.add(X, 4n), Nat.mul(5n, Sz.sz(t)))) ->
  L.Le(Nat.add(X, Nat.mul(2n, Fw(S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf))))), S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)):
  +sg = Nv.Sigs.of(ds)
  +F = S.kfs(sg, fs, kf)
  +G = S.spf(sg, rest, es, k, dd, F)
  +xs = S.agS(rest, Gh.te(es))
  -t1 = Cx.plugs(S.cx(fs), El.Term.spine(xs, t))
  %Equal.sym(Nat, Sz.sz(t1), Nat.add(cns(S.cx(fs)), Nat.add(asz(xs), Sz.sz(t))), (%spine.sz(xs, t) : {Sz.sz(t1) == Nat.add(cns(S.cx(fs)), _) : Nat}; plugs.sz(S.cx(fs), El.Term.spine(xs, t)))) : L.Le(Nat.add(X, Nat.mul(2n, Fw(G))), Nat.add(Nat.mul(5n, _), Nat.mul(2n, Fw(kf))))
  L.le([X, Fw(G), Fw(F), cns(S.cx(fs)), asz(xs), Sz.sz(t), Fw(kf)], [L.F{L.P{L.V{0n}, L.C{4n}}, L.M{5n, L.V{5n}}}, L.F{L.M{2n, L.V{1n}}, L.P{L.M{5n, L.V{4n}}, L.P{L.C{4n}, L.M{2n, L.V{2n}}}}}, L.F{L.M{2n, L.V{2n}}, L.P{L.M{5n, L.V{3n}}, L.M{2n, L.V{6n}}}}], L.P{L.V{0n}, L.M{2n, L.V{1n}}}, L.P{L.M{5n, L.p.V2()}, L.M{2n, L.V{6n}}}, (r, spf.b(rest, sg, es, k, dd, F, Wd.env(es, ds, sg, hs)), frames(fs, ds, sg, kf, h), {==}))

def sp.end(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +rest: List<&2, S.SI>, +es: Gh.G, +k: List<&2, Word(8n)>, +dd: List<&2, Bool>, +n: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), hs: Gh.we(es, ds), r: L.Le(Nat.add(Nat.mul(2n, n), 4n), Nat.mul(5n, Sz.sz(t)))) ->
  Pk.Hw(Nat.add(n, Fw(S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf)))), S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)):
  +G = S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf))
  +B = S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)
  L.le([n, Fw(G), B], [L.F{L.P{L.M{2n, L.V{0n}}, L.M{2n, L.V{1n}}}, L.V{2n}}], L.m.P2(), L.V{2n}, (spx(fs, ds, kf, rest, es, k, dd, Nat.mul(2n, n), t, h, hs, r), {==}))

# a raw run of a term of a nodes under a frame that holds e words
def sp.raw(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +rest: List<&2, S.SI>, +es: Gh.G, +k: List<&2, Word(8n)>, +dd: List<&2, Bool>, +a: Nat, +e: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), hs: Gh.we(es, ds), r: L.Le(Nat.add(Nat.add(Nat.mul(5n, a), Nat.mul(2n, 2n+e)), 4n), Nat.mul(5n, Sz.sz(t)))) ->
  L.Le(Nat.add(Nat.mul(5n, a), Nat.mul(2n, Nat.add(2n+e, Fw(S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf)))))), S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)):
  +G = S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf))
  +B = S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)
  L.le([a, e, Fw(G), B], [L.F{L.P{L.P{L.M{5n, L.V{0n}}, L.M{2n, L.P{L.C{2n}, L.V{1n}}}}, L.M{2n, L.V{2n}}}, L.V{3n}}], L.P{L.M{5n, L.V{0n}}, L.M{2n, L.P{L.P{L.C{2n}, L.V{1n}}, L.V{2n}}}}, L.V{3n}, (spx(fs, ds, kf, rest, es, k, dd, Nat.add(Nat.mul(5n, a), Nat.mul(2n, 2n+e)), t, h, hs, r), {==}))

# the list of the values of the arguments A, which are not none
def lst.end(+q: Bk.Quan, +a: Gh.G, +R: Gh.G, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: Wd.An(Gh.G.arg{q, a, R}, Nv.Sigs.of(ds))) -> L.Le(Nat.add(Nat.mul(2n, Wd.w(S.lst(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}))), 4n), Nat.mul(5n, Sz.sz(Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k)))):
  +sg = Nv.Sigs.of(ds)
  +A = {Gh.G.arg{q, a, R} : Gh.G}
  L.le([Wd.w(S.lst(sg, A)), Sz.sz(Gh.rt(Gh.xa(A), k))], [L.F{L.P{L.M{2n, L.P{L.C{2n}, L.V{0n}}}, L.C{5n}}, L.M{5n, L.V{1n}}}], L.P{L.M{2n, L.V{0n}}, L.C{4n}}, L.M{5n, L.V{1n}}, (lst.b(A, sg, k, h), {==}))
