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
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz
import ./words.bend as Wd
import ./peak.bend as Pk
import ./state.bend as S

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
      Equal.trans(Nat, Sz.sz(El.Term.spine(rest, Bk.Term.App{q, t, x})), Nat.add(asz(rest), 1n+Nat.add(Sz.sz(t), Sz.sz(x))), Nat.add(1n+Nat.add(Sz.sz(x), asz(rest)), Sz.sz(t)), spine.sz(rest, Bk.Term.App{q, t, x}), Li.lineq([asz(rest), Sz.sz(t), Sz.sz(x)], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}))

def plug.sz(c: Cx.C, +t: Bk.Term) -> {Sz.sz(Cx.plug(c, t)) == Nat.add(cn(c), Sz.sz(t)) : Nat}:
  match c:
    case Cx.C.arg{_, +x}:
      Li.lineq([Sz.sz(t), Sz.sz(x)], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, {==})
    case Cx.C.fun{_, +x}:
      {==}
    case Cx.C.let{_, +x}:
      Li.lineq([Sz.sz(t), Sz.sz(x)], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, {==})
    case Cx.C.tupb{_, +x}:
      Li.lineq([Sz.sz(t), Sz.sz(x)], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, {==})
    case Cx.C.tupa{_, +x}:
      {==}
    case Cx.C.rwt{+x, +y}:
      Li.lineq([Sz.sz(t), Sz.sz(x), Sz.sz(y)], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{0n}}, {==})
    case Cx.C.minb{+x}:
      Li.lineq([Sz.sz(t), Sz.sz(x)], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, {==})
    case Cx.C.mina{+x}:
      {==}
    case Cx.C.args{+xs}:
      spine.sz(xs, t)

def plugs.sz(cs: List<&2, Cx.C>, +t: Bk.Term) -> {Sz.sz(Cx.plugs(cs, t)) == Nat.add(cns(cs), Sz.sz(t)) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      Equal.trans(Nat, Sz.sz(Cx.plugs(rest, Cx.plug(c, t))), Nat.add(cns(rest), Sz.sz(Cx.plug(c, t))), Nat.add(Nat.add(cn(c), cns(rest)), Sz.sz(t)), plugs.sz(rest, Cx.plug(c, t)),
        Equal.trans(Nat, Nat.add(cns(rest), Sz.sz(Cx.plug(c, t))), Nat.add(cns(rest), Nat.add(cn(c), Sz.sz(t))), Nat.add(Nat.add(cn(c), cns(rest)), Sz.sz(t)), Equal.cong(Nat, Nat, n => Nat.add(cns(rest), n), Sz.sz(Cx.plug(c, t)), Nat.add(cn(c), Sz.sz(t)), plug.sz(c, t)), Li.lineq([cns(rest), cn(c), Sz.sz(t)], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, {==})))

# Captured values
# ---------------

def one.b(+v: Cd.Val, +t: Bk.Term, h: Wd.Vb(v, t)) -> Li.Le(Nat.add(Nat.mul(2n, Wd.ew(P.en1(v))), 3n), Nat.mul(5n, Sz.sz(t))):
  Li.lin([Wd.ew(P.en1(v)), Wd.w(v), Sz.sz(t)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}, {==}, (Wd.ew.one(v), h, {==}))

# the environment of the code of x
def xe.b(+x: Bk.Term, +es: Gh.G, +sg: Nm.Trie<Nv.Sig>, h: Wd.En(es, sg)) -> Li.Le(Nat.mul(2n, Wd.ew(S.xe(S.xo(sg, x, es), Gh.val(sg, es)))), Nat.mul(5n, Sz.sz(El.Term.subst(x, Gh.te(es), 0n)))):
  +s = N.ms(S.xo(sg, x, es))
  +m = Sz.msum(s, Sz.szs(Gh.te(es)))
  Li.lin([Wd.ew(P.en1(P.pick(s, Gh.val(sg, es)))), m, Sz.nv(x), Sz.sz(El.Term.subst(x, Gh.te(es), 0n))], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}, Li.Hy{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}, {==}, (Wd.lb.env(P.pick(s, Gh.val(sg, es)), m, Wd.pick.lb(s, es, sg, h)), Sz.out.sz(x, sg, Gh.tns(es), None{}, None{}, Nil{}, Gh.te(es), 0n), {==}))

# the environment of a term f under one binder
def let.b(+dead: Bool, +f: Bk.Term, +es: Gh.G, +sg: Nm.Trie<Nv.Sig>, h: Wd.En(es, sg)) ->
  Li.Le(Nat.mul(2n, Wd.ew(P.en1(P.pick(Nv.Mask.tail(N.ms(Nv.Term.out(sg, f, Con{dead, Gh.tns(es)}, None{}, None{}, Nil{}))), Gh.val(sg, es))))), Nat.mul(5n, Sz.sz(El.Term.subst(f, Gh.te(es), 1n)))):
  +o = Nv.Term.out(sg, f, Con{dead, Gh.tns(es)}, None{}, None{}, Nil{})
  +s = Nv.Mask.tail(N.ms(o))
  +zs = Sz.szs(Gh.te(es))
  +n = Sz.sz(El.Term.subst(f, Gh.te(es), 1n))
  +m = Sz.msum(s, zs)
  Li.lin([Wd.ew(P.en1(P.pick(s, Gh.val(sg, es)))), m, n], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}, Li.Hy{5n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}, {==}, (Wd.lb.env(P.pick(s, Gh.val(sg, es)), m, Wd.pick.lb(s, es, sg, h)), Sz.rm.tail(N.ms(o), zs, n, Sz.drop(Sz.nv(f), Sz.msum(N.ms(o), Con{0n, zs}), n, Sz.out.sz(f, sg, Con{dead, Gh.tns(es)}, None{}, None{}, Nil{}, Gh.te(es), 1n))), {==}))

# Lists of arguments
# ------------------

# the values of the arguments xs
def Av(xs: List<&2, Pd.AI>, +sg: Nm.Trie<Nv.Sig>) -> Data:
  match xs:
    case Nil{}:
      Gh.Tt()
    case Con{Pd.AI{_, _, x}, rest}:
      K.P2(Wd.Vb(Gh.val(sg, x), Gh.tm(x)), Av(rest, sg))

def plx.con(+d: Bool, +x: Cd.Val, +l: Cd.Val) -> {Wd.pw(N.ar(d, x, l)) == Nat.add(4n+Wd.w(x), Wd.pw(l)) : Nat}:
  Equal.trans(Nat, Wd.pw(N.ar(d, x, l)), 2n+Wd.pw(Cd.Val.con{x, l}), Nat.add(4n+Wd.w(x), Wd.pw(l)), Wd.pw.con(N.fl(d), Cd.Val.con{x, l}), Equal.cong(Nat, Nat, n => 2n+n, Wd.pw(Cd.Val.con{x, l}), Nat.add(2n+Wd.w(x), Wd.pw(l)), Wd.pw.con(x, l)))

def plx.b(xs: List<&2, Pd.AI>, +sg: Nm.Trie<Nv.Sig>, h: Av(xs, sg)) -> Li.Le(Nat.mul(2n, Wd.pw(Pd.plx(sg, xs))), Nat.mul(5n, asz(Pd.agx(xs)))):
  match xs:
    case Nil{}:
      {==}
    case Con{Pd.AI{+t, +q, +x}, +rest}:
      (h1, h2) = h
      +l = Pd.plx(sg, rest)
      %Equal.sym(Nat, Wd.pw(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), l)), Nat.add(4n+Wd.w(Gh.val(sg, x)), Wd.pw(l)), plx.con(Cd.Quan.is_dead(q), Gh.val(sg, x), l)) : Li.Le(Nat.mul(2n, _), Nat.mul(5n, 1n+Nat.add(Sz.sz(Gh.tm(x)), asz(Pd.agx(rest)))))
      Li.lin([Wd.w(Gh.val(sg, x)), Wd.pw(l), Sz.sz(Gh.tm(x)), asz(Pd.agx(rest))], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, {==}, (h1, plx.b(rest, sg, h2), {==}))

# one argument or more, in a frame
def app.b(+t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, +sg: Nm.Trie<Nv.Sig>, h: Av(Con{Pd.AI{t, q, x}, xs}, sg)) ->
  Li.Le(Nat.mul(2n, 2n+Wd.ew(P.en1(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), Pd.plx(sg, xs))))), Nat.mul(5n, asz(Pd.agx(Con{Pd.AI{t, q, x}, xs})))):
  (h1, h2) = h
  +l = Pd.plx(sg, xs)
  +W = Wd.w(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), l))
  +e = {plx.con(Cd.Quan.is_dead(q), Gh.val(sg, x), l) : {2n+W == Nat.add(4n+Wd.w(Gh.val(sg, x)), Wd.pw(l)) : Nat}}
  Li.lin([W, Wd.w(Gh.val(sg, x)), Wd.pw(l), Sz.sz(Gh.tm(x)), asz(Pd.agx(xs))], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.mul{5n, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, (Sz.le.eq(2n+W, Nat.add(4n+Wd.w(Gh.val(sg, x)), Wd.pw(l)), e), h1, plx.b(xs, sg, h2), {==}))

# the arguments of a call that have a value, the last one first
def lst.b(R: Gh.G, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, h: Wd.An(R, sg)) -> Li.Le(Nat.add(Nat.mul(2n, Wd.pw(S.lst(sg, R))), 5n), Nat.mul(5n, Sz.sz(Gh.rt(Gh.xa(R), k)))):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      (h1, h2) = h
      %Equal.sym(Nat, Wd.pw(Cd.Val.con{Gh.val(sg, a), S.lst(sg, b)}), Nat.add(2n+Wd.w(Gh.val(sg, a)), Wd.pw(S.lst(sg, b))), Wd.pw.con(Gh.val(sg, a), S.lst(sg, b))) : Li.Le(Nat.add(Nat.mul(2n, _), 5n), Nat.mul(5n, 1n+Nat.add(Sz.sz(Gh.rt(Gh.xa(b), k)), Sz.sz(Gh.tm(a)))))
      Li.lin([Wd.w(Gh.val(sg, a)), Wd.pw(S.lst(sg, b)), Sz.sz(Gh.tm(a)), Sz.sz(Gh.rt(Gh.xa(b), k))], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, {==}, (h1, lst.b(b, sg, k, h2), {==}))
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

def slot.b(R: Gh.G, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +F: List<&2, Cd.Frame>, +h: Wd.An(R, sg)) -> Li.Le(Nat.mul(2n, Fw(Con{S.kf.slot(R, sg), F})), Nat.add(Nat.mul(5n, Sz.sz(Gh.rt(Gh.xa(R), k))), Nat.mul(2n, Fw(F)))):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      Li.lin([Wd.w(Cd.Val.con{Gh.val(sg, a), S.lst(sg, b)}), Fw(F), Sz.sz(Gh.rt(Gh.xa(Gh.G.arg{q, a, b}), k))], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{2n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, (lst.b(Gh.G.arg{q, a, b}, sg, k, h), {==}))
    case Gh.G.lab{_}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.rfl{}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.opq{_}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.tup{_, _, _}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.bad{_}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.ref{_, _}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.fun{_, _}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.par{_, _, _, _, _}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.thk{_, _}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.nil{}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})
    case Gh.G.con{_, _, _}:
      Li.lin([Fw(F)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})

# the arguments that have not run, and the call
def spf.b(rest: List<&2, S.SI>, +sg: Nm.Trie<Nv.Sig>, +es: Gh.G, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +kf: List<&2, Cd.Frame>, +h: Wd.En(es, sg)) ->
  Li.Le(Nat.mul(2n, Fw(S.spf(sg, rest, es, k, ds, kf))), Nat.add(Nat.mul(5n, asz(S.agS(rest, Gh.te(es)))), Nat.add(4n, Nat.mul(2n, Fw(kf))))):
  match rest:
    case Nil{}:
      Li.lin([Fw(kf)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}}, {==}, {==})
    case Con{S.SI{+q, +x}, +r}:
      +F = S.spf(sg, r, es, k, Con{Cd.Quan.is_dead(q), ds}, kf)
      Li.lin([Wd.ew(S.xe(S.xo(sg, x, es), Gh.val(sg, es))), Fw(F), Sz.sz(El.Term.subst(x, Gh.te(es), 0n)), asz(S.agS(r, Gh.te(es))), Fw(kf)], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}}, {==}, (xe.b(x, es, sg, h), spf.b(r, sg, es, k, Con{Cd.Quan.is_dead(q), ds}, kf, h), {==}))

# Frames
# ------

def av.of(xs: List<&2, Pd.AI>, +t: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: S.AOk(xs, t, ds)) -> Av(xs, sg):
  match xs:
    case Nil{}:
      {==}
    case Con{Pd.AI{_, +q, +x}, +rest}:
      ((_, hx), hr) = h
      (Wd.val(x, ds, sg, hx), av.of(rest, t, ds, sg, hr))

# a frame on the frames kf; cs, N: the context and the words of those below
def fr.b(f: S.Fr, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +cs: List<&2, Cx.C>, +kf: List<&2, Cd.Frame>, +N0: Nat, h: S.FrOk(f, ds), ih: Li.Le(Nat.mul(2n, Fw(kf)), Nat.add(Nat.mul(5n, cns(cs)), N0))) ->
  Li.Le(Nat.mul(2n, Fw(S.kfr(sg, f, kf))), Nat.add(Nat.mul(5n, cns(S.cxf(f, cs))), N0)):
  match f:
    case S.Fr.arg{+q, +x, +es}:
      Li.lin([Wd.ew(S.xe(S.xo(sg, x, es), Gh.val(sg, es))), Fw(kf), Sz.sz(El.Term.subst(x, Gh.te(es), 0n)), cns(cs), N0], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (xe.b(x, es, sg, Wd.env(es, ds, sg, h)), ih, {==}))
    case S.Fr.fun{+q, +f0}:
      (_, _, hw) = h
      Li.lin([Wd.ew(P.en1(Gh.val(sg, f0))), Fw(kf), Sz.sz(Gh.tm(f0)), cns(cs), N0], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (one.b(Gh.val(sg, f0), Gh.tm(f0), Wd.val(f0, ds, sg, hw)), ih, {==}))
    case S.Fr.fun0{+q, +k, _}:
      Li.lin([Fw(kf), cns(cs), N0], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.k{1n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case S.Fr.app{+t, +q, +x, +xs}:
      Li.lin([Wd.ew(P.en1(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), Pd.plx(sg, xs)))), Fw(kf), Sz.sz(Gh.tm(x)), asz(Pd.agx(xs)), cns(cs), N0], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, (app.b(t, q, x, xs, sg, av.of(Con{Pd.AI{t, q, x}, xs}, t, ds, sg, h)), ih, {==}))
    case S.Fr.sl{+k, +v, +R, +q, +rest, +es}:
      (_, _, hR, hs, _) = h
      +F = S.spf(sg, rest, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, kf)
      Li.lin([Fw(Con{S.kf.slot(R, sg), F}), Fw(F), Fw(kf), Sz.sz(Gh.rt(Gh.xa(R), k)), asz(S.agS(rest, Gh.te(es))), cns(cs), N0], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{5n}}, Li.Ex.v{6n}}}], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}}, {==}, (slot.b(R, sg, k, F, Wd.args(R, ds, sg, hR)), spf.b(rest, sg, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, kf, Wd.env(es, ds, sg, hs)), ih, {==}))
    case S.Fr.let{+q, +f0, +es}:
      (_, hs) = h
      Li.lin([Wd.ew(P.en1(P.pick(Nv.Mask.tail(N.ms(Nv.Term.out(sg, f0, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{}))), Gh.val(sg, es)))), Fw(kf), Sz.sz(El.Term.subst(f0, Gh.te(es), 1n)), cns(cs), N0], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (let.b(Cd.Quan.is_dead(q), f0, es, sg, Wd.env(es, ds, sg, hs)), ih, {==}))
    case S.Fr.tupb{+q, +b, +es}:
      (_, hs) = h
      Li.lin([Wd.ew(S.xe(S.xo(sg, b, es), Gh.val(sg, es))), Fw(kf), Sz.sz(El.Term.subst(b, Gh.te(es), 0n)), cns(cs), N0], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (xe.b(b, es, sg, Wd.env(es, ds, sg, hs)), ih, {==}))
    case S.Fr.tupa{+q, +a}:
      (_, hw) = h
      Li.lin([Wd.ew(P.en1(Gh.val(sg, a))), Fw(kf), Sz.sz(Gh.tm(a)), cns(cs), N0], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (one.b(Gh.val(sg, a), Gh.tm(a), Wd.val(a, ds, sg, hw)), ih, {==}))
    case S.Fr.rawb{+q, +b}:
      (_, hw) = h
      Li.lin([Wd.ew(P.en1(Gh.val(sg, b))), Fw(kf), Sz.sz(Gh.tm(b)), cns(cs), N0], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (one.b(Gh.val(sg, b), Gh.tm(b), Wd.val(b, ds, sg, hw)), ih, {==}))
    case S.Fr.rwt{+P0, +f0, +es}:
      Li.lin([Wd.ew(S.xe(S.xo(sg, f0, es), Gh.val(sg, es))), Fw(kf), Sz.sz(El.Term.subst(f0, Gh.te(es), 0n)), Sz.sz(El.Term.subst(P0, Gh.te(es), 2n)), cns(cs), N0], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, (xe.b(f0, es, sg, Wd.env(es, ds, sg, h)), ih, {==}))
    case S.Fr.minb{+b, +es}:
      Li.lin([Wd.ew(S.xe(S.xo(sg, b, es), Gh.val(sg, es))), Fw(kf), Sz.sz(El.Term.subst(b, Gh.te(es), 0n)), cns(cs), N0], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (xe.b(b, es, sg, Wd.env(es, ds, sg, h)), ih, {==}))
    case S.Fr.mina{+a}:
      (_, hw) = h
      Li.lin([Wd.ew(P.en1(Gh.val(sg, a))), Fw(kf), Sz.sz(Gh.tm(a)), cns(cs), N0], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (one.b(Gh.val(sg, a), Gh.tm(a), Wd.val(a, ds, sg, hw)), ih, {==}))
    case S.Fr.start{+x}:
      (_, hw) = h
      Li.lin([Wd.ew(P.en1(Gh.val(sg, x))), Fw(kf), Sz.sz(Gh.tm(x)), cns(cs), N0], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (one.b(Gh.val(sg, x), Gh.tm(x), Wd.val(x, ds, sg, hw)), ih, {==}))

def frames(fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kf: List<&2, Cd.Frame>, h: S.FsOk(fs, ds)) -> Li.Le(Nat.mul(2n, Fw(S.kfs(sg, fs, kf))), Nat.add(Nat.mul(5n, cns(S.cx(fs))), Nat.mul(2n, Fw(kf)))):
  match fs:
    case Nil{}:
      Sz.le.refl(Nat.mul(2n, Fw(kf)))
    case Con{+f, +rest}:
      (h1, h2) = h
      fr.b(f, ds, sg, S.cx(rest), S.kfs(sg, rest, kf), Nat.mul(2n, Fw(kf)), h1, frames(rest, ds, sg, kf, h2))

# n words that have room in the term t have room with the frames fs too
def room(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kf: List<&2, Cd.Frame>, +n: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), r: Li.Le(Nat.mul(2n, n), Nat.mul(5n, Sz.sz(t)))) ->
  Li.Le(Nat.mul(2n, Nat.add(n, Fw(S.kfs(sg, fs, kf)))), Nat.add(Nat.mul(5n, Sz.sz(Cx.plugs(S.cx(fs), t))), Nat.mul(2n, Fw(kf)))):
  %Equal.sym(Nat, Sz.sz(Cx.plugs(S.cx(fs), t)), Nat.add(cns(S.cx(fs)), Sz.sz(t)), plugs.sz(S.cx(fs), t)) : Li.Le(Nat.mul(2n, Nat.add(n, Fw(S.kfs(sg, fs, kf)))), Nat.add(Nat.mul(5n, _), Nat.mul(2n, Fw(kf))))
  Li.lin([n, Fw(S.kfs(sg, fs, kf)), cns(S.cx(fs)), Sz.sz(t), Fw(kf)], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{2n}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, {==}, (r, frames(fs, ds, sg, kf, h), {==}))

# Moves
# -----

def imp(b: Bool, A: Data, h: A) -> Gh.Imp(b, A):
  match b:
    case True{}:
      h
    case False{}:
      {==}

# the term of s has room
def bl(+w: Nat, +ds: List<&2, Bk.Def>, +s: S.Cf, +s2: S.Cf, +kf: List<&2, Cd.Frame>, h: Pk.Hw(w, S.Bo(S.tms(s), kf))) -> Gh.Imp(S.als(s) && S.als(s2), S.Rm(w, ds, S.tms(s), kf)):
  imp(S.als(s) && S.als(s2), S.Rm(w, ds, S.tms(s), kf), (0n, S.tms(s), {==}, h))

# no block ends
def bz(+ds: List<&2, Bk.Def>, +s: S.Cf, +s2: S.Cf, +kf: List<&2, Cd.Frame>) -> Gh.Imp(S.als(s) && S.als(s2), S.Rm(0n, ds, S.tms(s), kf)):
  bl(0n, ds, s, s2, kf, Pk.hw.zero(S.Bo(S.tms(s), kf)))

def br.pg(+w: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, -m: Nat, +u: Bk.Term, -n: Nat, +kf: List<&2, Cd.Frame>, p: Cx.Pg<ds, t, m, u, n>, h: Pk.Hw(w, S.Bo(u, kf))) -> S.Rm(w, ds, t, kf):
  match p:
    case Cx.Pg.steps{+j, e}:
      (1n+j, u, e, h)
    case Cx.Pg.same{e, _, _}:
      (0n, t, {==}, (%Equal.sym(Bk.Term, t, u, e) : Pk.Hw(w, S.Bo(_, kf)); h : Pk.Hw(w, S.Bo(t, kf))))

def br.go(a: Bool, b: Bool, +w: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, -m: Nat, +u: Bk.Term, -n: Nat, +kf: List<&2, Cd.Frame>, r: S.Rv(a, b, ds, t, m, u, n), h: Pk.Hw(w, S.Bo(u, kf))) -> Gh.Imp(a && b, S.Rm(w, ds, t, kf)):
  match a b:
    case True{} True{}:
      br.pg(w, ds, t, m, u, n, kf, r, h)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

# the term of s2 has room
def br(+w: Nat, +ds: List<&2, Bk.Def>, +s: S.Cf, +s2: S.Cf, +kf: List<&2, Cd.Frame>, r: S.Rv(S.als(s), S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)), h: Pk.Hw(w, S.Bo(S.tms(s2), kf))) -> Gh.Imp(S.als(s) && S.als(s2), S.Rm(w, ds, S.tms(s), kf)):
  br.go(S.als(s), S.als(s2), w, ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), kf, r, h)

def pre.go(+w: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, -m: Nat, +u: Bk.Term, -n: Nat, +kf: List<&2, Cd.Frame>, p: Cx.Pg<ds, t, m, u, n>, +i: Nat, +x: Bk.Term, +e: {El.Eval.run(i, ds, Some{u}) == Some{x} : Maybe<Bk.Term>}, hw: Pk.Hw(w, S.Bo(x, kf))) -> S.Rm(w, ds, t, kf):
  match p:
    case Cx.Pg.steps{+j, +ej}:
      (Nat.add(1n+j, i), x, Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(1n+j, i), ds, Some{t}), El.Eval.run(i, ds, El.Eval.run(1n+j, ds, Some{t})), Some{x}, Cx.run.add(1n+j, i, ds, Some{t}),
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(1n+j, ds, Some{t}), Some{u}, ej) : {El.Eval.run(i, ds, _) == Some{x} : Maybe<Bk.Term>}; e : {El.Eval.run(i, ds, El.Eval.run(1n+j, ds, Some{t})) == Some{x} : Maybe<Bk.Term>})), hw)
    case Cx.Pg.same{e0, _, _}:
      (i, x, (%Equal.sym(Bk.Term, t, u, e0) : {El.Eval.run(i, ds, Some{_}) == Some{x} : Maybe<Bk.Term>}; e : {El.Eval.run(i, ds, Some{t}) == Some{x} : Maybe<Bk.Term>}), hw)

def pre.pg(+w: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, -m: Nat, +u: Bk.Term, -n: Nat, +kf: List<&2, Cd.Frame>, p: Cx.Pg<ds, t, m, u, n>, +h: S.Rm(w, ds, u, kf)) -> S.Rm(w, ds, t, kf):
  (+i, +x, +e, +hw) = h
  pre.go(w, ds, t, m, u, n, kf, p, i, x, e, hw)

# Eval gets from t to u, and from u to a term with room
def pre(a: Bool, c: Bool, +w: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, -m: Nat, +u: Bk.Term, -n: Nat, +kf: List<&2, Cd.Frame>, p: S.Rv(a, a, ds, t, m, u, n), h: Gh.Imp(a && c, S.Rm(w, ds, u, kf))) -> Gh.Imp(a && c, S.Rm(w, ds, t, kf)):
  match a c:
    case True{} True{}:
      pre.pg(w, ds, t, m, u, n, kf, p, h)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

# a block that ends with the value v of the term t
def ret(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +v: Cd.Val, +t: Bk.Term, h: S.FsOk(fs, ds), r: Wd.Vb(v, t)) -> Pk.Hw(K.rw(v, S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), t), kf)):
  room(fs, ds, Nv.Sigs.of(ds), kf, Wd.w(v), t, h, Li.lin([Wd.w(v), Sz.sz(t)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (r, {==})))

# a block that ends with two values, whose terms are parts of the term t
def ret2(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +a: Cd.Val, +b: Cd.Val, +ta: Bk.Term, +tb: Bk.Term, +t: Bk.Term, h: S.FsOk(fs, ds), ha: Wd.Vb(a, ta), hb: Wd.Vb(b, tb), l: Li.Le(Nat.add(Sz.sz(ta), Sz.sz(tb)), Sz.sz(t))) ->
  Pk.Hw(K.rw2(a, b, S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), t), kf)):
  room(fs, ds, Nv.Sigs.of(ds), kf, Nat.add(Wd.w(a), Wd.w(b)), t, h, Li.lin([Wd.w(a), Wd.w(b), Sz.sz(ta), Sz.sz(tb), Sz.sz(t)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}, Li.Hy{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.mul{5n, Li.Ex.v{4n}}, {==}, (ha, hb, l, {==})))

# the arguments A of a call of k
def call(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +A: Gh.G, +k: List<&2, Word(8n)>, h: S.FsOk(fs, ds), ha: Gh.wa(A, ds)) -> Pk.Hw(K.rw(Gh.vl(Nv.Sigs.of(ds), A), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), kf)):
  +sg = Nv.Sigs.of(ds)
  room(fs, ds, sg, kf, Wd.w(Gh.vl(sg, A)), Gh.rt(Gh.xa(A), k), h, Li.lin([Wd.w(Gh.vl(sg, A)), Wd.pw(Gh.vl(sg, A)), Sz.sz(Gh.rt(Gh.xa(A), k))], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}, {==}, (Wd.list.pw(Gh.vl(sg, A)), Wd.args.pw(A, sg, k, Wd.args(A, ds, sg, ha)), {==})))

# only the frames
def only(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +t: Bk.Term, h: S.FsOk(fs, ds)) -> Pk.Hw(Fw(S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), t), kf)):
  room(fs, ds, Nv.Sigs.of(ds), kf, 0n, t, h, Li.le.zero(Nat.mul(5n, Sz.sz(t))))

def up(n: Nat) -> Li.Le(n, 1n+n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      up(p)

# g takes the arguments xs
def apply(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +xs: List<&2, Pd.AI>, h: S.FsOk(fs, ds), hg: Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), Gh.tm(g)), ha: Av(xs, Nv.Sigs.of(ds))) ->
  Pk.Hw(K.rw2(Gh.val(Nv.Sigs.of(ds), g), Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), Gh.tm(g))), kf)):
  +sg = Nv.Sigs.of(ds)
  +l = Pd.plx(sg, xs)
  +t = El.Term.spine(Pd.agx(xs), Gh.tm(g))
  room(fs, ds, sg, kf, Nat.add(Wd.w(Gh.val(sg, g)), Wd.w(l)), t, h, Li.lin([Wd.w(Gh.val(sg, g)), Wd.w(l), Wd.pw(l), Sz.sz(Gh.tm(g)), asz(Pd.agx(xs)), Sz.sz(t)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.mul{5n, Li.Ex.v{4n}}}, Li.Hy{5n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}, Li.Ex.v{5n}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.mul{5n, Li.Ex.v{5n}}, {==}, (hg, Wd.list.pw(l), plx.b(xs, sg, ha), Sz.le.eq(Nat.add(asz(Pd.agx(xs)), Sz.sz(Gh.tm(g))), Sz.sz(t), Equal.sym(Nat, Sz.sz(t), Nat.add(asz(Pd.agx(xs)), Sz.sz(Gh.tm(g))), spine.sz(Pd.agx(xs), Gh.tm(g)))), {==})))

# a raw run of a term of a nodes under a frame that holds e words
def under(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +a: Nat, +e: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), r: Li.Le(Nat.add(Nat.mul(5n, a), Nat.mul(2n, 2n+e)), Nat.mul(5n, Sz.sz(t)))) ->
  Li.Le(Nat.add(Nat.mul(5n, a), Nat.mul(2n, Nat.add(2n+e, Fw(S.kfs(Nv.Sigs.of(ds), fs, kf))))), S.Bo(Cx.plugs(S.cx(fs), t), kf)):
  %Equal.sym(Nat, Sz.sz(Cx.plugs(S.cx(fs), t)), Nat.add(cns(S.cx(fs)), Sz.sz(t)), plugs.sz(S.cx(fs), t)) : Li.Le(Nat.add(Nat.mul(5n, a), Nat.mul(2n, Nat.add(2n+e, Fw(S.kfs(Nv.Sigs.of(ds), fs, kf))))), Nat.add(Nat.mul(5n, _), Nat.mul(2n, Fw(kf))))
  Li.lin([a, e, Fw(S.kfs(Nv.Sigs.of(ds), fs, kf)), cns(S.cx(fs)), Sz.sz(t), Fw(kf)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}, Li.Ex.mul{5n, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.mul{2n, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, {==}, (r, frames(fs, ds, Nv.Sigs.of(ds), kf, h), {==}))

# a term t on the frames fs
def rb(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +t: Bk.Term, h: S.FsOk(fs, ds)) -> Li.Le(S.Bo(t, S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(Cx.plugs(S.cx(fs), t), kf)):
  %Equal.sym(Nat, Sz.sz(Cx.plugs(S.cx(fs), t)), Nat.add(cns(S.cx(fs)), Sz.sz(t)), plugs.sz(S.cx(fs), t)) : Li.Le(S.Bo(t, S.kfs(Nv.Sigs.of(ds), fs, kf)), Nat.add(Nat.mul(5n, _), Nat.mul(2n, Fw(kf))))
  Li.lin([Fw(S.kfs(Nv.Sigs.of(ds), fs, kf)), cns(S.cx(fs)), Sz.sz(t), Fw(kf)], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{3n}}}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{2n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, {==}, (frames(fs, ds, Nv.Sigs.of(ds), kf, h), {==}))

# The frames of a call
# --------------------

# X words, twice, with the frames of the arguments that have not run; the term t has room for them
def spx(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +rest: List<&2, S.SI>, +es: Gh.G, +k: List<&2, Word(8n)>, +dd: List<&2, Bool>, +X: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), hs: Gh.we(es, ds), r: Li.Le(Nat.add(X, 4n), Nat.mul(5n, Sz.sz(t)))) ->
  Li.Le(Nat.add(X, Nat.mul(2n, Fw(S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf))))), S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)):
  +sg = Nv.Sigs.of(ds)
  +F = S.kfs(sg, fs, kf)
  +G = S.spf(sg, rest, es, k, dd, F)
  +xs = S.agS(rest, Gh.te(es))
  %Equal.sym(Nat, Sz.sz(Cx.plugs(S.cx(fs), El.Term.spine(xs, t))), Nat.add(cns(S.cx(fs)), Nat.add(asz(xs), Sz.sz(t))), Equal.trans(Nat, Sz.sz(Cx.plugs(S.cx(fs), El.Term.spine(xs, t))), Nat.add(cns(S.cx(fs)), Sz.sz(El.Term.spine(xs, t))), Nat.add(cns(S.cx(fs)), Nat.add(asz(xs), Sz.sz(t))), plugs.sz(S.cx(fs), El.Term.spine(xs, t)),
      Equal.cong(Nat, Nat, n => Nat.add(cns(S.cx(fs)), n), Sz.sz(El.Term.spine(xs, t)), Nat.add(asz(xs), Sz.sz(t)), spine.sz(xs, t)))) : Li.Le(Nat.add(X, Nat.mul(2n, Fw(G))), Nat.add(Nat.mul(5n, _), Nat.mul(2n, Fw(kf))))
  Li.lin([X, Fw(G), Fw(F), cns(S.cx(fs)), asz(xs), Sz.sz(t), Fw(kf)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Ex.mul{5n, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}, {==}, (r, spf.b(rest, sg, es, k, dd, F, Wd.env(es, ds, sg, hs)), frames(fs, ds, sg, kf, h), {==}))

def sp.end(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +rest: List<&2, S.SI>, +es: Gh.G, +k: List<&2, Word(8n)>, +dd: List<&2, Bool>, +n: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), hs: Gh.we(es, ds), r: Li.Le(Nat.add(Nat.mul(2n, n), 4n), Nat.mul(5n, Sz.sz(t)))) ->
  Pk.Hw(Nat.add(n, Fw(S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf)))), S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)):
  +G = S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf))
  +B = S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)
  Li.lin([n, Fw(G), B], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{2n}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (spx(fs, ds, kf, rest, es, k, dd, Nat.mul(2n, n), t, h, hs, r), {==}))

# a raw run of a term of a nodes under a frame that holds e words
def sp.raw(+fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +rest: List<&2, S.SI>, +es: Gh.G, +k: List<&2, Word(8n)>, +dd: List<&2, Bool>, +a: Nat, +e: Nat, +t: Bk.Term, h: S.FsOk(fs, ds), hs: Gh.we(es, ds), r: Li.Le(Nat.add(Nat.add(Nat.mul(5n, a), Nat.mul(2n, 2n+e)), 4n), Nat.mul(5n, Sz.sz(t)))) ->
  Li.Le(Nat.add(Nat.mul(5n, a), Nat.mul(2n, Nat.add(2n+e, Fw(S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf)))))), S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)):
  +G = S.spf(Nv.Sigs.of(ds), rest, es, k, dd, S.kfs(Nv.Sigs.of(ds), fs, kf))
  +B = S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(S.agS(rest, Gh.te(es)), t)), kf)
  Li.lin([a, e, Fw(G), B], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}, {==}, (spx(fs, ds, kf, rest, es, k, dd, Nat.add(Nat.mul(5n, a), Nat.mul(2n, 2n+e)), t, h, hs, r), {==}))

# the list of the values of the arguments A, which are not none
def lst.end(+q: Bk.Quan, +a: Gh.G, +R: Gh.G, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: Wd.An(Gh.G.arg{q, a, R}, Nv.Sigs.of(ds))) -> Li.Le(Nat.add(Nat.mul(2n, Wd.w(S.lst(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}))), 4n), Nat.mul(5n, Sz.sz(Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k)))):
  +sg = Nv.Sigs.of(ds)
  +A = {Gh.G.arg{q, a, R} : Gh.G}
  Li.lin([Wd.w(S.lst(sg, A)), Sz.sz(Gh.rt(Gh.xa(A), k))], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{4n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (lst.b(A, sg, k, h), {==}))
