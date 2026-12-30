# Build: what the naive code of a def depends on
# ==============================================
#
# It looks only at the signatures of the names in the def's term.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../impl.bend as Bd
import ./kit.bend as K

# the names after those of t
def names.rest(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, -V: Data, -sf: Nm.Trie<V>, -sh: Nm.Trie<V>, h: K.Same(V, Bd.Term.names(t, ks), sf, sh)) -> K.Same(V, ks, sf, sh):
  match t:
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{k}:
      K.p2.snd({Nm.Trie.get(V, k, sf) == Nm.Trie.get(V, k, sh) : Maybe<&2, V>}, K.Same(V, ks, sf, sh), h)
    case Bk.Term.Ann{+x, _}:
      names.rest(x, ks, V, sf, sh, h)
    case Bk.Term.Let{_, +v, +b}:
      names.rest(b, ks, V, sf, sh, names.rest(v, Bd.Term.names(b, ks), V, sf, sh, h))
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Min{+a, +b}:
      names.rest(b, ks, V, sf, sh, names.rest(a, Bd.Term.names(b, ks), V, sf, sh, h))
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Lam{_, +b}:
      names.rest(b, ks, V, sf, sh, h)
    case Bk.Term.App{_, +a, +x}:
      names.rest(x, ks, V, sf, sh, names.rest(a, Bd.Term.names(x, ks), V, sf, sh, h))
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Tup{_, +a, +b}:
      names.rest(b, ks, V, sf, sh, names.rest(a, Bd.Term.names(b, ks), V, sf, sh, h))
    case Bk.Term.Prj{+x}:
      names.rest(x, ks, V, sf, sh, h)
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Mat{_, +a, +b}:
      names.rest(b, ks, V, sf, sh, names.rest(a, Bd.Term.names(b, ks), V, sf, sh, h))
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{+a, _, +b}:
      names.rest(b, ks, V, sf, sh, names.rest(a, Bd.Term.names(b, ks), V, sf, sh, h))

def out.same(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +sf: Nm.Trie<Nv.Sig>, +sh: Nm.Trie<Nv.Sig>, +eq: K.Same(Nv.Sig, Bd.Term.names(t, ks), sf, sh),
  +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>) ->
  {Nv.Term.out(sf, t, tn, me, hd, ds) == Nv.Term.out(sh, t, tn, me, hd, ds) : Nv.Out}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      Equal.cong(Maybe<&2, Nv.Sig>, Nv.Out, x0 => Nv.Out.leaf(ds, me, Nv.Ref.out(k, x0)), Nm.Trie.get(Nv.Sig, k, sf), Nm.Trie.get(Nv.Sig, k, sh),
        K.p2.fst({Nm.Trie.get(Nv.Sig, k, sf) == Nm.Trie.get(Nv.Sig, k, sh) : Maybe<&2, Nv.Sig>}, K.Same(Nv.Sig, ks, sf, sh), eq))
    case Bk.Term.Ann{+x, _}:
      Equal.cong(Nv.Out, Nv.Out, x0 => Nv.Out.leaf(ds, me, Nv.Ann.out(x0)), Nv.Term.out(sf, x, tn, None{}, None{}, Nil{}), Nv.Term.out(sh, x, tn, None{}, None{}, Nil{}),
        out.same(x, ks, sf, sh, eq, tn, None{}, None{}, Nil{}))
    case Bk.Term.Let{+q, +v, +f}:
      Kt.cong2(Nv.Out, Nv.Out, Nv.Out, x0 => y0 => Nv.Out.leaf(ds, me, Nv.Let.out(q, x0, y0)),
        Nv.Term.out(sf, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sh, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sf, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{}), Nv.Term.out(sh, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{}),
        out.same(v, Bd.Term.names(f, ks), sf, sh, eq, tn, None{}, None{}, Nil{}),
        out.same(f, ks, sf, sh, names.rest(v, Bd.Term.names(f, ks), Nv.Sig, sf, sh, eq), Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{}))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+a, +b}:
      Kt.cong2(Nv.Out, Nv.Out, Nv.Out, x0 => y0 => Nv.Out.leaf(ds, me, Nv.Min.out(x0, y0)),
        Nv.Term.out(sf, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sh, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sf, b, tn, None{}, None{}, Nil{}), Nv.Term.out(sh, b, tn, None{}, None{}, Nil{}),
        out.same(a, Bd.Term.names(b, ks), sf, sh, eq, tn, None{}, None{}, Nil{}),
        out.same(b, ks, sf, sh, names.rest(a, Bd.Term.names(b, ks), Nv.Sig, sf, sh, eq), tn, None{}, None{}, Nil{}))
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(ds)
      Equal.cong(Nv.Out, Nv.Out, x0 => Nv.Lam.out(me, ds, q, x0), Nv.Term.out(sf, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn}, me, None{}, Nv.Lam.rest(ds1)), Nv.Term.out(sh, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn}, me, None{}, Nv.Lam.rest(ds1)),
        out.same(b, ks, sf, sh, eq, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn}, me, None{}, Nv.Lam.rest(ds1)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      Kt.cong2(Nv.Out, Nv.Out, Nv.Out, x0 => y0 => Nv.App.out(me, o, dead, ds, x0, y0),
        Nv.Term.out(sf, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), Nv.Term.out(sh, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), Nv.Term.out(sf, x, tn, None{}, None{}, Nil{}), Nv.Term.out(sh, x, tn, None{}, None{}, Nil{}),
        out.same(f, Bd.Term.names(x, ks), sf, sh, eq, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)),
        out.same(x, ks, sf, sh, names.rest(f, Bd.Term.names(x, ks), Nv.Sig, sf, sh, eq), tn, None{}, None{}, Nil{}))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      Kt.cong2(Nv.Out, Nv.Out, Nv.Out, x0 => y0 => Nv.Out.leaf(ds, me, Nv.Tup.out(q, x0, y0)),
        Nv.Term.out(sf, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sh, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sf, b, tn, None{}, None{}, Nil{}), Nv.Term.out(sh, b, tn, None{}, None{}, Nil{}),
        out.same(a, Bd.Term.names(b, ks), sf, sh, eq, tn, None{}, None{}, Nil{}),
        out.same(b, ks, sf, sh, names.rest(a, Bd.Term.names(b, ks), Nv.Sig, sf, sh, eq), tn, None{}, None{}, Nil{}))
    case Bk.Term.Prj{+h}:
      Equal.cong(Nv.Out, Nv.Out, x0 => Nv.Prj.out(me, ds, x0), Nv.Term.out(sf, h, tn, me, None{}, Nv.Prj.rest(Nv.Pend.some(ds))), Nv.Term.out(sh, h, tn, me, None{}, Nv.Prj.rest(Nv.Pend.some(ds))),
        out.same(h, ks, sf, sh, eq, tn, me, None{}, Nv.Prj.rest(Nv.Pend.some(ds))))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      +ds1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      Kt.cong2(Nv.Out, Nv.Out, Nv.Out, x0 => y0 => Nv.Mat.out(me, ds, o, k, x0, y0),
        Nv.Term.out(sf, h, tn, me, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(sh, h, tn, me, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(sf, m, tn, me, None{}, Nv.Mat.miss(o, ds1)), Nv.Term.out(sh, m, tn, me, None{}, Nv.Mat.miss(o, ds1)),
        out.same(h, Bd.Term.names(m, ks), sf, sh, eq, tn, me, None{}, Nv.Mat.hit(o, ds1)),
        out.same(m, ks, sf, sh, names.rest(h, Bd.Term.names(m, ks), Nv.Sig, sf, sh, eq), tn, me, None{}, Nv.Mat.miss(o, ds1)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, _, +f}:
      Kt.cong2(Nv.Out, Nv.Out, Nv.Out, x0 => y0 => Nv.Out.leaf(ds, me, Nv.Rwt.out(x0, y0)),
        Nv.Term.out(sf, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sh, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sf, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sh, f, tn, None{}, None{}, Nil{}),
        out.same(e, Bd.Term.names(f, ks), sf, sh, eq, tn, None{}, None{}, Nil{}),
        out.same(f, ks, sf, sh, names.rest(e, Bd.Term.names(f, ks), Nv.Sig, sf, sh, eq), tn, None{}, None{}, Nil{}))

def code.of(s: Nv.Sig, +sf: Nm.Trie<Nv.Sig>, +sh: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: K.Same(Nv.Sig, Bd.Term.names(v, Nil{}), sf, sh)) ->
  {Nv.Def.code.of(s, sf, k, v) == Nv.Def.code.of(s, sh, k, v) : Cd.Def}:
  match s:
    case Nv.Sig.fun{_}:
      Equal.cong(Nv.Out, Cd.Def, x0 => Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], Nv.Out.code(x0)}},
        Nv.Term.out(sf, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]), Nv.Term.out(sh, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]),
        out.same(v, Nil{}, sf, sh, h, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]))
    case Nv.Sig.run{}:
      Equal.cong(Nv.Out, Cd.Def, x0 => Cd.Def.run{k, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(x0)}},
        Nv.Term.out(sf, v, Nil{}, Some{k}, None{}, Nil{}), Nv.Term.out(sh, v, Nil{}, Some{k}, None{}, Nil{}),
        out.same(v, Nil{}, sf, sh, h, Nil{}, Some{k}, None{}, Nil{}))

# two maps that say the same of the names in the term of d give the same code
def code.same(d: Bk.Def, +sf: Nm.Trie<Nv.Sig>, +sh: Nm.Trie<Nv.Sig>, h: K.Same(Nv.Sig, Bd.Def.names(d), sf, sh)) -> {Nv.Def.code(sf, d) == Nv.Def.code(sh, d) : Cd.Def}:
  match d:
    case Bk.Def{+k, _, +v, _}:
      code.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sf, sh, k, v, h)

# so does the code that Build compiles for d, whatever our solver found (fd)
def whole.same(+fd: Bool, d: Bk.Def, +sf: Nm.Trie<Nv.Sig>, +sh: Nm.Trie<Nv.Sig>, h: K.Same(Nv.Sig, Bd.Def.names(d), sf, sh)) -> {Bd.Def.code(fd, sf, d) == Bd.Def.code(fd, sh, d) : Cd.Def}:
  match fd:
    case True{}:
      Equal.cong(Cd.Def, Cd.Def, x0 => Cd.Def.whole(x0), Nv.Def.code(sf, d), Nv.Def.code(sh, d), code.same(d, sf, sh, h))
    case False{}:
      code.same(d, sf, sh, h)

# the code that starts a program depends only on the signature of its def
def start.same(+k: List<&2, Word(8n)>, +sf: Nm.Trie<Nv.Sig>, +sh: Nm.Trie<Nv.Sig>, h: {Nm.Trie.get(Nv.Sig, k, sf) == Nm.Trie.get(Nv.Sig, k, sh) : Maybe<&2, Nv.Sig>}) -> {Nv.Book.start(sf, k) == Nv.Book.start(sh, k) : Cd.Code}:
  Equal.cong(Maybe<&2, Nv.Sig>, Cd.Code, x0 => Cd.Code.push{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{0n}], Cd.Code.cut{[Cd.Atom.nil{}], Nv.Out.code(Nv.Ref.out(k, x0))}},
    Nm.Trie.get(Nv.Sig, k, sf), Nm.Trie.get(Nv.Sig, k, sh), h)
