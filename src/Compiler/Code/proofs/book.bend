# Kinds: the code of a book, and the law
# ======================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../impl.bend as Cd
import ../spec.bend as Ks
import ../../Names/impl.bend as Nm
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ./kinds.bend as K
import ./fine.bend as F
import ./codes.bend as C
import ./outs.bend as Ou
import ./terms.bend as Te

def out.code(o: Nv.Out, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, h: Ou.OutK(o, kd, X)) -> K.Kd(Nv.Out.code(o), kd, X, K.Sort.term{}):
  match o:
    case Nv.Out{_, _, _, _, _}:
      (k, _, _) = h
      k

# Defs
# ----

def def.k(g: Nv.Sig, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> K.Df(Nv.Def.code.of(g, Nv.Sigs.of(ds), k, v), Nv.Book.code(ds)):
  match g:
    case Nv.Sig.fun{_}:
      out.code(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]), Nv.Book.code(ds), C.E3(), Te.out.k(ds, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]))
    case Nv.Sig.run{}:
      out.code(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, Nil{}), Nv.Book.code(ds), C.E3(), Te.out.k(ds, v, Nil{}, Some{k}, None{}, Nil{}))

def defs.k(xs: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>) -> K.Dfs(Nv.Book.code.go(xs, Nv.Sigs.of(ds)), Nv.Book.code(ds)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, _, +v, _}, rest}:
      (def.k(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), ds, k, v), defs.k(rest, ds))

# each def of the code of a book is right
def book.k(+ds: List<&2, Bk.Def>) -> K.Dfs(Nv.Book.code(ds), Nv.Book.code(ds)):
  defs.k(ds, ds)

# The start of a book
# -------------------

def data.wf(t: Bk.Term, -kd: List<&2, Cd.Def>) -> K.Wf(Sp.Val.of(t), kd, K.Shape.one{K.Sort.term{}}):
  match t:
    case Bk.Term.Lab{_}:
      Unit{}
    case Bk.Term.Tup{_, a, b}:
      (data.wf(a, kd), data.wf(b, kd))
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Var{_}:
      Unit{}
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{_, _}:
      Unit{}
    case Bk.Term.Let{_, _, _}:
      Unit{}
    case Bk.Term.Typ{_}:
      Unit{}
    case Bk.Term.Min{_, _}:
      Unit{}
    case Bk.Term.All{_, _, _}:
      Unit{}
    case Bk.Term.Lam{_, _}:
      Unit{}
    case Bk.Term.App{_, _, _}:
      Unit{}
    case Bk.Term.Sig{_, _, _}:
      Unit{}
    case Bk.Term.Prj{_}:
      Unit{}
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Mat{_, _, _}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{_, _, _}:
      Unit{}
    case Bk.Term.Rwt{_, _, _}:
      Unit{}

# the start of the program ds on the input i
def begin.wp(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> K.Wp(Sp.Book.begin(ds, i), Nv.Book.code(ds)):
  +m = Pg.Program.name.main()
  ([K.Sort.term{}], K.Sort.term{}, (data.wf(Pg.Program.bytes(i), Nv.Book.code(ds)), Unit{}),
    (K.Sort.term{}, out.code(Nv.Ref.out(m, Nm.Trie.get(Nv.Sig, m, Nv.Sigs.of(ds))), Nv.Book.code(ds), C.E1(), Te.ref.k(ds, m)), ({==}, {==}, {==})), {==})

def Ks.code.fine(ds, i, n, s, h):
  F.run.fine(n, Nv.Book.code(ds), Sp.Book.begin(ds, i), s, book.k(ds), begin.wp(ds, i), h)
