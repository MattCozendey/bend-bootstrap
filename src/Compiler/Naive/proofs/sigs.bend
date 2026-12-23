# Naive: what the compiler and the machine find of a def
# ======================================================
#
# The signature of a name, and the code of a name, are those of the first def
# of that name.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/proof.bend as Rn
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./ghost.bend as Gh

# Signatures
# ----------

def sgm(m: Maybe<Bk.Term>) -> Maybe<&2, Nv.Sig>:
  match m:
    case Some{+v}:
      Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}
    case None{}:
      None{}

def sig.get.go(b: Bool, +n: List<&2, Word(8n)>, -T: Bk.Term, +v: Bk.Term, -o: Bool, +k: List<&2, Word(8n)>, +t: Nm.Trie<Nv.Sig>, r: Maybe<Bk.Def>,
  +e: {Sd.Name.is_eq(n, k) == b : Bool}, h: {Nm.Trie.get(Nv.Sig, k, t) == sgm(Gh.bod(r)) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, n, Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, t)) == sgm(Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v, o}, r))) : Maybe<&2, Nv.Sig>}:
  match b:
    case True{}:
      +g = {Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>}
      %Rn.name.eq(n, k, e) : {Nm.Trie.get(Nv.Sig, _, Nm.Trie.set(Nv.Sig, n, g, t)) == g : Maybe<&2, Nv.Sig>}
      Rn.get.same(Nv.Sig, n, g, t)
    case False{}:
      +g = {Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>}
      Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, n, g, t)), Nm.Trie.get(Nv.Sig, k, t), sgm(Gh.bod(r)),
        Rn.get.other(Nv.Sig, k, n, g, t, Rn.name.sym(n, k, e)), h)

# the signature of k is that of its body
def sig.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == sgm(Gh.bod(El.Book.get(ds, k))) : Maybe<&2, Nv.Sig>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      sig.get.go(Sd.Name.is_eq(n, k), n, T, v, o, k, Nv.Sigs.of(rest), El.Book.get(rest, k), {==}, sig.get(rest, k))

# Codes of defs
# -------------

def dfm(m: Maybe<Bk.Term>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>) -> Maybe<&2, Cd.Def>:
  match m:
    case Some{+v}:
      Some{Nv.Def.code.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, k, v)}
    case None{}:
      None{}

def name.of(g: Nv.Sig, -sg: Nm.Trie<Nv.Sig>, -n: List<&2, Word(8n)>, -v: Bk.Term) -> {n == Cd.Def.name(Nv.Def.code.of(g, sg, n, v)) : List<&2, Word(8n)>}:
  match g:
    case Nv.Sig.fun{_}:
      {==}
    case Nv.Sig.run{}:
      {==}

def find.end(b: Bool, +n: List<&2, Word(8n)>, -T: Bk.Term, +v: Bk.Term, -o: Bool, +k: List<&2, Word(8n)>, +sg: Nm.Trie<Nv.Sig>, r: Maybe<Bk.Def>, -rest: List<&2, Cd.Def>,
  e: {Sd.Name.is_eq(n, k) == b : Bool}, h: {Cd.Def.find(rest, k) == dfm(Gh.bod(r), sg, k) : Maybe<&2, Cd.Def>}) ->
  {Cd.Def.find.if(b, Nv.Def.code.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, n, v), u => Cd.Def.find(rest, k)) == dfm(Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v, o}, r)), sg, k) : Maybe<&2, Cd.Def>}:
  match b:
    case True{}:
      %Rn.name.eq(n, k, e) : {Some{Nv.Def.code.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, n, v)} == Some{Nv.Def.code.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, _, v)} : Maybe<&2, Cd.Def>}
      {==}
    case False{}:
      h

# the code of k is that of its body
def find.code(ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>) -> {Cd.Def.find(Nv.Book.code.go(ds, sg), k) == dfm(Gh.bod(El.Book.get(ds, k)), sg, k) : Maybe<&2, Cd.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +d = Nv.Def.code.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, n, v)
      %name.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, n, v) :
        {Cd.Def.find.if(Sd.Name.is_eq(_, k), d, u => Cd.Def.find(Nv.Book.code.go(rest, sg), k)) == dfm(Gh.bod(El.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, El.Book.get(rest, k))), sg, k) : Maybe<&2, Cd.Def>}
      find.end(Sd.Name.is_eq(n, k), n, T, v, o, k, sg, El.Book.get(rest, k), Nv.Book.code.go(rest, sg), {==}, find.code(rest, sg, k))

# A function and a code to run
# ----------------------------

def of.fun(n: Maybe<&2, Nat>, -sg: Nm.Trie<Nv.Sig>, -k: List<&2, Word(8n)>, -v: Bk.Term) -> {Nv.Def.code.of(Nv.Sig.of(True{}, n), sg, k, v) == Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(sg, k, v)} : Cd.Def}:
  match n:
    case Some{1n+m}:
      {==}
    case Some{0n}:
      {==}
    case None{}:
      {==}

def find.fun(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {Nv.Term.is_fun(v) == True{} : Bool}) ->
  {Cd.Def.find(Nv.Book.code(ds), k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v)}} : Maybe<&2, Cd.Def>}:
  +sg = Nv.Sigs.of(ds)
  +d = {Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(sg, k, v)} : Cd.Def}
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k), dfm(Gh.bod(El.Book.get(ds, k)), sg, k), find.code(ds, sg, k)) : {_ == Some{d} : Maybe<&2, Cd.Def>}
  %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v}, h) : {dfm(_, sg, k) == Some{d} : Maybe<&2, Cd.Def>}
  %Equal.sym(Bool, Nv.Term.is_fun(v), True{}, ht) : {Some{Nv.Def.code.of(Nv.Sig.of(_, Nv.Term.arity(v)), sg, k, v)} == Some{d} : Maybe<&2, Cd.Def>}
  Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, z => Some{z}, Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), sg, k, v), d, of.fun(Nv.Term.arity(v), sg, k, v))

# the value of the atom glo k
def glo.val(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {Nv.Term.is_fun(v) == True{} : Bool}) ->
  {Cd.Val.glo(Cd.Def.find(Nv.Book.code(ds), k)) == Some{Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}:
  +sg = Nv.Sigs.of(ds)
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(sg, k, v)}}, find.fun(ds, k, v, h, ht)) :
    {Cd.Val.glo(_) == Some{Gh.val(sg, Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}
  {==}

# the code of a def that is no function
def rcode(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Cd.Code:
  Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}))}

def find.run(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {Nv.Term.is_fun(v) == False{} : Bool}) ->
  {Cd.Def.find(Nv.Book.code(ds), k) == Some{Cd.Def.run{k, rcode(Nv.Sigs.of(ds), k, v)}} : Maybe<&2, Cd.Def>}:
  +sg = Nv.Sigs.of(ds)
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k), dfm(Gh.bod(El.Book.get(ds, k)), sg, k), find.code(ds, sg, k)) :
    {_ == Some{Cd.Def.run{k, rcode(sg, k, v)}} : Maybe<&2, Cd.Def>}
  %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v}, h) : {dfm(_, sg, k) == Some{Cd.Def.run{k, rcode(sg, k, v)}} : Maybe<&2, Cd.Def>}
  %Equal.sym(Bool, Nv.Term.is_fun(v), False{}, ht) : {Some{Nv.Def.code.of(Nv.Sig.of(_, Nv.Term.arity(v)), sg, k, v)} == Some{Cd.Def.run{k, rcode(sg, k, v)}} : Maybe<&2, Cd.Def>}
  {==}
