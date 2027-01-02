# Facts: the walk on links
# ========================
#
# The compiler walks on the links of the defs (Links.walk of ../impl.bend), which have the names of each def. This is the
# walk on the defs (Used.walk).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../impl.bend as F
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te
import ../../../Incremental/Engine/proofs/terms.bend as Te2
import ../../../Demand/terms.bend as Te3

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def on.assoc(a: Names(), -b: Names(), -c: Names()) -> {F.Names.join(F.Names.join(a, b), c) == F.Names.join(a, F.Names.join(b, c)) : Names()}:
  match a:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      %on.assoc(r, b, c) : {Con{k, F.Names.join(F.Names.join(r, b), c)} == Con{k, _} : Names()}
      {==}

# The names of a term stand before those that come later
# ------------------------------------------------------

def on.two(+t: Bk.Term, +m: F.Part, +x: Names(), +y: Names(), +ks: Names(), h: {F.Term.names(t, m, x) == F.Names.join(F.Term.names(t, m, Nil{}), x) : Names()}, e: {x == F.Names.join(y, ks) : Names()},
  g: {F.Term.names(t, m, y) == F.Names.join(F.Term.names(t, m, Nil{}), y) : Names()}) -> {F.Term.names(t, m, x) == F.Names.join(F.Term.names(t, m, y), ks) : Names()}:
  -t1 = F.Term.names(t, m, x)
  +n = F.Term.names(t, m, Nil{})
  %Equal.sym(Names(), F.Term.names(t, m, y), F.Names.join(n, y), g) : {t1 == F.Names.join(_, ks) : Names()}
  %Equal.sym(Names(), F.Names.join(F.Names.join(n, y), ks), F.Names.join(n, F.Names.join(y, ks)), on.assoc(n, y, ks)) : {t1 == _ : Names()}
  %e : {t1 == F.Names.join(n, _) : Names()}
  h

def names.on(t: Bk.Term, m: F.Part, +ks: Names()) -> {F.Term.names(t, m, ks) == F.Names.join(F.Term.names(t, m, Nil{}), ks) : Names()}:
  match t m:
    case Bk.Term.Var{_} F.Part.runs{}:
      {==}
    case Bk.Term.Var{_} F.Part.rest{}:
      {==}
    case Bk.Term.Var{_} F.Part.all{}:
      {==}
    case Bk.Term.Var{_} F.Part.none{}:
      {==}
    case Bk.Term.Ref{_} F.Part.runs{}:
      {==}
    case Bk.Term.Ref{_} F.Part.rest{}:
      {==}
    case Bk.Term.Ref{_} F.Part.all{}:
      {==}
    case Bk.Term.Ref{_} F.Part.none{}:
      {==}
    case Bk.Term.Ann{+x, +A} F.Part.runs{}:
      on.two(x, m, Te.names.none(A, ks), F.Term.names(A, F.Part.none{}, Nil{}), ks, names.on(x, m, Te.names.none(A, ks)), names.on(A, F.Part.none{}, ks), names.on(x, m, F.Term.names(A, F.Part.none{}, Nil{})))
    case Bk.Term.Ann{+x, +A} F.Part.rest{}:
      on.two(x, m, Te.names.all(A, ks), F.Term.names(A, F.Part.all{}, Nil{}), ks, names.on(x, m, Te.names.all(A, ks)), names.on(A, F.Part.all{}, ks), names.on(x, m, F.Term.names(A, F.Part.all{}, Nil{})))
    case Bk.Term.Ann{+x, +A} F.Part.all{}:
      on.two(x, m, F.Term.names(A, m, ks), F.Term.names(A, m, Nil{}), ks, names.on(x, m, F.Term.names(A, m, ks)), names.on(A, m, ks), names.on(x, m, F.Term.names(A, m, Nil{})))
    case Bk.Term.Ann{_, _} F.Part.none{}:
      {==}
    case Bk.Term.Let{+q, +v, +f} F.Part.runs{}:
      on.two(v, F.Quan.part(q, m), F.Term.names(f, m, ks), F.Term.names(f, m, Nil{}), ks, names.on(v, F.Quan.part(q, m), F.Term.names(f, m, ks)), names.on(f, m, ks), names.on(v, F.Quan.part(q, m), F.Term.names(f, m, Nil{})))
    case Bk.Term.Let{+q, +v, +f} F.Part.rest{}:
      on.two(v, F.Quan.part(q, m), F.Term.names(f, m, ks), F.Term.names(f, m, Nil{}), ks, names.on(v, F.Quan.part(q, m), F.Term.names(f, m, ks)), names.on(f, m, ks), names.on(v, F.Quan.part(q, m), F.Term.names(f, m, Nil{})))
    case Bk.Term.Let{+q, +v, +f} F.Part.all{}:
      on.two(v, F.Quan.part(q, m), F.Term.names(f, m, ks), F.Term.names(f, m, Nil{}), ks, names.on(v, F.Quan.part(q, m), F.Term.names(f, m, ks)), names.on(f, m, ks), names.on(v, F.Quan.part(q, m), F.Term.names(f, m, Nil{})))
    case Bk.Term.Let{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Typ{+q} F.Part.runs{}:
      names.on(q, F.Part.none{}, ks)
    case Bk.Term.Typ{+q} F.Part.rest{}:
      names.on(q, F.Part.all{}, ks)
    case Bk.Term.Typ{+q} F.Part.all{}:
      names.on(q, m, ks)
    case Bk.Term.Typ{_} F.Part.none{}:
      {==}
    case Bk.Term.Min{+a, +b} F.Part.runs{}:
      on.two(a, m, F.Term.names(b, m, ks), F.Term.names(b, m, Nil{}), ks, names.on(a, m, F.Term.names(b, m, ks)), names.on(b, m, ks), names.on(a, m, F.Term.names(b, m, Nil{})))
    case Bk.Term.Min{+a, +b} F.Part.rest{}:
      on.two(a, m, F.Term.names(b, m, ks), F.Term.names(b, m, Nil{}), ks, names.on(a, m, F.Term.names(b, m, ks)), names.on(b, m, ks), names.on(a, m, F.Term.names(b, m, Nil{})))
    case Bk.Term.Min{+a, +b} F.Part.all{}:
      on.two(a, m, F.Term.names(b, m, ks), F.Term.names(b, m, Nil{}), ks, names.on(a, m, F.Term.names(b, m, ks)), names.on(b, m, ks), names.on(a, m, F.Term.names(b, m, Nil{})))
    case Bk.Term.Min{_, _} F.Part.none{}:
      {==}
    case Bk.Term.All{_, +A, +B} F.Part.runs{}:
      on.two(A, F.Part.none{}, Te.names.none(B, ks), F.Term.names(B, F.Part.none{}, Nil{}), ks, names.on(A, F.Part.none{}, Te.names.none(B, ks)), names.on(B, F.Part.none{}, ks), names.on(A, F.Part.none{}, F.Term.names(B, F.Part.none{}, Nil{})))
    case Bk.Term.All{_, +A, +B} F.Part.rest{}:
      on.two(A, F.Part.all{}, Te.names.all(B, ks), F.Term.names(B, F.Part.all{}, Nil{}), ks, names.on(A, F.Part.all{}, Te.names.all(B, ks)), names.on(B, F.Part.all{}, ks), names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, Nil{})))
    case Bk.Term.All{_, +A, +B} F.Part.all{}:
      on.two(A, m, F.Term.names(B, m, ks), F.Term.names(B, m, Nil{}), ks, names.on(A, m, F.Term.names(B, m, ks)), names.on(B, m, ks), names.on(A, m, F.Term.names(B, m, Nil{})))
    case Bk.Term.All{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Lam{_, +f} F.Part.runs{}:
      names.on(f, m, ks)
    case Bk.Term.Lam{_, +f} F.Part.rest{}:
      names.on(f, m, ks)
    case Bk.Term.Lam{_, +f} F.Part.all{}:
      names.on(f, m, ks)
    case Bk.Term.Lam{_, _} F.Part.none{}:
      {==}
    case Bk.Term.App{+q, +f, +x} F.Part.runs{}:
      on.two(f, m, F.Term.names(x, F.Quan.part(q, m), ks), F.Term.names(x, F.Quan.part(q, m), Nil{}), ks, names.on(f, m, F.Term.names(x, F.Quan.part(q, m), ks)), names.on(x, F.Quan.part(q, m), ks), names.on(f, m, F.Term.names(x, F.Quan.part(q, m), Nil{})))
    case Bk.Term.App{+q, +f, +x} F.Part.rest{}:
      on.two(f, m, F.Term.names(x, F.Quan.part(q, m), ks), F.Term.names(x, F.Quan.part(q, m), Nil{}), ks, names.on(f, m, F.Term.names(x, F.Quan.part(q, m), ks)), names.on(x, F.Quan.part(q, m), ks), names.on(f, m, F.Term.names(x, F.Quan.part(q, m), Nil{})))
    case Bk.Term.App{+q, +f, +x} F.Part.all{}:
      on.two(f, m, F.Term.names(x, F.Quan.part(q, m), ks), F.Term.names(x, F.Quan.part(q, m), Nil{}), ks, names.on(f, m, F.Term.names(x, F.Quan.part(q, m), ks)), names.on(x, F.Quan.part(q, m), ks), names.on(f, m, F.Term.names(x, F.Quan.part(q, m), Nil{})))
    case Bk.Term.App{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Sig{_, +A, +B} F.Part.runs{}:
      on.two(A, F.Part.none{}, Te.names.none(B, ks), F.Term.names(B, F.Part.none{}, Nil{}), ks, names.on(A, F.Part.none{}, Te.names.none(B, ks)), names.on(B, F.Part.none{}, ks), names.on(A, F.Part.none{}, F.Term.names(B, F.Part.none{}, Nil{})))
    case Bk.Term.Sig{_, +A, +B} F.Part.rest{}:
      on.two(A, F.Part.all{}, Te.names.all(B, ks), F.Term.names(B, F.Part.all{}, Nil{}), ks, names.on(A, F.Part.all{}, Te.names.all(B, ks)), names.on(B, F.Part.all{}, ks), names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, Nil{})))
    case Bk.Term.Sig{_, +A, +B} F.Part.all{}:
      on.two(A, m, F.Term.names(B, m, ks), F.Term.names(B, m, Nil{}), ks, names.on(A, m, F.Term.names(B, m, ks)), names.on(B, m, ks), names.on(A, m, F.Term.names(B, m, Nil{})))
    case Bk.Term.Sig{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Tup{+q, +a, +b} F.Part.runs{}:
      on.two(a, F.Quan.part(q, m), F.Term.names(b, m, ks), F.Term.names(b, m, Nil{}), ks, names.on(a, F.Quan.part(q, m), F.Term.names(b, m, ks)), names.on(b, m, ks), names.on(a, F.Quan.part(q, m), F.Term.names(b, m, Nil{})))
    case Bk.Term.Tup{+q, +a, +b} F.Part.rest{}:
      on.two(a, F.Quan.part(q, m), F.Term.names(b, m, ks), F.Term.names(b, m, Nil{}), ks, names.on(a, F.Quan.part(q, m), F.Term.names(b, m, ks)), names.on(b, m, ks), names.on(a, F.Quan.part(q, m), F.Term.names(b, m, Nil{})))
    case Bk.Term.Tup{+q, +a, +b} F.Part.all{}:
      on.two(a, F.Quan.part(q, m), F.Term.names(b, m, ks), F.Term.names(b, m, Nil{}), ks, names.on(a, F.Quan.part(q, m), F.Term.names(b, m, ks)), names.on(b, m, ks), names.on(a, F.Quan.part(q, m), F.Term.names(b, m, Nil{})))
    case Bk.Term.Tup{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Prj{+h} F.Part.runs{}:
      names.on(h, m, ks)
    case Bk.Term.Prj{+h} F.Part.rest{}:
      names.on(h, m, ks)
    case Bk.Term.Prj{+h} F.Part.all{}:
      names.on(h, m, ks)
    case Bk.Term.Prj{_} F.Part.none{}:
      {==}
    case Bk.Term.Enu{_} F.Part.runs{}:
      {==}
    case Bk.Term.Enu{_} F.Part.rest{}:
      {==}
    case Bk.Term.Enu{_} F.Part.all{}:
      {==}
    case Bk.Term.Enu{_} F.Part.none{}:
      {==}
    case Bk.Term.Lab{_} F.Part.runs{}:
      {==}
    case Bk.Term.Lab{_} F.Part.rest{}:
      {==}
    case Bk.Term.Lab{_} F.Part.all{}:
      {==}
    case Bk.Term.Lab{_} F.Part.none{}:
      {==}
    case Bk.Term.Mat{_, +h, +x} F.Part.runs{}:
      on.two(h, m, F.Term.names(x, m, ks), F.Term.names(x, m, Nil{}), ks, names.on(h, m, F.Term.names(x, m, ks)), names.on(x, m, ks), names.on(h, m, F.Term.names(x, m, Nil{})))
    case Bk.Term.Mat{_, +h, +x} F.Part.rest{}:
      on.two(h, m, F.Term.names(x, m, ks), F.Term.names(x, m, Nil{}), ks, names.on(h, m, F.Term.names(x, m, ks)), names.on(x, m, ks), names.on(h, m, F.Term.names(x, m, Nil{})))
    case Bk.Term.Mat{_, +h, +x} F.Part.all{}:
      on.two(h, m, F.Term.names(x, m, ks), F.Term.names(x, m, Nil{}), ks, names.on(h, m, F.Term.names(x, m, ks)), names.on(x, m, ks), names.on(h, m, F.Term.names(x, m, Nil{})))
    case Bk.Term.Mat{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Efq{} F.Part.runs{}:
      {==}
    case Bk.Term.Efq{} F.Part.rest{}:
      {==}
    case Bk.Term.Efq{} F.Part.all{}:
      {==}
    case Bk.Term.Efq{} F.Part.none{}:
      {==}
    case Bk.Term.Eql{+a, +b, +A} F.Part.runs{}:
      +t2 = Te.names.none(A, ks)
      +t1 = F.Term.names(A, F.Part.none{}, Nil{})
      on.two(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, t2), F.Term.names(b, F.Part.none{}, t1), ks, names.on(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, t2)), on.two(b, F.Part.none{}, t2, t1, ks, names.on(b, F.Part.none{}, t2), names.on(A, F.Part.none{}, ks), names.on(b, F.Part.none{}, t1)), names.on(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, t1)))
    case Bk.Term.Eql{+a, +b, +A} F.Part.rest{}:
      +t3 = F.Term.names(A, F.Part.all{}, Nil{})
      on.two(a, F.Part.all{}, Te.names.all2(b, A, ks), F.Term.names(b, F.Part.all{}, t3), ks, names.on(a, F.Part.all{}, Te.names.all2(b, A, ks)), on.two(b, F.Part.all{}, Te.names.all(A, ks), t3, ks, names.on(b, F.Part.all{}, Te.names.all(A, ks)), names.on(A, F.Part.all{}, ks), names.on(b, F.Part.all{}, t3)), names.on(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, t3)))
    case Bk.Term.Eql{+a, +b, +A} F.Part.all{}:
      on.two(a, m, F.Term.names(b, m, F.Term.names(A, m, ks)), F.Term.names(b, m, F.Term.names(A, m, Nil{})), ks, names.on(a, m, F.Term.names(b, m, F.Term.names(A, m, ks))), on.two(b, m, F.Term.names(A, m, ks), F.Term.names(A, m, Nil{}), ks, names.on(b, m, F.Term.names(A, m, ks)), names.on(A, m, ks), names.on(b, m, F.Term.names(A, m, Nil{}))), names.on(a, m, F.Term.names(b, m, F.Term.names(A, m, Nil{}))))
    case Bk.Term.Eql{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Rfl{} F.Part.runs{}:
      {==}
    case Bk.Term.Rfl{} F.Part.rest{}:
      {==}
    case Bk.Term.Rfl{} F.Part.all{}:
      {==}
    case Bk.Term.Rfl{} F.Part.none{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f} F.Part.runs{}:
      on.two(e, m, F.Term.names(P, F.Part.none{}, F.Term.names(f, m, ks)), F.Term.names(P, F.Part.none{}, F.Term.names(f, m, Nil{})), ks, names.on(e, m, F.Term.names(P, F.Part.none{}, F.Term.names(f, m, ks))), on.two(P, F.Part.none{}, F.Term.names(f, m, ks), F.Term.names(f, m, Nil{}), ks, names.on(P, F.Part.none{}, F.Term.names(f, m, ks)), names.on(f, m, ks), names.on(P, F.Part.none{}, F.Term.names(f, m, Nil{}))), names.on(e, m, F.Term.names(P, F.Part.none{}, F.Term.names(f, m, Nil{}))))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.rest{}:
      on.two(e, m, F.Term.names(P, F.Part.all{}, F.Term.names(f, m, ks)), F.Term.names(P, F.Part.all{}, F.Term.names(f, m, Nil{})), ks, names.on(e, m, F.Term.names(P, F.Part.all{}, F.Term.names(f, m, ks))), on.two(P, F.Part.all{}, F.Term.names(f, m, ks), F.Term.names(f, m, Nil{}), ks, names.on(P, F.Part.all{}, F.Term.names(f, m, ks)), names.on(f, m, ks), names.on(P, F.Part.all{}, F.Term.names(f, m, Nil{}))), names.on(e, m, F.Term.names(P, F.Part.all{}, F.Term.names(f, m, Nil{}))))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.all{}:
      on.two(e, m, F.Term.names(P, m, F.Term.names(f, m, ks)), F.Term.names(P, m, F.Term.names(f, m, Nil{})), ks, names.on(e, m, F.Term.names(P, m, F.Term.names(f, m, ks))), on.two(P, m, F.Term.names(f, m, ks), F.Term.names(f, m, Nil{}), ks, names.on(P, m, F.Term.names(f, m, ks)), names.on(f, m, ks), names.on(P, m, F.Term.names(f, m, Nil{}))), names.on(e, m, F.Term.names(P, m, F.Term.names(f, m, Nil{}))))
    case Bk.Term.Rwt{_, _, _} F.Part.none{}:
      {==}

def rest.on(d: Bk.Def, +ks: Names()) -> {F.Def.rest(d, ks) == F.Names.join(F.Def.rest(d, Nil{}), ks) : Names()}:
  match d:
    case Bk.Def{_, +T, +v, _}:
      on.two(T, F.Part.all{}, Te.names.rest(v, ks), F.Term.names(v, F.Part.rest{}, Nil{}), ks, names.on(T, F.Part.all{}, Te.names.rest(v, ks)), names.on(v, F.Part.rest{}, ks),
        names.on(T, F.Part.all{}, F.Term.names(v, F.Part.rest{}, Nil{})))

# The link of a name
# ------------------

def Found() -> Data:
  Maybe<&2, F.Link>

def find.links(t: Nm.Trie<Bk.Def>, +b: U32, +h: U32, +k: List<&2, Word(8n)>) -> {Nm.Trie.find(F.Link, F.Trie.links(t), b, h, k) == F.Link.may(Nm.Trie.find(Bk.Def, t, b, h, k)) : Found()}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      {\{True: _ => {==}; \{False: \{True: find.links(lo, U32.shr(b), h, k); \{False: find.links(hi, U32.shr(b), h, k); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> {Nm.Find.if(F.Link, has2, zero2, F.Link.may(v), u => Nm.Trie.find(F.Link, F.Trie.links(lo), U32.shr(b), h, k), u => Nm.Trie.find(F.Link, F.Trie.links(hi), U32.shr(b), h, k)) == F.Link.may(Nm.Find.if(Bk.Def, has2, zero2, v, u => Nm.Trie.find(Bk.Def, lo, U32.shr(b), h, k), u => Nm.Trie.find(Bk.Def, hi, U32.shr(b), h, k))) : Found()}}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b))

# FACT: each name has the link of its def
def get.links(t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(F.Link, k, F.Trie.links(t)) == Te2.may.get(k, t) : Found()}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.links(t, Nm.Name.hash(k), Nm.Name.hash(k), k)

# The walk
# --------

def Stop.at(l: F.Look) -> F.Stop:
  match l:
    case F.Look.old{}:
      F.Stop.old{}
    case F.Look.none{}:
      F.Stop.none{}
    case F.Look.new{+d}:
      F.Stop.new{d, F.Def.runs(d), F.Def.rest(d, Nil{})}

def go(n: Nat, ks: Names(), +t: Nm.Trie<Bk.Def>, +w: F.Walk) -> {F.Links.go(n, ks, F.Trie.links(t), w) == F.Walk.go(n, ks, t, w) : F.Walk}:
  match n ks:
    case _ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n++p Con{+k, +rest}:
      +g = F.Trie.links(t)
      +l = F.Walk.look(w, k, t)
      +t4 = F.Look.names(l)
      +t3 = F.Walk.enter(l, k, w)
      +t1 = F.Walk.go(p, t4, t, t3)
      +z = F.Walk.leave(l, t1)
      -t2 = F.Walk.go(1n+p, rest, t, z)
      %Equal.sym(F.Stop, F.Stop.if(F.Walk.seen(w, k), k, g), Stop.at(l), By.bool(F.Walk.seen(w, k), b => {F.Stop.if(b, k, F.Trie.links(t)) == Stop.at(F.Look.if(b, k, t)) : F.Stop}, {==}, (%Equal.sym(Found(), Nm.Trie.get(F.Link, k, F.Trie.links(t)), Te2.may.get(k, t), get.links(t, k)) : {F.Stop.of(_) == Stop.at(F.Look.of(Nm.Trie.get(Bk.Def, k, t))) : F.Stop}; {\{None: {==}; \{Some: \{Bk.Def: _ => _ => _ => _ => {==}; \{}}; \{}}} : @m2: Maybe<&2, Bk.Def> -> {F.Stop.of(F.Link.may(m2)) == Stop.at(F.Look.of(m2)) : F.Stop}}(Nm.Trie.get(Bk.Def, k, t))))) :
        {F.Links.go(1n+p, rest, g, F.Stop.leave(_, F.Links.go(p, F.Stop.runs(_), g, F.Stop.enter(_, k, w)))) == t2 : F.Walk}
      %Equal.sym(Names(), F.Stop.runs(Stop.at(l)), t4, {\{F.Look.old: {==}; \{F.Look.none: {==}; \{F.Look.new: _ => {==}; \{}}}} : @l2: F.Look -> {F.Stop.runs(Stop.at(l2)) == F.Look.names(l2) : Names()}}(l)) :
        {F.Links.go(1n+p, rest, g, F.Stop.leave(Stop.at(l), F.Links.go(p, _, g, F.Stop.enter(Stop.at(l), k, w)))) == t2 : F.Walk}
      %Equal.sym(F.Walk, F.Stop.enter(Stop.at(l), k, w), t3, {\{F.Look.old: \{F.Walk: _ => _ => _ => _ => {==}; \{}}; \{F.Look.none: \{F.Walk: _ => _ => _ => _ => {==}; \{}}; \{F.Look.new: +d => \{F.Walk: s => o => +more => ok => (-t5 = F.Names.join(F.Def.rest(d, Nil{}), more); Equal.cong(Names(), F.Walk, l3 => F.Walk{Te3.set.of2(k, s), o, l3, ok}, t5, F.Def.rest(d, more), Equal.sym(Names(), F.Def.rest(d, more), t5, rest.on(d, more)))); \{}}; \{}}}} : @l4: F.Look -> @w2: F.Walk -> {F.Stop.enter(Stop.at(l4), k, w2) == F.Walk.enter(l4, k, w2) : F.Walk}}(l, w)) :
        {F.Links.go(1n+p, rest, g, F.Stop.leave(Stop.at(l), F.Links.go(p, t4, g, _))) == t2 : F.Walk}
      %Equal.sym(F.Walk, F.Links.go(p, t4, g, t3), t1, go(p, t4, t, t3)) :
        {F.Links.go(1n+p, rest, g, F.Stop.leave(Stop.at(l), _)) == t2 : F.Walk}
      %Equal.sym(F.Walk, F.Stop.leave(Stop.at(l), t1), z, {\{F.Look.old: \{F.Walk: _ => _ => _ => _ => {==}; \{}}; \{F.Look.none: \{F.Walk: _ => _ => _ => _ => {==}; \{}}; \{F.Look.new: _ => \{F.Walk: _ => _ => _ => _ => {==}; \{}}; \{}}}} : @l5: F.Look -> @w3: F.Walk -> {F.Stop.leave(Stop.at(l5), w3) == F.Walk.leave(l5, w3) : F.Walk}}(l, t1)) :
        {F.Links.go(1n+p, rest, g, _) == t2 : F.Walk}
      go(1n+p, rest, t, z)

def rounds(m: Nat, +n: Nat, +t: Nm.Trie<Bk.Def>, w: F.Walk) -> {F.Links.rounds(m, n, F.Trie.links(t), w) == F.Walk.rounds(m, n, t, w) : F.Walk}:
  match m w:
    case _ F.Walk{_, _, Nil{}, _}:
      {==}
    case 0n F.Walk{_, _, Con{_, _}, _}:
      {==}
    case 1n++l F.Walk{+seen, +out, Con{+k, +ks}, +ok}:
      +t1 = F.Walk.go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok})
      %Equal.sym(F.Walk, F.Links.go(n, Con{k, ks}, F.Trie.links(t), F.Walk{seen, out, Nil{}, ok}), t1, go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok})) :
        {F.Links.rounds(l, n, F.Trie.links(t), _) == F.Walk.rounds(l, n, t, t1) : F.Walk}
      rounds(l, n, t, t1)

# FACT: the walk on the links of the defs t is the walk on t
def walk(+n: Nat, +t: Nm.Trie<Bk.Def>) -> {F.Links.walk(n, F.Trie.links(t)) == F.Used.walk(n, t) : F.Walk}:
  rounds(n, n, t, F.Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}})
