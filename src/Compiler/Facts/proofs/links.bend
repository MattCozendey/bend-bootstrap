# Facts: the walk on links
# ========================
#
# The compiler walks on the links of the defs (Links.walk of ../impl.bend), which have the names of each def. This is the
# walk on the defs (Used.walk).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Names/impl.bend as Nm
import ../impl.bend as F

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def on.assoc(a: Names(), -b: Names(), -c: Names()) -> {F.Names.join(F.Names.join(a, b), c) == F.Names.join(a, F.Names.join(b, c)) : Names()}:
  match a:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      Equal.cong(Names(), Names(), l => Con{k, l}, F.Names.join(F.Names.join(r, b), c), F.Names.join(r, F.Names.join(b, c)), on.assoc(r, b, c))

# The names of a term stand before those that come later
# ------------------------------------------------------

def on.two(+t: Bk.Term, +m: F.Part, +x: Names(), +y: Names(), +ks: Names(), h: {F.Term.names(t, m, x) == F.Names.join(F.Term.names(t, m, Nil{}), x) : Names()}, e: {x == F.Names.join(y, ks) : Names()},
  g: {F.Term.names(t, m, y) == F.Names.join(F.Term.names(t, m, Nil{}), y) : Names()}) -> {F.Term.names(t, m, x) == F.Names.join(F.Term.names(t, m, y), ks) : Names()}:
  +n = F.Term.names(t, m, Nil{})
  Equal.trans(Names(), F.Term.names(t, m, x), F.Names.join(n, x), F.Names.join(F.Term.names(t, m, y), ks), h,
    Equal.trans(Names(), F.Names.join(n, x), F.Names.join(n, F.Names.join(y, ks)), F.Names.join(F.Term.names(t, m, y), ks), Equal.cong(Names(), Names(), l => F.Names.join(n, l), x, F.Names.join(y, ks), e),
      Equal.trans(Names(), F.Names.join(n, F.Names.join(y, ks)), F.Names.join(F.Names.join(n, y), ks), F.Names.join(F.Term.names(t, m, y), ks),
        Equal.sym(Names(), F.Names.join(F.Names.join(n, y), ks), F.Names.join(n, F.Names.join(y, ks)), on.assoc(n, y, ks)),
        Equal.cong(Names(), Names(), l => F.Names.join(l, ks), F.Names.join(n, y), F.Term.names(t, m, y), Equal.sym(Names(), F.Term.names(t, m, y), F.Names.join(n, y), g)))))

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
      on.two(x, F.Part.runs{}, F.Term.names(A, F.Part.none{}, ks), F.Term.names(A, F.Part.none{}, Nil{}), ks, names.on(x, F.Part.runs{}, F.Term.names(A, F.Part.none{}, ks)), names.on(A, F.Part.none{}, ks), names.on(x, F.Part.runs{}, F.Term.names(A, F.Part.none{}, Nil{})))
    case Bk.Term.Ann{+x, +A} F.Part.rest{}:
      on.two(x, F.Part.rest{}, F.Term.names(A, F.Part.all{}, ks), F.Term.names(A, F.Part.all{}, Nil{}), ks, names.on(x, F.Part.rest{}, F.Term.names(A, F.Part.all{}, ks)), names.on(A, F.Part.all{}, ks), names.on(x, F.Part.rest{}, F.Term.names(A, F.Part.all{}, Nil{})))
    case Bk.Term.Ann{+x, +A} F.Part.all{}:
      on.two(x, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks), F.Term.names(A, F.Part.all{}, Nil{}), ks, names.on(x, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks)), names.on(A, F.Part.all{}, ks), names.on(x, F.Part.all{}, F.Term.names(A, F.Part.all{}, Nil{})))
    case Bk.Term.Ann{_, _} F.Part.none{}:
      {==}
    case Bk.Term.Let{+q, +v, +f} F.Part.runs{}:
      on.two(v, F.Quan.part(q, F.Part.runs{}), F.Term.names(f, F.Part.runs{}, ks), F.Term.names(f, F.Part.runs{}, Nil{}), ks, names.on(v, F.Quan.part(q, F.Part.runs{}), F.Term.names(f, F.Part.runs{}, ks)), names.on(f, F.Part.runs{}, ks), names.on(v, F.Quan.part(q, F.Part.runs{}), F.Term.names(f, F.Part.runs{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f} F.Part.rest{}:
      on.two(v, F.Quan.part(q, F.Part.rest{}), F.Term.names(f, F.Part.rest{}, ks), F.Term.names(f, F.Part.rest{}, Nil{}), ks, names.on(v, F.Quan.part(q, F.Part.rest{}), F.Term.names(f, F.Part.rest{}, ks)), names.on(f, F.Part.rest{}, ks), names.on(v, F.Quan.part(q, F.Part.rest{}), F.Term.names(f, F.Part.rest{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f} F.Part.all{}:
      on.two(v, F.Quan.part(q, F.Part.all{}), F.Term.names(f, F.Part.all{}, ks), F.Term.names(f, F.Part.all{}, Nil{}), ks, names.on(v, F.Quan.part(q, F.Part.all{}), F.Term.names(f, F.Part.all{}, ks)), names.on(f, F.Part.all{}, ks), names.on(v, F.Quan.part(q, F.Part.all{}), F.Term.names(f, F.Part.all{}, Nil{})))
    case Bk.Term.Let{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Typ{+q} F.Part.runs{}:
      names.on(q, F.Part.none{}, ks)
    case Bk.Term.Typ{+q} F.Part.rest{}:
      names.on(q, F.Part.all{}, ks)
    case Bk.Term.Typ{+q} F.Part.all{}:
      names.on(q, F.Part.all{}, ks)
    case Bk.Term.Typ{_} F.Part.none{}:
      {==}
    case Bk.Term.Min{+a, +b} F.Part.runs{}:
      on.two(a, F.Part.runs{}, F.Term.names(b, F.Part.runs{}, ks), F.Term.names(b, F.Part.runs{}, Nil{}), ks, names.on(a, F.Part.runs{}, F.Term.names(b, F.Part.runs{}, ks)), names.on(b, F.Part.runs{}, ks), names.on(a, F.Part.runs{}, F.Term.names(b, F.Part.runs{}, Nil{})))
    case Bk.Term.Min{+a, +b} F.Part.rest{}:
      on.two(a, F.Part.rest{}, F.Term.names(b, F.Part.rest{}, ks), F.Term.names(b, F.Part.rest{}, Nil{}), ks, names.on(a, F.Part.rest{}, F.Term.names(b, F.Part.rest{}, ks)), names.on(b, F.Part.rest{}, ks), names.on(a, F.Part.rest{}, F.Term.names(b, F.Part.rest{}, Nil{})))
    case Bk.Term.Min{+a, +b} F.Part.all{}:
      on.two(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, ks), F.Term.names(b, F.Part.all{}, Nil{}), ks, names.on(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, ks)), names.on(b, F.Part.all{}, ks), names.on(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, Nil{})))
    case Bk.Term.Min{_, _} F.Part.none{}:
      {==}
    case Bk.Term.All{_, +A, +B} F.Part.runs{}:
      on.two(A, F.Part.none{}, F.Term.names(B, F.Part.none{}, ks), F.Term.names(B, F.Part.none{}, Nil{}), ks, names.on(A, F.Part.none{}, F.Term.names(B, F.Part.none{}, ks)), names.on(B, F.Part.none{}, ks), names.on(A, F.Part.none{}, F.Term.names(B, F.Part.none{}, Nil{})))
    case Bk.Term.All{_, +A, +B} F.Part.rest{}:
      on.two(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks), F.Term.names(B, F.Part.all{}, Nil{}), ks, names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks)), names.on(B, F.Part.all{}, ks), names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, Nil{})))
    case Bk.Term.All{_, +A, +B} F.Part.all{}:
      on.two(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks), F.Term.names(B, F.Part.all{}, Nil{}), ks, names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks)), names.on(B, F.Part.all{}, ks), names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, Nil{})))
    case Bk.Term.All{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Lam{_, +f} F.Part.runs{}:
      names.on(f, F.Part.runs{}, ks)
    case Bk.Term.Lam{_, +f} F.Part.rest{}:
      names.on(f, F.Part.rest{}, ks)
    case Bk.Term.Lam{_, +f} F.Part.all{}:
      names.on(f, F.Part.all{}, ks)
    case Bk.Term.Lam{_, _} F.Part.none{}:
      {==}
    case Bk.Term.App{+q, +f, +x} F.Part.runs{}:
      on.two(f, F.Part.runs{}, F.Term.names(x, F.Quan.part(q, F.Part.runs{}), ks), F.Term.names(x, F.Quan.part(q, F.Part.runs{}), Nil{}), ks, names.on(f, F.Part.runs{}, F.Term.names(x, F.Quan.part(q, F.Part.runs{}), ks)), names.on(x, F.Quan.part(q, F.Part.runs{}), ks), names.on(f, F.Part.runs{}, F.Term.names(x, F.Quan.part(q, F.Part.runs{}), Nil{})))
    case Bk.Term.App{+q, +f, +x} F.Part.rest{}:
      on.two(f, F.Part.rest{}, F.Term.names(x, F.Quan.part(q, F.Part.rest{}), ks), F.Term.names(x, F.Quan.part(q, F.Part.rest{}), Nil{}), ks, names.on(f, F.Part.rest{}, F.Term.names(x, F.Quan.part(q, F.Part.rest{}), ks)), names.on(x, F.Quan.part(q, F.Part.rest{}), ks), names.on(f, F.Part.rest{}, F.Term.names(x, F.Quan.part(q, F.Part.rest{}), Nil{})))
    case Bk.Term.App{+q, +f, +x} F.Part.all{}:
      on.two(f, F.Part.all{}, F.Term.names(x, F.Quan.part(q, F.Part.all{}), ks), F.Term.names(x, F.Quan.part(q, F.Part.all{}), Nil{}), ks, names.on(f, F.Part.all{}, F.Term.names(x, F.Quan.part(q, F.Part.all{}), ks)), names.on(x, F.Quan.part(q, F.Part.all{}), ks), names.on(f, F.Part.all{}, F.Term.names(x, F.Quan.part(q, F.Part.all{}), Nil{})))
    case Bk.Term.App{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Sig{_, +A, +B} F.Part.runs{}:
      on.two(A, F.Part.none{}, F.Term.names(B, F.Part.none{}, ks), F.Term.names(B, F.Part.none{}, Nil{}), ks, names.on(A, F.Part.none{}, F.Term.names(B, F.Part.none{}, ks)), names.on(B, F.Part.none{}, ks), names.on(A, F.Part.none{}, F.Term.names(B, F.Part.none{}, Nil{})))
    case Bk.Term.Sig{_, +A, +B} F.Part.rest{}:
      on.two(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks), F.Term.names(B, F.Part.all{}, Nil{}), ks, names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks)), names.on(B, F.Part.all{}, ks), names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, Nil{})))
    case Bk.Term.Sig{_, +A, +B} F.Part.all{}:
      on.two(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks), F.Term.names(B, F.Part.all{}, Nil{}), ks, names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks)), names.on(B, F.Part.all{}, ks), names.on(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, Nil{})))
    case Bk.Term.Sig{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Tup{+q, +a, +b} F.Part.runs{}:
      on.two(a, F.Quan.part(q, F.Part.runs{}), F.Term.names(b, F.Part.runs{}, ks), F.Term.names(b, F.Part.runs{}, Nil{}), ks, names.on(a, F.Quan.part(q, F.Part.runs{}), F.Term.names(b, F.Part.runs{}, ks)), names.on(b, F.Part.runs{}, ks), names.on(a, F.Quan.part(q, F.Part.runs{}), F.Term.names(b, F.Part.runs{}, Nil{})))
    case Bk.Term.Tup{+q, +a, +b} F.Part.rest{}:
      on.two(a, F.Quan.part(q, F.Part.rest{}), F.Term.names(b, F.Part.rest{}, ks), F.Term.names(b, F.Part.rest{}, Nil{}), ks, names.on(a, F.Quan.part(q, F.Part.rest{}), F.Term.names(b, F.Part.rest{}, ks)), names.on(b, F.Part.rest{}, ks), names.on(a, F.Quan.part(q, F.Part.rest{}), F.Term.names(b, F.Part.rest{}, Nil{})))
    case Bk.Term.Tup{+q, +a, +b} F.Part.all{}:
      on.two(a, F.Quan.part(q, F.Part.all{}), F.Term.names(b, F.Part.all{}, ks), F.Term.names(b, F.Part.all{}, Nil{}), ks, names.on(a, F.Quan.part(q, F.Part.all{}), F.Term.names(b, F.Part.all{}, ks)), names.on(b, F.Part.all{}, ks), names.on(a, F.Quan.part(q, F.Part.all{}), F.Term.names(b, F.Part.all{}, Nil{})))
    case Bk.Term.Tup{_, _, _} F.Part.none{}:
      {==}
    case Bk.Term.Prj{+h} F.Part.runs{}:
      names.on(h, F.Part.runs{}, ks)
    case Bk.Term.Prj{+h} F.Part.rest{}:
      names.on(h, F.Part.rest{}, ks)
    case Bk.Term.Prj{+h} F.Part.all{}:
      names.on(h, F.Part.all{}, ks)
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
      on.two(h, F.Part.runs{}, F.Term.names(x, F.Part.runs{}, ks), F.Term.names(x, F.Part.runs{}, Nil{}), ks, names.on(h, F.Part.runs{}, F.Term.names(x, F.Part.runs{}, ks)), names.on(x, F.Part.runs{}, ks), names.on(h, F.Part.runs{}, F.Term.names(x, F.Part.runs{}, Nil{})))
    case Bk.Term.Mat{_, +h, +x} F.Part.rest{}:
      on.two(h, F.Part.rest{}, F.Term.names(x, F.Part.rest{}, ks), F.Term.names(x, F.Part.rest{}, Nil{}), ks, names.on(h, F.Part.rest{}, F.Term.names(x, F.Part.rest{}, ks)), names.on(x, F.Part.rest{}, ks), names.on(h, F.Part.rest{}, F.Term.names(x, F.Part.rest{}, Nil{})))
    case Bk.Term.Mat{_, +h, +x} F.Part.all{}:
      on.two(h, F.Part.all{}, F.Term.names(x, F.Part.all{}, ks), F.Term.names(x, F.Part.all{}, Nil{}), ks, names.on(h, F.Part.all{}, F.Term.names(x, F.Part.all{}, ks)), names.on(x, F.Part.all{}, ks), names.on(h, F.Part.all{}, F.Term.names(x, F.Part.all{}, Nil{})))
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
      on.two(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, F.Term.names(A, F.Part.none{}, ks)), F.Term.names(b, F.Part.none{}, F.Term.names(A, F.Part.none{}, Nil{})), ks, names.on(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, F.Term.names(A, F.Part.none{}, ks))), on.two(b, F.Part.none{}, F.Term.names(A, F.Part.none{}, ks), F.Term.names(A, F.Part.none{}, Nil{}), ks, names.on(b, F.Part.none{}, F.Term.names(A, F.Part.none{}, ks)), names.on(A, F.Part.none{}, ks), names.on(b, F.Part.none{}, F.Term.names(A, F.Part.none{}, Nil{}))), names.on(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, F.Term.names(A, F.Part.none{}, Nil{}))))
    case Bk.Term.Eql{+a, +b, +A} F.Part.rest{}:
      on.two(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks)), F.Term.names(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, Nil{})), ks, names.on(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks))), on.two(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks), F.Term.names(A, F.Part.all{}, Nil{}), ks, names.on(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks)), names.on(A, F.Part.all{}, ks), names.on(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, Nil{}))), names.on(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, Nil{}))))
    case Bk.Term.Eql{+a, +b, +A} F.Part.all{}:
      on.two(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks)), F.Term.names(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, Nil{})), ks, names.on(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks))), on.two(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks), F.Term.names(A, F.Part.all{}, Nil{}), ks, names.on(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, ks)), names.on(A, F.Part.all{}, ks), names.on(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, Nil{}))), names.on(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(A, F.Part.all{}, Nil{}))))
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
      on.two(e, F.Part.runs{}, F.Term.names(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, ks)), F.Term.names(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, Nil{})), ks, names.on(e, F.Part.runs{}, F.Term.names(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, ks))), on.two(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, ks), F.Term.names(f, F.Part.runs{}, Nil{}), ks, names.on(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, ks)), names.on(f, F.Part.runs{}, ks), names.on(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, Nil{}))), names.on(e, F.Part.runs{}, F.Term.names(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, Nil{}))))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.rest{}:
      on.two(e, F.Part.rest{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, ks)), F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, Nil{})), ks, names.on(e, F.Part.rest{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, ks))), on.two(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, ks), F.Term.names(f, F.Part.rest{}, Nil{}), ks, names.on(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, ks)), names.on(f, F.Part.rest{}, ks), names.on(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, Nil{}))), names.on(e, F.Part.rest{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, Nil{}))))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.all{}:
      on.two(e, F.Part.all{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, ks)), F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, Nil{})), ks, names.on(e, F.Part.all{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, ks))), on.two(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, ks), F.Term.names(f, F.Part.all{}, Nil{}), ks, names.on(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, ks)), names.on(f, F.Part.all{}, ks), names.on(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, Nil{}))), names.on(e, F.Part.all{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, Nil{}))))
    case Bk.Term.Rwt{_, _, _} F.Part.none{}:
      {==}

def rest.on(d: Bk.Def, +ks: Names()) -> {F.Def.rest(d, ks) == F.Names.join(F.Def.rest(d, Nil{}), ks) : Names()}:
  match d:
    case Bk.Def{_, +T, +v, _}:
      on.two(T, F.Part.all{}, F.Term.names(v, F.Part.rest{}, ks), F.Term.names(v, F.Part.rest{}, Nil{}), ks, names.on(T, F.Part.all{}, F.Term.names(v, F.Part.rest{}, ks)), names.on(v, F.Part.rest{}, ks),
        names.on(T, F.Part.all{}, F.Term.names(v, F.Part.rest{}, Nil{})))

# The link of a name
# ------------------

def Found() -> Data:
  Maybe<&2, F.Link>

def find.if(has: Bool, zero: Bool, -v: Maybe<&2, Bk.Def>, -lo: Maybe<&2, Bk.Def>, -hi: Maybe<&2, Bk.Def>, -a: Found(), -b: Found(), el: {a == F.Link.may(lo) : Found()}, eh: {b == F.Link.may(hi) : Found()}) ->
  {Nm.Find.if(F.Link, has, zero, F.Link.may(v), u => a, u => b) == F.Link.may(Nm.Find.if(Bk.Def, has, zero, v, u => lo, u => hi)) : Found()}:
  match has zero:
    case True{} _:
      {==}
    case False{} True{}:
      el
    case False{} False{}:
      eh

def find.links(t: Nm.Trie<Bk.Def>, +b: U32, +h: U32, +k: List<&2, Word(8n)>) -> {Nm.Trie.find(F.Link, F.Trie.links(t), b, h, k) == F.Link.may(Nm.Trie.find(Bk.Def, t, b, h, k)) : Found()}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(Bk.Def, lo, U32.shr(b), h, k), Nm.Trie.find(Bk.Def, hi, U32.shr(b), h, k),
        Nm.Trie.find(F.Link, F.Trie.links(lo), U32.shr(b), h, k), Nm.Trie.find(F.Link, F.Trie.links(hi), U32.shr(b), h, k), find.links(lo, U32.shr(b), h, k), find.links(hi, U32.shr(b), h, k))

# FACT: each name has the link of its def
def get.links(t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(F.Link, k, F.Trie.links(t)) == F.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Found()}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.links(Nm.Trie.node{i, j, v, lo, hi}, Nm.Name.hash(k), Nm.Name.hash(k), k)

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

def stop.may(m: Maybe<&2, Bk.Def>) -> {F.Stop.of(F.Link.may(m)) == Stop.at(F.Look.of(m)) : F.Stop}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, _, _}}:
      {==}

def stop.if(b: Bool, +k: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>) -> {F.Stop.if(b, k, F.Trie.links(t)) == Stop.at(F.Look.if(b, k, t)) : F.Stop}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Found(), Nm.Trie.get(F.Link, k, F.Trie.links(t)), F.Link.may(Nm.Trie.get(Bk.Def, k, t)), get.links(t, k)) : {F.Stop.of(_) == Stop.at(F.Look.of(Nm.Trie.get(Bk.Def, k, t))) : F.Stop}
      stop.may(Nm.Trie.get(Bk.Def, k, t))

def stop.runs(l: F.Look) -> {F.Stop.runs(Stop.at(l)) == F.Look.names(l) : Names()}:
  match l:
    case F.Look.old{}:
      {==}
    case F.Look.none{}:
      {==}
    case F.Look.new{_}:
      {==}

def stop.enter(l: F.Look, +k: List<&2, Word(8n)>, w: F.Walk) -> {F.Stop.enter(Stop.at(l), k, w) == F.Walk.enter(l, k, w) : F.Walk}:
  match l w:
    case F.Look.old{} F.Walk{_, _, _, _}:
      {==}
    case F.Look.none{} F.Walk{_, _, _, _}:
      {==}
    case F.Look.new{+d} F.Walk{+s, +o, +more, +ok}:
      Equal.cong(Names(), F.Walk, l => F.Walk{Nm.Trie.set(Unit, k, Some{Unit{}}, s), o, l, ok}, F.Names.join(F.Def.rest(d, Nil{}), more), F.Def.rest(d, more), Equal.sym(Names(), F.Def.rest(d, more), F.Names.join(F.Def.rest(d, Nil{}), more), rest.on(d, more)))

def stop.leave(l: F.Look, w: F.Walk) -> {F.Stop.leave(Stop.at(l), w) == F.Walk.leave(l, w) : F.Walk}:
  match l w:
    case F.Look.old{} F.Walk{_, _, _, _}:
      {==}
    case F.Look.none{} F.Walk{_, _, _, _}:
      {==}
    case F.Look.new{_} F.Walk{_, _, _, _}:
      {==}

def go(n: Nat, ks: Names(), +t: Nm.Trie<Bk.Def>, +w: F.Walk) -> {F.Links.go(n, ks, F.Trie.links(t), w) == F.Walk.go(n, ks, t, w) : F.Walk}:
  match n ks:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n++p Con{+k, +rest}:
      +g = F.Trie.links(t)
      +l = F.Walk.look(w, k, t)
      +z = F.Walk.leave(l, F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w)))
      %Equal.sym(F.Stop, F.Stop.if(F.Walk.seen(w, k), k, g), Stop.at(l), stop.if(F.Walk.seen(w, k), k, t)) :
        {F.Links.go(1n+p, rest, g, F.Stop.leave(_, F.Links.go(p, F.Stop.runs(_), g, F.Stop.enter(_, k, w)))) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      %Equal.sym(Names(), F.Stop.runs(Stop.at(l)), F.Look.names(l), stop.runs(l)) :
        {F.Links.go(1n+p, rest, g, F.Stop.leave(Stop.at(l), F.Links.go(p, _, g, F.Stop.enter(Stop.at(l), k, w)))) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      %Equal.sym(F.Walk, F.Stop.enter(Stop.at(l), k, w), F.Walk.enter(l, k, w), stop.enter(l, k, w)) :
        {F.Links.go(1n+p, rest, g, F.Stop.leave(Stop.at(l), F.Links.go(p, F.Look.names(l), g, _))) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      %Equal.sym(F.Walk, F.Links.go(p, F.Look.names(l), g, F.Walk.enter(l, k, w)), F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w)), go(p, F.Look.names(l), t, F.Walk.enter(l, k, w))) :
        {F.Links.go(1n+p, rest, g, F.Stop.leave(Stop.at(l), _)) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      %Equal.sym(F.Walk, F.Stop.leave(Stop.at(l), F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w))), z, stop.leave(l, F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w)))) :
        {F.Links.go(1n+p, rest, g, _) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      go(1n+p, rest, t, z)

def rounds(m: Nat, +n: Nat, +t: Nm.Trie<Bk.Def>, w: F.Walk) -> {F.Links.rounds(m, n, F.Trie.links(t), w) == F.Walk.rounds(m, n, t, w) : F.Walk}:
  match m w:
    case 0n F.Walk{_, _, Nil{}, _}:
      {==}
    case 1n+_ F.Walk{_, _, Nil{}, _}:
      {==}
    case 0n F.Walk{_, _, Con{_, _}, _}:
      {==}
    case 1n++l F.Walk{+seen, +out, Con{+k, +ks}, +ok}:
      %Equal.sym(F.Walk, F.Links.go(n, Con{k, ks}, F.Trie.links(t), F.Walk{seen, out, Nil{}, ok}), F.Walk.go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok}), go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok})) :
        {F.Links.rounds(l, n, F.Trie.links(t), _) == F.Walk.rounds(l, n, t, F.Walk.go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok})) : F.Walk}
      rounds(l, n, t, F.Walk.go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok}))

# FACT: the walk on the links of the defs t is the walk on t
def walk(+n: Nat, +t: Nm.Trie<Bk.Def>) -> {F.Links.walk(n, F.Trie.links(t)) == F.Used.walk(n, t) : F.Walk}:
  rounds(n, n, t, F.Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}})
