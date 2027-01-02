# Facts: names
# ============
#
# The names of a term, and lists that have them.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/proof.bend as Np
import ../impl.bend as F
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ./terms.bend as Te

# Bools
# -----

# Lists of names
# --------------

# a list that has the names of ks has each one
def sub.at(ks: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +h: K.Yes(Sd.Names.within(ks, N)), g: K.Yes(Sd.Names.has(ks, k))) -> K.Yes(Sd.Names.has(N, k)):
  match ks:
    case Nil{}:
      K.ff(K.Yes(Sd.Names.has(N, k)), g)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @g2: K.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> K.Yes(Sd.Names.has(N, k)), e => g2 => (%Np.name.eq(j, k, e) : K.Yes(Sd.Names.has(N, _)); K.and.l(Sd.Names.has(N, j), Sd.Names.within(rest, N), h)), e => g2 => sub.at(rest, N, k, K.and.r(Sd.Names.has(N, j), Sd.Names.within(rest, N), h), g2))(g)

def sub.trans(ks: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +h: K.Yes(Sd.Names.within(ks, M)), +g: K.Yes(Sd.Names.within(M, N))) -> K.Yes(Sd.Names.within(ks, N)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Sd.Names.has(N, k), Sd.Names.within(rest, N), sub.at(M, N, k, g, K.and.l(Sd.Names.has(M, k), Sd.Names.within(rest, M), h)), sub.trans(rest, M, N, K.and.r(Sd.Names.has(M, k), Sd.Names.within(rest, M), h), g))

def sub.con(ks: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, +h: K.Yes(Sd.Names.within(ks, N))) -> K.Yes(Sd.Names.within(ks, Con{j, N})):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Sd.Names.has(Con{j, N}, k), Sd.Names.within(rest, Con{j, N}), By.bool(Sd.Name.is_eq(j, k), a => K.Yes(Bool.or(a, Sd.Names.has(N, k))), {==}, K.and.l(Sd.Names.has(N, k), Sd.Names.within(rest, N), h)), sub.con(rest, N, j, K.and.r(Sd.Names.has(N, k), Sd.Names.within(rest, N), h)))

def has.head(+k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>) -> K.Yes(Sd.Names.has(Con{k, N}, k)):
  By.bool(Sd.Name.is_eq(k, k), a => @h: K.Yes(a) -> K.Yes(Bool.or(a, Sd.Names.has(N, k))), h => {==}, h => K.ff(K.Yes(Sd.Names.has(N, k)), h))(Np.name.refl(k))

def sub.refl(ks: List<&2, List<&2, Word(8n)>>) -> K.Yes(Sd.Names.within(ks, ks)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Sd.Names.has(ks, k), Sd.Names.within(rest, ks), has.head(k, rest), sub.con(rest, rest, k, sub.refl(rest)))

# more in front of both
def sub.two(+j: List<&2, Word(8n)>, +M: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, h: K.Yes(Sd.Names.within(M, N))) -> K.Yes(Sd.Names.within(Con{j, M}, Con{j, N})):
  K.and.i(Sd.Names.has(Con{j, N}, j), Sd.Names.within(M, Con{j, N}), has.head(j, N), sub.con(M, N, j, h))

def app(A: List<&2, List<&2, Word(8n)>>, B: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match A:
    case Nil{}:
      B
    case Con{k, rest}:
      Con{k, app(rest, B)}

def app.l(A: List<&2, List<&2, Word(8n)>>, +B: List<&2, List<&2, Word(8n)>>) -> K.Yes(Sd.Names.within(A, app(A, B))):
  match A:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      sub.two(k, rest, app(rest, B), app.l(rest, B))

def app.r(A: List<&2, List<&2, Word(8n)>>, +B: List<&2, List<&2, Word(8n)>>) -> K.Yes(Sd.Names.within(B, app(A, B))):
  match A:
    case Nil{}:
      sub.refl(B)
    case Con{+k, +rest}:
      sub.con(B, app(rest, B), k, app.r(rest, B))

def app.sub(A: List<&2, List<&2, Word(8n)>>, +B: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +h: K.Yes(Sd.Names.within(A, N)), +g: K.Yes(Sd.Names.within(B, N))) -> K.Yes(Sd.Names.within(app(A, B), N)):
  match A:
    case Nil{}:
      g
    case Con{+k, +rest}:
      K.and.i(Sd.Names.has(N, k), Sd.Names.within(app(rest, B), N), K.and.l(Sd.Names.has(N, k), Sd.Names.within(rest, N), h), app.sub(rest, B, N, K.and.r(Sd.Names.has(N, k), Sd.Names.within(rest, N), h), g))

# Terms
# -----

# N has each name of t
def known(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case Bk.Term.Ref{k}:
      Sd.Names.has(N, k)
    case Bk.Term.Ann{x, T}:
      Bool.and(known(x, N), known(T, N))
    case Bk.Term.Let{_, v, f}:
      Bool.and(known(v, N), known(f, N))
    case Bk.Term.Typ{q}:
      known(q, N)
    case Bk.Term.Min{a, b}:
      Bool.and(known(a, N), known(b, N))
    case Bk.Term.All{_, A, B}:
      Bool.and(known(A, N), known(B, N))
    case Bk.Term.Lam{_, f}:
      known(f, N)
    case Bk.Term.App{_, f, x}:
      Bool.and(known(f, N), known(x, N))
    case Bk.Term.Sig{_, A, B}:
      Bool.and(known(A, N), known(B, N))
    case Bk.Term.Tup{_, a, b}:
      Bool.and(known(a, N), known(b, N))
    case Bk.Term.Prj{h}:
      known(h, N)
    case Bk.Term.Enu{_}:
      True{}
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Mat{_, h, m}:
      Bool.and(known(h, N), known(m, N))
    case Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{a, b, T}:
      Bool.and(known(a, N), Bool.and(known(b, N), known(T, N)))
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{e, P, f}:
      Bool.and(known(e, N), Bool.and(known(P, N), known(f, N)))

# the names that were there are still there
def tail(t: Bk.Term, +m: F.Part, +ks: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, h: K.Yes(Sd.Names.within(F.Term.names(t, m, ks), N))) -> K.Yes(Sd.Names.within(ks, N)):
  match t m:
    case Bk.Term.Var{_} F.Part.none{}:
      h
    case Bk.Term.Var{_} F.Part.runs{}:
      h
    case Bk.Term.Var{_} F.Part.rest{}:
      h
    case Bk.Term.Var{_} F.Part.all{}:
      h
    case Bk.Term.Ref{_} F.Part.none{}:
      h
    case Bk.Term.Ref{+k} F.Part.runs{}:
      K.and.r(Sd.Names.has(N, k), Sd.Names.within(ks, N), h)
    case Bk.Term.Ref{_} F.Part.rest{}:
      h
    case Bk.Term.Ref{+k} F.Part.all{}:
      K.and.r(Sd.Names.has(N, k), Sd.Names.within(ks, N), h)
    case Bk.Term.Ann{_, +T} F.Part.none{}:
      h
    case Bk.Term.Ann{+x, +T} F.Part.runs{}:
      tail(T, F.Part.none{}, ks, N, tail(x, m, Te.names.none(T, ks), N, h))
    case Bk.Term.Ann{+x, +T} F.Part.rest{}:
      tail(T, F.Part.all{}, ks, N, tail(x, m, Te.names.all(T, ks), N, h))
    case Bk.Term.Ann{+x, +T} F.Part.all{}:
      tail(T, m, ks, N, tail(x, m, F.Term.names(T, m, ks), N, h))
    case Bk.Term.Let{_, _, _} F.Part.none{}:
      h
    case Bk.Term.Let{+q, +v, +f} F.Part.runs{}:
      tail(f, m, ks, N, tail(v, F.Quan.part(q, m), F.Term.names(f, m, ks), N, h))
    case Bk.Term.Let{+q, +v, +f} F.Part.rest{}:
      tail(f, m, ks, N, tail(v, F.Quan.part(q, m), F.Term.names(f, m, ks), N, h))
    case Bk.Term.Let{+q, +v, +f} F.Part.all{}:
      tail(f, m, ks, N, tail(v, F.Quan.part(q, m), F.Term.names(f, m, ks), N, h))
    case Bk.Term.Typ{_} F.Part.none{}:
      h
    case Bk.Term.Typ{+q} F.Part.runs{}:
      tail(q, F.Part.none{}, ks, N, h)
    case Bk.Term.Typ{+q} F.Part.rest{}:
      tail(q, F.Part.all{}, ks, N, h)
    case Bk.Term.Typ{+q} F.Part.all{}:
      tail(q, m, ks, N, h)
    case Bk.Term.Min{_, _} F.Part.none{}:
      h
    case Bk.Term.Min{+a, +b} F.Part.runs{}:
      tail(b, m, ks, N, tail(a, m, F.Term.names(b, m, ks), N, h))
    case Bk.Term.Min{+a, +b} F.Part.rest{}:
      tail(b, m, ks, N, tail(a, m, F.Term.names(b, m, ks), N, h))
    case Bk.Term.Min{+a, +b} F.Part.all{}:
      tail(b, m, ks, N, tail(a, m, F.Term.names(b, m, ks), N, h))
    case Bk.Term.All{_, +A, +B} F.Part.none{}:
      h
    case Bk.Term.All{_, +A, +B} F.Part.runs{}:
      tail(B, F.Part.none{}, ks, N, tail(A, F.Part.none{}, Te.names.none(B, ks), N, h))
    case Bk.Term.All{_, +A, +B} F.Part.rest{}:
      tail(B, F.Part.all{}, ks, N, tail(A, F.Part.all{}, Te.names.all(B, ks), N, h))
    case Bk.Term.All{_, +A, +B} F.Part.all{}:
      tail(B, m, ks, N, tail(A, m, F.Term.names(B, m, ks), N, h))
    case Bk.Term.Lam{_, _} F.Part.none{}:
      h
    case Bk.Term.Lam{_, +f} F.Part.runs{}:
      tail(f, m, ks, N, h)
    case Bk.Term.Lam{_, +f} F.Part.rest{}:
      tail(f, m, ks, N, h)
    case Bk.Term.Lam{_, +f} F.Part.all{}:
      tail(f, m, ks, N, h)
    case Bk.Term.App{_, _, _} F.Part.none{}:
      h
    case Bk.Term.App{+q, +f, +x} F.Part.runs{}:
      tail(x, F.Quan.part(q, m), ks, N, tail(f, m, F.Term.names(x, F.Quan.part(q, m), ks), N, h))
    case Bk.Term.App{+q, +f, +x} F.Part.rest{}:
      tail(x, F.Quan.part(q, m), ks, N, tail(f, m, F.Term.names(x, F.Quan.part(q, m), ks), N, h))
    case Bk.Term.App{+q, +f, +x} F.Part.all{}:
      tail(x, F.Quan.part(q, m), ks, N, tail(f, m, F.Term.names(x, F.Quan.part(q, m), ks), N, h))
    case Bk.Term.Sig{_, +A, +B} F.Part.none{}:
      h
    case Bk.Term.Sig{_, +A, +B} F.Part.runs{}:
      tail(B, F.Part.none{}, ks, N, tail(A, F.Part.none{}, Te.names.none(B, ks), N, h))
    case Bk.Term.Sig{_, +A, +B} F.Part.rest{}:
      tail(B, F.Part.all{}, ks, N, tail(A, F.Part.all{}, Te.names.all(B, ks), N, h))
    case Bk.Term.Sig{_, +A, +B} F.Part.all{}:
      tail(B, m, ks, N, tail(A, m, F.Term.names(B, m, ks), N, h))
    case Bk.Term.Tup{_, _, _} F.Part.none{}:
      h
    case Bk.Term.Tup{+q, +a, +b} F.Part.runs{}:
      tail(b, m, ks, N, tail(a, F.Quan.part(q, m), F.Term.names(b, m, ks), N, h))
    case Bk.Term.Tup{+q, +a, +b} F.Part.rest{}:
      tail(b, m, ks, N, tail(a, F.Quan.part(q, m), F.Term.names(b, m, ks), N, h))
    case Bk.Term.Tup{+q, +a, +b} F.Part.all{}:
      tail(b, m, ks, N, tail(a, F.Quan.part(q, m), F.Term.names(b, m, ks), N, h))
    case Bk.Term.Prj{_} F.Part.none{}:
      h
    case Bk.Term.Prj{+h0} F.Part.runs{}:
      tail(h0, m, ks, N, h)
    case Bk.Term.Prj{+h0} F.Part.rest{}:
      tail(h0, m, ks, N, h)
    case Bk.Term.Prj{+h0} F.Part.all{}:
      tail(h0, m, ks, N, h)
    case Bk.Term.Enu{_} F.Part.none{}:
      h
    case Bk.Term.Enu{_} F.Part.runs{}:
      h
    case Bk.Term.Enu{_} F.Part.rest{}:
      h
    case Bk.Term.Enu{_} F.Part.all{}:
      h
    case Bk.Term.Lab{_} F.Part.none{}:
      h
    case Bk.Term.Lab{_} F.Part.runs{}:
      h
    case Bk.Term.Lab{_} F.Part.rest{}:
      h
    case Bk.Term.Lab{_} F.Part.all{}:
      h
    case Bk.Term.Mat{_, _, _} F.Part.none{}:
      h
    case Bk.Term.Mat{_, +h0, +m0} F.Part.runs{}:
      tail(m0, m, ks, N, tail(h0, m, F.Term.names(m0, m, ks), N, h))
    case Bk.Term.Mat{_, +h0, +m0} F.Part.rest{}:
      tail(m0, m, ks, N, tail(h0, m, F.Term.names(m0, m, ks), N, h))
    case Bk.Term.Mat{_, +h0, +m0} F.Part.all{}:
      tail(m0, m, ks, N, tail(h0, m, F.Term.names(m0, m, ks), N, h))
    case Bk.Term.Efq{} F.Part.none{}:
      h
    case Bk.Term.Efq{} F.Part.runs{}:
      h
    case Bk.Term.Efq{} F.Part.rest{}:
      h
    case Bk.Term.Efq{} F.Part.all{}:
      h
    case Bk.Term.Eql{_, _, +T} F.Part.none{}:
      h
    case Bk.Term.Eql{+a, +b, +T} F.Part.runs{}:
      tail(T, F.Part.none{}, ks, N, tail(b, F.Part.none{}, Te.names.none(T, ks), N, tail(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, Te.names.none(T, ks)), N, h)))
    case Bk.Term.Eql{+a, +b, +T} F.Part.rest{}:
      tail(T, F.Part.all{}, ks, N, tail(b, F.Part.all{}, Te.names.all(T, ks), N, tail(a, F.Part.all{}, Te.names.all2(b, T, ks), N, h)))
    case Bk.Term.Eql{+a, +b, +T} F.Part.all{}:
      tail(T, m, ks, N, tail(b, m, F.Term.names(T, m, ks), N, tail(a, m, F.Term.names(b, m, F.Term.names(T, m, ks)), N, h)))
    case Bk.Term.Rfl{} F.Part.none{}:
      h
    case Bk.Term.Rfl{} F.Part.runs{}:
      h
    case Bk.Term.Rfl{} F.Part.rest{}:
      h
    case Bk.Term.Rfl{} F.Part.all{}:
      h
    case Bk.Term.Rwt{_, +P, _} F.Part.none{}:
      h
    case Bk.Term.Rwt{+e, +P, +f} F.Part.runs{}:
      tail(f, m, ks, N, tail(P, F.Part.none{}, F.Term.names(f, m, ks), N, tail(e, m, F.Term.names(P, F.Part.none{}, F.Term.names(f, m, ks)), N, h)))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.rest{}:
      tail(f, m, ks, N, tail(P, F.Part.all{}, F.Term.names(f, m, ks), N, tail(e, m, F.Term.names(P, F.Part.all{}, F.Term.names(f, m, ks)), N, h)))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.all{}:
      tail(f, m, ks, N, tail(P, m, F.Term.names(f, m, ks), N, tail(e, m, F.Term.names(P, m, F.Term.names(f, m, ks)), N, h)))

# they may be others
def swap(t: Bk.Term, +m: F.Part, +ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +h: K.Yes(Sd.Names.within(F.Term.names(t, m, ks), N)), +g: K.Yes(Sd.Names.within(js, N))) -> K.Yes(Sd.Names.within(F.Term.names(t, m, js), N)):
  match t m:
    case Bk.Term.Var{_} F.Part.none{}:
      g
    case Bk.Term.Var{_} F.Part.runs{}:
      g
    case Bk.Term.Var{_} F.Part.rest{}:
      g
    case Bk.Term.Var{_} F.Part.all{}:
      g
    case Bk.Term.Ref{_} F.Part.none{}:
      g
    case Bk.Term.Ref{+k} F.Part.runs{}:
      K.and.i(Sd.Names.has(N, k), Sd.Names.within(js, N), K.and.l(Sd.Names.has(N, k), Sd.Names.within(ks, N), h), g)
    case Bk.Term.Ref{_} F.Part.rest{}:
      g
    case Bk.Term.Ref{+k} F.Part.all{}:
      K.and.i(Sd.Names.has(N, k), Sd.Names.within(js, N), K.and.l(Sd.Names.has(N, k), Sd.Names.within(ks, N), h), g)
    case Bk.Term.Ann{_, +T} F.Part.none{}:
      g
    case Bk.Term.Ann{+x, +T} F.Part.runs{}:
      swap(x, m, Te.names.none(T, ks), Te.names.none(T, js), N, h, swap(T, F.Part.none{}, ks, js, N, tail(x, m, Te.names.none(T, ks), N, h), g))
    case Bk.Term.Ann{+x, +T} F.Part.rest{}:
      swap(x, m, Te.names.all(T, ks), Te.names.all(T, js), N, h, swap(T, F.Part.all{}, ks, js, N, tail(x, m, Te.names.all(T, ks), N, h), g))
    case Bk.Term.Ann{+x, +T} F.Part.all{}:
      swap(x, m, F.Term.names(T, m, ks), F.Term.names(T, m, js), N, h, swap(T, m, ks, js, N, tail(x, m, F.Term.names(T, m, ks), N, h), g))
    case Bk.Term.Let{_, _, _} F.Part.none{}:
      g
    case Bk.Term.Let{+q, +v, +f} F.Part.runs{}:
      swap(v, F.Quan.part(q, m), F.Term.names(f, m, ks), F.Term.names(f, m, js), N, h, swap(f, m, ks, js, N, tail(v, F.Quan.part(q, m), F.Term.names(f, m, ks), N, h), g))
    case Bk.Term.Let{+q, +v, +f} F.Part.rest{}:
      swap(v, F.Quan.part(q, m), F.Term.names(f, m, ks), F.Term.names(f, m, js), N, h, swap(f, m, ks, js, N, tail(v, F.Quan.part(q, m), F.Term.names(f, m, ks), N, h), g))
    case Bk.Term.Let{+q, +v, +f} F.Part.all{}:
      swap(v, F.Quan.part(q, m), F.Term.names(f, m, ks), F.Term.names(f, m, js), N, h, swap(f, m, ks, js, N, tail(v, F.Quan.part(q, m), F.Term.names(f, m, ks), N, h), g))
    case Bk.Term.Typ{_} F.Part.none{}:
      g
    case Bk.Term.Typ{+q} F.Part.runs{}:
      swap(q, F.Part.none{}, ks, js, N, h, g)
    case Bk.Term.Typ{+q} F.Part.rest{}:
      swap(q, F.Part.all{}, ks, js, N, h, g)
    case Bk.Term.Typ{+q} F.Part.all{}:
      swap(q, m, ks, js, N, h, g)
    case Bk.Term.Min{_, _} F.Part.none{}:
      g
    case Bk.Term.Min{+a, +b} F.Part.runs{}:
      swap(a, m, F.Term.names(b, m, ks), F.Term.names(b, m, js), N, h, swap(b, m, ks, js, N, tail(a, m, F.Term.names(b, m, ks), N, h), g))
    case Bk.Term.Min{+a, +b} F.Part.rest{}:
      swap(a, m, F.Term.names(b, m, ks), F.Term.names(b, m, js), N, h, swap(b, m, ks, js, N, tail(a, m, F.Term.names(b, m, ks), N, h), g))
    case Bk.Term.Min{+a, +b} F.Part.all{}:
      swap(a, m, F.Term.names(b, m, ks), F.Term.names(b, m, js), N, h, swap(b, m, ks, js, N, tail(a, m, F.Term.names(b, m, ks), N, h), g))
    case Bk.Term.All{_, +A, +B} F.Part.none{}:
      g
    case Bk.Term.All{_, +A, +B} F.Part.runs{}:
      swap(A, F.Part.none{}, Te.names.none(B, ks), Te.names.none(B, js), N, h, swap(B, F.Part.none{}, ks, js, N, tail(A, F.Part.none{}, Te.names.none(B, ks), N, h), g))
    case Bk.Term.All{_, +A, +B} F.Part.rest{}:
      swap(A, F.Part.all{}, Te.names.all(B, ks), Te.names.all(B, js), N, h, swap(B, F.Part.all{}, ks, js, N, tail(A, F.Part.all{}, Te.names.all(B, ks), N, h), g))
    case Bk.Term.All{_, +A, +B} F.Part.all{}:
      swap(A, m, F.Term.names(B, m, ks), F.Term.names(B, m, js), N, h, swap(B, m, ks, js, N, tail(A, m, F.Term.names(B, m, ks), N, h), g))
    case Bk.Term.Lam{_, _} F.Part.none{}:
      g
    case Bk.Term.Lam{_, +f} F.Part.runs{}:
      swap(f, m, ks, js, N, h, g)
    case Bk.Term.Lam{_, +f} F.Part.rest{}:
      swap(f, m, ks, js, N, h, g)
    case Bk.Term.Lam{_, +f} F.Part.all{}:
      swap(f, m, ks, js, N, h, g)
    case Bk.Term.App{_, _, _} F.Part.none{}:
      g
    case Bk.Term.App{+q, +f, +x} F.Part.runs{}:
      +t1 = F.Quan.part(q, m)
      swap(f, m, F.Term.names(x, t1, ks), F.Term.names(x, t1, js), N, h, swap(x, t1, ks, js, N, tail(f, m, F.Term.names(x, t1, ks), N, h), g))
    case Bk.Term.App{+q, +f, +x} F.Part.rest{}:
      +t2 = F.Quan.part(q, m)
      swap(f, m, F.Term.names(x, t2, ks), F.Term.names(x, t2, js), N, h, swap(x, t2, ks, js, N, tail(f, m, F.Term.names(x, t2, ks), N, h), g))
    case Bk.Term.App{+q, +f, +x} F.Part.all{}:
      +t3 = F.Quan.part(q, m)
      swap(f, m, F.Term.names(x, t3, ks), F.Term.names(x, t3, js), N, h, swap(x, t3, ks, js, N, tail(f, m, F.Term.names(x, t3, ks), N, h), g))
    case Bk.Term.Sig{_, +A, +B} F.Part.none{}:
      g
    case Bk.Term.Sig{_, +A, +B} F.Part.runs{}:
      swap(A, F.Part.none{}, Te.names.none(B, ks), Te.names.none(B, js), N, h, swap(B, F.Part.none{}, ks, js, N, tail(A, F.Part.none{}, Te.names.none(B, ks), N, h), g))
    case Bk.Term.Sig{_, +A, +B} F.Part.rest{}:
      swap(A, F.Part.all{}, Te.names.all(B, ks), Te.names.all(B, js), N, h, swap(B, F.Part.all{}, ks, js, N, tail(A, F.Part.all{}, Te.names.all(B, ks), N, h), g))
    case Bk.Term.Sig{_, +A, +B} F.Part.all{}:
      swap(A, m, F.Term.names(B, m, ks), F.Term.names(B, m, js), N, h, swap(B, m, ks, js, N, tail(A, m, F.Term.names(B, m, ks), N, h), g))
    case Bk.Term.Tup{_, _, _} F.Part.none{}:
      g
    case Bk.Term.Tup{+q, +a, +b} F.Part.runs{}:
      swap(a, F.Quan.part(q, m), F.Term.names(b, m, ks), F.Term.names(b, m, js), N, h, swap(b, m, ks, js, N, tail(a, F.Quan.part(q, m), F.Term.names(b, m, ks), N, h), g))
    case Bk.Term.Tup{+q, +a, +b} F.Part.rest{}:
      swap(a, F.Quan.part(q, m), F.Term.names(b, m, ks), F.Term.names(b, m, js), N, h, swap(b, m, ks, js, N, tail(a, F.Quan.part(q, m), F.Term.names(b, m, ks), N, h), g))
    case Bk.Term.Tup{+q, +a, +b} F.Part.all{}:
      swap(a, F.Quan.part(q, m), F.Term.names(b, m, ks), F.Term.names(b, m, js), N, h, swap(b, m, ks, js, N, tail(a, F.Quan.part(q, m), F.Term.names(b, m, ks), N, h), g))
    case Bk.Term.Prj{_} F.Part.none{}:
      g
    case Bk.Term.Prj{+h0} F.Part.runs{}:
      swap(h0, m, ks, js, N, h, g)
    case Bk.Term.Prj{+h0} F.Part.rest{}:
      swap(h0, m, ks, js, N, h, g)
    case Bk.Term.Prj{+h0} F.Part.all{}:
      swap(h0, m, ks, js, N, h, g)
    case Bk.Term.Enu{_} F.Part.none{}:
      g
    case Bk.Term.Enu{_} F.Part.runs{}:
      g
    case Bk.Term.Enu{_} F.Part.rest{}:
      g
    case Bk.Term.Enu{_} F.Part.all{}:
      g
    case Bk.Term.Lab{_} F.Part.none{}:
      g
    case Bk.Term.Lab{_} F.Part.runs{}:
      g
    case Bk.Term.Lab{_} F.Part.rest{}:
      g
    case Bk.Term.Lab{_} F.Part.all{}:
      g
    case Bk.Term.Mat{_, _, _} F.Part.none{}:
      g
    case Bk.Term.Mat{_, +h0, +m0} F.Part.runs{}:
      swap(h0, m, F.Term.names(m0, m, ks), F.Term.names(m0, m, js), N, h, swap(m0, m, ks, js, N, tail(h0, m, F.Term.names(m0, m, ks), N, h), g))
    case Bk.Term.Mat{_, +h0, +m0} F.Part.rest{}:
      swap(h0, m, F.Term.names(m0, m, ks), F.Term.names(m0, m, js), N, h, swap(m0, m, ks, js, N, tail(h0, m, F.Term.names(m0, m, ks), N, h), g))
    case Bk.Term.Mat{_, +h0, +m0} F.Part.all{}:
      swap(h0, m, F.Term.names(m0, m, ks), F.Term.names(m0, m, js), N, h, swap(m0, m, ks, js, N, tail(h0, m, F.Term.names(m0, m, ks), N, h), g))
    case Bk.Term.Efq{} F.Part.none{}:
      g
    case Bk.Term.Efq{} F.Part.runs{}:
      g
    case Bk.Term.Efq{} F.Part.rest{}:
      g
    case Bk.Term.Efq{} F.Part.all{}:
      g
    case Bk.Term.Eql{_, _, +T} F.Part.none{}:
      g
    case Bk.Term.Eql{+a, +b, +T} F.Part.runs{}:
      +t4 = F.Term.names(b, F.Part.none{}, Te.names.none(T, ks))
      swap(a, F.Part.none{}, t4, F.Term.names(b, F.Part.none{}, Te.names.none(T, js)), N, h, swap(b, F.Part.none{}, Te.names.none(T, ks), Te.names.none(T, js), N, tail(a, F.Part.none{}, t4, N, h), swap(T, F.Part.none{}, ks, js, N, tail(b, F.Part.none{}, Te.names.none(T, ks), N, tail(a, F.Part.none{}, t4, N, h)), g)))
    case Bk.Term.Eql{+a, +b, +T} F.Part.rest{}:
      +t5 = tail(a, F.Part.all{}, Te.names.all2(b, T, ks), N, h)
      swap(a, F.Part.all{}, Te.names.all2(b, T, ks), Te.names.all2(b, T, js), N, h, swap(b, F.Part.all{}, Te.names.all(T, ks), Te.names.all(T, js), N, t5, swap(T, F.Part.all{}, ks, js, N, tail(b, F.Part.all{}, Te.names.all(T, ks), N, t5), g)))
    case Bk.Term.Eql{+a, +b, +T} F.Part.all{}:
      +t6 = F.Term.names(b, m, F.Term.names(T, m, ks))
      swap(a, m, t6, F.Term.names(b, m, F.Term.names(T, m, js)), N, h, swap(b, m, F.Term.names(T, m, ks), F.Term.names(T, m, js), N, tail(a, m, t6, N, h), swap(T, m, ks, js, N, tail(b, m, F.Term.names(T, m, ks), N, tail(a, m, t6, N, h)), g)))
    case Bk.Term.Rfl{} F.Part.none{}:
      g
    case Bk.Term.Rfl{} F.Part.runs{}:
      g
    case Bk.Term.Rfl{} F.Part.rest{}:
      g
    case Bk.Term.Rfl{} F.Part.all{}:
      g
    case Bk.Term.Rwt{_, +P, _} F.Part.none{}:
      g
    case Bk.Term.Rwt{+e, +P, +f} F.Part.runs{}:
      +t7 = F.Term.names(P, F.Part.none{}, F.Term.names(f, m, ks))
      swap(e, m, t7, F.Term.names(P, F.Part.none{}, F.Term.names(f, m, js)), N, h, swap(P, F.Part.none{}, F.Term.names(f, m, ks), F.Term.names(f, m, js), N, tail(e, m, t7, N, h), swap(f, m, ks, js, N, tail(P, F.Part.none{}, F.Term.names(f, m, ks), N, tail(e, m, t7, N, h)), g)))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.rest{}:
      +t8 = F.Term.names(P, F.Part.all{}, F.Term.names(f, m, ks))
      swap(e, m, t8, F.Term.names(P, F.Part.all{}, F.Term.names(f, m, js)), N, h, swap(P, F.Part.all{}, F.Term.names(f, m, ks), F.Term.names(f, m, js), N, tail(e, m, t8, N, h), swap(f, m, ks, js, N, tail(P, F.Part.all{}, F.Term.names(f, m, ks), N, tail(e, m, t8, N, h)), g)))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.all{}:
      +t9 = F.Term.names(P, m, F.Term.names(f, m, ks))
      swap(e, m, t9, F.Term.names(P, m, F.Term.names(f, m, js)), N, h, swap(P, m, F.Term.names(f, m, ks), F.Term.names(f, m, js), N, tail(e, m, t9, N, h), swap(f, m, ks, js, N, tail(P, m, F.Term.names(f, m, ks), N, tail(e, m, t9, N, h)), g)))

# a part of a term that has all names has them at any quantity
def unquan(q: Bk.Quan, -t: Bk.Term, -ks: List<&2, List<&2, Word(8n)>>, -N: List<&2, List<&2, Word(8n)>>, h: K.Yes(Sd.Names.within(F.Term.names(t, F.Quan.part(q, F.Part.all{}), ks), N))) -> K.Yes(Sd.Names.within(Te.names.all(t, ks), N)):
  match q:
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

# N has all names of t, when it has those that Term.names gives
def full(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +h: K.Yes(Sd.Names.within(Te.names.all(t, ks), N))) -> K.Yes(known(t, N)):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      K.and.l(Sd.Names.has(N, k), Sd.Names.within(ks, N), h)
    case Bk.Term.Ann{+x, +T}:
      K.and.i(known(x, N), known(T, N), full(x, Te.names.all(T, ks), N, h), full(T, ks, N, tail(x, F.Part.all{}, Te.names.all(T, ks), N, h)))
    case Bk.Term.Let{+q, +v, +f}:
      K.and.i(known(v, N), known(f, N), full(v, Te.names.all(f, ks), N, unquan(q, v, Te.names.all(f, ks), N, h)), full(f, ks, N, tail(v, F.Quan.part(q, F.Part.all{}), Te.names.all(f, ks), N, h)))
    case Bk.Term.Typ{+q}:
      full(q, ks, N, h)
    case Bk.Term.Min{+a, +b}:
      K.and.i(known(a, N), known(b, N), full(a, Te.names.all(b, ks), N, h), full(b, ks, N, tail(a, F.Part.all{}, Te.names.all(b, ks), N, h)))
    case Bk.Term.All{_, +A, +B}:
      K.and.i(known(A, N), known(B, N), full(A, Te.names.all(B, ks), N, h), full(B, ks, N, tail(A, F.Part.all{}, Te.names.all(B, ks), N, h)))
    case Bk.Term.Lam{_, +f}:
      full(f, ks, N, h)
    case Bk.Term.App{+q, +f, +x}:
      +t1 = F.Term.names(x, F.Quan.part(q, F.Part.all{}), ks)
      K.and.i(known(f, N), known(x, N), full(f, t1, N, h), full(x, ks, N, unquan(q, x, ks, N, tail(f, F.Part.all{}, t1, N, h))))
    case Bk.Term.Sig{_, +A, +B}:
      K.and.i(known(A, N), known(B, N), full(A, Te.names.all(B, ks), N, h), full(B, ks, N, tail(A, F.Part.all{}, Te.names.all(B, ks), N, h)))
    case Bk.Term.Tup{+q, +a, +b}:
      K.and.i(known(a, N), known(b, N), full(a, Te.names.all(b, ks), N, unquan(q, a, Te.names.all(b, ks), N, h)), full(b, ks, N, tail(a, F.Quan.part(q, F.Part.all{}), Te.names.all(b, ks), N, h)))
    case Bk.Term.Prj{+h0}:
      full(h0, ks, N, h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h0, +m0}:
      K.and.i(known(h0, N), known(m0, N), full(h0, Te.names.all(m0, ks), N, h), full(m0, ks, N, tail(h0, F.Part.all{}, Te.names.all(m0, ks), N, h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      +t2 = tail(a, F.Part.all{}, Te.names.all2(b, T, ks), N, h)
      K.and.i(known(a, N), Bool.and(known(b, N), known(T, N)), full(a, Te.names.all2(b, T, ks), N, h), K.and.i(known(b, N), known(T, N), full(b, Te.names.all(T, ks), N, t2), full(T, ks, N, tail(b, F.Part.all{}, Te.names.all(T, ks), N, t2))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      +t3 = tail(e, F.Part.all{}, Te.names.all2(P, f, ks), N, h)
      K.and.i(known(e, N), Bool.and(known(P, N), known(f, N)), full(e, Te.names.all2(P, f, ks), N, h), K.and.i(known(P, N), known(f, N), full(P, Te.names.all(f, ks), N, t3), full(f, ks, N, tail(P, F.Part.all{}, Te.names.all(f, ks), N, t3))))

# the same for a part at the quantity q, when the names that run and the others are there
def full.at(q: Bk.Quan, +t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, h: K.Yes(Sd.Names.within(F.Term.names(t, F.Quan.part(q, F.Part.runs{}), ks), N)), g: K.Yes(Sd.Names.within(F.Term.names(t, F.Quan.part(q, F.Part.rest{}), js), N)),
  r: @x: K.Yes(Sd.Names.within(F.Term.names(t, F.Part.runs{}, ks), N)) -> @y: K.Yes(Sd.Names.within(Te.names.rest(t, js), N)) -> K.Yes(known(t, N))) -> K.Yes(known(t, N)):
  match q:
    case Bk.Quan.Q0{}:
      full(t, js, N, g)
    case Bk.Quan.Q1{}:
      r(h, g)
    case Bk.Quan.Q2{}:
      r(h, g)

# N has all names of t, when it has those that run and the others
def halves(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +h: K.Yes(Sd.Names.within(F.Term.names(t, F.Part.runs{}, ks), N)), +g: K.Yes(Sd.Names.within(Te.names.rest(t, js), N))) -> K.Yes(known(t, N)):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      K.and.l(Sd.Names.has(N, k), Sd.Names.within(ks, N), h)
    case Bk.Term.Ann{+x, +T}:
      K.and.i(known(x, N), known(T, N), halves(x, Te.names.none(T, ks), Te.names.all(T, js), N, h, g), full(T, js, N, tail(x, F.Part.rest{}, Te.names.all(T, js), N, g)))
    case Bk.Term.Let{+q, +v, +f}:
      +t1 = F.Term.names(f, F.Part.runs{}, ks)
      K.and.i(known(v, N), known(f, N), full.at(q, v, t1, Te.names.rest(f, js), N, h, g, u => w => halves(v, t1, Te.names.rest(f, js), N, u, w)), halves(f, ks, js, N, tail(v, F.Quan.part(q, F.Part.runs{}), t1, N, h), tail(v, F.Quan.part(q, F.Part.rest{}), Te.names.rest(f, js), N, g)))
    case Bk.Term.Typ{+q}:
      full(q, js, N, g)
    case Bk.Term.Min{+a, +b}:
      K.and.i(known(a, N), known(b, N), halves(a, F.Term.names(b, F.Part.runs{}, ks), Te.names.rest(b, js), N, h, g), halves(b, ks, js, N, tail(a, F.Part.runs{}, F.Term.names(b, F.Part.runs{}, ks), N, h), tail(a, F.Part.rest{}, Te.names.rest(b, js), N, g)))
    case Bk.Term.All{_, +A, +B}:
      K.and.i(known(A, N), known(B, N), full(A, Te.names.all(B, js), N, g), full(B, js, N, tail(A, F.Part.all{}, Te.names.all(B, js), N, g)))
    case Bk.Term.Lam{_, +f}:
      halves(f, ks, js, N, h, g)
    case Bk.Term.App{+q, +f, +x}:
      +t3 = F.Term.names(x, F.Quan.part(q, F.Part.rest{}), js)
      +t2 = F.Term.names(x, F.Quan.part(q, F.Part.runs{}), ks)
      K.and.i(known(f, N), known(x, N), halves(f, t2, t3, N, h, g), full.at(q, x, ks, js, N, tail(f, F.Part.runs{}, t2, N, h), tail(f, F.Part.rest{}, t3, N, g), u => w => halves(x, ks, js, N, u, w)))
    case Bk.Term.Sig{_, +A, +B}:
      K.and.i(known(A, N), known(B, N), full(A, Te.names.all(B, js), N, g), full(B, js, N, tail(A, F.Part.all{}, Te.names.all(B, js), N, g)))
    case Bk.Term.Tup{+q, +a, +b}:
      +t4 = F.Term.names(b, F.Part.runs{}, ks)
      K.and.i(known(a, N), known(b, N), full.at(q, a, t4, Te.names.rest(b, js), N, h, g, u => w => halves(a, t4, Te.names.rest(b, js), N, u, w)), halves(b, ks, js, N, tail(a, F.Quan.part(q, F.Part.runs{}), t4, N, h), tail(a, F.Quan.part(q, F.Part.rest{}), Te.names.rest(b, js), N, g)))
    case Bk.Term.Prj{+h0}:
      halves(h0, ks, js, N, h, g)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h0, +m0}:
      K.and.i(known(h0, N), known(m0, N), halves(h0, F.Term.names(m0, F.Part.runs{}, ks), Te.names.rest(m0, js), N, h, g), halves(m0, ks, js, N, tail(h0, F.Part.runs{}, F.Term.names(m0, F.Part.runs{}, ks), N, h), tail(h0, F.Part.rest{}, Te.names.rest(m0, js), N, g)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      +t5 = tail(a, F.Part.all{}, Te.names.all2(b, T, js), N, g)
      K.and.i(known(a, N), Bool.and(known(b, N), known(T, N)), full(a, Te.names.all2(b, T, js), N, g), K.and.i(known(b, N), known(T, N), full(b, Te.names.all(T, js), N, t5), full(T, js, N, tail(b, F.Part.all{}, Te.names.all(T, js), N, t5))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      +t7 = F.Term.names(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, ks))
      +t6 = F.Term.names(P, F.Part.all{}, Te.names.rest(f, js))
      K.and.i(known(e, N), Bool.and(known(P, N), known(f, N)), halves(e, t7, t6, N, h, g), K.and.i(known(P, N), known(f, N), full(P, Te.names.rest(f, js), N, tail(e, F.Part.rest{}, t6, N, g)), halves(f, ks, js, N, tail(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, ks), N, tail(e, F.Part.runs{}, t7, N, h)), tail(P, F.Part.all{}, Te.names.rest(f, js), N, tail(e, F.Part.rest{}, t6, N, g)))))
