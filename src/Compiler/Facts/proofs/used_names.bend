# Facts: names
# ============
#
# The names of a term, and lists that have them.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/proof.bend as Np
import ../impl.bend as F

# Bools
# -----

def both(a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Sk.and.i(a, b, h, g)

def or.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.l(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Sk.ff({b == True{} : Bool}, h)

# Lists of names
# --------------

def has(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Sd.Name.is_eq(j, k), has(rest, k))

# N has each name of ks
def sub(ks: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(has(N, k), sub(rest, N))

def sub.at.if(b: Bool, -c: Bool, -j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {has(N, j) == True{} : Bool}, g: {Bool.or(b, c) == True{} : Bool}, r: @x: {c == True{} : Bool} -> {has(N, k) == True{} : Bool}, q: @x: {Sd.Name.is_eq(j, k) == True{} : Bool} -> {j == k : List<&2, Word(8n)>}) -> {has(N, k) == True{} : Bool}:
  match b:
    case True{}:
      %q(e) : {has(N, _) == True{} : Bool}
      h
    case False{}:
      r(g)

# a list that has the names of ks has each one
def sub.at(ks: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +h: {sub(ks, N) == True{} : Bool}, g: {has(ks, k) == True{} : Bool}) -> {has(N, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      Sk.ff({has(N, k) == True{} : Bool}, g)
    case Con{+j, +rest}:
      sub.at.if(Sd.Name.is_eq(j, k), has(rest, k), j, k, N, {==}, Sk.and.l(has(N, j), sub(rest, N), h), g, x => sub.at(rest, N, k, Sk.and.r(has(N, j), sub(rest, N), h), x), x => Np.name.eq(j, k, x))

def sub.trans(ks: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +h: {sub(ks, M) == True{} : Bool}, +g: {sub(M, N) == True{} : Bool}) -> {sub(ks, N) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      both(has(N, k), sub(rest, N), sub.at(M, N, k, g, Sk.and.l(has(M, k), sub(rest, M), h)), sub.trans(rest, M, N, Sk.and.r(has(M, k), sub(rest, M), h), g))

def sub.con(ks: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, +h: {sub(ks, N) == True{} : Bool}) -> {sub(ks, Con{j, N}) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      both(has(Con{j, N}, k), sub(rest, Con{j, N}), or.r(Sd.Name.is_eq(j, k), has(N, k), Sk.and.l(has(N, k), sub(rest, N), h)), sub.con(rest, N, j, Sk.and.r(has(N, k), sub(rest, N), h)))

def has.head(+k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>) -> {has(Con{k, N}, k) == True{} : Bool}:
  or.l(Sd.Name.is_eq(k, k), has(N, k), Np.name.refl(k))

def sub.refl(ks: List<&2, List<&2, Word(8n)>>) -> {sub(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      both(has(Con{k, rest}, k), sub(rest, Con{k, rest}), has.head(k, rest), sub.con(rest, rest, k, sub.refl(rest)))

# more in front of both
def sub.two(+j: List<&2, Word(8n)>, +M: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, h: {sub(M, N) == True{} : Bool}) -> {sub(Con{j, M}, Con{j, N}) == True{} : Bool}:
  both(has(Con{j, N}, j), sub(M, Con{j, N}), has.head(j, N), sub.con(M, N, j, h))

def app(A: List<&2, List<&2, Word(8n)>>, B: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  F.Names.join(A, B)

def app.l(A: List<&2, List<&2, Word(8n)>>, +B: List<&2, List<&2, Word(8n)>>) -> {sub(A, app(A, B)) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      sub.two(k, rest, app(rest, B), app.l(rest, B))

def app.r(A: List<&2, List<&2, Word(8n)>>, +B: List<&2, List<&2, Word(8n)>>) -> {sub(B, app(A, B)) == True{} : Bool}:
  match A:
    case Nil{}:
      sub.refl(B)
    case Con{+k, +rest}:
      sub.con(B, app(rest, B), k, app.r(rest, B))

def app.sub(A: List<&2, List<&2, Word(8n)>>, +B: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +h: {sub(A, N) == True{} : Bool}, +g: {sub(B, N) == True{} : Bool}) -> {sub(app(A, B), N) == True{} : Bool}:
  match A:
    case Nil{}:
      g
    case Con{+k, +rest}:
      both(has(N, k), sub(app(rest, B), N), Sk.and.l(has(N, k), sub(rest, N), h), app.sub(rest, B, N, Sk.and.r(has(N, k), sub(rest, N), h), g))

# Terms
# -----

# N has each name of t
def known(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case Bk.Term.Ref{k}:
      has(N, k)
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

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# Names collected from a term precede the list supplied to it.
def names.prepend(-t: Bk.Term, -m: F.Part, -x: Names(), -y: Names(), -ks: Names(),
  h: {x == app(y, ks) : Names()},
  g: {F.Term.names(t, m, app(y, ks)) == app(F.Term.names(t, m, y), ks) : Names()}) ->
  {F.Term.names(t, m, x) == app(F.Term.names(t, m, y), ks) : Names()}:
  %Equal.sym(Names(), x, app(y, ks), h) : {F.Term.names(t, m, _) == app(F.Term.names(t, m, y), ks) : Names()}
  g

def names.join(t: Bk.Term, +m: F.Part, +xs: Names(), +ys: Names()) ->
  {F.Term.names(t, m, app(xs, ys)) == app(F.Term.names(t, m, xs), ys) : Names()}:
  match t m:
    case _ F.Part.none{}:
      {==}
    case Bk.Term.Ref{_} F.Part.rest{}:
      {==}
    case Bk.Term.Ref{_} F.Part.all{}:
      {==}
    case Bk.Term.Ref{_} F.Part.runs{}:
      {==}
    case Bk.Term.Ann{+x, +T} F.Part.runs{}:
      names.prepend(x, F.Part.runs{}, F.Term.names(T, F.Part.dead(F.Part.runs{}), app(xs, ys)), F.Term.names(T, F.Part.dead(F.Part.runs{}), xs), ys,
        names.join(T, F.Part.dead(F.Part.runs{}), xs, ys),
        names.join(x, F.Part.runs{}, F.Term.names(T, F.Part.dead(F.Part.runs{}), xs), ys))
    case Bk.Term.Ann{+x, +T} F.Part.rest{}:
      names.prepend(x, F.Part.rest{}, F.Term.names(T, F.Part.dead(F.Part.rest{}), app(xs, ys)), F.Term.names(T, F.Part.dead(F.Part.rest{}), xs), ys,
        names.join(T, F.Part.dead(F.Part.rest{}), xs, ys),
        names.join(x, F.Part.rest{}, F.Term.names(T, F.Part.dead(F.Part.rest{}), xs), ys))
    case Bk.Term.Ann{+x, +T} F.Part.all{}:
      names.prepend(x, F.Part.all{}, F.Term.names(T, F.Part.dead(F.Part.all{}), app(xs, ys)), F.Term.names(T, F.Part.dead(F.Part.all{}), xs), ys,
        names.join(T, F.Part.dead(F.Part.all{}), xs, ys),
        names.join(x, F.Part.all{}, F.Term.names(T, F.Part.dead(F.Part.all{}), xs), ys))
    case Bk.Term.Let{+q, +v, +f} F.Part.runs{}:
      names.prepend(v, F.Quan.part(q, F.Part.runs{}), F.Term.names(f, F.Part.runs{}, app(xs, ys)), F.Term.names(f, F.Part.runs{}, xs), ys,
        names.join(f, F.Part.runs{}, xs, ys),
        names.join(v, F.Quan.part(q, F.Part.runs{}), F.Term.names(f, F.Part.runs{}, xs), ys))
    case Bk.Term.Let{+q, +v, +f} F.Part.rest{}:
      names.prepend(v, F.Quan.part(q, F.Part.rest{}), F.Term.names(f, F.Part.rest{}, app(xs, ys)), F.Term.names(f, F.Part.rest{}, xs), ys,
        names.join(f, F.Part.rest{}, xs, ys),
        names.join(v, F.Quan.part(q, F.Part.rest{}), F.Term.names(f, F.Part.rest{}, xs), ys))
    case Bk.Term.Let{+q, +v, +f} F.Part.all{}:
      names.prepend(v, F.Quan.part(q, F.Part.all{}), F.Term.names(f, F.Part.all{}, app(xs, ys)), F.Term.names(f, F.Part.all{}, xs), ys,
        names.join(f, F.Part.all{}, xs, ys),
        names.join(v, F.Quan.part(q, F.Part.all{}), F.Term.names(f, F.Part.all{}, xs), ys))
    case Bk.Term.Typ{q} F.Part.runs{}:
      names.join(q, F.Part.dead(F.Part.runs{}), xs, ys)
    case Bk.Term.Typ{q} F.Part.rest{}:
      names.join(q, F.Part.dead(F.Part.rest{}), xs, ys)
    case Bk.Term.Typ{q} F.Part.all{}:
      names.join(q, F.Part.dead(F.Part.all{}), xs, ys)
    case Bk.Term.Min{+a, +b} F.Part.runs{}:
      names.prepend(a, F.Part.runs{}, F.Term.names(b, F.Part.runs{}, app(xs, ys)), F.Term.names(b, F.Part.runs{}, xs), ys,
        names.join(b, F.Part.runs{}, xs, ys),
        names.join(a, F.Part.runs{}, F.Term.names(b, F.Part.runs{}, xs), ys))
    case Bk.Term.Min{+a, +b} F.Part.rest{}:
      names.prepend(a, F.Part.rest{}, F.Term.names(b, F.Part.rest{}, app(xs, ys)), F.Term.names(b, F.Part.rest{}, xs), ys,
        names.join(b, F.Part.rest{}, xs, ys),
        names.join(a, F.Part.rest{}, F.Term.names(b, F.Part.rest{}, xs), ys))
    case Bk.Term.Min{+a, +b} F.Part.all{}:
      names.prepend(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, app(xs, ys)), F.Term.names(b, F.Part.all{}, xs), ys,
        names.join(b, F.Part.all{}, xs, ys),
        names.join(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, xs), ys))
    case Bk.Term.All{_, +A, +B} F.Part.runs{}:
      names.prepend(A, F.Part.dead(F.Part.runs{}), F.Term.names(B, F.Part.dead(F.Part.runs{}), app(xs, ys)), F.Term.names(B, F.Part.dead(F.Part.runs{}), xs), ys,
        names.join(B, F.Part.dead(F.Part.runs{}), xs, ys),
        names.join(A, F.Part.dead(F.Part.runs{}), F.Term.names(B, F.Part.dead(F.Part.runs{}), xs), ys))
    case Bk.Term.All{_, +A, +B} F.Part.rest{}:
      names.prepend(A, F.Part.dead(F.Part.rest{}), F.Term.names(B, F.Part.dead(F.Part.rest{}), app(xs, ys)), F.Term.names(B, F.Part.dead(F.Part.rest{}), xs), ys,
        names.join(B, F.Part.dead(F.Part.rest{}), xs, ys),
        names.join(A, F.Part.dead(F.Part.rest{}), F.Term.names(B, F.Part.dead(F.Part.rest{}), xs), ys))
    case Bk.Term.All{_, +A, +B} F.Part.all{}:
      names.prepend(A, F.Part.dead(F.Part.all{}), F.Term.names(B, F.Part.dead(F.Part.all{}), app(xs, ys)), F.Term.names(B, F.Part.dead(F.Part.all{}), xs), ys,
        names.join(B, F.Part.dead(F.Part.all{}), xs, ys),
        names.join(A, F.Part.dead(F.Part.all{}), F.Term.names(B, F.Part.dead(F.Part.all{}), xs), ys))
    case Bk.Term.Lam{_, f} F.Part.runs{}:
      names.join(f, F.Part.runs{}, xs, ys)
    case Bk.Term.Lam{_, f} F.Part.rest{}:
      names.join(f, F.Part.rest{}, xs, ys)
    case Bk.Term.Lam{_, f} F.Part.all{}:
      names.join(f, F.Part.all{}, xs, ys)
    case Bk.Term.App{+q, +f, +x} F.Part.runs{}:
      names.prepend(f, F.Part.runs{}, F.Term.names(x, F.Quan.part(q, F.Part.runs{}), app(xs, ys)), F.Term.names(x, F.Quan.part(q, F.Part.runs{}), xs), ys,
        names.join(x, F.Quan.part(q, F.Part.runs{}), xs, ys),
        names.join(f, F.Part.runs{}, F.Term.names(x, F.Quan.part(q, F.Part.runs{}), xs), ys))
    case Bk.Term.App{+q, +f, +x} F.Part.rest{}:
      names.prepend(f, F.Part.rest{}, F.Term.names(x, F.Quan.part(q, F.Part.rest{}), app(xs, ys)), F.Term.names(x, F.Quan.part(q, F.Part.rest{}), xs), ys,
        names.join(x, F.Quan.part(q, F.Part.rest{}), xs, ys),
        names.join(f, F.Part.rest{}, F.Term.names(x, F.Quan.part(q, F.Part.rest{}), xs), ys))
    case Bk.Term.App{+q, +f, +x} F.Part.all{}:
      names.prepend(f, F.Part.all{}, F.Term.names(x, F.Quan.part(q, F.Part.all{}), app(xs, ys)), F.Term.names(x, F.Quan.part(q, F.Part.all{}), xs), ys,
        names.join(x, F.Quan.part(q, F.Part.all{}), xs, ys),
        names.join(f, F.Part.all{}, F.Term.names(x, F.Quan.part(q, F.Part.all{}), xs), ys))
    case Bk.Term.Sig{_, +A, +B} F.Part.runs{}:
      names.prepend(A, F.Part.dead(F.Part.runs{}), F.Term.names(B, F.Part.dead(F.Part.runs{}), app(xs, ys)), F.Term.names(B, F.Part.dead(F.Part.runs{}), xs), ys,
        names.join(B, F.Part.dead(F.Part.runs{}), xs, ys),
        names.join(A, F.Part.dead(F.Part.runs{}), F.Term.names(B, F.Part.dead(F.Part.runs{}), xs), ys))
    case Bk.Term.Sig{_, +A, +B} F.Part.rest{}:
      names.prepend(A, F.Part.dead(F.Part.rest{}), F.Term.names(B, F.Part.dead(F.Part.rest{}), app(xs, ys)), F.Term.names(B, F.Part.dead(F.Part.rest{}), xs), ys,
        names.join(B, F.Part.dead(F.Part.rest{}), xs, ys),
        names.join(A, F.Part.dead(F.Part.rest{}), F.Term.names(B, F.Part.dead(F.Part.rest{}), xs), ys))
    case Bk.Term.Sig{_, +A, +B} F.Part.all{}:
      names.prepend(A, F.Part.dead(F.Part.all{}), F.Term.names(B, F.Part.dead(F.Part.all{}), app(xs, ys)), F.Term.names(B, F.Part.dead(F.Part.all{}), xs), ys,
        names.join(B, F.Part.dead(F.Part.all{}), xs, ys),
        names.join(A, F.Part.dead(F.Part.all{}), F.Term.names(B, F.Part.dead(F.Part.all{}), xs), ys))
    case Bk.Term.Tup{+q, +a, +b} F.Part.runs{}:
      names.prepend(a, F.Quan.part(q, F.Part.runs{}), F.Term.names(b, F.Part.runs{}, app(xs, ys)), F.Term.names(b, F.Part.runs{}, xs), ys,
        names.join(b, F.Part.runs{}, xs, ys),
        names.join(a, F.Quan.part(q, F.Part.runs{}), F.Term.names(b, F.Part.runs{}, xs), ys))
    case Bk.Term.Tup{+q, +a, +b} F.Part.rest{}:
      names.prepend(a, F.Quan.part(q, F.Part.rest{}), F.Term.names(b, F.Part.rest{}, app(xs, ys)), F.Term.names(b, F.Part.rest{}, xs), ys,
        names.join(b, F.Part.rest{}, xs, ys),
        names.join(a, F.Quan.part(q, F.Part.rest{}), F.Term.names(b, F.Part.rest{}, xs), ys))
    case Bk.Term.Tup{+q, +a, +b} F.Part.all{}:
      names.prepend(a, F.Quan.part(q, F.Part.all{}), F.Term.names(b, F.Part.all{}, app(xs, ys)), F.Term.names(b, F.Part.all{}, xs), ys,
        names.join(b, F.Part.all{}, xs, ys),
        names.join(a, F.Quan.part(q, F.Part.all{}), F.Term.names(b, F.Part.all{}, xs), ys))
    case Bk.Term.Prj{h} F.Part.runs{}:
      names.join(h, F.Part.runs{}, xs, ys)
    case Bk.Term.Prj{h} F.Part.rest{}:
      names.join(h, F.Part.rest{}, xs, ys)
    case Bk.Term.Prj{h} F.Part.all{}:
      names.join(h, F.Part.all{}, xs, ys)
    case Bk.Term.Mat{_, +h, +x} F.Part.runs{}:
      names.prepend(h, F.Part.runs{}, F.Term.names(x, F.Part.runs{}, app(xs, ys)), F.Term.names(x, F.Part.runs{}, xs), ys,
        names.join(x, F.Part.runs{}, xs, ys),
        names.join(h, F.Part.runs{}, F.Term.names(x, F.Part.runs{}, xs), ys))
    case Bk.Term.Mat{_, +h, +x} F.Part.rest{}:
      names.prepend(h, F.Part.rest{}, F.Term.names(x, F.Part.rest{}, app(xs, ys)), F.Term.names(x, F.Part.rest{}, xs), ys,
        names.join(x, F.Part.rest{}, xs, ys),
        names.join(h, F.Part.rest{}, F.Term.names(x, F.Part.rest{}, xs), ys))
    case Bk.Term.Mat{_, +h, +x} F.Part.all{}:
      names.prepend(h, F.Part.all{}, F.Term.names(x, F.Part.all{}, app(xs, ys)), F.Term.names(x, F.Part.all{}, xs), ys,
        names.join(x, F.Part.all{}, xs, ys),
        names.join(h, F.Part.all{}, F.Term.names(x, F.Part.all{}, xs), ys))
    case Bk.Term.Eql{+a, +b, +T} F.Part.runs{}:
      names.prepend(a, F.Part.dead(F.Part.runs{}), F.Term.names(b, F.Part.dead(F.Part.runs{}), F.Term.names(T, F.Part.dead(F.Part.runs{}), app(xs, ys))), F.Term.names(b, F.Part.dead(F.Part.runs{}), F.Term.names(T, F.Part.dead(F.Part.runs{}), xs)), ys,
        names.prepend(b, F.Part.dead(F.Part.runs{}), F.Term.names(T, F.Part.dead(F.Part.runs{}), app(xs, ys)), F.Term.names(T, F.Part.dead(F.Part.runs{}), xs), ys,
          names.join(T, F.Part.dead(F.Part.runs{}), xs, ys),
          names.join(b, F.Part.dead(F.Part.runs{}), F.Term.names(T, F.Part.dead(F.Part.runs{}), xs), ys)),
        names.join(a, F.Part.dead(F.Part.runs{}), F.Term.names(b, F.Part.dead(F.Part.runs{}), F.Term.names(T, F.Part.dead(F.Part.runs{}), xs)), ys))
    case Bk.Term.Eql{+a, +b, +T} F.Part.rest{}:
      names.prepend(a, F.Part.dead(F.Part.rest{}), F.Term.names(b, F.Part.dead(F.Part.rest{}), F.Term.names(T, F.Part.dead(F.Part.rest{}), app(xs, ys))), F.Term.names(b, F.Part.dead(F.Part.rest{}), F.Term.names(T, F.Part.dead(F.Part.rest{}), xs)), ys,
        names.prepend(b, F.Part.dead(F.Part.rest{}), F.Term.names(T, F.Part.dead(F.Part.rest{}), app(xs, ys)), F.Term.names(T, F.Part.dead(F.Part.rest{}), xs), ys,
          names.join(T, F.Part.dead(F.Part.rest{}), xs, ys),
          names.join(b, F.Part.dead(F.Part.rest{}), F.Term.names(T, F.Part.dead(F.Part.rest{}), xs), ys)),
        names.join(a, F.Part.dead(F.Part.rest{}), F.Term.names(b, F.Part.dead(F.Part.rest{}), F.Term.names(T, F.Part.dead(F.Part.rest{}), xs)), ys))
    case Bk.Term.Eql{+a, +b, +T} F.Part.all{}:
      names.prepend(a, F.Part.dead(F.Part.all{}), F.Term.names(b, F.Part.dead(F.Part.all{}), F.Term.names(T, F.Part.dead(F.Part.all{}), app(xs, ys))), F.Term.names(b, F.Part.dead(F.Part.all{}), F.Term.names(T, F.Part.dead(F.Part.all{}), xs)), ys,
        names.prepend(b, F.Part.dead(F.Part.all{}), F.Term.names(T, F.Part.dead(F.Part.all{}), app(xs, ys)), F.Term.names(T, F.Part.dead(F.Part.all{}), xs), ys,
          names.join(T, F.Part.dead(F.Part.all{}), xs, ys),
          names.join(b, F.Part.dead(F.Part.all{}), F.Term.names(T, F.Part.dead(F.Part.all{}), xs), ys)),
        names.join(a, F.Part.dead(F.Part.all{}), F.Term.names(b, F.Part.dead(F.Part.all{}), F.Term.names(T, F.Part.dead(F.Part.all{}), xs)), ys))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.runs{}:
      names.prepend(e, F.Part.runs{}, F.Term.names(P, F.Part.dead(F.Part.runs{}), F.Term.names(f, F.Part.runs{}, app(xs, ys))), F.Term.names(P, F.Part.dead(F.Part.runs{}), F.Term.names(f, F.Part.runs{}, xs)), ys,
        names.prepend(P, F.Part.dead(F.Part.runs{}), F.Term.names(f, F.Part.runs{}, app(xs, ys)), F.Term.names(f, F.Part.runs{}, xs), ys,
          names.join(f, F.Part.runs{}, xs, ys),
          names.join(P, F.Part.dead(F.Part.runs{}), F.Term.names(f, F.Part.runs{}, xs), ys)),
        names.join(e, F.Part.runs{}, F.Term.names(P, F.Part.dead(F.Part.runs{}), F.Term.names(f, F.Part.runs{}, xs)), ys))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.rest{}:
      names.prepend(e, F.Part.rest{}, F.Term.names(P, F.Part.dead(F.Part.rest{}), F.Term.names(f, F.Part.rest{}, app(xs, ys))), F.Term.names(P, F.Part.dead(F.Part.rest{}), F.Term.names(f, F.Part.rest{}, xs)), ys,
        names.prepend(P, F.Part.dead(F.Part.rest{}), F.Term.names(f, F.Part.rest{}, app(xs, ys)), F.Term.names(f, F.Part.rest{}, xs), ys,
          names.join(f, F.Part.rest{}, xs, ys),
          names.join(P, F.Part.dead(F.Part.rest{}), F.Term.names(f, F.Part.rest{}, xs), ys)),
        names.join(e, F.Part.rest{}, F.Term.names(P, F.Part.dead(F.Part.rest{}), F.Term.names(f, F.Part.rest{}, xs)), ys))
    case Bk.Term.Rwt{+e, +P, +f} F.Part.all{}:
      names.prepend(e, F.Part.all{}, F.Term.names(P, F.Part.dead(F.Part.all{}), F.Term.names(f, F.Part.all{}, app(xs, ys))), F.Term.names(P, F.Part.dead(F.Part.all{}), F.Term.names(f, F.Part.all{}, xs)), ys,
        names.prepend(P, F.Part.dead(F.Part.all{}), F.Term.names(f, F.Part.all{}, app(xs, ys)), F.Term.names(f, F.Part.all{}, xs), ys,
          names.join(f, F.Part.all{}, xs, ys),
          names.join(P, F.Part.dead(F.Part.all{}), F.Term.names(f, F.Part.all{}, xs), ys)),
        names.join(e, F.Part.all{}, F.Term.names(P, F.Part.dead(F.Part.all{}), F.Term.names(f, F.Part.all{}, xs)), ys))
    case Bk.Term.Var{_} F.Part.runs{}:
      {==}
    case Bk.Term.Var{_} F.Part.rest{}:
      {==}
    case Bk.Term.Var{_} F.Part.all{}:
      {==}
    case Bk.Term.Enu{_} F.Part.runs{}:
      {==}
    case Bk.Term.Enu{_} F.Part.rest{}:
      {==}
    case Bk.Term.Enu{_} F.Part.all{}:
      {==}
    case Bk.Term.Lab{_} F.Part.runs{}:
      {==}
    case Bk.Term.Lab{_} F.Part.rest{}:
      {==}
    case Bk.Term.Lab{_} F.Part.all{}:
      {==}
    case Bk.Term.Efq{} F.Part.runs{}:
      {==}
    case Bk.Term.Efq{} F.Part.rest{}:
      {==}
    case Bk.Term.Efq{} F.Part.all{}:
      {==}
    case Bk.Term.Rfl{} F.Part.runs{}:
      {==}
    case Bk.Term.Rfl{} F.Part.rest{}:
      {==}
    case Bk.Term.Rfl{} F.Part.all{}:
      {==}

def names.on(+t: Bk.Term, +m: F.Part, +ks: Names()) -> {F.Term.names(t, m, ks) == app(F.Term.names(t, m, Nil{}), ks) : Names()}:
  names.join(t, m, Nil{}, ks)

def names.sub(+t: Bk.Term, +m: F.Part, +ks: Names(), +N: Names(), h: {sub(F.Term.names(t, m, ks), N) == True{} : Bool}) ->
  {sub(app(F.Term.names(t, m, Nil{}), ks), N) == True{} : Bool}:
  %names.on(t, m, ks) : {sub(_, N) == True{} : Bool}
  h

# the names that were there are still there
def tail(+t: Bk.Term, +m: F.Part, +ks: Names(), +N: Names(), h: {sub(F.Term.names(t, m, ks), N) == True{} : Bool}) -> {sub(ks, N) == True{} : Bool}:
  +head = F.Term.names(t, m, Nil{})
  sub.trans(ks, app(head, ks), N, app.r(head, ks), names.sub(t, m, ks, N, h))

# they may be others
def swap(+t: Bk.Term, +m: F.Part, +ks: Names(), +js: Names(), +N: Names(), +h: {sub(F.Term.names(t, m, ks), N) == True{} : Bool}, +g: {sub(js, N) == True{} : Bool}) -> {sub(F.Term.names(t, m, js), N) == True{} : Bool}:
  +head = F.Term.names(t, m, Nil{})
  %Equal.sym(Names(), F.Term.names(t, m, js), app(head, js), names.on(t, m, js)) : {sub(_, N) == True{} : Bool}
  app.sub(head, js, N, sub.trans(head, app(head, ks), N, app.l(head, ks), names.sub(t, m, ks, N, h)), g)

# a part of a term that has all names has them at any quantity
def unquan(q: Bk.Quan, -t: Bk.Term, -ks: Names(), -N: Names(), h: {sub(F.Term.names(t, F.Quan.part(q, F.Part.all{}), ks), N) == True{} : Bool}) -> {sub(F.Term.names(t, F.Part.all{}, ks), N) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

# N has all names of t, when it has those that Term.names gives
def full(t: Bk.Term, +ks: Names(), +N: Names(), +h: {sub(F.Term.names(t, F.Part.all{}, ks), N) == True{} : Bool}) -> {known(t, N) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      Sk.and.l(has(N, k), sub(ks, N), h)
    case Bk.Term.Ann{+x, +T}:
      both(known(x, N), known(T, N), full(x, F.Term.names(T, F.Part.all{}, ks), N, h), full(T, ks, N, tail(x, F.Part.all{}, F.Term.names(T, F.Part.all{}, ks), N, h)))
    case Bk.Term.Let{+q, +v, +f}:
      both(known(v, N), known(f, N), full(v, F.Term.names(f, F.Part.all{}, ks), N, unquan(q, v, F.Term.names(f, F.Part.all{}, ks), N, h)), full(f, ks, N, tail(v, F.Quan.part(q, F.Part.all{}), F.Term.names(f, F.Part.all{}, ks), N, h)))
    case Bk.Term.Typ{+q}:
      full(q, ks, N, h)
    case Bk.Term.Min{+a, +b}:
      both(known(a, N), known(b, N), full(a, F.Term.names(b, F.Part.all{}, ks), N, h), full(b, ks, N, tail(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, ks), N, h)))
    case Bk.Term.All{+q, +A, +B}:
      both(known(A, N), known(B, N), full(A, F.Term.names(B, F.Part.all{}, ks), N, h), full(B, ks, N, tail(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks), N, h)))
    case Bk.Term.Lam{+q, +f}:
      full(f, ks, N, h)
    case Bk.Term.App{+q, +f, +x}:
      both(known(f, N), known(x, N), full(f, F.Term.names(x, F.Quan.part(q, F.Part.all{}), ks), N, h), full(x, ks, N, unquan(q, x, ks, N, tail(f, F.Part.all{}, F.Term.names(x, F.Quan.part(q, F.Part.all{}), ks), N, h))))
    case Bk.Term.Sig{+q, +A, +B}:
      both(known(A, N), known(B, N), full(A, F.Term.names(B, F.Part.all{}, ks), N, h), full(B, ks, N, tail(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, ks), N, h)))
    case Bk.Term.Tup{+q, +a, +b}:
      both(known(a, N), known(b, N), full(a, F.Term.names(b, F.Part.all{}, ks), N, unquan(q, a, F.Term.names(b, F.Part.all{}, ks), N, h)), full(b, ks, N, tail(a, F.Quan.part(q, F.Part.all{}), F.Term.names(b, F.Part.all{}, ks), N, h)))
    case Bk.Term.Prj{+h0}:
      full(h0, ks, N, h)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h0, +m0}:
      both(known(h0, N), known(m0, N), full(h0, F.Term.names(m0, F.Part.all{}, ks), N, h), full(m0, ks, N, tail(h0, F.Part.all{}, F.Term.names(m0, F.Part.all{}, ks), N, h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      both(known(a, N), Bool.and(known(b, N), known(T, N)), full(a, F.Term.names(b, F.Part.all{}, F.Term.names(T, F.Part.all{}, ks)), N, h), both(known(b, N), known(T, N), full(b, F.Term.names(T, F.Part.all{}, ks), N, tail(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(T, F.Part.all{}, ks)), N, h)), full(T, ks, N, tail(b, F.Part.all{}, F.Term.names(T, F.Part.all{}, ks), N, tail(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(T, F.Part.all{}, ks)), N, h)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      both(known(e, N), Bool.and(known(P, N), known(f, N)), full(e, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, ks)), N, h), both(known(P, N), known(f, N), full(P, F.Term.names(f, F.Part.all{}, ks), N, tail(e, F.Part.all{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, ks)), N, h)), full(f, ks, N, tail(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, ks), N, tail(e, F.Part.all{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.all{}, ks)), N, h)))))

# the same for a part at the quantity q, when the names that run and the others are there
def full.at(q: Bk.Quan, +t: Bk.Term, +ks: Names(), +js: Names(), +N: Names(), h: {sub(F.Term.names(t, F.Quan.part(q, F.Part.runs{}), ks), N) == True{} : Bool}, g: {sub(F.Term.names(t, F.Quan.part(q, F.Part.rest{}), js), N) == True{} : Bool},
  r: @x: {sub(F.Term.names(t, F.Part.runs{}, ks), N) == True{} : Bool} -> @y: {sub(F.Term.names(t, F.Part.rest{}, js), N) == True{} : Bool} -> {known(t, N) == True{} : Bool}) -> {known(t, N) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      full(t, js, N, g)
    case Bk.Quan.Q1{}:
      r(h, g)
    case Bk.Quan.Q2{}:
      r(h, g)

# N has all names of t, when it has those that run and the others
def halves(t: Bk.Term, +ks: Names(), +js: Names(), +N: Names(), +h: {sub(F.Term.names(t, F.Part.runs{}, ks), N) == True{} : Bool}, +g: {sub(F.Term.names(t, F.Part.rest{}, js), N) == True{} : Bool}) -> {known(t, N) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      Sk.and.l(has(N, k), sub(ks, N), h)
    case Bk.Term.Ann{+x, +T}:
      both(known(x, N), known(T, N), halves(x, F.Term.names(T, F.Part.none{}, ks), F.Term.names(T, F.Part.all{}, js), N, h, g), full(T, js, N, tail(x, F.Part.rest{}, F.Term.names(T, F.Part.all{}, js), N, g)))
    case Bk.Term.Let{+q, +v, +f}:
      both(known(v, N), known(f, N), full.at(q, v, F.Term.names(f, F.Part.runs{}, ks), F.Term.names(f, F.Part.rest{}, js), N, h, g, u => w => halves(v, F.Term.names(f, F.Part.runs{}, ks), F.Term.names(f, F.Part.rest{}, js), N, u, w)), halves(f, ks, js, N, tail(v, F.Quan.part(q, F.Part.runs{}), F.Term.names(f, F.Part.runs{}, ks), N, h), tail(v, F.Quan.part(q, F.Part.rest{}), F.Term.names(f, F.Part.rest{}, js), N, g)))
    case Bk.Term.Typ{+q}:
      full(q, js, N, g)
    case Bk.Term.Min{+a, +b}:
      both(known(a, N), known(b, N), halves(a, F.Term.names(b, F.Part.runs{}, ks), F.Term.names(b, F.Part.rest{}, js), N, h, g), halves(b, ks, js, N, tail(a, F.Part.runs{}, F.Term.names(b, F.Part.runs{}, ks), N, h), tail(a, F.Part.rest{}, F.Term.names(b, F.Part.rest{}, js), N, g)))
    case Bk.Term.All{+q, +A, +B}:
      both(known(A, N), known(B, N), full(A, F.Term.names(B, F.Part.all{}, js), N, g), full(B, js, N, tail(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, js), N, g)))
    case Bk.Term.Lam{+q, +f}:
      halves(f, ks, js, N, h, g)
    case Bk.Term.App{+q, +f, +x}:
      both(known(f, N), known(x, N), halves(f, F.Term.names(x, F.Quan.part(q, F.Part.runs{}), ks), F.Term.names(x, F.Quan.part(q, F.Part.rest{}), js), N, h, g), full.at(q, x, ks, js, N, tail(f, F.Part.runs{}, F.Term.names(x, F.Quan.part(q, F.Part.runs{}), ks), N, h), tail(f, F.Part.rest{}, F.Term.names(x, F.Quan.part(q, F.Part.rest{}), js), N, g), u => w => halves(x, ks, js, N, u, w)))
    case Bk.Term.Sig{+q, +A, +B}:
      both(known(A, N), known(B, N), full(A, F.Term.names(B, F.Part.all{}, js), N, g), full(B, js, N, tail(A, F.Part.all{}, F.Term.names(B, F.Part.all{}, js), N, g)))
    case Bk.Term.Tup{+q, +a, +b}:
      both(known(a, N), known(b, N), full.at(q, a, F.Term.names(b, F.Part.runs{}, ks), F.Term.names(b, F.Part.rest{}, js), N, h, g, u => w => halves(a, F.Term.names(b, F.Part.runs{}, ks), F.Term.names(b, F.Part.rest{}, js), N, u, w)), halves(b, ks, js, N, tail(a, F.Quan.part(q, F.Part.runs{}), F.Term.names(b, F.Part.runs{}, ks), N, h), tail(a, F.Quan.part(q, F.Part.rest{}), F.Term.names(b, F.Part.rest{}, js), N, g)))
    case Bk.Term.Prj{+h0}:
      halves(h0, ks, js, N, h, g)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h0, +m0}:
      both(known(h0, N), known(m0, N), halves(h0, F.Term.names(m0, F.Part.runs{}, ks), F.Term.names(m0, F.Part.rest{}, js), N, h, g), halves(m0, ks, js, N, tail(h0, F.Part.runs{}, F.Term.names(m0, F.Part.runs{}, ks), N, h), tail(h0, F.Part.rest{}, F.Term.names(m0, F.Part.rest{}, js), N, g)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      both(known(a, N), Bool.and(known(b, N), known(T, N)), full(a, F.Term.names(b, F.Part.all{}, F.Term.names(T, F.Part.all{}, js)), N, g), both(known(b, N), known(T, N), full(b, F.Term.names(T, F.Part.all{}, js), N, tail(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(T, F.Part.all{}, js)), N, g)), full(T, js, N, tail(b, F.Part.all{}, F.Term.names(T, F.Part.all{}, js), N, tail(a, F.Part.all{}, F.Term.names(b, F.Part.all{}, F.Term.names(T, F.Part.all{}, js)), N, g)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      both(known(e, N), Bool.and(known(P, N), known(f, N)), halves(e, F.Term.names(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, ks)), F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, js)), N, h, g), both(known(P, N), known(f, N), full(P, F.Term.names(f, F.Part.rest{}, js), N, tail(e, F.Part.rest{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, js)), N, g)), halves(f, ks, js, N, tail(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, ks), N, tail(e, F.Part.runs{}, F.Term.names(P, F.Part.none{}, F.Term.names(f, F.Part.runs{}, ks)), N, h)), tail(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, js), N, tail(e, F.Part.rest{}, F.Term.names(P, F.Part.all{}, F.Term.names(f, F.Part.rest{}, js)), N, g)))))
