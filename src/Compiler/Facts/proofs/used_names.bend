# Facts: names
# ============
#
# The names of a term, and lists that have them.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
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
  match A:
    case Nil{}:
      B
    case Con{k, rest}:
      Con{k, app(rest, B)}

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

def qpart(q: Bk.Quan, m: F.Part) -> F.Part:
  match m:
    case F.Part.none{}:
      F.Part.none{}
    case _:
      F.Quan.part(q, m)

def ref_add(m: F.Part, k: List<&2, Word(8n)>, ks: Names()) -> Names():
  match m:
    case F.Part.none{}:
      ks
    case F.Part.rest{}:
      ks
    case _:
      Con{k, ks}

# term-first F.Term.names, matching Vt.term.acc_step definitionally for all modes
def tnames(t: Bk.Term, +m: F.Part, ks: Names()) -> Names():
  match t:
    case Bk.Term.Ref{k}:
      ref_add(m, k, ks)
    case Bk.Term.Ann{x, T}:
      tnames(x, m, tnames(T, F.Part.dead(m), ks))
    case Bk.Term.Let{q, v, f}:
      tnames(v, qpart(q, m), tnames(f, m, ks))
    case Bk.Term.Typ{q}:
      tnames(q, F.Part.dead(m), ks)
    case Bk.Term.Min{a, b}:
      tnames(a, m, tnames(b, m, ks))
    case Bk.Term.All{_, A, B}:
      tnames(A, F.Part.dead(m), tnames(B, F.Part.dead(m), ks))
    case Bk.Term.Lam{_, f}:
      tnames(f, m, ks)
    case Bk.Term.App{q, f, x}:
      tnames(f, m, tnames(x, qpart(q, m), ks))
    case Bk.Term.Sig{_, A, B}:
      tnames(A, F.Part.dead(m), tnames(B, F.Part.dead(m), ks))
    case Bk.Term.Tup{q, a, b}:
      tnames(a, qpart(q, m), tnames(b, m, ks))
    case Bk.Term.Prj{h}:
      tnames(h, m, ks)
    case Bk.Term.Mat{_, h, x}:
      tnames(h, m, tnames(x, m, ks))
    case Bk.Term.Eql{a, b, T}:
      tnames(a, F.Part.dead(m), tnames(b, F.Part.dead(m), tnames(T, F.Part.dead(m), ks)))
    case Bk.Term.Rwt{e, P, f}:
      tnames(e, m, tnames(P, F.Part.dead(m), tnames(f, m, ks)))
    case _:
      ks

def names.none(t: Bk.Term, ks: Names()) -> {F.Term.names(t, F.Part.none{}, ks) == ks : Names()}:
  Vt.term.at.f(0n, Names(), t, u => F.Term.names(u, F.Part.none{}, ks), _ => ks, _ => r => {r == ks : Names()}, _ => {==}, {==}, _ => {==})

def fnames.step(m: F.Part, +ks: Names()) -> Bk.Term -> Names():
  Vt.term.acc_step(~Unit, ~F.Part, ~Names(), ~F.Part.dead, ~qpart, ~(_ => _ => q => q), ~(_ => _ => _ => q => q), ~(_ => e => k => q => ref_add(e, k, q)), ~(_ => e => u => q => F.Term.names(u, e, q)), Unit{}, m, ks)

def names.unfold(m: F.Part, +t: Bk.Term, +ks: Names(), e0: {ks == fnames.step(F.Part.none{}, ks)(t) : Names()}) -> {F.Term.names(t, m, ks) == fnames.step(m, ks)(t) : Names()}:
  match m:
    case F.Part.none{}:
      Equal.trans(Names(), F.Term.names(t, F.Part.none{}, ks), ks, fnames.step(F.Part.none{}, ks)(t), names.none(t, ks), e0)
    case F.Part.runs{}:
      Vt.term.at.f(0n, Names(), t, u => F.Term.names(u, F.Part.runs{}, ks), fnames.step(F.Part.runs{}, ks), u => r => {r == fnames.step(F.Part.runs{}, ks)(u) : Names()}, _ => {==}, {==}, _ => {==})
    case F.Part.rest{}:
      Vt.term.at.f(0n, Names(), t, u => F.Term.names(u, F.Part.rest{}, ks), fnames.step(F.Part.rest{}, ks), u => r => {r == fnames.step(F.Part.rest{}, ks)(u) : Names()}, _ => {==}, {==}, _ => {==})
    case F.Part.all{}:
      Vt.term.at.f(0n, Names(), t, u => F.Term.names(u, F.Part.all{}, ks), fnames.step(F.Part.all{}, ks), u => r => {r == fnames.step(F.Part.all{}, ks)(u) : Names()}, _ => {==}, {==}, _ => {==})

def none2(+a: Bk.Term, +b: Bk.Term, +ks: Names()) -> {ks == F.Term.names(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, ks)) : Names()}:
  Equal.sym(Names(), F.Term.names(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, ks)), ks,
    Equal.trans(Names(), F.Term.names(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, ks)), F.Term.names(b, F.Part.none{}, ks), ks,
      names.none(a, F.Term.names(b, F.Part.none{}, ks)), names.none(b, ks)))

def none3(+a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +ks: Names()) -> {ks == F.Term.names(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, F.Term.names(c, F.Part.none{}, ks))) : Names()}:
  Equal.sym(Names(), F.Term.names(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, F.Term.names(c, F.Part.none{}, ks))), ks,
    Equal.trans(Names(), F.Term.names(a, F.Part.none{}, F.Term.names(b, F.Part.none{}, F.Term.names(c, F.Part.none{}, ks))), F.Term.names(b, F.Part.none{}, F.Term.names(c, F.Part.none{}, ks)), ks,
      names.none(a, F.Term.names(b, F.Part.none{}, F.Term.names(c, F.Part.none{}, ks))), Equal.sym(Names(), ks, F.Term.names(b, F.Part.none{}, F.Term.names(c, F.Part.none{}, ks)), none2(b, c, ks))))

def eq.bin(+a: Bk.Term, +ma: F.Part, +b: Bk.Term, +mb: F.Part, +ks: Names(),
  h1: {F.Term.names(b, mb, ks) == tnames(b, mb, ks) : Names()}, h2: {F.Term.names(a, ma, tnames(b, mb, ks)) == tnames(a, ma, tnames(b, mb, ks)) : Names()}) ->
  {F.Term.names(a, ma, F.Term.names(b, mb, ks)) == tnames(a, ma, tnames(b, mb, ks)) : Names()}:
  Equal.trans(Names(), F.Term.names(a, ma, F.Term.names(b, mb, ks)), F.Term.names(a, ma, tnames(b, mb, ks)), tnames(a, ma, tnames(b, mb, ks)),
    Equal.cong(Names(), Names(), r => F.Term.names(a, ma, r), F.Term.names(b, mb, ks), tnames(b, mb, ks), h1), h2)

def eq.tri(+a: Bk.Term, +ma: F.Part, +b: Bk.Term, +mb: F.Part, +c: Bk.Term, +mc: F.Part, +ks: Names(),
  h1: {F.Term.names(c, mc, ks) == tnames(c, mc, ks) : Names()}, h2: {F.Term.names(b, mb, tnames(c, mc, ks)) == tnames(b, mb, tnames(c, mc, ks)) : Names()},
  h3: {F.Term.names(a, ma, tnames(b, mb, tnames(c, mc, ks))) == tnames(a, ma, tnames(b, mb, tnames(c, mc, ks))) : Names()}) ->
  {F.Term.names(a, ma, F.Term.names(b, mb, F.Term.names(c, mc, ks))) == tnames(a, ma, tnames(b, mb, tnames(c, mc, ks))) : Names()}:
  Equal.trans(Names(), F.Term.names(a, ma, F.Term.names(b, mb, F.Term.names(c, mc, ks))), F.Term.names(a, ma, tnames(b, mb, tnames(c, mc, ks))), tnames(a, ma, tnames(b, mb, tnames(c, mc, ks))),
    Equal.cong(Names(), Names(), r => F.Term.names(a, ma, r), F.Term.names(b, mb, F.Term.names(c, mc, ks)), tnames(b, mb, tnames(c, mc, ks)), eq.bin(b, mb, c, mc, ks, h1, h2)), h3)

def names.eq.go(t: Bk.Term, +m: F.Part, +ks: Names()) -> {F.Term.names(t, m, ks) == tnames(t, m, ks) : Names()}:
  match t:
    case Bk.Term.Ref{+k}:
      names.unfold(m, Bk.Term.Ref{k}, ks, {==})
    case Bk.Term.Ann{+x, +T}:
      Equal.trans(Names(), F.Term.names(Bk.Term.Ann{x, T}, m, ks), fnames.step(m, ks)(Bk.Term.Ann{x, T}), tnames(Bk.Term.Ann{x, T}, m, ks),
        names.unfold(m, Bk.Term.Ann{x, T}, ks, none2(x, T, ks)),
        eq.bin(x, m, T, F.Part.dead(m), ks, names.eq.go(T, F.Part.dead(m), ks), names.eq.go(x, m, tnames(T, F.Part.dead(m), ks))))
    case Bk.Term.Let{+q, +v, +f}:
      Equal.trans(Names(), F.Term.names(Bk.Term.Let{q, v, f}, m, ks), fnames.step(m, ks)(Bk.Term.Let{q, v, f}), tnames(Bk.Term.Let{q, v, f}, m, ks),
        names.unfold(m, Bk.Term.Let{q, v, f}, ks, none2(v, f, ks)),
        eq.bin(v, qpart(q, m), f, m, ks, names.eq.go(f, m, ks), names.eq.go(v, qpart(q, m), tnames(f, m, ks))))
    case Bk.Term.Typ{+q}:
      Equal.trans(Names(), F.Term.names(Bk.Term.Typ{q}, m, ks), fnames.step(m, ks)(Bk.Term.Typ{q}), tnames(Bk.Term.Typ{q}, m, ks),
        names.unfold(m, Bk.Term.Typ{q}, ks, Equal.sym(Names(), F.Term.names(q, F.Part.none{}, ks), ks, names.none(q, ks))),
        names.eq.go(q, F.Part.dead(m), ks))
    case Bk.Term.Min{+a, +b}:
      Equal.trans(Names(), F.Term.names(Bk.Term.Min{a, b}, m, ks), fnames.step(m, ks)(Bk.Term.Min{a, b}), tnames(Bk.Term.Min{a, b}, m, ks),
        names.unfold(m, Bk.Term.Min{a, b}, ks, none2(a, b, ks)),
        eq.bin(a, m, b, m, ks, names.eq.go(b, m, ks), names.eq.go(a, m, tnames(b, m, ks))))
    case Bk.Term.All{+q, +A, +B}:
      Equal.trans(Names(), F.Term.names(Bk.Term.All{q, A, B}, m, ks), fnames.step(m, ks)(Bk.Term.All{q, A, B}), tnames(Bk.Term.All{q, A, B}, m, ks),
        names.unfold(m, Bk.Term.All{q, A, B}, ks, none2(A, B, ks)),
        eq.bin(A, F.Part.dead(m), B, F.Part.dead(m), ks, names.eq.go(B, F.Part.dead(m), ks), names.eq.go(A, F.Part.dead(m), tnames(B, F.Part.dead(m), ks))))
    case Bk.Term.Lam{+q, +f}:
      Equal.trans(Names(), F.Term.names(Bk.Term.Lam{q, f}, m, ks), fnames.step(m, ks)(Bk.Term.Lam{q, f}), tnames(Bk.Term.Lam{q, f}, m, ks),
        names.unfold(m, Bk.Term.Lam{q, f}, ks, Equal.sym(Names(), F.Term.names(f, F.Part.none{}, ks), ks, names.none(f, ks))),
        names.eq.go(f, m, ks))
    case Bk.Term.App{+q, +f, +x}:
      Equal.trans(Names(), F.Term.names(Bk.Term.App{q, f, x}, m, ks), fnames.step(m, ks)(Bk.Term.App{q, f, x}), tnames(Bk.Term.App{q, f, x}, m, ks),
        names.unfold(m, Bk.Term.App{q, f, x}, ks, none2(f, x, ks)),
        eq.bin(f, m, x, qpart(q, m), ks, names.eq.go(x, qpart(q, m), ks), names.eq.go(f, m, tnames(x, qpart(q, m), ks))))
    case Bk.Term.Sig{+q, +A, +B}:
      Equal.trans(Names(), F.Term.names(Bk.Term.Sig{q, A, B}, m, ks), fnames.step(m, ks)(Bk.Term.Sig{q, A, B}), tnames(Bk.Term.Sig{q, A, B}, m, ks),
        names.unfold(m, Bk.Term.Sig{q, A, B}, ks, none2(A, B, ks)),
        eq.bin(A, F.Part.dead(m), B, F.Part.dead(m), ks, names.eq.go(B, F.Part.dead(m), ks), names.eq.go(A, F.Part.dead(m), tnames(B, F.Part.dead(m), ks))))
    case Bk.Term.Tup{+q, +a, +b}:
      Equal.trans(Names(), F.Term.names(Bk.Term.Tup{q, a, b}, m, ks), fnames.step(m, ks)(Bk.Term.Tup{q, a, b}), tnames(Bk.Term.Tup{q, a, b}, m, ks),
        names.unfold(m, Bk.Term.Tup{q, a, b}, ks, none2(a, b, ks)),
        eq.bin(a, qpart(q, m), b, m, ks, names.eq.go(b, m, ks), names.eq.go(a, qpart(q, m), tnames(b, m, ks))))
    case Bk.Term.Prj{+h}:
      Equal.trans(Names(), F.Term.names(Bk.Term.Prj{h}, m, ks), fnames.step(m, ks)(Bk.Term.Prj{h}), tnames(Bk.Term.Prj{h}, m, ks),
        names.unfold(m, Bk.Term.Prj{h}, ks, Equal.sym(Names(), F.Term.names(h, F.Part.none{}, ks), ks, names.none(h, ks))),
        names.eq.go(h, m, ks))
    case Bk.Term.Mat{+k, +h, +x}:
      Equal.trans(Names(), F.Term.names(Bk.Term.Mat{k, h, x}, m, ks), fnames.step(m, ks)(Bk.Term.Mat{k, h, x}), tnames(Bk.Term.Mat{k, h, x}, m, ks),
        names.unfold(m, Bk.Term.Mat{k, h, x}, ks, none2(h, x, ks)),
        eq.bin(h, m, x, m, ks, names.eq.go(x, m, ks), names.eq.go(h, m, tnames(x, m, ks))))
    case Bk.Term.Eql{+a, +b, +T}:
      +m2 = F.Part.dead(m)
      Equal.trans(Names(), F.Term.names(Bk.Term.Eql{a, b, T}, m, ks), fnames.step(m, ks)(Bk.Term.Eql{a, b, T}), tnames(Bk.Term.Eql{a, b, T}, m, ks),
        names.unfold(m, Bk.Term.Eql{a, b, T}, ks, none3(a, b, T, ks)),
        eq.tri(a, m2, b, m2, T, m2, ks, names.eq.go(T, m2, ks), names.eq.go(b, m2, tnames(T, m2, ks)), names.eq.go(a, m2, tnames(b, m2, tnames(T, m2, ks)))))
    case Bk.Term.Rwt{+e, +P, +f}:
      +m2 = F.Part.dead(m)
      Equal.trans(Names(), F.Term.names(Bk.Term.Rwt{e, P, f}, m, ks), fnames.step(m, ks)(Bk.Term.Rwt{e, P, f}), tnames(Bk.Term.Rwt{e, P, f}, m, ks),
        names.unfold(m, Bk.Term.Rwt{e, P, f}, ks, none3(e, P, f, ks)),
        eq.tri(e, m, P, m2, f, m, ks, names.eq.go(f, m, ks), names.eq.go(P, m2, tnames(f, m, ks)), names.eq.go(e, m, tnames(P, m2, tnames(f, m, ks)))))
    case Bk.Term.Var{+v}:
      names.unfold(m, Bk.Term.Var{v}, ks, {==})
    case Bk.Term.Enu{+k}:
      names.unfold(m, Bk.Term.Enu{k}, ks, {==})
    case Bk.Term.Lab{+k}:
      names.unfold(m, Bk.Term.Lab{k}, ks, {==})
    case Bk.Term.Efq{}:
      names.unfold(m, Bk.Term.Efq{}, ks, {==})
    case Bk.Term.Rfl{}:
      names.unfold(m, Bk.Term.Rfl{}, ks, {==})

def tail.ref(+N: Names(), e: F.Part, +k: List<&2, Word(8n)>, +a: Names(), h: {sub(ref_add(e, k, a), N) == True{} : Bool}) -> {sub(a, N) == True{} : Bool}:
  match e:
    case F.Part.none{}:
      h
    case F.Part.rest{}:
      h
    case F.Part.runs{}:
      Sk.and.r(has(N, k), sub(a, N), h)
    case F.Part.all{}:
      Sk.and.r(has(N, k), sub(a, N), h)

def ttail(t: Bk.Term, +m: F.Part, +ks: Names(), +N: Names(), h: {sub(tnames(t, m, ks), N) == True{} : Bool}) -> {sub(ks, N) == True{} : Bool}:
  Vt.term.acc_ind(~Names(), ~F.Part, ~Names(), ~F.Part.dead, ~qpart,
    ~(_ => _ => q => q), ~(_ => _ => _ => q => q), ~(_ => e => k => q => ref_add(e, k, q)), ~(_ => e => u => q => tnames(u, e, q)),
    ~(n0 => a => ra => ({sub(ra, n0) == True{} : Bool} -> {sub(a, n0) == True{} : Bool})),
    ~(_ => _ => _ => {==}), ~(_ => _ => _ => h0 => h0), ~(_ => _ => _ => _ => h0 => h0),
    ~(+n0 => +e => +k => +a => h0 => tail.ref(n0, e, k, a, h0)),
    ~(_ => _ => _ => _ => f => g => h0 => f(g(h0))),
    t, N, m, ks)(h)

def swap.ref(+N: Names(), e: F.Part, +k: List<&2, Word(8n)>, +a: Names(), +b: Names(), +h: {sub(ref_add(e, k, a), N) == True{} : Bool}, +g: {sub(b, N) == True{} : Bool}) -> {sub(ref_add(e, k, b), N) == True{} : Bool}:
  match e:
    case F.Part.none{}:
      g
    case F.Part.rest{}:
      g
    case F.Part.runs{}:
      both(has(N, k), sub(b, N), Sk.and.l(has(N, k), sub(a, N), h), g)
    case F.Part.all{}:
      both(has(N, k), sub(b, N), Sk.and.l(has(N, k), sub(a, N), h), g)

# the names that were there are still there
def tail(+t: Bk.Term, +m: F.Part, +ks: Names(), +N: Names(), h: {sub(F.Term.names(t, m, ks), N) == True{} : Bool}) -> {sub(ks, N) == True{} : Bool}:
  ttail(t, m, ks, N, (%names.eq.go(t, m, ks) : {sub(_, N) == True{} : Bool}; h : {sub(tnames(t, m, ks), N) == True{} : Bool}))

def tswap(+t: Bk.Term, +m: F.Part, +ks: Names(), +js: Names(), +N: Names(), +h: {sub(tnames(t, m, ks), N) == True{} : Bool}, +g: {sub(js, N) == True{} : Bool}) -> {sub(tnames(t, m, js), N) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      swap.ref(N, m, k, ks, js, h, g)
    case Bk.Term.Ann{+x, +T}:
      tswap(x, m, tnames(T, F.Part.dead(m), ks), tnames(T, F.Part.dead(m), js), N, h, tswap(T, F.Part.dead(m), ks, js, N, ttail(x, m, tnames(T, F.Part.dead(m), ks), N, h), g))
    case Bk.Term.Let{+q, +v, +f}:
      tswap(v, qpart(q, m), tnames(f, m, ks), tnames(f, m, js), N, h, tswap(f, m, ks, js, N, ttail(v, qpart(q, m), tnames(f, m, ks), N, h), g))
    case Bk.Term.Typ{+q}:
      tswap(q, F.Part.dead(m), ks, js, N, h, g)
    case Bk.Term.Min{+a, +b}:
      tswap(a, m, tnames(b, m, ks), tnames(b, m, js), N, h, tswap(b, m, ks, js, N, ttail(a, m, tnames(b, m, ks), N, h), g))
    case Bk.Term.All{_, +A, +B}:
      tswap(A, F.Part.dead(m), tnames(B, F.Part.dead(m), ks), tnames(B, F.Part.dead(m), js), N, h, tswap(B, F.Part.dead(m), ks, js, N, ttail(A, F.Part.dead(m), tnames(B, F.Part.dead(m), ks), N, h), g))
    case Bk.Term.Lam{_, +f}:
      tswap(f, m, ks, js, N, h, g)
    case Bk.Term.App{+q, +f, +x}:
      tswap(f, m, tnames(x, qpart(q, m), ks), tnames(x, qpart(q, m), js), N, h, tswap(x, qpart(q, m), ks, js, N, ttail(f, m, tnames(x, qpart(q, m), ks), N, h), g))
    case Bk.Term.Sig{_, +A, +B}:
      tswap(A, F.Part.dead(m), tnames(B, F.Part.dead(m), ks), tnames(B, F.Part.dead(m), js), N, h, tswap(B, F.Part.dead(m), ks, js, N, ttail(A, F.Part.dead(m), tnames(B, F.Part.dead(m), ks), N, h), g))
    case Bk.Term.Tup{+q, +a, +b}:
      tswap(a, qpart(q, m), tnames(b, m, ks), tnames(b, m, js), N, h, tswap(b, m, ks, js, N, ttail(a, qpart(q, m), tnames(b, m, ks), N, h), g))
    case Bk.Term.Prj{+h0}:
      tswap(h0, m, ks, js, N, h, g)
    case Bk.Term.Mat{_, +h0, +x}:
      tswap(h0, m, tnames(x, m, ks), tnames(x, m, js), N, h, tswap(x, m, ks, js, N, ttail(h0, m, tnames(x, m, ks), N, h), g))
    case Bk.Term.Eql{+a, +b, +T}:
      +m2 = F.Part.dead(m)
      +h1 = ttail(a, m2, tnames(b, m2, tnames(T, m2, ks)), N, h)
      +h2 = ttail(b, m2, tnames(T, m2, ks), N, h1)
      tswap(a, m2, tnames(b, m2, tnames(T, m2, ks)), tnames(b, m2, tnames(T, m2, js)), N, h, tswap(b, m2, tnames(T, m2, ks), tnames(T, m2, js), N, h1, tswap(T, m2, ks, js, N, h2, g)))
    case Bk.Term.Rwt{+e, +P, +f}:
      +m2 = F.Part.dead(m)
      +h1 = ttail(e, m, tnames(P, m2, tnames(f, m, ks)), N, h)
      +h2 = ttail(P, m2, tnames(f, m, ks), N, h1)
      tswap(e, m, tnames(P, m2, tnames(f, m, ks)), tnames(P, m2, tnames(f, m, js)), N, h, tswap(P, m2, tnames(f, m, ks), tnames(f, m, js), N, h1, tswap(f, m, ks, js, N, h2, g)))
    case Bk.Term.Var{_}:
      g
    case Bk.Term.Enu{_}:
      g
    case Bk.Term.Lab{_}:
      g
    case Bk.Term.Efq{}:
      g
    case Bk.Term.Rfl{}:
      g

# they may be others
def swap(+t: Bk.Term, +m: F.Part, +ks: Names(), +js: Names(), +N: Names(), +h: {sub(F.Term.names(t, m, ks), N) == True{} : Bool}, +g: {sub(js, N) == True{} : Bool}) -> {sub(F.Term.names(t, m, js), N) == True{} : Bool}:
  %Equal.sym(Names(), F.Term.names(t, m, js), tnames(t, m, js), names.eq.go(t, m, js)) : {sub(_, N) == True{} : Bool}
  tswap(t, m, ks, js, N, (%names.eq.go(t, m, ks) : {sub(_, N) == True{} : Bool}; h : {sub(tnames(t, m, ks), N) == True{} : Bool}), g)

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
