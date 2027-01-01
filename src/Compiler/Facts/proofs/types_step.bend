# Facts: a step of a type may hold an array only where the type before it may
# ===========================================================================
#
# Where the table says of each def of the book no less than its body (Defs.sound), what is known of a term after a step
# (MP.Step, Th.Par as Data) is within what is known of it before: so of a type after any run of steps.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/leaf.bend as Lf
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as F
import ./types_order.bend as O
import ./types_mono.bend as M
import ./types_subst.bend as S

# The table
# ---------

# what the table has for a def, b, says no less than the def's fam a; a table that has nothing for it says nothing
def Fam.ok(a: Maybe<&2, F.Fam>, b: Maybe<&2, F.Fam>) -> Bool:
  match b:
    case None{}:
      True{}
    case Some{f}:
      F.Fam.le(a, Some{f})

# the table says of each def of ds no less than its body
def Defs.sound(ds: List<&2, Bk.Def>, +tab: Nm.Trie<F.Fam>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+d, rest}:
      Bool.and(Fam.ok(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, F.Def.name(d), tab)), Defs.sound(rest, tab))

def Mb.is(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def Mb.or(m: Maybe<Bk.Def>, d: Bk.Def) -> Bk.Def:
  match m:
    case Some{x}:
      x
    case None{}:
      d

# the body of a def that the book has
def Mb.body(m: Maybe<Bk.Def>) -> Bk.Term:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      v
    case None{}:
      Bk.Term.Efq{}

def sound.at(b: Bool, +n: List<&2, Word(8n)>, +T0: Bk.Term, +v: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -d: Bk.Def, +tab: Nm.Trie<F.Fam>, +eb: {Sd.Name.is_eq(n, k) == b : Bool},
  +hs: {Defs.sound(Con{Bk.Def{n, T0, v, o}, rest}, tab) == True{} : Bool}, eg: {Ev.Book.get.if(b, Bk.Def{n, T0, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>},
  rec: {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>} -> {Defs.sound(rest, tab) == True{} : Bool} -> {Fam.ok(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, k, tab)) == True{} : Bool}) ->
  {Fam.ok(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, k, tab)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.cong(Maybe<Bk.Def>, Bk.Def, m => Mb.or(m, Bk.Def{n, T0, v, o}), Some{Bk.Def{n, T0, v, o}}, Some{d}, eg) : {Fam.ok(F.Def.fam(_, tab), Nm.Trie.get(F.Fam, k, tab)) == True{} : Bool}
      %Np.name.eq(n, k, eb) : {Fam.ok(F.Def.fam(Bk.Def{n, T0, v, o}, tab), Nm.Trie.get(F.Fam, _, tab)) == True{} : Bool}
      K.and.l(Fam.ok(F.Def.fam(Bk.Def{n, T0, v, o}, tab), Nm.Trie.get(F.Fam, n, tab)), Defs.sound(rest, tab), hs)
    case False{}:
      rec(eg, K.and.r(Fam.ok(F.Def.fam(Bk.Def{n, T0, v, o}, tab), Nm.Trie.get(F.Fam, n, tab)), Defs.sound(rest, tab), hs))

# the first def of a name in the book is within the table
def sound.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -d: Bk.Def, +tab: Nm.Trie<F.Fam>, +hs: {Defs.sound(ds, tab) == True{} : Bool}, eg: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) ->
  {Fam.ok(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, k, tab)) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.ff({Fam.ok(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, k, tab)) == True{} : Bool}, Equal.cong(Maybe<Bk.Def>, Bool, Mb.is, None{}, Some{d}, eg))
    case Con{Bk.Def{+n, +T0, +v, +o}, +rest}:
      sound.at(Sd.Name.is_eq(n, k), n, T0, v, o, rest, k, d, tab, {==}, hs, eg, e => h => sound.get(rest, k, d, tab, h, e))

def bools.eq(a: List<&2, Bool>, b: List<&2, Bool>, h: {F.Bools.is_eq(a, b) == True{} : Bool}) -> {a == b : List<&2, Bool>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{True{}, +x} Con{True{}, +y}:
      %bools.eq(x, y, h) : {Con{True{}, x} == Con{True{}, _} : List<&2, Bool>}
      {==}
    case Con{False{}, +x} Con{False{}, +y}:
      %bools.eq(x, y, h) : {Con{False{}, x} == Con{False{}, _} : List<&2, Bool>}
      {==}
    case Nil{} Con{+y, +ys}:
      K.ff({Nil{} == Con{y, ys} : List<&2, Bool>}, h)
    case Con{+x, +xs} Nil{}:
      K.ff({Con{x, xs} == Nil{} : List<&2, Bool>}, h)
    case Con{True{}, +x} Con{False{}, +y}:
      K.ff({Con{True{}, x} == Con{False{}, y} : List<&2, Bool>}, h)
    case Con{False{}, +x} Con{True{}, +y}:
      K.ff({Con{False{}, x} == Con{True{}, y} : List<&2, Bool>}, h)

# Trees
# -----

# what is known of the arguments ys where the tree answers for its type arguments
def Sym(ys: List<&2, F.Arg>, ts: List<&2, Bool>) -> List<&2, F.Arg>:
  match ys ts:
    case Nil{} _:
      Nil{}
    case Con{a, r} Con{True{}, rt}:
      Con{F.Arg.any{F.Arg.hold(a)}, Sym(r, rt)}
    case Con{_, r} Con{False{}, rt}:
      Con{F.Arg.top(), Sym(r, rt)}
    case Con{_, r} Nil{}:
      Con{F.Arg.top(), Sym(r, Nil{})}

def sym.le(ys: List<&2, F.Arg>, ts: List<&2, Bool>, xs: List<&2, F.Arg>, +hx: {O.Args.le(xs, ys) == True{} : Bool}) -> {O.Args.le(xs, Sym(ys, ts)) == True{} : Bool}:
  match ys ts xs:
    case Nil{} _ Nil{}:
      {==}
    case Con{+a, +r} Con{True{}, +rt} Con{+x, +xr}:
      O.args.con(x, F.Arg.any{F.Arg.hold(a)}, xr, Sym(r, rt), O.le.any(x, F.Arg.hold(a), O.le.hold(x, a, K.and.l(O.Arg.le(x, a), O.Args.le(xr, r), hx))), sym.le(r, rt, xr, K.and.r(O.Arg.le(x, a), O.Args.le(xr, r), hx)))
    case Con{+a, +r} Con{False{}, +rt} Con{+x, +xr}:
      O.args.con(x, F.Arg.top(), xr, Sym(r, rt), O.le.top(x), sym.le(r, rt, xr, K.and.r(O.Arg.le(x, a), O.Args.le(xr, r), hx)))
    case Con{+a, +r} Nil{} Con{+x, +xr}:
      O.args.con(x, F.Arg.top(), xr, Sym(r, Nil{}), O.le.top(x), sym.le(r, Nil{}, xr, K.and.r(O.Arg.le(x, a), O.Args.le(xr, r), hx)))
    case Nil{} +ts0 Con{+x, +xr}:
      K.ff({O.Args.le(Con{x, xr}, Sym(Nil{}, ts0)) == True{} : Bool}, hx)
    case Con{+a, +r} +ts0 Nil{}:
      K.ff({O.Args.le(Nil{}, Sym(Con{a, r}, ts0)) == True{} : Bool}, hx)

def tree.of.at(b: Bool, +u: Bk.Term, +pre: List<&2, F.Arg>, +S0: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +l0: Bool, +l1: Bool, +h0: {O.Hold.le(F.Arg.hold(F.Arg.of(u, F.Args.back(Con{F.Arg.any{False{}}, pre}, S0), Nil{}, tab)), l0) == True{} : Bool}, +h1: {O.Hold.le(F.Arg.hold(F.Arg.of(u, F.Args.back(Con{F.Arg.any{True{}}, pre}, S0), Nil{}, tab)), l1) == True{} : Bool}) ->
  {O.Hold.le(F.Arg.hold(F.Arg.of(u, F.Args.back(Con{F.Arg.any{b}, pre}, S0), Nil{}, tab)), Bool.or(l0, Bool.and(b, l1))) == True{} : Bool}:
  match b:
    case False{}:
      O.hle.trans(F.Arg.hold(F.Arg.of(u, F.Args.back(Con{F.Arg.any{False{}}, pre}, S0), Nil{}, tab)), l0, Bool.or(l0, False{}), h0, O.hle.or_l(l0, False{}))
    case True{}:
      O.hle.trans(F.Arg.hold(F.Arg.of(u, F.Args.back(Con{F.Arg.any{True{}}, pre}, S0), Nil{}, tab)), l1, Bool.or(l0, l1), h1, O.hle.or_r(l0, l1))

def tree.of(ts: List<&2, Bool>, +u: Bk.Term, +pre: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>) ->
  {O.Hold.le(F.Arg.hold(F.Arg.of(u, F.Args.back(pre, Sym(ys, ts)), Nil{}, tab)), F.Tree.look(ts, F.Tree.of(ts, u, pre, tab), ys)) == True{} : Bool}:
  match ts ys:
    case Nil{} Nil{}:
      O.hle.refl(F.Arg.hold(F.Arg.of(u, F.Args.back(pre, Nil{}), Nil{}, tab)))
    case Nil{} Con{+a, +r}:
      O.hle.top(F.Arg.hold(F.Arg.of(u, F.Args.back(pre, Sym(Con{a, r}, Nil{})), Nil{}, tab)))
    case Con{True{}, +rt} Con{+a, +r}:
      tree.of.at(F.Arg.hold(a), u, pre, Sym(r, rt), tab, F.Tree.look(rt, F.Tree.of(rt, u, Con{F.Arg.any{False{}}, pre}, tab), r), F.Tree.look(rt, F.Tree.of(rt, u, Con{F.Arg.any{True{}}, pre}, tab), r), tree.of(rt, u, Con{F.Arg.any{False{}}, pre}, r, tab), tree.of(rt, u, Con{F.Arg.any{True{}}, pre}, r, tab))
    case Con{False{}, +rt} Con{_, +r}:
      tree.of(rt, u, Con{F.Arg.top(), pre}, r, tab)
    case Con{+b, +rt} Nil{}:
      O.hle.top(F.Arg.hold(F.Arg.of(u, F.Args.back(pre, Nil{}), Nil{}, tab)))

def leaf.le(x: Bool, y: Bool, h: {Bool.or(Bool.not(x), y) == True{} : Bool}) -> {O.Hold.le(x, y) == True{} : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff({O.Hold.le(True{}, False{}) == True{} : Bool}, h)
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def tree.le(ts: List<&2, Bool>, +t1: Lf.Leaf<Bool>, +t2: Lf.Leaf<Bool>, +ys: List<&2, F.Arg>, +h: {F.Tree.le(t1, t2) == True{} : Bool}) -> {O.Hold.le(F.Tree.look(ts, t1, ys), F.Tree.look(ts, t2, ys)) == True{} : Bool}:
  match ts t1 t2 ys:
    case Nil{} Lf.Leaf.one{+x} Lf.Leaf.one{+y} Nil{}:
      leaf.le(x, y, h)
    case Nil{} Lf.Leaf.one{_} Lf.Leaf.one{_} Con{_, _}:
      {==}
    case Nil{} Lf.Leaf.two{_, _} Lf.Leaf.two{_, _} _:
      {==}
    case Con{True{}, +rt} Lf.Leaf.two{+p, +q} Lf.Leaf.two{+r, +s} Con{+a, +m}:
      O.hle.or(F.Tree.look(rt, p, m), Bool.and(F.Arg.hold(a), F.Tree.look(rt, q, m)), F.Tree.look(rt, r, m), Bool.and(F.Arg.hold(a), F.Tree.look(rt, s, m)),
        tree.le(rt, p, r, m, K.and.l(F.Tree.le(p, r), F.Tree.le(q, s), h)),
        O.hle.and(F.Arg.hold(a), F.Tree.look(rt, q, m), F.Arg.hold(a), F.Tree.look(rt, s, m), O.hle.refl(F.Arg.hold(a)), tree.le(rt, q, s, m, K.and.r(F.Tree.le(p, r), F.Tree.le(q, s), h))))
    case Con{True{}, _} Lf.Leaf.one{_} Lf.Leaf.one{_} Con{_, _}:
      {==}
    case Con{False{}, +rt} +u1 +u2 Con{_, +m}:
      tree.le(rt, u1, u2, m, h)
    case Con{_, _} _ _ Nil{}:
      {==}
    case +ts0 Lf.Leaf.one{+x} Lf.Leaf.two{+p, +q} +ys0:
      K.ff({O.Hold.le(F.Tree.look(ts0, Lf.Leaf.one{x}, ys0), F.Tree.look(ts0, Lf.Leaf.two{p, q}, ys0)) == True{} : Bool}, h)
    case +ts0 Lf.Leaf.two{+p, +q} Lf.Leaf.one{+x} +ys0:
      K.ff({O.Hold.le(F.Tree.look(ts0, Lf.Leaf.two{p, q}, ys0), F.Tree.look(ts0, Lf.Leaf.one{x}, ys0)) == True{} : Bool}, h)

def look.none(m: Maybe<&2, F.Fam>, +ys: List<&2, F.Arg>, h: {Fam.ok(None{}, m) == True{} : Bool}) -> {F.Fam.look(m, ys) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+f}:
      K.ff({F.Fam.look(Some{f}, ys) == True{} : Bool}, h)

# Unfolding a def
# ---------------

def delta.some(m: Maybe<&2, F.Fam>, +ts: List<&2, Bool>, +u: Bk.Term, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool},
  +h: {Fam.ok(Some{F.Fam{ts, F.Tree.of(ts, u, Nil{}, tab)}}, m) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.any{F.Fam.look(m, ys)}) == True{} : Bool}:
  match m:
    case Some{F.Fam{+us, +tr}}:
      %bools.eq(ts, us, K.and.l(F.Bools.is_eq(ts, us), F.Tree.le(F.Tree.of(ts, u, Nil{}, tab), tr), h)) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.any{F.Tree.look(_, tr, ys)}) == True{} : Bool}
      O.le.any(F.Arg.of(u, xs, e1, tab), F.Tree.look(ts, tr, ys), O.hle.trans(F.Arg.hold(F.Arg.of(u, xs, e1, tab)), F.Arg.hold(F.Arg.of(u, Sym(ys, ts), Nil{}, tab)), F.Tree.look(ts, tr, ys),
        O.le.hold(F.Arg.of(u, xs, e1, tab), F.Arg.of(u, Sym(ys, ts), Nil{}, tab), M.mono(u, xs, Sym(ys, ts), e1, Nil{}, tab, sym.le(ys, ts, xs, hx), O.env.top(e1))),
        O.hle.trans(F.Arg.hold(F.Arg.of(u, Sym(ys, ts), Nil{}, tab)), F.Tree.look(ts, F.Tree.of(ts, u, Nil{}, tab), ys), F.Tree.look(ts, tr, ys), tree.of(ts, u, Nil{}, ys, tab),
          tree.le(ts, F.Tree.of(ts, u, Nil{}, tab), tr, ys, K.and.r(F.Bools.is_eq(ts, us), F.Tree.le(F.Tree.of(ts, u, Nil{}, tab), tr), h)))))
    case None{}:
      {==}

def delta.gives(b: Bool, +T0: Bk.Term, +u: Bk.Term, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +m: Maybe<&2, F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool},
  h: {Fam.ok(F.Fam.if(b, F.Type.ts(T0, 0n), u, tab), m) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.any{F.Fam.look(m, ys)}) == True{} : Bool}:
  match b:
    case True{}:
      delta.some(m, F.Type.ts(T0, 0n), u, xs, ys, e1, tab, hx, h)
    case False{}:
      %Equal.sym(Bool, F.Fam.look(m, ys), True{}, look.none(m, ys, h)) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.any{_}) == True{} : Bool}
      O.le.top(F.Arg.of(u, xs, e1, tab))

def delta.opaque(o: Bool, +n: List<&2, Word(8n)>, +T0: Bk.Term, +u: Bk.Term, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +m: Maybe<&2, F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool},
  h: {Fam.ok(F.Def.fam(Bk.Def{n, T0, u, o}, tab), m) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.any{F.Fam.look(m, ys)}) == True{} : Bool}:
  match o:
    case False{}:
      delta.gives(F.Type.gives(T0), T0, u, xs, ys, e1, tab, m, hx, h)
    case True{}:
      %Equal.sym(Bool, F.Fam.look(m, ys), True{}, look.none(m, ys, h)) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.any{_}) == True{} : Bool}
      O.le.top(F.Arg.of(u, xs, e1, tab))

# a def's body on the arguments is within what the table says of the def
def delta(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T0: Bk.Term, +o: Bool, +u: Bk.Term, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>,
  +hs: {Defs.sound(ds, tab) == True{} : Bool}, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T0, u, o}} : Maybe<Bk.Def>}, +hx: {O.Args.le(xs, ys) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.any{F.Fam.look(Nm.Trie.get(F.Fam, k, tab), ys)}) == True{} : Bool}:
  delta.opaque(o, n, T0, u, xs, ys, e1, tab, Nm.Trie.get(F.Fam, k, tab), hx, sound.get(ds, k, Bk.Def{n, T0, u, o}, tab, hs, eg))

# Steps
# -----

def step.lam(-f: Bk.Term, -f2: Bk.Term, -q: Bk.Quan, -p0: Bk.Quan, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, -e1: List<&2, F.Arg>, -e2: List<&2, F.Arg>, -tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool},
  rec: @+a: F.Arg -> @+b: F.Arg -> @+r: List<&2, F.Arg> -> @+q1: List<&2, F.Arg> -> {O.Arg.le(a, b) == True{} : Bool} -> {O.Args.le(r, q1) == True{} : Bool} -> {O.Arg.le(F.Arg.of(f2, r, Con{a, e1}, tab), F.Arg.of(f, q1, Con{b, e2}, tab)) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(Bk.Term.Lam{p0, f2}, xs, e1, tab), F.Arg.of(Bk.Term.Lam{q, f}, ys, e2, tab)) == True{} : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +q1}:
      rec(a, b, r, q1, K.and.l(O.Arg.le(a, b), O.Args.le(r, q1), hx), K.and.r(O.Arg.le(a, b), O.Args.le(r, q1), hx))
    case Nil{} Con{+b, +q1}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Lam{p0, f2}, Nil{}, e1, tab), F.Arg.of(Bk.Term.Lam{q, f}, Con{b, q1}, e2, tab)) == True{} : Bool}, hx)
    case Con{+a, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Lam{p0, f2}, Con{a, r}, e1, tab), F.Arg.of(Bk.Term.Lam{q, f}, Nil{}, e2, tab)) == True{} : Bool}, hx)

def step.sig(+A0: Bk.Term, +A2: Bk.Term, +B0: Bk.Term, +B2: Bk.Term, +q: Bk.Quan, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool},
  +hA: {O.Arg.le(F.Arg.of(A2, Nil{}, e1, tab), F.Arg.of(A0, Nil{}, e2, tab)) == True{} : Bool}, +hB: {O.Arg.le(F.Arg.of(B2, Nil{}, Con{F.Arg.top(), e1}, tab), F.Arg.of(B0, Nil{}, Con{F.Arg.top(), e2}, tab)) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(Bk.Term.Sig{q, A2, B2}, xs, e1, tab), F.Arg.of(Bk.Term.Sig{q, A0, B0}, ys, e2, tab)) == True{} : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      O.hle.or(F.Arg.hold(F.Arg.of(A2, Nil{}, e1, tab)), F.Arg.hold(F.Arg.of(B2, Nil{}, Con{F.Arg.top(), e1}, tab)), F.Arg.hold(F.Arg.of(A0, Nil{}, e2, tab)), F.Arg.hold(F.Arg.of(B0, Nil{}, Con{F.Arg.top(), e2}, tab)), O.le.hold(F.Arg.of(A2, Nil{}, e1, tab), F.Arg.of(A0, Nil{}, e2, tab), hA), O.le.hold(F.Arg.of(B2, Nil{}, Con{F.Arg.top(), e1}, tab), F.Arg.of(B0, Nil{}, Con{F.Arg.top(), e2}, tab), hB))
    case Con{_, _} Con{_, _}:
      O.le.top(F.Arg.of(Bk.Term.Sig{q, A2, B2}, xs, e1, tab))
    case Nil{} Con{+b, +q1}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Sig{q, A2, B2}, Nil{}, e1, tab), F.Arg.of(Bk.Term.Sig{q, A0, B0}, Con{b, q1}, e2, tab)) == True{} : Bool}, hx)
    case Con{+a, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Sig{q, A2, B2}, Con{a, r}, e1, tab), F.Arg.of(Bk.Term.Sig{q, A0, B0}, Nil{}, e2, tab)) == True{} : Bool}, hx)

def step.tup(-a: Bk.Term, -a2: Bk.Term, -b: Bk.Term, -b2: Bk.Term, -q: Bk.Quan, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool},
  +ha: {O.Arg.le(F.Arg.of(a2, Nil{}, e1, tab), F.Arg.of(a, Nil{}, e2, tab)) == True{} : Bool}, +hb: {O.Arg.le(F.Arg.of(b2, Nil{}, e1, tab), F.Arg.of(b, Nil{}, e2, tab)) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(Bk.Term.Tup{q, a2, b2}, xs, e1, tab), F.Arg.of(Bk.Term.Tup{q, a, b}, ys, e2, tab)) == True{} : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      %Equal.sym(Bool, O.Arg.le(F.Arg.of(a2, Nil{}, e1, tab), F.Arg.of(a, Nil{}, e2, tab)), True{}, ha) : {Bool.and(_, O.Arg.le(F.Arg.of(b2, Nil{}, e1, tab), F.Arg.of(b, Nil{}, e2, tab))) == True{} : Bool}
      hb
    case Con{_, _} Con{_, _}:
      O.le.top(F.Arg.of(Bk.Term.Tup{q, a2, b2}, xs, e1, tab))
    case Nil{} Con{+b0, +q1}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Tup{q, a2, b2}, Nil{}, e1, tab), F.Arg.of(Bk.Term.Tup{q, a, b}, Con{b0, q1}, e2, tab)) == True{} : Bool}, hx)
    case Con{+a0, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Tup{q, a2, b2}, Con{a0, r}, e1, tab), F.Arg.of(Bk.Term.Tup{q, a, b}, Nil{}, e2, tab)) == True{} : Bool}, hx)

def step.prj(+h: Bk.Term, +h2: Bk.Term, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool},
  rec: @+r1: List<&2, F.Arg> -> @+q1: List<&2, F.Arg> -> {O.Args.le(r1, q1) == True{} : Bool} -> {O.Arg.le(F.Arg.of(h2, r1, e1, tab), F.Arg.of(h, q1, e2, tab)) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(Bk.Term.Prj{h2}, xs, e1, tab), F.Arg.of(Bk.Term.Prj{h}, ys, e2, tab)) == True{} : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +q1}:
      M.cong.prj(a, b, h2, h, r, q1, e1, e2, tab, hx, rec)
    case Nil{} Con{+b, +q1}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Prj{h2}, Nil{}, e1, tab), F.Arg.of(Bk.Term.Prj{h}, Con{b, q1}, e2, tab)) == True{} : Bool}, hx)
    case Con{+a, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Prj{h2}, Con{a, r}, e1, tab), F.Arg.of(Bk.Term.Prj{h}, Nil{}, e2, tab)) == True{} : Bool}, hx)

def step.mat(+k: List<&2, Word(8n)>, +h: Bk.Term, +h2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool},
  rh: @+r1: List<&2, F.Arg> -> @+q1: List<&2, F.Arg> -> {O.Args.le(r1, q1) == True{} : Bool} -> {O.Arg.le(F.Arg.of(h2, r1, e1, tab), F.Arg.of(h, q1, e2, tab)) == True{} : Bool},
  rm: @+r1: List<&2, F.Arg> -> @+q1: List<&2, F.Arg> -> {O.Args.le(r1, q1) == True{} : Bool} -> {O.Arg.le(F.Arg.of(m2, r1, e1, tab), F.Arg.of(m, q1, e2, tab)) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(Bk.Term.Mat{k, h2, m2}, xs, e1, tab), F.Arg.of(Bk.Term.Mat{k, h, m}, ys, e2, tab)) == True{} : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +q1}:
      M.cong.mat(a, b, k, h2, m2, h, m, r, q1, e1, e2, tab, hx, rh, rm)
    case Nil{} Con{+b, +q1}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Mat{k, h2, m2}, Nil{}, e1, tab), F.Arg.of(Bk.Term.Mat{k, h, m}, Con{b, q1}, e2, tab)) == True{} : Bool}, hx)
    case Con{+a, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Mat{k, h2, m2}, Con{a, r}, e1, tab), F.Arg.of(Bk.Term.Mat{k, h, m}, Nil{}, e2, tab)) == True{} : Bool}, hx)

def step.eql(-a: Bk.Term, -a2: Bk.Term, -b: Bk.Term, -b2: Bk.Term, -T0: Bk.Term, -T2: Bk.Term, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(Bk.Term.Eql{a2, b2, T2}, xs, e1, tab), F.Arg.of(Bk.Term.Eql{a, b, T0}, ys, e2, tab)) == True{} : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{_, _} Con{_, _}:
      {==}
    case Nil{} Con{+b0, +q1}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Eql{a2, b2, T2}, Nil{}, e1, tab), F.Arg.of(Bk.Term.Eql{a, b, T0}, Con{b0, q1}, e2, tab)) == True{} : Bool}, hx)
    case Con{+a0, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Eql{a2, b2, T2}, Con{a0, r}, e1, tab), F.Arg.of(Bk.Term.Eql{a, b, T0}, Nil{}, e2, tab)) == True{} : Bool}, hx)

def step(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>,
  +hs: {Defs.sound(ds, tab) == True{} : Bool}, +hx: {O.Args.le(xs, ys) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(t, ys, e2, tab)) == True{} : Bool}:
  match p:
    case MP.Step.var{+i, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Var{i}, ys, e2, tab)) == True{} : Bool}
      M.mono(Bk.Term.Var{i}, xs, ys, e1, e2, tab, hx, he)
    case MP.Step.ref{+k, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Ref{k}, ys, e2, tab)) == True{} : Bool}
      M.mono(Bk.Term.Ref{k}, xs, ys, e1, e2, tab, hx, he)
    case MP.Step.ann{+x, +x2, +T0, +T2, _, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T0}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Ann{x2, T2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Ann{x, T0}, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(Bk.Term.Ann{x2, T2}, xs, e1, tab))
    case MP.Step.lett{+q, +v, +v2, +f, +f2, _, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, v2, f2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Let{q, v, f}, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(Bk.Term.Let{q, v2, f2}, xs, e1, tab))
    case MP.Step.typ{+q, +q2, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Typ{q}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Typ{q2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Typ{q}, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(Bk.Term.Typ{q2}, xs, e1, tab))
    case MP.Step.min{+a, +a2, +b, +b2, _, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a2, b2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Min{a, b}, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(Bk.Term.Min{a2, b2}, xs, e1, tab))
    case MP.Step.all{+q, +A0, +A2, +B0, +B2, _, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.All{q, A0, B0}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.All{q, A2, B2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.All{q, A0, B0}, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(Bk.Term.All{q, A2, B2}, xs, e1, tab))
    case MP.Step.rwt{+e, +e3, +P, +P2, +f, +f2, _, _, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{e3, P2, f2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Rwt{e, P, f}, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(Bk.Term.Rwt{e3, P2, f2}, xs, e1, tab))
    case MP.Step.lam{+q, +p0, +f, +f2, pf, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Lam{p0, f2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Lam{q, f}, ys, e2, tab)) == True{} : Bool}
      step.lam(f, f2, q, p0, xs, ys, e1, e2, tab, hx, +a => +b => +r => +q1 => ha => hr => step(ds, f, f2, pf, r, q1, Con{a, e1}, Con{b, e2}, tab, hs, hr, O.env.con(a, b, e1, e2, ha, he)))
    case MP.Step.app{+q, +f, +f2, +x, +x2, pf, px, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f2, x2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.App{q, f, x}, ys, e2, tab)) == True{} : Bool}
      step(ds, f, f2, pf, Con{F.Arg.of(x2, Nil{}, e1, tab), xs}, Con{F.Arg.of(x, Nil{}, e2, tab), ys}, e1, e2, tab, hs, O.args.con(F.Arg.of(x2, Nil{}, e1, tab), F.Arg.of(x, Nil{}, e2, tab), xs, ys, step(ds, x, x2, px, Nil{}, Nil{}, e1, e2, tab, hs, {==}, he), hx), he)
    case MP.Step.sig{+q, +A0, +A2, +B0, +B2, pA, pB, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A0, B0}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Sig{q, A2, B2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Sig{q, A0, B0}, ys, e2, tab)) == True{} : Bool}
      step.sig(A0, A2, B0, B2, q, xs, ys, e1, e2, tab, hx, step(ds, A0, A2, pA, Nil{}, Nil{}, e1, e2, tab, hs, {==}, he), step(ds, B0, B2, pB, Nil{}, Nil{}, Con{F.Arg.top(), e1}, Con{F.Arg.top(), e2}, tab, hs, {==}, O.env.con(F.Arg.top(), F.Arg.top(), e1, e2, {==}, he)))
    case MP.Step.tup{+q, +a, +a2, +b, +b2, pa, pb, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a2, b2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Tup{q, a, b}, ys, e2, tab)) == True{} : Bool}
      step.tup(a, a2, b, b2, q, xs, ys, e1, e2, tab, hx, step(ds, a, a2, pa, Nil{}, Nil{}, e1, e2, tab, hs, {==}, he), step(ds, b, b2, pb, Nil{}, Nil{}, e1, e2, tab, hs, {==}, he))
    case MP.Step.prj{+h, +h2, ph, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Prj{h2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Prj{h}, ys, e2, tab)) == True{} : Bool}
      step.prj(h, h2, xs, ys, e1, e2, tab, hx, +r1 => +q1 => hr => step(ds, h, h2, ph, r1, q1, e1, e2, tab, hs, hr, he))
    case MP.Step.enu{+ks, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Enu{ks}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Enu{ks}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Enu{ks}, ys, e2, tab)) == True{} : Bool}
      M.mono(Bk.Term.Enu{ks}, xs, ys, e1, e2, tab, hx, he)
    case MP.Step.lab{+k, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{k}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Lab{k}, ys, e2, tab)) == True{} : Bool}
      M.mono(Bk.Term.Lab{k}, xs, ys, e1, e2, tab, hx, he)
    case MP.Step.mat{+k, +h, +h2, +m, +m2, ph, pm, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Mat{k, h2, m2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Mat{k, h, m}, ys, e2, tab)) == True{} : Bool}
      step.mat(k, h, h2, m, m2, xs, ys, e1, e2, tab, hx, +r1 => +q1 => hr => step(ds, h, h2, ph, r1, q1, e1, e2, tab, hs, hr, he), +r1 => +q1 => hr => step(ds, m, m2, pm, r1, q1, e1, e2, tab, hs, hr, he))
    case MP.Step.efq{et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Efq{}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Efq{}, ys, e2, tab)) == True{} : Bool}
      M.mono(Bk.Term.Efq{}, xs, ys, e1, e2, tab, hx, he)
    case MP.Step.eql{+a, +a2, +b, +b2, +T0, +T2, _, _, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, T0}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Eql{a2, b2, T2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Eql{a, b, T0}, ys, e2, tab)) == True{} : Bool}
      step.eql(a, a2, b, b2, T0, T2, xs, ys, e1, e2, tab, hx)
    case MP.Step.rfl{et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.Rfl{}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Rfl{}, ys, e2, tab)) == True{} : Bool}
      M.mono(Bk.Term.Rfl{}, xs, ys, e1, e2, tab, hx, he)
    case MP.Step.delta{+k, +n, +T0, +o, +eg, _, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.cong(Maybe<Bk.Def>, Bk.Term, Mb.body, Ev.Book.get(ds, k), Some{Bk.Def{n, T0, u, o}}, eg) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Ref{k}, ys, e2, tab)) == True{} : Bool}
      delta(ds, k, n, T0, o, Mb.body(Ev.Book.get(ds, k)), xs, ys, e1, tab, hs, (%Equal.sym(Bk.Term, Mb.body(Ev.Book.get(ds, k)), u, Equal.cong(Maybe<Bk.Def>, Bk.Term, Mb.body, Ev.Book.get(ds, k), Some{Bk.Def{n, T0, u, o}}, eg)) : {Ev.Book.get(ds, k) == Some{Bk.Def{n, T0, _, o}} : Maybe<Bk.Def>}; eg), hx)
    case MP.Step.unann{+x, +T0, _, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T0}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(u, xs, e1, tab))
    case MP.Step.unlet{+q, +v, +v2, +f, +f2, _, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Let{q, v, f}, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(Ev.Term.inst(f2, v2), xs, e1, tab))
    case MP.Step.beta{+q, +p0, +f, +f2, +x, +x2, pf, px, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, x2), eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}, ys, e2, tab)) == True{} : Bool}
      O.le.trans(F.Arg.of(Ev.Term.inst(f2, x2), xs, e1, tab), F.Arg.of(f2, xs, Con{F.Arg.of(x2, Nil{}, e1, tab), e1}, tab), F.Arg.of(f, ys, Con{F.Arg.of(x, Nil{}, e2, tab), e2}, tab), S.subst(f2, x2, Nil{}, Nil{}, e1, e1, xs, xs, tab, {==}, O.env.refl(e1), O.args.refl(xs)), step(ds, f, f2, pf, xs, ys, Con{F.Arg.of(x2, Nil{}, e1, tab), e1}, Con{F.Arg.of(x, Nil{}, e2, tab), e2}, tab, hs, hx, O.env.con(F.Arg.of(x2, Nil{}, e1, tab), F.Arg.of(x, Nil{}, e2, tab), e1, e2, step(ds, x, x2, px, Nil{}, Nil{}, e1, e2, tab, hs, {==}, he), he)))
    case MP.Step.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, ys, e2, tab)) == True{} : Bool}
      step(ds, h, h2, ph, Con{F.Arg.of(a2, Nil{}, e1, tab), Con{F.Arg.of(b2, Nil{}, e1, tab), xs}}, Con{F.Arg.of(a, Nil{}, e2, tab), Con{F.Arg.of(b, Nil{}, e2, tab), ys}}, e1, e2, tab, hs, O.args.con(F.Arg.of(a2, Nil{}, e1, tab), F.Arg.of(a, Nil{}, e2, tab), Con{F.Arg.of(b2, Nil{}, e1, tab), xs}, Con{F.Arg.of(b, Nil{}, e2, tab), ys}, step(ds, a, a2, pa, Nil{}, Nil{}, e1, e2, tab, hs, {==}, he), O.args.con(F.Arg.of(b2, Nil{}, e1, tab), F.Arg.of(b, Nil{}, e2, tab), xs, ys, step(ds, b, b2, pb, Nil{}, Nil{}, e1, e2, tab, hs, {==}, he), hx)), he)
    case MP.Step.hit{+q, +k, +h, +m, ph, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), Bool.pick(F.Arg, _, F.Arg.of(h, ys, e2, tab), F.Arg.of(m, Con{F.Arg.lab{k}, ys}, e2, tab))) == True{} : Bool}
      step(ds, h, u, ph, xs, ys, e1, e2, tab, hs, hx, he)
    case MP.Step.miss{+q, +j, +k, +h, +m, +m2, pm, +ne, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, ne) : {O.Arg.le(F.Arg.of(Bk.Term.App{q, m2, Bk.Term.Lab{j}}, xs, e1, tab), Bool.pick(F.Arg, _, F.Arg.of(h, ys, e2, tab), F.Arg.of(m, Con{F.Arg.lab{j}, ys}, e2, tab))) == True{} : Bool}
      step(ds, m, m2, pm, Con{F.Arg.lab{j}, xs}, Con{F.Arg.lab{j}, ys}, e1, e2, tab, hs, O.args.con(F.Arg.lab{j}, F.Arg.lab{j}, xs, ys, Np.name.refl(j), hx), he)
    case MP.Step.cast{+P, +f, _, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(u, xs, e1, tab))
    case MP.Step.meet{+a, +a2, +b, +b2, _, _, et, eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : {O.Arg.le(F.Arg.of(u, xs, e1, tab), F.Arg.of(_, ys, e2, tab)) == True{} : Bool}
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), F.Arg.of(Bk.Term.Min{a, b}, ys, e2, tab)) == True{} : Bool}
      O.le.top(F.Arg.of(Th.Term.qmin(a2, b2), xs, e1, tab))

# Runs
# ----

def run.go(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +tab: Nm.Trie<F.Fam>, +hs: {Defs.sound(ds, tab) == True{} : Bool}, +t1: Bk.Term, +et: {t1 == t : Bk.Term}, +u1: Bk.Term, +eu: {u1 == u : Bk.Term}) ->
  {O.Arg.le(F.Arg.of(u1, Nil{}, Nil{}, tab), F.Arg.of(t1, Nil{}, Nil{}, tab)) == True{} : Bool}:
  match r:
    case MF.Run.refl{+e}:
      %Equal.sym(Bk.Term, t1, u1, Equal.trans(Bk.Term, t1, t, u1, et, Equal.trans(Bk.Term, t, u, u1, e, Equal.sym(Bk.Term, u1, u, eu)))) : {O.Arg.le(F.Arg.of(u1, Nil{}, Nil{}, tab), F.Arg.of(_, Nil{}, Nil{}, tab)) == True{} : Bool}
      O.le.refl(F.Arg.of(u1, Nil{}, Nil{}, tab))
    case MF.Run.step{+m, p, rest}:
      O.le.trans(F.Arg.of(u1, Nil{}, Nil{}, tab), F.Arg.of(m, Nil{}, Nil{}, tab), F.Arg.of(t1, Nil{}, Nil{}, tab), run.go(ds, m, u, rest, tab, hs, m, {==}, u1, eu),
        (%Equal.sym(Bk.Term, t1, t, et) : {O.Arg.le(F.Arg.of(m, Nil{}, Nil{}, tab), F.Arg.of(_, Nil{}, Nil{}, tab)) == True{} : Bool}; step(ds, t, m, p, Nil{}, Nil{}, Nil{}, Nil{}, tab, hs, {==}, {==})))

# a run of steps of a type may hold an array only where the type before it may; t1 and u1: t and u, as values
def run(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +tab: Nm.Trie<F.Fam>, +hs: {Defs.sound(ds, tab) == True{} : Bool}, +t1: Bk.Term, +et: {t1 == t : Bk.Term}, +u1: Bk.Term, +eu: {u1 == u : Bk.Term}) ->
  {O.Arg.le(F.Arg.of(u, Nil{}, Nil{}, tab), F.Arg.of(t, Nil{}, Nil{}, tab)) == True{} : Bool}:
  %et : {O.Arg.le(F.Arg.of(u, Nil{}, Nil{}, tab), F.Arg.of(_, Nil{}, Nil{}, tab)) == True{} : Bool}
  %eu : {O.Arg.le(F.Arg.of(_, Nil{}, Nil{}, tab), F.Arg.of(t1, Nil{}, Nil{}, tab)) == True{} : Bool}
  run.go(ds, t, u, r, tab, hs, t1, et, u1, eu)
