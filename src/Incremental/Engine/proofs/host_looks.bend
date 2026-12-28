# The host: the parts that a step looks at
# ========================================
#
# A step compares some parts of the new program with what they were, and sends those that
# are not the same. So its patches are a list of looks (Walk). Each part of the new program
# is one of them, or it is a part of the old one (tree.from).

import Base
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_tree.bend as R
import ../../../Compiler/Wasm/Link/proofs/num_parts.bend as P
import ../../../Shared/proofs/kit.bend as K
import ./host_at.bend as A

def Parts() -> Data:
  List<&2, Lk.Part>

def Slots() -> Data:
  List<&2, Lk.Slot>

# the numbers that a part had
def Old() -> Data:
  Maybe<&2, Slots()>

# the part p, whose numbers were m
type Look is Data:
  Look.at{m: Old(), p: Lk.Part}

def Looks() -> Data:
  List<&2, Look>

# their patches, then r
def Walk(ws: Looks(), +n: Lk.Naming, r: A.Patches()) -> A.Patches():
  match ws:
    case Nil{}:
      r
    case Con{Look.at{m, p}, rest}:
      Lk.Part.patch(m, p, n, Walk(rest, n, r))

def page(ts: Old(), m: Old(), j: U32, i: U32, r: Looks()) -> Looks():
  match ts:
    case Some{ts0}:
      Con{Look.at{m, Lk.Part{j, i, ts0}}, r}
    case None{}:
      r

# the looks at the pages u, which were t before the changes cs
def tree(d: Nat, t: Lk.Pages, u: Lk.Pages, cs: Lk.Changes, +a: U32, +y: Lk.Layout, r: Looks()) -> Looks():
  match d cs:
    case _ Lk.Changes.none{}:
      r
    case 0n _:
      page(Lk.Pages.slots(u), Lk.Pages.slots(t), U32.inc(a), Lk.Layout.at(y, a), r)
    case 1n++e +c0:
      +t0 = t
      +u0 = u
      tree(e, Lk.Pages.lo(t0), Lk.Pages.lo(u0), Lk.Changes.lo(c0), a, y, tree(e, Lk.Pages.hi(t0), Lk.Pages.hi(u0), Lk.Changes.hi(c0), U32.add(a, U32.shln(1, e)), y, r))

def page.walk(ts: Old(), +m: Old(), +j: U32, +i: U32, +n: Lk.Naming, +ws: Looks(), +r: A.Patches()) -> {Lk.Page.patch(ts, m, j, i, n, Walk(ws, n, r)) == Walk(page(ts, m, j, i, ws), n, r) : A.Patches()}:
  match ts:
    case Some{_}:
      {==}
    case None{}:
      {==}

def node.walk(+e: Nat, +t: Lk.Pages, +u: Lk.Pages, +cl: Lk.Changes, +ch: Lk.Changes, +a: U32, +y: Lk.Layout, +n: Lk.Naming, +ws: Looks(), +r: A.Patches(),
  h: {Lk.Pages.patches(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, U32.add(a, U32.shln(1, e)), y, n, Walk(ws, n, r)) == Walk(tree(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, U32.add(a, U32.shln(1, e)), y, ws), n, r) : A.Patches()},
  l: {Lk.Pages.patches(e, Lk.Pages.lo(t), Lk.Pages.lo(u), cl, a, y, n, Walk(tree(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, U32.add(a, U32.shln(1, e)), y, ws), n, r)) ==
    Walk(tree(e, Lk.Pages.lo(t), Lk.Pages.lo(u), cl, a, y, tree(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, U32.add(a, U32.shln(1, e)), y, ws)), n, r) : A.Patches()}) ->
  {Lk.Pages.patches(e, Lk.Pages.lo(t), Lk.Pages.lo(u), cl, a, y, n, Lk.Pages.patches(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, U32.add(a, U32.shln(1, e)), y, n, Walk(ws, n, r))) ==
    Walk(tree(e, Lk.Pages.lo(t), Lk.Pages.lo(u), cl, a, y, tree(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, U32.add(a, U32.shln(1, e)), y, ws)), n, r) : A.Patches()}:
  +m = Walk(tree(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, U32.add(a, U32.shln(1, e)), y, ws), n, r)
  %Equal.sym(A.Patches(), Lk.Pages.patches(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, U32.add(a, U32.shln(1, e)), y, n, Walk(ws, n, r)), m, h) :
    {Lk.Pages.patches(e, Lk.Pages.lo(t), Lk.Pages.lo(u), cl, a, y, n, _) == Walk(tree(e, Lk.Pages.lo(t), Lk.Pages.lo(u), cl, a, y, tree(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, U32.add(a, U32.shln(1, e)), y, ws)), n, r) : A.Patches()}
  l

# FACT: the patches of the pages are those of the looks
def tree.walk(d: Nat, +t: Lk.Pages, +u: Lk.Pages, cs: Lk.Changes, +a: U32, +y: Lk.Layout, +n: Lk.Naming, +ws: Looks(), +r: A.Patches()) -> {Lk.Pages.patches(d, t, u, cs, a, y, n, Walk(ws, n, r)) == Walk(tree(d, t, u, cs, a, y, ws), n, r) : A.Patches()}:
  match d cs:
    case 0n Lk.Changes.none{}:
      {==}
    case 1n+_ Lk.Changes.none{}:
      {==}
    case 0n Lk.Changes.page{_}:
      page.walk(Lk.Pages.slots(u), Lk.Pages.slots(t), U32.inc(a), Lk.Layout.at(y, a), n, ws, r)
    case 0n Lk.Changes.node{_, _}:
      page.walk(Lk.Pages.slots(u), Lk.Pages.slots(t), U32.inc(a), Lk.Layout.at(y, a), n, ws, r)
    case 1n++e Lk.Changes.page{_}:
      +b = U32.add(a, U32.shln(1, e))
      +c = {Lk.Changes.none{} : Lk.Changes}
      node.walk(e, t, u, c, c, a, y, n, ws, r, tree.walk(e, Lk.Pages.hi(t), Lk.Pages.hi(u), c, b, y, n, ws, r), tree.walk(e, Lk.Pages.lo(t), Lk.Pages.lo(u), c, a, y, n, tree(e, Lk.Pages.hi(t), Lk.Pages.hi(u), c, b, y, ws), r))
    case 1n++e Lk.Changes.node{+cl, +ch}:
      +b = U32.add(a, U32.shln(1, e))
      node.walk(e, t, u, cl, ch, a, y, n, ws, r, tree.walk(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, b, y, n, ws, r), tree.walk(e, Lk.Pages.lo(t), Lk.Pages.lo(u), cl, a, y, n, tree(e, Lk.Pages.hi(t), Lk.Pages.hi(u), ch, b, y, ws), r))

# The parts behind the looks
# --------------------------

# q is one of ps
def In(ps: Parts(), +q: Lk.Part) -> Data:
  match ps:
    case Nil{}:
      {False{} == True{} : Bool}
    case Con{p, rest}:
      Either<&2, &2, {p == q : Lk.Part}, In(rest, q)>

# m are the numbers of a part of ps that has the place and the first number of q
def Had(m: Old(), +ps: Parts(), q: Lk.Part) -> Data:
  match m q:
    case Some{ss} Lk.Part{j, i, _}:
      In(ps, Lk.Part{j, i, ss})
    case None{} _:
      Unit

# each look is at a part of ts, and knows what it was in os
def Fair(ws: Looks(), +ts: Parts(), +os: Parts()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Look.at{m, +p}, rest}:
      K.P2(K.P2(In(ts, p), Had(m, os, p)), Fair(rest, ts, os))

# there is a look at q
def Seen(ws: Looks(), +q: Lk.Part) -> Data:
  match ws:
    case Nil{}:
      {False{} == True{} : Bool}
    case Con{Look.at{_, p}, rest}:
      Either<&2, &2, {p == q : Lk.Part}, Seen(rest, q)>

def From(+ws: Looks(), +os: Parts(), +q: Lk.Part) -> Data:
  Either<&2, &2, Seen(ws, q), In(os, q)>

# a part after a tree is still there
def in.tree(d: Nat, t: Lk.Pages, +a: U32, +y: Lk.Layout, +r: Parts(), +q: Lk.Part, h: In(r, q)) -> In(Lk.Pages.parts(d, t, a, y, r), q):
  match d t:
    case 0n Lk.Pages.none{}:
      h
    case 0n Lk.Pages.page{_, _}:
      Inr{h}
    case 0n Lk.Pages.node{_, _, _}:
      h
    case 1n+_ Lk.Pages.none{}:
      h
    case 1n+_ Lk.Pages.page{_, _}:
      Inr{h}
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      in.tree(e, lo, a, y, Lk.Pages.parts(e, hi, U32.add(a, U32.shln(1, e)), y, r), q, in.tree(e, hi, U32.add(a, U32.shln(1, e)), y, r, q, h))

def had.tree(m: Old(), +d: Nat, +t: Lk.Pages, +a: U32, +y: Lk.Layout, +r: Parts(), q: Lk.Part, h: Had(m, r, q)) -> Had(m, Lk.Pages.parts(d, t, a, y, r), q):
  match m q:
    case Some{+ss} Lk.Part{+j, +i, _}:
      in.tree(d, t, a, y, r, Lk.Part{j, i, ss}, h)
    case None{} _:
      Unit{}

def fair.tree(ws: Looks(), +d: Nat, +u: Lk.Pages, +t: Lk.Pages, +a: U32, +y: Lk.Layout, +r: Parts(), +s: Parts(), h: Fair(ws, r, s)) -> Fair(ws, Lk.Pages.parts(d, u, a, y, r), Lk.Pages.parts(d, t, a, y, s)):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Look.at{+m, +p}, +rest}:
      (g, k) = h
      (i, w) = g
      ((in.tree(d, u, a, y, r, p, i), had.tree(m, d, t, a, y, s, p, w)), fair.tree(rest, d, u, t, a, y, r, s, k))

def had.leaf(t: Lk.Pages, +a: U32, +y: Lk.Layout, -ts: Slots(), +s: Parts()) -> Had(Lk.Pages.slots(t), Lk.Pages.parts(0n, t, a, y, s), Lk.Part{U32.inc(a), Lk.Layout.at(y, a), ts}):
  match t:
    case Lk.Pages.none{}:
      Unit{}
    case Lk.Pages.page{_, _}:
      Inl{{==}}
    case Lk.Pages.node{_, _, _}:
      Unit{}

def leaf.fair(n: Nat, +fs: R.Fns(), +t: Lk.Pages, +a: U32, +y: Lk.Layout, +deep: Nat, +r: Parts(), +s: Parts(), +ws: Looks(), h: Fair(ws, r, s)) ->
  Fair(page(Lk.Pages.slots(Lk.Pages.leaf(n, fs, a, y, deep)), Lk.Pages.slots(t), U32.inc(a), Lk.Layout.at(y, a), ws), Lk.Pages.parts(0n, Lk.Pages.leaf(n, fs, a, y, deep), a, y, r), Lk.Pages.parts(0n, t, a, y, s)):
  match n:
    case 0n:
      fair.tree(ws, 0n, Lk.Pages.none{}, t, a, y, r, s, h)
    case 1n+_:
      +g = Lk.Page.of(fs, Lk.Layout.places(y))
      ((Inl{{==}}, had.leaf(t, a, y, Lk.Page.slots(g), s)), fair.tree(ws, 0n, Lk.Pages.made(g, a, y, deep), t, a, y, r, s, h))

def had.more(m: Old(), +os: Parts(), +p: Lk.Part, q: Lk.Part, h: Had(m, os, q)) -> Had(m, Con{p, os}, q):
  match m q:
    case Some{_} Lk.Part{_, _, _}:
      Inr{h}
    case None{} _:
      Unit{}

# one part more before the old ones
def fair.more(ws: Looks(), +ts: Parts(), +os: Parts(), +p: Lk.Part, h: Fair(ws, ts, os)) -> Fair(ws, ts, Con{p, os}):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Look.at{+m, +q}, +rest}:
      (g, k) = h
      (i, w) = g
      ((i, had.more(m, os, p, q, w)), fair.more(rest, ts, os, p, k))

# the parts of a tree without pages, on both sides
def none.both(+e: Nat, +a: U32, +y: Lk.Layout, +s: Parts()) -> {Lk.Pages.parts(e, Lk.Pages.none{}, a, y, Lk.Pages.parts(e, Lk.Pages.none{}, U32.add(a, U32.shln(1, e)), y, s)) == s : Parts()}:
  Equal.trans(Parts(), Lk.Pages.parts(e, Lk.Pages.none{}, a, y, Lk.Pages.parts(e, Lk.Pages.none{}, U32.add(a, U32.shln(1, e)), y, s)), Lk.Pages.parts(e, Lk.Pages.none{}, U32.add(a, U32.shln(1, e)), y, s), s, P.none.parts(e, a, y, Lk.Pages.parts(e, Lk.Pages.none{}, U32.add(a, U32.shln(1, e)), y, s)), P.none.parts(e, U32.add(a, U32.shln(1, e)), y, s))

def node.old(t: Lk.Pages, +e: Nat, +a: U32, +y: Lk.Layout, +s: Parts(), +ws: Looks(), +ts: Parts(), h: Fair(ws, ts, Lk.Pages.parts(e, Lk.Pages.lo(t), a, y, Lk.Pages.parts(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, s)))) -> Fair(ws, ts, Lk.Pages.parts(1n+e, t, a, y, s)):
  match t:
    case Lk.Pages.none{}:
      %none.both(e, a, y, s) : Fair(ws, ts, _)
      h
    case Lk.Pages.page{_, +p}:
      fair.more(ws, ts, s, Lk.Part{U32.inc(a), Lk.Layout.at(y, a), Lk.Page.slots(p)}, (%none.both(e, a, y, s) : Fair(ws, ts, _); h))
    case Lk.Pages.node{_, _, _}:
      h

def node.fair(+e: Nat, +t: Lk.Pages, +l: Lk.Pages, +h: Lk.Pages, +cl: Lk.Changes, +ch: Lk.Changes, +a: U32, +y: Lk.Layout, +r: Parts(), +s: Parts(), +ws: Looks(),
  x: Fair(tree(e, Lk.Pages.lo(t), l, cl, a, y, tree(e, Lk.Pages.hi(t), h, ch, U32.add(a, U32.shln(1, e)), y, ws)), Lk.Pages.parts(e, l, a, y, Lk.Pages.parts(e, h, U32.add(a, U32.shln(1, e)), y, r)), Lk.Pages.parts(e, Lk.Pages.lo(t), a, y, Lk.Pages.parts(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, s)))) ->
  Fair(tree(e, Lk.Pages.lo(t), Lk.Pages.lo(Lk.Pages.pair(l, h)), cl, a, y, tree(e, Lk.Pages.hi(t), Lk.Pages.hi(Lk.Pages.pair(l, h)), ch, U32.add(a, U32.shln(1, e)), y, ws)), Lk.Pages.parts(1n+e, Lk.Pages.pair(l, h), a, y, r), Lk.Pages.parts(1n+e, t, a, y, s)):
  %Equal.sym(Lk.Pages, Lk.Pages.lo(Lk.Pages.pair(l, h)), l, R.pair.lo(l, h)) : Fair(tree(e, Lk.Pages.lo(t), _, cl, a, y, tree(e, Lk.Pages.hi(t), Lk.Pages.hi(Lk.Pages.pair(l, h)), ch, U32.add(a, U32.shln(1, e)), y, ws)), Lk.Pages.parts(1n+e, Lk.Pages.pair(l, h), a, y, r), Lk.Pages.parts(1n+e, t, a, y, s))
  %Equal.sym(Lk.Pages, Lk.Pages.hi(Lk.Pages.pair(l, h)), h, R.pair.hi(l, h)) : Fair(tree(e, Lk.Pages.lo(t), l, cl, a, y, tree(e, Lk.Pages.hi(t), _, ch, U32.add(a, U32.shln(1, e)), y, ws)), Lk.Pages.parts(1n+e, Lk.Pages.pair(l, h), a, y, r), Lk.Pages.parts(1n+e, t, a, y, s))
  %Equal.sym(Parts(), Lk.Pages.parts(1n+e, Lk.Pages.pair(l, h), a, y, r), Lk.Pages.parts(e, l, a, y, Lk.Pages.parts(e, h, U32.add(a, U32.shln(1, e)), y, r)), P.pair.parts(l, h, e, a, y, r)) : Fair(tree(e, Lk.Pages.lo(t), l, cl, a, y, tree(e, Lk.Pages.hi(t), h, ch, U32.add(a, U32.shln(1, e)), y, ws)), _, Lk.Pages.parts(1n+e, t, a, y, s))
  node.old(t, e, a, y, s, tree(e, Lk.Pages.lo(t), l, cl, a, y, tree(e, Lk.Pages.hi(t), h, ch, U32.add(a, U32.shln(1, e)), y, ws)), Lk.Pages.parts(e, l, a, y, Lk.Pages.parts(e, h, U32.add(a, U32.shln(1, e)), y, r)), x)

# FACT: the looks at the pages after some changes
def tree.fair(d: Nat, +t: Lk.Pages, cs: Lk.Changes, +n: Nat, +a: U32, +y: Lk.Layout, +deep: Nat, +r: Parts(), +s: Parts(), +ws: Looks(), h: Fair(ws, r, s)) ->
  Fair(tree(d, t, Lk.Pages.change(d, t, cs, n, a, y, deep), cs, a, y, ws), Lk.Pages.parts(d, Lk.Pages.change(d, t, cs, n, a, y, deep), a, y, r), Lk.Pages.parts(d, t, a, y, s)):
  match d cs:
    case 0n Lk.Changes.none{}:
      fair.tree(ws, 0n, t, t, a, y, r, s, h)
    case 1n++e Lk.Changes.none{}:
      fair.tree(ws, 1n+e, t, t, a, y, r, s, h)
    case 0n Lk.Changes.page{+l}:
      leaf.fair(n, Lk.Funcs.edit(l, Lk.Pages.funcs(t)), t, a, y, deep, r, s, ws, h)
    case 0n Lk.Changes.node{_, _}:
      leaf.fair(n, Lk.Funcs.edit(Nil{}, Lk.Pages.funcs(t)), t, a, y, deep, r, s, ws, h)
    case 1n++e Lk.Changes.page{_}:
      +c = {Lk.Changes.none{} : Lk.Changes}
      +b = U32.add(a, U32.shln(1, e))
      +hi = Lk.Pages.change(e, Lk.Pages.hi(t), c, Nat.sub(n, Lk.Pages.half(e)), b, y, deep)
      +w2 = tree(e, Lk.Pages.hi(t), hi, c, b, y, ws)
      node.fair(e, t, Lk.Pages.change(e, Lk.Pages.lo(t), c, n, a, y, deep), hi, c, c, a, y, r, s, ws,
        tree.fair(e, Lk.Pages.lo(t), c, n, a, y, deep, Lk.Pages.parts(e, hi, b, y, r), Lk.Pages.parts(e, Lk.Pages.hi(t), b, y, s), w2,
          tree.fair(e, Lk.Pages.hi(t), c, Nat.sub(n, Lk.Pages.half(e)), b, y, deep, r, s, ws, h)))
    case 1n++e Lk.Changes.node{+cl, +ch}:
      +b = U32.add(a, U32.shln(1, e))
      +hi = Lk.Pages.change(e, Lk.Pages.hi(t), ch, Nat.sub(n, Lk.Pages.half(e)), b, y, deep)
      +w2 = tree(e, Lk.Pages.hi(t), hi, ch, b, y, ws)
      node.fair(e, t, Lk.Pages.change(e, Lk.Pages.lo(t), cl, n, a, y, deep), hi, cl, ch, a, y, r, s, ws,
        tree.fair(e, Lk.Pages.lo(t), cl, n, a, y, deep, Lk.Pages.parts(e, hi, b, y, r), Lk.Pages.parts(e, Lk.Pages.hi(t), b, y, s), w2,
          tree.fair(e, Lk.Pages.hi(t), ch, Nat.sub(n, Lk.Pages.half(e)), b, y, deep, r, s, ws, h)))

# Where a part comes from
# -----------------------

def from.tree(+d: Nat, +t: Lk.Pages, +a: U32, +y: Lk.Layout, +s: Parts(), -ws: Looks(), +q: Lk.Part, h: From(ws, s, q)) -> From(ws, Lk.Pages.parts(d, t, a, y, s), q):
  match h:
    case Inl{k}:
      Inl{k}
    case Inr{i}:
      Inr{in.tree(d, t, a, y, s, q, i)}

def from.more(-ws: Looks(), -s: Parts(), -p: Lk.Part, -q: Lk.Part, h: From(ws, s, q)) -> From(ws, Con{p, s}, q):
  match h:
    case Inl{k}:
      Inl{k}
    case Inr{i}:
      Inr{Inr{i}}

def page.kept(-r: Parts(), +s: Parts(), +p: Lk.Part, -ws: Looks(), +q: Lk.Part, k: In(r, q) -> From(ws, s, q), m: In(Con{p, r}, q)) -> From(ws, Con{p, s}, q):
  match m:
    case Inl{e}:
      Inr{Inl{e}}
    case Inr{i}:
      from.more(ws, s, p, q, k(i))

# the pages t stay as they are
def tree.kept(d: Nat, t: Lk.Pages, +a: U32, +y: Lk.Layout, +r: Parts(), +s: Parts(), -ws: Looks(), +q: Lk.Part, k: In(r, q) -> From(ws, s, q), m: In(Lk.Pages.parts(d, t, a, y, r), q)) -> From(ws, Lk.Pages.parts(d, t, a, y, s), q):
  match d t:
    case 0n Lk.Pages.none{}:
      k(m)
    case 0n Lk.Pages.page{_, +p}:
      page.kept(r, s, Lk.Part{U32.inc(a), Lk.Layout.at(y, a), Lk.Page.slots(p)}, ws, q, k, m)
    case 0n Lk.Pages.node{_, _, _}:
      k(m)
    case 1n+_ Lk.Pages.none{}:
      k(m)
    case 1n+_ Lk.Pages.page{_, +p}:
      page.kept(r, s, Lk.Part{U32.inc(a), Lk.Layout.at(y, a), Lk.Page.slots(p)}, ws, q, k, m)
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      +b = U32.add(a, U32.shln(1, e))
      tree.kept(e, lo, a, y, Lk.Pages.parts(e, hi, b, y, r), Lk.Pages.parts(e, hi, b, y, s), ws, q, i => tree.kept(e, hi, b, y, r, s, ws, q, k, i), m)

def seen.more(-m: Old(), -p: Lk.Part, -ws: Looks(), -s: Parts(), -q: Lk.Part, h: From(ws, s, q)) -> From(Con{Look.at{m, p}, ws}, s, q):
  match h:
    case Inl{k}:
      Inl{Inr{k}}
    case Inr{i}:
      Inr{i}

def seen.page(-m0: Old(), -r: Parts(), +d: Nat, +t: Lk.Pages, +a: U32, +y: Lk.Layout, +s: Parts(), +p: Lk.Part, +ws: Looks(), +q: Lk.Part, k: In(r, q) -> From(ws, s, q), m: In(Con{p, r}, q)) -> From(Con{Look.at{m0, p}, ws}, Lk.Pages.parts(d, t, a, y, s), q):
  match m:
    case Inl{e}:
      Inl{Inl{e}}
    case Inr{i}:
      from.tree(d, t, a, y, s, Con{Look.at{m0, p}, ws}, q, seen.more(m0, p, ws, s, q, k(i)))

def leaf.from(n: Nat, +fs: R.Fns(), +t: Lk.Pages, +a: U32, +y: Lk.Layout, +deep: Nat, +r: Parts(), +s: Parts(), +ws: Looks(), +q: Lk.Part, k: In(r, q) -> From(ws, s, q), m: In(Lk.Pages.parts(0n, Lk.Pages.leaf(n, fs, a, y, deep), a, y, r), q)) ->
  From(page(Lk.Pages.slots(Lk.Pages.leaf(n, fs, a, y, deep)), Lk.Pages.slots(t), U32.inc(a), Lk.Layout.at(y, a), ws), Lk.Pages.parts(0n, t, a, y, s), q):
  match n:
    case 0n:
      from.tree(0n, t, a, y, s, ws, q, k(m))
    case 1n+_:
      seen.page(Lk.Pages.slots(t), r, 0n, t, a, y, s, Lk.Part{U32.inc(a), Lk.Layout.at(y, a), Lk.Page.slots(Lk.Page.of(fs, Lk.Layout.places(y)))}, ws, q, k, m)

def node.old.from(t: Lk.Pages, +e: Nat, +a: U32, +y: Lk.Layout, +s: Parts(), -ws: Looks(), +q: Lk.Part, h: From(ws, Lk.Pages.parts(e, Lk.Pages.lo(t), a, y, Lk.Pages.parts(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, s)), q)) -> From(ws, Lk.Pages.parts(1n+e, t, a, y, s), q):
  match t:
    case Lk.Pages.none{}:
      %none.both(e, a, y, s) : From(ws, _, q)
      h
    case Lk.Pages.page{_, +p}:
      from.more(ws, s, Lk.Part{U32.inc(a), Lk.Layout.at(y, a), Lk.Page.slots(p)}, q, (%none.both(e, a, y, s) : From(ws, _, q); h))
    case Lk.Pages.node{_, _, _}:
      h

def node.from(+e: Nat, +t: Lk.Pages, +l: Lk.Pages, +h: Lk.Pages, +cl: Lk.Changes, +ch: Lk.Changes, +a: U32, +y: Lk.Layout, +r: Parts(), +s: Parts(), +ws: Looks(), +q: Lk.Part,
  x: In(Lk.Pages.parts(e, l, a, y, Lk.Pages.parts(e, h, U32.add(a, U32.shln(1, e)), y, r)), q) -> From(tree(e, Lk.Pages.lo(t), l, cl, a, y, tree(e, Lk.Pages.hi(t), h, ch, U32.add(a, U32.shln(1, e)), y, ws)), Lk.Pages.parts(e, Lk.Pages.lo(t), a, y, Lk.Pages.parts(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, s)), q),
  m: In(Lk.Pages.parts(1n+e, Lk.Pages.pair(l, h), a, y, r), q)) ->
  From(tree(e, Lk.Pages.lo(t), Lk.Pages.lo(Lk.Pages.pair(l, h)), cl, a, y, tree(e, Lk.Pages.hi(t), Lk.Pages.hi(Lk.Pages.pair(l, h)), ch, U32.add(a, U32.shln(1, e)), y, ws)), Lk.Pages.parts(1n+e, t, a, y, s), q):
  %Equal.sym(Lk.Pages, Lk.Pages.lo(Lk.Pages.pair(l, h)), l, R.pair.lo(l, h)) : From(tree(e, Lk.Pages.lo(t), _, cl, a, y, tree(e, Lk.Pages.hi(t), Lk.Pages.hi(Lk.Pages.pair(l, h)), ch, U32.add(a, U32.shln(1, e)), y, ws)), Lk.Pages.parts(1n+e, t, a, y, s), q)
  %Equal.sym(Lk.Pages, Lk.Pages.hi(Lk.Pages.pair(l, h)), h, R.pair.hi(l, h)) : From(tree(e, Lk.Pages.lo(t), l, cl, a, y, tree(e, Lk.Pages.hi(t), _, ch, U32.add(a, U32.shln(1, e)), y, ws)), Lk.Pages.parts(1n+e, t, a, y, s), q)
  node.old.from(t, e, a, y, s, tree(e, Lk.Pages.lo(t), l, cl, a, y, tree(e, Lk.Pages.hi(t), h, ch, U32.add(a, U32.shln(1, e)), y, ws)), q, x((%P.pair.parts(l, h, e, a, y, r) : In(_, q); m)))

# FACT: a part of the pages after some changes has a look, or it was there. k: the same for
# the parts after the pages
def tree.from(d: Nat, +t: Lk.Pages, cs: Lk.Changes, +n: Nat, +a: U32, +y: Lk.Layout, +deep: Nat, +r: Parts(), +s: Parts(), +ws: Looks(), +q: Lk.Part, k: In(r, q) -> From(ws, s, q), m: In(Lk.Pages.parts(d, Lk.Pages.change(d, t, cs, n, a, y, deep), a, y, r), q)) ->
  From(tree(d, t, Lk.Pages.change(d, t, cs, n, a, y, deep), cs, a, y, ws), Lk.Pages.parts(d, t, a, y, s), q):
  match d cs:
    case 0n Lk.Changes.none{}:
      tree.kept(0n, t, a, y, r, s, ws, q, k, m)
    case 1n++e Lk.Changes.none{}:
      tree.kept(1n+e, t, a, y, r, s, ws, q, k, m)
    case 0n Lk.Changes.page{+l}:
      leaf.from(n, Lk.Funcs.edit(l, Lk.Pages.funcs(t)), t, a, y, deep, r, s, ws, q, k, m)
    case 0n Lk.Changes.node{_, _}:
      leaf.from(n, Lk.Funcs.edit(Nil{}, Lk.Pages.funcs(t)), t, a, y, deep, r, s, ws, q, k, m)
    case 1n++e Lk.Changes.page{_}:
      +c = {Lk.Changes.none{} : Lk.Changes}
      +b = U32.add(a, U32.shln(1, e))
      +hi = Lk.Pages.change(e, Lk.Pages.hi(t), c, Nat.sub(n, Lk.Pages.half(e)), b, y, deep)
      +w2 = tree(e, Lk.Pages.hi(t), hi, c, b, y, ws)
      node.from(e, t, Lk.Pages.change(e, Lk.Pages.lo(t), c, n, a, y, deep), hi, c, c, a, y, r, s, ws, q,
        i => tree.from(e, Lk.Pages.lo(t), c, n, a, y, deep, Lk.Pages.parts(e, hi, b, y, r), Lk.Pages.parts(e, Lk.Pages.hi(t), b, y, s), w2, q,
          j => tree.from(e, Lk.Pages.hi(t), c, Nat.sub(n, Lk.Pages.half(e)), b, y, deep, r, s, ws, q, k, j), i), m)
    case 1n++e Lk.Changes.node{+cl, +ch}:
      +b = U32.add(a, U32.shln(1, e))
      +hi = Lk.Pages.change(e, Lk.Pages.hi(t), ch, Nat.sub(n, Lk.Pages.half(e)), b, y, deep)
      +w2 = tree(e, Lk.Pages.hi(t), hi, ch, b, y, ws)
      node.from(e, t, Lk.Pages.change(e, Lk.Pages.lo(t), cl, n, a, y, deep), hi, cl, ch, a, y, r, s, ws, q,
        i => tree.from(e, Lk.Pages.lo(t), cl, n, a, y, deep, Lk.Pages.parts(e, hi, b, y, r), Lk.Pages.parts(e, Lk.Pages.hi(t), b, y, s), w2, q,
          j => tree.from(e, Lk.Pages.hi(t), ch, Nat.sub(n, Lk.Pages.half(e)), b, y, deep, r, s, ws, q, k, j), i), m)
