# The trees of the relocating linker
# ==================================
#
# A merge with the sites of the callers keeps each piece that the linker wrote already. A table
# without holes has no hole after one more function either, so the first link puts each function
# after the one before it.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./pieces.bend as P

def Tree() -> Data:
  Bt.BitTree<Rl.Fragment>

def Wf(+t: Tree()) -> Data:
  {Btp.Wf(Rl.Fragment, t, Nu.n32()) == True{} : Bool}

def Merge(a: Tree(), b: Tree()) -> Tree():
  Bt.BitTree.merge(~Rl.Fragment, ~(x => y => x), a, b)

def wf.set32(k: U32, +x: Rl.Fragment, +t: Tree(), +h: Wf(t)) -> Wf(Bt.BitTree.set32(Rl.Fragment, t, k, x)):
  match k:
    case U32{+w}:
      Btp.wf.set(Rl.Fragment, Nu.n32(), w, x, t, h)

def wf.put(x: Rl.Fragment, +t: Tree(), +h: Wf(t)) -> Wf(P.Put(x, t)):
  match x:
    case Rl.Fragment{+i, +n, +top, +ws}:
      wf.set32(U32.from_nat(i), Rl.Fragment{i, n, top, ws}, t, h)

def wf.puts(xs: P.Fs(), +t: Tree(), +h: Wf(t)) -> Wf(P.Puts(xs, t)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      wf.puts(rest, P.Put(x, t), wf.put(x, t, h))

def wf.merge(+a: Tree(), +b: Tree(), +ha: Wf(a), +hb: Wf(b)) -> Wf(Merge(a, b)):
  Btp.wf.merge(~Rl.Fragment, ~(x => y => x), Nu.n32(), a, b, ha, hb)

# the first of two pieces at one index stays
def first.some(b: Maybe<&2, Rl.Fragment>, +x: Rl.Fragment) -> {Btp.Maybe.merge(~Rl.Fragment, ~(x => y => x), Some{x}, b) == Some{x} : Maybe<&2, Rl.Fragment>}:
  match b:
    case None{}:
      {==}
    case Some{_}:
      {==}

def merge.at(k: U32, +a: Tree(), +b: Tree(), +ha: Wf(a), +hb: Wf(b), +x: Rl.Fragment, e: {Bt.BitTree.get32(Rl.Fragment, a, k) == Some{x} : Maybe<&2, Rl.Fragment>}) ->
  {Bt.BitTree.get32(Rl.Fragment, Merge(a, b), k) == Some{x} : Maybe<&2, Rl.Fragment>}:
  match k:
    case U32{+w}:
      +ga = Bt.BitTree.get(Rl.Fragment, Nu.n32(), w, a)
      +gb = Bt.BitTree.get(Rl.Fragment, Nu.n32(), w, b)
      %Equal.sym(Maybe<&2, Rl.Fragment>, Bt.BitTree.get(Rl.Fragment, Nu.n32(), w, Merge(a, b)), Btp.Maybe.merge(~Rl.Fragment, ~(x => y => x), ga, gb),
        Btp.get.merge(~Rl.Fragment, ~(x => y => x), Nu.n32(), w, a, b, ha, hb)) : {_ == Some{x} : Maybe<&2, Rl.Fragment>}
      %Equal.sym(Maybe<&2, Rl.Fragment>, ga, Some{x}, e) : {Btp.Maybe.merge(~Rl.Fragment, ~(x => y => x), _, gb) == Some{x} : Maybe<&2, Rl.Fragment>}
      first.some(gb, x)

def merge.holds(xs: P.Fs(), +a: Tree(), +b: Tree(), +i: Nat, +ha: Wf(a), +hb: Wf(b), h: P.Holds(a, i, xs)) -> P.Holds(Merge(a, b), i, xs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{+e, +more}:
      (merge.at(U32.from_nat(i), a, b, ha, hb, x, e), merge.holds(rest, a, b, 1n+i, ha, hb, more))

# Tables without holes
# --------------------

def Size.gap(s: Rl.Size) -> Nat:
  match s:
    case Rl.Size{gap, _, _, _}:
      gap

def NoGap(t: Rl.Table()) -> Data:
  match t:
    case Bt.MonTree.none{}:
      Unit
    case Bt.MonTree.leaf{c}:
      {Size.gap(Rl.Cell.size(c)) == 0n : Nat}
    case Bt.MonTree.node{m, lo, hi}:
      K.P2({Size.gap(m) == 0n : Nat}, K.P2(NoGap(lo), NoGap(hi)))

def no_gap.size(t: Rl.Table(), h: NoGap(t)) -> {Size.gap(Rl.Table.size(t)) == 0n : Nat}:
  match t h:
    case Bt.MonTree.none{} _:
      {==}
    case Bt.MonTree.leaf{_} e:
      e
    case Bt.MonTree.node{_, _, _} Tuple{e, _}:
      e

def join.gap(a: Rl.Size, b: Rl.Size, ea: {Size.gap(a) == 0n : Nat}, eb: {Size.gap(b) == 0n : Nat}) -> {Size.gap(Rl.Size.join(a, b)) == 0n : Nat}:
  match a b:
    case Rl.Size{+g, _, _, _} Rl.Size{+h, _, _, _}:
      %Equal.sym(Nat, g, 0n, ea) : {Nat.max(_, h) == 0n : Nat}
      %Equal.sym(Nat, h, 0n, eb) : {Nat.max(0n, _) == 0n : Nat}
      {==}

def no_gap.join(+lo: Rl.Table(), +hi: Rl.Table(), +a: NoGap(lo), +b: NoGap(hi)) ->
  NoGap(Bt.MonTree.join(~Rl.Size, ~Rl.Cell, ~Rl.Size{0n, 0n, 0n, 8n}, ~Rl.Cell.size, ~Rl.Size.join, lo, hi)):
  (join.gap(Rl.Table.size(lo), Rl.Table.size(hi), no_gap.size(lo, a), no_gap.size(hi, b)), (a, b))

def no_gap.lo(-m: Rl.Size, -lo: Rl.Table(), -hi: Rl.Table(), h: NoGap(Bt.MonTree.node{m, lo, hi})) -> NoGap(lo):
  K.p2.fst(NoGap(lo), NoGap(hi), K.p2.snd({Size.gap(m) == 0n : Nat}, K.P2(NoGap(lo), NoGap(hi)), h))

def no_gap.hi(-m: Rl.Size, -lo: Rl.Table(), -hi: Rl.Table(), h: NoGap(Bt.MonTree.node{m, lo, hi})) -> NoGap(hi):
  K.p2.snd(NoGap(lo), NoGap(hi), K.p2.snd({Size.gap(m) == 0n : Nat}, K.P2(NoGap(lo), NoGap(hi)), h))

def Table.put(d: Nat, w: Word(d), c: Rl.Cell, t: Rl.Table()) -> Rl.Table():
  Bt.MonTree.set(~Rl.Size, ~Rl.Cell, ~Rl.Size{0n, 0n, 0n, 8n}, ~Rl.Cell.size, ~Rl.Size.join, d, w, c, t)

def no_gap.set(d: Nat, w: Word(d), +c: Rl.Cell, t: Rl.Table(), +e: {Size.gap(Rl.Cell.size(c)) == 0n : Nat}, +h: NoGap(t)) -> NoGap(Table.put(d, w, c, t)):
  match d w t:
    case 0n WNil{} _:
      e
    case 1n++p WCon{False{}, +r} Bt.MonTree.none{}:
      no_gap.join(Table.put(p, r, c, Bt.MonTree.none{}), Bt.MonTree.none{}, no_gap.set(p, r, c, Bt.MonTree.none{}, e, Unit{}), Unit{})
    case 1n++p WCon{True{}, +r} Bt.MonTree.none{}:
      no_gap.join(Bt.MonTree.none{}, Table.put(p, r, c, Bt.MonTree.none{}), Unit{}, no_gap.set(p, r, c, Bt.MonTree.none{}, e, Unit{}))
    case 1n++p WCon{False{}, +r} Bt.MonTree.leaf{_}:
      no_gap.join(Table.put(p, r, c, Bt.MonTree.none{}), Bt.MonTree.none{}, no_gap.set(p, r, c, Bt.MonTree.none{}, e, Unit{}), Unit{})
    case 1n++p WCon{True{}, +r} Bt.MonTree.leaf{_}:
      no_gap.join(Bt.MonTree.none{}, Table.put(p, r, c, Bt.MonTree.none{}), Unit{}, no_gap.set(p, r, c, Bt.MonTree.none{}, e, Unit{}))
    case 1n++p WCon{False{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      +a = no_gap.lo(m, lo, hi, h)
      +b = no_gap.hi(m, lo, hi, h)
      no_gap.join(Table.put(p, r, c, lo), hi, no_gap.set(p, r, c, lo, e, a), b)
    case 1n++p WCon{True{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      +a = no_gap.lo(m, lo, hi, h)
      +b = no_gap.hi(m, lo, hi, h)
      no_gap.join(lo, Table.put(p, r, c, hi), a, no_gap.set(p, r, c, hi, e, b))

def no_gap.set32(i: U32, +c: Rl.Cell, +t: Rl.Table(), +e: {Size.gap(Rl.Cell.size(c)) == 0n : Nat}, h: NoGap(t)) -> NoGap(Rl.Table.set.u32(t, i, c)):
  match i:
    case U32{+w}:
      no_gap.set(Nu.n32(), w, c, t, e, h)

def max.one(n: Nat) -> {Nat.is_le(Nat.max(1n, n), 0n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def size.no_room(s: Rl.Size, +n: Nat, e: {Size.gap(s) == 0n : Nat}) -> {Rl.Size.room(s, n) == False{} : Bool}:
  match s:
    case Rl.Size{+g, _, _, _}:
      %Equal.sym(Nat, g, 0n, e) : {Nat.is_le(Nat.max(1n, n), _) == False{} : Bool}
      max.one(n)

# no function fits before the end
def no_gap.room(+t: Rl.Table(), +n: Nat, h: NoGap(t)) -> {Rl.Size.room(Rl.Table.size(t), n) == False{} : Bool}:
  size.no_room(Rl.Table.size(t), n, no_gap.size(t, h))

# The sites of all callers
# ------------------------

def Name() -> Data:
  List<&2, Word(8n)>

def WfAt(m: Maybe<&2, Tree()>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+t}:
      Wf(t)

# each tree of sites is well formed
def Sites(cs: Rl.Callers()) -> Data:
  match cs:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, _, v, lo, hi}:
      K.P2(WfAt(v), K.P2(Sites(lo), Sites(hi)))

def sites.v(-i: U32, -j: Name(), -v: Maybe<&2, Tree()>, -lo: Rl.Callers(), -hi: Rl.Callers(), h: Sites(Nm.Trie.node{i, j, v, lo, hi})) -> WfAt(v):
  K.p2.fst(WfAt(v), K.P2(Sites(lo), Sites(hi)), h)

def sites.lo(-i: U32, -j: Name(), -v: Maybe<&2, Tree()>, -lo: Rl.Callers(), -hi: Rl.Callers(), h: Sites(Nm.Trie.node{i, j, v, lo, hi})) -> Sites(lo):
  K.p2.fst(Sites(lo), Sites(hi), K.p2.snd(WfAt(v), K.P2(Sites(lo), Sites(hi)), h))

def sites.hi(-i: U32, -j: Name(), -v: Maybe<&2, Tree()>, -lo: Rl.Callers(), -hi: Rl.Callers(), h: Sites(Nm.Trie.node{i, j, v, lo, hi})) -> Sites(hi):
  K.p2.snd(Sites(lo), Sites(hi), K.p2.snd(WfAt(v), K.P2(Sites(lo), Sites(hi)), h))

def find.if(has: Bool, zero: Bool, -v: Maybe<&2, Tree()>, -lo: Maybe<&2, Tree()>, -hi: Maybe<&2, Tree()>, a: WfAt(v), b: WfAt(lo), c: WfAt(hi)) ->
  WfAt(Nm.Find.if(Tree(), has, zero, v, u => lo, u => hi)):
  match has zero:
    case True{} _:
      a
    case False{} True{}:
      b
    case False{} False{}:
      c

def sites.find(t: Rl.Callers(), +b: U32, +h: U32, +k: Name(), +w: Sites(t)) -> WfAt(Nm.Trie.find(Tree(), t, b, h, k)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(Tree(), lo, U32.shr(b), h, k), Nm.Trie.find(Tree(), hi, U32.shr(b), h, k),
        sites.v(i, j, v, lo, hi, w), sites.find(lo, U32.shr(b), h, k, sites.lo(i, j, v, lo, hi, w)), sites.find(hi, U32.shr(b), h, k, sites.hi(i, j, v, lo, hi, w)))

def put.if(has: Bool, zero: Bool, -a: Rl.Callers(), -b: Rl.Callers(), -c: Rl.Callers(), x: Sites(a), y: Sites(b), z: Sites(c)) ->
  Sites(Nm.Put.if(Tree(), has, zero, u => a, u => b, u => c)):
  match has zero:
    case True{} _:
      x
    case False{} True{}:
      y
    case False{} False{}:
      z

def sites.put(t: Rl.Callers(), +b: U32, +h: U32, +k: Name(), +v: Maybe<&2, Tree()>, +w: Sites(t), +e: WfAt(v)) -> Sites(Nm.Trie.put(Tree(), t, b, h, k, v)):
  match t:
    case Nm.Trie.empty{}:
      (e, (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      +next = U32.shr(b)
      +wu = sites.v(i, j, u, lo, hi, w)
      +wl = sites.lo(i, j, u, lo, hi, w)
      +wh = sites.hi(i, j, u, lo, hi, w)
      put.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), Nm.Trie.node{i, j, v, lo, hi}, Nm.Trie.node{i, j, u, Nm.Trie.put(Tree(), lo, next, h, k, v), hi},
        Nm.Trie.node{i, j, u, lo, Nm.Trie.put(Tree(), hi, next, h, k, v)},
        (e, (wl, wh)), (wu, (sites.put(lo, next, h, k, v, wl, e), wh)), (wu, (wl, sites.put(hi, next, h, k, v, wh, e))))

def sites.set(+k: Name(), +v: Maybe<&2, Tree()>, +t: Rl.Callers(), +w: Sites(t), +e: WfAt(v)) -> Sites(Nm.Trie.set(Tree(), k, v, t)):
  sites.put(t, Nm.Name.hash(k), Nm.Name.hash(k), k, v, w, e)

def wf.default(m: Maybe<&2, Tree()>, w: WfAt(m)) -> Wf(Maybe.default(&2, Tree(), m, Bt.BitTree.none{})):
  match m:
    case None{}:
      {==}
    case Some{_}:
      w

def sites.get(+cs: Rl.Callers(), +k: Name(), w: Sites(cs)) -> Wf(Rl.Callers.get(cs, k)):
  match cs:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      +t : Rl.Callers() = Nm.Trie.node{i, j, v, lo, hi}
      wf.default(Nm.Trie.find(Tree(), t, Nm.Name.hash(k), Nm.Name.hash(k), k), sites.find(t, Nm.Name.hash(k), Nm.Name.hash(k), k, w))

def Writes.callers(w: Rl.Writes) -> Rl.Callers():
  match w:
    case Rl.Writes{cs, _}:
      cs

# the sites of one more function
def sites.words(ws: P.Ws(), +rev: P.Ws(), +j: Nat, +width: Nat, +top: Nat, +padding: Nat, +unused: Nat, +cs: Rl.Callers(), +t: Rl.Changes(), +w: Sites(cs)) ->
  Sites(Writes.callers(Rl.Writes.words(ws, rev, j, width, top, padding, unused, Rl.Writes{cs, t}))):
  match ws:
    case Nil{}:
      w
    case Con{Cd.Word32.fn{+f}, +rest}:
      +k = Lk.Fn.key(f)
      +site : Rl.Fragment = Rl.Fragment{1n+j, 0n, 0n, [Cd.Word32.fn{f}]}
      +run = Rl.Changes.set(t, j, width, top, List.reverse(&2, Cd.Word32, rev))
      +i = U32.from_nat(1n+j)
      +more = Bt.BitTree.set32(Rl.Fragment, Rl.Callers.get(cs, k), i, site)
      sites.words(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused, Nm.Trie.set(Tree(), k, Some{more}, cs), Bt.BitTree.set32(Rl.Fragment, run, i, site),
        sites.set(k, Some{more}, cs, w, wf.set32(i, site, Rl.Callers.get(cs, k), sites.get(cs, k, w))))
    case Con{Cd.Word32.k{+x}, +rest}:
      sites.words(rest, Con{Cd.Word32.k{x}, rev}, j, width, top, padding, unused, cs, t, w)
    case Con{Cd.Word32.label{+x}, +rest}:
      sites.words(rest, Con{Cd.Word32.label{x}, rev}, j, width, top, padding, unused, cs, t, w)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      sites.words(rest, Con{Cd.Word32.high{x, a}, rev}, j, width, top, padding, unused, cs, t, w)
