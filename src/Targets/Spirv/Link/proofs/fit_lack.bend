# A first link lacks no slot
# ==========================
#
# Each call of a piece goes to a slot of the row, or has the word 0 when no function has its name. So the test of the slots
# never refuses a first link.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/place_names.bend as Pn
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./edit.bend as J
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_moved.bend as M
import ./first_slots.bend as S
import ./pieces.bend as P
import ./slot_sums.bend as Su
import ./trail.bend as Tr

def Tree() -> Data:
  Ed.Bodies.Tree()

# The tree of slots
# -----------------

# no function of t lacks a slot of bs
def Clean(t: Tree(), +bs: Tree(), +ps: Pl.Places) -> Data:
  match t:
    case Bt.MonTree.none{}:
      Unit
    case Bt.MonTree.leaf{s}:
      {Ed.Body.lack(Ed.Slot.body(s), bs, ps) == False{} : Bool}
    case Bt.MonTree.node{_, lo, hi}:
      K.P2(Clean(lo, bs, ps), Clean(hi, bs, ps))

def clean.lack(t: Tree(), +bs: Tree(), +ps: Pl.Places, h: Clean(t, bs, ps)) -> {Ed.Tree.lack.go(t, False{}, bs, ps) == False{} : Bool}:
  match t h:
    case Bt.MonTree.none{} _:
      {==}
    case Bt.MonTree.leaf{+s} e:
      e
    case Bt.MonTree.node{_, +lo, +hi} Tuple{a, b}:
      %Equal.sym(Bool, Ed.Tree.lack.go(lo, False{}, bs, ps), False{}, clean.lack(lo, bs, ps, a)) : {Ed.Tree.lack.go(hi, _, bs, ps) == False{} : Bool}
      clean.lack(hi, bs, ps, b)

def clean.put(d: Nat, w: Word(d), +s: Ed.Slot, t: Tree(), +bs: Tree(), +ps: Pl.Places, +e: {Ed.Body.lack(Ed.Slot.body(s), bs, ps) == False{} : Bool}, h: Clean(t, bs, ps)) -> Clean(Su.Put(d, w, s, t), bs, ps):
  match d w t h:
    case 0n WNil{} _ _:
      e
    case 1n++p WCon{False{}, +r} Bt.MonTree.none{} _:
      (clean.put(p, r, s, Bt.MonTree.none{}, bs, ps, e, Unit{}), Unit{})
    case 1n++p WCon{True{}, +r} Bt.MonTree.none{} _:
      (Unit{}, clean.put(p, r, s, Bt.MonTree.none{}, bs, ps, e, Unit{}))
    case 1n++p WCon{False{}, +r} Bt.MonTree.leaf{_} _:
      (clean.put(p, r, s, Bt.MonTree.none{}, bs, ps, e, Unit{}), Unit{})
    case 1n++p WCon{True{}, +r} Bt.MonTree.leaf{_} _:
      (Unit{}, clean.put(p, r, s, Bt.MonTree.none{}, bs, ps, e, Unit{}))
    case 1n++p WCon{False{}, +r} Bt.MonTree.node{_, +lo, +hi} Tuple{a, b}:
      (clean.put(p, r, s, lo, bs, ps, e, a), b)
    case 1n++p WCon{True{}, +r} Bt.MonTree.node{_, +lo, +hi} Tuple{a, b}:
      (a, clean.put(p, r, s, hi, bs, ps, e, b))

def clean.set(k: U32, +b: Cd.Body, +t: Tree(), +bs: Tree(), +ps: Pl.Places, +e: {Ed.Body.lack(Some{b}, bs, ps) == False{} : Bool}, h: Clean(t, bs, ps)) -> Clean(Ed.Bodies.set.u32(t, k, Some{b}), bs, ps):
  match k:
    case U32{+w}:
      clean.put(32n, w, Ed.Slot.of(Some{b}), t, bs, ps, e, h)

# Pieces
# ------

def Good(ws: P.Ws(), +names: R.Names(), +bs: Tree(), +ps: Pl.Places) -> Data:
  {Ed.Words.lack(Rl.Fragment.words(ws, names), False{}, bs, ps) == False{} : Bool}

def Fine(xs: P.Fs(), +names: R.Names(), +bs: Tree(), +ps: Pl.Places) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Rl.Fragment{_, _, _, ws}, rest}:
      K.P2(Good(ws, names, bs, ps), Fine(rest, names, bs, ps))

def tree.clean(xs: P.Fs(), +i: Nat, +names: R.Names(), +t: Tree(), +bs: Tree(), +ps: Pl.Places, h: Clean(t, bs, ps), f: Fine(xs, names, bs, ps)) -> Clean(S.Tree(xs, i, names, t), bs, ps):
  match xs f:
    case Nil{} _:
      h
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{e, more}:
      +b = S.Slot.body(Rl.Fragment{j, w, top, ws}, names)
      tree.clean(rest, 1n+i, names, Ed.Bodies.set(t, i, Some{b}), bs, ps, clean.set(U32.from_nat(i), b, t, bs, ps, e, h), more)

def fine.app(xs: P.Fs(), +ys: P.Fs(), +names: R.Names(), +bs: Tree(), +ps: Pl.Places, a: Fine(xs, names, bs, ps), b: Fine(ys, names, bs, ps)) -> Fine(K.app(Rl.Fragment, xs, ys), names, bs, ps):
  match xs a:
    case Nil{} _:
      b
    case Con{Rl.Fragment{_, _, _, _}, +rest} Tuple{e, more}:
      (e, fine.app(rest, ys, names, bs, ps, more, b))

def plain.lack(ws: P.Ws(), +bs: Tree(), +ps: Pl.Places, h: L.Plain(ws)) -> {Ed.Words.lack(ws, False{}, bs, ps) == False{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest}:
      K.ff({Ed.Words.lack(Con{Cd.Word32.fn{f}, rest}, False{}, bs, ps) == False{} : Bool}, h)
    case Con{Cd.Word32.k{_}, +rest}:
      plain.lack(rest, bs, ps, h)
    case Con{Cd.Word32.label{_}, +rest}:
      plain.lack(rest, bs, ps, h)
    case Con{Cd.Word32.high{_, _}, +rest}:
      plain.lack(rest, bs, ps, h)

def plain.good(+ws: P.Ws(), +names: R.Names(), +bs: Tree(), +ps: Pl.Places, +h: L.Plain(ws)) -> Good(ws, names, bs, ps):
  %Equal.sym(P.Ws(), Rl.Fragment.words(ws, names), ws, L.plain.words(ws, names, h)) : {Ed.Words.lack(_, False{}, bs, ps) == False{} : Bool}
  plain.lack(ws, bs, ps, h)

def empties.fine(n: Nat, +i: Nat, +names: R.Names(), +bs: Tree(), +ps: Pl.Places) -> Fine(P.Empties(n, i), names, bs, ps):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      ({==}, empties.fine(p, 1n+i, names, bs, ps))

# The slot of an index
# --------------------

# the names from i on leave the slot k as it is
def slot.keep(xs: P.Fs(), +i: Nat, +k: Nat, +ps: Pl.Places, +n: Nat, +small: P.Small(n), f: P.Fit(xs, i, n), +lt: {Nat.is_lt(k, i) == True{} : Bool}) ->
  {Pl.Places.slot(Pl.Places.adds(S.Parts(xs), ps), S.Key(k)) == Pl.Places.slot(ps, S.Key(k)) : Maybe<&2, Nat>}:
  match xs f:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+j, +w, _, _}, +rest} Tuple{+q, +more}:
      +v = U32.from_nat(w)
      +ps1 = Pl.Places.add(ps, S.Key(i), v)
      +kle = K.lt.weak(i, n, K.le.lt(i, n, P.fit.le(rest, 1n+i, n, more)))
      +nek = S.key.ne(k, i, n, small, lt, kle)
      %Equal.sym(Nat, j, i, q) : {Pl.Places.slot(Pl.Places.adds(S.Parts(rest), Pl.Places.add(ps, S.Key(_), v)), S.Key(k)) == Pl.Places.slot(ps, S.Key(k)) : Maybe<&2, Nat>}
      Equal.trans(Maybe<&2, Nat>, Pl.Places.slot(Pl.Places.adds(S.Parts(rest), ps1), S.Key(k)), Pl.Places.slot(ps1, S.Key(k)), Pl.Places.slot(ps, S.Key(k)),
        slot.keep(rest, 1n+i, k, ps1, n, small, more, K.lt.succ(k, i, lt)), S.slot.other(ps, S.Key(k), S.Key(i), v, Np.name.sym(S.Key(i), S.Key(k), nek)))

def slot.new(ps: Pl.Places, +key: S.Name(), +w: U32) -> {Pl.Places.slot(Pl.Places.add(ps, key, w), key) == Some{Ed.Places.count(ps)} : Maybe<&2, Nat>}:
  match ps:
    case Pl.Places{+ks, +t}:
      Np.get.same(Nat, key, Some{Pl.Sums.count(t)}, ks)

def Found(+k: Nat, +ps: Pl.Places, +bs: Tree()) -> Data:
  {Ed.Slot.lack(Pl.Places.slot(ps, S.Key(k)), bs) == False{} : Bool}

# the slot d after i
def found(xs: P.Fs(), d: Nat, +i: Nat, +names: R.Names(), +ps: Pl.Places, +bs: Tree(), +n: Nat, +small: P.Small(n), f: P.Fit(xs, i, n), +idx: Tr.Indexed(ps), +ec: {Ed.Places.count(ps) == i : Nat},
  +lt: {Nat.is_lt(d, R.Len(xs)) == True{} : Bool}) -> Found(Nat.add(d, i), Pl.Places.adds(S.Parts(xs), ps), S.Tree(xs, i, names, bs)):
  match xs d f:
    case Nil{} +e _:
      K.lt.zero(Found(Nat.add(e, i), ps, bs), e, lt)
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} 0n Tuple{+q, +more}:
      +v = U32.from_nat(w)
      +b = S.Slot.body(Rl.Fragment{j, w, top, ws}, names)
      +ps1 = Pl.Places.add(ps, S.Key(i), v)
      +bs1 = Ed.Bodies.set(bs, i, Some{b})
      +t = S.Tree(rest, 1n+i, names, bs1)
      %Equal.sym(Nat, j, i, q) : {Ed.Slot.lack(Pl.Places.slot(Pl.Places.adds(S.Parts(rest), Pl.Places.add(ps, S.Key(_), v)), S.Key(i)), t) == False{} : Bool}
      %Equal.sym(Maybe<&2, Nat>, Pl.Places.slot(Pl.Places.adds(S.Parts(rest), ps1), S.Key(i)), Pl.Places.slot(ps1, S.Key(i)), slot.keep(rest, 1n+i, i, ps1, n, small, more, K.lt.next(i))) :
        {Ed.Slot.lack(_, t) == False{} : Bool}
      %Equal.sym(Maybe<&2, Nat>, Pl.Places.slot(ps1, S.Key(i)), Some{Ed.Places.count(ps)}, slot.new(ps, S.Key(i), v)) : {Ed.Slot.lack(_, t) == False{} : Bool}
      %Equal.sym(Nat, Ed.Places.count(ps), i, ec) : {Maybe.is_none(&2, Cd.Body, Ed.Bodies.get(t, _)) == False{} : Bool}
      %Equal.sym(Maybe<&2, Cd.Body>, Ed.Bodies.get(t, i), Some{b}, Equal.trans(Maybe<&2, Cd.Body>, Ed.Bodies.get(t, i), Ed.Bodies.get(bs1, i), Some{b},
        S.tree.other(rest, 1n+i, i, names, bs1, n, small, more, K.lt.next(i)), J.bodies.get.set(bs, i, Some{b}))) : {Maybe.is_none(&2, Cd.Body, _) == False{} : Bool}
      {==}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} 1n++e Tuple{+q, +more}:
      +v = U32.from_nat(w)
      +b = S.Slot.body(Rl.Fragment{j, w, top, ws}, names)
      +ps1 = Pl.Places.add(ps, S.Key(i), v)
      +bs1 = Ed.Bodies.set(bs, i, Some{b})
      %Equal.sym(Nat, j, i, q) : Found(1n+Nat.add(e, i), Pl.Places.adds(S.Parts(rest), Pl.Places.add(ps, S.Key(_), v)), S.Tree(rest, 1n+i, names, bs1))
      %K.add.succ(e, i) : Found(_, Pl.Places.adds(S.Parts(rest), ps1), S.Tree(rest, 1n+i, names, bs1))
      found(rest, e, 1n+i, names, ps1, bs1, n, small, more, Tr.indexed.add(ps, S.Key(i), v, idx),
        Equal.trans(Nat, Ed.Places.count(ps1), 1n+Ed.Places.count(ps), 1n+i, Tr.count.add(ps, S.Key(i), v, idx), Equal.cong(Nat, Nat, x => 1n+x, Ed.Places.count(ps), i, ec)), lt)

# The indexes of the names
# ------------------------

def below.more(m: Maybe<&2, Nat>, +i: Nat, +p: Nat, h: Pn.Below(m, i)) -> Pn.Below(m, Nat.add(p, i)):
  match m:
    case None{}:
      Unit{}
    case Some{+j}:
      K.lt.le.lt(j, i, Nat.add(p, i), h, K.le.right(p, i))

def below.set(b: Bool, +q: S.Name(), +key: S.Name(), +names: R.Names(), +i: Nat, +p: Nat, +e: {Sd.Name.is_eq(q, key) == b : Bool}, +lt: {Nat.is_lt(i, Nat.add(p, i)) == True{} : Bool}, h: Pn.Below(Nm.Trie.get(Nat, q, names), i)) ->
  Pn.Below(Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, key, Some{i}, names)), Nat.add(p, i)):
  match b:
    case True{}:
      %Equal.sym(S.Name(), q, key, Np.name.eq(q, key, e)) : Pn.Below(Nm.Trie.get(Nat, _, Nm.Trie.set(Nat, key, Some{i}, names)), Nat.add(p, i))
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, key, Nm.Trie.set(Nat, key, Some{i}, names)), Some{i}, Np.get.same(Nat, key, Some{i}, names)) : Pn.Below(_, Nat.add(p, i))
      lt
    case False{}:
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, key, Some{i}, names)), Nm.Trie.get(Nat, q, names), Np.get.other(Nat, q, key, Some{i}, names, e)) : Pn.Below(_, Nat.add(p, i))
      below.more(Nm.Trie.get(Nat, q, names), i, p, h)

# each name of a row has an index of the row
def named.below(cs: R.Cells(), +i: Nat, +n: Nat, +r: R.Row(cs, i, n), +names: R.Names(), +q: S.Name(), h: Pn.Below(Nm.Trie.get(Nat, q, names), i)) -> Pn.Below(Nm.Trie.get(Nat, q, R.Named(cs, names)), n):
  match cs:
    case Nil{}:
      %r : Pn.Below(Nm.Trie.get(Nat, q, names), _)
      h
    case Con{Rl.Cell{+j, +w, +p, Some{Cd.Body{+f, +k, +m, +ws}}}, +rest}:
      +c : Rl.Cell = Rl.Cell{j, w, p, Some{Cd.Body{f, k, m, ws}}}
      +key = Lk.Fn.key(f)
      +lt = Sa.lt.add.if(p, i, K.lt.le.lt(0n, R.Least(c), p, Sa.least.pos(c), R.row.least(c, rest, i, n, r)))
      named.below(rest, Nat.add(p, i), n, R.row.rest(c, rest, i, n, r), Nm.Trie.set(Nat, key, Some{j}, names), q,
        (%Equal.sym(Nat, j, i, R.row.index(c, rest, i, n, r)) : Pn.Below(Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, key, Some{_}, names)), Nat.add(p, i));
          below.set(Sd.Name.is_eq(q, key), q, key, names, i, p, {==}, lt, h)))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      +c : Rl.Cell = Rl.Cell{j, w, p, None{}}
      named.below(rest, Nat.add(p, i), n, R.row.rest(c, rest, i, n, r), names, q, below.more(Nm.Trie.get(Nat, q, names), i, p, h))

# Calls
# -----

# a piece that is a call of the slot m
def site.if(m: Maybe<&2, Nat>, +cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), h: Pn.Below(m, n)) -> {Ed.Words.lack([Rl.Fragment.target(m)], False{}, M.Slots(cs), Sa.Slots.places(cs)) == False{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      %K.add.zero(j) : Found(_, Sa.Slots.places(cs), M.Slots(cs))
      found(R.Frags(cs), j, 0n, Sa.Names.of(cs), Pl.Places.none(), Bt.MonTree.none{}, n, M.good.small(cs, n, g), M.good.fit(cs, n, g), Tr.indexed.none(), {==},
        (%Equal.sym(Nat, R.Len(R.Frags(cs)), n, M.len.count(cs, n, g)) : {Nat.is_lt(j, _) == True{} : Bool}; h))

def site.good(+f: Nt.Fn, +cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) -> Good([Cd.Word32.fn{f}], Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs)):
  +key = Lk.Fn.key(f)
  site.if(Nm.Trie.get(Nat, key, Sa.Names.of(cs)), cs, n, g, named.below(cs, 0n, n, M.good.row(cs, n, g), Nm.Trie.empty{}, key, Unit{}))

def split.fine(ws: P.Ws(), +rev: P.Ws(), +j: Nat, +w: Nat, +k: Nat, +pad: Nat, +u: Nat, +cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +h: L.Plain(rev)) ->
  Fine(P.Split(ws, rev, j, w, k, pad, u), Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs)):
  match ws:
    case Nil{}:
      (plain.good(K.rev(Cd.Word32, rev, L.Pad(pad)), Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs), L.plain.rev(rev, L.Pad(pad), h, L.plain.pad(pad))),
        empties.fine(u, 1n+j, Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs)))
    case Con{Cd.Word32.fn{+f}, +rest}:
      (plain.good(K.rev(Cd.Word32, rev, Nil{}), Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs), L.plain.rev(rev, Nil{}, h, Unit{})),
        (site.good(f, cs, n, g), split.fine(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u, cs, n, g, Unit{})))
    case Con{Cd.Word32.k{+x}, +rest}:
      split.fine(rest, Con{Cd.Word32.k{x}, rev}, j, w, k, pad, u, cs, n, g, h)
    case Con{Cd.Word32.label{+x}, +rest}:
      split.fine(rest, Con{Cd.Word32.label{x}, rev}, j, w, k, pad, u, cs, n, g, h)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      split.fine(rest, Con{Cd.Word32.high{x, a}, rev}, j, w, k, pad, u, cs, n, g, h)

def cells.fine(ds: R.Cells(), +cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) -> Fine(R.Frags(ds), Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Rl.Cell{+j, +w, +p, Some{Cd.Body{+f, +k, +m, +ws}}}, +rest}:
      fine.app(R.Frags.cell(Rl.Cell{j, w, p, Some{Cd.Body{f, k, m, ws}}}), R.Frags(rest), Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs),
        split.fine(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(m)), Nat.sub(p, Rl.Pieces.count(ws, 1n)), cs, n, g, Unit{}), cells.fine(rest, cs, n, g))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      fine.app(R.Frags.cell(Rl.Cell{j, w, p, None{}}), R.Frags(rest), Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs),
        (plain.good(L.Pad(w), Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs), L.plain.pad(w)), empties.fine(Nat.sub(p, 1n), 1n+j, Sa.Names.of(cs), M.Slots(cs), Sa.Slots.places(cs))), cells.fine(rest, cs, n, g))

# FACT: the slots of a row lack none
def row.lack(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) -> {Ed.Tree.lack(M.Slots(cs), Sa.Slots.places(cs)) == False{} : Bool}:
  clean.lack(M.Slots(cs), M.Slots(cs), Sa.Slots.places(cs),
    tree.clean(R.Frags(cs), 0n, Sa.Names.of(cs), Bt.MonTree.none{}, M.Slots(cs), Sa.Slots.places(cs), Unit{}, cells.fine(cs, cs, n, g)))
