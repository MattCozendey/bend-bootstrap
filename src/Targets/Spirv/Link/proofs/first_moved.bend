# The first link gives the fresh program with a gap after boot
# ============================================================
#
# When the first link fits, the host has the program of the same functions, where boot keeps its
# room for a second request of control pages: Moved of relocation.bend.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Build/impl.bend as C
import ../../Build/proofs/status.bend as St
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re
import ./body_size.bend as B
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./edit.bend as J
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./patches.bend as Pa
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./slot_sums.bend as Su
import ./trail.bend as Tr

# Sizes
# -----

# each function has as many words as it says
def Sized(bs: Fi.Bodies()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, _, m, ws}, rest}:
      K.P2({Cd.Words.count(ws) == m : U32}, Sized(rest))

def news.reals(bs: Fi.Bodies(), +j: Nat, h: Sized(bs)) -> L.Reals(Fi.News(bs, j)):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{+f, +k, +m, +ws}, +rest} Tuple{+e, +more}:
      ((e, K.le.refl(U32.to_nat(m))), news.reals(rest, Nat.add(j, Rl.Pieces.count(ws, 1n)), more))

def news.funs(bs: Fi.Bodies(), +j: Nat) -> {Sa.Funs(Fi.News(bs, j)) == bs : Fi.Bodies()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Fi.Bodies(), Fi.Bodies(), l => Con{b, l}, Sa.Funs(Fi.News(rest, Nat.add(j, Rl.Body.pieces(b)))), rest, news.funs(rest, Nat.add(j, Rl.Body.pieces(b))))

def real.out(o: Cd.Out, +f: Nt.Fn, +k: Nat, +j: Nat, +w: Nat, +p: Nat, e: {Nat.is_le(R.Size(Cd.Out.body(o, f, k)), w) == True{} : Bool}) -> L.Real(Rl.Cell{j, w, p, Some{Cd.Out.body(o, f, k)}}):
  match o:
    case Cd.Out{+n, +top, +xs}:
      ({==}, e)

def Turn() -> Cd.Body:
  Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)

# When the first link gives up
# ----------------------------

# names twice, or as many pieces as end
def Ends(b: Bool, d: Rl.Relocation, +end: Nat) -> Data:
  match b:
    case False{}:
      {d == Rl.Relocation.duplicate{} : Rl.Relocation}
    case True{}:
      match d:
        case Rl.Relocation.duplicate{}:
          {True{} == False{} : Bool}
        case Rl.Relocation{Rl.Store{_, _, _, count}, _}:
          {count == end : Nat}

def news.twice(bs: Fi.Bodies()) -> {Rl.Relocation.news(bs, Rl.Relocation.duplicate{}) == Rl.Relocation.duplicate{} : Rl.Relocation}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      news.twice(rest)

# the writes of a function at the end
def After(+k: Nat, +m: U32, +ws: P.Ws(), +key: S.Name(), +ct: Rl.Callers(), +count: Nat, +js: Rl.Changes()) -> Rl.Writes:
  Rl.Writes.words(ws, Nil{}, count, U32.to_nat(m), k, Nat.sub(U32.to_nat(m), U32.to_nat(m)), Nat.sub(Rl.Pieces.count(ws, 1n), Rl.Pieces.count(ws, 1n)), Rl.Writes{ct, T.Merge(js, Rl.Callers.get(ct, key))})

def Next(+f: Nt.Fn, +k: Nat, +m: U32, +ws: P.Ws(), +names: R.Names(), +ct: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes()) -> Rl.Relocation:
  +w = After(k, m, ws, Lk.Fn.key(f), ct, count, js)
  Fi.Store.at(Nm.Trie.set(Nat, Lk.Fn.key(f), Some{count}, names), T.Writes.callers(w), Rl.Table.set.u32(t, U32.from_nat(count), R.New(Cd.Body{f, k, m, ws}, count)),
    Nat.add(count, Rl.Pieces.count(ws, 1n)), P.Writes.changes(w))

def ends.one(i: Maybe<&2, Nat>, +f: Nt.Fn, +k: Nat, +m: U32, +ws: P.Ws(), +rest: Fi.Bodies(), +names: R.Names(), +ct: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +g: T.NoGap(t),
  +e: {Nm.Trie.get(Nat, Lk.Fn.key(f), names) == i : Maybe<&2, Nat>},
  h: Ends(Fi.Free(rest, Nm.Trie.set(Nat, Lk.Fn.key(f), Some{count}, names), Nat.add(count, Rl.Pieces.count(ws, 1n))), Rl.Relocation.news(rest, Next(f, k, m, ws, names, ct, t, count, js)),
    Fi.End(rest, Nat.add(count, Rl.Pieces.count(ws, 1n))))) ->
  Ends(Fi.Free(Con{Cd.Body{f, k, m, ws}, rest}, names, count), Rl.Relocation.news(Con{Cd.Body{f, k, m, ws}, rest}, Fi.Store.at(names, ct, t, count, js)), Fi.End(Con{Cd.Body{f, k, m, ws}, rest}, count)):
  match i:
    case None{}:
      +b : Cd.Body = Cd.Body{f, k, m, ws}
      +key = Lk.Fn.key(f)
      +p = Rl.Pieces.count(ws, 1n)
      +more = Nat.add(count, p)
      +js1 = T.Merge(js, Rl.Callers.get(ct, key))
      +free = Fi.Free(rest, Nm.Trie.set(Nat, key, Some{count}, names), more)
      +end = Fi.End(rest, more)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, key, names), None{}, e) : Ends(Maybe.is_none(&2, Nat, _) && free, Rl.Relocation.news(rest, Rl.Relocation.new(b, p, Fi.Store.at(names, ct, t, count, js))), end)
      %Equal.sym(Rl.Relocation, Rl.Relocation.new(b, p, Fi.Store.at(names, ct, t, count, js)), Rl.Relocation.write(count, U32.to_nat(m), p, b, p, names, ct, t, more, js1),
        R.new.last(b, p, names, ct, t, count, js, g, e)) : Ends(free, Rl.Relocation.news(rest, _), end)
      %Equal.sym(Rl.Relocation, Rl.Relocation.write(count, U32.to_nat(m), p, b, p, names, ct, t, more, js1), Next(f, k, m, ws, names, ct, t, count, js),
        R.write.is(count, U32.to_nat(m), p, f, k, m, ws, p, names, ct, t, more, js1)) : Ends(free, Rl.Relocation.news(rest, _), end)
      h
    case Some{+j}:
      +b : Cd.Body = Cd.Body{f, k, m, ws}
      +key = Lk.Fn.key(f)
      +p = Rl.Pieces.count(ws, 1n)
      +more = Nat.add(count, p)
      +free = Fi.Free(rest, Nm.Trie.set(Nat, key, Some{count}, names), more)
      +end = Fi.End(rest, more)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, key, names), Some{j}, e) : Ends(Maybe.is_none(&2, Nat, _) && free, Rl.Relocation.news(rest, Rl.Relocation.new(b, p, Fi.Store.at(names, ct, t, count, js))), end)
      %Equal.sym(Rl.Relocation, Rl.Relocation.new(b, p, Fi.Store.at(names, ct, t, count, js)), Rl.Relocation.duplicate{}, R.new.twice(b, p, names, ct, t, count, js, j, e)) :
        {Rl.Relocation.news(rest, _) == Rl.Relocation.duplicate{} : Rl.Relocation}
      news.twice(rest)

def news.ends(bs: Fi.Bodies(), +names: R.Names(), +ct: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +g: T.NoGap(t)) ->
  Ends(Fi.Free(bs, names, count), Rl.Relocation.news(bs, Fi.Store.at(names, ct, t, count, js)), Fi.End(bs, count)):
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, +k, +m, +ws}, +rest}:
      +w = After(k, m, ws, Lk.Fn.key(f), ct, count, js)
      +c = R.New(Cd.Body{f, k, m, ws}, count)
      ends.one(Nm.Trie.get(Nat, Lk.Fn.key(f), names), f, k, m, ws, rest, names, ct, t, count, js, g, {==},
        news.ends(rest, Nm.Trie.set(Nat, Lk.Fn.key(f), Some{count}, names), T.Writes.callers(w), Rl.Table.set.u32(t, U32.from_nat(count), c), Nat.add(count, Rl.Pieces.count(ws, 1n)),
          P.Writes.changes(w), T.no_gap.set32(U32.from_nat(count), c, t, {==}, g)))

# The step after the pieces
# -------------------------

def Out() -> Data:
  Be.LinkOut<Ed.Linked, Ed.Patch>

# when the step fits, the host has a moved program
def Moves(out: Out(), +top: U32, +tail: Fi.Bodies(), +h: J.Host) -> Type:
  match out:
    case Be.LinkOut{+ps, _, _, +fits}:
      {fits == True{} : Bool} -> Re.Moved(top, tail, J.Host.bytes(J.Host.applies(ps, h)))

def moves.if(f: Bool, +ps: List<&2, Ed.Patch>, +l: Ed.Linked, +top: U32, +tail: Fi.Bodies(), +h: J.Host, m: ({f == True{} : Bool} -> Re.Moved(top, tail, J.Host.bytes(J.Host.applies(ps, h))))) ->
  Moves(Be.LinkOut{Ct.If(~List<&2, Ed.Patch>, f, u => ps, u => Nil{}), l, Nil{}, f}, top, tail, h):
  match f:
    case True{}:
      m
    case False{}:
      e => K.ff(Re.Moved(top, tail, J.Host.bytes(h)), e)

def adds.count(xs: P.Fs(), +ps: Pl.Places, +idx: Tr.Indexed(ps)) -> {Ed.Places.count(Pl.Places.adds(S.Parts(xs), ps)) == Nat.add(R.Len(xs), Ed.Places.count(ps)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Rl.Fragment{+i, +w, _, _}, +rest}:
      +n = U32.from_nat(w)
      +ps1 = Pl.Places.add(ps, S.Key(i), n)
      %K.add.succ(R.Len(rest), Ed.Places.count(ps)) : {Ed.Places.count(Pl.Places.adds(S.Parts(rest), ps1)) == _ : Nat}
      %Tr.count.add(ps, S.Key(i), n, idx) : {Ed.Places.count(Pl.Places.adds(S.Parts(rest), ps1)) == Nat.add(R.Len(rest), _) : Nat}
      adds.count(rest, ps1, Tr.indexed.add(ps, S.Key(i), n, idx))

# The program of a row
# --------------------

def Slots(+cs: R.Cells()) -> Ed.Bodies.Tree():
  S.Tree(R.Frags(cs), 0n, Sa.Names.of(cs), Bt.MonTree.none{})

def Labels(+cs: R.Cells()) -> Lb.Labels:
  Lk.Labels.of(Sa.Funs(cs), Lb.Labels.none())

def Words(+cs: R.Cells()) -> List<&2, U32>:
  Lk.Bodies.link(L.Placed(cs), Lk.Bodies.places(L.Placed(cs)), Labels(cs))

def good.small(-cs: R.Cells(), -n: Nat, g: Sa.Good(cs, n)) -> P.Small(n):
  (x, _) = g
  x

def good.row(-cs: R.Cells(), -n: Nat, g: Sa.Good(cs, n)) -> R.Row(cs, 0n, n):
  (_, (x, _)) = g
  x

def good.hole(-cs: R.Cells(), -n: Nat, g: Sa.Good(cs, n)) -> {L.Hole(cs) == 0n : Nat}:
  (_, (_, (_, x))) = g
  x

def good.fit(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) -> P.Fit(R.Frags(cs), 0n, n):
  +r = good.row(cs, n, g)
  P.fit.of(R.Frags(cs), 0n, n, R.row.numbered(cs, 0n, n, r), (%Equal.sym(Nat, Nat.add(R.Len(R.Frags(cs)), 0n), n, R.row.len(cs, 0n, n, r)) : {Nat.is_le(_, n) == True{} : Bool}; K.le.refl(n)))

def len.count(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) -> {R.Len(R.Frags(cs)) == n : Nat}:
  %K.add.zero(R.Len(R.Frags(cs))) : {_ == n : Nat}
  R.row.len(cs, 0n, n, good.row(cs, n, g))

def slots.count(+cs: R.Cells()) -> {Ed.Places.count(Sa.Slots.places(cs)) == R.Len(R.Frags(cs)) : Nat}:
  Equal.trans(Nat, Ed.Places.count(Sa.Slots.places(cs)), Nat.add(R.Len(R.Frags(cs)), 0n), R.Len(R.Frags(cs)), adds.count(R.Frags(cs), Pl.Places.none(), Tr.indexed.none()), K.add.zero(R.Len(R.Frags(cs))))

# the slots link to the placed functions
def slots.words(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) ->
  {Lk.Bodies.link(J.Slots.bodies(Ed.Places.count(Sa.Slots.places(cs)), 0n, Slots(cs)), Sa.Slots.places(cs), Labels(cs)) == Words(cs) : List<&2, U32>}:
  +xs = R.Frags(cs)
  +names = Sa.Names.of(cs)
  %Equal.sym(Nat, Ed.Places.count(Sa.Slots.places(cs)), R.Len(xs), slots.count(cs)) : {Lk.Bodies.link(J.Slots.bodies(_, 0n, Slots(cs)), Sa.Slots.places(cs), Labels(cs)) == Words(cs) : List<&2, U32>}
  %Equal.sym(Fi.Bodies(), J.Slots.bodies(R.Len(xs), 0n, Slots(cs)), S.Slots.of(xs, names), S.tree.slots(xs, 0n, names, Bt.MonTree.none{}, n, good.small(cs, n, g), good.fit(cs, n, g))) :
    {Lk.Bodies.link(_, Sa.Slots.places(cs), Labels(cs)) == Words(cs) : List<&2, U32>}
  Sa.link.same(cs, n, g, Labels(cs), good.hole(cs, n, g))

# and the tree knows their words and their largest frame
def slots.sum(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) ->
  {Ed.Bodies.measure(Slots(cs)) == Ed.Measure{Lk.Bodies.top(Sa.Funs(cs), 8n), List.length(&2, U32, Words(cs))} : Ed.Measure}:
  +xs = R.Frags(cs)
  +names = Sa.Names.of(cs)
  +ps = Sa.Slots.places(cs)
  +ls = Labels(cs)
  +end : Ed.Measure = Ed.Measure{Lk.Bodies.top(Sa.Funs(cs), 8n), List.length(&2, U32, Words(cs))}
  %Equal.sym(Ed.Measure, Ed.Bodies.measure(Slots(cs)), Su.Fold(xs, names, Su.Zero()),
    Su.tree.sum(xs, 0n, names, Bt.MonTree.none{}, n, good.small(cs, n, g), good.fit(cs, n, g), Unit{}, Su.free.none(xs, 0n))) : {_ == end : Ed.Measure}
  %Equal.sym(Ed.Measure, Su.Fold(xs, names, Su.Zero()), Ed.Measure{Su.Tops(xs, 8n), List.length(&2, U32, Lk.Bodies.link(S.Slots.of(xs, names), ps, ls))}, Su.fold.is(xs, names, ps, ls, 8n, 0n)) : {_ == end : Ed.Measure}
  Su.join.eq(Su.Tops(xs, 8n), Lk.Bodies.top(Sa.Funs(cs), 8n), List.length(&2, U32, Lk.Bodies.link(S.Slots.of(xs, names), ps, ls)), List.length(&2, U32, Words(cs)), Su.tops.same(cs, 8n, {==}),
    Equal.cong(List<&2, U32>, Nat, l => List.length(&2, U32, l), Lk.Bodies.link(S.Slots.of(xs, names), ps, ls), Words(cs), Sa.link.same(cs, n, g, ls, good.hole(cs, n, g))))
