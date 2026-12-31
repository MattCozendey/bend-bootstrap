# LAW: when the first link fits, the host has the fresh program, moved
# =====================================================================

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../host.bend as Ho
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re
import ../spec.bend as Spc
import ./body_size.bend as B
import ./bytes_same.bend as St
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./edit.bend as J
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./homes.bend as H
import ./patches.bend as Pa
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./trail.bend as Tr

def Tail(bs: Fi.Bodies()) -> Fi.Bodies():
  Con{M.Turn(), bs}

def Top(+bs: Fi.Bodies()) -> U32:
  U32.from_nat(Lk.Bodies.top(bs, 8n))

def Boot(+bs: Fi.Bodies()) -> Cd.Body:
  Re.Boot(Top(bs))

# boot in width words, turn and the functions
def Cells(+bs: Fi.Bodies(), width: Nat) -> R.Cells():
  Con{Fi.Boot.cell(Boot(bs), width), Fi.News(Tail(bs), Rl.Body.pieces(Boot(bs)))}

def cells.funs(+bs: Fi.Bodies(), +w: Nat) -> {Sa.Funs(Cells(bs, w)) == Con{Boot(bs), Tail(bs)} : Fi.Bodies()}:
  Equal.cong(Fi.Bodies(), Fi.Bodies(), l => Con{Boot(bs), l}, Sa.Funs(Fi.News(Tail(bs), Rl.Body.pieces(Boot(bs)))), Tail(bs), M.news.funs(Tail(bs), Rl.Body.pieces(Boot(bs))))

# The header
# ----------

def top.con(b: Cd.Body, +rest: Fi.Bodies(), +m: Nat) -> {Lk.Bodies.top(Con{b, rest}, m) == Lk.Bodies.top(rest, Nat.max(H.Top(b), m)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

# boot and turn need no more than the least frame
def cells.top(+bs: Fi.Bodies(), +w: Nat) -> {Lk.Bodies.top(Sa.Funs(Cells(bs, w)), 8n) == Lk.Bodies.top(bs, 8n) : Nat}:
  %Equal.sym(Fi.Bodies(), Sa.Funs(Cells(bs, w)), Con{Boot(bs), Tail(bs)}, cells.funs(bs, w)) : {Lk.Bodies.top(_, 8n) == Lk.Bodies.top(bs, 8n) : Nat}
  %Equal.sym(Nat, Lk.Bodies.top(Con{Boot(bs), Tail(bs)}, 8n), Lk.Bodies.top(Tail(bs), Nat.max(H.Top(Boot(bs)), 8n)), top.con(Boot(bs), Tail(bs), 8n)) : {_ == Lk.Bodies.top(bs, 8n) : Nat}
  %Equal.sym(Nat, H.Top(Boot(bs)), 0n, H.boot.top(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(Top(bs)))) : {Lk.Bodies.top(Tail(bs), Nat.max(_, 8n)) == Lk.Bodies.top(bs, 8n) : Nat}
  {==}

# The program
# -----------

def Code(+bs: Fi.Bodies(), +w: Nat) -> List<&2, U32>:
  K.app(U32, Pa.Header(Lk.Bodies.top(bs, 8n)), M.Words(Cells(bs, w)))

def Linked.code(+cs: R.Cells()) -> List<&2, U32>:
  Pa.Code(Ed.Bodies.top(M.Slots(cs)), Sa.Slots.places(cs), M.Slots(cs), M.Labels(cs))

def linked.top(+bs: Fi.Bodies(), +w: Nat, +n: Nat, +g: Sa.Good(Cells(bs, w), n)) -> {Ed.Bodies.top(M.Slots(Cells(bs, w))) == Lk.Bodies.top(bs, 8n) : Nat}:
  +cs = Cells(bs, w)
  %Equal.sym(Ed.Measure, Ed.Bodies.measure(M.Slots(cs)), Ed.Measure{Lk.Bodies.top(Sa.Funs(cs), 8n), List.length(&2, U32, M.Words(cs))}, M.slots.sum(cs, n, g)) : {Ed.Measure.top(_) == Lk.Bodies.top(bs, 8n) : Nat}
  cells.top(bs, w)

def linked.code(+bs: Fi.Bodies(), +w: Nat, +n: Nat, +g: Sa.Good(Cells(bs, w), n)) -> {Linked.code(Cells(bs, w)) == Code(bs, w) : List<&2, U32>}:
  +cs = Cells(bs, w)
  K.cong2(List<&2, U32>, List<&2, U32>, List<&2, U32>, x => y => K.app(U32, x, y), Pa.Header(Ed.Bodies.top(M.Slots(cs))), Pa.Header(Lk.Bodies.top(bs, 8n)),
    Lk.Bodies.link(J.Slots.bodies(Ed.Places.count(Sa.Slots.places(cs)), 0n, M.Slots(cs)), Sa.Slots.places(cs), M.Labels(cs)), M.Words(cs),
    Equal.cong(Nat, List<&2, U32>, k => Pa.Header(k), Ed.Bodies.top(M.Slots(cs)), Lk.Bodies.top(bs, 8n), linked.top(bs, w, n, g)), M.slots.words(cs, n, g))

# the limit that the step tests
def Room(+cs: R.Cells()) -> Bool:
  Nat.is_le(Nat.add(5n, Ed.Measure.count(Ed.Bodies.measure(M.Slots(cs)))), U32.to_nat(Lk.Box.limit(Lk.Box{})))

def pick.true(-A: Data, b: Bool, -x: A, -y: A, e: {b == True{} : Bool}) -> {Bool.pick(A, b, x, y) == x : A}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({y == x : A}, e)

def code.fits(+bs: Fi.Bodies(), +w: Nat, +n: Nat, +g: Sa.Good(Cells(bs, w), n), +e: {Room(Cells(bs, w)) == True{} : Bool}) ->
  {Lk.Code.fit.in(Code(bs, w), Lk.Box.limit(Lk.Box{})) == Some{Code(bs, w)} : Maybe<&2, List<&2, U32>>}:
  +cs = Cells(bs, w)
  +ok : {Nat.is_le(Nat.add(5n, List.length(&2, U32, M.Words(cs))), U32.to_nat(Lk.Box.limit(Lk.Box{}))) == True{} : Bool} = (%M.slots.sum(cs, n, g) : {Nat.is_le(Nat.add(5n, Ed.Measure.count(_)), U32.to_nat(Lk.Box.limit(Lk.Box{}))) == True{} : Bool}; e)
  pick.true(Maybe<&2, List<&2, U32>>, Nat.is_le(List.length(&2, U32, Code(bs, w)), U32.to_nat(Lk.Box.limit(Lk.Box{}))), Some{Code(bs, w)}, None{}, ok)

# the bytes of the program are those of a moved one
def moved(+bs: Fi.Bodies(), +w: Nat, +n: Nat, +g: Sa.Good(Cells(bs, w), n), +e: {Room(Cells(bs, w)) == True{} : Bool}, +actual: Re.Bytes(),
  +ea: {actual == Spc.Code.bytes.box(Lk.Box{}, Linked.code(Cells(bs, w))) : Re.Bytes()}) -> Re.Moved(Top(bs), Tail(bs), actual):
  +cs = Cells(bs, w)
  +code = Code(bs, w)
  (Tail(bs), (Re.Order.same{{==}}, (Sa.Gaps(cs), (L.Placed(cs), (
    (%cells.funs(bs, w) : {L.Placed(cs) == Re.Bodies.pad(_, Sa.Gaps(cs)) : Fi.Bodies()}; Sa.placed.pad(cs)), (code, (
      (%cells.funs(bs, w) : {Lk.Bodies.code.if(True{}, L.Placed(cs), Lk.Bodies.places(L.Placed(cs)), Lk.Labels.of(_, Lb.Labels.none()), Top(bs)) == Some{code} : Maybe<&2, List<&2, U32>>}; {==}), (
        code.fits(bs, w, n, g, e),
        Equal.trans(Re.Bytes(), actual, Spc.Code.bytes.box(Lk.Box{}, code), C.Code.bytes.box(Lk.Box{}, code),
          (%linked.code(bs, w, n, g) : {actual == Spc.Code.bytes.box(Lk.Box{}, _) : Re.Bytes()}; ea), St.code.bytes.box.same(Lk.Box{}, code))))))))))

# The step
# --------

def Others(+cs: R.Cells()) -> Bool:
  Ct.And.then(Lk.Labels.fit(M.Labels(cs)), v => Bool.not(Ed.Tree.lack(M.Slots(cs), Sa.Slots.places(cs))))

def Tops(+cs: R.Cells(), +most: U32) -> Bool:
  Nat.is_le(Ed.Bodies.top(M.Slots(cs)), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)))

def Fits(+cs: R.Cells(), +most: U32) -> Bool:
  Ct.And.then(Nt.Nat.fits(Ed.Places.count(Sa.Slots.places(cs))) && Tops(cs, most) && Room(cs), u => Others(cs))

def Patches(+cs: R.Cells(), +js: List<&2, Nat>) -> List<&2, Ed.Patch>:
  Ed.Patches.of(True{}, True{}, True{}, Bool.not(Nat.is_eq(Ed.Places.count(Sa.Slots.places(cs)), 0n)), Lk.Box{}, U32.from_nat(Ed.Bodies.top(M.Slots(cs))), Ed.Places.count(Sa.Slots.places(cs)), js,
    M.Slots(cs), Sa.Slots.places(cs), M.Labels(cs))

def host.bytes(+cs: R.Cells(), +js: List<&2, Nat>, +h: Ho.Host, +fit: Pa.Fits(Ed.Places.count(Sa.Slots.places(cs)))) ->
  {Ho.Host.bytes(Ho.Host.applies(Patches(cs, js), h)) == Spc.Code.bytes.box(Lk.Box{}, Linked.code(cs)) : Re.Bytes()}:
  +q = Sa.Slots.places(cs)
  +u = M.Slots(cs)
  +r = M.Labels(cs)
  +top = Ed.Bodies.top(u)
  +cnt = Bool.not(Nat.is_eq(Ed.Places.count(q), 0n))
  +h1 = Ho.Host.applies(Patches(cs, js), h)
  K.p2.snd({Ho.Host.code(h1) == Pa.Code(top, q, u, r) : List<&2, U32>}, {Ho.Host.bytes(h1) == Spc.Code.bytes.box(Lk.Box{}, Pa.Code(top, q, u, r)) : Re.Bytes()},
    Pa.exact(h1, Lk.Box{}, top, q, u, r, Pa.full(h, True{}, True{}, cnt, Lk.Box{}, top, q, u, r, js, {==}, fit)))

def fits.room(+cs: R.Cells(), +most: U32, +e: {Fits(cs, most) == True{} : Bool}) -> {Room(cs) == True{} : Bool}:
  +n = Nt.Nat.fits(Ed.Places.count(Sa.Slots.places(cs)))
  K.and.r(n && Tops(cs, most), Room(cs), Bls.and.then.l(n && Tops(cs, most) && Room(cs), Others(cs), e))

def finish.if(+bs: Fi.Bodies(), +w: Nat, +n: Nat, +g: Sa.Good(Cells(bs, w), n), +js: List<&2, Nat>, +most: U32, +h: Ho.Host, +e: {Fits(Cells(bs, w), most) == True{} : Bool}) ->
  Re.Moved(Top(bs), Tail(bs), Ho.Host.bytes(Ho.Host.applies(Patches(Cells(bs, w), js), h))):
  +cs = Cells(bs, w)
  moved(bs, w, n, g, fits.room(cs, most, e), Ho.Host.bytes(Ho.Host.applies(Patches(cs, js), h)),
    host.bytes(cs, js, h, Pa.room.count(Ed.Places.count(Sa.Slots.places(cs)), Tops(cs, most), Room(cs), Others(cs), e)))

def finish.moved(+bs: Fi.Bodies(), +w: Nat, +n: Nat, +g: Sa.Good(Cells(bs, w), n), +js: List<&2, Nat>, +plan: Rl.Plan, +most: U32, +h: Ho.Host) ->
  M.Moves(Ed.Step.finish(Ed.Delta{Sa.Slots.places(Cells(bs, w)), S.Labels(R.Frags(Cells(bs, w)), Lb.Labels.none()), M.Slots(Cells(bs, w)), True{}, js}, 8n, 0n, Nil{}, True{}, Lk.Box{}, plan, most), Top(bs), Tail(bs), h):
  +cs = Cells(bs, w)
  +ps = Sa.Slots.places(cs)
  %Equal.sym(Lb.Labels, S.Labels(R.Frags(cs), Lb.Labels.none()), M.Labels(cs), Sa.labels.same(cs, Lb.Labels.none())) :
    M.Moves(Ed.Step.finish(Ed.Delta{ps, _, M.Slots(cs), True{}, js}, 8n, 0n, Nil{}, True{}, Lk.Box{}, plan, most), Top(bs), Tail(bs), h)
  M.moves.if(Fits(cs, most), Patches(cs, js), Ed.Linked{ps, M.Labels(cs), M.Slots(cs), Ed.Bodies.top(M.Slots(cs)), plan, True{}, Lk.Box{}}, Top(bs), Tail(bs), h,
    e => finish.if(bs, w, n, g, js, most, h, e))

# The update
# ----------

def fits.small(+n: Nat, e: {Nt.Nat.fits(n) == True{} : Bool}) -> P.Small(n):
  %N.u32.from(n) : {Nat.is_eq(U32.to_nat(_), n) == True{} : Bool}
  e

# the first step with the update u
def First(u: Rl.Update, +most: U32) -> M.Out():
  Ed.Step.install(u, Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, 8n, True{}, Lk.Box{}, most)

def changes.are(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +js: Rl.Changes(), +h: P.Holds(js, 0n, R.Frags(cs))) -> {Rl.Changes.list(0n, n, js) == R.Frags(cs) : P.Fs()}:
  %Equal.sym(Nat, Nat.sub(n, 0n), n, K.sub.zero(n)) : {Rl.Changes.new(_, 0n, js) == R.Frags(cs) : P.Fs()}
  %M.len.count(cs, n, g) : {Rl.Changes.new(_, 0n, js) == R.Frags(cs) : P.Fs()}
  P.new.holds(R.Frags(cs), js, 0n, h)

def update.moved(d: Rl.Relocation, +bs: Fi.Bodies(), +w: Nat, +n: Nat, +g: Sa.Good(Cells(bs, w), n), +fit: {Nt.Nat.fits(n) == True{} : Bool}, +s: Fi.State(Cells(bs, w), d),
  +start: Fi.Bodies(), +hs: Rl.Objects(), +most: U32, +h: Ho.Host) -> M.Moves(First(Rl.Update.of(d, start, hs, True{}, 0n), most), Top(bs), Tail(bs), h):
  match d:
    case Rl.Relocation.duplicate{}:
      e => K.ff(Re.Moved(Top(bs), Tail(bs), Ho.Host.bytes(h)), e)
    case Rl.Relocation{Rl.Store{+names, +ct, +t, +count}, +js}:
      +cs = Cells(bs, w)
      +xs = R.Frags(cs)
      +en = Fi.state.names(cs, names, ct, t, count, js, s)
      +ec = Fi.row.end(cs, 0n, n, count, M.good.row(cs, n, g), Fi.state.row(cs, names, ct, t, count, js, s))
      +plan : Rl.Plan = Rl.Plan{start, hs, Rl.Store{Sa.Names.of(cs), ct, t, n}}
      %ec : M.Moves(First(Rl.Update.of(Fi.Store.at(names, ct, t, _, js), start, hs, True{}, 0n), most), Top(bs), Tail(bs), h)
      %Equal.sym(R.Names(), names, Sa.Names.of(cs), en) : M.Moves(First(Rl.Update.of(Fi.Store.at(_, ct, t, n, js), start, hs, True{}, 0n), most), Top(bs), Tail(bs), h)
      %Equal.sym(Bool, Nt.Nat.fits(n), True{}, fit) :
        M.Moves(First(Ct.If(~Rl.Update, _, u => Rl.Update{plan, True{}, Rl.Changes.list(0n, n, js)}, u => Rl.Update.duplicate{}), most), Top(bs), Tail(bs), h)
      %Equal.sym(P.Fs(), Rl.Changes.list(0n, n, js), xs, changes.are(cs, n, g, js, Fi.state.holds(cs, names, ct, t, count, js, s))) :
        M.Moves(First(Rl.Update{plan, True{}, _}, most), Top(bs), Tail(bs), h)
      %Equal.sym(Ed.Delta, Ed.Delta.put.bodies(xs, Sa.Names.of(cs), Ed.Delta{Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, True{}, Nil{}}),
        Ed.Delta{Sa.Slots.places(cs), S.Labels(xs, Lb.Labels.none()), M.Slots(cs), True{}, S.Dirty(xs, 0n, Nil{})},
        S.puts.are(xs, 0n, Sa.Names.of(cs), Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, True{}, Nil{}, n, M.good.small(cs, n, g), M.good.fit(cs, n, g), Tr.indexed.none(), {==}, S.absent.none(xs, 0n))) :
        M.Moves(Ed.Step.finish(_, 8n, 0n, Nil{}, True{}, Lk.Box{}, plan, most), Top(bs), Tail(bs), h)
      finish.moved(bs, w, n, g, S.Dirty(xs, 0n, Nil{}), plan, most, h)

def state.row(d: Rl.Relocation, +cs: R.Cells(), +n: Nat, +s: Fi.State(cs, d), +c: M.Ends(True{}, d, n)) -> R.Row(cs, 0n, n):
  match d:
    case Rl.Relocation.duplicate{}:
      K.ft(R.Row(cs, 0n, n), s)
    case Rl.Relocation{Rl.Store{+names, +ct, +t, +count}, +js}:
      %c : R.Row(cs, 0n, _)
      Fi.state.row(cs, names, ct, t, count, js, s)

# All cases
# ---------

def boot.ends(boot: Cd.Body, +w: Nat, +bs: Fi.Bodies()) -> M.Ends(Fi.Free(bs, Fi.Boot.names(boot), Rl.Body.pieces(boot)), Rl.Relocation.news(bs, Fi.Boot.write(boot, w)), Fi.End(bs, Rl.Body.pieces(boot))):
  match boot:
    case Cd.Body{+f, +k, +m, +ws}:
      +p = Rl.Pieces.count(ws, 1n)
      +c : Rl.Cell = Rl.Cell{0n, w, p, Some{Cd.Body{f, k, m, ws}}}
      +out = Rl.Writes.words(ws, Nil{}, 0n, w, k, Nat.sub(w, U32.to_nat(m)), Nat.sub(p, p), Rl.Writes{Nm.Trie.empty{}, Bt.BitTree.none{}})
      +names = Nm.Trie.set(Nat, Lk.Fn.key(f), Some{0n}, Nm.Trie.empty{})
      +t = Rl.Table.set.u32(Bt.MonTree.none{}, U32.from_nat(0n), c)
      %Equal.sym(Rl.Relocation, Rl.Relocation.write(0n, w, p, Cd.Body{f, k, m, ws}, p, Nm.Trie.empty{}, Nm.Trie.empty{}, Bt.MonTree.none{}, p, Bt.BitTree.none{}),
        Fi.Store.at(names, T.Writes.callers(out), t, p, P.Writes.changes(out)), R.write.is(0n, w, p, f, k, m, ws, p, Nm.Trie.empty{}, Nm.Trie.empty{}, Bt.MonTree.none{}, p, Bt.BitTree.none{})) :
        M.Ends(Fi.Free(bs, names, p), Rl.Relocation.news(bs, _), Fi.End(bs, p))
      M.news.ends(bs, names, T.Writes.callers(out), t, p, P.Writes.changes(out), T.no_gap.set32(U32.from_nat(0n), c, Bt.MonTree.none{}, {==}, Unit{}))

# too many pieces
def update.many(d: Rl.Relocation, +n: Nat, +fit: {Nt.Nat.fits(n) == False{} : Bool}, +c: M.Ends(True{}, d, n), +start: Fi.Bodies(), +hs: Rl.Objects()) ->
  {Rl.Update.of(d, start, hs, True{}, 0n) == Rl.Update.duplicate{} : Rl.Update}:
  match d:
    case Rl.Relocation.duplicate{}:
      {==}
    case Rl.Relocation{Rl.Store{+names, +ct, +t, +count}, +js}:
      %Equal.sym(Bool, Nt.Nat.fits(count), False{}, (%Equal.sym(Nat, count, n, c) : {Nt.Nat.fits(_) == False{} : Bool}; fit)) :
        {Ct.If(~Rl.Update, _, u => Rl.Update{Rl.Plan{start, hs, Rl.Store{names, ct, t, count}}, True{}, Rl.Changes.list(0n, count, js)}, u => Rl.Update.duplicate{}) == Rl.Update.duplicate{} : Rl.Update}
      {==}

def gives.up(+top: U32, +tail: Fi.Bodies(), +most: U32, +h: Ho.Host) -> M.Moves(First(Rl.Update.duplicate{}, most), top, tail, h):
  e => K.ff(Re.Moved(top, tail, Ho.Host.bytes(h)), e)

def pack.if(free: Bool, fit: Bool, +bs: Fi.Bodies(), +room: Bool, +sized: M.Sized(bs), +start: Fi.Bodies(), +hs: Rl.Objects(), +most: U32, +h: Ho.Host,
  +ef: {Fi.Free(Tail(bs), Fi.Boot.names(Boot(bs)), Rl.Body.pieces(Boot(bs))) == free : Bool}, +en: {Nt.Nat.fits(Fi.End(Tail(bs), Rl.Body.pieces(Boot(bs)))) == fit : Bool},
  +c: M.Ends(free, Rl.Relocation.news(Tail(bs), Fi.Boot.write(Boot(bs), Bool.pick(Nat, room, B.Boot.most(), R.Size(Boot(bs))))), Fi.End(Tail(bs), Rl.Body.pieces(Boot(bs))))) ->
  M.Moves(First(Rl.Update.of(Rl.Relocation.news(Tail(bs), Fi.Boot.write(Boot(bs), Bool.pick(Nat, room, B.Boot.most(), R.Size(Boot(bs))))), start, hs, True{}, 0n), most), Top(bs), Tail(bs), h):
  match free fit:
    case False{} _:
      %Equal.sym(Rl.Relocation, Rl.Relocation.news(Tail(bs), Fi.Boot.write(Boot(bs), Bool.pick(Nat, room, B.Boot.most(), R.Size(Boot(bs))))), Rl.Relocation.duplicate{}, c) :
        M.Moves(First(Rl.Update.of(_, start, hs, True{}, 0n), most), Top(bs), Tail(bs), h)
      gives.up(Top(bs), Tail(bs), most, h)
    case True{} False{}:
      +d = Rl.Relocation.news(Tail(bs), Fi.Boot.write(Boot(bs), Bool.pick(Nat, room, B.Boot.most(), R.Size(Boot(bs)))))
      %Equal.sym(Rl.Update, Rl.Update.of(d, start, hs, True{}, 0n), Rl.Update.duplicate{}, update.many(d, Fi.End(Tail(bs), Rl.Body.pieces(Boot(bs))), en, c, start, hs)) :
        M.Moves(First(_, most), Top(bs), Tail(bs), h)
      gives.up(Top(bs), Tail(bs), most, h)
    case True{} True{}:
      +boot = Boot(bs)
      +w = Bool.pick(Nat, room, B.Boot.most(), R.Size(boot))
      +p = Rl.Body.pieces(boot)
      +n = Fi.End(Tail(bs), p)
      +small = fits.small(n, en)
      +d = Rl.Relocation.news(Tail(bs), Fi.Boot.write(boot, w))
      +s = Fi.pack.state(boot, w, Tail(bs), n, small, K.le.refl(n), ef)
      +cs = Cells(bs, w)
      +good : Sa.Good(cs, n) = (small, (state.row(d, cs, n, s, c), ((M.real.out(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(Top(bs))), Lk.Fn.boot(), 0n, 0n, w, p, B.width.le(room, Lk.Frames.pages(Top(bs)))),
        M.news.reals(Tail(bs), p, ({==}, sized))), {==})))
      update.moved(d, bs, w, n, good, en, s, start, hs, most, h)

# LAW: the first link that fits
def first.moved(+r: Ed.Runtime, +es: List<&2, Be.Edit<Fi.Bodies()>>, +most: U32, +h: Ho.Host,
  +sized: M.Sized(Rl.Objects.first(es, List.append(&2, Cd.Body, Ed.Runtime.rt(r), Ed.Runtime.start(r))))) ->
  M.Moves(Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, most), Top(Rl.Objects.first(es, List.append(&2, Cd.Body, Ed.Runtime.rt(r), Ed.Runtime.start(r)))),
    Tail(Rl.Objects.first(es, List.append(&2, Cd.Body, Ed.Runtime.rt(r), Ed.Runtime.start(r)))), h):
  +bs = Rl.Objects.first(es, List.append(&2, Cd.Body, Ed.Runtime.rt(r), Ed.Runtime.start(r)))
  +boot = Boot(bs)
  +p = Rl.Body.pieces(boot)
  +room = Nat.is_le(Rl.Bodies.width(Tail(bs), Nat.add(5n, B.Boot.most())), U32.to_nat(Lk.Box.limit(Lk.Box{})))
  pack.if(Fi.Free(Tail(bs), Fi.Boot.names(boot), p), Nt.Nat.fits(Fi.End(Tail(bs), p)), bs, room, sized, Ed.Runtime.start(r), Rl.Objects.edit(es, Hm.Homes.none(Fi.Bodies())), most, h, {==}, {==},
    boot.ends(boot, Bool.pick(Nat, room, B.Boot.most(), R.Size(boot)), Tail(bs)))
