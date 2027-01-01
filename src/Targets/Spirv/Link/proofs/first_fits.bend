# LAW: a first link fits exactly when the fresh program does
# ==========================================================
#
# Both ask the same: no name twice, few labels, no large frame, few words. The linker also asks if 32 bits count the pieces, and
# if a call lacks its slot: the first is so for each program with few words, the second for each program.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/turns.bend as Tu
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./body_size.bend as B
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./fit_lack.bend as Fk
import ./fit_names.bend as Fn
import ./fit_sizes.bend as Z
import ./pieces.bend as P
import ./trail.bend as Tr

def Fit(o: M.Out()) -> Bool:
  Tu.Out.fits(Ed.Linked, Ed.Patch, o)

def Words() -> Data:
  List<&2, U32>

# What the fresh build asks
# -------------------------

def map.some(-A: Data, -B: Data, -f: A -> B, m: Maybe<&2, A>) -> {Maybe.is_some(&2, B, Maybe.map(&2, A, B, f, m)) == Maybe.is_some(&2, A, m) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def pick.some(-A: Data, b: Bool, -x: A) -> {Maybe.is_some(&2, A, Bool.pick(Maybe<&2, A>, b, Some{x}, None{})) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Few(+all: Fi.Bodies(), +lim: U32) -> Bool:
  Nat.is_le(Nat.add(5n, Z.Lens(all)), U32.to_nat(lim))

def label.some(ok: Bool, +all: Fi.Bodies(), +ps: Pl.Places, +ls: Lb.Labels, +n: U32, +lim: U32) ->
  {Maybe.is_some(&2, Words(), Maybe.bind(&2, Words(), Words(), Lk.Bodies.code.if(ok, all, ps, ls, n), ws => Lk.Code.fit.in(ws, lim))) == (ok && Few(all, lim)) : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +code : Words() = Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(all, ps, ls)}}}}}
      %Z.link.lens(all, ps, ls) : {Maybe.is_some(&2, Words(), Lk.Code.fit.in(code, lim)) == Nat.is_le(Nat.add(5n, _), U32.to_nat(lim)) : Bool}
      pick.some(Words(), Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)), code)

def LabelsFit(+all: Fi.Bodies()) -> Bool:
  Lk.Labels.fit(Lk.Labels.of(all, Lb.Labels.none()))

def placed.some(m: Maybe<&2, Pl.Places>, +all: Fi.Bodies(), +n: U32, +lim: U32) ->
  {Maybe.is_some(&2, Words(), Maybe.bind(&2, Words(), Words(), Lk.Bodies.code.placed(m, all, n), ws => Lk.Code.fit.in(ws, lim))) == (Maybe.is_some(&2, Pl.Places, m) && (LabelsFit(all) && Few(all, lim))) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+ps}:
      +ls = Lk.Labels.of(all, Lb.Labels.none())
      label.some(Lk.Labels.fit(ls), all, ps, ls, n, lim)

def Whole(+bs: Fi.Bodies()) -> Fi.Bodies():
  Con{Fl.Boot(bs), Fl.Tail(bs)}

def go.some(ok: Bool, +regs: List<&2, Nt.Wd>, +bs: Fi.Bodies(), +n: U32, +lim: U32, +all: Fi.Bodies(),
  +e: {all == Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(n)), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}} : Fi.Bodies()}) ->
  {Maybe.is_some(&2, Words(), Lk.Program.code.go(ok, regs, bs, n, lim)) == (ok && (Maybe.is_some(&2, Pl.Places, Lk.Bodies.unique(all, Pl.Places.none())) && (LabelsFit(all) && Few(all, lim)))) : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      %e : {Maybe.is_some(&2, Words(), Maybe.bind(&2, Words(), Words(), Lk.Bodies.code(_, n), ws => Lk.Code.fit.in(ws, lim))) ==
        (Maybe.is_some(&2, Pl.Places, Lk.Bodies.unique(all, Pl.Places.none())) && (LabelsFit(all) && Few(all, lim))) : Bool}
      placed.some(Lk.Bodies.unique(all, Pl.Places.none()), all, n, lim)

def Lim() -> U32:
  Lk.Box.limit(Lk.Box{})

def Top.fits(+bs: Fi.Bodies(), +most: U32) -> Bool:
  Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)))

def Free(+bs: Fi.Bodies()) -> Bool:
  Fi.Free(Fl.Tail(bs), Fi.Boot.names(Fl.Boot(bs)), Rl.Body.pieces(Fl.Boot(bs)))

def Asks(+bs: Fi.Bodies(), +most: U32) -> Bool:
  Top.fits(bs, most) && (Free(bs) && (LabelsFit(Whole(bs)) && Few(Whole(bs), Lim())))

def Fresh(+bs: Fi.Bodies(), +most: U32) -> Bool:
  Maybe.is_some(&2, List<&2, Word(8n)>, C.Bodies.bytes.of(Lk.Box{}, bs, most))

def fresh.is(+bs: Fi.Bodies(), +most: U32) -> {Fresh(bs, most) == Asks(bs, most) : Bool}:
  +all = Whole(bs)
  +uniq = Maybe.is_some(&2, Pl.Places, Lk.Bodies.unique(all, Pl.Places.none()))
  +rest = LabelsFit(all) && Few(all, Lim())
  Equal.trans(Bool, Fresh(bs, most), Maybe.is_some(&2, Words(), Lk.Program.code.box(Lk.Box{}, bs, most)), Asks(bs, most),
    map.some(Words(), List<&2, Word(8n)>, ws => C.Code.bytes.box(Lk.Box{}, ws), Lk.Program.code.box(Lk.Box{}, bs, most)),
    (%Fn.unique.is(all, Pl.Places.none(), Nm.Trie.empty{}, 0n, Fn.Sync.none{{==}, {==}}) : {Maybe.is_some(&2, Words(), Lk.Program.code.box(Lk.Box{}, bs, most)) == (Top.fits(bs, most) && (_ && rest)) : Bool};
      go.some(Top.fits(bs, most), Lk.Box.regs(Lk.Box{}), bs, Fl.Top(bs), Lim(), all, {==})))

# What the linker asks of a row
# -----------------------------

def out.sized(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> M.Sized([Cd.Out.body(o, f, k)]):
  match o:
    case Cd.Out{+n, +top, +xs}:
      ({==}, Unit{})

def out.full(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> Z.Le(1n, Z.Body.len(Cd.Out.body(o, f, k))):
  match o:
    case Cd.Out{+n, +top, +xs}:
      K.le.of_zero(Z.Len(Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})))

def Boot.width(+room: Bool, +bs: Fi.Bodies()) -> Nat:
  Bool.pick(Nat, room, B.Boot.most(), R.Size(Fl.Boot(bs)))

def tail.sized(+bs: Fi.Bodies(), +s: M.Sized(bs)) -> M.Sized(Fl.Tail(bs)):
  ({==}, s)

def tail.full(+bs: Fi.Bodies(), +f: Z.Full(bs)) -> Z.Full(Fl.Tail(bs)):
  (out.full(Lk.Turn.out(), Lk.Fn.turn(), 0n), f)

def Room.of(+bs: Fi.Bodies()) -> Bool:
  Nat.is_le(Rl.Bodies.width(Fl.Tail(bs), Nat.add(5n, B.Boot.most())), U32.to_nat(Lim()))

def row.words(+room: Bool, +bs: Fi.Bodies()) ->
  {Z.Lens(L.Placed(Fl.Cells(bs, Boot.width(room, bs)))) ==
    Nat.add(Nat.add(Z.Body.len(Fl.Boot(bs)), Nat.sub(Boot.width(room, bs), R.Size(Fl.Boot(bs)))), Z.Lens(Fl.Tail(bs))) : Nat}:
  +boot = Fl.Boot(bs)
  +p = Rl.Body.pieces(boot)
  +w = Boot.width(room, bs)
  %Z.news.lens(Fl.Tail(bs), p) : {Z.Lens(L.Placed(Fl.Cells(bs, w))) == Nat.add(Nat.add(Z.Body.len(boot), Nat.sub(w, R.Size(boot))), _) : Nat}
  Z.cell.lens(0n, w, p, boot, Fl.Tail(bs), p)

# the two tests of the size
def room.is(+bs: Fi.Bodies(), +room: Bool, +n: Nat, +g: Sa.Good(Fl.Cells(bs, Boot.width(room, bs)), n), +s: M.Sized(bs), +er: {Room.of(bs) == room : Bool}) ->
  {Fl.Room(Fl.Cells(bs, Boot.width(room, bs))) == Few(Whole(bs), Lim()) : Bool}:
  +boot = Fl.Boot(bs)
  +w = Boot.width(room, bs)
  +cs = Fl.Cells(bs, w)
  +lim = U32.to_nat(Lim())
  +pages = Lk.Frames.pages(Fl.Top(bs))
  +end = Few(Whole(bs), Lim())
  %Equal.sym(Ed.Measure, Ed.Bodies.measure(M.Slots(cs)), Ed.Measure{Lk.Bodies.top(Sa.Funs(cs), 8n), List.length(&2, U32, M.Words(cs))}, M.slots.sum(cs, n, g)) :
    {Nat.is_le(Nat.add(5n, Ed.Measure.count(_)), lim) == end : Bool}
  %Equal.sym(Nat, List.length(&2, U32, M.Words(cs)), Z.Lens(L.Placed(cs)), Z.link.lens(L.Placed(cs), Lk.Bodies.places(L.Placed(cs)), M.Labels(cs))) : {Nat.is_le(Nat.add(5n, _), lim) == end : Bool}
  %Equal.sym(Nat, Z.Lens(L.Placed(cs)), Nat.add(Nat.add(Z.Body.len(boot), Nat.sub(w, R.Size(boot))), Z.Lens(Fl.Tail(bs))), row.words(room, bs)) : {Nat.is_le(Nat.add(5n, _), lim) == end : Bool}
  Z.room.same(room, boot, Fl.Tail(bs), B.Boot.most(), Lim(), (%Z.width.is(Fl.Tail(bs), Nat.add(5n, B.Boot.most())) : {Nat.is_le(_, lim) == room : Bool}; er),
    out.sized(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), pages), Lk.Fn.boot(), 0n), B.boot.le(pages), tail.sized(bs, s))

def tests.two(t: Bool, r: Bool, l: Bool) -> {Ct.And.then(t && r, u => Ct.And.then(l, v => True{})) == (t && (l && r)) : Bool}:
  match t r l:
    case False{} _ _:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def tests.are(a: Bool, t: Bool, r: Bool, l: Bool, k: Bool, ea: {a == True{} : Bool}, ek: {k == False{} : Bool}) ->
  {Ct.And.then(a && t && r, u => Ct.And.then(l, v => Bool.not(k))) == (t && (True{} && (l && r))) : Bool}:
  match a k:
    case False{} _:
      K.ff({False{} == (t && (l && r)) : Bool}, ea)
    case True{} True{}:
      K.ft({Ct.And.then(t && r, u => Ct.And.then(l, v => False{})) == (t && (l && r)) : Bool}, ek)
    case True{} False{}:
      tests.two(t, r, l)

# what a good row is asked
def row.fits(+bs: Fi.Bodies(), +room: Bool, +n: Nat, +g: Sa.Good(Fl.Cells(bs, Boot.width(room, bs)), n), +s: M.Sized(bs), +er: {Room.of(bs) == room : Bool}, +most: U32, +fit: {Nt.Nat.fits(n) == True{} : Bool}, +ef: {Free(bs) == True{} : Bool}) ->
  {Fl.Fits(Fl.Cells(bs, Boot.width(room, bs)), most) == Asks(bs, most) : Bool}:
  +w = Boot.width(room, bs)
  +cs = Fl.Cells(bs, w)
  +count = Nt.Nat.fits(Ed.Places.count(Sa.Slots.places(cs)))
  +lab = LabelsFit(Whole(bs))
  %Equal.sym(Bool, Free(bs), True{}, ef) : {Fl.Fits(cs, most) == (Top.fits(bs, most) && (_ && (lab && Few(Whole(bs), Lim())))) : Bool}
  %room.is(bs, room, n, g, s, er) : {Fl.Fits(cs, most) == (Top.fits(bs, most) && (True{} && (lab && _))) : Bool}
  %Fl.linked.top(bs, w, n, g) : {Fl.Fits(cs, most) == (Nat.is_le(_, U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))) && (True{} && (lab && Fl.Room(cs)))) : Bool}
  %Fl.cells.funs(bs, w) : {Fl.Fits(cs, most) == (Fl.Tops(cs, most) && (True{} && (Lk.Labels.fit(Lk.Labels.of(_, Lb.Labels.none())) && Fl.Room(cs)))) : Bool}
  tests.are(count, Fl.Tops(cs, most), Fl.Room(cs), Lk.Labels.fit(M.Labels(cs)), Ed.Tree.lack(M.Slots(cs), Sa.Slots.places(cs)),
    (%Equal.sym(Nat, Ed.Places.count(Sa.Slots.places(cs)), n, Equal.trans(Nat, Ed.Places.count(Sa.Slots.places(cs)), R.Len(R.Frags(cs)), n, M.slots.count(cs), M.len.count(cs, n, g))) : {Nt.Nat.fits(_) == True{} : Bool}; fit),
    Fk.row.lack(cs, n, g))

# The step
# --------

def finish.fits(+bs: Fi.Bodies(), +w: Nat, +js: List<&2, Nat>, +plan: Rl.Plan, +most: U32) ->
  {Fit(Ed.Step.finish(Ed.Delta{Sa.Slots.places(Fl.Cells(bs, w)), S.Labels(R.Frags(Fl.Cells(bs, w)), Lb.Labels.none()), M.Slots(Fl.Cells(bs, w)), True{}, js}, 8n, 0n, Nil{}, True{}, Lk.Box{}, plan, most)) ==
    Fl.Fits(Fl.Cells(bs, w), most) : Bool}:
  +cs = Fl.Cells(bs, w)
  %Equal.sym(Lb.Labels, S.Labels(R.Frags(cs), Lb.Labels.none()), M.Labels(cs), Sa.labels.same(cs, Lb.Labels.none())) :
    {Fit(Ed.Step.finish(Ed.Delta{Sa.Slots.places(cs), _, M.Slots(cs), True{}, js}, 8n, 0n, Nil{}, True{}, Lk.Box{}, plan, most)) == Fl.Fits(cs, most) : Bool}
  {==}

def update.fits(d: Rl.Relocation, +bs: Fi.Bodies(), +w: Nat, +n: Nat, +g: Sa.Good(Fl.Cells(bs, w), n), +fit: {Nt.Nat.fits(n) == True{} : Bool}, +s: Fi.State(Fl.Cells(bs, w), d), +start: Fi.Bodies(), +hs: Rl.Objects(), +most: U32) ->
  {Fit(Fl.First(Rl.Update.of(d, start, hs, True{}, 0n), most)) == Fl.Fits(Fl.Cells(bs, w), most) : Bool}:
  match d:
    case Rl.Relocation.duplicate{}:
      K.ft({False{} == Fl.Fits(Fl.Cells(bs, w), most) : Bool}, s)
    case Rl.Relocation{Rl.Store{+names, +ct, +t, +count}, +js}:
      +cs = Fl.Cells(bs, w)
      +xs = R.Frags(cs)
      +end = Fl.Fits(cs, most)
      +en = Fi.state.names(cs, names, ct, t, count, js, s)
      +ec = Fi.row.end(cs, 0n, n, count, M.good.row(cs, n, g), Fi.state.row(cs, names, ct, t, count, js, s))
      +plan : Rl.Plan = Rl.Plan{start, hs, Rl.Store{Sa.Names.of(cs), ct, t, n}}
      %ec : {Fit(Fl.First(Rl.Update.of(Fi.Store.at(names, ct, t, _, js), start, hs, True{}, 0n), most)) == end : Bool}
      %Equal.sym(R.Names(), names, Sa.Names.of(cs), en) : {Fit(Fl.First(Rl.Update.of(Fi.Store.at(_, ct, t, n, js), start, hs, True{}, 0n), most)) == end : Bool}
      %Equal.sym(Bool, Nt.Nat.fits(n), True{}, fit) :
        {Fit(Fl.First(Ct.If(~Rl.Update, _, u => Rl.Update{plan, True{}, Rl.Changes.list(0n, n, js)}, u => Rl.Update.duplicate{}), most)) == end : Bool}
      %Equal.sym(P.Fs(), Rl.Changes.list(0n, n, js), xs, Fl.changes.are(cs, n, g, js, Fi.state.holds(cs, names, ct, t, count, js, s))) :
        {Fit(Fl.First(Rl.Update{plan, True{}, _}, most)) == end : Bool}
      %Equal.sym(Ed.Delta, Ed.Delta.put.bodies(xs, Sa.Names.of(cs), Ed.Delta{Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, True{}, Nil{}}),
        Ed.Delta{Sa.Slots.places(cs), S.Labels(xs, Lb.Labels.none()), M.Slots(cs), True{}, S.Dirty(xs, 0n, Nil{})},
        S.puts.are(xs, 0n, Sa.Names.of(cs), Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, True{}, Nil{}, n, M.good.small(cs, n, g), M.good.fit(cs, n, g), Tr.indexed.none(), {==}, S.absent.none(xs, 0n))) :
        {Fit(Ed.Step.finish(_, 8n, 0n, Nil{}, True{}, Lk.Box{}, plan, most)) == end : Bool}
      finish.fits(bs, w, S.Dirty(xs, 0n, Nil{}), plan, most)

def false.by(b: Bool, h: {b == True{} : Bool} -> {True{} == False{} : Bool}) -> {False{} == b : Bool}:
  match b:
    case True{}:
      K.ft({False{} == True{} : Bool}, h({==}))
    case False{}:
      {==}

# with too many pieces the fresh program has too many words
def many.pieces(+bs: Fi.Bodies(), +most: U32, +f: Z.Full(bs), +en: {Nt.Nat.fits(Fi.End(Fl.Tail(bs), Rl.Body.pieces(Fl.Boot(bs)))) == False{} : Bool}, +h: {Asks(bs, most) == True{} : Bool}) -> {True{} == False{} : Bool}:
  +boot = Fl.Boot(bs)
  +lab = LabelsFit(Whole(bs))
  +few = Few(Whole(bs), Lim())
  +one = K.and.r(Top.fits(bs, most), Free(bs) && (lab && few), h)
  +two = K.and.r(Free(bs), lab && few, one)
  +le = K.and.r(lab, few, two)
  K.sym_trans(Bool, Nt.Nat.fits(Fi.End(Fl.Tail(bs), Rl.Body.pieces(boot))), True{}, False{},
    Z.pieces.fit(boot, Fl.Tail(bs), Lim(), {==}, out.full(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(Fl.Top(bs))), Lk.Fn.boot(), 0n), tail.full(bs, f), le), en)

def pack.fits(free: Bool, fit: Bool, +bs: Fi.Bodies(), +room: Bool, +sized: M.Sized(bs), +full: Z.Full(bs), +start: Fi.Bodies(), +hs: Rl.Objects(), +most: U32, +er: {Room.of(bs) == room : Bool},
  +ef: {Free(bs) == free : Bool}, +en: {Nt.Nat.fits(Fi.End(Fl.Tail(bs), Rl.Body.pieces(Fl.Boot(bs)))) == fit : Bool},
  +c: M.Ends(free, Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(Fl.Boot(bs), Boot.width(room, bs))), Fi.End(Fl.Tail(bs), Rl.Body.pieces(Fl.Boot(bs))))) ->
  {Fit(Fl.First(Rl.Update.of(Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(Fl.Boot(bs), Boot.width(room, bs))), start, hs, True{}, 0n), most)) == Asks(bs, most) : Bool}:
  match free fit:
    case False{} _:
      +d = Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(Fl.Boot(bs), Boot.width(room, bs)))
      %Equal.sym(Rl.Relocation, d, Rl.Relocation.duplicate{}, c) : {Fit(Fl.First(Rl.Update.of(_, start, hs, True{}, 0n), most)) == Asks(bs, most) : Bool}
      %Equal.sym(Bool, Free(bs), False{}, ef) : {False{} == (Top.fits(bs, most) && (_ && (LabelsFit(Whole(bs)) && Few(Whole(bs), Lim())))) : Bool}
      Equal.sym(Bool, Bool.and(Top.fits(bs, most), False{}), False{}, K.and.f(Top.fits(bs, most)))
    case True{} False{}:
      +d = Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(Fl.Boot(bs), Boot.width(room, bs)))
      %Equal.sym(Rl.Update, Rl.Update.of(d, start, hs, True{}, 0n), Rl.Update.duplicate{}, Fl.update.many(d, Fi.End(Fl.Tail(bs), Rl.Body.pieces(Fl.Boot(bs))), en, c, start, hs)) :
        {Fit(Fl.First(_, most)) == Asks(bs, most) : Bool}
      false.by(Asks(bs, most), h => many.pieces(bs, most, full, en, h))
    case True{} True{}:
      +boot = Fl.Boot(bs)
      +w = Boot.width(room, bs)
      +p = Rl.Body.pieces(boot)
      +n = Fi.End(Fl.Tail(bs), p)
      +small = Fl.fits.small(n, en)
      +d = Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(boot, w))
      +st = Fi.pack.state(boot, w, Fl.Tail(bs), n, small, K.le.refl(n), ef)
      +cs = Fl.Cells(bs, w)
      +good : Sa.Good(cs, n) = (small, (Fl.state.row(d, cs, n, st, c), ((M.real.out(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(Fl.Top(bs))), Lk.Fn.boot(), 0n, 0n, w, p, B.width.le(room, Lk.Frames.pages(Fl.Top(bs)))),
        M.news.reals(Fl.Tail(bs), p, tail.sized(bs, sized))), {==})))
      Equal.trans(Bool, Fit(Fl.First(Rl.Update.of(d, start, hs, True{}, 0n), most)), Fl.Fits(cs, most), Asks(bs, most),
        update.fits(d, bs, w, n, good, en, st, start, hs, most), row.fits(bs, room, n, good, sized, er, most, en, ef))

def Start(+r: Ed.Runtime, +es: List<&2, Be.Edit<Fi.Bodies()>>) -> Fi.Bodies():
  Rl.Objects.first(es, List.append(&2, Cd.Body, Ed.Runtime.rt(r), Ed.Runtime.start(r)))

# LAW: for real functions, the first link and the fresh build fit or do not fit together
def width.is(+bs: Fi.Bodies()) -> {Bool.pick(Nat, Nat.is_le(Rl.Bodies.width(Fl.Tail(bs), Nat.add(5n, B.Boot.most())), U32.to_nat(Lk.Box.limit(Lk.Box{}))), B.Boot.most(), R.Size(Fl.Boot(bs))) == Boot.width(Room.of(bs), bs) : Nat}:
  {==}

def first.fits(+r: Ed.Runtime, +es: List<&2, Be.Edit<Fi.Bodies()>>, +most: U32, +sized: M.Sized(Start(r, es)), +full: Z.Full(Start(r, es))) ->
  {Fit(Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, most)) == Fresh(Start(r, es), most) : Bool}:
  +bs = Start(r, es)
  +boot = Fl.Boot(bs)
  +p = Rl.Body.pieces(boot)
  +room = Room.of(bs)
  %Equal.sym(Bool, Fresh(bs, most), Asks(bs, most), fresh.is(bs, most)) : {Fit(Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, most)) == _ : Bool}
  %Equal.sym(M.Out(), Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, most), Fl.First(Rl.Update.of(Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(Fl.Boot(bs), Bool.pick(Nat, Nat.is_le(Rl.Bodies.width(Fl.Tail(bs), Nat.add(5n, B.Boot.most())), U32.to_nat(Lk.Box.limit(Lk.Box{}))), B.Boot.most(), R.Size(Fl.Boot(bs))))), Ed.Runtime.start(r), Rl.Objects.edit(es, Hm.Homes.none(Fi.Bodies())), True{}, 0n), most), Fl.first.step(r, es, most, bs, Rl.Objects.edit(es, Hm.Homes.none(Fi.Bodies())), {==}, {==})) : {Fit(_) == Asks(bs, most) : Bool}
  %Equal.sym(Nat, Bool.pick(Nat, Nat.is_le(Rl.Bodies.width(Fl.Tail(bs), Nat.add(5n, B.Boot.most())), U32.to_nat(Lk.Box.limit(Lk.Box{}))), B.Boot.most(), R.Size(Fl.Boot(bs))), Boot.width(Room.of(bs), bs), width.is(bs)) : {Fit(Fl.First(Rl.Update.of(Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(Fl.Boot(bs), _)), Ed.Runtime.start(r), Rl.Objects.edit(es, Hm.Homes.none(Fi.Bodies())), True{}, 0n), most)) == Asks(bs, most) : Bool}
  pack.fits(Free(bs), Nt.Nat.fits(Fi.End(Fl.Tail(bs), p)), bs, room, sized, full, Ed.Runtime.start(r), Rl.Objects.edit(es, Hm.Homes.none(Fi.Bodies())), most, {==}, {==}, {==},
    Fl.boot.ends(boot, Boot.width(room, bs), Fl.Tail(bs)))
