# The first lane at a call, for the laws on blocks
# ================================================
#
# The state of the lanes (lanes_now.bend) says of the first lane at a call where its memory is and what its registers have. The laws on a block and on the end of a turn ask for Lane.tight and Lane.all of ./lanes_block.bend.
# LEMMA tight, LEMMA words: the first gives the second. The places of a lane that has the start of its first nursery at 960 + w. Two premises are no part of the state yet: that no place is before the word 32 (Past; the state says 4), and
# that the old space starts behind the start of the layout (more). A third one is hidden in Us: that the register 28 has the start of the old space.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/state.bend as St
import ./lanes_state.bend as S
import ./lanes_make_numbers.bend as Mn
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nm
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_block.bend as Bl
import ./lanes_halt_trees.bend as Tr

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# Places without the empty ones
# -----------------------------

# each place is at lo or behind it
def Past(ps: Spots(), +lo: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, _}, rest}:
      Gc.And(Gc.Le(lo, a), Past(rest, lo))

def cells(ps: Spots()) -> Sh.Cells(Bl.Some.words(ps)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest}:
      cells(rest)
    case Con{Gc.Spot{_, 1n+_}, rest}:
      cells(rest)

def high(ps: Spots(), h: Past(ps, 32n)) -> Sh.High(Bl.Some.words(ps)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t}:
      high(rest, t)
    case Con{Gc.Spot{+a, 1n+_}, rest} Tuple{l, t}:
      (K.le.trans(4n, 32n, a, {==}, l), high(rest, t))

def apart(ps: Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ps, a, n)) -> Hp.Spots.apart(Bl.Some.words(ps), a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t}:
      apart(rest, a, n, t)
    case Con{Gc.Spot{_, 1n+_}, rest} Tuple{c, t}:
      (c, apart(rest, a, n, t))

def within(ps: Spots(), +old: Nat, +top: Nat, +le: Gc.Le(old, top), h: Past(ps, 32n), g: S.Spots.below(ps, old)) -> Ap.Within(Bl.Some.words(ps), 32n, top):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t} Tuple{_, u}:
      within(rest, old, top, le, t, u)
    case Con{Gc.Spot{+a, 1n++n}, rest} Tuple{l, t} Tuple{b, u}:
      ((l, K.le.trans(Nat.add(1n+n, a), old, top, (%K.add.comm(a, 1n+n) : Gc.Le(_, old); b), le)), within(rest, old, top, le, t, u))

def side(+a: Nat, +n: Nat, +lo: Nat, +hi: Nat, h: Gc.Alt(Gc.Le(Nat.add(Nat.sub(hi, lo), lo), a), Gc.Le(Nat.add(n, a), lo))) -> Gc.Alt(Gc.Le(Nat.add(n, a), lo), Gc.Le(hi, a)):
  match h:
    case Inl{e}:
      Inr{K.le.trans(hi, Nat.add(Nat.sub(hi, lo), lo), a, Ap.end.up(lo, hi), e)}
    case Inr{e}:
      Inl{e}

def far(ps: Spots(), +lo: Nat, +hi: Nat, +old: Nat, +ens: Nat, h: Hp.Spots.apart(ps, lo, Nat.sub(hi, lo)), g: S.Spots.below(ps, old)) -> Sm.Spots.far(Bl.Some.words(ps), lo, hi, old, ens):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t} Tuple{_, u}:
      far(rest, lo, hi, old, ens, t, u)
    case Con{Gc.Spot{+a, 1n++n}, rest} Tuple{c, t} Tuple{b, u}:
      (side(a, 1n+n, lo, hi, c), (Inl{(%K.add.comm(a, 1n+n) : Gc.Le(_, old); b)}, far(rest, lo, hi, old, ens, t, u)))

# Two lists of places
# -------------------

def past.app(ps: Spots(), +qs: Spots(), +lo: Nat, h: Past(Ap.app(ps, qs), lo)) -> Gc.And(Past(ps, lo), Past(qs, lo)):
  match ps h:
    case Nil{} g:
      (Unit{}, g)
    case Con{Gc.Spot{+a, _}, rest} Tuple{c, t}:
      +r = past.app(rest, qs, lo, t)
      ((c, L.fst(Past(rest, lo), Past(qs, lo), r)), L.snd(Past(rest, lo), Past(qs, lo), r))

def past.join(ps: Spots(), +qs: Spots(), +lo: Nat, a: Past(ps, lo), b: Past(qs, lo)) -> Past(Ap.app(ps, qs), lo):
  match ps a:
    case Nil{} _:
      b
    case Con{Gc.Spot{+x, _}, rest} Tuple{c, t}:
      (c, past.join(rest, qs, lo, t, b))

def below.join(ps: Spots(), +qs: Spots(), +old: Nat, a: S.Spots.below(ps, old), b: S.Spots.below(qs, old)) -> S.Spots.below(Ap.app(ps, qs), old):
  match ps a:
    case Nil{} _:
      b
    case Con{Gc.Spot{+x, +n}, rest} Tuple{c, t}:
      (c, below.join(rest, qs, old, t, b))

def apart.join(ps: Spots(), +qs: Spots(), +ls: Spots(), a: Ap.Apart(ps, ls), b: Ap.Apart(qs, ls)) -> Ap.Apart(Ap.app(ps, qs), ls):
  match ps a:
    case Nil{} _:
      b
    case Con{Gc.Spot{+x, +n}, rest} Tuple{c, t}:
      (c, apart.join(rest, qs, ls, t, b))

# The places that the lane may not touch
# --------------------------------------

def Others(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +rest: List<&2, S.Lane>) -> Spots():
  Ap.app(shown, Ap.app(notes, S.Spaces.spans(rest, y)))

def All(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +s: S.Space, +rest: List<&2, S.Lane>) -> Spots():
  Ap.app(shown, Ap.app(notes, Ap.app(S.Space.spans(y, s), S.Spaces.spans(rest, y))))

def others.apart(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +s: S.Space, +rest: List<&2, S.Lane>, +h: S.Yes(S.Spots.are_apart(All(y, shown, notes, s, rest)))) -> Ap.Apart(S.Space.spans(y, s), Others(y, shown, notes, rest)):
  +sp = S.Space.spans(y, s)
  +rs = S.Spaces.spans(rest, y)
  +r1 = Ap.app(notes, Ap.app(sp, rs))
  +a = {Ap.are.app(shown, r1, h) : Gc.And(S.Yes(S.Spots.are_apart(r1)), Ap.Apart(shown, r1))}
  +b = {Ap.are.app(notes, Ap.app(sp, rs), L.fst(S.Yes(S.Spots.are_apart(r1)), Ap.Apart(shown, r1), a)) : Gc.And(S.Yes(S.Spots.are_apart(Ap.app(sp, rs))), Ap.Apart(notes, Ap.app(sp, rs)))}
  +c = {Ap.are.app(sp, rs, L.fst(S.Yes(S.Spots.are_apart(Ap.app(sp, rs))), Ap.Apart(notes, Ap.app(sp, rs)), b)) : Gc.And(S.Yes(S.Spots.are_apart(rs)), Ap.Apart(sp, rs))}
  +a2 = {L.snd(Ap.Apart(shown, notes), Ap.Apart(shown, Ap.app(sp, rs)), Ap.apart.right(shown, notes, Ap.app(sp, rs), L.snd(S.Yes(S.Spots.are_apart(r1)), Ap.Apart(shown, r1), a))) : Ap.Apart(shown, Ap.app(sp, rs))}
  +a3 = {L.fst(Ap.Apart(shown, sp), Ap.Apart(shown, rs), Ap.apart.right(shown, sp, rs, a2)) : Ap.Apart(shown, sp)}
  +b3 = {L.fst(Ap.Apart(notes, sp), Ap.Apart(notes, rs), Ap.apart.right(notes, sp, rs, L.snd(S.Yes(S.Spots.are_apart(Ap.app(sp, rs))), Ap.Apart(notes, Ap.app(sp, rs)), b))) : Ap.Apart(notes, sp)}
  +c3 = {Ap.apart.sym(sp, rs, L.snd(S.Yes(S.Spots.are_apart(rs)), Ap.Apart(sp, rs), c)) : Ap.Apart(rs, sp)}
  Ap.apart.sym(Others(y, shown, notes, rest), sp, apart.join(shown, Ap.app(notes, rs), sp, a3, apart.join(notes, rs, sp, b3, c3)))

def others.past(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +s: S.Space, +rest: List<&2, S.Lane>, h: Past(All(y, shown, notes, s, rest), 32n)) -> Gc.And(Past(Others(y, shown, notes, rest), 32n), Past(S.Space.spans(y, s), 32n)):
  +sp = S.Space.spans(y, s)
  +rs = S.Spaces.spans(rest, y)
  +a = {past.app(shown, Ap.app(notes, Ap.app(sp, rs)), 32n, h) : Gc.And(Past(shown, 32n), Past(Ap.app(notes, Ap.app(sp, rs)), 32n))}
  +b = {past.app(notes, Ap.app(sp, rs), 32n, L.snd(Past(shown, 32n), Past(Ap.app(notes, Ap.app(sp, rs)), 32n), a)) : Gc.And(Past(notes, 32n), Past(Ap.app(sp, rs), 32n))}
  +c = {past.app(sp, rs, 32n, L.snd(Past(notes, 32n), Past(Ap.app(sp, rs), 32n), b)) : Gc.And(Past(sp, 32n), Past(rs, 32n))}
  (past.join(shown, Ap.app(notes, rs), 32n, L.fst(Past(shown, 32n), Past(Ap.app(notes, Ap.app(sp, rs)), 32n), a), past.join(notes, rs, 32n, L.fst(Past(notes, 32n), Past(Ap.app(sp, rs), 32n), b), L.snd(Past(sp, 32n), Past(rs, 32n), c))), L.fst(Past(sp, 32n), Past(rs, 32n), c))

# The lane
# --------

# the registers from 16 on. Those that no function reads are blank
def Us(+start: Nat, +lim: Nat, +base: Nat, +old: Nat) -> Words():
  [St.Blank(), St.Blank(), St.Blank(), St.Blank(), Nt.Wd.adr{start}, Nt.Wd.adr{old}, Nt.Wd.num{0n}, St.Blank(), St.Blank(), Nt.Wd.adr{lim}, St.Blank(), Nt.Wd.adr{base}, Nt.Wd.adr{old}]

def Place(+y: Rt.Layout, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +shown: Spots(), +notes: Spots(), +rest: List<&2, S.Lane>, +x: Nat) -> Bl.Where:
  Bl.Where{R.Places{start, lim, old}, Us(start, lim, Nat.add(960n, w), old), Bl.Some.words(Others(y, shown, notes, rest)), w, x, None{}}

def old.end(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, r: Gc.Regs, +new: Spots(), +olds: Spots(), h: S.Space.fit(y, S.Space{start, lim, base, old, r, S.Lay{new, olds}})) -> Gc.Le(old, Gc.Regs.end(r)):
  match r h:
    case Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next} Tuple{_, Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, aged}}, +far}}}}}}:
      K.le.trans(old, top, end, Ap.aged.le(olds, old, top, Gc.Wd.place(from), aged), far)
    case Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next} Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, aged}}, Tuple{+near, Tuple{+far, _}}}}}}}}}:
      K.le.trans(old, hp, end, Ap.aged.le(olds, old, hp, Gc.Wd.place(from), aged), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), l), end, near, far))

def fits(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, r: Gc.Regs, +new: Spots(), +olds: Spots(), h: S.Space.fit(y, S.Space{start, lim, base, old, r, S.Lay{new, olds}})) -> Lc.Fits(y, R.Places{start, lim, old}, r, new, olds):
  match r h:
    case Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next} Tuple{_, g}:
      g

def place(+y: Rt.Layout, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +end: Nat, +shown: Spots(), +notes: Spots(), +rest: List<&2, S.Lane>, +ens: Nat, +pw: Gc.Le(32n, w), +bs: Gc.Le(Nat.add(960n, w), start), +so: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old), +more: Gc.Le(1n+Rt.Layout.start(y), old),
  +pa: Past(Others(y, shown, notes, rest), 32n), +be: S.Spots.below(Others(y, shown, notes, rest), old),
  +ap: Gc.And(Hp.Spots.apart(Others(y, shown, notes, rest), w, 960n), Hp.Spots.apart(Others(y, shown, notes, rest), start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)))) ->
  Lc.Place(y, R.Places{start, lim, old}, Gc.Lim.none{}, Bl.Some.words(Others(y, shown, notes, rest)), Us(start, lim, Nat.add(960n, w), old), w, ens):
  +ps = Others(y, shown, notes, rest)
  +hi = Nat.add(Rt.Layout.spare(y), lim)
  +a1 = {L.fst(Hp.Spots.apart(ps, w, 960n), Hp.Spots.apart(ps, start, Nat.sub(hi, start)), ap) : Hp.Spots.apart(ps, w, 960n)}
  +a2 = {L.snd(Hp.Spots.apart(ps, w, 960n), Hp.Spots.apart(ps, start, Nat.sub(hi, start)), ap) : Hp.Spots.apart(ps, start, Nat.sub(hi, start))}
  ((({==}, ({==}, {==})), ({==}, ({==}, {==}))), (Unit{}, ((K.le.trans(4n, 32n, w, {==}, pw), (bs, (so, more))), ((cells(ps), high(ps, pa)), (apart(ps, w, 960n, a1), far(ps, start, hi, old, ens, a2, be))))))

# What the lane sees
# ------------------

# LEMMA tight
def tight.of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +m: Words(), +shown: Spots(), +notes: Spots(), +rest: List<&2, S.Lane>, +x: Nat, +pg: Nat, +oks: List<&2, Bool>, +zs: Gc.Tree,
  +fit: S.Space.fit(y, S.Space{start, lim, Nat.add(960n, w), old, r, S.Lay{new, olds}}), +pl: Lc.Place(y, R.Places{start, lim, old}, Gc.Lim.none{}, Bl.Some.words(Others(y, shown, notes, rest)), Us(start, lim, Nat.add(960n, w), old), w, Nat.mul(max, Nt.Page.words())),
  +pa: Past(Others(y, shown, notes, rest), 32n), +be: S.Spots.below(Others(y, shown, notes, rest), old), +end: {Gc.Regs.end(r) == Nat.mul(pg, Nt.Page.words()) : Nat}, +f1: Gc.Le(Rt.Layout.pages(y), pg), +f2: Gc.Le(pg, max), +f3: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +flat: Ah.Flats(m, max), +room: Gc.Regs.room(r, 0n),
  ys: Hp.Ex(Gc.Tree, ys => Gc.And(Bl.Stands(zs, ys, m), Gc.And(Lq.Marks(m, w, Gc.Tree.count(ys), x), Sh.Sees.list(ys, m, new, olds, Bl.Some.words(Others(y, shown, notes, rest)), 1n+w))))) ->
  Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Place(y, start, lim, w, old, shown, notes, rest, x), Ss.Here{m, r, Hp.Eng{pg, max, oks}, new, olds}, zs):
  (+zy, (sd, (+mk, +se))) = ys
  (pl, ((zy, (sd, (fits(y, start, lim, Nat.add(960n, w), old, r, new, olds, fit), (end, ((f2, f3), (f1, ((Unit{}, Unit{}), (mk, (se, Unit{}))))))))),
    (within(Others(y, shown, notes, rest), old, Nat.mul(pg, Nt.Page.words()), (%end : Gc.Le(old, _); old.end(y, start, lim, Nat.add(960n, w), old, r, new, olds, fit)), pa, be), ({==}, (flat, room)))))

# The words of the call
# ---------------------

def has(ps: Spots(), +a: Nat, +n: Nat, +some: Gc.Le(1n, n), h: Gc.Spots.has(ps, a, n)) -> Gc.Spots.has(Bl.Some.words(ps), a, n):
  match ps h:
    case Nil{} e:
      match e:
    case Con{Gc.Spot{_, 0n}, _} Inl{Tuple{_, e}}:
      K.ff(Gc.Spots.has(Bl.Some.words(ps), a, n), (%Equal.sym(Nat, 0n, n, e) : Gc.Le(1n, _); some))
    case Con{Gc.Spot{_, 0n}, rest} Inr{t}:
      has(rest, a, n, some, t)
    case Con{Gc.Spot{_, 1n+_}, _} Inl{e}:
      Inl{e}
    case Con{Gc.Spot{_, 1n+_}, rest} Inr{t}:
      Inr{has(rest, a, n, some, t)}

# the shown cells and more places, without the empty ones
def Wide(+shown: Spots(), +qs: Spots()) -> Spots():
  Bl.Some.words(Ap.app(shown, qs))

def Kids(+xs: Gc.Tree, +m: Words(), +shown: Spots(), +qs: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+a: Nat -> Sh.Sees.list(xs, m, new, old, shown, a) -> Sh.Sees.list(xs, m, new, old, Wide(shown, qs), a)

def wide.where(+t: Nt.Cell, +xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +shown: Spots(), +qs: Spots(), +a: Nat, +some: Gc.Le(1n, Gc.Tree.count(xs)), wh: Sh.Where(t, xs, m, new, old, shown, a), ih: Kids(xs, m, shown, qs)) -> Sh.Where(t, xs, m, new, old, Wide(shown, qs), a):
  match wh:
    case Inl{(has0, kids)}:
      Inl{(has0, ih(new, old, a, kids))}
    case Inr{Inl{(has0, kids)}}:
      Inr{Inl{(has0, ih(Nil{}, Gc.Spots.gen(old, a), a, kids))}}
    case Inr{Inr{Inl{(has0, (b, kids))}}}:
      Inr{Inr{Inl{(has(Ap.app(shown, qs), a, Gc.Tree.count(xs), some, Sh.has.left(shown, qs, a, Gc.Tree.count(xs), has0)), (b, ih(Nil{}, Nil{}, a, kids)))}}}
    case Inr{Inr{Inr{f}}}:
      Inr{Inr{Inr{f}}}

def wide.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +shown: Spots(), +qs: Spots(), +w: Nt.Wd, h: Sh.Cell.of(t, d, xs, m, new, old, shown, w), ih: Kids(xs, m, shown, qs)) -> Sh.Sees.at(Gc.Tree.cell{t, d, xs}, m, new, old, Wide(shown, qs), Gc.At.word{w}):
  (+a, (+o, (e, (size, (+some, wh))))) = h
  Sh.cell.out(t, d, xs, m, new, old, Wide(shown, qs), a, o, w, e, (size, (some, wide.where(t, xs, m, new, old, shown, qs, a, some, wh, ih))))

# with more places a word holds what it held
def wide(x: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +shown: Spots(), +qs: Spots(), p: Gc.At, h: Sh.Sees.at(x, m, new, old, shown, p)) -> Sh.Sees.at(x, m, new, old, Wide(shown, qs), p):
  match x p h:
    case Gc.Tree.leaf{_} Gc.At.word{_} g:
      g
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w} g:
      wide.cell(t, d, xs, m, new, old, shown, qs, w, Sh.cell.inv(t, d, xs, m, new, old, shown, w, g), +new1 => +old1 => +a => h0 => wide(xs, m, new1, old1, shown, qs, Gc.At.list{a}, h0))
    case Gc.Tree.nil{} Gc.At.list{_} _:
      Unit{}
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a} Tuple{g, gs}:
      (wide(z, m, new, old, shown, qs, Gc.At.word{Nt.Mem.get(m, a)}, g), wide(xs, m, new, old, shown, qs, Gc.At.list{1n+a}, gs))
    case Gc.Tree.leaf{_} Gc.At.list{_} g:
      match g:
    case Gc.Tree.cell{_, _, _} Gc.At.list{_} g:
      match g:
    case Gc.Tree.nil{} Gc.At.word{_} g:
      match g:
    case Gc.Tree.con{_, _} Gc.At.word{_} g:
      match g:

def word(+x: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +shown: Spots(), +qs: Spots(), +w: Nt.Wd, h: S.Holds(m, S.Lay{new, old}, shown, x, w)) ->
  Ah.Stand.of(Sh.Sees.at(x, m, new, old, Wide(shown, qs), Gc.At.word{w}), z => Sh.Sees.at(z, m, new, old, Wide(shown, qs), Gc.At.word{w}), m, x):
  match h:
    case Inl{g}:
      Inl{wide(x, m, new, old, shown, qs, Gc.At.word{w}, Tr.sees(x, m, new, old, shown, Gc.At.word{w}, g))}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+z, Tuple{rep, g}}}}}:
      Inr{(ds, (dir, (z, (rep, wide(z, m, new, old, shown, qs, Gc.At.word{w}, Tr.sees(z, m, new, old, shown, Gc.At.word{w}, g))))))}

# LEMMA words
def words(xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +shown: Spots(), +qs: Spots(), ws: Words(), h: S.Holds.all(m, S.Lay{new, old}, shown, xs, ws)) -> Bl.Sees.each(xs, m, new, old, Wide(shown, qs), ws):
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, rest} Con{+w, more} Tuple{g, t}:
      (word(x, m, new, old, shown, qs, w, g), words(rest, m, new, old, shown, qs, more, t))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} _ e:
      match e:
    case Gc.Tree.cell{_, _, _} _ e:
      match e:

# From the clauses of the state
# -----------------------------

# the space of the first lane, whose first nursery starts at 960 + w
def Home(+start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots()) -> S.Space:
  S.Space{start, lim, Nat.add(960n, w), old, r, S.Lay{new, olds}}

def Lanes(+s: S.Space, +rest: List<&2, S.Lane>) -> List<&2, S.Lane>:
  Con{S.Lane{0n, s}, rest}

# ys: the trees of the watched frames, with arrays in them. n: how many they are
def Watched(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nat, +n: Nat, +zs: Gc.Tree) -> Data:
  Hp.Ex(Gc.Tree, ys => Gc.And({Gc.Tree.count(ys) == n : Nat}, Gc.And(Bl.Stands(zs, ys, m), Sh.Sees.list(ys, m, new, old, ks, 1n+w))))

def Called(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +m: Words(), +shown: Spots(), +notes: Spots(), +rest: List<&2, S.Lane>, +oks: List<&2, Bool>, +zs: Gc.Tree) -> Data:
  Hp.Ex(Nat, pg => Hp.Ex(Nat, x => Gc.And(Gc.Le(x, 24n), Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Place(y, start, lim, w, old, shown, notes, rest, x), Ss.Here{m, r, Hp.Eng{pg, max, oks}, new, olds}, zs))))

def marks(+m: Words(), +w: Nat, +n: Nat, +x: Nat, a: {Nt.Mem.get(m, Nat.sub(Nat.add(1n+w, 0n), 1n)) == Nt.Wd.num{n} : Nt.Wd}, b: {Nt.Mem.get(m, Nat.add(1n+w, 958n)) == Nt.Wd.num{x} : Nt.Wd}) -> Lq.Marks(m, w, n, x):
  (%K.sub.zero(w) : {Nt.Mem.get(m, _) == Nt.Wd.num{n} : Nt.Wd}; (%K.add.zero(w) : {Nt.Mem.get(m, Nat.sub(_, 0n)) == Nt.Wd.num{n} : Nt.Wd}; a),
    (%K.add.comm(w, 958n) : {Nt.Mem.get(m, 1n+_) == Nt.Wd.num{x} : Nt.Wd}; b))

def regs.room(r: Gc.Regs, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +new: Spots(), +olds: Spots(), h: S.Space.is_tight(S.Space{start, lim, Nat.add(960n, w), old, r, S.Lay{new, olds}})) -> Gc.Regs.room(r, 0n):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} Tuple{t, _}:
      t

def cells.fit(+y: Rt.Layout, +m: Words(), +shown: Spots(), +notes: Spots(), s: S.Space, +rest: List<&2, S.Lane>, fine: S.Cells.fine(y, S.Cells{m, shown, notes, Lanes(s, rest)})) -> Gc.And(S.Space.fit(y, s), S.Spots.below(Others(y, shown, notes, rest), Ap.Space.old(s))):
  match s fine:
    case S.Space{_, _, _, +old, _, _} Tuple{Tuple{f, _}, Tuple{Tuple{_, Tuple{a, Tuple{b, c}}}, _}}:
      (f, below.join(shown, Ap.app(notes, S.Spaces.spans(rest, y)), old, a, below.join(notes, S.Spaces.spans(rest, y), old, b, c)))

def near.of(+y: Rt.Layout, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +ps: Spots(), h: Ap.Apart(S.Space.spans(y, Home(start, lim, w, old, r, new, olds)), ps)) -> Gc.And(Hp.Spots.apart(ps, w, 960n), Hp.Spots.apart(ps, start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start))):
  (a, (b, _)) = h
  ((%K.sub.add(960n, w) : Hp.Spots.apart(ps, _, 960n); a), b)

def first.past(+y: Rt.Layout, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), h: Past(S.Space.spans(y, Home(start, lim, w, old, r, new, olds)), 32n)) -> Gc.Le(32n, w):
  (a, _) = h
  (%K.sub.add(960n, w) : Gc.Le(32n, _); a)

# a count of pages that a buffer has
def q.most(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> Gc.Le(q, N.Pages.all()):
  (%Equal.sym(Nat, 1n+U32.to_nat(65535), Mn.T(16n, 1n), Mn.most()) : Gc.Le(1n+q, _); K.lt.le(q, Mn.T(16n, 1n), h))

def mul.inj(a: Nat, b: Nat, +k: Nat, +pos: Gc.Le(1n, k), e: {Nat.mul(a, k) == Nat.mul(b, k) : Nat}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({0n == 1n+q : Nat}, K.le.trans(1n, k, 0n, pos, (%Equal.sym(Nat, 0n, Nat.add(k, Nat.mul(q, k)), e) : Gc.Le(k, _); (%K.add.comm(Nat.mul(q, k), k) : Gc.Le(k, _); K.le.right(Nat.mul(q, k), k)))))
    case 1n+(+p) 0n:
      K.ff({1n+p == 0n : Nat}, K.le.trans(1n, k, 0n, pos, (%e : Gc.Le(k, _); (%K.add.comm(Nat.mul(p, k), k) : Gc.Le(k, _); K.le.right(Nat.mul(p, k), k)))))
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, p, q, mul.inj(p, q, k, pos, Li.cancel(k, Nat.mul(p, k), Nat.mul(q, k),
        (%K.add.comm(k, Nat.mul(p, k)) : {_ == Nat.add(Nat.mul(q, k), k) : Nat}; %K.add.comm(k, Nat.mul(q, k)) : {Nat.add(k, Nat.mul(p, k)) == _ : Nat}; e))))

# LEMMA called
def called(+y: Rt.Layout, +max: Nat, +em: {max == N.Pages.all() : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +m: Words(), +shown: Spots(), +notes: Spots(), +rest: List<&2, S.Lane>, +oks: List<&2, Bool>, +zs: Gc.Tree, +n: Nat,
  +past: Past(All(y, shown, notes, Home(start, lim, w, old, r, new, olds), rest), 32n), +more: Gc.Le(1n+Rt.Layout.start(y), old),
  +fine: S.Cells.fine(y, S.Cells{m, shown, notes, Lanes(Home(start, lim, w, old, r, new, olds), rest)}), order: N.Spaces.order(Lanes(Home(start, lim, w, old, r, new, olds), rest), y), pages: N.Spaces.pages(Lanes(Home(start, lim, w, old, r, new, olds), rest), y),
  +small: Hp.Ex(Nat, q => Gc.And({Gc.Regs.end(r) == Nat.mul(q, Nt.Page.words()) : Nat}, Gc.Le(q, N.Pages.all()))), +flat: Ah.Flats(m, N.Pages.all()), +tight: S.Space.is_tight(Home(start, lim, w, old, r, new, olds)), room: N.Room.now(m, Home(start, lim, w, old, r, new, olds), n), seen: Watched(m, new, olds, Bl.Some.words(Others(y, shown, notes, rest)), w, n, zs)) ->
  Called(y, max, st, ps, start, lim, w, old, r, new, olds, m, shown, notes, rest, oks, zs):
  ((+bs, +so), _) = order
  ((+pg, (+end, (+f1, _))), _) = pages
  (+q9, (+eq9, +l9)) = small
  (+ra, (+x, (+rb, (+few, _)))) = room
  (+ys, (+ec, (+sd, +se))) = seen
  +f2 = {(%mul.inj(q9, pg, Nt.Page.words(), {==}, Equal.trans(Nat, Nat.mul(q9, Nt.Page.words()), Gc.Regs.end(r), Nat.mul(pg, Nt.Page.words()), Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(q9, Nt.Page.words()), eq9), end)) : Gc.Le(_, N.Pages.all()); l9) : Gc.Le(pg, N.Pages.all())}
  +s = Home(start, lim, w, old, r, new, olds)
  +ps9 = Others(y, shown, notes, rest)
  +pp = {others.past(y, shown, notes, s, rest, past) : Gc.And(Past(ps9, 32n), Past(S.Space.spans(y, s), 32n))}
  +pa = {L.fst(Past(ps9, 32n), Past(S.Space.spans(y, s), 32n), pp) : Past(ps9, 32n)}
  +fit = {cells.fit(y, m, shown, notes, s, rest, fine) : Gc.And(S.Space.fit(y, s), S.Spots.below(ps9, old))}
  +be = {L.snd(S.Space.fit(y, s), S.Spots.below(ps9, old), fit) : S.Spots.below(ps9, old)}
  +ap = {near.of(y, start, lim, w, old, r, new, olds, ps9, others.apart(y, shown, notes, s, rest, Ap.places.are(y, m, shown, notes, Lanes(s, rest), fine))) : Gc.And(Hp.Spots.apart(ps9, w, 960n), Hp.Spots.apart(ps9, start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)))}
  +fl = {(%Equal.sym(Nat, max, N.Pages.all(), em) : Ah.Flats(m, _); flat) : Ah.Flats(m, max)}
  +pw = {first.past(y, start, lim, w, old, r, new, olds, L.snd(Past(ps9, 32n), Past(S.Space.spans(y, s), 32n), pp)) : Gc.Le(32n, w)}
  (pg, (x, (few, tight.of(y, max, st, ps, start, lim, w, old, r, new, olds, m, shown, notes, rest, x, pg, oks, zs, L.fst(S.Space.fit(y, s), S.Spots.below(ps9, old), fit), place(y, start, lim, w, old, 0n, shown, notes, rest, Nat.mul(max, Nt.Page.words()), pw, bs, so, more, pa, be, ap), pa, be, end, f1,
    (%Equal.sym(Nat, max, N.Pages.all(), em) : Gc.Le(pg, _); f2), (%Equal.sym(Nat, max, N.Pages.all(), em) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); {==}), fl, regs.room(r, start, lim, w, old, new, olds, tight), (ys, (sd, (marks(m, w, Gc.Tree.count(ys), x, (%Equal.sym(Nat, Gc.Tree.count(ys), n, ec) : {Nt.Mem.get(m, Nat.sub(Nat.add(1n+w, 0n), 1n)) == Nt.Wd.num{_} : Nt.Wd}; ra), rb), se)))))))
