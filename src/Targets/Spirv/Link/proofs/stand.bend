# The program of the linker after a turn
# ======================================
#
# Stand: the linker has the row cs of the functions boot, turn and bs, with its places, slots and labels. Made: a step of the
# linker makes such a program, and it fits when all tests of the row hold.

import Base
import ../../../../Book/Same/impl.bend as Sm
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/turns.bend as Tu
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cell_sums.bend as Cs
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./delta_count.bend as Dc
import ./delta_cut.bend as Du
import ./delta_same.bend as Ds
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./fit_sizes.bend as Z
import ./fun_row.bend as Fr
import ./fun_steps.bend as Fu
import ./marks.bend as Mk
import ./order.bend as Od
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./row_parts.bend as Rp
import ./stand_fit.bend as Sf
import ./stand_size.bend as Sz
import ./store_state.bend as Ss
import ./store_steps.bend as Sp
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def Out() -> Data:
  M.Out()

def Key() -> List<&2, Word(8n)>:
  Lk.Fn.key(Lk.Fn.boot())

def First(names: R.Names()) -> Data:
  {Nm.Trie.get(Nat, Key(), names) == Some{0n} : Maybe<&2, Nat>}

def Linked(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +os: Lc.Ops(), +start: Fs(), +hs: Rl.Objects(), +bs: Fs()) -> Ed.Linked:
  Ed.Linked{Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), Lk.Bodies.top(bs, 8n), Rl.Plan{start, hs, Rl.Store{names, cl, Sp.Tab(cs), count}}, True{}, Lk.Box{}}

type Stand<-l: Ed.Linked, -z: Bool, -start: Fs(), -hs: Rl.Objects(), -bs: Fs()> is Data:
  Stand{cs: R.Cells(), names: R.Names(), cl: Rl.Callers(), count: Nat, os: Lc.Ops(), small: P.Small(count), fit: {Nt.Nat.fits(count) == True{} : Bool}, row: R.Row(cs, 0n, count), tr: Tc.Trace<names, cl, cs>, reals: L.Reals(cs), thin: Fu.Thin(z, cs),
    head: First(names), agree: Lc.Agree(os, Dc.Ops(R.Frags(cs), Nil{})), ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs)), room: Z.Le(Nat.add(5n, Cs.Total(cs)), Sz.Lim()), e: {Linked(cs, names, cl, count, os, start, hs, bs) == l : Ed.Linked}}

# k: whether the cells are known to be under the limit
def RoomIf(k: Bool, +cs: R.Cells()) -> Data:
  match k:
    case True{}:
      Z.Le(Nat.add(5n, Cs.Total(cs)), Sz.Lim())
    case False{}:
      Unit

type Made<-out: Out(), -z: Bool, -start: Fs(), -hs: Rl.Objects(), -bs: Fs(), -most: U32, -k: Bool> is Data:
  Made{cs: R.Cells(), names: R.Names(), cl: Rl.Callers(), count: Nat, os: Lc.Ops(), full: Bool, js: List<&2, Nat>, ps: List<&2, Ed.Patch>, small: P.Small(count), fit: {Nt.Nat.fits(count) == True{} : Bool}, row: R.Row(cs, 0n, count), tr: Tc.Trace<names, cl, cs>, reals: L.Reals(cs),
    thin: Fu.Thin(z, cs), head: First(names), agree: Lc.Agree(os, Dc.Ops(R.Frags(cs), Nil{})), ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs)), room: RoomIf(k, cs), e: {out == Be.LinkOut{ps, Linked(cs, names, cl, count, os, start, hs, bs), Nil{}, Sf.Tests(cs, os, full, js, most)} : Out()}}

# A row with boot first is good
# -----------------------------

def out.key(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Lk.Body.key(Cd.Out.body(o, f, k)) == Lk.Fn.key(f) : List<&2, Word(8n)>}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def boot.key(+bs: Fs()) -> {Lk.Body.key(Fl.Boot(bs)) == Key() : List<&2, Word(8n)>}:
  out.key(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(Fl.Top(bs))), Lk.Fn.boot(), 0n)

def front.of(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +head: First(names), +bs: Fs(), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs))) -> Sf.Front<cs, bs>:
  Sf.front(cs, count, row, bs, ord, Fr.row.dist(cs, cl, names, tr),
    (%Equal.sym(List<&2, Word(8n)>, Lk.Body.key(Fl.Boot(bs)), Key(), boot.key(bs)) : {Tc.Those(cs, _) == [0n] : Tc.Ns()};
      %Equal.sym(Tc.Ns(), Tc.Those(cs, Key()), Tc.Listed(Nm.Trie.get(Nat, Key(), names)), Tc.names.are(names, cl, cs, Key(), tr)) : {_ == [0n] : Tc.Ns()};
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, Key(), names), Some{0n}, head) : {Tc.Listed(_) == [0n] : Tc.Ns()}; {==}))

def front.hole(-cs: R.Cells(), -bs: Fs(), f: Sf.Front<cs, bs>) -> {L.Hole(cs) == 0n : Nat}:
  match f:
    case Sf.Front{+w, +p, +rest, e, _}:
      %Equal.sym(R.Cells(), cs, Con{Tc.Held(0n, w, p, Fl.Boot(bs)), rest}, e) : {L.Hole(_) == 0n : Nat}
      {==}

def good.of(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +reals: L.Reals(cs), +head: First(names), +bs: Fs(), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs))) -> Sa.Good(cs, count):
  (small, (row, (reals, front.hole(cs, bs, front.of(cs, names, cl, count, row, tr, head, bs, ord)))))

# The end of a step
# -----------------

def Full(+empty: Bool, +shifted: Bool, others: Lc.Names(), +l: Lb.Labels) -> Bool:
  Ct.Or.then(Bool.or(empty, shifted), u => Bool.not(Sm.Names.same(others, Lb.Labels.others(l))))

def Patches(+cs: R.Cells(), +os: Lc.Ops(), +js: List<&2, Nat>, +shifted: Bool, ot: Nat, oc: Nat, others: Lc.Names(), +empty: Bool, +most: U32) -> List<&2, Ed.Patch>:
  +top = Ed.Bodies.top(M.Slots(cs))
  +count = Ed.Places.count(Sa.Slots.places(cs))
  +full = Full(empty, shifted, others, Lc.Run(os))
  Ct.If(~List<&2, Ed.Patch>, Sf.Tests(cs, os, full, js, most),
    u => Ed.Patches.of(full, empty, Bool.or(empty, Bool.not(Nat.is_eq(top, ot))), Bool.not(Nat.is_eq(count, oc)), Lk.Box{}, U32.from_nat(top), count, js, M.Slots(cs), Sa.Slots.places(cs), Lc.Run(os)), u => Nil{})

def finish.is(+cs: R.Cells(), +os: Lc.Ops(), +js: List<&2, Nat>, +shifted: Bool, +ot: Nat, +oc: Nat, +others: Lc.Names(), +empty: Bool, +plan: Rl.Plan, +most: U32) ->
  {Ed.Step.finish(Ed.Delta{Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), shifted, js}, ot, oc, others, empty, Lk.Box{}, plan, most) ==
    Be.LinkOut{Patches(cs, os, js, shifted, ot, oc, others, empty, most), Ed.Linked{Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), Ed.Bodies.top(M.Slots(cs)), plan, True{}, Lk.Box{}}, Nil{}, Sf.Tests(cs, os, Full(empty, shifted, others, Lc.Run(os)), js, most)} : Out()}:
  {==}

def drawn.cut(+shifted: Bool, +xs: P.Fs(), +m0: R.Names(), +old: Nat, +os0: Lc.Ops(), +nx: P.Numbered(xs, 0n), +ex: {R.Len(xs) == old : Nat}, +g0: Lc.Agree(os0, Dc.Ops(xs, Nil{})), +zs: P.Fs(), +names: R.Names(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count), +nz: P.Numbered(zs, 0n), +ez: {R.Len(zs) == count : Nat},
  +wj: T.Wf(js), +pj: Ss.Path<js>, +marks: Mk.Marked(zs, js, xs, m0, names, None{}), -more: Rp.Ps(), c: Du.Cut<zs, S.Parts(xs), more>) ->
  Ds.Drawn<Ed.Delta.put.bodies(Rl.Changes.list(old, count, js), names, Ed.Delta{Du.Row.places(xs), Lc.Run(os0), Ds.Slots(xs, m0), shifted, Nil{}}), zs, names, shifted>:
  match c:
    case Du.Cut{+us, +vs, +e, +a, _}:
      +back = Equal.sym(P.Fs(), Ds.Cat(us, vs), zs, e)
      %e : Ds.Drawn<Ed.Delta.put.bodies(Rl.Changes.list(old, count, js), names, Ed.Delta{Du.Row.places(xs), Lc.Run(os0), Ds.Slots(xs, m0), shifted, Nil{}}), _, names, shifted>
      Ds.drawn(us, vs, xs, old, count, js, m0, names, os0, shifted, Nil{}, small, nx, ex, (%back : P.Numbered(_, 0n); nz), (%back : {R.Len(_) == count : Nat}; ez), (%back : Mk.Marked(_, js, xs, m0, names, None{}); marks), wj, pj, a, g0)

def drawn.of(+shifted: Bool, +xs: P.Fs(), +m0: R.Names(), +old: Nat, +os0: Lc.Ops(), +nx: P.Numbered(xs, 0n), +ex: {R.Len(xs) == old : Nat}, +g0: Lc.Agree(os0, Dc.Ops(xs, Nil{})), +cs: R.Cells(), +names: R.Names(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count), +nz: P.Numbered(R.Frags(cs), 0n), +ez: {R.Len(R.Frags(cs)) == count : Nat},
  +wj: T.Wf(js), +pj: Ss.Path<js>, +marks: Mk.Marked(R.Frags(cs), js, xs, m0, names, None{}), grow: Rp.Grown(xs, cs)) ->
  Ds.Drawn<Ed.Delta.put.bodies(Rl.Changes.list(old, count, js), names, Ed.Delta{Du.Row.places(xs), Lc.Run(os0), Ds.Slots(xs, m0), shifted, Nil{}}), R.Frags(cs), names, shifted>:
  match grow:
    case Tuple{+more, +e}:
      drawn.cut(shifted, xs, m0, old, os0, nx, ex, g0, R.Frags(cs), names, count, js, small, nz, ez, wj, pj, marks, more, Du.cut(S.Parts(xs), R.Frags(cs), more, e))

def made.if(+shifted: Bool, +start: Fs(), +hs: Rl.Objects(), +bs: Fs(), +ot: Nat, +oc: Nat, +others: Lc.Names(), +empty: Bool, +z: Bool, +cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +good: Sa.Good(cs, count), +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +reals: L.Reals(cs),
  +thin: Fu.Thin(z, cs), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs)), +fit: {Nt.Nat.fits(count) == True{} : Bool}, +head: First(names), +k: Bool, +room: RoomIf(k, cs), +most: U32, -d: Ed.Delta, w: Ds.Drawn<d, R.Frags(cs), names, shifted>) ->
  Made<Ed.Step.finish(d, ot, oc, others, empty, Lk.Box{}, Rl.Plan{start, hs, Rl.Store{names, cl, Sp.Tab(cs), count}}, most), z, start, hs, bs, most, k>:
  match w:
    case Ds.Drawn{+os, +jd, +e, +agree}:
      +plan : Rl.Plan = Rl.Plan{start, hs, Rl.Store{names, cl, Sp.Tab(cs), count}}
      +full = Full(empty, shifted, others, Lc.Run(os))
      +ps = Patches(cs, os, jd, shifted, ot, oc, others, empty, most)
      +end : Out() = Be.LinkOut{ps, Linked(cs, names, cl, count, os, start, hs, bs), Nil{}, Sf.Tests(cs, os, full, jd, most)}
      Made{cs, names, cl, count, os, full, jd, ps, small, fit, row, tr, reals, thin, head, agree, ord, room,
        (%Equal.sym(Ed.Delta, d, Ed.Delta{Du.Row.places(R.Frags(cs)), Lc.Run(os), Ds.Slots(R.Frags(cs), names), shifted, jd}, e) : {Ed.Step.finish(_, ot, oc, others, empty, Lk.Box{}, plan, most) == end : Out()};
          %Equal.sym(Ed.Bodies.Tree(), Ds.Slots(R.Frags(cs), names), M.Slots(cs), Sf.tree.names(R.Frags(cs), 0n, names, cl, cs, tr, Bt.MonTree.none{})) : {Ed.Step.finish(Ed.Delta{Du.Row.places(R.Frags(cs)), Lc.Run(os), _, shifted, jd}, ot, oc, others, empty, Lk.Box{}, plan, most) == end : Out()};
          %Sf.slots.top(cs, count, good, bs, ord) : {Ed.Step.finish(Ed.Delta{Du.Row.places(R.Frags(cs)), Lc.Run(os), M.Slots(cs), shifted, jd}, ot, oc, others, empty, Lk.Box{}, plan, most) ==
            Be.LinkOut{ps, Ed.Linked{Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), _, plan, True{}, Lk.Box{}}, Nil{}, Sf.Tests(cs, os, full, jd, most)} : Out()};
          finish.is(cs, os, jd, shifted, ot, oc, others, empty, plan, most))}

# FACT: a step that ends with a row that starts with boot makes its program
def made.of(+shifted: Bool, +xs: P.Fs(), +m0: R.Names(), +old: Nat, +os0: Lc.Ops(), +nx: P.Numbered(xs, 0n), +ex: {R.Len(xs) == old : Nat}, +g0: Lc.Agree(os0, Dc.Ops(xs, Nil{})), +start: Fs(), +hs: Rl.Objects(), +bs: Fs(), +ot: Nat, +oc: Nat, +others: Lc.Names(), +empty: Bool,
  +z: Bool, +cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +wj: T.Wf(js), +pj: Ss.Path<js>, +reals: L.Reals(cs), +marks: Mk.Marked(R.Frags(cs), js, xs, m0, names, None{}),
  +thin: Fu.Thin(z, cs), +grow: Rp.Grown(xs, cs), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs)), +fit: {Nt.Nat.fits(count) == True{} : Bool}, +head: First(names), +k: Bool, +room: RoomIf(k, cs), +most: U32) ->
  Made<Ed.Step.finish(Ed.Delta.put.bodies(Rl.Changes.list(old, count, js), names, Ed.Delta{Du.Row.places(xs), Lc.Run(os0), Ds.Slots(xs, m0), shifted, Nil{}}), ot, oc, others, empty, Lk.Box{}, Rl.Plan{start, hs, Rl.Store{names, cl, Sp.Tab(cs), count}}, most), z, start, hs, bs, most, k>:
  +good = good.of(cs, names, cl, count, small, row, tr, reals, head, bs, ord)
  +nz = R.row.numbered(cs, 0n, count, row)
  made.if(shifted, start, hs, bs, ot, oc, others, empty, z, cs, names, cl, count, good, small, row, tr, reals, thin, ord, fit, head, k, room, most, Ed.Delta.put.bodies(Rl.Changes.list(old, count, js), names, Ed.Delta{Du.Row.places(xs), Lc.Run(os0), Ds.Slots(xs, m0), shifted, Nil{}}),
    drawn.of(shifted, xs, m0, old, os0, nx, ex, g0, cs, names, count, js, small, nz, M.len.count(cs, count, good), wj, pj, marks, grow))

# What a made program says
# ------------------------

def out.fits(-out: Out(), +ps: List<&2, Ed.Patch>, +l: Ed.Linked, +f: Bool, e: {out == Be.LinkOut{ps, l, Nil{}, f} : Out()}) -> {Ff.Fit(out) == f : Bool}:
  %Equal.sym(Out(), out, Be.LinkOut{ps, l, Nil{}, f}, e) : {Ff.Fit(_) == f : Bool}
  {==}

def out.linked(-out: Out(), +ps: List<&2, Ed.Patch>, +l: Ed.Linked, +f: Bool, e: {out == Be.LinkOut{ps, l, Nil{}, f} : Out()}) -> {l == Tu.Out.linked(Ed.Linked, Ed.Patch, out) : Ed.Linked}:
  %Equal.sym(Out(), out, Be.LinkOut{ps, l, Nil{}, f}, e) : {l == Tu.Out.linked(Ed.Linked, Ed.Patch, _) : Ed.Linked}
  {==}

# FACT: a program with room for its cells fits exactly when the fresh one does
def made.fits(-out: Out(), -z: Bool, +start: Fs(), +hs: Rl.Objects(), +bs: Fs(), +most: U32, m: Made<out, z, start, hs, bs, most, True{}>) -> {Ff.Fit(out) == Ff.Asks(bs, most) : Bool}:
  match m:
    case Made{+cs, +names, +cl, +count, +os, +full, +js, +ps, +small, +fit, +row, +tr, +reals, _, +head, +agree, +ord, +room, e}:
      Equal.trans(Bool, Ff.Fit(out), Sf.Tests(cs, os, full, js, most), Ff.Asks(bs, most), out.fits(out, ps, Linked(cs, names, cl, count, os, start, hs, bs), Sf.Tests(cs, os, full, js, most), e),
        Sf.tests.are(cs, count, good.of(cs, names, cl, count, small, row, tr, reals, head, bs, ord), reals, room, fit, os, agree, bs, ord, Fr.row.dist(cs, cl, names, tr), full, js, most))

# the cells of a program that fits are under the limit
def room.if(k: Bool, +cs: R.Cells(), +count: Nat, +g: Sa.Good(cs, count), +reals: L.Reals(cs), +room: RoomIf(k, cs), +os: Lc.Ops(), +full: Bool, +js: List<&2, Nat>, +most: U32, h: {Sf.Tests(cs, os, full, js, most) == True{} : Bool}) -> RoomIf(True{}, cs):
  match k:
    case True{}:
      room
    case False{}:
      +n = Nt.Nat.fits(Ed.Places.count(Sa.Slots.places(cs)))
      +t = Fl.Tops(cs, most)
      +more = Ct.And.then(Lk.Labels.fit(Lc.Run(os)), v => Bool.not(Ct.If(~Bool, full, w => Ed.Tree.lack(M.Slots(cs), Sa.Slots.places(cs)), w => Ed.Slots.lack.dirty(js, M.Slots(cs), Sa.Slots.places(cs)))))
      Sz.room.total(cs, count, g, reals, K.and.r(n && t, Fl.Room(cs), Bls.and.then.l(n && t && Fl.Room(cs), more, h)))

# FACT: a made program that fits stands
def made.stands(-out: Out(), -z: Bool, +start: Fs(), +hs: Rl.Objects(), +bs: Fs(), +most: U32, +k: Bool, m: Made<out, z, start, hs, bs, most, k>, h: {Ff.Fit(out) == True{} : Bool}) -> Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, out), z, start, hs, bs>:
  match m:
    case Made{+cs, +names, +cl, +count, +os, +full, +js, +ps, +small, +fit, +row, +tr, +reals, +thin, +head, +agree, +ord, +room, +e}:
      +l = Linked(cs, names, cl, count, os, start, hs, bs)
      +f = Sf.Tests(cs, os, full, js, most)
      Stand{cs, names, cl, count, os, small, fit, row, tr, reals, thin, head, agree, ord,
        room.if(k, cs, count, good.of(cs, names, cl, count, small, row, tr, reals, head, bs, ord), reals, room, os, full, js, most, (%out.fits(out, ps, l, f, e) : {_ == True{} : Bool}; h)),
        out.linked(out, ps, l, f, e)}
