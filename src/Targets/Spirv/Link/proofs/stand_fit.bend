# A row that stands fits exactly when its program does
# ====================================================
#
# A row whose functions are boot, turn and bs is asked by the linker what the fresh build asks of bs.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/label_laws.bend as Ll
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cell_sums.bend as Cs
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./delta_count.bend as Dc
import ./delta_same.bend as Ds
import ./edit.bend as J
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./fit_lack.bend as Fk
import ./fit_order.bend as Fo
import ./fit_sizes.bend as Z
import ./fun_row.bend as Fr
import ./fun_state.bend as Fa
import ./mark_list.bend as Ml
import ./marks.bend as Mk
import ./order.bend as Od
import ./pieces.bend as P
import ./stand_run.bend as Sr
import ./stand_size.bend as Ss
import ./store_steps.bend as Sp
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

# Names
# -----

def out.none(xs: Fs()) -> {Fo.Out(xs, Nm.Trie.empty{}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      out.none(rest)

# no name of the program comes twice
def free.dist(+bs: Fs()) -> {Ff.Free(bs) == Fo.Dist(Ff.Whole(bs)) : Bool}:
  +boot = Fl.Boot(bs)
  +k = Lk.Body.key(boot)
  +tail = Fl.Tail(bs)
  +h = Bool.not(Fo.Has(k, tail))
  +d = Fo.Dist(tail)
  %Equal.sym(Bool, Ff.Free(bs), Fo.Out(tail, Fi.Boot.names(boot)) && d, Fo.free.is(tail, Fi.Boot.names(boot), Rl.Body.pieces(boot))) : {_ == (h && d) : Bool}
  %Equal.sym(Bool, Fo.Out(tail, Fi.Boot.names(boot)), Fo.Out(tail, Nm.Trie.empty{}) && h, Fo.out.set(tail, k, 0n, Nm.Trie.empty{})) : {(_ && d) == (h && d) : Bool}
  %Equal.sym(Bool, Fo.Out(tail, Nm.Trie.empty{}), True{}, out.none(tail)) : {((_ && h) && d) == (h && d) : Bool}
  {==}

# the names of the store and those of the row give the same slots
def tree.names(xs: P.Fs(), +i: Nat, +names: R.Names(), +cl: Rl.Callers(), +cs: R.Cells(), +tr: Tc.Trace<names, cl, cs>, +t: Ed.Bodies.Tree()) -> {S.Tree(xs, i, names, t) == S.Tree(xs, i, Sa.Names.of(cs), t) : Ed.Bodies.Tree()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +same = Ds.slot.same(x, Sa.Names.of(cs), names, Sr.frag.same(Mk.Fw(x), names, cl, cs, tr))
      %same : {S.Tree(rest, 1n+i, names, Ed.Bodies.set(t, i, Some{_})) == S.Tree(rest, 1n+i, Sa.Names.of(cs), Ed.Bodies.set(t, i, Some{S.Slot.body(x, Sa.Names.of(cs))})) : Ed.Bodies.Tree()}
      tree.names(rest, 1n+i, names, cl, cs, tr, Ed.Bodies.set(t, i, Some{S.Slot.body(x, Sa.Names.of(cs))}))

# The labels
# ----------

def row.labels(+cs: R.Cells()) -> {M.Labels(cs) == Lc.Run(Dc.Ops(R.Frags(cs), Nil{})) : Lb.Labels}:
  Equal.trans(Lb.Labels, M.Labels(cs), S.Labels(R.Frags(cs), Lb.Labels.none()), Lc.Run(Dc.Ops(R.Frags(cs), Nil{})), Equal.sym(Lb.Labels, S.Labels(R.Frags(cs), Lb.Labels.none()), M.Labels(cs), Sa.labels.same(cs, Lb.Labels.none())),
    Dc.ops.run(R.Frags(cs), Nil{}))

def labels.fit(+cs: R.Cells(), +os: Lc.Ops(), +g: Lc.Agree(os, Dc.Ops(R.Frags(cs), Nil{})), +f: Fs(), +ord: Od.Ord(Sa.Funs(cs), f)) -> {Lk.Labels.fit(Lc.Run(os)) == Ff.LabelsFit(f) : Bool}:
  +b = Dc.Ops(R.Frags(cs), Nil{})
  Equal.trans(Bool, Lk.Labels.fit(Lc.Run(os)), Ff.LabelsFit(Sa.Funs(cs)), Ff.LabelsFit(f),
    (%Equal.sym(Lb.Labels, M.Labels(cs), Lc.Run(b), row.labels(cs)) : {Lk.Labels.fit(Lc.Run(os)) == Lk.Labels.fit(_) : Bool};
      Equal.cong(Lc.Names(), Bool, l => Lk.Labels.fit.go(l, 0), Lb.Labels.others(Lc.Run(os)), Lb.Labels.others(Lc.Run(b)), Lc.others.same(os, b, g))),
    Fo.labels.order(Sa.Funs(cs), f, ord))

# Calls
# -----

def may.lack(m: Maybe<&2, Ed.Slot>, +bs: Fk.Tree(), +ps: Pl.Places) -> Data:
  {Ed.Body.lack(Ed.May.flat(m), bs, ps) == False{} : Bool}

def clean.get(d: Nat, w: Word(d), t: Fk.Tree(), +bs: Fk.Tree(), +ps: Pl.Places, h: Fk.Clean(t, bs, ps)) -> may.lack(Bt.MonTree.get(Ed.Measure, Ed.Slot, d, w, t), bs, ps):
  match d w t h:
    case 0n WNil{} Bt.MonTree.none{} _:
      {==}
    case 0n WNil{} Bt.MonTree.leaf{_} e:
      e
    case 0n WNil{} Bt.MonTree.node{_, _, _} _:
      {==}
    case 1n+p WCon{False{}, u} Bt.MonTree.node{_, +lo, +hi} Tuple{a, _}:
      clean.get(p, u, lo, bs, ps, a)
    case 1n+p WCon{True{}, u} Bt.MonTree.node{_, +lo, +hi} Tuple{_, b}:
      clean.get(p, u, hi, bs, ps, b)
    case 1n+_ WCon{False{}, _} Bt.MonTree.none{} _:
      {==}
    case 1n+_ WCon{True{}, _} Bt.MonTree.none{} _:
      {==}
    case 1n+_ WCon{False{}, _} Bt.MonTree.leaf{_} _:
      {==}
    case 1n+_ WCon{True{}, _} Bt.MonTree.leaf{_} _:
      {==}

def clean.u32(k: U32, +t: Fk.Tree(), +bs: Fk.Tree(), +ps: Pl.Places, h: Fk.Clean(t, bs, ps)) -> {Ed.Body.lack(Ed.Bodies.get.u32(t, k), bs, ps) == False{} : Bool}:
  match k:
    case U32{+w}:
      clean.get(32n, w, t, bs, ps, h)

def row.clean(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) -> Fk.Clean(M.Slots(cs), M.Slots(cs), Sa.Slots.places(cs)):
  Fk.tree.clean(R.Frags(cs), 0n, Sa.Names.of(cs), Bt.MonTree.none{}, M.Slots(cs), Sa.Slots.places(cs), Unit{}, Fk.cells.fine(cs, cs, n, g))

# no slot of a row lacks a call
def slot.lack(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +j: Nat) -> {Ed.Body.lack(Ed.Bodies.get(M.Slots(cs), j), M.Slots(cs), Sa.Slots.places(cs)) == False{} : Bool}:
  clean.u32(U32.from_nat(j), M.Slots(cs), M.Slots(cs), Sa.Slots.places(cs), row.clean(cs, n, g))

def some.lack(js: List<&2, Nat>, +cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) -> {J.Slots.lack.spec(js, M.Slots(cs), Sa.Slots.places(cs)) == False{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Ed.Body.lack(Ed.Bodies.get(M.Slots(cs), j), M.Slots(cs), Sa.Slots.places(cs)), False{}, slot.lack(cs, n, g, j)) : {(_ || J.Slots.lack.spec(rest, M.Slots(cs), Sa.Slots.places(cs))) == False{} : Bool}
      some.lack(rest, cs, n, g)

def any.lack(full: Bool, +js: List<&2, Nat>, +cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) ->
  {Ct.If(~Bool, full, w => Ed.Tree.lack(M.Slots(cs), Sa.Slots.places(cs)), w => Ed.Slots.lack.dirty(js, M.Slots(cs), Sa.Slots.places(cs))) == False{} : Bool}:
  match full:
    case True{}:
      Fk.row.lack(cs, n, g)
    case False{}:
      Equal.trans(Bool, Ed.Slots.lack.dirty(js, M.Slots(cs), Sa.Slots.places(cs)), J.Slots.lack.spec(js, M.Slots(cs), Sa.Slots.places(cs)), False{}, J.slots.lack.eq(js, M.Slots(cs), Sa.Slots.places(cs)), some.lack(js, cs, n, g))

# All tests
# ---------

def slots.top(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +bs: Fs(), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs))) -> {Ed.Bodies.top(M.Slots(cs)) == Lk.Bodies.top(bs, 8n) : Nat}:
  %Equal.sym(Ed.Measure, Ed.Bodies.measure(M.Slots(cs)), Ed.Measure{Lk.Bodies.top(Sa.Funs(cs), 8n), List.length(&2, U32, M.Words(cs))}, M.slots.sum(cs, n, g)) : {Ed.Measure.top(_) == Lk.Bodies.top(bs, 8n) : Nat}
  Equal.trans(Nat, Lk.Bodies.top(Sa.Funs(cs), 8n), Lk.Bodies.top(Ff.Whole(bs), 8n), Lk.Bodies.top(bs, 8n), Fo.top.order(Sa.Funs(cs), Ff.Whole(bs), ord, 8n), Sr.whole.top(Lk.Bodies.top(bs, 8n), bs))

# what the step asks
def Tests(+cs: R.Cells(), +os: Lc.Ops(), full: Bool, js: List<&2, Nat>, +most: U32) -> Bool:
  Ct.And.then(Nt.Nat.fits(Ed.Places.count(Sa.Slots.places(cs))) && Fl.Tops(cs, most) && Fl.Room(cs),
    u => Ct.And.then(Lk.Labels.fit(Lc.Run(os)), v => Bool.not(Ct.If(~Bool, full, w => Ed.Tree.lack(M.Slots(cs), Sa.Slots.places(cs)), w => Ed.Slots.lack.dirty(js, M.Slots(cs), Sa.Slots.places(cs))))))

# FACT: the step asks what the fresh build asks
def tests.are(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +reals: L.Reals(cs), +room: Z.Le(Nat.add(5n, Cs.Total(cs)), Ss.Lim()), +fit: {Nt.Nat.fits(n) == True{} : Bool}, +os: Lc.Ops(), +agree: Lc.Agree(os, Dc.Ops(R.Frags(cs), Nil{})), +bs: Fs(), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs)),
  +dist: {Fo.Dist(Sa.Funs(cs)) == True{} : Bool}, +full: Bool, +js: List<&2, Nat>, +most: U32) -> {Tests(cs, os, full, js, most) == Ff.Asks(bs, most) : Bool}:
  +free : {Ff.Free(bs) == True{} : Bool} = K.trans3(Bool, Ff.Free(bs), Fo.Dist(Ff.Whole(bs)), Fo.Dist(Sa.Funs(cs)), True{}, free.dist(bs), Equal.sym(Bool, Fo.Dist(Sa.Funs(cs)), Fo.Dist(Ff.Whole(bs)), Fo.dist.order(Sa.Funs(cs), Ff.Whole(bs), ord)), dist)
  %Equal.sym(Bool, Ff.Free(bs), True{}, free) : {Tests(cs, os, full, js, most) == (Ff.Top.fits(bs, most) && (_ && (Ff.LabelsFit(Ff.Whole(bs)) && Ff.Few(Ff.Whole(bs), Ff.Lim())))) : Bool}
  %Ss.room.is(cs, n, g, reals, room, Ff.Whole(bs), ord) : {Tests(cs, os, full, js, most) == (Ff.Top.fits(bs, most) && (True{} && (Ff.LabelsFit(Ff.Whole(bs)) && _))) : Bool}
  %labels.fit(cs, os, agree, Ff.Whole(bs), ord) : {Tests(cs, os, full, js, most) == (Ff.Top.fits(bs, most) && (True{} && (_ && Fl.Room(cs)))) : Bool}
  %slots.top(cs, n, g, bs, ord) : {Tests(cs, os, full, js, most) == (Nat.is_le(_, U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))) && (True{} && (Lk.Labels.fit(Lc.Run(os)) && Fl.Room(cs)))) : Bool}
  Ff.tests.are(Nt.Nat.fits(Ed.Places.count(Sa.Slots.places(cs))), Fl.Tops(cs, most), Fl.Room(cs), Lk.Labels.fit(Lc.Run(os)), Ct.If(~Bool, full, w => Ed.Tree.lack(M.Slots(cs), Sa.Slots.places(cs)), w => Ed.Slots.lack.dirty(js, M.Slots(cs), Sa.Slots.places(cs))),
    (%Equal.sym(Nat, Ed.Places.count(Sa.Slots.places(cs)), n, Equal.trans(Nat, Ed.Places.count(Sa.Slots.places(cs)), R.Len(R.Frags(cs)), n, M.slots.count(cs), M.len.count(cs, n, g))) : {Nt.Nat.fits(_) == True{} : Bool}; fit),
    any.lack(full, js, cs, n, g))

# Boot
# ----

# the first cell of a row has boot
type Front<-cs: R.Cells(), -bs: Fs()> is Data:
  Front{w: Nat, p: Nat, rest: R.Cells(), e: {cs == Con{Tc.Held(0n, w, p, Fl.Boot(bs)), rest} : R.Cells()}, ord: Od.Ord(Sa.Funs(rest), Fl.Tail(bs))}

def Head(l: Tc.Ns()) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{j, _}:
      j

def low.if(b: Bool, +j: Nat, +i: Nat, +rest: Tc.Ns(), +ei: {j == 1n+i : Nat}, h: {K.app(Nat, Tc.When(b, j), rest) == [0n] : Tc.Ns()}, ih: {rest == [0n] : Tc.Ns()} -> {True{} == False{} : Bool}) -> {True{} == False{} : Bool}:
  match b:
    case True{}:
      +e0 : {j == 0n : Nat} = Equal.cong(Tc.Ns(), Nat, l => Head(l), Con{j, rest}, [0n], h)
      K.zero.succ({True{} == False{} : Bool}, i, Equal.trans(Nat, 0n, j, 1n+i, Equal.sym(Nat, j, 0n, e0), ei))
    case False{}:
      ih(h)

def those.low(cs: R.Cells(), +i: Nat, +n: Nat, +k: S.Name(), +r: R.Row(cs, 1n+i, n), h: {Tc.Those(cs, k) == [0n] : Tc.Ns()}) -> {True{} == False{} : Bool}:
  match cs:
    case Nil{}:
      Tc.cons.nil({True{} == False{} : Bool}, 0n, Nil{}, Equal.sym(Tc.Ns(), Nil{}, [0n], h))
    case Con{Rl.Cell{+j, +w, +p, Some{+b}}, +rest}:
      +ei : {j == 1n+i : Nat} = R.row.index(Tc.Held(j, w, p, b), rest, 1n+i, n, r)
      low.if(Sd.Name.is_eq(k, Lk.Body.key(b)), j, i, Tc.Those(rest, k), ei, (%Tc.mine.eq(Sd.Name.is_eq(k, Lk.Body.key(b)), k, b, j, w, p, {==}) : {K.app(Nat, _, Tc.Those(rest, k)) == [0n] : Tc.Ns()}; h),
        a => those.low(rest, Nat.add(p, i), n, k, (%K.add.succ(p, i) : R.Row(rest, _, n); R.row.rest(Tc.Held(j, w, p, b), rest, 1n+i, n, r)), a))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      those.low(rest, Nat.add(p, i), n, k, (%K.add.succ(p, i) : R.Row(rest, _, n); R.row.rest(Tc.Hollow(j, w, p), rest, 1n+i, n, r)), h)

def has.if(b: Bool, +x: Cd.Body, +y: Cd.Body, +rest: Fs(), +e: {Od.Body.eq(x, y) == b : Bool}, h: {Bool.or(b, Fr.Mem(y, rest)) == True{} : Bool}, ih: {Fr.Mem(y, rest) == True{} : Bool} -> {Fo.Has(Lk.Body.key(y), rest) == True{} : Bool}) -> {Fo.Has(Lk.Body.key(y), Con{x, rest}) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Cd.Body, x, y, Od.body.is(x, y, e)) : {Bool.or(Sd.Name.is_eq(Lk.Body.key(_), Lk.Body.key(y)), Fo.Has(Lk.Body.key(y), rest)) == True{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(Lk.Body.key(y), Lk.Body.key(y)), True{}, Np.name.refl(Lk.Body.key(y))) : {Bool.or(_, Fo.Has(Lk.Body.key(y), rest)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Fo.Has(Lk.Body.key(y), rest), True{}, ih(h)) : {Bool.or(Sd.Name.is_eq(Lk.Body.key(x), Lk.Body.key(y)), _) == True{} : Bool}
      Ml.or.true(Sd.Name.is_eq(Lk.Body.key(x), Lk.Body.key(y)))

# a function of a list has its name there
def mem.has(xs: Fs(), +y: Cd.Body, h: {Fr.Mem(y, xs) == True{} : Bool}) -> {Fo.Has(Lk.Body.key(y), xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{+x, +rest}:
      has.if(Od.Body.eq(x, y), x, y, rest, {==}, h, a => mem.has(rest, y, a))

# a list with two functions of one name has one function twice
def head.is.if(b: Bool, +x: Cd.Body, +y: Cd.Body, +xs: Fs(), +e: {Od.Body.eq(x, y) == b : Bool}, h: {Bool.or(b, Fr.Mem(y, xs)) == True{} : Bool}, no: {Fo.Has(Lk.Body.key(x), xs) == False{} : Bool}, +k: {Lk.Body.key(x) == Lk.Body.key(y) : S.Name()}) -> {x == y : Cd.Body}:
  match b:
    case True{}:
      Od.body.is(x, y, e)
    case False{}:
      K.ft({x == y : Cd.Body}, K.sym_trans(Bool, Fo.Has(Lk.Body.key(y), xs), True{}, False{}, mem.has(xs, y, h), (%k : {Fo.Has(_, xs) == False{} : Bool}; no)))

def head.is(+x: Cd.Body, +y: Cd.Body, +xs: Fs(), +d: {Fo.Dist(Con{x, xs}) == True{} : Bool}, +k: {Lk.Body.key(x) == Lk.Body.key(y) : S.Name()}, h: {Fr.Mem(y, Con{x, xs}) == True{} : Bool}) -> {x == y : Cd.Body}:
  head.is.if(Od.Body.eq(x, y), x, y, xs, {==}, h, Fa.head.new(x, xs, d), k)

def front.cell(+b: Cd.Body, +w: Nat, +p: Nat, +rest: R.Cells(), +bs: Fs(), +ord: Od.Ord(Con{b, Sa.Funs(rest)}, Ff.Whole(bs)), +d: {Fo.Dist(Con{b, Sa.Funs(rest)}) == True{} : Bool}, +k: {Lk.Body.key(b) == Lk.Body.key(Fl.Boot(bs)) : S.Name()}) -> Front<Con{Tc.Held(0n, w, p, b), rest}, bs>:
  +boot = Fl.Boot(bs)
  +e = head.is(b, boot, Sa.Funs(rest), d, k, Equal.trans(Bool, Fr.Mem(boot, Con{b, Sa.Funs(rest)}), Fr.Mem(boot, Ff.Whole(bs)), True{}, Fr.mem.order(Con{b, Sa.Funs(rest)}, Ff.Whole(bs), boot, ord), Fr.mem.head(boot, Fl.Tail(bs))))
  Front{w, p, rest, Equal.cong(Cd.Body, R.Cells(), x => Con{Tc.Held(0n, w, p, x), rest}, b, boot, e), Od.cancel.one(boot, Sa.Funs(rest), Fl.Tail(bs), (%e : Od.Ord(Con{_, Sa.Funs(rest)}, Ff.Whole(bs)); ord))}

def front.if(c: Bool, +b: Cd.Body, +w: Nat, +p: Nat, +rest: R.Cells(), +bs: Fs(), +i: Nat, +n: Nat, +row: R.Row(rest, 1n+i, n), +ord: Od.Ord(Con{b, Sa.Funs(rest)}, Ff.Whole(bs)), +d: {Fo.Dist(Con{b, Sa.Funs(rest)}) == True{} : Bool},
  +e: {Sd.Name.is_eq(Lk.Body.key(Fl.Boot(bs)), Lk.Body.key(b)) == c : Bool}, h: {K.app(Nat, Tc.When(c, 0n), Tc.Those(rest, Lk.Body.key(Fl.Boot(bs)))) == [0n] : Tc.Ns()}) -> Front<Con{Tc.Held(0n, w, p, b), rest}, bs>:
  match c:
    case True{}:
      front.cell(b, w, p, rest, bs, ord, d, Equal.sym(S.Name(), Lk.Body.key(Fl.Boot(bs)), Lk.Body.key(b), Np.name.eq(Lk.Body.key(Fl.Boot(bs)), Lk.Body.key(b), e)))
    case False{}:
      K.ft(Front<Con{Tc.Held(0n, w, p, b), rest}, bs>, those.low(rest, i, n, Lk.Body.key(Fl.Boot(bs)), row, h))

# the pieces of a cell are one and some more
def pred(p: Nat, +le: {Nat.is_le(1n, p) == True{} : Bool}) -> {p == 1n+Nat.sub(p, 1n) : Nat}:
  match p:
    case 0n:
      K.ff({0n == 1n+Nat.sub(0n, 1n) : Nat}, le)
    case 1n++q:
      Equal.cong(Nat, Nat, x => 1n+x, q, Nat.sub(q, 0n), Equal.sym(Nat, Nat.sub(q, 0n), q, K.sub.zero(q)))

def next.row(+c: Rl.Cell, +rest: R.Cells(), +n: Nat, +one: {Nat.is_le(1n, R.Pieces(c)) == True{} : Bool}, +r: R.Row(Con{c, rest}, 0n, n)) -> R.Row(rest, 1n+Nat.sub(R.Pieces(c), 1n), n):
  %pred(R.Pieces(c), one) : R.Row(rest, _, n)
  %K.add.zero(R.Pieces(c)) : R.Row(rest, _, n)
  R.row.rest(c, rest, 0n, n, r)

# FACT: when boot has the index zero, the row starts with it
def front(cs: R.Cells(), +n: Nat, +row: R.Row(cs, 0n, n), +bs: Fs(), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs)), +d: {Fo.Dist(Sa.Funs(cs)) == True{} : Bool}, +h: {Tc.Those(cs, Lk.Body.key(Fl.Boot(bs))) == [0n] : Tc.Ns()}) -> Front<cs, bs>:
  match cs:
    case Nil{}:
      Tc.cons.nil(Front<Nil{}, bs>, 0n, Nil{}, Equal.sym(Tc.Ns(), Nil{}, [0n], h))
    case Con{Rl.Cell{+j, +w, +p, Some{+b}}, +rest}:
      +k = Lk.Body.key(Fl.Boot(bs))
      +c = Sd.Name.is_eq(k, Lk.Body.key(b))
      +ej : {j == 0n : Nat} = R.row.index(Tc.Held(j, w, p, b), rest, 0n, n, row)
      +one = Sp.one.le(b, p, R.row.least(Tc.Held(j, w, p, b), rest, 0n, n, row))
      %Equal.sym(Nat, j, 0n, ej) : Front<Con{Rl.Cell{_, w, p, Some{b}}, rest}, bs>
      front.if(c, b, w, p, rest, bs, Nat.sub(p, 1n), n, next.row(Tc.Held(j, w, p, b), rest, n, one, row), ord, d, {==},
        (%ej : {K.app(Nat, Tc.When(c, _), Tc.Those(rest, k)) == [0n] : Tc.Ns()}; (%Tc.mine.eq(c, k, b, j, w, p, {==}) : {K.app(Nat, _, Tc.Those(rest, k)) == [0n] : Tc.Ns()}; h)))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      +one = R.row.least(Tc.Hollow(j, w, p), rest, 0n, n, row)
      K.ft(Front<Con{Tc.Hollow(j, w, p), rest}, bs>, those.low(rest, Nat.sub(p, 1n), n, Lk.Body.key(Fl.Boot(bs)), next.row(Tc.Hollow(j, w, p), rest, n, one, row), h))
