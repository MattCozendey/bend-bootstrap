# The slots after a turn are those of the new row
# ===============================================
#
# The linker writes the marked old pieces in some order, and then the new ones. After that it has the places, the slots and
# the labels that a link of the whole row gives.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/label_sorted.bend as Ls
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./delta_count.bend as Dc
import ./delta_cut.bend as Du
import ./delta_olds.bend as Do
import ./first_moved.bend as M
import ./first_slots.bend as S
import ./fit_order.bend as Fo
import ./mark_list.bend as Ml
import ./marks.bend as Mk
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./row_parts.bend as Rp
import ./sites.bend as Si
import ./slot_log.bend as Sg
import ./store_state.bend as Ss
import ./trail.bend as Tr

def Fs() -> Data:
  P.Fs()

def Cat(a: Fs(), b: Fs()) -> Fs():
  K.app(Rl.Fragment, a, b)

# The log of the slots before
# ---------------------------

def val.keep(xs: Fs(), +i: Nat, +names: R.Names(), +l: Sg.Log(), +k: Nat, +lt: {Nat.is_lt(k, i) == True{} : Bool}) -> {Sg.Val(Sg.Tree.log(xs, i, names, l), k) == Sg.Val(l, k) : Maybe<&2, Cd.Body>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +b = S.Slot.body(x, names)
      Equal.trans(Maybe<&2, Cd.Body>, Sg.Val(Sg.Tree.log(rest, 1n+i, names, Con{Sg.Ent{i, b}, l}), k), Sg.Val(Con{Sg.Ent{i, b}, l}, k), Sg.Val(l, k),
        val.keep(rest, 1n+i, names, Con{Sg.Ent{i, b}, l}, k, K.lt.succ(k, i, lt)),
        (%Equal.sym(Bool, Nat.is_eq(k, i), False{}, K.lt.ne(k, i, lt)) : {Sg.Val.if(_, b, Sg.Val(l, k)) == Sg.Val(l, k) : Maybe<&2, Cd.Body>}; {==}))

def find.if(c: Bool, +x: Rl.Fragment, +rest: Fs(), +i: Nat, +names: R.Names(), +l: Sg.Log(), +k: Nat, +y: Rl.Fragment, +e: {Nat.is_eq(k, i) == c : Bool},
  ih: {Mk.Find(rest, k) == Some{y} : Si.Piece()} -> {Sg.Val(Sg.Tree.log(rest, 1n+i, names, Con{Sg.Ent{i, S.Slot.body(x, names)}, l}), k) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>},
  h: {Si.Else(Si.Hits(c, x), Mk.Find(rest, k)) == Some{y} : Si.Piece()}) -> {Sg.Val(Sg.Tree.log(rest, 1n+i, names, Con{Sg.Ent{i, S.Slot.body(x, names)}, l}), k) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>}:
  match c:
    case True{}:
      +b = S.Slot.body(x, names)
      +l1 : Sg.Log() = Con{Sg.Ent{i, b}, l}
      %Equal.sym(Nat, k, i, K.eq.nat(k, i, e)) : {Sg.Val(Sg.Tree.log(rest, 1n+i, names, l1), _) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>}
      %K.some.inj(Rl.Fragment, x, y, h) : {Sg.Val(Sg.Tree.log(rest, 1n+i, names, l1), i) == Some{S.Slot.body(_, names)} : Maybe<&2, Cd.Body>}
      Equal.trans(Maybe<&2, Cd.Body>, Sg.Val(Sg.Tree.log(rest, 1n+i, names, l1), i), Sg.Val(l1, i), Some{b}, val.keep(rest, 1n+i, names, l1, i, K.lt.next(i)),
        (%Equal.sym(Bool, Nat.is_eq(i, i), True{}, Ml.eq.self(i)) : {Sg.Val.if(_, b, Sg.Val(l, i)) == Some{b} : Maybe<&2, Cd.Body>}; {==}))
    case False{}:
      ih(h)

# the slot k has the piece k
def val.find(xs: Fs(), +i: Nat, +names: R.Names(), +l: Sg.Log(), +k: Nat, +y: Rl.Fragment, n: P.Numbered(xs, i), h: {Mk.Find(xs, k) == Some{y} : Si.Piece()}) -> {Sg.Val(Sg.Tree.log(xs, i, names, l), k) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>}:
  match xs n:
    case Nil{} _:
      K.none.some(Rl.Fragment, {Sg.Val(l, k) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>}, y, h)
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} Tuple{+q, +more}:
      +x : Rl.Fragment = Rl.Fragment{j, w, t, ws}
      find.if(Nat.is_eq(k, i), x, rest, i, names, l, k, y, {==}, a => val.find(rest, 1n+i, names, Con{Sg.Ent{i, S.Slot.body(x, names)}, l}, k, y, more, a),
        (%q : {Si.Else(Si.Hits(Nat.is_eq(k, _), x), Mk.Find(rest, k)) == Some{y} : Si.Piece()}; h))

def Log0(+xs: Fs(), +m0: R.Names()) -> Sg.Log():
  Sg.Tree.log(xs, 0n, m0, Nil{})

def says.log(ys: Fs(), +i: Nat, +xs: Fs(), +m0: R.Names(), +nx: P.Numbered(xs, 0n), ny: P.Numbered(ys, i), f: Ml.Finds(ys, xs)) -> Sg.Says(ys, i, m0, Log0(xs, m0)):
  match ys ny f:
    case Nil{} _ _:
      Unit{}
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} Tuple{+q, more} Tuple{e, others}:
      +y : Rl.Fragment = Rl.Fragment{j, w, t, ws}
      ((%q : {Sg.Val(Log0(xs, m0), _) == Some{S.Slot.body(y, m0)} : Maybe<&2, Cd.Body>}; val.find(xs, 0n, m0, Nil{}, j, y, nx, e)), says.log(rest, 1n+i, xs, m0, nx, more, others))

# The log after the old pieces
# ----------------------------

def slot.same(y: Rl.Fragment, +m0: R.Names(), +m: R.Names(), e: Mk.Same(Mk.Fw(y), m0, m)) -> {S.Slot.body(y, m0) == S.Slot.body(y, m) : Cd.Body}:
  match y:
    case Rl.Fragment{+j, +w, +t, +ws}:
      Equal.cong(P.Ws(), Cd.Body, u => Cd.Body.of(Rl.Fragment.fn(j), t, u), Rl.Fragment.words(ws, m0), Rl.Fragment.words(ws, m), e)

# a piece that is not marked is as before
def base.good(hit: Bool, g: Si.Piece(), +y: Rl.Fragment, +js: Cl.Tr(), +old: Nat, +xs: Fs(), +m0: R.Names(), +m: R.Names(), +nx: P.Numbered(xs, 0n), +lt: {Nat.is_lt(Mk.Idx(y), old) == True{} : Bool},
  +eh: {Ml.Hit(Rl.Changes.old(js, old, Nil{}), Mk.Idx(y)) == hit : Bool}, +eg: {Cl.Get(js, Mk.Idx(y)) == g : Si.Piece()}, h: Mk.Good(g, xs, m0, m, None{}, y)) -> Do.Base(hit, Log0(xs, m0), Mk.Idx(y), y, m):
  match hit g h:
    case True{} _ _:
      Unit{}
    case False{} None{} Tuple{+e, +s}:
      +j = Mk.Idx(y)
      %slot.same(y, m0, m, s) : {Sg.Val(Log0(xs, m0), j) == Some{_} : Maybe<&2, Cd.Body>}
      val.find(xs, 0n, m0, Nil{}, j, y, nx, e)
    case False{} Some{+x} +e:
      +j = Mk.Idx(y)
      +got : {Ml.Hit(Rl.Changes.old(js, old, Nil{}), j) == True{} : Bool} = Ml.get.hit(U32.from_nat(j), js, y, old, lt, (%e : {Bt.BitTree.get32(Rl.Fragment, js, U32.from_nat(j)) == Some{_} : Si.Piece()}; eg))
      K.ft(Do.Base(False{}, Log0(xs, m0), j, y, m), K.sym_trans(Bool, Ml.Hit(Rl.Changes.old(js, old, Nil{}), j), True{}, False{}, got, eh))

def Olds(+js: Cl.Tr(), +old: Nat) -> Fs():
  Rl.Changes.old(js, old, Nil{})

def Log1(+js: Cl.Tr(), +old: Nat, +xs: Fs(), +m0: R.Names(), +m: R.Names()) -> Sg.Log():
  Do.Old.log(Olds(js, old), m, Log0(xs, m0))

def says.olds(ys: Fs(), +i: Nat, +zs: Fs(), +js: Cl.Tr(), +old: Nat, +xs: Fs(), +m0: R.Names(), +m: R.Names(), +nx: P.Numbered(xs, 0n), f: P.Fit(ys, i, old), g: Ml.Finds(ys, zs), h: Mk.Marked(ys, js, xs, m0, m, None{}), +fine: Ml.Fine(Olds(js, old), zs, old)) ->
  Sg.Says(ys, i, m, Log1(js, old, xs, m0, m)):
  match ys f g h:
    case Nil{} _ _ _:
      Unit{}
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} Tuple{+q, +more} Tuple{+a, others} Tuple{b, marks}:
      +y : Rl.Fragment = Rl.Fragment{j, w, t, ws}
      +lt : {Nat.is_lt(j, old) == True{} : Bool} = (%Equal.sym(Nat, j, i, q) : {Nat.is_lt(_, old) == True{} : Bool}; K.le.lt(i, old, P.fit.le(rest, 1n+i, old, more)))
      ((%q : {Sg.Val(Log1(js, old, xs, m0, m), _) == Some{S.Slot.body(y, m)} : Maybe<&2, Cd.Body>};
        Do.olds.val(Olds(js, old), m, Log0(xs, m0), j, y, old, zs, fine, a, base.good(Ml.Hit(Olds(js, old), j), Cl.Get(js, j), y, js, old, xs, m0, m, nx, lt, {==}, {==}, b))),
        says.olds(rest, 1n+i, zs, js, old, xs, m0, m, nx, more, others, marks, fine))

# The delta
# ---------

def put.app(xs: Fs(), +ys: Fs(), +names: R.Names(), +d: Ed.Delta) -> {Ed.Delta.put.bodies(Cat(xs, ys), names, d) == Ed.Delta.put.bodies(ys, names, Ed.Delta.put.bodies(xs, names, d)) : Ed.Delta}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      put.app(rest, ys, names, Ed.Delta.put.body(x, names, d))

def tree.app(xs: Fs(), +ys: Fs(), +i: Nat, +names: R.Names(), +t: Ed.Bodies.Tree()) -> {S.Tree(Cat(xs, ys), i, names, t) == S.Tree(ys, Nat.add(R.Len(xs), i), names, S.Tree(xs, i, names, t)) : Ed.Bodies.Tree()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %K.add.succ(R.Len(rest), i) : {S.Tree(Cat(rest, ys), 1n+i, names, Ed.Bodies.set(t, i, Some{S.Slot.body(x, names)})) == S.Tree(ys, _, names, S.Tree(rest, 1n+i, names, Ed.Bodies.set(t, i, Some{S.Slot.body(x, names)}))) : Ed.Bodies.Tree()}
      tree.app(rest, ys, 1n+i, names, Ed.Bodies.set(t, i, Some{S.Slot.body(x, names)}))

def Slots(+zs: Fs(), +names: R.Names()) -> Ed.Bodies.Tree():
  S.Tree(zs, 0n, names, Bt.MonTree.none{})

# d has the places, the slots and the labels of the pieces zs
type Drawn<-d: Ed.Delta, -zs: Fs(), -names: R.Names(), -packed: Bool> is Data:
  Drawn{os: Lc.Ops(), jd: List<&2, Nat>, e: {d == Ed.Delta{Du.Row.places(zs), Lc.Run(os), Slots(zs, names), packed, jd} : Ed.Delta}, agree: Lc.Agree(os, Dc.Ops(zs, Nil{}))}

# a row before a turn, and the marks after it
def fit.ends(+zs: Fs(), +n: Nat, +nz: P.Numbered(zs, 0n), +ez: {R.Len(zs) == n : Nat}) -> P.Fit(zs, 0n, n):
  P.fit.of(zs, 0n, n, nz, (%Equal.sym(Nat, Nat.add(R.Len(zs), 0n), R.Len(zs), K.add.zero(R.Len(zs))) : {Nat.is_le(_, n) == True{} : Bool}; %Equal.sym(Nat, R.Len(zs), n, ez) : {Nat.is_le(_, n) == True{} : Bool}; K.le.refl(n)))

# how often the labels count k at the end
def end.count(+k: Fo.Name(), +us: Fs(), +vs: Fs(), +xs: Fs(), +js: Cl.Tr(), +old: Nat, +m0: R.Names(), +m: R.Names(), +os: Lc.Ops(), +zs: Fs(), +nx: P.Numbered(xs, 0n), +ex: {R.Len(xs) == old : Nat}, +eu: {R.Len(us) == old : Nat},
  +fine: Ml.Fine(Olds(js, old), zs, old), +says: Sg.Says(us, 0n, m, Log1(js, old, xs, m0, m)), +g: Lc.Agree(os, Dc.Ops(xs, Nil{}))) ->
  {Lc.Count(Dc.Ops(vs, Do.Old.ops(Olds(js, old), m, Log0(xs, m0), os)), k) == Lc.Count(Dc.Ops(Cat(us, vs), Nil{}), k) : Nat}:
  +os1 = Do.Old.ops(Olds(js, old), m, Log0(xs, m0), os)
  +l1 = Log1(js, old, xs, m0, m)
  +start : {Lc.Count(os, k) == Dc.Rng(old, k, Log0(xs, m0), 0n) : Nat} = K.trans3(Nat, Lc.Count(os, k), Lc.Count(Dc.Ops(xs, Nil{}), k), Dc.Uses(k, xs), Dc.Rng(old, k, Log0(xs, m0), 0n), Dc.agree.count(os, Dc.Ops(xs, Nil{}), k, g),
    Equal.trans(Nat, Lc.Count(Dc.Ops(xs, Nil{}), k), Nat.add(Dc.Uses(k, xs), 0n), Dc.Uses(k, xs), Dc.ops.count(xs, Nil{}, k), K.add.zero(Dc.Uses(k, xs))),
    (%ex : {Dc.Uses(k, xs) == Dc.Rng(_, k, Log0(xs, m0), 0n) : Nat}; Equal.sym(Nat, Dc.Rng(R.Len(xs), k, Log0(xs, m0), 0n), Dc.Uses(k, xs), Dc.says.count(xs, 0n, m0, Log0(xs, m0), k, says.log(xs, 0n, xs, m0, nx, nx, Ml.finds.all(xs, 0n, nx))))))
  +one : {Lc.Count(os1, k) == Dc.Uses(k, us) : Nat} = Equal.trans(Nat, Lc.Count(os1, k), Dc.Rng(old, k, l1, 0n), Dc.Uses(k, us), Dc.olds.count(Olds(js, old), m, k, Log0(xs, m0), os, old, zs, fine, start),
    (%eu : {Dc.Rng(_, k, l1, 0n) == Dc.Uses(k, us) : Nat}; Dc.says.count(us, 0n, m, l1, k, says)))
  %Equal.sym(Nat, Lc.Count(Dc.Ops(Cat(us, vs), Nil{}), k), Nat.add(Dc.Uses(k, Cat(us, vs)), 0n), Dc.ops.count(Cat(us, vs), Nil{}, k)) : {Lc.Count(Dc.Ops(vs, os1), k) == _ : Nat}
  %Equal.sym(Nat, Nat.add(Dc.Uses(k, Cat(us, vs)), 0n), Dc.Uses(k, Cat(us, vs)), K.add.zero(Dc.Uses(k, Cat(us, vs)))) : {Lc.Count(Dc.Ops(vs, os1), k) == _ : Nat}
  %Equal.sym(Nat, Dc.Uses(k, Cat(us, vs)), Nat.add(Dc.Uses(k, us), Dc.Uses(k, vs)), Dc.uses.app(us, vs, k)) : {Lc.Count(Dc.Ops(vs, os1), k) == _ : Nat}
  %K.add.comm(Dc.Uses(k, vs), Dc.Uses(k, us)) : {Lc.Count(Dc.Ops(vs, os1), k) == _ : Nat}
  %one : {Lc.Count(Dc.Ops(vs, os1), k) == Nat.add(Dc.Uses(k, vs), _) : Nat}
  Dc.ops.count(vs, os1, k)

def half.l(ks: Lc.Names(), +us: Fs(), +vs: Fs(), +xs: Fs(), +js: Cl.Tr(), +old: Nat, +m0: R.Names(), +m: R.Names(), +os: Lc.Ops(), +zs: Fs(), +nx: P.Numbered(xs, 0n), +ex: {R.Len(xs) == old : Nat}, +eu: {R.Len(us) == old : Nat},
  +fine: Ml.Fine(Olds(js, old), zs, old), +says: Sg.Says(us, 0n, m, Log1(js, old, xs, m0, m)), +g: Lc.Agree(os, Dc.Ops(xs, Nil{}))) ->
  Ls.All(Fo.Name(), ks, k => {Lc.Count(Dc.Ops(vs, Do.Old.ops(Olds(js, old), m, Log0(xs, m0), os)), k) == Lc.Count(Dc.Ops(Cat(us, vs), Nil{}), k) : Nat}):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (end.count(k, us, vs, xs, js, old, m0, m, os, zs, nx, ex, eu, fine, says, g), half.l(rest, us, vs, xs, js, old, m0, m, os, zs, nx, ex, eu, fine, says, g))

def half.r(ks: Lc.Names(), +us: Fs(), +vs: Fs(), +xs: Fs(), +js: Cl.Tr(), +old: Nat, +m0: R.Names(), +m: R.Names(), +os: Lc.Ops(), +zs: Fs(), +nx: P.Numbered(xs, 0n), +ex: {R.Len(xs) == old : Nat}, +eu: {R.Len(us) == old : Nat},
  +fine: Ml.Fine(Olds(js, old), zs, old), +says: Sg.Says(us, 0n, m, Log1(js, old, xs, m0, m)), +g: Lc.Agree(os, Dc.Ops(xs, Nil{}))) ->
  Ls.All(Fo.Name(), ks, k => {Lc.Count(Dc.Ops(Cat(us, vs), Nil{}), k) == Lc.Count(Dc.Ops(vs, Do.Old.ops(Olds(js, old), m, Log0(xs, m0), os)), k) : Nat}):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (Equal.sym(Nat, Lc.Count(Dc.Ops(vs, Do.Old.ops(Olds(js, old), m, Log0(xs, m0), os)), k), Lc.Count(Dc.Ops(Cat(us, vs), Nil{}), k), end.count(k, us, vs, xs, js, old, m0, m, os, zs, nx, ex, eu, fine, says, g)),
        half.r(rest, us, vs, xs, js, old, m0, m, os, zs, nx, ex, eu, fine, says, g))

def lt.none(i: Nat) -> {Nat.is_lt(i, 0n) == False{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

# nothing is old before the first piece
def olds.none(t: Cl.Tr(), +r: Fs()) -> {Rl.Changes.old(t, 0n, r) == r : Fs()}:
  match t:
    case Bt.BitTree.none{}:
      {==}
    case Bt.BitTree.leaf{Rl.Fragment{+i, +w, +k, +ws}}:
      %Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, lt.none(i)) : {Ct.If(~Fs(), _, u => Con{Rl.Fragment{i, w, k, ws}, r}, u => r) == r : Fs()}
      {==}
    case Bt.BitTree.node{+l, +h}:
      Equal.trans(Fs(), Rl.Changes.old(l, 0n, Rl.Changes.old(h, 0n, r)), Rl.Changes.old(h, 0n, r), r, olds.none(l, Rl.Changes.old(h, 0n, r)), olds.none(h, r))

def list.is(old: Nat, +js: Cl.Tr(), +news: Fs()) -> {Ct.If(~Fs(), Nat.is_eq(old, 0n), u => news, u => Rl.Changes.old(js, old, news)) == Cat(Olds(js, old), news) : Fs()}:
  match old:
    case 0n:
      %Equal.sym(Fs(), Olds(js, 0n), Nil{}, olds.none(js, Nil{})) : {news == Cat(_, news) : Fs()}
      {==}
    case 1n++p:
      Ml.old.app(js, 1n+p, Nil{}, news)

def marked.l(us: Fs(), +vs: Fs(), +js: Cl.Tr(), +xs: Fs(), +m0: R.Names(), +m: R.Names(), +h: Mk.Marked(Cat(us, vs), js, xs, m0, m, None{})) -> K.P2(Mk.Marked(us, js, xs, m0, m, None{}), Mk.Marked(vs, js, xs, m0, m, None{})):
  Mk.marked.split(us, vs, js, xs, m0, m, None{}, h)

def places.indexed(ps: Rp.Ps(), +p: Pl.Places, h: Tr.Indexed(p)) -> Tr.Indexed(Pl.Places.adds(ps, p)):
  match ps:
    case Nil{}:
      h
    case Con{Pl.Part{+k, +w}, +rest}:
      places.indexed(rest, Pl.Places.add(p, k, w), Tr.indexed.add(p, k, w, h))

def fit.more(xs: Fs(), +i: Nat, +n: Nat, +m: Nat, +le: {Nat.is_le(n, m) == True{} : Bool}, f: P.Fit(xs, i, n)) -> P.Fit(xs, i, m):
  match xs f:
    case Nil{} e:
      K.le.trans(i, n, m, e, le)
    case Con{Rl.Fragment{_, _, _, _}, +rest} Tuple{e, more}:
      (e, fit.more(rest, 1n+i, n, m, le, more))

def slots.app(+us: Fs(), +vs: Fs(), +m: R.Names(), +old: Nat, +eu: {R.Len(us) == old : Nat}) -> {Slots(Cat(us, vs), m) == S.Tree(vs, old, m, Slots(us, m)) : Ed.Bodies.Tree()}:
  %eu : {Slots(Cat(us, vs), m) == S.Tree(vs, _, m, Slots(us, m)) : Ed.Bodies.Tree()}
  %K.add.zero(R.Len(us)) : {Slots(Cat(us, vs), m) == S.Tree(vs, _, m, Slots(us, m)) : Ed.Bodies.Tree()}
  tree.app(us, vs, 0n, m, Bt.MonTree.none{})

def places.app(+us: Fs(), +vs: Fs(), +xs: Fs(), +parts: {S.Parts(us) == S.Parts(xs) : Rp.Ps()}) -> {Du.Row.places(Cat(us, vs)) == Pl.Places.adds(S.Parts(vs), Du.Row.places(xs)) : Pl.Places}:
  %parts : {Du.Row.places(Cat(us, vs)) == Pl.Places.adds(S.Parts(vs), Pl.Places.adds(_, Pl.Places.none())) : Pl.Places}
  %Equal.sym(Rp.Ps(), S.Parts(Cat(us, vs)), Rp.Cat(S.Parts(us), S.Parts(vs)), Sa.parts.app(us, vs)) : {Pl.Places.adds(_, Pl.Places.none()) == Pl.Places.adds(S.Parts(vs), Pl.Places.adds(S.Parts(us), Pl.Places.none())) : Pl.Places}
  Du.adds.app(S.Parts(us), S.Parts(vs), Pl.Places.none())

# FACT: the delta of the marks is that of the whole row
def drawn(+us: Fs(), +vs: Fs(), +xs: Fs(), +old: Nat, +count: Nat, +js: Cl.Tr(), +m0: R.Names(), +m: R.Names(), +os: Lc.Ops(), +packed: Bool, +jd: List<&2, Nat>, +small: P.Small(count), +nx: P.Numbered(xs, 0n), +ex: {R.Len(xs) == old : Nat},
  +nz: P.Numbered(Cat(us, vs), 0n), +ez: {R.Len(Cat(us, vs)) == count : Nat}, +marks: Mk.Marked(Cat(us, vs), js, xs, m0, m, None{}), +wj: T.Wf(js), +pj: Ss.Path<js>, +parts: {S.Parts(us) == S.Parts(xs) : Rp.Ps()}, +g: Lc.Agree(os, Dc.Ops(xs, Nil{}))) ->
  Drawn<Ed.Delta.put.bodies(Rl.Changes.list(old, count, js), m, Ed.Delta{Du.Row.places(xs), Lc.Run(os), Slots(xs, m0), packed, jd}), Cat(us, vs), m, packed>:
  +zs = Cat(us, vs)
  +eu : {R.Len(us) == old : Nat} = K.trans3(Nat, R.Len(us), List.length(&2, Pl.Part, S.Parts(us)), R.Len(xs), old, Equal.sym(Nat, List.length(&2, Pl.Part, S.Parts(us)), R.Len(us), Du.parts.len(us)),
    (%Equal.sym(Rp.Ps(), S.Parts(us), S.Parts(xs), parts) : {List.length(&2, Pl.Part, _) == R.Len(xs) : Nat}; Du.parts.len(xs)), ex)
  +both : {Nat.add(old, R.Len(vs)) == count : Nat} = (%eu : {Nat.add(_, R.Len(vs)) == count : Nat}; %K.len.app(Rl.Fragment, us, vs) : {_ == count : Nat}; ez)
  +le : {Nat.is_le(old, count) == True{} : Bool} = (%both : {Nat.is_le(old, _) == True{} : Bool}; K.le.add(old, R.Len(vs)))
  +smo : P.Small(old) = N.fits.le(Nu.n32(), old, count, le, small)
  +two = marked.l(us, vs, js, xs, m0, m, marks)
  +mu = K.p2.fst(Mk.Marked(us, js, xs, m0, m, None{}), Mk.Marked(vs, js, xs, m0, m, None{}), two)
  +mv = K.p2.snd(Mk.Marked(us, js, xs, m0, m, None{}), Mk.Marked(vs, js, xs, m0, m, None{}), two)
  +nu = Du.numbered.l(us, 0n, vs, nz)
  +nv : P.Numbered(vs, old) = (%eu : P.Numbered(vs, _); (%K.add.zero(R.Len(us)) : P.Numbered(vs, _); Du.numbered.r(us, 0n, vs, nz)))
  +fx = fit.ends(xs, old, nx, ex)
  +fu = fit.ends(us, old, nu, eu)
  +fv = P.fit.of(vs, old, count, nv, (%K.add.comm(old, R.Len(vs)) : {Nat.is_le(_, count) == True{} : Bool}; %Equal.sym(Nat, Nat.add(old, R.Len(vs)), count, both) : {Nat.is_le(_, count) == True{} : Bool}; K.le.refl(count)))
  +all = Ml.finds.all(zs, 0n, nz)
  +fine : Ml.Fine(Olds(js, old), zs, old) = Ml.old.fine(32n, js, js, Ml.Sub.top{{==}, {==}}, wj, pj, zs, xs, m0, m, nz, marks, old, (%Equal.sym(Nat, R.Len(zs), count, ez) : {Nat.is_le(old, _) == True{} : Bool}; le), (%Equal.sym(Nat, R.Len(zs), count, ez) : P.Small(_); small), Nil{}, Unit{})
  +says = says.olds(us, 0n, zs, js, old, xs, m0, m, nx, fu, Du.finds.l(us, vs, zs, all), mu, fine)
  +l0 = Log0(xs, m0)
  +l1 = Log1(js, old, xs, m0, m)
  +os1 = Do.Old.ops(Olds(js, old), m, l0, os)
  +jd1 = Do.Old.dirty(Olds(js, old), jd)
  +ps = Du.Row.places(xs)
  +u0 = Sg.under.tree(xs, 0n, m0, Nil{}, old, fx, Unit{})
  +hold = Du.news.hold(vs, old, xs, js, m0, m, nx, nv, mv, (%Equal.sym(Nat, R.Len(xs), old, ex) : {Nat.is_le(_, old) == True{} : Bool}; K.le.refl(old)))
  +news : {Rl.Changes.new(Nat.sub(count, old), old, js) == vs : Fs()} = (%both : {Rl.Changes.new(Nat.sub(_, old), old, js) == vs : Fs()}; %Equal.sym(Nat, Nat.sub(Nat.add(old, R.Len(vs)), old), R.Len(vs), K.sub.add(old, R.Len(vs))) : {Rl.Changes.new(_, old, js) == vs : Fs()}; P.new.holds(vs, js, old, hold))
  +start : Ed.Delta = Ed.Delta{ps, Lc.Run(os), Slots(xs, m0), packed, jd}
  +mid : Ed.Delta = Ed.Delta{ps, Lc.Run(os1), Slots(us, m), packed, jd1}
  +end : Ed.Delta = Ed.Delta{Pl.Places.adds(S.Parts(vs), ps), S.Labels(vs, Lc.Run(os1)), S.Tree(vs, old, m, Slots(us, m)), packed, S.Dirty(vs, old, jd1)}
  +es : {Rl.Changes.list(old, count, js) == Cat(Olds(js, old), vs) : Fs()} = (%news : {Rl.Changes.list(old, count, js) == Cat(Olds(js, old), _) : Fs()}; list.is(old, js, Rl.Changes.new(Nat.sub(count, old), old, js)))
  +e1 : {Ed.Delta.put.bodies(Olds(js, old), m, start) == mid : Ed.Delta} =
    (%Equal.sym(Ed.Bodies.Tree(), Slots(xs, m0), Sg.Sets(l0, Bt.MonTree.none{}), Sg.tree.sets(xs, 0n, m0, Nil{})) : {Ed.Delta.put.bodies(Olds(js, old), m, Ed.Delta{ps, Lc.Run(os), _, packed, jd}) == mid : Ed.Delta};
      %Sg.log.tree(l1, us, m, old, smo, fu, eu, Do.under.olds(Olds(js, old), m, l0, old, u0, zs, fine), says) : {Ed.Delta.put.bodies(Olds(js, old), m, Ed.Delta{ps, Lc.Run(os), Sg.Sets(l0, Bt.MonTree.none{}), packed, jd}) == Ed.Delta{ps, Lc.Run(os1), _, packed, jd1} : Ed.Delta};
      Do.olds.are(Olds(js, old), m, ps, l0, os, packed, jd, old, smo, u0, Du.olds.placed(Olds(js, old), xs, zs, old, smo, fx, ex, fine)))
  +ec : {Ed.Places.count(ps) == old : Nat} = K.trans3(Nat, Ed.Places.count(ps), Nat.add(R.Len(xs), 0n), R.Len(xs), old, M.adds.count(xs, Pl.Places.none(), Tr.indexed.none()), K.add.zero(R.Len(xs)), ex)
  +e2 = S.puts.are(vs, old, m, ps, Lc.Run(os1), Slots(us, m), packed, jd1, count, small, fv, places.indexed(S.Parts(xs), Pl.Places.none(), Tr.indexed.none()), ec, Du.absent.above(vs, old, xs, count, small, fit.more(xs, 0n, old, count, le, fx), fv, (%Equal.sym(Nat, R.Len(xs), old, ex) : {Nat.is_le(_, old) == True{} : Bool}; K.le.refl(old))))
  +e3 : {end == Ed.Delta{Du.Row.places(zs), Lc.Run(Dc.Ops(vs, os1)), Slots(zs, m), packed, S.Dirty(vs, old, jd1)} : Ed.Delta} =
    (%Dc.ops.run(vs, os1) : {end == Ed.Delta{Du.Row.places(zs), _, Slots(zs, m), packed, S.Dirty(vs, old, jd1)} : Ed.Delta};
      %Equal.sym(Ed.Bodies.Tree(), Slots(zs, m), S.Tree(vs, old, m, Slots(us, m)), slots.app(us, vs, m, old, eu)) : {end == Ed.Delta{Du.Row.places(zs), S.Labels(vs, Lc.Run(os1)), _, packed, S.Dirty(vs, old, jd1)} : Ed.Delta};
      %Equal.sym(Pl.Places, Du.Row.places(zs), Pl.Places.adds(S.Parts(vs), ps), places.app(us, vs, xs, parts)) : {end == Ed.Delta{_, S.Labels(vs, Lc.Run(os1)), S.Tree(vs, old, m, Slots(us, m)), packed, S.Dirty(vs, old, jd1)} : Ed.Delta}; {==})
  Drawn{Dc.Ops(vs, os1), S.Dirty(vs, old, jd1),
    (%Equal.sym(Fs(), Rl.Changes.list(old, count, js), Cat(Olds(js, old), vs), es) : {Ed.Delta.put.bodies(_, m, start) == Ed.Delta{Du.Row.places(zs), Lc.Run(Dc.Ops(vs, os1)), Slots(zs, m), packed, S.Dirty(vs, old, jd1)} : Ed.Delta};
      %e3 : {Ed.Delta.put.bodies(Cat(Olds(js, old), vs), m, start) == _ : Ed.Delta};
      %e2 : {Ed.Delta.put.bodies(Cat(Olds(js, old), vs), m, start) == _ : Ed.Delta};
      %e1 : {Ed.Delta.put.bodies(Cat(Olds(js, old), vs), m, start) == Ed.Delta.put.bodies(vs, m, _) : Ed.Delta}; put.app(Olds(js, old), vs, m, start)),
    (half.l(Lc.Of(Dc.Ops(vs, os1)), us, vs, xs, js, old, m0, m, os, zs, nx, ex, eu, fine, says, g), half.r(Lc.Of(Dc.Ops(zs, Nil{})), us, vs, xs, js, old, m0, m, os, zs, nx, ex, eu, fine, says, g))}
