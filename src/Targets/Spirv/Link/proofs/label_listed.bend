# A label in use has one number
# =============================
#
# It is the first of those with its bits, or it is on the list of the others, but not both.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/label_laws.bend as Ll
import ../../../shared/proofs/label_sorted.bend as Ls
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ./clean.bend as C
import ./delta_count.bend as Dc
import ./edit.bend as J
import ./delta_olds.bend as Do
import ./fit_order.bend as Fo
import ./marks.bend as Mk
import ./pieces.bend as P
import ../relocate.bend as Rl
import ./first_slots.bend as S
import ./cells_row.bend as R

def Name() -> Data:
  Lc.Name()

# a name before all others is none of them
def mem.low(ks: Lc.Names(), +k: Name(), h: Ls.All(Name(), ks, y => {Lb.Name.cmp(k, y) == LT{} : Cmp})) -> {Lc.Mem(ks, k) == False{} : Bool}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} Tuple{e, more}:
      %Equal.sym(Cmp, Lb.Name.cmp(k, j), LT{}, e) : {Bool.or(Cmp.is_eq(_), Lc.Mem(rest, k)) == False{} : Bool}
      mem.low(rest, k, more)

def low.mem(+ks: Lc.Names(), +k: Name(), +lo: Ls.Low(~Name(), ~Lb.Name.cmp, k, ks), o: Lc.Ord(ks)) -> {Lc.Mem(ks, k) == False{} : Bool}:
  mem.low(ks, k, Ls.lows(~Name(), ~Lb.Name.cmp, ~Lc.name.trans, ks, k, lo, o))

def none.if(c: Cmp, +j: Name(), +rest: Lc.Names(), +k: Name(), +ec: {Lb.Name.cmp(k, j) == c : Cmp}, +lo: Ls.Low(~Name(), ~Lb.Name.cmp, j, rest), +o: Lc.Ord(rest), ih: {Lc.Find(rest, k) == None{} : Maybe<&2, Name()>} -> {Lc.Mem(rest, k) == False{} : Bool},
  h: {Lb.Sorted.find.if(Name(), c, j, u => Lc.Find(rest, k)) == None{} : Maybe<&2, Name()>}) -> {Bool.or(Cmp.is_eq(c), Lc.Mem(rest, k)) == False{} : Bool}:
  match c:
    case EQ{}:
      K.none.some(Name(), {True{} == False{} : Bool}, j, Equal.sym(Maybe<&2, Name()>, Some{j}, None{}, h))
    case LT{}:
      low.mem(rest, k, Ls.low.trans(~Name(), ~Lb.Name.cmp, ~Lc.name.trans, rest, j, k, lo, ec), o)
    case GT{}:
      ih(h)

def none.mem(ks: Lc.Names(), +k: Name(), o: Lc.Ord(ks), h: {Lc.Find(ks, k) == None{} : Maybe<&2, Name()>}) -> {Lc.Mem(ks, k) == False{} : Bool}:
  match ks o:
    case Nil{} _:
      {==}
    case Con{+j, +rest} Tuple{+lo, +more}:
      none.if(Lb.Name.cmp(k, j), j, rest, k, {==}, lo, more, a => none.mem(rest, k, more, a), h)

def uses.low(us: Lc.Uses(), +k: Name(), +n: Nat, h: Ls.All(Lb.Use, us, y => {Lb.Use.cmp(Lb.Use{k, n}, y) == LT{} : Cmp})) -> {Lc.Mem(Lb.Uses.names(us), k) == False{} : Bool}:
  match us h:
    case Nil{} _:
      {==}
    case Con{Lb.Use{+j, _}, +rest} Tuple{e, more}:
      %Equal.sym(Cmp, Lb.Name.cmp(k, j), LT{}, e) : {Bool.or(Cmp.is_eq(_), Lc.Mem(Lb.Uses.names(rest), k)) == False{} : Bool}
      uses.low(rest, k, n, more)

def first.rest(us: Lc.Uses(), +k: Name(), o: Lc.Is(us), h: {Lb.Uses.is_first(us, k) == True{} : Bool}) -> {Lc.Mem(Lb.Uses.rest(us), k) == False{} : Bool}:
  match us o:
    case Nil{} _:
      {==}
    case Con{Lb.Use{+j, +n}, +rest} Tuple{+lo, more}:
      %Np.name.eq(j, k, h) : {Lc.Mem(Lb.Uses.names(rest), _) == False{} : Bool}
      uses.low(rest, j, n, Ls.lows(~Lb.Use, ~Lb.Use.cmp, ~Lc.use.trans, rest, Lb.Use{j, n}, lo, more))

def listed.if(b: Bool, +os: Lc.Ops(), +k: Name(), +e: {Ll.Is(Lc.Run(os), k) == b : Bool}, p: Ll.Pos(Lc.Count(os, k))) -> {b == Bool.not(Lc.Mem(Lb.Labels.others(Lc.Run(os)), k)) : Bool}:
  match b:
    case True{}:
      +ls = Lc.Run(os)
      +late = first.rest(Lb.Labels.at(ls, Lc.Cell(k)), k, Lc.at.is(os, Lc.Cell(k)), e)
      %Equal.sym(Bool, Lc.Mem(Lb.Labels.others(ls), k), False{}, none.mem(Lb.Labels.others(ls), k, Lc.others.is(os), (%late : {Lc.Find(Lb.Labels.others(ls), k) == Lc.Also(_, k, None{}) : Maybe<&2, Name()>}; Lc.others.find(os, k)))) : {True{} == Bool.not(_) : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Lc.Mem(Lb.Labels.others(Lc.Run(os)), k), True{}, Ll.late.is(os, k, p, e)) : {False{} == Bool.not(_) : Bool}
      {==}

# FACT: a label in use has one number
def listed(+os: Lc.Ops(), +k: Name(), p: Ll.Pos(Lc.Count(os, k))) -> C.Listed(Lc.Run(os), k):
  listed.if(Ll.Is(Lc.Run(os), k), os, k, {==}, p)

# The labels of all slots
# -----------------------

def pick.self(+k: Name()) -> {Lc.Pick(Lb.Name.cmp(k, k), 1n, 0n) == 1n : Nat}:
  %Equal.sym(Cmp, Lb.Name.cmp(k, k), EQ{}, Lc.name.refl(k)) : {Lc.Pick(_, 1n, 0n) == 1n : Nat}
  {==}

def pos.one(+k: Name(), +n: Nat) -> Ll.Pos(Nat.add(Lc.Pick(Lb.Name.cmp(k, k), 1n, 0n), n)):
  %Equal.sym(Nat, Lc.Pick(Lb.Name.cmp(k, k), 1n, 0n), 1n, pick.self(k)) : Ll.Pos(Nat.add(_, n))
  {==}

def pos.le(a: Nat, b: Nat, h: Ll.Pos(a), le: {Nat.is_le(a, b) == True{} : Bool}) -> Ll.Pos(b):
  match a b:
    case 0n +c:
      K.ft(Ll.Pos(c), h)
    case 1n+_ 0n:
      K.ff(Ll.Pos(0n), le)
    case 1n+_ 1n+_:
      {==}

# each label of the words ws is counted
def Counted(ws: P.Ws(), +os: Lc.Ops()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Cd.Word32.label{+k}, rest}:
      K.P2(Ll.Pos(Lc.Count(os, k)), Counted(rest, os))
    case Con{Cd.Word32.high{+k, _}, rest}:
      K.P2(Ll.Pos(Lc.Count(os, k)), Counted(rest, os))
    case Con{_, rest}:
      Counted(rest, os)

def words.listed(ws: P.Ws(), +os: Lc.Ops(), h: Counted(ws, os)) -> C.Labels(ws, Lc.Run(os)):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Word32.label{+k}, +rest} Tuple{a, more}:
      (listed(os, k, a), words.listed(rest, os, more))
    case Con{Cd.Word32.high{+k, _}, +rest} Tuple{a, more}:
      (listed(os, k, a), words.listed(rest, os, more))
    case Con{Cd.Word32.k{_}, +rest} g:
      (Unit{}, words.listed(rest, os, g))
    case Con{Cd.Word32.fn{_}, +rest} g:
      (Unit{}, words.listed(rest, os, g))

# a list of words after others: all count
def words.app(as: P.Ws(), +bs: P.Ws(), +k: Name()) -> {Fo.Uses.words(k, K.app(Cd.Word32, as, bs)) == Nat.add(Fo.Uses.words(k, as), Fo.Uses.words(k, bs)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +u = Fo.One(k, a)
      %Equal.sym(Nat, Nat.add(Nat.add(u, Fo.Uses.words(k, rest)), Fo.Uses.words(k, bs)), Nat.add(u, Nat.add(Fo.Uses.words(k, rest), Fo.Uses.words(k, bs))), K.add.assoc(u, Fo.Uses.words(k, rest), Fo.Uses.words(k, bs))) : {Nat.add(u, Fo.Uses.words(k, K.app(Cd.Word32, rest, bs))) == _ : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(u, n), Fo.Uses.words(k, K.app(Cd.Word32, rest, bs)), Nat.add(Fo.Uses.words(k, rest), Fo.Uses.words(k, bs)), words.app(rest, bs, k))

# the words of all pieces
def Whole(ys: P.Fs()) -> P.Ws():
  match ys:
    case Nil{}:
      Nil{}
    case Con{y, rest}:
      K.app(Cd.Word32, Mk.Fw(y), Whole(rest))

def whole.uses(ys: P.Fs(), +k: Name()) -> {Fo.Uses.words(k, Whole(ys)) == Dc.Uses(k, ys) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      Equal.trans(Nat, Fo.Uses.words(k, K.app(Cd.Word32, Mk.Fw(y), Whole(rest))), Nat.add(Fo.Uses.words(k, Mk.Fw(y)), Fo.Uses.words(k, Whole(rest))), Nat.add(Fo.Uses.words(k, Mk.Fw(y)), Dc.Uses(k, rest)),
        words.app(Mk.Fw(y), Whole(rest), k), Equal.cong(Nat, Nat, n => Nat.add(Fo.Uses.words(k, Mk.Fw(y)), n), Fo.Uses.words(k, Whole(rest)), Dc.Uses(k, rest), whole.uses(rest, k)))

def one.pos(+as: P.Ws(), +w: Cd.Word32, +bs: P.Ws(), +ys: P.Fs(), +os: Lc.Ops(), +k: Name(), +g: Lc.Agree(os, Dc.Ops(ys, Nil{})), +e: {K.app(Cd.Word32, as, Con{w, bs}) == Whole(ys) : P.Ws()}, +h: {Fo.One(k, w) == 1n : Nat}) -> Ll.Pos(Lc.Count(os, k)):
  %Equal.sym(Nat, Lc.Count(os, k), Dc.Uses(k, ys), K.trans3(Nat, Lc.Count(os, k), Lc.Count(Dc.Ops(ys, Nil{}), k), Nat.add(Dc.Uses(k, ys), 0n), Dc.Uses(k, ys), Dc.agree.count(os, Dc.Ops(ys, Nil{}), k, g), Dc.ops.count(ys, Nil{}, k), K.add.zero(Dc.Uses(k, ys)))) : Ll.Pos(_)
  %whole.uses(ys, k) : Ll.Pos(_)
  %e : Ll.Pos(Fo.Uses.words(k, _))
  %Equal.sym(Nat, Fo.Uses.words(k, K.app(Cd.Word32, as, Con{w, bs})), Nat.add(Fo.Uses.words(k, as), Fo.Uses.words(k, Con{w, bs})), words.app(as, Con{w, bs}, k)) : Ll.Pos(_)
  Ll.pos.r(Fo.Uses.words(k, as), Fo.Uses.words(k, Con{w, bs}), (%Equal.sym(Nat, Fo.One(k, w), 1n, h) : Ll.Pos(Nat.add(_, Fo.Uses.words(k, bs))); {==}))

def shift(+as: P.Ws(), +w: Cd.Word32, +rest: P.Ws(), +bs: P.Ws(), +ys: P.Fs(), e: {K.app(Cd.Word32, as, Con{w, K.app(Cd.Word32, rest, bs)}) == Whole(ys) : P.Ws()}) -> {K.app(Cd.Word32, K.app(Cd.Word32, as, [w]), K.app(Cd.Word32, rest, bs)) == Whole(ys) : P.Ws()}:
  %Equal.sym(P.Ws(), K.app(Cd.Word32, K.app(Cd.Word32, as, [w]), K.app(Cd.Word32, rest, bs)), K.app(Cd.Word32, as, Con{w, K.app(Cd.Word32, rest, bs)}), K.app.assoc(Cd.Word32, as, [w], K.app(Cd.Word32, rest, bs))) : {_ == Whole(ys) : P.Ws()}
  e

# FACT: the labels os of the pieces ys count each label of them. as: the words before ws
def counted(ws: P.Ws(), +as: P.Ws(), +bs: P.Ws(), +ys: P.Fs(), +os: Lc.Ops(), +g: Lc.Agree(os, Dc.Ops(ys, Nil{})), +e: {K.app(Cd.Word32, as, K.app(Cd.Word32, ws, bs)) == Whole(ys) : P.Ws()}) -> Counted(ws, os):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Cd.Word32.label{+k}, +rest}:
      +w : Cd.Word32 = Cd.Word32.label{k}
      (one.pos(as, w, K.app(Cd.Word32, rest, bs), ys, os, k, g, e, pick.self(k)), counted(rest, K.app(Cd.Word32, as, [w]), bs, ys, os, g, shift(as, w, rest, bs, ys, e)))
    case Con{Cd.Word32.high{+k, +a}, +rest}:
      +w : Cd.Word32 = Cd.Word32.high{k, a}
      (one.pos(as, w, K.app(Cd.Word32, rest, bs), ys, os, k, g, e, pick.self(k)), counted(rest, K.app(Cd.Word32, as, [w]), bs, ys, os, g, shift(as, w, rest, bs, ys, e)))
    case Con{Cd.Word32.k{+x}, +rest}:
      counted(rest, K.app(Cd.Word32, as, [Cd.Word32.k{x}]), bs, ys, os, g, shift(as, Cd.Word32.k{x}, rest, bs, ys, e))
    case Con{Cd.Word32.fn{+f}, +rest}:
      counted(rest, K.app(Cd.Word32, as, [Cd.Word32.fn{f}]), bs, ys, os, g, shift(as, Cd.Word32.fn{f}, rest, bs, ys, e))

# a call has no label
def target.labels(m: Maybe<&2, Nat>, +l: Lb.Labels) -> C.Labels([Rl.Fragment.target(m)], l):
  match m:
    case None{}:
      (Unit{}, Unit{})
    case Some{_}:
      (Unit{}, Unit{})

def frag.labels(ws: P.Ws(), +names: R.Names(), +l: Lb.Labels, h: C.Labels(ws, l)) -> C.Labels(Rl.Fragment.words(ws, names), l):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Word32.fn{+f}, Nil{}} _:
      target.labels(Nm.Trie.get(Nat, Lk.Fn.key(f), names), l)
    case Con{Cd.Word32.fn{_}, Con{_, _}} g:
      g
    case Con{Cd.Word32.k{_}, _} g:
      g
    case Con{Cd.Word32.label{_}, _} g:
      g
    case Con{Cd.Word32.high{_, _}, _} g:
      g

def slot.uses(y: Rl.Fragment, +names: R.Names(), +l: Lb.Labels, h: C.Labels(Mk.Fw(y), l)) -> C.Uses(Some{S.Slot.body(y, names)}, l):
  match y:
    case Rl.Fragment{_, _, _, +ws}:
      frag.labels(ws, names, l, h)

# each piece has its labels listed
def Uses(zs: P.Fs(), +names: R.Names(), +l: Lb.Labels) -> Data:
  match zs:
    case Nil{}:
      Unit
    case Con{+z, rest}:
      K.P2(C.Uses(Some{S.Slot.body(z, names)}, l), Uses(rest, names, l))

def pieces.listed(zs: P.Fs(), +as: P.Ws(), +ys: P.Fs(), +names: R.Names(), +os: Lc.Ops(), +g: Lc.Agree(os, Dc.Ops(ys, Nil{})), +e: {K.app(Cd.Word32, as, Whole(zs)) == Whole(ys) : P.Ws()}) -> Uses(zs, names, Lc.Run(os)):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      +ws = Mk.Fw(z)
      (slot.uses(z, names, Lc.Run(os), words.listed(ws, os, counted(ws, as, Whole(rest), ys, os, g, e))),
        pieces.listed(rest, K.app(Cd.Word32, as, ws), ys, names, os, g,
          (%Equal.sym(P.Ws(), K.app(Cd.Word32, K.app(Cd.Word32, as, ws), Whole(rest)), K.app(Cd.Word32, as, K.app(Cd.Word32, ws, Whole(rest))), K.app.assoc(Cd.Word32, as, ws, Whole(rest))) : {_ == Whole(ys) : P.Ws()}; e)))

# what the slots have
def Gets(zs: P.Fs(), +i: Nat, +names: R.Names(), +t: Ed.Bodies.Tree()) -> Data:
  match zs:
    case Nil{}:
      Unit
    case Con{+z, rest}:
      K.P2({Ed.Bodies.get(t, i) == Some{S.Slot.body(z, names)} : Maybe<&2, Cd.Body>}, Gets(rest, 1n+i, names, t))

def gets.tree(zs: P.Fs(), +i: Nat, +names: R.Names(), +bs: Ed.Bodies.Tree(), +n: Nat, +small: P.Small(n), f: P.Fit(zs, i, n)) -> Gets(zs, i, names, S.Tree(zs, i, names, bs)):
  match zs f:
    case Nil{} _:
      Unit{}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{_, +more}:
      +b = S.Slot.body(Rl.Fragment{j, w, top, ws}, names)
      +bs1 = Ed.Bodies.set(bs, i, Some{b})
      (Equal.trans(Maybe<&2, Cd.Body>, Ed.Bodies.get(S.Tree(rest, 1n+i, names, bs1), i), Ed.Bodies.get(bs1, i), Some{b}, S.tree.other(rest, 1n+i, i, names, bs1, n, small, more, K.lt.next(i)), J.bodies.get.set(bs, i, Some{b})),
        gets.tree(rest, 1n+i, names, bs1, n, small, more))

def accounted.go(zs: P.Fs(), +i: Nat, +names: R.Names(), +t: Ed.Bodies.Tree(), +l: Lb.Labels, h: Uses(zs, names, l), g: Gets(zs, i, names, t)) -> C.Accounted(R.Len(zs), i, t, l):
  match zs h g:
    case Nil{} _ _:
      Unit{}
    case Con{+z, +rest} Tuple{a, more} Tuple{e, others}:
      ((%Equal.sym(Maybe<&2, Cd.Body>, Ed.Bodies.get(t, i), Some{S.Slot.body(z, names)}, e) : C.Uses(_, l); a), accounted.go(rest, 1n+i, names, t, l, more, others))

# FACT: the labels of a row are listed for all its slots
def accounted(+zs: P.Fs(), +names: R.Names(), +os: Lc.Ops(), +n: Nat, +small: P.Small(n), +f: P.Fit(zs, 0n, n), +g: Lc.Agree(os, Dc.Ops(zs, Nil{}))) -> C.Accounted(R.Len(zs), 0n, S.Tree(zs, 0n, names, Do.None()), Lc.Run(os)):
  accounted.go(zs, 0n, names, S.Tree(zs, 0n, names, Do.None()), Lc.Run(os), pieces.listed(zs, Nil{}, zs, names, os, g, {==}), gets.tree(zs, 0n, names, Do.None(), n, small, f))
