# A new call in the link
# ======================
#
# Link.submit: a call with a free number, that nobody has yet. Its node has one user more. Then somebody gets it, or it comes back.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/tree.bend as Tp
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./supply.bend as Su
import ./atoms.bend as At
import ./look.bend as Lo
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./release_run.bend as Rn
import ./alike.bend as Al
import ./comes.bend as Co
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./block_link.bend as Bk
import ./serve.bend as Sv

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# with one call more
def counted(l: L.Link, x: L.Call) -> L.Link:
  match l:
    case L.Link{main, cap, slots, +names, shapes, calls, one, two, out, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, L.Supply.take(names), shapes, Tr.Tree.add(~L.Call, calls, L.Supply.next(names), x), one, two, out, places, ask, asked, loose, gone}

def number(l: L.Link) -> U32:
  L.Supply.next(L.Link.names(l))

# and with its ticket
def came(+l: L.Link, +w: L.Who, +t: U32, +x: L.Call) -> L.Link:
  L.Link.open(counted(l, x), w, t, number(l))

def add.use(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32, -x: L.Call) -> {L.Link.add(L.Link.use.of(m, l, n), x) == L.Named{L.Link.use.of(m, counted(l, x), n), number(l)} : L.Named}:
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def open.use(m: Maybe<&2, L.Shape>, a: L.Link, -n: U32, w: L.Who, -t: U32, -c: U32) -> {L.Link.open(L.Link.use.of(m, a, n), w, t, c) == L.Link.use.of(m, L.Link.open(a, w, t, c), n) : L.Link}:
  match m a w:
    case None{} _ _:
      {==}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def counted.shapes(l: L.Link, -x: L.Call) -> {L.Link.shapes(counted(l, x)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def counted.calls(l: L.Link, -x: L.Call) -> {L.Link.calls(counted(l, x)) == Tr.Tree.add(~L.Call, L.Link.calls(l), number(l), x) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def counted.side(l: L.Link, -x: L.Call, w: L.Who) -> {L.Link.side(counted(l, x), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def counted.main(l: L.Link, -x: L.Call) -> {L.Link.main(counted(l, x)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def counted.seen(l: L.Link, -x: L.Call) -> {Re.seen(counted(l, x)) == Lk.taken(Re.seen(l)) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def names.is(l: L.Link) -> {Re.spare(Re.seen(l)) == L.Link.names(l) : L.Supply}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def fits.open(s: L.Side, +t: U32, +c: U32, h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_open(s, Tr.Tree.add(~U32, L.Side.open(s), t, c))):
  match s h:
    case L.Side{_, _, +open, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{b, d}}:
      Tuple{a, Tuple{Ks.fit.add(~U32, open, t, c, b), d}}

# Link.add does what Link.put does, but for the numbers
def same.side(l: L.Link, w: L.Who, -t: U32, -x: L.Call, v: L.Who) -> {Lo.bare(L.Link.side(came(l, w, t, x), v)) == Lo.bare(L.Link.side(L.Link.open(L.Link.put(l, number(l), x), w, t, number(l)), v)) : L.Side}:
  match l w v:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{} L.Who.out{}:
      {==}

def came.alike(+l: L.Link, +w: L.Who, +t: U32, +x: L.Call) -> Lo.Alike(L.Link.open(L.Link.put(l, number(l), x), w, t, number(l)), came(l, w, t, x)):
  +a = {L.Link.put(l, number(l), x) : L.Link}
  +b = {counted(l, x) : L.Link}
  +sa = {L.Side.with_open(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(a, w)), t, number(l))) : L.Side}
  +sb = {L.Side.with_open(L.Link.side(b, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(b, w)), t, number(l))) : L.Side}
  +es = {Equal.trans(L.Dict(L.Shape), L.Link.shapes(L.Link.set(b, w, sb)), L.Link.shapes(b), L.Link.shapes(L.Link.set(a, w, sa)), At.set.shapes(b, w, sb), Equal.trans(L.Dict(L.Shape), L.Link.shapes(b), L.Link.shapes(l), L.Link.shapes(L.Link.set(a, w, sa)), counted.shapes(l, x),
    Equal.sym(L.Dict(L.Shape), L.Link.shapes(L.Link.set(a, w, sa)), L.Link.shapes(l), Equal.trans(L.Dict(L.Shape), L.Link.shapes(L.Link.set(a, w, sa)), L.Link.shapes(a), L.Link.shapes(l), At.set.shapes(a, w, sa), At.put.shapes(l, number(l), x))))) : {L.Link.shapes(L.Link.set(b, w, sb)) == L.Link.shapes(L.Link.set(a, w, sa)) : L.Dict(L.Shape)}}
  Tuple{Equal.trans(Bool, L.Link.main(L.Link.set(b, w, sb)), L.Link.main(b), L.Link.main(L.Link.set(a, w, sa)), At.set.main(b, w, sb), Equal.trans(Bool, L.Link.main(b), L.Link.main(l), L.Link.main(L.Link.set(a, w, sa)), counted.main(l, x),
      Equal.sym(Bool, L.Link.main(L.Link.set(a, w, sa)), L.Link.main(l), Equal.trans(Bool, L.Link.main(L.Link.set(a, w, sa)), L.Link.main(a), L.Link.main(l), At.set.main(a, w, sa), At.put.main(l, number(l), x))))),
    Tuple{Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.set(b, w, sb)), L.Link.calls(b), L.Link.calls(L.Link.set(a, w, sa)), At.set.calls(b, w, sb), Equal.trans(L.Dict(L.Call), L.Link.calls(b), Tr.Tree.add(~L.Call, L.Link.calls(l), number(l), x), L.Link.calls(L.Link.set(a, w, sa)), counted.calls(l, x),
        Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.set(a, w, sa)), Tr.Tree.add(~L.Call, L.Link.calls(l), number(l), x), Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.set(a, w, sa)), L.Link.calls(a), Tr.Tree.add(~L.Call, L.Link.calls(l), number(l), x), At.set.calls(a, w, sa), At.put.calls(l, number(l), x))))),
      Tuple{W.Three{same.side(l, w, t, x, L.Who.one{}), same.side(l, w, t, x, L.Who.two{}), same.side(l, w, t, x, L.Who.out{})}, Tuple{Rn.nodes.eq(L.Link.set(a, w, sa), L.Link.set(b, w, sb), es), Rn.kids.eq(L.Link.set(a, w, sa), L.Link.set(b, w, sb), es)}}}}

def none.get(m: Maybe<&2, L.Call>, h: Su.Fa(Maybe.is_some(&2, L.Call, m))) -> {m == None{} : Maybe<&2, L.Call>}:
  match m:
    case Some{+x}:
      K.ft({Some{x} == None{} : Maybe<&2, L.Call>}, h)
    case None{}:
      {==}

def not.has(b: Bool, h: Su.Fa(b)) -> So(Bool.not(b)):
  match b:
    case True{}:
      K.ft(So(False{}), h)
    case False{}:
      {==}

# the ticket t of w is free
def Open(-l: L.Link, -w: L.Who, -t: U32) -> Data:
  Ev.Every(j => {Bool.not(I.s.open(l, w, t, j)) == True{} : Bool})

def kept.open(s: L.Side, -o: L.Dict(U32)) -> {Re.kept(L.Side.with_open(s, o)) == Re.kept(s) : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def free.of(+l: L.Link, +h: Re.Held, -p: Nat, b: Re.Table(Re.seen(l), L.Link.calls(l), h, p, 0n)) -> Su.Free(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l)):
  match b:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}:
      a

def node.seen(l: L.Link, -n: U32, h: So(I.l.node(l, n))) -> So(Maybe.is_some(&2, L.Shape, Re.shape(Re.seen(l), n))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

# LAW: the call is there, and its node has a user that is still to be counted
def coming(+l: L.Link, +q: St.Mid, +p: Nat, +w: L.Who, +t: U32, +node: U32, +no: Su.Fa(L.Link.is_full(l)), +ht: Open(l, w, t), +hd: So(Bool.not(I.s.dead(l, w))), +hn: So(I.l.node(l, node)), +ho: So(Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(St.Mid.d(q), node)))),
  +hm: So((L.Link.main(l) && L.Who.is_same(w, L.Who.one{})) || (Bool.not(L.Link.main(l)) && L.Who.is_same(w, L.Who.out{}))), f: St.Fine(l, Sv.done(q), Nil{}, p, 0n)) ->
  Bk.Near(came(l, w, t, Lk.new(node, w, t, None{}, None{})), Fr.with(q, [number(l)], Nil{}, Nil{}, Nil{}), p, 0n, [node]):
  match f:
    case Tuple{+old, Tuple{+b, +g}}:
      +x = {Lk.new(node, w, t, None{}, None{}) : L.Call}
      +c = {number(l) : U32}
      +a = {counted(l, x) : L.Link}
      +sa = {L.Side.with_open(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(a, w)), t, c)) : L.Side}
      +m = {L.Link.set(a, w, sa) : L.Link}
      +es = {names.is(l) : {Re.spare(Re.seen(l)) == L.Link.names(l) : L.Supply}}
      +nh = {(%es : Su.Fa(L.Dict.has(~L.Call, L.Link.calls(l), L.Supply.next(_))); Su.next(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l), free.of(l, St.Mid.h(q), p, b))) : Su.Fa(I.c.has(l, c))}
      +ga = {Rs.fitted.same(l, a, L.Link.side(l, L.Who.one{}), counted.side(l, x, L.Who.one{}), counted.side(l, x, L.Who.two{}), counted.side(l, x, L.Who.out{}), g) : Rs.Fitted(a)}
      Tuple{Al.alike(Co.comes.s2(l, c, node, w, t), St.Mid.d(q), St.Mid.g(q), m, Nil{}, [c], Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q),
          Co.comes(l, St.Mid.d(q), St.Mid.g(q), c, node, w, t, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, not.has(I.c.has(l, c), nh), ht, hd, hn, ho, hm), came.alike(l, w, t, x)),
        Tuple{(%Equal.sym(Re.Seen, Re.seen(m), Lk.taken(Re.seen(l)), Equal.trans(Re.Seen, Re.seen(m), Re.seen(a), Lk.taken(Re.seen(l)), Re.set.seen(a, w, sa, kept.open(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(a, w)), t, c))), counted.seen(l, x))) : La.Behind(_, L.Link.calls(m), St.Mid.h(q), p, 0n, [node]);
            %Equal.sym(L.Dict(L.Call), L.Link.calls(m), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), Equal.trans(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(a), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), At.set.calls(a, w, sa), counted.calls(l, x))) : La.Behind(Lk.taken(Re.seen(l)), _, St.Mid.h(q), p, 0n, [node]);
            Lk.call(Re.seen(l), L.Link.calls(l), St.Mid.h(q), p, 0n, c, node, w, t, None{}, None{}, Equal.cong(L.Supply, U32, z => L.Supply.next(z), Re.spare(Re.seen(l)), L.Link.names(l), es), none.get(I.call(l, c), nh), node.seen(l, node, hn),
              (%Equal.sym(L.Supply, Re.spare(Re.seen(l)), L.Link.names(l), es) : Su.Fa(L.Supply.is_full(_)); no), b)),
          Rs.fitted.set(a, w, sa, fits.open(L.Link.side(a, w), t, c, Rs.fitted.at(a, w, ga)), ga)}}

# The call of the outside
# -----------------------

def root.of(+l: L.Link, +root: U32) -> U32:
  L.Link.node(l, L.Who.out{}, root)

def fresh(+l: L.Link, +t: U32, +root: U32) -> Sv.Fresh:
  Sv.Fresh{root.of(l, root), L.Who.out{}, t, None{}, None{}}

# the link before somebody gets it
def waiting(+l: L.Link, +t: U32, +root: U32) -> L.Link:
  L.Link.use(came(l, L.Who.out{}, t, Lk.new(root.of(l, root), L.Who.out{}, t, None{}, None{})), root.of(l, root))

def go(+c: U32, m: L.Link) -> L.Link:
  L.Place.take(m, w => k => L.Link.serve(c, w, k), k => L.Link.serve(c, L.Who.two{}, k))

def came.shape(+l: L.Link, +w: L.Who, +t: U32, +x: L.Call, +n: U32) -> {I.shape(came(l, w, t, x), n) == I.shape(l, n) : Maybe<&2, L.Shape>}:
  +a = {counted(l, x) : L.Link}
  Equal.cong(L.Dict(L.Shape), Maybe<&2, L.Shape>, z => Tr.Tree.get(~L.Shape, z, n), L.Link.shapes(came(l, w, t, x)), L.Link.shapes(l),
    Equal.trans(L.Dict(L.Shape), L.Link.shapes(came(l, w, t, x)), L.Link.shapes(a), L.Link.shapes(l), At.set.shapes(a, w, L.Side.with_open(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(a, w)), t, number(l)))), counted.shapes(l, x)))

def submit.is(+l: L.Link, +t: U32, +root: U32) -> {L.Link.submit(l, t, root) == go(number(l), waiting(l, t, root)) : L.Link}:
  +n = {root.of(l, root) : U32}
  +x = {Lk.new(n, L.Who.out{}, t, None{}, None{}) : L.Call}
  +s = {I.shape(l, n) : Maybe<&2, L.Shape>}
  %Equal.sym(Maybe<&2, L.Shape>, I.shape(came(l, L.Who.out{}, t, x), n), s, came.shape(l, L.Who.out{}, t, x, n)) : {L.Link.submit(l, t, root) == go(number(l), L.Link.use.of(_, came(l, L.Who.out{}, t, x), n)) : L.Link}
  %open.use(s, counted(l, x), n, L.Who.out{}, t, number(l)) : {L.Link.submit(l, t, root) == go(number(l), _) : L.Link}
  Equal.cong(L.Named, L.Link, z => L.Named.serve(z, t), L.Link.add(L.Link.use.of(s, l, n), x), L.Named{L.Link.use.of(s, counted(l, x), n), number(l)}, add.use(s, l, n, x))

def out.main(m: Bool, h: So(Bool.not(m))) -> So((m && False{}) || (Bool.not(m) && True{})):
  match m:
    case True{}:
      K.ff(So(False{}), h)
    case False{}:
      {==}

def came.calls(+l: L.Link, +w: L.Who, +t: U32, +x: L.Call) -> {L.Link.calls(came(l, w, t, x)) == Tr.Tree.add(~L.Call, L.Link.calls(l), number(l), x) : L.Dict(L.Call)}:
  +a = {counted(l, x) : L.Link}
  Equal.trans(L.Dict(L.Call), L.Link.calls(came(l, w, t, x)), L.Link.calls(a), Tr.Tree.add(~L.Call, L.Link.calls(l), number(l), x), At.set.calls(a, w, L.Side.with_open(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(a, w)), t, number(l)))), counted.calls(l, x))

def call.there(+l: L.Link, +a: L.Link, +b: L.Link, +c: U32, +x: L.Call, e: Bk.Looks(a, b), h: {L.Link.calls(a) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, x) : L.Dict(L.Call)}) -> {I.call(b, c) == Some{x} : Maybe<&2, L.Call>}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(b), L.Link.calls(a), Rn.calls.eq(a, b, Bk.looks.hush(a, b, e))) : {Tr.Tree.get(~L.Call, _, c) == Some{x} : Maybe<&2, L.Call>}
  %Equal.sym(L.Dict(L.Call), L.Link.calls(a), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), h) : {Tr.Tree.get(~L.Call, _, c) == Some{x} : Maybe<&2, L.Call>}
  Tp.get.same(~L.Call, L.Link.calls(l), c, x)

# LAW: Link.submit. b: the link with the call, before somebody gets it
def Submitted(+l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, +t: U32, +root: U32) -> Type:
  Sv.Sent(waiting(l, t, root), m, Sv.done(q), p, number(l), fresh(l, t, root)) & Bk.Looks(came(l, L.Who.out{}, t, Lk.new(root.of(l, root), L.Who.out{}, t, None{}, None{})), waiting(l, t, root))

def submit(+l: L.Link, +q: St.Mid, +p: Nat, +t: U32, +root: U32, +no: Su.Fa(L.Link.is_full(l)), +ht: Open(l, L.Who.out{}, t), +hd: So(Bool.not(I.s.dead(l, L.Who.out{}))), +hn: So(I.l.node(l, root.of(l, root))), +ho: So(Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(St.Mid.d(q), root.of(l, root))))), +hm: So(Bool.not(L.Link.main(l))), f: St.Fine(l, Sv.done(q), Nil{}, p, 0n)) ->
  Submitted(l, L.Link.submit(l, t, root), q, p, t, root):
  +n = {root.of(l, root) : U32}
  +x = {Lk.new(n, L.Who.out{}, t, None{}, None{}) : L.Call}
  +a = {came(l, L.Who.out{}, t, x) : L.Link}
  +b = {waiting(l, t, root) : L.Link}
  +c = {number(l) : U32}
  +q1 = {Fr.with(q, [c], Nil{}, Nil{}, Nil{}) : St.Mid}
  +g = {Bk.use(a, q1, p, 0n, n, Nil{}, (%Equal.sym(Maybe<&2, L.Shape>, I.shape(a, n), I.shape(l, n), came.shape(l, L.Who.out{}, t, x, n)) : So(Maybe.is_some(&2, L.Shape, _)); hn), coming(l, q, p, L.Who.out{}, t, n, no, ht, hd, hn, ho, out.main(L.Link.main(l), hm), f)) : Bk.Went(a, b, q1, p, 0n, Nil{})}
  +e = {Bk.went.looks(a, b, q1, p, 0n, Nil{}, g) : Bk.Looks(a, b)}
  %Equal.sym(L.Link, L.Link.submit(l, t, root), go(c, b), submit.is(l, t, root)) : Submitted(l, _, q, p, t, root)
  Tuple{Sv.place(b, q, p, c, n, t, Tuple{Bk.near.done(b, q1, p, 0n, Bk.went.near(a, b, q1, p, 0n, Nil{}, g)), call.there(l, a, b, c, x, e, came.calls(l, L.Who.out{}, t, x))}), e}
