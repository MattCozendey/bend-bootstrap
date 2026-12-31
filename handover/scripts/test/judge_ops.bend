import Base
import ../src/Shared/shared.bend as Sd
import ../src/Shared/tree.bend as Tr
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Targets/Pair/partner.bend as Pa
import ../src/Targets/Pair/body.bend as B
import ../src/Targets/Pair/role.bend as Ro
import ../src/Targets/Pair/read.bend as Rd
import ../src/Targets/Pair/link.bend as L
import ../src/Targets/Pair/nest.bend as Ne
import ../src/Targets/Pair/proofs/link/inv.bend as I
import ./judge.bend as J

# After each step of a random pair: what does the state of the link say, and is it so?

def Us() -> Data:
  L.Us()

# Values that are one
def Nats.are(a: List<&2, Nat>, b: List<&2, Nat>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{x, xs} Con{y, ys}: Nat.is_eq(x, y) && Nats.are(xs, ys)
    case _ _: False{}

def Val.are(a: Fl.Val, b: Fl.Val) -> Bool:
  match a b:
    case Fl.Val.u32{x} Fl.Val.u32{y}: U32.is_eq(x, y)
    case Fl.Val.con{x, xs} Fl.Val.con{y, ys}: Val.are(x, y) && Val.are(xs, ys)
    case Fl.Val.nil{} Fl.Val.nil{}: True{}
    case Fl.Val.opq{} Fl.Val.opq{}: True{}
    case _ _: False{}

def Offer.are(a: Pa.Offer, b: Pa.Offer) -> Bool:
  match a b:
    case Pa.Offer{Nt.Fn.rt{x}, vs, hs} Pa.Offer{Nt.Fn.rt{y}, us, ks}: Nat.is_eq(x, y) && Val.are(vs, us) && Nats.are(hs, ks)
    case _ _: False{}

def Item.are(a: B.Item, b: B.Item) -> Bool:
  match a b:
    case B.Item.val{x} B.Item.val{y}: Val.are(x, y)
    case B.Item.call{x} B.Item.call{y}: Offer.are(x, y)
    case _ _: False{}

def Open.are(a: Ro.Open, b: Ro.Open) -> Bool:
  match a b:
    case Ro.Open{p, x} Ro.Open{q, y}: I.root.is(p, q) && Offer.are(x, y)

def both(~A: Data, ~f: A -> A -> Bool, a: Maybe<&2, A>, b: Maybe<&2, A>) -> Bool:
  match a b:
    case Some{x} Some{y}: f(x, y)
    case None{} None{}: True{}
    case _ _: False{}

# What each node means
def shape.item(l: Maybe<&2, L.Shape>, h: Maybe<&2, J.Bs()>, kids: Us() -> Maybe<&2, List<&2, Fl.Val>>) -> Maybe<&2, B.Item>:
  match l h:
    case Some{L.Shape{ks, _, _}} Some{bs}: Maybe.bind(&2, List<&2, Fl.Val>, B.Item, kids(ks), vs => B.Body.is(J.ns(), vs, bs))
    case _ _: None{}

def kids.of(ks: Us(), f: U32 -> Maybe<&2, B.Item>) -> Maybe<&2, List<&2, Fl.Val>>:
  match ks:
    case Nil{}: Some{Nil{}}
    case Con{k, Nil{}}: Maybe.map(&2, Fl.Val, List<&2, Fl.Val>, v => [v], Ro.Item.value(f(k)))
    case _: None{}

def node.item(fuel: Nat, +x: J.Two(), +n: U32) -> Maybe<&2, B.Item>:
  match fuel x:
    case 0n _: None{}
    case 1n+m Ne.Both{_, _, l, h, _, _, _}: shape.item(I.shape(l, n), Ne.Heap.get(~J.Bs(), h, n), ks => kids.of(ks, k => node.item(m, x, k)))

def item.add(i: Maybe<&2, B.Item>, n: U32, d: I.Items()) -> I.Items():
  match i:
    case Some{i}: Tr.Tree.add(~B.Item, d, n, i)
    case None{}: d

def items.go(ns: Us(), +x: J.Two(), +d: I.Items()) -> I.Items():
  match ns:
    case Nil{}: d
    case Con{+n, rest}: items.go(rest, x, item.add(node.item(4n, x, n), n, d))


# The keys that can have something
# --------------------------------

def link(x: J.Two()) -> L.Link:
  Ne.Both.link(~J.Toy, ~J.Toy, x)

def all(ks: Us(), +f: Us()) -> Us():
  List.append(&2, U32, ks, f)

def keys(~A: Data, t: L.Dict(A)) -> Us():
  Tr.Tree.keys(~A, t)

def Side.all(s: L.Side) -> Us():
  match s:
    case L.Side{L.View{has, cells, _}, ks, open, work, _, _, aw, near, _, _, _, _, _, _}:
      List.append(&2, U32, keys(~U32, has), List.append(&2, U32, keys(~U32, cells), List.append(&2, U32, keys(~U32, ks), List.append(&2, U32, keys(~U32, open), List.append(&2, U32, keys(~Unit, work), List.append(&2, U32, keys(~Unit, aw), keys(~Unit, near)))))))

def Talk.all(t: Ro.Talk) -> Us():
  match t:
    case Ro.Talk{got, sent, _, _, open, work, _, _}: List.append(&2, U32, J.names(~B.Item, got), List.append(&2, U32, J.names(~B.Item, sent), List.append(&2, U32, J.names(~Ro.Open, open), J.names(~Pa.Offer, work))))

def Heap.names(h: Ne.Heap<J.Bs()>) -> L.Supply:
  match h:
    case Ne.Heap{s, _}: s

def Heap.keys(h: Ne.Heap<J.Bs()>) -> Us():
  match h:
    case Ne.Heap{_, d}: keys(~J.Bs(), d)

# without those that come twice
def once(ks: Us(), t: L.Marks()) -> Us():
  match ks:
    case Nil{}: keys(~Unit, t)
    case Con{k, rest}: once(rest, L.Marks.add(t, k))


def Heap.dict(h: Ne.Heap<J.Bs()>) -> L.Dict(J.Bs()):
  match h:
    case Ne.Heap{_, d}: d

def V.names(v: L.View) -> L.Supply:
  match v:
    case L.View{_, _, s}: s

def T.got(t: Ro.Talk) -> Ro.Blocks():
  Ro.Talk.got(t)

def T.sent(t: Ro.Talk) -> Ro.Blocks():
  match t:
    case Ro.Talk{_, sent, _, _, _, _, _, _}: sent

def T.wait(t: Ro.Talk) -> Ro.Wait:
  match t:
    case Ro.Talk{_, _, _, wait, _, _, _, _}: wait

def T.rest(t: Ro.Talk) -> List<&2, J.Bs()>:
  match t:
    case Ro.Talk{_, _, _, _, _, _, rest, _}: rest

def Supply.spare(ns: Us(), +top: U32, +k: U32) -> Bool:
  match ns:
    case Nil{}: True{}
    case Con{+n, +rest}: U32.is_lt(n, top) && Bool.not(I.has(rest, n)) && Supply.spare(rest, top, k)

def Supply.ok(~A: Data, s: L.Supply, +d: L.Dict(A), +k: U32) -> Bool:
  match s:
    case L.Supply{+top, +spare}: I.so(L.Dict.has(~A, d, k), U32.is_lt(k, top) && Bool.not(I.has(spare, k))) && Supply.spare(spare, top, k)

def Size.ok(x: Maybe<&2, L.Shape>, b: Maybe<&2, J.Bs()>) -> Bool:
  match x b:
    case Some{L.Shape{_, n, _}} Some{bs}: Nat.is_eq(Ro.size(bs), n)
    case None{} _: True{}
    case _ None{}: False{}

def Us.are_one(a: Us(), b: Us()) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{x, xs} Con{y, ys}: U32.is_eq(x, y) && Us.are_one(xs, ys)
    case _ _: False{}

# what the role waits for by its talk u, and by the link. A role that runs waits for nothing
def Wait.ok(runs: Bool, x: L.Wait, y: Ro.Wait, u: Ro.Talk, l: L.Link) -> Bool:
  match runs x y:
    case True{} _ Ro.Wait.none{}: True{}
    case False{} L.Wait.none{} Ro.Wait.none{}: True{}
    case False{} L.Wait.user{} Ro.Wait.begin{}: True{}
    case False{} L.Wait.user{} Ro.Wait.response{}: True{}
    case False{} L.Wait.named{cs, _} Ro.Wait.any{ts}: Us.are_one(I.tickets(cs, l, Nil{}), ts)
    case False{} L.Wait.any{} Ro.Wait.any{+ts}: L.Us.are(ts) && Us.are_one(Ro.Opens.names(J.Talk.open(u)), ts)
    case _ _ _: False{}

def is_user(w: Ro.Wait) -> Bool:
  match w:
    case Ro.Wait.begin{}: True{}
    case Ro.Wait.response{}: True{}
    case _: False{}

def is_begin(w: Ro.Wait) -> Bool:
  match w:
    case Ro.Wait.begin{}: True{}
    case _: False{}

def len(xs: List<&2, J.Bs()>) -> Nat:
  List.length(&2, J.Bs(), xs)

# after a step: the pair waits for the user when its main does, and has not got the word. And then the same requests were made, and the same responses are to come
def Asked.ok(+l: L.Link, +a: Ro.Talk, +t: Ro.Talk) -> Bool:
  +s = L.Link.side(l, L.Who.one{})
  +got = Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s))
  +waits = I.is_user(L.Side.wait(s)) && Bool.not(L.Side.runs(s))
  Bool.not(Maybe.is_some(&2, L.Body, L.Link.ask(l))) && I.same(waits && Bool.not(got), is_user(T.wait(t))) &&
    I.so(is_user(T.wait(t)), Bool.pick(Bool, is_begin(T.wait(a)), is_begin(T.wait(t)), Bool.not(is_begin(T.wait(t))))) &&
    Nat.is_eq(len(J.Talk.asked(a)), len(J.Talk.asked(t))) &&
    Bool.pick(Bool, got && Bool.not(is_begin(T.wait(a))), Nat.is_eq(len(T.rest(a)), 1n+len(T.rest(t))), Nat.is_eq(len(T.rest(a)), len(T.rest(t))))

type E is Data:
  E{l: L.Link, d: I.Items(), h: Ne.Heap<J.Bs()>, a: Ro.Talk, b: Ro.Talk, t: Ro.Talk}

def every(~p: E -> U32 -> Bool, ks: Us(), +e: E) -> Bool:
  match ks:
    case Nil{}: True{}
    case Con{k, rest}: p(e)(k) && every(~p, rest, e)

def every2.at(~p: E -> U32 -> U32 -> Bool, js: Us(), +k: U32, +e: E) -> Bool:
  match js:
    case Nil{}: True{}
    case Con{j, rest}: p(e)(k)(j) && every2.at(~p, rest, k, e)

def every2(~p: E -> U32 -> U32 -> Bool, ks: Us(), +js: Us(), +e: E) -> Bool:
  match ks:
    case Nil{}: True{}
    case Con{k, rest}: every2.at(~p, js, k, e) && every2(~p, rest, js, e)

# n when it does not hold
def fails(ok: Bool, n: U32, rest: Unit -> U32) -> U32:
  match ok:
    case True{}: rest(Unit{})
    case False{}: n

def is0(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, d, _, a, _, _}: L.Side.is_dead(L.Link.side(l, L.Who.one{})) || both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, T.got(a), k), I.role.got(d, l, L.Who.one{}, k))

def is1(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, d, _, a, _, _}: L.Side.is_dead(L.Link.side(l, L.Who.one{})) || both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, T.sent(a), k), I.role.sent(d, l, L.Who.one{}, k))

def is2(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, d, _, a, _, _}: L.Side.is_dead(L.Link.side(l, L.Who.one{})) || both(~Ro.Open, ~Open.are, Ro.Table.get(~Ro.Open, J.Talk.open(a), k), I.role.open(d, l, L.Who.one{}, k))

def is3(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, d, _, a, _, _}: L.Side.is_dead(L.Link.side(l, L.Who.one{})) || both(~Pa.Offer, ~Offer.are, Ro.Table.get(~Pa.Offer, J.Talk.work(a), k), I.role.work(d, l, L.Who.one{}, k))

def is4(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, d, _, _, b, _}: L.Side.is_dead(L.Link.side(l, L.Who.two{})) || both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, T.got(b), k), I.role.got(d, l, L.Who.two{}, k))

def is5(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, d, _, _, b, _}: L.Side.is_dead(L.Link.side(l, L.Who.two{})) || both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, T.sent(b), k), I.role.sent(d, l, L.Who.two{}, k))

def is6(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, d, _, _, b, _}: L.Side.is_dead(L.Link.side(l, L.Who.two{})) || both(~Ro.Open, ~Open.are, Ro.Table.get(~Ro.Open, J.Talk.open(b), k), I.role.open(d, l, L.Who.two{}, k))

def is7(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, d, _, _, b, _}: L.Side.is_dead(L.Link.side(l, L.Who.two{})) || both(~Pa.Offer, ~Offer.are, Ro.Table.get(~Pa.Offer, J.Talk.work(b), k), I.role.work(d, l, L.Who.two{}, k))

def is8(e: E, +k: U32) -> Bool:
  match e:
    case E{l, d, _, _, _, t}: both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, T.got(t), k), I.out.got(d, l, k))

def is9(e: E, +k: U32) -> Bool:
  match e:
    case E{l, d, _, _, _, t}: both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, T.sent(t), k), I.out.sent(d, l, k))

def is10(e: E, +k: U32) -> Bool:
  match e:
    case E{l, d, _, _, _, t}: both(~Ro.Open, ~Open.are, Ro.Table.get(~Ro.Open, J.Talk.open(t), k), I.out.open(d, l, k))

def is11(e: E, +k: U32) -> Bool:
  match e:
    case E{l, d, _, _, _, t}: both(~Pa.Offer, ~Offer.are, Ro.Table.get(~Pa.Offer, J.Talk.work(t), k), I.out.work(d, l, k))

def is12(e: E, +k: U32) -> Bool:
  match e:
    case E{l, d, _, _, _, _}: I.call.node(d, l, k)

def is13(e: E, +k: U32) -> Bool:
  match e:
    case E{l, d, _, _, _, _}: I.call.answer(d, l, k)

def is14(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.lives(l, k)

def is15(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.parent(l, k)

def is16(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.main(l, k)

def is17(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.ticket(l, k)

def is18(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.under(l, k)

def is19(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.root(l, k)

def is20(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.is_node(l, k)

def is21(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.runs(l, k)

def is22(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.node.users(l, k)

def is23(e: E, +k: U32) -> Bool:
  match e:
    case E{l, d, _, _, _, _}: I.node.kids(d, l, k)

def is24(e: E, +k: U32) -> Bool:
  match e:
    case E{l, d, _, _, _, _}: I.same(I.is_node(l, k), Maybe.is_some(&2, B.Item, I.item(d, k)))

def is25(e: E, +k: U32, +j: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.parts(l, k, j)

def is26(e: E, +k: U32, +j: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.away(l, k, j)

def is27(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.ticket.call(l, L.Who.one{}, k)

def is28(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.ticket.call(l, L.Who.two{}, k)

def is29(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.ticket.call(l, L.Who.out{}, k)

def is30(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.work.call(l, L.Who.one{}, k)

def is31(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.work.call(l, L.Who.two{}, k)

def is32(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.work.call(l, L.Who.out{}, k)

def is33(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.key.node(l, L.Who.one{}, k)

def is34(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.key.node(l, L.Who.two{}, k)

def is35(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.key.node(l, L.Who.out{}, k)

def is36(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.cell.node(l, L.Who.one{}, k)

def is37(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.cell.node(l, L.Who.two{}, k)

def is38(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.cell.node(l, L.Who.out{}, k)

def is39(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.node.cell(l, L.Who.one{}, k)

def is40(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.node.cell(l, L.Who.two{}, k)

def is41(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.node.cell(l, L.Who.out{}, k)

def is42(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.submit(l, L.Who.one{}, k)

def is43(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.cancel(l, L.Who.one{}, k)

def is44(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.heard(l, L.Who.one{}, k)

def is45(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.submit(l, L.Who.two{}, k)

def is46(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.cancel(l, L.Who.two{}, k)

def is47(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.heard(l, L.Who.two{}, k)

def is48(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.submit(l, L.Who.out{}, k)

def is49(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.cancel(l, L.Who.out{}, k)

def is50(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.heard(l, L.Who.out{}, k)

def is51(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.first(l, L.Who.one{}, k)

def is52(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.near(l, L.Who.one{}, k)

def is53(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.wait.awaits(l, L.Who.one{}, k)

def is54(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.dead.at(l, L.Who.one{}, k)

def is55(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.user.ok(l, L.Who.one{})

def is56(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, _, _, _, _, _}: L.Side.runs(L.Link.side(l, L.Who.one{})) || I.wait.named(L.Side.wait(L.Link.side(l, L.Who.one{})), l, L.Who.one{})

def is57(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, _, _, +a, _, _}: L.Side.is_dead(L.Link.side(l, L.Who.one{})) || Wait.ok(L.Side.runs(L.Link.side(l, L.Who.one{})), L.Side.wait(L.Link.side(l, L.Who.one{})), T.wait(a), a, l)

def is58(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.first(l, L.Who.two{}, k)

def is59(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.call.near(l, L.Who.two{}, k)

def is60(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.wait.awaits(l, L.Who.two{}, k)

def is61(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.dead.at(l, L.Who.two{}, k)

def is62(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, _, _, _}: I.user.ok(l, L.Who.two{})

def is63(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, _, _, _, _, _}: L.Side.runs(L.Link.side(l, L.Who.two{})) || I.wait.named(L.Side.wait(L.Link.side(l, L.Who.two{})), l, L.Who.two{})

def is64(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, _, _, _, +b, _}: L.Side.is_dead(L.Link.side(l, L.Who.two{})) || Wait.ok(L.Side.runs(L.Link.side(l, L.Who.two{})), L.Side.wait(L.Link.side(l, L.Who.two{})), T.wait(b), b, l)

def is65(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, h, _, _, _}: Nat.is_eq(I.body.uses(l, k), I.one_if(Maybe.is_some(&2, J.Bs(), Ne.Heap.get(~J.Bs(), h, k))))

def is66(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, _, _, _, _, _}: Supply.ok(~L.Call, L.Link.names(l), L.Link.calls(l), k)

def is67(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, _, _, _, _, _}: Supply.ok(~U32, V.names(L.Side.view(L.Link.side(l, L.Who.one{}))), L.View.cells(L.Side.view(L.Link.side(l, L.Who.one{}))), k)

def is68(e: E, +k: U32) -> Bool:
  match e:
    case E{+l, _, _, _, _, _}: Supply.ok(~U32, V.names(L.Side.view(L.Link.side(l, L.Who.two{}))), L.View.cells(L.Side.view(L.Link.side(l, L.Who.two{}))), k)

def is69(e: E, +k: U32) -> Bool:
  match e:
    case E{_, _, +h, _, _, _}: Supply.ok(~J.Bs(), Heap.names(h), Heap.dict(h), k)

def is70(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, h, _, _, _}: Size.ok(I.shape(l, k), Ne.Heap.get(~J.Bs(), h, k))

def is71(e: E, +k: U32) -> Bool:
  match e:
    case E{l, _, _, a, _, t}: Asked.ok(l, a, t)

def check(+ks: Us(), +cs: Us(), +e: E) -> U32:
  fails(every(~is0, ks, e), 1, _ => fails(every(~is1, ks, e), 2, _ => fails(every(~is2, ks, e), 3, _ => fails(every(~is3, ks, e), 4, _ => fails(every(~is4, ks, e), 5, _ => fails(every(~is5, ks, e), 6, _ => fails(every(~is6, ks, e), 7, _ => fails(every(~is7, ks, e), 8, _ => fails(every(~is8, ks, e), 9, _ => fails(every(~is9, ks, e), 10, _ => fails(every(~is10, ks, e), 11, _ => fails(every(~is11, ks, e), 12, _ => fails(every(~is12, ks, e), 13, _ => fails(every(~is13, ks, e), 14, _ => fails(every(~is14, ks, e), 15, _ => fails(every(~is15, ks, e), 16, _ => fails(every(~is16, ks, e), 17, _ => fails(every(~is17, ks, e), 18, _ => fails(every(~is18, ks, e), 19, _ => fails(every(~is19, ks, e), 20, _ => fails(every(~is20, ks, e), 21, _ => fails(every(~is21, ks, e), 22, _ => fails(every(~is22, ks, e), 23, _ => fails(every(~is23, ks, e), 24, _ => fails(every(~is24, ks, e), 25, _ => fails(every2(~is25, cs, cs, e), 26, _ => fails(every2(~is26, cs, cs, e), 27, _ => fails(every(~is27, ks, e), 28, _ => fails(every(~is28, ks, e), 29, _ => fails(every(~is29, ks, e), 30, _ => fails(every(~is30, ks, e), 31, _ => fails(every(~is31, ks, e), 32, _ => fails(every(~is32, ks, e), 33, _ => fails(every(~is33, ks, e), 34, _ => fails(every(~is34, ks, e), 35, _ => fails(every(~is35, ks, e), 36, _ => fails(every(~is36, ks, e), 37, _ => fails(every(~is37, ks, e), 38, _ => fails(every(~is38, ks, e), 39, _ => fails(every(~is39, ks, e), 40, _ => fails(every(~is40, ks, e), 41, _ => fails(every(~is41, ks, e), 42, _ => fails(every(~is42, ks, e), 43, _ => fails(every(~is43, ks, e), 44, _ => fails(every(~is44, ks, e), 45, _ => fails(every(~is45, ks, e), 46, _ => fails(every(~is46, ks, e), 47, _ => fails(every(~is47, ks, e), 48, _ => fails(every(~is48, ks, e), 49, _ => fails(every(~is49, ks, e), 50, _ => fails(every(~is50, ks, e), 51, _ => fails(every(~is51, ks, e), 52, _ => fails(every(~is52, ks, e), 53, _ => fails(every(~is53, ks, e), 54, _ => fails(every(~is54, ks, e), 55, _ => fails(every(~is55, ks, e), 56, _ => fails(every(~is56, ks, e), 57, _ => fails(every(~is57, ks, e), 58, _ => fails(every(~is58, ks, e), 59, _ => fails(every(~is59, ks, e), 60, _ => fails(every(~is60, ks, e), 61, _ => fails(every(~is61, ks, e), 62, _ => fails(every(~is62, ks, e), 63, _ => fails(every(~is63, ks, e), 64, _ => fails(every(~is64, ks, e), 65, _ => fails(every(~is65, ks, e), 66, _ => fails(every(~is66, ks, e), 67, _ => fails(every(~is67, ks, e), 68, _ => fails(every(~is68, ks, e), 69, _ => fails(every(~is69, ks, e), 70, _ => fails(every(~is70, ks, e), 71, _ => fails(every(~is71, ks, e), 72, _ => 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def check.ops(+ks: Us(), +cs: Us(), +e: E) -> U32:
  fails(every(~is0, ks, e), 1, _ => fails(every(~is1, ks, e), 2, _ => fails(every(~is2, ks, e), 3, _ => fails(every(~is3, ks, e), 4, _ => fails(every(~is4, ks, e), 5, _ => fails(every(~is5, ks, e), 6, _ => fails(every(~is6, ks, e), 7, _ => fails(every(~is7, ks, e), 8, _ => fails(every(~is8, ks, e), 9, _ => fails(every(~is9, ks, e), 10, _ => fails(every(~is10, ks, e), 11, _ => fails(every(~is11, ks, e), 12, _ => fails(every(~is12, ks, e), 13, _ => fails(every(~is13, ks, e), 14, _ => fails(every(~is14, ks, e), 15, _ => fails(every(~is15, ks, e), 16, _ => fails(every(~is16, ks, e), 17, _ => fails(every(~is17, ks, e), 18, _ => fails(every(~is18, ks, e), 19, _ => fails(every(~is19, ks, e), 20, _ => fails(every(~is20, ks, e), 21, _ => fails(every(~is21, ks, e), 22, _ => fails(every(~is22, ks, e), 23, _ => fails(every(~is23, ks, e), 24, _ => fails(every2(~is25, cs, cs, e), 26, _ => fails(every2(~is26, cs, cs, e), 27, _ => fails(every(~is27, ks, e), 28, _ => fails(every(~is28, ks, e), 29, _ => fails(every(~is29, ks, e), 30, _ => fails(every(~is30, ks, e), 31, _ => fails(every(~is31, ks, e), 32, _ => fails(every(~is32, ks, e), 33, _ => fails(every(~is33, ks, e), 34, _ => fails(every(~is34, ks, e), 35, _ => fails(every(~is35, ks, e), 36, _ => fails(every(~is36, ks, e), 37, _ => fails(every(~is37, ks, e), 38, _ => fails(every(~is38, ks, e), 39, _ => fails(every(~is39, ks, e), 40, _ => fails(every(~is40, ks, e), 41, _ => fails(every(~is41, ks, e), 42, _ => fails(every(~is42, ks, e), 43, _ => fails(every(~is43, ks, e), 44, _ => fails(every(~is44, ks, e), 45, _ => fails(every(~is45, ks, e), 46, _ => fails(every(~is46, ks, e), 47, _ => fails(every(~is47, ks, e), 48, _ => fails(every(~is48, ks, e), 49, _ => fails(every(~is49, ks, e), 50, _ => fails(every(~is50, ks, e), 51, _ => fails(every(~is52, ks, e), 53, _ => fails(every(~is54, ks, e), 55, _ => fails(every(~is55, ks, e), 56, _ => fails(every(~is59, ks, e), 60, _ => fails(every(~is61, ks, e), 62, _ => fails(every(~is62, ks, e), 63, _ => fails(every(~is65, ks, e), 66, _ => fails(every(~is66, ks, e), 67, _ => fails(every(~is67, ks, e), 68, _ => fails(every(~is68, ks, e), 69, _ => fails(every(~is69, ks, e), 70, _ => fails(every(~is70, ks, e), 71, _ => 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

# op: 1 close, 2 the end by its runner, 3 no room for a new call, 4 clean, 5 an offer under the call
def tagged(n: Nat, op: U32) -> U32:
  match n:
    case 0n: 0
    case 1n+m: U32.add(U32.mul(1000, op), U32.from_nat(1n+m))

def Heard.talk(h: Ro.Heard) -> Ro.Talk:
  match h:
    case Ro.Heard{t, _}: t

def heard_of(h: Maybe<&2, Ro.Heard>) -> Maybe<&2, Ro.Talk>:
  Maybe.map(&2, Ro.Heard, Ro.Talk, x => Heard.talk(x), h)

def Talk.closed(t: Ro.Talk, k: U32) -> Maybe<&2, Ro.Talk>:
  heard_of(Ro.Talk.local(t, k))

def Talk.done(t: Ro.Talk, k: U32) -> Maybe<&2, Ro.Talk>:
  heard_of(Ro.Talk.cancel(t, k))

def Talk.forked(t: Ro.Talk, k: U32, p: Maybe<&2, U32>, o: Pa.Offer) -> Maybe<&2, Ro.Talk>:
  match t:
    case Ro.Talk{got, sent, lent, wait, open, work, rest, asked}: Some{Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, k, Ro.Open{p, o}), work, rest, asked}}

# the side w changes its talk by f, or the outside by g
def E.with(l: L.Link, e: E, w: L.Who, f: Ro.Talk -> Maybe<&2, Ro.Talk>, g: Ro.Talk -> Maybe<&2, Ro.Talk>) -> Maybe<&2, E>:
  match e w:
    case E{_, d, h, a, b, t} L.Who.one{}: Maybe.map(&2, Ro.Talk, E, u => E{l, d, h, u, b, t}, f(a))
    case E{_, d, h, a, b, t} L.Who.two{}: Maybe.map(&2, Ro.Talk, E, u => E{l, d, h, a, u, t}, f(b))
    case E{_, d, h, a, b, t} L.Who.out{}: Maybe.map(&2, Ro.Talk, E, u => E{l, d, h, a, b, u}, g(t))

def op.check(e: Maybe<&2, E>, op: U32, +ks: Us(), +cs: Us()) -> U32:
  match e:
    case None{}: tagged(900n, op)
    case Some{e}: tagged(U32.to_nat(check.ops(ks, cs, e)), op)

def op.when(ok: Bool, x: Unit -> U32) -> U32:
  match ok:
    case True{}: x(Unit{})
    case False{}: 0

def or(a: Nat, more: Unit -> U32) -> U32:
  match a:
    case 0n: more(Unit{})
    case 1n+n: U32.from_nat(1n+n)

def runner(r: L.Runs) -> L.Who:
  match r:
    case L.Runs.none{}: L.Who.out{}
    case L.Runs.new{w}: w
    case L.Runs.at{w}: w
    case L.Runs.stop{w}: w

def an_offer(ks: Us(), +d: I.Items(), +t: L.Dict(U32)) -> Maybe<&2, U32>:
  match ks:
    case Nil{}: None{}
    case Con{+k, rest}: Bool.pick(Maybe<&2, U32>, Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.by(U32, B.Item, Tr.Tree.get(~U32, t, k), n => I.item(d, n)))), Some{k}, an_offer(rest, d, t))

def fork.at(at: Maybe<&2, U32>, +l: L.Link, +e: E, +c: U32, +w: L.Who, +pl: List<&2, L.Who>, +ks: Us(), +cs: Us(), +d: I.Items()) -> U32:
  match at:
    case None{}: 0
    case Some{+at}:
      +m = L.Link.fork(L.Link.with_places(l, pl), w, Some{c}, 77777, at)
      +new = once(List.append(&2, U32, keys(~L.Call, L.Link.calls(m)), Con{77777, ks}), Tr.Tree.none{})
      op.check(E.with(m, e, w, t => Talk.forked(t, 77777, Some{c}, Maybe.default(&2, Pa.Offer, Ro.Item.offer(I.item(d, L.Link.node(l, w, at))), Pa.Offer{Nt.Fn.rt{0n}, Fl.Val.nil{}, Nil{}})), t => None{}), 5, new, new)

def op.fork(+l: L.Link, +e: E, +c: U32, +w: L.Who, +pl: List<&2, L.Who>, +ks: Us(), +cs: Us(), +d: I.Items()) -> U32:
  +t = L.Side.keys(L.Link.side(l, w))
  fork.at(an_offer(keys(~U32, t), d, t), l, e, c, w, pl, ks, cs, d)

def E.at(l: L.Link, e: E) -> E:
  match e:
    case E{_, d, h, a, b, t}: E{l, d, h, a, b, t}

def op.one.of(+x: L.Call, +l: L.Link, +e: E, +c: U32, +ks: Us(), +cs: Us(), +d: I.Items()) -> U32:
  +r = L.Call.runs(x)
  +with = I.is_with(r, runner(r))
  +role = Bool.not(I.is_out(runner(r)))
  or(U32.to_nat(op.when(L.Call.is_open(x), _ => op.check(E.with(L.Link.close(l, c), e, L.Call.from(x), t => Talk.closed(t, L.Call.t(x)), t => Talk.done(t, L.Call.t(x))), 1, ks, cs))), _ =>
  or(U32.to_nat(op.when(with, _ => op.check(E.with(L.Link.ended(l, c, L.Answer.local{}), e, runner(r), t => Talk.done(t, c), t => Talk.closed(t, c)), 2, ks, cs))), _ =>
  or(U32.to_nat(op.when(Bool.not(L.Runs.is_none(r)) && Bool.not(with), _ => op.check(Some{E.at(L.Link.no(L.Link.free(l, c), c), e)}, 3, ks, cs))), _ =>
  or(U32.to_nat(op.when(with && role, _ => op.fork(l, e, c, runner(r), [L.Who.out{}], ks, cs, d))), _ =>
  or(U32.to_nat(op.when(with && role, _ => op.fork(l, e, c, runner(r), [L.Who.other(runner(r))], ks, cs, d))), _ =>
    op.when(with && role, _ => op.fork(l, e, c, runner(r), Nil{}, ks, cs, d)))))))

def op.all(todo: Us(), +l: L.Link, +e: E, +ks: Us(), +cs: Us(), +d: I.Items()) -> U32:
  match todo:
    case Nil{}: op.check(Some{E.at(L.Link.clean(l), e)}, 4, ks, cs)
    case Con{+c, rest}: or(U32.to_nat(op.one.of(L.Link.call(l, c), l, e, c, ks, cs, d)), _ => op.all(rest, l, e, ks, cs, d))

def Toy.talk(x: J.Toy) -> Ro.Talk:
  match x:
    case J.Toy{_, _, _, _, _, _, t, _, _}: t

# the talk after the row of the step that runs
def heard(runs: Bool, row: J.Bs(), main: Bool, t: Ro.Talk) -> Maybe<&2, Ro.Talk>:
  match runs:
    case False{}: Some{t}
    case True{}: Maybe.map(&2, Ro.Heard, Ro.Talk, h => Heard.talk(h), Maybe.bind(&2, J.Row(), Ro.Heard, Rd.Says.all(row), ss => Ro.Says.hear(ss, main, J.ns(), t)))

def checked.of(a: Maybe<&2, Ro.Talk>, b: Maybe<&2, Ro.Talk>, +l: L.Link, +h: Ne.Heap<J.Bs()>, +x: J.Two(), +t: Ro.Talk) -> U32:
  match a b:
    case Some{+a} Some{+b}:
      +ns = keys(~L.Shape, L.Link.shapes(l))
      +cs = keys(~L.Call, L.Link.calls(l))
      +ks = once(List.append(&2, U32, ns, List.append(&2, U32, cs, List.append(&2, U32, Heap.keys(h), List.append(&2, U32, Side.all(L.Link.side(l, L.Who.one{})), List.append(&2, U32, Side.all(L.Link.side(l, L.Who.two{})),
        List.append(&2, U32, Side.all(L.Link.side(l, L.Who.out{})), List.append(&2, U32, Talk.all(a), List.append(&2, U32, Talk.all(b), Talk.all(t))))))))), Tr.Tree.none{})
      +d = items.go(ns, x, Tr.Tree.none{})
      +all = once(List.append(&2, U32, cs, ks), Tr.Tree.none{})
      op.all(cs, l, E{l, d, h, a, b, t}, Con{0, all}, all, d)
    case _ _: 99

def checked(+x: J.Two(), +t: Ro.Talk) -> U32:
  match x:
    case Ne.Both{a, b, +l, +h, xa, xb, _}:
      checked.of(heard(L.Side.runs(L.Link.side(l, L.Who.one{})), J.Trace.held(xa), L.Link.main(l), Toy.talk(a)), heard(L.Side.runs(L.Link.side(l, L.Who.two{})), J.Trace.held(xb), False{}, Toy.talk(b)), l, h, x, t)

def go.if(bad: Nat, +x: J.Two(), +t: Ro.Talk, +steps: U32, more: Unit -> J.End) -> J.End:
  match bad:
    case 0n: more(Unit{})
    case 1n+n: J.End{U32.from_nat(101n+n), x, steps, t}

def go(fuel: Nat, +main: Bool, +s: U32, +steps: U32, +left: U32, +x: J.Two(), +t: Ro.Talk) -> J.End:
  match fuel:
    case 0n: J.End{Bool.pick(U32, main || L.Us.are(J.names(~Pa.Offer, J.Talk.work(t))), 20, 0), x, steps, t}
    case 1n+m:
      +line = J.Outer.row(main, U32.is_le(left, steps), J.mix(s, steps), t)
      go.if(U32.to_nat(checked(x, t)), x, t, steps, _ => Bool.pick(Unit -> J.End, U32.is_lt(U32.add(left, 40), steps) && Bool.not(main) && Bool.not(L.Us.are(J.names(~Pa.Offer, J.Talk.work(t)))),
        _ => J.End{0, x, steps, t},
        _ => J.lined(Ro.Talk.ready(J.Line.talk(line)), J.Line.row(line), main, x, t, steps, y => u => go(m, main, s, U32.inc(steps), left, y, u)))(Unit{}))

def run(+main: Bool, +s: U32) -> J.Bs():
  J.report(go(600n, main, J.mix(s, 91), 0, U32.add(5, J.rnd(s, 92, 60)), J.start(main, s), Ro.Talk.new(main, J.responses())))

def main(+i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case Con{m, Con{a, Con{b, Con{c, _}}}}: run(U32.is_eq(Sd.Byte.to_u32(m), 0), J.mix(B.Bytes.word(a, b, c, m), 99))
    case _: Nil{}
