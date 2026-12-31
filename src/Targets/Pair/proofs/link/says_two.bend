# The commands with blocks
# ========================
#
# LAW one: any command. A new call and a value come with their blocks: first the link takes the blocks, then the command.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./supply.bend as Su
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./line.bend as Ln
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./aside.bend as As
import ./room.bend as Rm
import ./rekey.bend as Rk
import ./says_law.bend as Sl
import ./step.bend as Sp
import ../../../../Shared/proofs/tree.bend as Tp
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./unkey.bend as Uk
import ./says_block.bend as Sb
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./direct.bend as Dc
import ./sees.bend as Se
import ./sees_value.bend as Sv
import ./talk_value.bend as Tv
import ./talk_over.bend as To
import ./talk_rows.bend as Rt
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as Es
import ./ended.bend as Ed
import ./evict.bend as Ec
import ./says_evict.bend as Sv0
import ./call_over.bend as Co
import ./rest_use.bend as Us
import ./call_token.bend as Ct
import ./opens.bend as Os
import ./says_over.bend as So0
import ./firm.bend as Fm
import ./serve.bend as Se0
import ./new_call.bend as Nc
import ./says_submit.bend as Sm
import ./says_call.bend as Sc
import ./word.bend as Wo
import ../../../../Shared/proofs/lin.bend as Li
import ./says_word.bend as Wd
import ./says_main.bend as Mn
import ./lose.bend as Lo2
import ../../nest.bend as Ne
import ./says_blocks.bend as Bs
import ./says_cancel.bend as Sx
import ./says_one.bend as On

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Row() -> Data:
  List<&2, Ro.Slice<T.Bytes()>>

def named(ss: Row(), +names: L.Supply, +b: L.Dict(T.Bytes())) -> Ne.Slices<T.Bytes()>:
  Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{Ne.Heap{names, b}, Nil{}})

def submitted(x: Ne.Slices<T.Bytes()>, +c: U32, +root: U32) -> On.Said():
  Ne.Says.by(T.Bytes(), x, Nil{}, xs => Ro.Say.submit{c, Ro.Handle{root, xs}})

def valued(x: Ne.Slices<T.Bytes()>, +c: U32, +root: U32) -> On.Said():
  Ne.Says.by(T.Bytes(), x, Nil{}, xs => Ro.Say.value{c, Ro.Handle{root, xs}})

# A new call
# ----------

def submit.end(x: Ne.Slices<T.Bytes()>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +g2: Ro.Blocks(), +of: Pa.Offer, +no: Su.Fa(L.Link.is_full(l)), +hm: So(Bool.not(L.Link.main(l))),
  +ew: {Ro.Table.get(~Pa.Offer, work, c) == None{} : Maybe<&2, Pa.Offer>}, +eo: {Ro.Item.offer(Ro.Table.get(~Bo.Item, g2, root)) == Some{of} : Maybe<&2, Pa.Offer>}, k: Ro.Claim.holds(r, Ro.Claim.real{of}), z: Bs.Res(As.at(r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, Ro.Talk{g2, sent, lent, wait, open, work, rest, asked}, l, x)) ->
  On.StepTo(As.at(r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, Ro.Talk{g2, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, c, of), rest, asked}, l, submitted(x, c, root)):
  match x:
    case Ne.Slices{Ne.Heap{+n1, +b1}, +xs}:
      +m = {L.Link.blocks(xs, L.Who.out{}, l) : L.Link}
      +t2 = {Ro.Talk{g2, sent, lent, wait, open, work, rest, asked} : Ro.Talk}
      +e = {On.core.blocks(xs, l) : {On.core(m) == On.core(l) : On.Core}}
      Bs.to.then(As.at(r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, t2, m, n1, b1, Ro.Talk{g2, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, c, of), rest, asked}, L.Link.submit(m, c, root), n1, b1, z,
        +d1 => +h1 => +o1 => y => Sc.submit(r, False{}, t2, m, d1, g, h1, o1, ns, n1, b1, a, c, root, of, (%Equal.sym(Bool, L.Link.main(m), L.Link.main(l), On.main.same(l, m, e)) : So(Bool.not(_)); hm), (%Equal.sym(Bool, L.Link.is_full(m), L.Link.is_full(l), On.full.same(l, m, e)) : Su.Fa(_); no), ew, eo, k, y))

def submit.offer(z: Maybe<&2, Pa.Offer>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +ss: Row(), +g2: Ro.Blocks(), +no: Su.Fa(L.Link.is_full(l)), +hm: So(Bool.not(L.Link.main(l))), room: Sl.Bodies(ss, names),
  +er: {Ro.Slices.read(ss, ns, Some{got}) == Some{g2} : Maybe<&2, Ro.Blocks()>}, +ew: {Ro.Table.get(~Pa.Offer, work, c) == None{} : Maybe<&2, Pa.Offer>}, +ez: {Ro.Item.offer(Ro.Table.get(~Bo.Item, g2, root)) == z : Maybe<&2, Pa.Offer>}, y: Sp.Here(As.at(r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a)) ->
  On.HeardTo(As.at(r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, l, submitted(named(ss, names, b), c, root), Maybe.map(&2, Pa.Offer, Ro.Heard, (+q) => Ro.Heard{Ro.Talk{g2, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, c, q), rest, asked}, [Ro.Claim.real{q}]}, z)):
  match z:
    case Some{+of}:
      k => submit.end(named(ss, names, b), got, sent, lent, wait, open, work, rest, asked, r, l, d, g, h, o, ns, names, b, a, c, root, g2, of, no, hm, ew, ez, On.first.claim(r, Ro.Claim.real{of}, k),
        Bs.slices(ss, Nil{}, l, g2, r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b, a, {==}, room, er, y))
    case None{}:
      Unit{}

def submit.work(w: Maybe<&2, Pa.Offer>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +ss: Row(), +g2: Ro.Blocks(), +no: Su.Fa(L.Link.is_full(l)), +hm: So(Bool.not(L.Link.main(l))), room: Sl.Bodies(ss, names),
  +er: {Ro.Slices.read(ss, ns, Some{got}) == Some{g2} : Maybe<&2, Ro.Blocks()>}, +ew: {Ro.Table.get(~Pa.Offer, work, c) == w : Maybe<&2, Pa.Offer>}, y: Sp.Here(As.at(r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a)) ->
  On.HeardTo(As.at(r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, l, submitted(named(ss, names, b), c, root), Maybe.map(&2, Pa.Offer, Ro.Heard, (+q) => Ro.Heard{Ro.Talk{g2, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, c, q), rest, asked}, [Ro.Claim.real{q}]}, Ro.Work.new(w, Ro.Table.get(~Bo.Item, g2, root)))):
  match w:
    case None{}:
      submit.offer(Ro.Item.offer(Ro.Table.get(~Bo.Item, g2, root)), got, sent, lent, wait, open, work, rest, asked, r, l, d, g, h, o, ns, names, b, a, c, root, ss, g2, no, hm, room, er, ew, {==}, y)
    case Some{_}:
      Unit{}

def submit.read(m: Maybe<&2, Ro.Blocks()>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +ss: Row(), +no: Su.Fa(L.Link.is_full(l)), +hm: So(Bool.not(L.Link.main(l))), room: Sl.Bodies(ss, names),
  +er: {Ro.Slices.read(ss, ns, Some{got}) == m : Maybe<&2, Ro.Blocks()>}, y: Sp.Here(As.at(r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a)) ->
  On.HeardTo(As.at(r, False{}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, l, submitted(named(ss, names, b), c, root), Ro.Talk.submit(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, c, Maybe.map(&2, Ro.Blocks(), Ro.Landed, now => Ro.Landed.of(now, root), m))):
  match m:
    case Some{+g2}:
      submit.work(Ro.Table.get(~Pa.Offer, work, c), got, sent, lent, wait, open, work, rest, asked, r, l, d, g, h, o, ns, names, b, a, c, root, ss, g2, no, hm, room, er, {==}, y)
    case None{}:
      Unit{}

def submit(main: Bool, t: Ro.Talk, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +ss: Row(), room: K.P2(Sl.Bodies(ss, names), Su.Fa(L.Link.is_full(l))), +hm: {main == L.Link.main(l) : Bool}, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  On.HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, On.named(Ro.Say.submit{c, Ro.Handle{root, ss}}, names, b), Ro.Say.hear(Ro.Say.submit{c, Ro.Handle{root, ss}}, main, ns, t)):
  match main t room:
    case False{} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{q, +no}:
      submit.read(Ro.Slices.read(ss, ns, Some{got}), got, sent, lent, wait, open, work, rest, asked, r, l, d, g, h, o, ns, names, b, a, c, root, ss, no, (%hm : So(Bool.not(_)); {==}), q, {==}, y)
    case True{} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{_, _}:
      Unit{}

# A value
# -------

def Rooted(+l: L.Link, +d: I.Items(), +root: U32, +v: Fl.Val) -> Data:
  Rm.Kid(l, d, Bl.cell(L.Side.keys(L.Link.side(l, L.Who.out{})), root), v)

def rooted(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +root: U32, +v: Fl.Val, e: {Ro.Item.value(Ro.Table.get(~Bo.Item, Ro.Talk.got(t), root)) == Some{v} : Maybe<&2, Fl.Val>}, st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b))) -> Rooted(l, d, root, v):
  match st:
    case Tuple{+f, Tuple{_, Tuple{_, Tuple{ht, _}}}}:
      Rm.kid(l, d, g, Sp.none(), Sp.spots(l, d, g, h, f), t, ht, root, v, e)

def flip(a: Bool, b: Bool, h: So(a && b)) -> K.P2(So(b), So(a)):
  match a b:
    case True{} True{}:
      Tuple{{==}, {==}}
    case True{} False{}:
      Tuple{h, {==}}
    case False{} _:
      K.ff(K.P2(So(b), So(False{})), h)

def value.at(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +p: Maybe<&2, U32>, +of: Pa.Offer, +v: Fl.Val, k: Ro.Claim.holds(r, Ro.Claim.gives{of, v}),
  +e: {Ro.Table.get(~Ro.Open, W.open(t), c) == Some{Ro.Open{p, of}} : Maybe<&2, Ro.Open>}, z: Rooted(l, d, root, v), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.ended(t, c, Ro.Talk.got(t)), L.Link.ended(l, c, L.Answer.value{L.Link.node(l, L.Who.out{}, root)}), names, b):
  match z:
    case Tuple{+ev, +ga}:
      So0.value(r, main, t, l, d, g, h, o, ns, names, b, a, c, Ro.Open{p, of}, L.Link.node(l, L.Who.out{}, root), v, flip(I.l.node(l, L.Link.node(l, L.Who.out{}, root)), I.d.value(d, L.Link.node(l, L.Who.out{}, root)), ga), ev, k, e, y)

def value.here(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +p: Maybe<&2, U32>, +of: Pa.Offer, +v: Fl.Val, k: Ro.Claim.holds(r, Ro.Claim.gives{of, v}),
  +e: {Ro.Table.get(~Ro.Open, W.open(t), c) == Some{Ro.Open{p, of}} : Maybe<&2, Ro.Open>}, +ev: {Ro.Item.value(Ro.Table.get(~Bo.Item, Ro.Talk.got(t), root)) == Some{v} : Maybe<&2, Fl.Val>}, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.ended(t, c, Ro.Talk.got(t)), L.Link.ended(l, c, L.Answer.value{L.Link.node(l, L.Who.out{}, root)}), names, b):
  match y:
    case Tuple{tk, Tuple{+st, wd}}:
      value.at(r, main, t, l, d, g, h, o, ns, names, b, a, c, root, p, of, v, k, e, rooted(r, main, t, l, d, g, h, o, ns, names, b, root, v, ev, st), Tuple{tk, Tuple{st, wd}})

def value.end(x: Ne.Slices<T.Bytes()>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +g2: Ro.Blocks(), +p: Maybe<&2, U32>, +of: Pa.Offer, +v: Fl.Val,
  +e: {Ro.Table.get(~Ro.Open, open, c) == Some{Ro.Open{p, of}} : Maybe<&2, Ro.Open>}, +ev: {Ro.Item.value(Ro.Table.get(~Bo.Item, g2, root)) == Some{v} : Maybe<&2, Fl.Val>}, k: Ro.Claim.holds(r, Ro.Claim.gives{of, v}), z: Bs.Res(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, Ro.Talk{g2, sent, lent, wait, open, work, rest, asked}, l, x)) ->
  On.StepTo(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, Ro.Talk{g2, sent, lent, wait, Ro.Table.del(~Ro.Open, open, c), work, rest, asked}, l, valued(x, c, root)):
  match x:
    case Ne.Slices{Ne.Heap{+n1, +b1}, +xs}:
      +m = {L.Link.blocks(xs, L.Who.out{}, l) : L.Link}
      +t2 = {Ro.Talk{g2, sent, lent, wait, open, work, rest, asked} : Ro.Talk}
      Bs.to.then(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, t2, m, n1, b1, Ro.Talk{g2, sent, lent, wait, Ro.Table.del(~Ro.Open, open, c), work, rest, asked}, L.Link.ended(m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}), n1, b1, z,
        +d1 => +h1 => +o1 => y => value.here(r, main, t2, m, d1, g, h1, o1, ns, n1, b1, a, c, root, p, of, v, k, e, ev, y))

def Value.goal(+got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +ss: Row(), +g2: Ro.Blocks(), x: Maybe<&2, Ro.Open>, +z: Maybe<&2, Fl.Val>) -> Type:
  On.HeardTo(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, l, valued(named(ss, names, b), c, root), Maybe.bind(&2, Ro.Open, Ro.Heard, x, q => Maybe.map(&2, Fl.Val, Ro.Heard, w => Ro.Heard{Ro.Talk{g2, sent, lent, wait, Ro.Table.del(~Ro.Open, open, c), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(q), w}]}, z)))

def value.val(z: Maybe<&2, Fl.Val>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +ss: Row(), +g2: Ro.Blocks(), +p: Maybe<&2, U32>, +of: Pa.Offer, room: Sl.Bodies(ss, names),
  +er: {Ro.Slices.read(ss, ns, Some{got}) == Some{g2} : Maybe<&2, Ro.Blocks()>}, +e: {Ro.Table.get(~Ro.Open, open, c) == Some{Ro.Open{p, of}} : Maybe<&2, Ro.Open>}, +ez: {Ro.Item.value(Ro.Table.get(~Bo.Item, g2, root)) == z : Maybe<&2, Fl.Val>}, y: Sp.Here(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a)) ->
  Value.goal(got, sent, lent, wait, open, work, rest, asked, main, r, l, d, g, h, o, ns, names, b, a, c, root, ss, g2, Some{Ro.Open{p, of}}, z):
  match z:
    case Some{+v}:
      k => value.end(named(ss, names, b), got, sent, lent, wait, open, work, rest, asked, main, r, l, d, g, h, o, ns, names, b, a, c, root, g2, p, of, v, e, ez, On.first.claim(r, Ro.Claim.gives{of, v}, k),
        Bs.slices(ss, Nil{}, l, g2, r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b, a, {==}, room, er, y))
    case None{}:
      Unit{}

def value.open(x: Maybe<&2, Ro.Open>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +ss: Row(), +g2: Ro.Blocks(), room: Sl.Bodies(ss, names),
  +er: {Ro.Slices.read(ss, ns, Some{got}) == Some{g2} : Maybe<&2, Ro.Blocks()>}, +e: {Ro.Table.get(~Ro.Open, open, c) == x : Maybe<&2, Ro.Open>}, y: Sp.Here(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a)) ->
  Value.goal(got, sent, lent, wait, open, work, rest, asked, main, r, l, d, g, h, o, ns, names, b, a, c, root, ss, g2, x, Ro.Item.value(Ro.Table.get(~Bo.Item, g2, root))):
  match x:
    case Some{Ro.Open{+p, +of}}:
      value.val(Ro.Item.value(Ro.Table.get(~Bo.Item, g2, root)), got, sent, lent, wait, open, work, rest, asked, main, r, l, d, g, h, o, ns, names, b, a, c, root, ss, g2, p, of, room, er, e, {==}, y)
    case None{}:
      Unit{}

def value.read(m: Maybe<&2, Ro.Blocks()>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +ss: Row(), room: Sl.Bodies(ss, names),
  +er: {Ro.Slices.read(ss, ns, Some{got}) == m : Maybe<&2, Ro.Blocks()>}, y: Sp.Here(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a)) ->
  On.HeardTo(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, l, valued(named(ss, names, b), c, root), Ro.Talk.value(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, c, Maybe.map(&2, Ro.Blocks(), Ro.Landed, now => Ro.Landed.of(now, root), m))):
  match m:
    case Some{+g2}:
      value.open(Ro.Table.get(~Ro.Open, open, c), got, sent, lent, wait, open, work, rest, asked, main, r, l, d, g, h, o, ns, names, b, a, c, root, ss, g2, room, er, {==}, y)
    case None{}:
      Unit{}

def value(t: Ro.Talk, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +root: U32, +ss: Row(), room: Sl.Bodies(ss, names), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  On.HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, On.named(Ro.Say.value{c, Ro.Handle{root, ss}}, names, b), Ro.Say.hear(Ro.Say.value{c, Ro.Handle{root, ss}}, main, ns, t)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      value.read(Ro.Slices.read(ss, ns, Some{got}), got, sent, lent, wait, open, work, rest, asked, main, r, l, d, g, h, o, ns, names, b, a, c, root, ss, room, {==}, y)

# Any command
# -----------

# LAW: what the talk hears, the link takes in
def one(s: Ro.Say<T.Bytes()>, +main: Bool, +t: Ro.Talk, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, room: Sl.Room.at(s, names, l), +hm: {main == L.Link.main(l) : Bool}, +hk: Mn.Asks(l, a), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  On.HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, On.named(s, names, b), Ro.Say.hear(s, main, ns, t)):
  match s room:
    case Ro.Say.begin{+bs} +no:
      On.begin(main, t, r, l, d, g, h, o, ns, names, b, a, bs, no, hm, y)
    case Ro.Say.response{+bs} +no:
      On.response(main, t, r, l, d, g, h, o, ns, names, b, a, bs, no, hm, hk, y)
    case Ro.Say.submit{+c, Ro.Handle{+root, +ss}} q:
      submit(main, t, r, l, d, g, h, o, ns, names, b, a, c, root, ss, q, hm, y)
    case Ro.Say.cancel{+c} _:
      On.cancel(main, t, r, l, d, g, h, o, ns, names, b, a, c, y)
    case Ro.Say.local{+c} _:
      On.local(t, main, r, l, d, g, h, o, ns, names, b, a, c, y)
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}} q:
      value(t, main, r, l, d, g, h, o, ns, names, b, a, c, root, ss, q, y)
    case Ro.Say.evict{+ks} _:
      On.evict(t, main, r, l, d, g, h, o, ns, names, b, a, ks, y)
    case Ro.Say.welcome{+x} _:
      On.welcome(t, main, r, l, d, g, h, o, ns, names, b, a, x, y)
