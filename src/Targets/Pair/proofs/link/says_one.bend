# Each command of the outside
# ===========================
#
# LAW one: when the talk hears a command, and what it claims holds, the link after the command is right for the talk after it.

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

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What the blocks leave alone
# ---------------------------

type Core is Data:
  Core{main: Bool, names: L.Supply}

def core(l: L.Link) -> Core:
  match l:
    case L.Link{main, _, _, names, _, _, _, _, _, _, _, _, _, _}:
      Core{main, names}

def of.hush(h: Rn.Hush) -> Core:
  match h:
    case Rn.Hush{main, _, _, names, _, _, _, _, _, _, _}:
      Core{main, names}

def core.is(l: L.Link) -> {of.hush(Rn.hush(l)) == core(l) : Core}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def core.hush(+l: L.Link, +m: L.Link, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> {core(m) == core(l) : Core}:
  %core.is(m) : {_ == core(l) : Core}
  %core.is(l) : {of.hush(Rn.hush(m)) == _ : Core}
  Equal.cong(Rn.Hush, Core, z => of.hush(z), Rn.hush(m), Rn.hush(l), e)

def core.set(l: L.Link, -s: L.Side) -> {core(L.Link.set(l, L.Who.out{}, s)) == core(l) : Core}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def core.shapes(l: L.Link, -t: L.Dict(L.Shape)) -> {core(L.Link.with_shapes(l, t)) == core(l) : Core}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def core.use.of(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {core(L.Link.use.of(m, l, n)) == core(l) : Core}:
  match m l:
    case Some{+y} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def core.uses(ns: L.Us(), +l: L.Link) -> {core(L.Link.use_all(ns, l)) == core(l) : Core}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +r}:
      +m = {L.Link.use(l, n) : L.Link}
      Equal.trans(Core, core(L.Link.use_all(r, m)), core(m), core(l), core.uses(r, m), core.use.of(I.shape(l, n), l, n))

def core.lose(m: Maybe<&2, U32>, +l: L.Link) -> {core(L.Link.lose_maybe(l, m)) == core(l) : Core}:
  match m:
    case Some{+n}:
      core.hush(l, L.Link.lose(l, n), Lo2.lose.hush(l, n))
    case None{}:
      {==}

def core.block(+l: L.Link, s: Ro.Slice<L.Body>) -> {core(L.Link.block(l, L.Who.out{}, s)) == core(l) : Core}:
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +w = {L.Who.out{} : L.Who}
      +sd = {L.Link.side(l, w) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(sd)) : L.Us()}
      +l1 = {L.Link.with_shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n})) : L.Link}
      +l2 = {L.Link.set(l1, w, L.Side.key(sd, k, n)) : L.Link}
      +l3 = {L.Link.use_all(ns, l2) : L.Link}
      +l4 = {L.Link.use(l3, n) : L.Link}
      Equal.trans(Core, core(L.Link.lose_maybe(l4, Tr.Tree.get(~U32, L.Side.keys(sd), k))), core(l4), core(l), core.lose(Tr.Tree.get(~U32, L.Side.keys(sd), k), l4),
        Equal.trans(Core, core(l4), core(l3), core(l), core.use.of(I.shape(l3, n), l3, n), Equal.trans(Core, core(l3), core(l2), core(l), core.uses(ns, l2), Equal.trans(Core, core(l2), core(l1), core(l), core.set(l1, L.Side.key(sd, k, n)), core.shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}))))))

def core.blocks(ss: Bl.Slices(), +l: L.Link) -> {core(L.Link.blocks(ss, L.Who.out{}, l)) == core(l) : Core}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +r}:
      +m = {L.Link.block(l, L.Who.out{}, s) : L.Link}
      Equal.trans(Core, core(L.Link.blocks(r, L.Who.out{}, m)), core(m), core(l), core.blocks(r, m), core.block(l, s))

def Core.main(c: Core) -> Bool:
  match c:
    case Core{x, _}:
      x

def Core.full(c: Core) -> Bool:
  match c:
    case Core{_, s}:
      L.Supply.is_full(s)

def main.is(l: L.Link) -> {Core.main(core(l)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def full.is(l: L.Link) -> {Core.full(core(l)) == L.Link.is_full(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def main.same(+l: L.Link, +m: L.Link, e: {core(m) == core(l) : Core}) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %main.is(m) : {_ == L.Link.main(l) : Bool}
  %main.is(l) : {Core.main(core(m)) == _ : Bool}
  Equal.cong(Core, Bool, z => Core.main(z), core(m), core(l), e)

def full.same(+l: L.Link, +m: L.Link, e: {core(m) == core(l) : Core}) -> {L.Link.is_full(m) == L.Link.is_full(l) : Bool}:
  %full.is(m) : {_ == L.Link.is_full(l) : Bool}
  %full.is(l) : {Core.full(core(m)) == _ : Bool}
  Equal.cong(Core, Bool, z => Core.full(z), core(m), core(l), e)

# After a command
# ---------------

def Said() -> Data:
  Ne.Says<T.Bytes()>

# x: the command with the names of its bodies, and the heap after it. u: the talk after it
def StepTo(+y: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +l: L.Link, x: Said()) -> Type:
  match x:
    case Ne.Says{Ne.Heap{+names, +b}, Con{+s, Nil{}}}:
      Sp.To(y, a, u, L.Link.say(s, l), names, b)
    case Ne.Says{_, Nil{}}:
      Empty
    case Ne.Says{_, Con{_, Con{_, _}}}:
      Empty

# when the talk hears it
def HeardTo(+y: R.Fix, +a: Ro.Talk, +l: L.Link, +x: Said(), m: Maybe<&2, Ro.Heard>) -> Type:
  match m:
    case Some{Ro.Heard{+u, +cs}}:
      Ro.Claims.hold(R.Fix.r(y), cs) -> StepTo(y, a, u, l, x)
    case None{}:
      Unit

def named(s: Ro.Say<T.Bytes()>, +names: L.Supply, +b: L.Dict(T.Bytes())) -> Said():
  Sl.named(s, Ne.Heap{names, b})

def first.claim(+r: Ro.Run, +c: Ro.Claim, h: Ro.Claims.hold(r, [c])) -> Ro.Claim.holds(r, c):
  match h:
    case Tuple{x, _}:
      x

# The word of the user
# --------------------

def begin(main: Bool, t: Ro.Talk, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +bs: T.Bytes(), +no: Su.Fa(L.Supply.is_full(names)), +hm: {main == L.Link.main(l) : Bool}, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, named(Ro.Say.begin{bs}, names, b), Ro.Say.hear(Ro.Say.begin{bs}, main, ns, t)):
  match main t:
    case True{} Ro.Talk{+got, +sent, +lent, Ro.Wait.begin{}, +open, +work, +rest, +asked}:
      k => Mn.begin(r, True{}, Ro.Talk{got, sent, lent, Ro.Wait.begin{}, open, work, rest, asked}, l, d, g, h, o, ns, names, b, a, bs, no, {==}, Equal.sym(Bool, True{}, L.Link.main(l), hm), {==}, first.claim(r, Ro.Claim.input{bs}, k), y)
    case True{} Ro.Talk{+got, +sent, +lent, Ro.Wait.none{}, +open, +work, +rest, +asked}:
      Unit{}
    case True{} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, +rest, +asked}:
      Unit{}
    case True{} Ro.Talk{+got, +sent, +lent, Ro.Wait.any{_}, +open, +work, +rest, +asked}:
      Unit{}
    case False{} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Unit{}

def response(main: Bool, t: Ro.Talk, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +bs: T.Bytes(), +no: Su.Fa(L.Supply.is_full(names)), +hm: {main == L.Link.main(l) : Bool}, +hk: Mn.Asks(l, a), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, named(Ro.Say.response{bs}, names, b), Ro.Say.hear(Ro.Say.response{bs}, main, ns, t)):
  match main t:
    case True{} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Con{+x0, +rs}, +asked}:
      k => Mn.response(r, True{}, Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, Con{x0, rs}, asked}, l, d, g, h, o, ns, names, b, a, bs, x0, rs, no, {==}, Equal.sym(Bool, True{}, L.Link.main(l), hm), {==}, {==}, first.claim(r, Ro.Claim.same{bs, x0}, k), hk, y)
    case True{} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked}:
      Unit{}
    case True{} Ro.Talk{+got, +sent, +lent, Ro.Wait.none{}, +open, +work, +rest, +asked}:
      Unit{}
    case True{} Ro.Talk{+got, +sent, +lent, Ro.Wait.begin{}, +open, +work, +rest, +asked}:
      Unit{}
    case True{} Ro.Talk{+got, +sent, +lent, Ro.Wait.any{_}, +open, +work, +rest, +asked}:
      Unit{}
    case False{} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Unit{}

# Cells, and the end of a call
# ----------------------------

def evict(t: Ro.Talk, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +ks: L.Us(), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, named(Ro.Say.evict{ks}, names, b), Ro.Say.hear(Ro.Say.evict{ks}, main, ns, t)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      _ => Sv0.evict(ks, r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b, a, y)

def welcome(t: Ro.Talk, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +x: Bool, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, named(Ro.Say.welcome{x}, names, b), Ro.Say.hear(Ro.Say.welcome{x}, main, ns, t)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      _ => Bs.to.self(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, y)

def local.if(m: Maybe<&2, Ro.Open>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32,
  e: {Ro.Table.get(~Ro.Open, open, c) == m : Maybe<&2, Ro.Open>}, y: Sp.Here(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a)) ->
  HeardTo(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, l, named(Ro.Say.local{c}, names, b), Maybe.map(&2, Ro.Open, Ro.Heard, _ => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, c), work, rest, asked}, Nil{}}, m)):
  match m:
    case Some{+x}:
      _ => So0.local(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b, a, c, x, e, y)
    case None{}:
      Unit{}

def local(t: Ro.Talk, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, named(Ro.Say.local{c}, names, b), Ro.Say.hear(Ro.Say.local{c}, main, ns, t)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      local.if(Ro.Table.get(~Ro.Open, open, c), got, sent, lent, wait, open, work, rest, asked, main, r, l, d, g, h, o, ns, names, b, a, c, {==}, y)

def cancel.if(z: Bool, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +main: Bool, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32,
  e: {Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, work, c)) == z : Bool}, y: Sp.Here(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a)) ->
  HeardTo(As.at(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, l, named(Ro.Say.cancel{c}, names, b), Bool.pick(Maybe<&2, Ro.Heard>, z, Some{Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, c), Ro.Table.del(~Pa.Offer, work, c), rest, asked}, Nil{}}}, None{})):
  match z:
    case True{}:
      _ => Sx.cancel(r, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, l, d, g, h, o, ns, names, b, a, c, e, y)
    case False{}:
      Unit{}

def cancel(main: Bool, t: Ro.Talk, +r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, named(Ro.Say.cancel{c}, names, b), Ro.Say.hear(Ro.Say.cancel{c}, main, ns, t)):
  match main t:
    case False{} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      cancel.if(Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, work, c)), got, sent, lent, wait, open, work, rest, asked, False{}, r, l, d, g, h, o, ns, names, b, a, c, {==}, y)
    case True{} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Unit{}
