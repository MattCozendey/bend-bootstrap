# The outside sends a call
# ========================
#
# LAW submit: the talk takes the call into its work, and Link.submit gives it to somebody, or back.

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

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The link before somebody gets the call
# --------------------------------------

def counted.near(l: L.Link, -x: L.Call) -> As.Near(l, Nc.counted(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with.open(s: L.Side, +t: U32, +c: U32) -> {Ts.seen(L.Side.with_open(s, Tr.Tree.add(~U32, L.Side.open(s), t, c))) == Sm.Opens(Ts.seen(s), t, c) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with.idle(s: L.Side, -o: L.Dict(U32)) -> {L.Side.is_idle(L.Side.with_open(s, o)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}

def opened(+l: L.Link, +t: U32, +x: L.Call) -> L.Side:
  L.Side.with_open(L.Link.side(Nc.counted(l, x), L.Who.out{}), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nc.counted(l, x), L.Who.out{})), t, Nc.number(l)))

def came.near(+l: L.Link, +t: U32, +x: L.Call) -> As.Near(l, Nc.came(l, L.Who.out{}, t, x)):
  As.then(l, Nc.counted(l, x), Nc.came(l, L.Who.out{}, t, x), counted.near(l, x), As.set.out(Nc.counted(l, x), opened(l, t, x)))

def came.role(+l: L.Link, +t: U32, +x: L.Call, +v: L.Who, hv: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}) -> {Ts.seen(L.Link.side(Nc.came(l, L.Who.out{}, t, x), v)) == Ts.seen(L.Link.side(l, v)) : Ts.Seen}:
  Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(Nc.came(l, L.Who.out{}, t, x), v), L.Link.side(l, v), Equal.trans(L.Side, L.Link.side(Nc.came(l, L.Who.out{}, t, x), v), L.Link.side(Nc.counted(l, x), v), L.Link.side(l, v), Ts.set.other(Nc.counted(l, x), L.Who.out{}, v, opened(l, t, x), hv), Nc.counted.side(l, x, v)))

def came.out(+l: L.Link, +t: U32, +x: L.Call) -> {Ts.seen(L.Link.side(Nc.came(l, L.Who.out{}, t, x), L.Who.out{})) == Sm.Opens(Ts.seen(L.Link.side(l, L.Who.out{})), t, Nc.number(l)) : Ts.Seen}:
  %Equal.sym(L.Side, L.Link.side(Nc.came(l, L.Who.out{}, t, x), L.Who.out{}), opened(l, t, x), Rw.side.set(Nc.counted(l, x), L.Who.out{}, opened(l, t, x))) : {Ts.seen(_) == Sm.Opens(Ts.seen(L.Link.side(l, L.Who.out{})), t, Nc.number(l)) : Ts.Seen}
  %Nc.counted.side(l, x, L.Who.out{}) : {Ts.seen(opened(l, t, x)) == Sm.Opens(Ts.seen(_), t, Nc.number(l)) : Ts.Seen}
  with.open(L.Link.side(Nc.counted(l, x), L.Who.out{}), t, Nc.number(l))

def came.awake(+l: L.Link, +t: U32, +x: L.Call, h: R.Awake(l, L.Who.out{})) -> R.Awake(Nc.came(l, L.Who.out{}, t, x), L.Who.out{}):
  +s = {L.Link.side(Nc.counted(l, x), L.Who.out{}) : L.Side}
  %Equal.sym(L.Side, L.Link.side(Nc.came(l, L.Who.out{}, t, x), L.Who.out{}), opened(l, t, x), Rw.side.set(Nc.counted(l, x), L.Who.out{}, opened(l, t, x))) : {L.Side.is_idle(_) == True{} : Bool}
  %Equal.sym(Bool, L.Side.is_idle(opened(l, t, x)), L.Side.is_idle(s), with.idle(s, Tr.Tree.add(~U32, L.Side.open(s), t, Nc.number(l)))) : {_ == True{} : Bool}
  %Equal.sym(L.Side, s, L.Link.side(l, L.Who.out{}), Nc.counted.side(l, x, L.Who.out{})) : {L.Side.is_idle(_) == True{} : Bool}
  h

def came.shapes(+l: L.Link, +t: U32, +x: L.Call) -> {L.Link.shapes(Nc.came(l, L.Who.out{}, t, x)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  Equal.trans(L.Dict(L.Shape), L.Link.shapes(Nc.came(l, L.Who.out{}, t, x)), L.Link.shapes(Nc.counted(l, x)), L.Link.shapes(l), At.set.shapes(Nc.counted(l, x), L.Who.out{}, opened(l, t, x)), Nc.counted.shapes(l, x))

# Somebody got it
# ---------------

def Still.idle(s: Fm.Still) -> Bool:
  match s:
    case Fm.Still{_, _, _, _, _, _, _, False{}, False{}}:
      True{}
    case _:
      False{}

def still.idle(s: L.Side) -> {Still.idle(Fm.still(s)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}

def firm.awake(+l: L.Link, +m: L.Link, +w: L.Who, e: Fm.Same(l, m), h: R.Awake(l, w)) -> R.Awake(m, w):
  %still.idle(L.Link.side(m, w)) : {_ == True{} : Bool}
  %Equal.sym(Fm.Still, Fm.still(L.Link.side(m, w)), Fm.still(L.Link.side(l, w)), Fm.side(l, m, w, e)) : {Still.idle(_) == True{} : Bool}
  %Equal.sym(Bool, Still.idle(Fm.still(L.Link.side(l, w))), L.Side.is_idle(L.Link.side(l, w)), still.idle(L.Link.side(l, w))) : {_ == True{} : Bool}
  h

type Cl is Data:
  Cl{l: L.Link, w: L.Link, m: L.Link, c: U32, x: L.Call, y: L.Call}

def calls.know(q: Cl) -> Data:
  match q:
    case Cl{l, w, m, +c, x, y}:
      K.P2({L.Link.calls(w) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, x) : L.Dict(L.Call)}, {L.Link.calls(m) == Tr.Tree.add(~L.Call, L.Link.calls(w), c, y) : L.Dict(L.Call)})

def calls.goal(q: Cl, +j: U32) -> Data:
  match q:
    case Cl{l, _, m, +c, _, y}:
      {I.call(m, j) == Tb.pick(L.Call, U32.is_eq(c, j), Some{y}, I.call(l, j)) : Maybe<&2, L.Call>}

def calls.each(+q: Cl, +h: calls.know(q), +j: U32) -> calls.goal(q, j):
  match q h:
    case Cl{+l, +w, +m, +c, +x, +y} Tuple{+a, +b}:
      +p = {U32.is_eq(c, j) : Bool}
      %Equal.sym(L.Dict(L.Call), L.Link.calls(m), Tr.Tree.add(~L.Call, L.Link.calls(w), c, y), b) : {Tr.Tree.get(~L.Call, _, j) == Tb.pick(L.Call, p, Some{y}, I.call(l, j)) : Maybe<&2, L.Call>}
      %Equal.sym(L.Dict(L.Call), L.Link.calls(w), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), a) : {Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, _, c, y), j) == Tb.pick(L.Call, p, Some{y}, I.call(l, j)) : Maybe<&2, L.Call>}
      Equal.trans(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), c, y), j), Tb.pick(L.Call, p, Some{y}, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), j)), Tb.pick(L.Call, p, Some{y}, I.call(l, j)), Tb.dict.add(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), c, y, j),
        (%Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), j), Tb.pick(L.Call, p, Some{x}, I.call(l, j)), Tb.dict.add(~L.Call, L.Link.calls(l), c, x, j)) : {Tb.pick(L.Call, p, Some{y}, _) == Tb.pick(L.Call, p, Some{y}, I.call(l, j)) : Maybe<&2, L.Call>};
          Tb.pick.twice(L.Call, p, Some{y}, Some{x}, I.call(l, j))))

# The free ticket
# ---------------

type Tk0 is Data:
  Tk0{l: L.Link, d: I.Items(), g: I.Ranks(), t: U32}

def free.know(q: Tk0) -> Data:
  match q:
    case Tk0{+l, +d, g, +t}:
      K.P2(Wi.Spots(l, d, g, Sp.none()), {I.out.work(d, l, t) == None{} : Maybe<&2, Pa.Offer>})

def free.goal(q: Tk0, +j: U32) -> Data:
  match q:
    case Tk0{l, _, _, +t}:
      {Bool.not(I.s.open(l, L.Who.out{}, t, j)) == True{} : Bool}

def offer.some(m: Maybe<&2, L.Call>, -d: I.Items(), h: So(I.there(L.Call, m, x => Maybe.is_some(&2, Pa.Offer, I.offer(d, x))))) -> So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, m, x => I.offer(d, x)))):
  match m:
    case Some{+x}:
      h
    case None{}:
      h

def free.if(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +t: U32, +em: {Se.tick(l, L.Who.out{}, t) == m : Maybe<&2, U32>}, h: {I.by(U32, Pa.Offer, m, c => I.by(L.Call, Pa.Offer, I.call(l, c), x => I.offer(d, x))) == None{} : Maybe<&2, Pa.Offer>}) -> {m == None{} : Maybe<&2, U32>}:
  match m:
    case None{}:
      {==}
    case Some{+i}:
      K.ff({Some{i} == None{} : Maybe<&2, U32>}, (%h : So(Maybe.is_some(&2, Pa.Offer, _)); offer.some(I.call(l, i), d, Tt.so.get(I.c.has(l, i), I.d.offer(l, d, i), Sm.tick.has(l, d, g, s, L.Who.out{}, t, i, em), Ge.offer(l, d, g, Sp.none(), s, L.Who.one{}, i, 0, 0)))))

def free.each(+q: Tk0, +h: free.know(q), +j: U32) -> free.goal(q, j):
  match q h:
    case Tk0{+l, +d, +g, +t} Tuple{+s, +e}:
      %Equal.sym(Maybe<&2, U32>, Se.tick(l, L.Who.out{}, t), None{}, free.if(Se.tick(l, L.Who.out{}, t), l, d, g, s, t, {==}, e)) : {Bool.not(I.is_at(_, j)) == True{} : Bool}
      {==}

def work.is(+l: L.Link, +d: I.Items(), +u: Ro.Talk, +t: U32, h: Sl.Talks(l, d, u)) -> {Ro.Table.get(~Pa.Offer, W.work(u), t) == I.out.work(d, l, t) : Maybe<&2, Pa.Offer>}:
  match h:
    case Tuple{+a, _}:
      Equal.cong(Ta.Four, Maybe<&2, Pa.Offer>, z => Ta.Four.work(z), Ta.talk4(u, t), Ta.out4(d, l, t), Ev.out(j => {Ta.talk4(u, j) == Ta.out4(d, l, j) : Ta.Four}, a, t))

def free(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +u: Ro.Talk, +t: U32, ht: Sl.Talks(l, d, u), e: {Ro.Table.get(~Pa.Offer, W.work(u), t) == None{} : Maybe<&2, Pa.Offer>}) -> Nc.Open(l, L.Who.out{}, t):
  Ev.in(~Tk0, ~free.know, ~free.goal, ~free.each, Tk0{l, d, g, t}, Tuple{s, (%work.is(l, d, u, t, ht) : {_ == None{} : Maybe<&2, Pa.Offer>}; e)})

# The root
# --------

def offer.is(-m: Maybe<&2, Bo.Item>, -o: Pa.Offer, e: {Ro.Item.offer(m) == Some{o} : Maybe<&2, Pa.Offer>}) -> So(Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(m))):
  %Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(m), Some{o}, e) : So(Maybe.is_some(&2, Pa.Offer, _))
  {==}

def Root(-l: L.Link, -d: I.Items(), +n: U32, -o: Pa.Offer) -> Data:
  K.P2({Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, n)))

def root.if(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +k: U32, +o: Pa.Offer, +em: {Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k) == m : Maybe<&2, U32>}, e: {Ro.Item.offer(I.by(U32, Bo.Item, m, n => I.item(d, n))) == Some{o} : Maybe<&2, Pa.Offer>}) -> Root(l, d, Maybe.default(&2, U32, m, 0), o):
  match m:
    case Some{+n}:
      Tuple{e, Tt.so.get(I.s.key(l, L.Who.out{}, k, n), I.l.node(l, n), (%Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k), Some{n}, em) : So(I.is_at(_, n)); At.eq.refl(n)), Ge.key_node(l, d, g, Sp.none(), s, L.Who.out{}, k, n, 0))}
    case None{}:
      K.none.some(Pa.Offer, Root(l, d, 0, o), o, e)

def root(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +u: Ro.Talk, ht: Sl.Talks(l, d, u), +k: U32, +o: Pa.Offer, e: {Ro.Item.offer(Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k)) == Some{o} : Maybe<&2, Pa.Offer>}) -> Root(l, d, Nc.root.of(l, k), o):
  root.if(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k), l, d, g, s, k, o, {==}, (%Rm.got.at(l, d, u, ht, k) : {Ro.Item.offer(_) == Some{o} : Maybe<&2, Pa.Offer>}; e))

# The step
# --------

def number.free(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), f: Sp.Stood(l, d, g, h)) -> {I.call(l, Nc.number(l)) == None{} : Maybe<&2, L.Call>}:
  match f:
    case Tuple{_, Tuple{+b, _}}:
      +es = {Nc.names.is(l) : {Re.spare(Re.seen(l)) == L.Link.names(l) : L.Supply}}
      Nc.none.get(I.call(l, Nc.number(l)), (%es : Su.Fa(L.Dict.has(~L.Call, L.Link.calls(l), L.Supply.next(_))); Su.next(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l), Nc.free.of(l, Re.Held{h, Nil{}}, 0n, b))))

def end(+x: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o0: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +t: U32, +o: Pa.Offer, +n: U32, +w: L.Link, +m: L.Link, +r: L.Runs, +an: L.Answer, +hm: So(Bool.not(L.Link.main(l))),
  +hc: {I.call(l, Nc.number(l)) == None{} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, +lk: Bk.Looks(Nc.came(l, L.Who.out{}, t, Lk.new(n, L.Who.out{}, t, None{}, None{})), w), +fm: Sp.Stood(m, d, g, h), +hr: So(Se0.is.sent(r, an)), +on: Se0.Only(w, m, Nc.number(l), Sm.call(n, t, r, an)),
  k: Ro.Claim.holds(x, Ro.Claim.real{o}), tk: Tk.Tokens(x, l, d), +st: Sl.Stands(As.at(x, main, u, l, d, g, h, o0, ns, names, b)), wd: Sl.Words(As.at(x, main, u, l, d, g, h, o0, ns, names, b), a)) ->
  Sp.To(As.at(x, main, u, l, d, g, h, o0, ns, names, b), a, Sa.begun(u, t, Ro.Talk.got(u), o), m, names, b):
  match on st wd:
    case Tuple{+oc, +os} Tuple{+f, Tuple{+hb, Tuple{+hp, Tuple{Tuple{+ht, +oo}, +ha}}}} Tuple{wa, ws}:
      +c = {Nc.number(l) : U32}
      +x0 = {Lk.new(n, L.Who.out{}, t, None{}, None{}) : L.Call}
      +v = {Nc.came(l, L.Who.out{}, t, x0) : L.Link}
      +y = {Sm.call(n, t, r, an) : L.Call}
      +hu = {Bk.looks.hush(v, w, lk) : {Rn.hush(w) == Rn.hush(v) : Rn.Hush}}
      +cw = {Equal.trans(L.Dict(L.Call), L.Link.calls(w), L.Link.calls(v), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x0), Rn.calls.eq(v, w, hu), Nc.came.calls(l, L.Who.out{}, t, x0)) : {L.Link.calls(w) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, x0) : L.Dict(L.Call)}}
      +e1 = {Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.one{})), Ts.seen(L.Link.side(w, L.Who.one{})), Ts.seen(L.Link.side(l, L.Who.one{})), Fm.seen(w, m, L.Who.one{}, os), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(w, L.Who.one{})), Ts.seen(L.Link.side(v, L.Who.one{})), Ts.seen(L.Link.side(l, L.Who.one{})), Rk.hush.seen(v, w, L.Who.one{}, hu), came.role(l, t, x0, L.Who.one{}, {==}))) : {Ts.seen(L.Link.side(m, L.Who.one{})) == Ts.seen(L.Link.side(l, L.Who.one{})) : Ts.Seen}}
      +e2 = {Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.two{})), Ts.seen(L.Link.side(w, L.Who.two{})), Ts.seen(L.Link.side(l, L.Who.two{})), Fm.seen(w, m, L.Who.two{}, os), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(w, L.Who.two{})), Ts.seen(L.Link.side(v, L.Who.two{})), Ts.seen(L.Link.side(l, L.Who.two{})), Rk.hush.seen(v, w, L.Who.two{}, hu), came.role(l, t, x0, L.Who.two{}, {==}))) : {Ts.seen(L.Link.side(m, L.Who.two{})) == Ts.seen(L.Link.side(l, L.Who.two{})) : Ts.Seen}}
      +e3 = {Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Ts.seen(L.Link.side(w, L.Who.out{})), Sm.Opens(Ts.seen(L.Link.side(l, L.Who.out{})), t, c), Fm.seen(w, m, L.Who.out{}, os), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(w, L.Who.out{})), Ts.seen(L.Link.side(v, L.Who.out{})), Sm.Opens(Ts.seen(L.Link.side(l, L.Who.out{})), t, c), Rk.hush.seen(v, w, L.Who.out{}, hu), came.out(l, t, x0))) : {Ts.seen(L.Link.side(m, L.Who.out{})) == Sm.Opens(Ts.seen(L.Link.side(l, L.Who.out{})), t, c) : Ts.Seen}}
      +q = {Sm.New{l, m, d, g, c, n, t, r, an, u, o} : Sm.New}
      +sl = {Sp.spots(l, d, g, h, f) : Wi.Spots(l, d, g, Sp.none())}
      +hq = {Tuple{sl, Tuple{Sp.spots(m, d, g, h, fm), Tuple{hc, Tuple{Ev.in(~Cl, ~calls.know, ~calls.goal, ~calls.each, Cl{l, w, m, c, x0, y}, Tuple{cw, oc}), Tuple{hr, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{ho, ht}}}}}}}}} : Sm.know(q)}
      +nr = {As.then(l, w, m, As.then(l, v, w, came.near(l, t, x0), As.hush(v, w, hu)), As.firm(w, m, os)) : As.Near(l, m)}
      Tuple{d, Tuple{h, Tuple{o0, Tuple{Tuple{Sm.tokens(x, l, m, d, g, c, n, t, r, an, u, o, hq, k, tk),
            Tuple{Tuple{fm, Tuple{Rk.blocks(l, m, Bl.Mean{d, b, o0, ns}, (%Equal.sym(L.Dict(L.Shape), L.Link.shapes(m), L.Link.shapes(w), Fm.shapes(w, m, os)) : {Tc.bones(_) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}; %came.shapes(l, t, x0) : {Tc.bones(L.Link.shapes(w)) == Tc.bones(_) : L.Dict(L.Shape)}; Sb.looks.bones(v, w, lk)), hb),
                  Tuple{hp, Tuple{Tuple{Ev.in(~Sm.New, ~Sm.know, ~Sm.out.goal, ~Sm.out.each, q, hq), Rt.begun.once(u, t, Ro.Talk.got(u), o, Sb.once.got(u, oo), oo)}, firm.awake(w, m, L.Who.out{}, os, Rk.awake.hush(v, w, L.Who.out{}, hu, came.awake(l, t, x0, ha)))}}}},
              Tuple{As.asked(l, m, a, Sa.begun(u, t, Ro.Talk.got(u), o), nr, Sm.asked.none(l, d, g, sl, a, u, t, Ro.Talk.got(u), o, hm, wa)),
                (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), As.user(l, m, nr)) : Ln.Speaks(As.fix(x, main, a, m, d, g, h, o0, ns, names, b), _);
                  As.speaks(L.Side.user(L.Link.side(l, L.Who.one{})), x, main, a, l, d, h, o0, names, b, g, ns, m, d, h, o0, names, b, As.word.self(L.Side.user(L.Link.side(l, L.Who.one{})), b), ws))}}},
          Tuple{As.roles(l, m, nr), Tuple{Ev.in(~Sm.New, ~Sm.know, ~Sm.one.goal, ~Sm.one.each, q, hq), Tuple{Ev.in(~Sm.New, ~Sm.know, ~Sm.two.goal, ~Sm.two.each, q, hq), Ev.in(~Sm.New, ~Sm.know, ~Sm.old.goal, ~Sm.old.each, q, hq)}}}}}}}

def ending(+x: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o0: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +t: U32, +rt: U32, +o: Pa.Offer, +hm: So(Bool.not(L.Link.main(l))), +hc: {I.call(l, Nc.number(l)) == None{} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(d, Nc.root.of(l, rt))) == Some{o} : Maybe<&2, Pa.Offer>},
  z: Nc.Submitted(l, L.Link.submit(l, t, rt), Sv0.q0(d, g, h), 0n, t, rt), k: Ro.Claim.holds(x, Ro.Claim.real{o}), tk: Tk.Tokens(x, l, d), +st: Sl.Stands(As.at(x, main, u, l, d, g, h, o0, ns, names, b)), wd: Sl.Words(As.at(x, main, u, l, d, g, h, o0, ns, names, b), a)) ->
  Sp.To(As.at(x, main, u, l, d, g, h, o0, ns, names, b), a, Sa.begun(u, t, Ro.Talk.got(u), o), L.Link.submit(l, t, rt), names, b):
  match z:
    case Tuple{Tuple{+r, Tuple{+an, Tuple{+fm, Tuple{+hr, +on}}}}, +lk}:
      end(x, main, u, l, d, g, h, o0, ns, names, b, a, t, o, Nc.root.of(l, rt), Nc.waiting(l, t, rt), L.Link.submit(l, t, rt), r, an, hm, hc, ho, lk, fm, hr, on, k, tk, st, wd)

def Ready(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +t: U32, +rt: U32, +o: Pa.Offer) -> Data:
  K.P2(Sp.Stood(l, d, g, h), K.P2(Root(l, d, Nc.root.of(l, rt), o), K.P2(Nc.Open(l, L.Who.out{}, t), So(Bool.not(I.s.dead(l, L.Who.out{}))))))

def ready(+x: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o0: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +t: U32, +rt: U32, +o: Pa.Offer, e: {Ro.Table.get(~Pa.Offer, W.work(u), t) == None{} : Maybe<&2, Pa.Offer>}, er: {Ro.Item.offer(Ro.Table.get(~Bo.Item, Ro.Talk.got(u), rt)) == Some{o} : Maybe<&2, Pa.Offer>},
  st: Sl.Stands(As.at(x, main, u, l, d, g, h, o0, ns, names, b))) -> Ready(l, d, g, h, t, rt, o):
  match st:
    case Tuple{+f, Tuple{_, Tuple{_, Tuple{+ht, +ha}}}}:
      +s = {Sp.spots(l, d, g, h, f) : Wi.Spots(l, d, g, Sp.none())}
      Tuple{f, Tuple{root(l, d, g, s, u, ht, rt, o, er), Tuple{free(l, d, g, s, u, t, ht, e), Rc.dead.no(L.Link.side(l, L.Who.out{}), ha)}}}

def submit.at(+x: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o0: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +t: U32, +rt: U32, +o: Pa.Offer, +hm: So(Bool.not(L.Link.main(l))), +no: Su.Fa(L.Link.is_full(l)), z: Ready(l, d, g, h, t, rt, o),
  k: Ro.Claim.holds(x, Ro.Claim.real{o}), tk: Tk.Tokens(x, l, d), +st: Sl.Stands(As.at(x, main, u, l, d, g, h, o0, ns, names, b)), wd: Sl.Words(As.at(x, main, u, l, d, g, h, o0, ns, names, b), a)) ->
  Sp.To(As.at(x, main, u, l, d, g, h, o0, ns, names, b), a, Sa.begun(u, t, Ro.Talk.got(u), o), L.Link.submit(l, t, rt), names, b):
  match z:
    case Tuple{+f, Tuple{Tuple{+ho, +hn}, Tuple{+ht, +hd}}}:
      ending(x, main, u, l, d, g, h, o0, ns, names, b, a, t, rt, o, hm, number.free(l, d, g, h, f), ho, Nc.submit(l, Sv0.q0(d, g, h), 0n, t, rt, no, ht, hd, hn, offer.is(I.item(d, Nc.root.of(l, rt)), o, ho), hm, f), k, tk, st, wd)

# LAW: a new call of the outside
def submit(+x: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o0: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +t: U32, +rt: U32, +o: Pa.Offer, +hm: So(Bool.not(L.Link.main(l))), +no: Su.Fa(L.Link.is_full(l)),
  +e: {Ro.Table.get(~Pa.Offer, W.work(u), t) == None{} : Maybe<&2, Pa.Offer>}, +er: {Ro.Item.offer(Ro.Table.get(~Bo.Item, Ro.Talk.got(u), rt)) == Some{o} : Maybe<&2, Pa.Offer>}, k: Ro.Claim.holds(x, Ro.Claim.real{o}), y: Sp.Here(As.at(x, main, u, l, d, g, h, o0, ns, names, b), a)) ->
  Sp.To(As.at(x, main, u, l, d, g, h, o0, ns, names, b), a, Sa.begun(u, t, Ro.Talk.got(u), o), L.Link.submit(l, t, rt), names, b):
  match y:
    case Tuple{tk, Tuple{+st, wd}}:
      +z = {ready(x, main, u, l, d, g, h, o0, ns, names, b, t, rt, o, e, er, st) : Ready(l, d, g, h, t, rt, o)}
      submit.at(x, main, u, l, d, g, h, o0, ns, names, b, a, t, rt, o, hm, no, z, k, tk, st, wd)
