# The calls of a role that ends, for the others
# =============================================
#
# Link.died ends each call that w has and closes each offer of w. Here: no other side sees a thing of that, one call after the other.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./atoms.bend as At
import ./tables.bend as Tb
import ./rest_steps.bend as Rs
import ./traces.bend as Tc
import ./stops.bend as St
import ./rest.bend as Re
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as En
import ./sees.bend as Se
import ./died.bend as Di
import ./direct.bend as Dc
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_over.bend as To
import ./still.bend as Si
import ./row_cancel.bend as Rc
import ./told_word.bend as Tw

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The parts of the call that ends
# -------------------------------

type Pt is Data:
  Pt{l: L.Link, d: I.Items(), g: I.Ranks(), zs: L.Us(), bs: L.Us(), ov: Maybe<&2, L.Who>, di: I.Due, c: U32, x: L.Call}

def part.know(q: Pt) -> Data:
  match q:
    case Pt{+l, +d, +g, +zs, +bs, +ov, +di, +c, +x}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, y)), K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, Ks.Fit(Unit, L.Call.parts(x))))

def part.goal(q: Pt, +k: U32) -> Data:
  match q:
    case Pt{+l, _, _, _, _, _, _, +c, +x}:
      {I.has(List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, L.Call.parts(x))), Nil{}), k) == Se.is_part(Tc.opn(l, k), c) : Bool}

def part.each(+q: Pt, +h: part.know(q), +k: U32) -> part.goal(q, k):
  match q h:
    case Pt{+l, +d, +g, +zs, +bs, +ov, +di, +c, +x} Tuple{+old, Tuple{+hx, +hf}}:
      +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
      +e1 = {Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k), I.has(Fr.undone(ks), k) || False{}, I.has(ks, k), At.in.append(Fr.undone(ks), Nil{}, k), Equal.trans(Bool, I.has(Fr.undone(ks), k) || False{}, I.has(Fr.undone(ks), k), I.has(ks, k), Rc.or.no(I.has(Fr.undone(ks), k)), Fr.undone.has(ks, k))) : {I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k) == I.has(ks, k) : Bool}}
      +e2 = {Equal.trans(Bool, I.has(ks, k), L.Dict.has(~Unit, L.Call.parts(x), k), I.c.part(l, c, k), Ks.keys(~Unit, L.Call.parts(x), k, hf), Equal.sym(Bool, I.c.part(l, c, k), L.Dict.has(~Unit, L.Call.parts(x), k), At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), k), hx))) : {I.has(ks, k) == I.c.part(l, c, k) : Bool}}
      Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k), I.c.part(l, c, k), Se.is_part(Tc.opn(l, k), c), Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k), I.has(ks, k), I.c.part(l, c, k), e1, e2),
        Equal.trans(Bool, I.c.part(l, c, k), I.c.open(l, k) && I.c.under(l, k, c), Se.is_part(Tc.opn(l, k), c), Rc.both.eq(I.c.part(l, c, k), I.c.open(l, k) && I.c.under(l, k, c), Ge.parts(l, d, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, old, L.Who.one{}, c, k, 0),
          Dc.direct.lists(l, d, g, k, Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di, old, L.Who.one{}, 0, c, 0)),
          Equal.sym(Bool, Se.is_part(Tc.opn(l, k), c), I.c.open(l, k) && I.c.under(l, k, c), Rc.part.see(I.call(l, k), c))))

# A call that nobody has
# ----------------------

type Nob is Data:
  Nob{d: I.Items(), l: L.Link, m: L.Link, g: I.Ranks(), x: I.X, y: I.X, c: U32, v: L.Who}

def nob.know(q: Nob) -> Data:
  match q:
    case Nob{+d, +l, +m, +g, +x, +y, +c, _}:
      K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2({Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, Tc.Turn(l, m, Nil{}, [c]))))

def nob.goal(q: Nob, +k: U32) -> Data:
  match q:
    case Nob{+d, +l, +m, _, _, _, _, +v}:
      Ta.Same.at(d, l, m, v, k)

def nob.work(+d: I.Items(), +l: L.Link, +c: U32, +v: L.Who, +hc: {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}) -> {I.role.work(d, l, v, c) == None{} : Maybe<&2, Pa.Offer>}:
  Equal.trans(Maybe<&2, Pa.Offer>, I.role.work(d, l, v, c), I.by(Tc.Has, Pa.Offer, Tc.has(l, c), z => Se.see.work(d, v, z)), None{}, Se.role.work(d, l, v, c),
    (%Equal.sym(Maybe<&2, Tc.Has>, Tc.has(l, c), None{}, hc) : {I.by(Tc.Has, Pa.Offer, _, z => Se.see.work(d, v, z)) == None{} : Maybe<&2, Pa.Offer>}; {==}))

def nob.open(+d: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +hl: Se.Fine(l, d, g, x), +c: U32, +hc: {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}) -> {I.out.open(d, l, c) == None{} : Maybe<&2, Ro.Open>}:
  Equal.trans(Maybe<&2, Ro.Open>, I.out.open(d, l, c), I.by(Tc.Has, Ro.Open, Tc.has(l, c), z => Se.see.out(d, l, z)), None{}, Se.out.open(l, d, g, x, hl, c),
    (%Equal.sym(Maybe<&2, Tc.Has>, Tc.has(l, c), None{}, hc) : {I.by(Tc.Has, Ro.Open, _, z => Se.see.out(d, l, z)) == None{} : Maybe<&2, Ro.Open>}; {==}))

def nob.role(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +c: U32, +v: L.Who, +k: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hc: {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, +t: Tc.Turn(l, m, Nil{}, [c])) -> {Ta.role4(d, m, v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  +s = {En.side.turn(l, m, Nil{}, [c], v, t) : {Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}
  +u = {Ov.turn.every(l, m, Nil{}, [c], t) : Se.Turns(l, m, Nil{}, [c])}
  Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k), Ta.got.calm(d, l, m, v, k, s), Ta.sent.calm(d, l, m, v, k, s),
    Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, v, k), Se.cut.at(Ro.Open, Se.tick(l, v, k), l, Nil{}, z => Se.see.open(d, z)), I.role.open(d, l, v, k), Se.role.open.turn(l, m, d, g, x, y, hl, hm, Nil{}, [c], u, v, k),
      Equal.trans(Maybe<&2, Ro.Open>, Se.cut.at(Ro.Open, Se.tick(l, v, k), l, Nil{}, z => Se.see.open(d, z)), Se.by.tick(Ro.Open, Se.tick(l, v, k), l, z => Se.see.open(d, z)), I.role.open(d, l, v, k), Si.cut.none(Ro.Open, Se.tick(l, v, k), l, z => Se.see.open(d, z)),
        Equal.sym(Maybe<&2, Ro.Open>, I.role.open(d, l, v, k), Se.by.tick(Ro.Open, Se.tick(l, v, k), l, z => Se.see.open(d, z)), Se.role.open(l, d, g, x, hl, v, k)))),
    To.pick.this(Pa.Offer, c, k, I.role.work(d, m, v, k), z => I.role.work(d, l, v, z), nob.work(d, l, c, v, hc), Se.role.work.turn(l, m, d, Nil{}, [c], u, v, k)))

def nob.out(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +c: U32, +k: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hc: {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, +t: Tc.Turn(l, m, Nil{}, [c])) -> {Ta.out4(d, m, k) == Ta.out4(d, l, k) : Ta.Four}:
  +v = {L.Who.out{} : L.Who}
  +s = {En.side.turn(l, m, Nil{}, [c], v, t) : {Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}
  +u = {Ov.turn.every(l, m, Nil{}, [c], t) : Se.Turns(l, m, Nil{}, [c])}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), I.out.work(d, l, k), Ta.sent.calm(d, l, m, v, k, s), Ta.got.calm(d, l, m, v, k, s),
    To.pick.this(Ro.Open, c, k, I.out.open(d, m, k), z => I.out.open(d, l, z), nob.open(d, l, g, x, hl, c, hc), Se.out.open.turn(l, m, d, g, x, y, hl, hm, Nil{}, [c], u, k)),
    Equal.trans(Maybe<&2, Pa.Offer>, I.out.work(d, m, k), Se.cut.at(Pa.Offer, Se.tick(l, v, k), l, Nil{}, z => Se.see.offer(d, z)), I.out.work(d, l, k), Se.out.work.turn(l, m, d, g, x, y, hl, hm, Nil{}, [c], u, k),
      Equal.trans(Maybe<&2, Pa.Offer>, Se.cut.at(Pa.Offer, Se.tick(l, v, k), l, Nil{}, z => Se.see.offer(d, z)), Se.by.tick(Pa.Offer, Se.tick(l, v, k), l, z => Se.see.offer(d, z)), I.out.work(d, l, k), Si.cut.none(Pa.Offer, Se.tick(l, v, k), l, z => Se.see.offer(d, z)),
        Equal.sym(Maybe<&2, Pa.Offer>, I.out.work(d, l, k), Se.by.tick(Pa.Offer, Se.tick(l, v, k), l, z => Se.see.offer(d, z)), Se.out.work(l, d, g, x, hl, k)))))

def nob.each(+q: Nob, +h: nob.know(q), +k: U32) -> nob.goal(q, k):
  match q h:
    case Nob{+d, +l, +m, +g, +x, +y, +c, L.Who.one{}} Tuple{+hl, Tuple{+hm, Tuple{+hc, +t}}}:
      nob.role(d, l, m, g, x, y, c, L.Who.one{}, k, hl, hm, hc, t)
    case Nob{+d, +l, +m, +g, +x, +y, +c, L.Who.two{}} Tuple{+hl, Tuple{+hm, Tuple{+hc, +t}}}:
      nob.role(d, l, m, g, x, y, c, L.Who.two{}, k, hl, hm, hc, t)
    case Nob{+d, +l, +m, +g, +x, +y, +c, L.Who.out{}} Tuple{+hl, Tuple{+hm, Tuple{+hc, +t}}}:
      nob.out(d, l, m, g, x, y, c, k, hl, hm, hc, t)

def nob.if(b: Bool, +q: Nob, +h: nob.know(q)) -> W.Unless(b, Ev.Every(k => nob.goal(q, k))):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Ev.in(~Nob, ~nob.know, ~nob.goal, ~nob.each, q, h)

# LAW: a call that nobody has goes, and nobody sees it
def nobody(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +c: U32, +w: L.Who, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hc: {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, +t: Tc.Turn(l, m, Nil{}, [c])) -> Ta.Others(d, l, m, w):
  W.Three{nob.if(L.Who.is_same(w, L.Who.one{}), Nob{d, l, m, g, x, y, c, L.Who.one{}}, Tuple{hl, Tuple{hm, Tuple{hc, t}}}), nob.if(L.Who.is_same(w, L.Who.two{}), Nob{d, l, m, g, x, y, c, L.Who.two{}}, Tuple{hl, Tuple{hm, Tuple{hc, t}}}),
    nob.if(L.Who.is_same(w, L.Who.out{}), Nob{d, l, m, g, x, y, c, L.Who.out{}}, Tuple{hl, Tuple{hm, Tuple{hc, t}}})}

# One call
# --------

def had(-l: L.Link, -c: U32, +n: U32, +v: L.Who, +w: L.Who, +r: Maybe<&2, U32>, +h: {Tc.has(l, c) == Some{Tc.Has{n, v, r}} : Maybe<&2, Tc.Has>}, i: So(L.Who.is_same(v, w))) -> {Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}:
  %En.who.is(v, w, i) : {Tc.has(l, c) == Some{Tc.Has{n, _, r}} : Maybe<&2, Tc.Has>}
  h

def run(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +zs: L.Us(), +bs: L.Us(), +ov: Maybe<&2, L.Who>, +di: I.Due, +c: U32, +w: L.Who, +x: L.Call, +n: U32, +v: L.Who, +r: Maybe<&2, U32>, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +hf: Ks.Fit(Unit, L.Call.parts(x)), +hc: {Tc.has(l, c) == Some{Tc.Has{n, v, r}} : Maybe<&2, Tc.Has>}, +hw: So(L.Who.is_same(v, w)),
  +hl: Se.Fine(l, d, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}), +hm: Se.Fine(m, d, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}), +t: Tc.Turn(l, m, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, L.Call.parts(x))), Nil{}), [c])) -> Ta.Others(d, l, m, w):
  To.others.over(d, l, m, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, L.Call.parts(x))), Nil{}), c, n, w, r,
    Tuple{hl, Tuple{hm, Tuple{Ev.in(~Pt, ~part.know, ~part.goal, ~part.each, Pt{l, d, g, zs, bs, ov, di, c, x}, Tuple{hl, Tuple{hx, hf}}), Tuple{had(l, c, n, v, w, r, hc, hw), t}}}})

# the call c of w ends
def one(m0: Maybe<&2, L.Call>, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +zs: L.Us(), +bs: L.Us(), +ov: Maybe<&2, L.Who>, +di: I.Due, +h: Re.Held, -p: Nat, +c: U32, +w: L.Who, +hx: {I.call(l, c) == m0 : Maybe<&2, L.Call>}, +hw: So(En.is_of(I.by(L.Call, Tc.Has, m0, Tc.Call.has), w)), +fr: Rs.Rest(l, h, p, 0n),
  +hl: Se.Fine(l, d, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}), +hm: Se.Fine(m, d, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}), +t: Tc.Turn(l, m, En.cut.of(m0), [c])) -> Ta.Others(d, l, m, w):
  match m0:
    case None{}:
      nobody(d, l, m, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, c, w, hl, hm, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : {I.by(L.Call, Tc.Has, _, Tc.Call.has) == None{} : Maybe<&2, Tc.Has>}; {==}), t)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      nobody(d, l, m, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, c, w, hl, hm, Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, Tc.Call.has, hx), t)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.new{+v}, +ans, +parts, +away}}:
      nobody(d, l, m, g, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, bs, ov, di}, c, w, hl, hm, Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{v}, ans, parts, away}, Tc.Call.has, hx), t)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.at{+v}, +ans, +parts, +away}}:
      run(l, m, d, g, zs, bs, ov, di, c, w, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{v}, ans, parts, away}, node, v, root, hx, Ov.fit.parts(parts, away, Rs.fits.of(l, h, p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{v}, ans, parts, away}, hx, fr)),
        Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{v}, ans, parts, away}, Tc.Call.has, hx), hw, hl, hm, t)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.stop{+v}, +ans, +parts, +away}}:
      run(l, m, d, g, zs, bs, ov, di, c, w, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{v}, ans, parts, away}, node, v, root, hx, Ov.fit.parts(parts, away, Rs.fits.of(l, h, p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{v}, ans, parts, away}, hx, fr)),
        Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{v}, ans, parts, away}, Tc.Call.has, hx), hw, hl, hm, t)

# All that w has
# --------------

# LAW: end_all, as En.end.all goes through it
def end.all(cs: L.Us(), +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +bs: L.Us(), +ov: Maybe<&2, L.Who>, +di: I.Due, +w: L.Who, +p: Nat, +hw: En.Of(l, cs, w), +hm: Cs.So(En.mute(Tc.calm.side(L.Link.side(l, w)))), +f: St.Fine(l, St.Mid{d, g, h, Nil{}, Nil{}, Nil{}, Nil{}, bs, ov, di}, Nil{}, p, 0n)) -> Ta.Others(d, l, L.Link.end_all(cs, l), w):
  match cs:
    case Nil{}:
      Tw.others.self(d, l, w)
    case Con{+c, +rest}:
      +q = {St.Mid{d, g, h, Nil{}, Nil{}, Nil{}, Nil{}, bs, ov, di} : St.Mid}
      +a = {L.Link.ended(l, c, L.Answer.local{}) : L.Link}
      +k1 = {En.cut.of(I.call(l, c)) : L.Us()}
      +ho = {Tt.so.get(I.has(Con{c, rest}, c), En.is_of(Tc.has(l, c), w), Fr.has.first(c, I.has(rest, c)), Ev.out(k => Cs.So(Tt.so(I.has(Con{c, rest}, k), En.is_of(Tc.has(l, k), w))), hw, c)) : Cs.So(En.is_of(Tc.has(l, c), w))}
      +z = {En.ended.any(I.call(l, c), l, q, c, Nil{}, w, p, {==}, ho, hm, f) : Fr.Then(l, a, q, Nil{}, p, 0n, k1, [c])}
      +t = {Fr.then.turn(l, a, q, Nil{}, p, 0n, k1, [c], z) : Tc.Turn(l, a, k1, [c])}
      +fa = {Fr.then.fine(l, a, q, Nil{}, p, 0n, k1, [c], z) : St.Fine(a, q, Nil{}, p, 0n)}
      Ts.others.then(d, l, a, L.Link.end_all(rest, a), w, one(I.call(l, c), l, a, d, g, Nil{}, bs, ov, di, h, p, c, w, {==}, ho, Fr.fine.rest(l, q, Nil{}, p, 0n, f), Fr.fine.spots(l, q, Nil{}, p, 0n, f), Fr.fine.spots(a, q, Nil{}, p, 0n, fa), t),
        end.all(rest, a, d, g, h, bs, ov, di, w, p, En.of.next(l, a, c, rest, w, k1, hw, t), En.mute.turn(l, a, k1, [c], w, t, hm), fa))

# All that w offered
# ------------------

type Non is Data:
  Non{l: L.Link, m: L.Link, c: U32}

def non.know(q: Non) -> Data:
  match q:
    case Non{+l, +m, +c}:
      K.P2({Tc.opn(l, c) == None{} : Maybe<&2, Tc.Opn>}, Ev.Every(k => Tc.Turn.at(l, m, [c], Nil{}, k)))

def non.goal(q: Non, +k: U32) -> Data:
  match q:
    case Non{+l, +m, _}:
      Tc.Turn.at(l, m, Nil{}, Nil{}, k)

def non.at(+l: L.Link, +m: L.Link, +c: U32, +k: U32, +e: {Tc.opn(l, c) == None{} : Maybe<&2, Tc.Opn>}, h: Tc.Turn.at(l, m, [c], Nil{}, k)) -> Tc.Turn.at(l, m, Nil{}, Nil{}, k):
  match h:
    case Tuple{a, b}:
      Tuple{To.pick.this(Tc.Opn, c, k, Tc.opn(m, k), z => Tc.opn(l, z), e, a), b}

def non.each(+q: Non, +h: non.know(q), +k: U32) -> non.goal(q, k):
  match q h:
    case Non{+l, +m, +c} Tuple{+e, +t}:
      non.at(l, m, c, k, e, Ev.out(j => Tc.Turn.at(l, m, [c], Nil{}, j), t, k))

def none.turn(+l: L.Link, +m: L.Link, +c: U32, +e: {Tc.opn(l, c) == None{} : Maybe<&2, Tc.Opn>}, t: Tc.Turn(l, m, [c], Nil{})) -> Tc.Turn(l, m, Nil{}, Nil{}):
  match t:
    case Tuple{a, +b}:
      Tuple{a, Ev.in(~Non, ~non.know, ~non.goal, ~non.each, Non{l, m, c}, Tuple{e, b})}

# an offer that is open has a ticket of w. One that is not open does not change when it is closed
def shut(m0: Maybe<&2, Tc.Opn>, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +w: L.Who, +hx: {Tc.opn(l, c) == m0 : Maybe<&2, Tc.Opn>}, +hw: So(En.is_from(m0, w)), +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, x), +t: Tc.Turn(l, m, [c], Nil{})) -> Ta.Others(d, l, m, w):
  match m0:
    case None{}:
      Si.others(l, m, d, g, x, x, w, hl, hm, none.turn(l, m, c, hx, t))
    case Some{Tc.Opn{+a, +v, +j, +u, +r}}:
      Ts.others.shut(d, l, m, g, x, x, w, j, c, hl, hm, Se.ticket(l, d, g, x, hl, w, j, c, (%Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(l, c), Some{Tc.Opn{a, v, j, u, r}}, hx) : So(Se.is_of(_, w, j)); Di.opn.same(v, w, j, hw))), t)

# LAW: close_all
def close.all(cs: L.Us(), +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +bs: L.Us(), +ov: Maybe<&2, L.Who>, +di: I.Due, +w: L.Who, +p: Nat, +hw: En.From(l, cs, w), +hr: Cs.So(Bool.not(L.Who.is_same(w, L.Who.out{}))), +hm: Cs.So(En.mute(Tc.calm.side(L.Link.side(l, w)))), +f: St.Fine(l, St.Mid{d, g, h, Nil{}, Nil{}, Nil{}, Nil{}, bs, ov, di}, Nil{}, p, 0n)) -> Ta.Others(d, l, L.Link.close_all(cs, l), w):
  match cs:
    case Nil{}:
      Tw.others.self(d, l, w)
    case Con{+c, +rest}:
      +q = {St.Mid{d, g, h, Nil{}, Nil{}, Nil{}, Nil{}, bs, ov, di} : St.Mid}
      +a = {L.Link.close(l, c) : L.Link}
      +ho = {Tt.so.get(I.has(Con{c, rest}, c), En.is_from(Tc.opn(l, c), w), Fr.has.first(c, I.has(rest, c)), Ev.out(k => Cs.So(Tt.so(I.has(Con{c, rest}, k), En.is_from(Tc.opn(l, k), w))), hw, c)) : Cs.So(En.is_from(Tc.opn(l, c), w))}
      +z = {En.close.any(I.call(l, c), l, q, c, Nil{}, w, p, {==}, ho, hr, hm, f) : Fr.Then(l, a, q, Nil{}, p, 0n, [c], Nil{})}
      +t = {Fr.then.turn(l, a, q, Nil{}, p, 0n, [c], Nil{}, z) : Tc.Turn(l, a, [c], Nil{})}
      +fa = {Fr.then.fine(l, a, q, Nil{}, p, 0n, [c], Nil{}, z) : St.Fine(a, q, Nil{}, p, 0n)}
      Ts.others.then(d, l, a, L.Link.close_all(rest, a), w, shut(Tc.opn(l, c), l, a, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, bs, ov, di}, c, w, {==}, ho, Fr.fine.spots(l, q, Nil{}, p, 0n, f), Fr.fine.spots(a, q, Nil{}, p, 0n, fa), t),
        close.all(rest, a, d, g, h, bs, ov, di, w, p, En.from.next(l, a, c, rest, w, hw, t), hr, En.mute.turn(l, a, [c], Nil{}, w, t, hm), fa))
