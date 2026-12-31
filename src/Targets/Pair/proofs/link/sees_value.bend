# What the talks see when a call gets a value
# ===========================================
#
# Written by mkvalue.py from sees.bend. The same steps, but a call that is done can have a new value: no table of a talk shows it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./traces.bend as Tc
import ./over.bend as Ov
import ./sees.bend as Se

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Turns(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us()) -> Data:
  Ev.Every(k => Tc.Turn.on(True{}, l, m, cut, done, k))

def on.opn(-b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.on(b, l, m, cut, done, k)) -> {Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}:
  match h:
    case Tuple{a, _}:
      a

def on.has(-b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.on(b, l, m, cut, done, k)) -> {Tc.has(m, k) == Tb.pick(Tc.Has, I.has(done, k), None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>}:
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def turn.opn(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Turns(l, m, cut, done), k: U32) -> {Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}:
  on.opn(True{}, l, m, cut, done, k, Ev.out(j => Tc.Turn.on(True{}, l, m, cut, done, j), t, k))

def turn.has(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Turns(l, m, cut, done), k: U32) -> {Tc.has(m, k) == Tb.pick(Tc.Has, I.has(done, k), None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>}:
  on.has(True{}, l, m, cut, done, k, Ev.out(j => Tc.Turn.on(True{}, l, m, cut, done, j), t, k))

def tick.at(b: Maybe<&2, U32>, a: Maybe<&2, U32>, +l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +w: L.Who, +k: U32,
  +eb: {Se.tick(m, w, k) == b : Maybe<&2, U32>}, +ea: {Se.tick(l, w, k) == a : Maybe<&2, U32>}) -> {b == Se.less(a, cut) : Maybe<&2, U32>}:
  match b a:
    case Some{+c} +a:
      Se.tick.some(I.has(cut, c), a, cut, c, Tc.opn(l, c), w, k, {==}, (%turn.opn(l, m, cut, done, t, c) : Se.So(Se.is_of(_, w, k)); Se.names(m, d, g, y, hm, w, k, c, eb)),
        e => (%ea : {_ == Some{c} : Maybe<&2, U32>}; Se.ticket(l, d, g, x, hl, w, k, c, e)))
    case None{} None{}:
      {==}
    case None{} Some{+c}:
      Se.tick.none(I.has(cut, c), c, Tc.opn(l, c), w, k, Se.names(l, d, g, x, hl, w, k, c, ea),
        e => (%eb : {_ == Some{c} : Maybe<&2, U32>}; Se.ticket(m, d, g, y, hm, w, k, c, (%Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(m, c), Tb.pick(Tc.Opn, I.has(cut, c), None{}, Tc.opn(l, c)), turn.opn(l, m, cut, done, t, c)) : Se.So(Se.is_of(_, w, k)); e))))

def ticks(+l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +w: L.Who, +k: U32) ->
  {Se.tick(m, w, k) == Se.less(Se.tick(l, w, k), cut) : Maybe<&2, U32>}:
  tick.at(Se.tick(m, w, k), Se.tick(l, w, k), l, m, d, g, x, y, hl, hm, cut, done, t, w, k, {==}, {==})

def less.by(-A: Data, a: Maybe<&2, U32>, -l: L.Link, -m: L.Link, +cut: L.Us(), -done: L.Us(), -f: Tc.Opn -> Maybe<&2, A>, t: Turns(l, m, cut, done)) -> {Se.by.tick(A, Se.less(a, cut), m, f) == Se.cut.at(A, a, l, cut, f) : Maybe<&2, A>}:
  match a:
    case Some{+c}:
      Se.cut.pick(A, I.has(cut, c), l, m, c, f, turn.opn(l, m, cut, done, t, c))
    case None{}:
      {==}

def role.open.turn(+l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +w: L.Who, +k: U32) ->
  {I.role.open(d, m, w, k) == Se.cut.at(Ro.Open, Se.tick(l, w, k), l, cut, o => Se.see.open(d, o)) : Maybe<&2, Ro.Open>}:
  Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, w, k), Se.by.tick(Ro.Open, Se.tick(m, w, k), m, o => Se.see.open(d, o)), Se.cut.at(Ro.Open, Se.tick(l, w, k), l, cut, o => Se.see.open(d, o)), Se.role.open(m, d, g, y, hm, w, k),
    (%Equal.sym(Maybe<&2, U32>, Se.tick(m, w, k), Se.less(Se.tick(l, w, k), cut), ticks(l, m, d, g, x, y, hl, hm, cut, done, t, w, k)) : {Se.by.tick(Ro.Open, _, m, o => Se.see.open(d, o)) == Se.cut.at(Ro.Open, Se.tick(l, w, k), l, cut, o => Se.see.open(d, o)) : Maybe<&2, Ro.Open>};
      less.by(Ro.Open, Se.tick(l, w, k), l, m, cut, done, o => Se.see.open(d, o), t)))

def out.work.turn(+l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +k: U32) ->
  {I.out.work(d, m, k) == Se.cut.at(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, cut, o => Se.see.offer(d, o)) : Maybe<&2, Pa.Offer>}:
  Equal.trans(Maybe<&2, Pa.Offer>, I.out.work(d, m, k), Se.by.tick(Pa.Offer, Se.tick(m, L.Who.out{}, k), m, o => Se.see.offer(d, o)), Se.cut.at(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, cut, o => Se.see.offer(d, o)), Se.out.work(m, d, g, y, hm, k),
    (%Equal.sym(Maybe<&2, U32>, Se.tick(m, L.Who.out{}, k), Se.less(Se.tick(l, L.Who.out{}, k), cut), ticks(l, m, d, g, x, y, hl, hm, cut, done, t, L.Who.out{}, k)) :
        {Se.by.tick(Pa.Offer, _, m, o => Se.see.offer(d, o)) == Se.cut.at(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, cut, o => Se.see.offer(d, o)) : Maybe<&2, Pa.Offer>};
      less.by(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, m, cut, done, o => Se.see.offer(d, o), t)))

def role.work.turn(+l: L.Link, +m: L.Link, -d: I.Items(), -cut: L.Us(), +done: L.Us(), t: Turns(l, m, cut, done), -w: L.Who, +c: U32) ->
  {I.role.work(d, m, w, c) == Tb.pick(Pa.Offer, I.has(done, c), None{}, I.role.work(d, l, w, c)) : Maybe<&2, Pa.Offer>}:
  %Equal.sym(Maybe<&2, Pa.Offer>, I.role.work(d, m, w, c), I.by(Tc.Has, Pa.Offer, Tc.has(m, c), h => Se.see.work(d, w, h)), Se.role.work(d, m, w, c)) : {_ == Tb.pick(Pa.Offer, I.has(done, c), None{}, I.role.work(d, l, w, c)) : Maybe<&2, Pa.Offer>}
  %Equal.sym(Maybe<&2, Pa.Offer>, I.role.work(d, l, w, c), I.by(Tc.Has, Pa.Offer, Tc.has(l, c), h => Se.see.work(d, w, h)), Se.role.work(d, l, w, c)) :
    {I.by(Tc.Has, Pa.Offer, Tc.has(m, c), h => Se.see.work(d, w, h)) == Tb.pick(Pa.Offer, I.has(done, c), None{}, _) : Maybe<&2, Pa.Offer>}
  %Equal.sym(Maybe<&2, Tc.Has>, Tc.has(m, c), Tb.pick(Tc.Has, I.has(done, c), None{}, Tc.has(l, c)), turn.has(l, m, cut, done, t, c)) :
    {I.by(Tc.Has, Pa.Offer, _, h => Se.see.work(d, w, h)) == Tb.pick(Pa.Offer, I.has(done, c), None{}, I.by(Tc.Has, Pa.Offer, Tc.has(l, c), h => Se.see.work(d, w, h))) : Maybe<&2, Pa.Offer>}
  Se.by.none(Tc.Has, Pa.Offer, I.has(done, c), Tc.has(l, c), h => Se.see.work(d, w, h))

def see.keep(+l: L.Link, +m: L.Link, +d: I.Items(), -g: I.Ranks(), -y: I.X, +hm: Se.Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +c: U32, z: Tc.Has, +hc: {Tc.has(m, c) == Some{z} : Maybe<&2, Tc.Has>}) ->
  {Se.see.out(d, m, z) == Se.see.out(d, l, z) : Maybe<&2, Ro.Open>}:
  match z:
    case Tc.Has{_, L.Who.one{}, _}:
      {==}
    case Tc.Has{_, L.Who.two{}, _}:
      {==}
    case Tc.Has{_, L.Who.out{}, None{}}:
      {==}
    case Tc.Has{+n, L.Who.out{}, Some{+r}}:
      Equal.cong(Maybe<&2, Tc.Opn>, Maybe<&2, Ro.Open>, o => I.opened(I.by(Tc.Opn, U32, o, Se.Opn.t), Ro.Item.offer(I.item(d, n))), Tc.opn(m, r), Tc.opn(l, r),
        Se.opn.stays(I.has(cut, r), Tc.opn(m, r), Tc.opn(l, r), turn.opn(l, m, cut, done, t, r), Se.open.some(I.call(m, r), Se.root.open(m, d, g, y, hm, c, r, (%Equal.sym(Maybe<&2, Tc.Has>, Tc.has(m, c), Some{Tc.Has{n, L.Who.out{}, Some{r}}}, hc) : Se.So(Se.is_out(_, r)); Se.true.and(U32.is_eq(r, r), At.eq.refl(r)))))))

def out.pick(b: Bool, n: Maybe<&2, Tc.Has>, +l: L.Link, +m: L.Link, +d: I.Items(), -g: I.Ranks(), -y: I.X, +hm: Se.Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +c: U32, +hc: {Tc.has(m, c) == Tb.pick(Tc.Has, b, None{}, n) : Maybe<&2, Tc.Has>}) ->
  {I.by(Tc.Has, Ro.Open, Tb.pick(Tc.Has, b, None{}, n), z => Se.see.out(d, m, z)) == Tb.pick(Ro.Open, b, None{}, I.by(Tc.Has, Ro.Open, n, z => Se.see.out(d, l, z))) : Maybe<&2, Ro.Open>}:
  match b n:
    case True{} _:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{+z}:
      see.keep(l, m, d, g, y, hm, cut, done, t, c, z, hc)

def out.open.turn(+l: L.Link, +m: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +cut: L.Us(), +done: L.Us(), +t: Turns(l, m, cut, done), +c: U32) ->
  {I.out.open(d, m, c) == Tb.pick(Ro.Open, I.has(done, c), None{}, I.out.open(d, l, c)) : Maybe<&2, Ro.Open>}:
  %Equal.sym(Maybe<&2, Ro.Open>, I.out.open(d, m, c), I.by(Tc.Has, Ro.Open, Tc.has(m, c), z => Se.see.out(d, m, z)), Se.out.open(m, d, g, y, hm, c)) : {_ == Tb.pick(Ro.Open, I.has(done, c), None{}, I.out.open(d, l, c)) : Maybe<&2, Ro.Open>}
  %Equal.sym(Maybe<&2, Ro.Open>, I.out.open(d, l, c), I.by(Tc.Has, Ro.Open, Tc.has(l, c), z => Se.see.out(d, l, z)), Se.out.open(l, d, g, x, hl, c)) :
    {I.by(Tc.Has, Ro.Open, Tc.has(m, c), z => Se.see.out(d, m, z)) == Tb.pick(Ro.Open, I.has(done, c), None{}, _) : Maybe<&2, Ro.Open>}
  %Equal.sym(Maybe<&2, Tc.Has>, Tc.has(m, c), Tb.pick(Tc.Has, I.has(done, c), None{}, Tc.has(l, c)), turn.has(l, m, cut, done, t, c)) :
    {I.by(Tc.Has, Ro.Open, _, z => Se.see.out(d, m, z)) == Tb.pick(Ro.Open, I.has(done, c), None{}, I.by(Tc.Has, Ro.Open, Tc.has(l, c), z => Se.see.out(d, l, z))) : Maybe<&2, Ro.Open>}
  out.pick(I.has(done, c), Tc.has(l, c), l, m, d, g, y, hm, cut, done, t, c, turn.has(l, m, cut, done, t, c))
