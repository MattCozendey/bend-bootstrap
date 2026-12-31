# A call ends with a value, and with it all that was offered for it
# =================================================================
#
# The same as talk_over.bend, but the call that is done can have a new value.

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
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as En
import ./told_sees.bend as Se
import ./died.bend as Di

import ./talks.bend as Ta
import ./view.bend as Vw
import ./evict.bend as Ec
import ./release_run.bend as Rn
import ./look.bend as Lo

import ./talk_steps.bend as Ts

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def every(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Tc.Turns(True{}, l, m, cut, done)) -> Se.Turns(l, m, cut, done):
  match t:
    case Tuple{_, h}:
      h

def side.turn(+l: L.Link, +m: L.Link, -cut: L.Us(), -done: L.Us(), +w: L.Who, t: Tc.Turns(True{}, l, m, cut, done)) -> {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}:
  match t:
    case Tuple{e, _}:
      %En.side.calm(m, w) : {_ == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}
      %En.side.calm(l, w) : {En.calm.at(Tc.calm(m), w) == _ : Tc.CalmSide}
      Equal.cong(Tc.Calm, Tc.CalmSide, z => En.calm.at(z, w), Tc.calm(m), Tc.calm(l), e)

type Over is Data:
  Over{d: I.Items(), l: L.Link, m: L.Link, g: I.Ranks(), x: I.X, y: I.X, cut: L.Us(), c: U32, n: U32, w: L.Who, r: Maybe<&2, U32>, v: L.Who}

def over.know(q: Over) -> Data:
  match q:
    case Over{d, l, m, g, x, y, +cut, c, n, w, r, v}:
      K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2(Se.Parts(l, cut, c), K.P2({Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}, K.P2(Tc.Turns(True{}, l, m, cut, [c]), {L.Who.is_same(w, v) == False{} : Bool})))))

def over.goal(q: Over, +k: U32) -> Data:
  match q:
    case Over{d, l, m, _, _, _, _, _, _, _, _, v}:
      Ta.Same.at(d, l, m, v, k)

def who(m: Maybe<&2, Tc.Has>, w: L.Who) -> Bool:
  match m:
    case Some{Tc.Has{_, v, _}}:
      L.Who.is_same(v, w)
    case None{}:
      False{}

def or.right(a: Bool) -> {(a || False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def no.is(a: Bool, h: So(Bool.not(a))) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def not.of(-a: Bool, h: {a == False{} : Bool}) -> So(Bool.not(a)):
  %Equal.sym(Bool, a, False{}, h) : So(Bool.not(_))
  {==}

def so.self(a: Bool) -> So(Tt.so(a, a)):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# who has the call
def had.at(z: Maybe<&2, L.Call>, -n: U32, -w: L.Who, -r: Maybe<&2, U32>, v: L.Who, h: {I.by(L.Call, Tc.Has, z, Tc.Call.has) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}) ->
  {(I.there(L.Call, z, x => L.Runs.is_at(L.Call.runs(x), v)) || I.there(L.Call, z, x => L.Runs.is_stop(L.Call.runs(x), v))) == who(I.by(L.Call, Tc.Has, z, Tc.Call.has), v) : Bool}:
  match z:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{u}, _, _, _}}:
      or.right(L.Who.is_same(u, v))
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{u}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}}:
      K.none.some(Tc.Has, {False{} == False{} : Bool}, Tc.Has{n, w, r}, h)
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      K.none.some(Tc.Has, {False{} == False{} : Bool}, Tc.Has{n, w, r}, h)
    case None{}:
      K.none.some(Tc.Has, {False{} == False{} : Bool}, Tc.Has{n, w, r}, h)

def had(+l: L.Link, +c: U32, -n: U32, +w: L.Who, -r: Maybe<&2, U32>, +v: L.Who, +h: {Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}) -> {(I.c.at(l, c, v) || I.c.stop(l, c, v)) == L.Who.is_same(w, v) : Bool}:
  Equal.trans(Bool, I.c.at(l, c, v) || I.c.stop(l, c, v), who(Tc.has(l, c), v), L.Who.is_same(w, v), had.at(I.call(l, c), n, w, r, v, h), Equal.cong(Maybe<&2, Tc.Has>, Bool, z => who(z, v), Tc.has(l, c), Some{Tc.Has{n, w, r}}, h))

def part.under(m: Maybe<&2, L.Call>, +c: U32) -> So(Tt.so(Se.is_part(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), c), I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => I.is_at(L.Call.under(x), c)))):
  match m:
    case Some{L.Call{_, _, _, u, _, True{}, _, _, _, _}}:
      so.self(I.is_at(u, c))
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      {==}
    case None{}:
      {==}

# an offer of somebody else is no part of c
def not.cut(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +v: L.Who, +k: U32, +i: U32, +hl: Se.Fine(l, d, g, x), +hp: Se.Parts(l, cut, c), +hc: {Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>},
  +e: {L.Who.is_same(w, v) == False{} : Bool}, +hi: {Se.tick(l, v, k) == Some{i} : Maybe<&2, U32>}) -> {I.has(cut, i) == False{} : Bool}:
  Equal.trans(Bool, I.has(cut, i), Se.is_part(Tc.opn(l, i), c), False{}, Ev.out(j => {I.has(cut, j) == Se.is_part(Tc.opn(l, j), c) : Bool}, hp, i),
    no.is(Se.is_part(Tc.opn(l, i), c), Tt.by(8n, [Tt.F.so{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.so{Tt.F.v{3n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{4n}, Tt.F.v{5n}}}}, Tt.F.v{3n}, Tt.F.so{Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.v{4n}}}, Tt.F.or{Tt.F.v{6n}, Tt.F.v{7n}}}, Tt.F.not{Tt.F.or{Tt.F.v{6n}, Tt.F.v{7n}}}], Tt.F.not{Tt.F.v{0n}}, [Se.is_part(Tc.opn(l, i), c), I.c.open(l, i), I.c.under(l, i, c), I.s.open(l, v, k, i), I.c.from(l, i, v), I.c.ticket(l, i, k), I.c.at(l, c, v), I.c.stop(l, c, v)], Tuple{part.under(I.call(l, i), c), Tuple{Ge.names(l, d, g, x, hl, v, i, k, 0), Tuple{Ec.is.at(Se.tick(l, v, k), i, hi), Tuple{Ge.under(l, d, g, x, hl, v, i, c, 0), Tuple{not.of(I.c.at(l, c, v) || I.c.stop(l, c, v), Equal.trans(Bool, I.c.at(l, c, v) || I.c.stop(l, c, v), L.Who.is_same(w, v), False{}, had(l, c, n, w, r, v, hc), e)), Unit{}}}}}}, Unit{}, {==})))

def cut.none(a: Maybe<&2, U32>, -A: Data, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +v: L.Who, +k: U32, +hl: Se.Fine(l, d, g, x), +hp: Se.Parts(l, cut, c), +hc: {Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>},
  +e: {L.Who.is_same(w, v) == False{} : Bool}, +ea: {Se.tick(l, v, k) == a : Maybe<&2, U32>}, -f: Tc.Opn -> Maybe<&2, A>) -> {Se.cut.at(A, a, l, cut, f) == Se.by.tick(A, a, l, f) : Maybe<&2, A>}:
  match a:
    case None{}:
      {==}
    case Some{+i}:
      %Equal.sym(Bool, I.has(cut, i), False{}, not.cut(l, d, g, x, cut, c, n, w, r, v, k, i, hl, hp, hc, e, ea)) : {Tb.pick(A, _, None{}, Se.of.call(A, l, i, f)) == Se.of.call(A, l, i, f) : Maybe<&2, A>}
      {==}

# the call c is nothing for v
def pick.one(-A: Data, b: Bool, +c: U32, +k: U32, -f: U32 -> Maybe<&2, A>, e: {U32.is_eq(c, k) == b : Bool}, h: {f(c) == None{} : Maybe<&2, A>}) -> {Tb.pick(A, b, None{}, f(k)) == f(k) : Maybe<&2, A>}:
  match b:
    case True{}:
      %Q.eq.of(c, k, e) : {None{} == f(_) : Maybe<&2, A>}
      Equal.sym(Maybe<&2, A>, f(c), None{}, h)
    case False{}:
      {==}

def pick.this(-A: Data, +c: U32, +k: U32, -u: Maybe<&2, A>, -f: U32 -> Maybe<&2, A>, h: {f(c) == None{} : Maybe<&2, A>}, e: {u == Tb.pick(A, I.has([c], k), None{}, f(k)) : Maybe<&2, A>}) -> {u == f(k) : Maybe<&2, A>}:
  Equal.trans(Maybe<&2, A>, u, Tb.pick(A, I.has([c], k), None{}, f(k)), f(k), e, (%At.or.false(U32.is_eq(c, k)) : {Tb.pick(A, _, None{}, f(k)) == f(k) : Maybe<&2, A>}; pick.one(A, U32.is_eq(c, k), c, k, f, {==}, h)))

def work.none(+d: I.Items(), +l: L.Link, +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +v: L.Who, +hc: {Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}, +e: {L.Who.is_same(w, v) == False{} : Bool}) -> {I.role.work(d, l, v, c) == None{} : Maybe<&2, Pa.Offer>}:
  Equal.trans(Maybe<&2, Pa.Offer>, I.role.work(d, l, v, c), I.by(Tc.Has, Pa.Offer, Tc.has(l, c), z => Se.see.work(d, v, z)), None{}, Se.role.work(d, l, v, c),
    (%Equal.sym(Maybe<&2, Tc.Has>, Tc.has(l, c), Some{Tc.Has{n, w, r}}, hc) : {I.by(Tc.Has, Pa.Offer, _, z => Se.see.work(d, v, z)) == None{} : Maybe<&2, Pa.Offer>};
      %Equal.sym(Bool, L.Who.is_same(w, v), False{}, e) : {Bool.pick(Maybe<&2, Pa.Offer>, _, Ro.Item.offer(I.item(d, n)), None{}) == None{} : Maybe<&2, Pa.Offer>}; {==}))

def out.none(+d: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +hl: Se.Fine(l, d, g, x), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +hc: {Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}) -> {I.out.open(d, l, c) == None{} : Maybe<&2, Ro.Open>}:
  Equal.trans(Maybe<&2, Ro.Open>, I.out.open(d, l, c), I.by(Tc.Has, Ro.Open, Tc.has(l, c), z => Se.see.out(d, l, z)), None{}, Se.out.open(l, d, g, x, hl, c),
    (%Equal.sym(Maybe<&2, Tc.Has>, Tc.has(l, c), Some{Tc.Has{n, w, r}}, hc) : {I.by(Tc.Has, Ro.Open, _, z => Se.see.out(d, l, z)) == None{} : Maybe<&2, Ro.Open>};
      %Equal.sym(Bool, L.Who.is_same(w, L.Who.out{}), False{}, e) : {Bool.pick(Maybe<&2, Ro.Open>, _, I.opened(Se.see.ticket(l, r), Ro.Item.offer(I.item(d, n))), None{}) == None{} : Maybe<&2, Ro.Open>}; {==}))

def over.role(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +v: L.Who, +k: U32, +h: over.know(Over{d, l, m, g, x, y, cut, c, n, w, r, v})) -> {Ta.role4(d, m, v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  match h:
    case Tuple{+hl, Tuple{+hm, Tuple{+hp, Tuple{+hc, Tuple{+t, +e}}}}}:
      +s = {side.turn(l, m, cut, [c], v, t) : {Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}
      +u = {every(l, m, cut, [c], t) : Se.Turns(l, m, cut, [c])}
      Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k), Ta.got.calm(d, l, m, v, k, s), Ta.sent.calm(d, l, m, v, k, s),
        Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, v, k), Se.cut.at(Ro.Open, Se.tick(l, v, k), l, cut, z => Se.see.open(d, z)), I.role.open(d, l, v, k), Se.role.open.turn(l, m, d, g, x, y, hl, hm, cut, [c], u, v, k),
          Equal.trans(Maybe<&2, Ro.Open>, Se.cut.at(Ro.Open, Se.tick(l, v, k), l, cut, z => Se.see.open(d, z)), Se.by.tick(Ro.Open, Se.tick(l, v, k), l, z => Se.see.open(d, z)), I.role.open(d, l, v, k), cut.none(Se.tick(l, v, k), Ro.Open, l, d, g, x, cut, c, n, w, r, v, k, hl, hp, hc, e, {==}, z => Se.see.open(d, z)),
            Equal.sym(Maybe<&2, Ro.Open>, I.role.open(d, l, v, k), Se.by.tick(Ro.Open, Se.tick(l, v, k), l, z => Se.see.open(d, z)), Se.role.open(l, d, g, x, hl, v, k)))),
        pick.this(Pa.Offer, c, k, I.role.work(d, m, v, k), z => I.role.work(d, l, v, z), work.none(d, l, c, n, w, r, v, hc, e), Se.role.work.turn(l, m, d, cut, [c], u, v, k)))

def over.out(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +k: U32, +h: over.know(Over{d, l, m, g, x, y, cut, c, n, w, r, L.Who.out{}})) -> {Ta.out4(d, m, k) == Ta.out4(d, l, k) : Ta.Four}:
  match h:
    case Tuple{+hl, Tuple{+hm, Tuple{+hp, Tuple{+hc, Tuple{+t, +e}}}}}:
      +v = {L.Who.out{} : L.Who}
      +s = {side.turn(l, m, cut, [c], v, t) : {Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}
      +u = {every(l, m, cut, [c], t) : Se.Turns(l, m, cut, [c])}
      Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), I.out.work(d, l, k), Ta.sent.calm(d, l, m, v, k, s), Ta.got.calm(d, l, m, v, k, s),
        pick.this(Ro.Open, c, k, I.out.open(d, m, k), z => I.out.open(d, l, z), out.none(d, l, g, x, hl, c, n, w, r, hc, e), Se.out.open.turn(l, m, d, g, x, y, hl, hm, cut, [c], u, k)),
        Equal.trans(Maybe<&2, Pa.Offer>, I.out.work(d, m, k), Se.cut.at(Pa.Offer, Se.tick(l, v, k), l, cut, z => Se.see.offer(d, z)), I.out.work(d, l, k), Se.out.work.turn(l, m, d, g, x, y, hl, hm, cut, [c], u, k),
          Equal.trans(Maybe<&2, Pa.Offer>, Se.cut.at(Pa.Offer, Se.tick(l, v, k), l, cut, z => Se.see.offer(d, z)), Se.by.tick(Pa.Offer, Se.tick(l, v, k), l, z => Se.see.offer(d, z)), I.out.work(d, l, k), cut.none(Se.tick(l, v, k), Pa.Offer, l, d, g, x, cut, c, n, w, r, v, k, hl, hp, hc, e, {==}, z => Se.see.offer(d, z)),
            Equal.sym(Maybe<&2, Pa.Offer>, I.out.work(d, l, k), Se.by.tick(Pa.Offer, Se.tick(l, v, k), l, z => Se.see.offer(d, z)), Se.out.work(l, d, g, x, hl, k)))))

def over.each(+q: Over, +h: over.know(q), +k: U32) -> over.goal(q, k):
  match q:
    case Over{+d, +l, +m, +g, +x, +y, +cut, +c, +n, +w, +r, L.Who.one{}}:
      over.role(d, l, m, g, x, y, cut, c, n, w, r, L.Who.one{}, k, h)
    case Over{+d, +l, +m, +g, +x, +y, +cut, +c, +n, +w, +r, L.Who.two{}}:
      over.role(d, l, m, g, x, y, cut, c, n, w, r, L.Who.two{}, k, h)
    case Over{+d, +l, +m, +g, +x, +y, +cut, +c, +n, +w, +r, L.Who.out{}}:
      over.out(d, l, m, g, x, y, cut, c, n, w, r, k, h)

def over.if(b: Bool, +d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +v: L.Who, +h: K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2(Se.Parts(l, cut, c), K.P2({Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}, Tc.Turns(True{}, l, m, cut, [c]))))), +e: {L.Who.is_same(w, v) == b : Bool}) -> W.Unless(b, Ev.Every(k => Ta.Same.at(d, l, m, v, k))):
  match b h:
    case True{} _:
      Unit{}
    case False{} Tuple{+hl, Tuple{+hm, Tuple{+hp, Tuple{+hc, +t}}}}:
      Ev.in(~Over, ~over.know, ~over.goal, ~over.each, Over{d, l, m, g, x, y, cut, c, n, w, r, v}, Tuple{hl, Tuple{hm, Tuple{hp, Tuple{hc, Tuple{t, e}}}}})

# LAW: the others see nothing of it
def others.over(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +h: K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2(Se.Parts(l, cut, c), K.P2({Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}, Tc.Turns(True{}, l, m, cut, [c])))))) -> Ta.Others(d, l, m, w):
  W.Three{over.if(L.Who.is_same(w, L.Who.one{}), d, l, m, g, x, y, cut, c, n, w, r, L.Who.one{}, h, {==}), over.if(L.Who.is_same(w, L.Who.two{}), d, l, m, g, x, y, cut, c, n, w, r, L.Who.two{}, h, {==}), over.if(L.Who.is_same(w, L.Who.out{}), d, l, m, g, x, y, cut, c, n, w, r, L.Who.out{}, h, {==})}

# LAW: what the role w sees
def own.over(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +k: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hp: Se.Parts(l, cut, c), +t: Tc.Turns(True{}, l, m, cut, [c])) ->
  {Ta.role4(d, m, w, k) == Ta.Four{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), Op.left(I.role.open(d, l, w, k), c), Tb.pick(Pa.Offer, I.has([c], k), None{}, I.role.work(d, l, w, k))} : Ta.Four}:
  +s = {side.turn(l, m, cut, [c], w, t) : {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}}
  +u = {every(l, m, cut, [c], t) : Se.Turns(l, m, cut, [c])}
  Ta.four.eq(I.role.got(d, m, w, k), I.role.got(d, l, w, k), I.role.sent(d, m, w, k), I.role.sent(d, l, w, k), I.role.open(d, m, w, k), Op.left(I.role.open(d, l, w, k), c), I.role.work(d, m, w, k), Tb.pick(Pa.Offer, I.has([c], k), None{}, I.role.work(d, l, w, k)), Ta.got.calm(d, l, m, w, k, s), Ta.sent.calm(d, l, m, w, k, s),
    Se.role.open.over(l, m, d, g, x, y, hl, hm, cut, [c], u, c, hp, w, k), Se.role.work.turn(l, m, d, cut, [c], u, w, k))
