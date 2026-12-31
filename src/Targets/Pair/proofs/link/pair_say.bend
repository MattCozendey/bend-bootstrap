# The message to the outside
# ==========================
#
# The part Say of pair_parts.bend: the message is right in the heap without the bodies that go, and the state is one between two steps again.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./evict.bend as Ec
import ./release_run.bend as Rn
import ./rows.bend as R
import ./row_start.bend as Rw
import ./line.bend as Ln
import ./row_go.bend as Rg
import ./notes.bend as Nn
import ./entries.bend as Et
import ./message_make.bend as Me
import ./message_end.bend as Mz
import ./wake.bend as Wa
import ./rest_word.bend as Lt
import ./stuck.bend as Sk
import ./left.bend as Gs
import ./words.bend as Wo
import ./alike.bend as Al
import ./look.bend as Lo
import ./out_law.bend as Ol
import ./supply.bend as Su9
import ./pair_parts.bend as Pp9
import ./pair_heap.bend as Ph9
import ./pair_state.bend as Ps9
import ./pair_look.bend as Pl9
import ./pair_free.bend as Pr9
import ./dues.bend as Du9
import ./sizes.bend as Sz9
import ./pair_fit.bend as Pf9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def MB() -> Data:
  Maybe<&2, T.Bytes()>

def Reqs() -> Data:
  List<&2, T.Bytes()>

def Spoken() -> Data:
  Maybe<&2, Ro.Say<L.Body>>

# What role one and the outside say of the requests
# -------------------------------------------------

def bit(a: Bool, b: Bool, c: Bool) -> Bool:
  a && Bool.not(b) && Bool.not(c)

def bit.of(+l: L.Link) -> Bool:
  bit(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), I.s.runs(l, L.Who.one{}), I.s.word(l, L.Who.one{}))

def word.eq(+l: L.Link, +m: L.Link, +s: Pl9.Same(l, m, L.Who.one{})) -> {I.s.word(m, L.Who.one{}) == I.s.word(l, L.Who.one{}) : Bool}:
  Equal.cong(Spoken(), Bool, z => Maybe.is_some(&2, Ro.Say<L.Body>, z), L.Side.user(L.Link.side(m, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), Pl9.user.eq(l, m, L.Who.one{}, s))

def bit.eq(+l: L.Link, +m: L.Link, +s: Pl9.Same(l, m, L.Who.one{})) -> {bit.of(m) == bit.of(l) : Bool}:
  %Equal.sym(Bool, I.is_user(L.Side.wait(L.Link.side(m, L.Who.one{}))), I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), Pl9.asks.eq(l, m, L.Who.one{}, s)) : {bit(_, I.s.runs(m, L.Who.one{}), I.s.word(m, L.Who.one{})) == bit.of(l) : Bool}
  %Equal.sym(Bool, I.s.runs(m, L.Who.one{}), I.s.runs(l, L.Who.one{}), Pl9.runs.eq(l, m, L.Who.one{}, s)) : {bit(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), _, I.s.word(m, L.Who.one{})) == bit.of(l) : Bool}
  %Equal.sym(Bool, I.s.word(m, L.Who.one{}), I.s.word(l, L.Who.one{}), word.eq(l, m, s)) : {bit(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), I.s.runs(l, L.Who.one{}), _) == bit.of(l) : Bool}
  {==}

def hears(b: Bool, a: Ro.Wait, +t: Ro.Wait) -> Bool:
  Tt.same(b, I.Wait.is_asking(t)) && Tt.so(I.Wait.is_asking(t), Tt.same(I.Wait.is_begin(a), I.Wait.is_begin(t)))

def quiet(b: Bool, -a: Ro.Wait, +u: Ro.Wait, h: So(hears(b, a, Ro.Wait.none{})), e: {I.Wait.is_asking(u) == False{} : Bool}) -> So(hears(b, a, u)):
  %Equal.sym(Bool, I.Wait.is_asking(u), False{}, e) : So(Tt.same(b, _) && Tt.so(_, Tt.same(I.Wait.is_begin(a), I.Wait.is_begin(u))))
  h

# a: the talk of role one, v: that of the outside after its message
def Knows(+l: L.Link, -a: Ro.Talk, -v: Ro.Talk) -> Data:
  K.P2(So(hears(bit.of(l), W.wait(a), W.wait(v))), K.P2({W.asked(a) == W.asked(v) : Reqs()}, {W.rest(a) == W.rest(v) : Reqs()}))

def rests.no(b: Bool, -x: Bool, -as: Reqs(), -ts: Reqs(), e: {b == False{} : Bool}, h: W.Rests(b && x, as, ts)) -> {as == ts : Reqs()}:
  match b e h:
    case True{} e _:
      K.ft({as == ts : Reqs()}, e)
    case False{} _ h:
      h

# the talk after the message says the same of the requests as the one before
def Even(-t: Ro.Talk, -v: Ro.Talk) -> Data:
  K.P2({W.wait(v) == W.wait(t) : Ro.Wait}, K.P2({W.rest(v) == W.rest(t) : Reqs()}, {W.asked(v) == W.asked(t) : Reqs()}))

def Frame.wait(x: Nn.Frame) -> Ro.Wait:
  match x:
    case Nn.Frame{_, w, _, _}:
      w

def Frame.rest(x: Nn.Frame) -> Reqs():
  match x:
    case Nn.Frame{_, _, r, _}:
      r

def frame.wait(t: Ro.Talk) -> {Frame.wait(Nn.frame(t)) == W.wait(t) : Ro.Wait}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def frame.rest(t: Ro.Talk) -> {Frame.rest(Nn.frame(t)) == W.rest(t) : Reqs()}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def even(+t: Ro.Talk, +v: Ro.Talk, +k: Nn.Kin(t, v)) -> Even(t, v):
  Tuple{(%frame.wait(v) : {_ == W.wait(t) : Ro.Wait}; %frame.wait(t) : {Frame.wait(Nn.frame(v)) == _ : Ro.Wait}; Equal.cong(Nn.Frame, Ro.Wait, z => Frame.wait(z), Nn.frame(v), Nn.frame(t), k)),
    Tuple{(%frame.rest(v) : {_ == W.rest(t) : Reqs()}; %frame.rest(t) : {Frame.rest(Nn.frame(v)) == _ : Reqs()}; Equal.cong(Nn.Frame, Reqs(), z => Frame.rest(z), Nn.frame(v), Nn.frame(t), k)),
      (%Ol.frame.asked(v) : {_ == W.asked(t) : Reqs()}; %Ol.frame.asked(t) : {Ol.Frame.asked(Nn.frame(v)) == _ : Reqs()}; Ol.kin.asked(t, v, k))}}

def last.asked(t: Ro.Talk, -x: Ro.Wait, -as: Reqs()) -> {W.asked(Ol.with.last(t, x, as)) == as : Reqs()}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def last.rest(t: Ro.Talk, -x: Ro.Wait, -as: Reqs()) -> {W.rest(Ol.with.last(t, x, as)) == W.rest(t) : Reqs()}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def last.wait(t: Ro.Talk, -x: Ro.Wait, -as: Reqs()) -> {W.wait(Ol.with.last(t, x, as)) == x : Ro.Wait}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# no request: the outside waits for an answer, or for nothing
def none.knows(on: Maybe<&2, L.Us()>, +l: L.Link, +c: L.Dict(T.Bytes()), +a: Ro.Talk, +v: Ro.Talk, hw: {W.wait(v) == Ro.Wait.none{} : Ro.Wait}, h: So(hears(bit.of(l), W.wait(a), Ro.Wait.none{})), ha: {W.asked(a) == W.asked(v) : Reqs()}, hr: {W.rest(a) == W.rest(v) : Reqs()}) -> Knows(l, a, Ol.close(None{}, on, c, v)):
  match on:
    case None{}:
      Tuple{(%Equal.sym(Ro.Wait, W.wait(v), Ro.Wait.none{}, hw) : So(hears(bit.of(l), W.wait(a), _)); h), Tuple{ha, hr}}
    case Some{+cs}:
      +x = {Ro.Wait.any{Ro.Waits.of(cs, W.open(v))} : Ro.Wait}
      Tuple{(%Equal.sym(Ro.Wait, W.wait(Ol.with.last(v, x, W.asked(v))), x, last.wait(v, x, W.asked(v))) : So(hears(bit.of(l), W.wait(a), _)); quiet(bit.of(l), W.wait(a), x, h, {==})),
        Tuple{Equal.trans(Reqs(), W.asked(a), W.asked(v), W.asked(Ol.with.last(v, x, W.asked(v))), ha, Equal.sym(Reqs(), W.asked(Ol.with.last(v, x, W.asked(v))), W.asked(v), last.asked(v, x, W.asked(v)))),
          Equal.trans(Reqs(), W.rest(a), W.rest(v), W.rest(Ol.with.last(v, x, W.asked(v))), hr, Equal.sym(Reqs(), W.rest(Ol.with.last(v, x, W.asked(v))), W.rest(v), last.rest(v, x, W.asked(v))))}}

def some.knows(+on: Maybe<&2, L.Us()>, +l: L.Link, +c: L.Dict(T.Bytes()), +a: Ro.Talk, +v: Ro.Talk, +n: U32, +size: Nat, +q: T.Bytes(), +hq: {Et.at(c, U32.to_nat(n), size) == Some{q} : MB()}, hw: {W.wait(a) == Ro.Wait.response{} : Ro.Wait}, hb: So(bit.of(l)), ha: {W.asked(a) == List.append(&2, T.Bytes(), W.asked(v), [q]) : Reqs()}, hr: {W.rest(a) == W.rest(v) : Reqs()}) -> Knows(l, a, Ol.close(Some{L.Body{n, size}}, on, c, v)):
  +as = {List.append(&2, T.Bytes(), W.asked(v), [q]) : Reqs()}
  +u = {Ol.with.last(v, Ro.Wait.response{}, as) : Ro.Talk}
  %Equal.sym(MB(), Et.at(c, U32.to_nat(n), size), Some{q}, hq) : Knows(l, a, Ol.with.last(v, Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(v), [Maybe.default(&2, T.Bytes(), _, Nil{})])))
  Tuple{(%Equal.sym(Ro.Wait, W.wait(u), Ro.Wait.response{}, last.wait(v, Ro.Wait.response{}, as)) : So(hears(bit.of(l), W.wait(a), _)); %Equal.sym(Ro.Wait, W.wait(a), Ro.Wait.response{}, hw) : So(hears(bit.of(l), _, Ro.Wait.response{})); %Equal.sym(Bool, bit.of(l), True{}, hb) : So(hears(_, Ro.Wait.response{}, Ro.Wait.response{})); {==}),
    Tuple{Equal.trans(Reqs(), W.asked(a), as, W.asked(u), ha, Equal.sym(Reqs(), W.asked(u), as, last.asked(v, Ro.Wait.response{}, as))), Equal.trans(Reqs(), W.rest(a), W.rest(v), W.rest(u), hr, Equal.sym(Reqs(), W.rest(u), W.rest(v), last.rest(v, Ro.Wait.response{}, as)))}}

def bit.yes(+l: L.Link, hw: {L.Side.wait(L.Link.side(l, L.Who.one{})) == L.Wait.user{} : L.Wait}, hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, hu: {I.s.word(l, L.Who.one{}) == False{} : Bool}) -> So(bit.of(l)):
  %Equal.sym(L.Wait, L.Side.wait(L.Link.side(l, L.Who.one{})), L.Wait.user{}, hw) : So(bit(I.is_user(_), I.s.runs(l, L.Who.one{}), I.s.word(l, L.Who.one{})))
  %Equal.sym(Bool, I.s.runs(l, L.Who.one{}), False{}, hr) : So(bit(True{}, _, I.s.word(l, L.Who.one{})))
  %Equal.sym(Bool, I.s.word(l, L.Who.one{}), False{}, hu) : So(bit(True{}, False{}, _))
  {==}

# the bytes c have the request, too
def Has(ask: Maybe<&2, L.Body>, -b: L.Dict(T.Bytes()), -c: L.Dict(T.Bytes())) -> Data:
  match ask:
    case None{}:
      Unit
    case Some{L.Body{+n, _}}:
      {Tr.Tree.get(~T.Bytes(), c, n) == Tr.Tree.get(~T.Bytes(), b, n) : MB()}

def at.is(+b: L.Dict(T.Bytes()), +c: L.Dict(T.Bytes()), +n: U32, +size: Nat, +q: T.Bytes(), e: {Tr.Tree.get(~T.Bytes(), c, n) == Tr.Tree.get(~T.Bytes(), b, n) : MB()}, h: {Ro.Bytes.exact(Tr.Tree.get(~T.Bytes(), b, n), size) == Some{q} : MB()}) -> {Et.at(c, U32.to_nat(n), size) == Some{q} : MB()}:
  %Equal.sym(U32, U32.from_nat(U32.to_nat(n)), n, Na.from.to(n)) : {Ro.Bytes.exact(Tr.Tree.get(~T.Bytes(), c, _), size) == Some{q} : MB()}
  %Equal.sym(MB(), Tr.Tree.get(~T.Bytes(), c, n), Tr.Tree.get(~T.Bytes(), b, n), e) : {Ro.Bytes.exact(_, size) == Some{q} : MB()}
  h

def gives.is(r: Ro.Run, +as: Reqs(), -q: T.Bytes(), -ns: List<&2, Nat>, h: Ps9.Gives(r, as, q, ns)) -> Ol.Gives(r, as, q, ns):
  match r h:
    case Ro.Run{_, _, _, _} h:
      h

# the fixed parts, for a link l with the heap (names, b)
def fix(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes()), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks()) -> R.Fix:
  R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, b}

# Ps.Owes as a value that can be used again
def Owed(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +b: L.Dict(T.Bytes()), +a: Ro.Talk, ask: Maybe<&2, L.Body>) -> Data:
  match ask:
    case None{}:
      W.Asked(l, a, t)
    case Some{L.Body{+n, +size}}:
      Sigma<&2, &2, T.Bytes(), q => Sigma<&2, &2, List<&2, Nat>, ns => K.P2({main == True{} : Bool}, K.P2({Ro.Bytes.exact(Tr.Tree.get(~T.Bytes(), b, n), size) == Some{q} : MB()},
        K.P2(Ps9.Gives(r, W.asked(t), q, ns), K.P2({W.asked(a) == List.append(&2, T.Bytes(), W.asked(t), [q]) : Reqs()}, K.P2({W.rest(a) == W.rest(t) : Reqs()},
          K.P2({W.wait(a) == Ro.Wait.response{} : Ro.Wait}, K.P2({L.Side.wait(L.Link.side(l, L.Who.one{})) == L.Wait.user{} : L.Wait}, K.P2({I.s.runs(l, L.Who.one{}) == False{} : Bool}, {I.s.word(l, L.Who.one{}) == False{} : Bool}))))))))>>

def owed(ask: Maybe<&2, L.Body>, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes()), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, h: Ps9.Owes(fix(r, main, ns, t, l, names, b, d, g, z, o), a, ask)) -> Owed(r, main, t, l, b, a, ask):
  match ask h:
    case None{} h:
      h
    case Some{L.Body{+n, +size}} Tuple{q, Tuple{ns, h}}:
      Tuple{q, Tuple{ns, h}}

def asks(ask: Maybe<&2, L.Body>, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes()), +c: L.Dict(T.Bytes()), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, h: Has(ask, b, c), ho: Owed(r, main, t, l, b, a, ask)) -> Ol.Asks(ask, r, main, c, W.asked(t)):
  match ask h ho:
    case None{} _ _:
      Unit{}
    case Some{L.Body{+n, +size}} h Tuple{+q, Tuple{+ns, Tuple{hm, Tuple{hb, Tuple{hg, _}}}}}:
      Tuple{hm, Tuple{q, Tuple{ns, Tuple{at.is(b, c, n, size, q, h, hb), gives.is(r, W.asked(t), q, ns, hg)}}}}

def knows(ask: Maybe<&2, L.Body>, +on: Maybe<&2, L.Us()>, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes()), +c: L.Dict(T.Bytes()), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, +v: Ro.Talk,
  +hw: {W.wait(t) == Ro.Wait.none{} : Ro.Wait}, +hu: {I.s.word(l, L.Who.one{}) == False{} : Bool}, +k: Even(t, v), h: Has(ask, b, c), ho: Owed(r, main, t, l, b, a, ask)) -> Knows(l, a, Ol.close(ask, on, c, v)):
  match ask k h ho:
    case None{} Tuple{+kw, Tuple{+kr, +ka}} _ Tuple{x, Tuple{y, Tuple{_, u}}}:
      none.knows(on, l, c, a, v, Equal.trans(Ro.Wait, W.wait(v), W.wait(t), Ro.Wait.none{}, kw, hw), (%hw : So(hears(bit.of(l), W.wait(a), _)); x), Equal.trans(Reqs(), W.asked(a), W.asked(t), W.asked(v), y, Equal.sym(Reqs(), W.asked(v), W.asked(t), ka)),
        Equal.trans(Reqs(), W.rest(a), W.rest(t), W.rest(v), rests.no(I.s.word(l, L.Who.one{}), Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t), hu, u), Equal.sym(Reqs(), W.rest(v), W.rest(t), kr)))
    case Some{L.Body{+n, +size}} Tuple{+kw, Tuple{+kr, +ka}} h Tuple{+q, Tuple{_, Tuple{_, Tuple{hb, Tuple{_, Tuple{ha, Tuple{hr, Tuple{wa, Tuple{ws, Tuple{ru, wo}}}}}}}}}}:
      some.knows(on, l, c, a, v, n, size, q, at.is(b, c, n, size, q, h, hb), wa, bit.yes(l, ws, ru, wo), (%Equal.sym(Reqs(), W.asked(v), W.asked(t), ka) : {W.asked(a) == List.append(&2, T.Bytes(), _, [q]) : Reqs()}; ha), Equal.trans(Reqs(), W.rest(a), W.rest(t), W.rest(v), hr, Equal.sym(Reqs(), W.rest(v), W.rest(t), kr)))

def knows.asked(+l: L.Link, +m: L.Link, +a: Ro.Talk, +v: Ro.Talk, +s: Pl9.Same(l, m, L.Who.one{}), +hu: {I.s.word(l, L.Who.one{}) == False{} : Bool}, ha: {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}, k: Knows(l, a, v)) -> W.Asked(m, a, v):
  match k:
    case Tuple{x, Tuple{y, z}}:
      Tuple{(%Equal.sym(Bool, bit.of(m), bit.of(l), bit.eq(l, m, s)) : So(hears(_, W.wait(a), W.wait(v))); x), Tuple{y, Tuple{ha,
        (%Equal.sym(Bool, I.s.word(m, L.Who.one{}), False{}, Equal.trans(Bool, I.s.word(m, L.Who.one{}), I.s.word(l, L.Who.one{}), False{}, word.eq(l, m, s), hu)) : W.Rests(_ && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(v)); z)}}}

# What the link keeps
# -------------------

def Left.main(x: Gs.Left) -> Bool:
  match x:
    case Gs.Left{a, _, _, _, _, _}:
      a

def Left.cap(x: Gs.Left) -> Nat:
  match x:
    case Gs.Left{_, a, _, _, _, _}:
      a

def Left.gone(x: Gs.Left) -> L.Us():
  match x:
    case Gs.Left{_, _, _, _, _, a}:
      a

def main.see(l: L.Link) -> {Left.main(Gs.left(l)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cap.see(l: L.Link) -> {Left.cap(Gs.left(l)) == L.Link.cap(l) : Nat}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def gone.see(l: L.Link) -> {Left.gone(Gs.left(l)) == L.Link.gone(l) : L.Us()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def said.see(l: L.Link) -> K.P2({Left.main(Ol.said.left(Gs.left(l))) == L.Link.main(l) : Bool}, K.P2({Left.cap(Ol.said.left(Gs.left(l))) == L.Link.cap(l) : Nat}, K.P2({Left.gone(Ol.said.left(Gs.left(l))) == L.Link.gone(l) : L.Us()}, {Ol.Left.ask(Ol.said.left(Gs.left(l))) == None{} : Maybe<&2, L.Body>}))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

# l: the link of the row, m: that of the message
def Goes(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2({L.Link.cap(m) == L.Link.cap(l) : Nat}, K.P2({L.Link.gone(m) == L.Link.gone(l) : L.Us()}, {L.Link.ask(m) == None{} : Maybe<&2, L.Body>})))

def goes.of(+l: L.Link, +m: L.Link, +e: {Gs.left(m) == Ol.said.left(Gs.left(l)) : Gs.Left}, s: K.P2({Left.main(Ol.said.left(Gs.left(l))) == L.Link.main(l) : Bool}, K.P2({Left.cap(Ol.said.left(Gs.left(l))) == L.Link.cap(l) : Nat}, K.P2({Left.gone(Ol.said.left(Gs.left(l))) == L.Link.gone(l) : L.Us()}, {Ol.Left.ask(Ol.said.left(Gs.left(l))) == None{} : Maybe<&2, L.Body>})))) -> Goes(l, m):
  match s:
    case Tuple{a, Tuple{b, Tuple{c, d}}}:
      Tuple{(%main.see(m) : {_ == L.Link.main(l) : Bool}; %Equal.sym(Gs.Left, Gs.left(m), Ol.said.left(Gs.left(l)), e) : {Left.main(_) == L.Link.main(l) : Bool}; a), Tuple{(%cap.see(m) : {_ == L.Link.cap(l) : Nat}; %Equal.sym(Gs.Left, Gs.left(m), Ol.said.left(Gs.left(l)), e) : {Left.cap(_) == L.Link.cap(l) : Nat}; b),
        Tuple{(%gone.see(m) : {_ == L.Link.gone(l) : L.Us()}; %Equal.sym(Gs.Left, Gs.left(m), Ol.said.left(Gs.left(l)), e) : {Left.gone(_) == L.Link.gone(l) : L.Us()}; c), (%Ol.ask.see(m) : {_ == None{} : Maybe<&2, L.Body>}; %Equal.sym(Gs.Left, Gs.left(m), Ol.said.left(Gs.left(l)), e) : {Ol.Left.ask(_) == None{} : Maybe<&2, L.Body>}; d)}}}

def goes.main(-l: L.Link, -m: L.Link, h: Goes(l, m)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  match h:
    case Tuple{a, _}:
      a

def goes.cap(-l: L.Link, -m: L.Link, h: Goes(l, m)) -> {L.Link.cap(m) == L.Link.cap(l) : Nat}:
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def goes.gone(-l: L.Link, -m: L.Link, h: Goes(l, m)) -> {L.Link.gone(m) == L.Link.gone(l) : L.Us()}:
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def goes.ask(-l: L.Link, -m: L.Link, h: Goes(l, m)) -> {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, a}}}:
      a

def stays.gone(+l: L.Link, +m: L.Link, e: Ol.Stays(l, m)) -> {L.Link.gone(m) == L.Link.gone(l) : L.Us()}:
  %gone.see(m) : {_ == L.Link.gone(l) : L.Us()}
  %gone.see(l) : {Left.gone(Gs.left(m)) == _ : L.Us()}
  Equal.cong(Gs.Left, L.Us(), z => Left.gone(z), Gs.left(m), Gs.left(l), e)

def gave.few(-l: L.Link, -m: L.Link, -ks: L.Us(), h: Ec.Gave(l, m, L.Who.out{}, ks)) -> Rn.Fewer(l, m):
  match h:
    case Tuple{_, Tuple{_, f}}:
      f

def Calm.main(c: Tc.Calm) -> Bool:
  match c:
    case Tc.Calm{a, _, _, _, _, _, _, _, _, _, _}:
      a

def Calm.cap(c: Tc.Calm) -> Nat:
  match c:
    case Tc.Calm{_, a, _, _, _, _, _, _, _, _, _}:
      a

def calm.main(l: L.Link) -> {Calm.main(R.aside(Tc.calm(l), L.Who.out{})) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def calm.cap(l: L.Link) -> {Calm.cap(R.aside(Tc.calm(l), L.Who.out{})) == L.Link.cap(l) : Nat}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def Row(+l: L.Link, +m: L.Link) -> Data:
  K.P2({R.aside(Tc.calm(m), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}, R.Awake(m, L.Who.out{}))

def row.fst(-l: L.Link, -m: L.Link, h: Row(l, m)) -> {R.aside(Tc.calm(m), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}:
  match h:
    case Tuple{a, _}:
      a

def row.snd(-l: L.Link, -m: L.Link, h: Row(l, m)) -> R.Awake(m, L.Who.out{}):
  match h:
    case Tuple{_, a}:
      a

def row.main(+l: L.Link, +m: L.Link, +e: {R.aside(Tc.calm(m), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %calm.main(m) : {_ == L.Link.main(l) : Bool}
  %calm.main(l) : {Calm.main(R.aside(Tc.calm(m), L.Who.out{})) == _ : Bool}
  Equal.cong(Tc.Calm, Bool, z => Calm.main(z), R.aside(Tc.calm(m), L.Who.out{}), R.aside(Tc.calm(l), L.Who.out{}), e)

def row.cap(+l: L.Link, +m: L.Link, +e: {R.aside(Tc.calm(m), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}) -> {L.Link.cap(m) == L.Link.cap(l) : Nat}:
  %calm.cap(m) : {_ == L.Link.cap(l) : Nat}
  %calm.cap(l) : {Calm.cap(R.aside(Tc.calm(m), L.Who.out{})) == _ : Nat}
  Equal.cong(Tc.Calm, Nat, z => Calm.cap(z), R.aside(Tc.calm(m), L.Who.out{}), R.aside(Tc.calm(l), L.Who.out{}), e)

# The dues
# --------

def small.of(all: Ro.Due, one: Ro.Due, +cap: Nat, +l: L.Link, +m: L.Link, +ec: {L.Link.cap(m) == L.Link.cap(l) : Nat}, +s: Pl9.Same(l, m, L.Who.one{}), +ha: {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}, h: Ps9.Small.of(all, one, cap, l)) -> Ps9.Small.of(all, one, cap, m):
  match all one h:
    case Ro.Due{True{}, _, +long, _} Ro.Due{True{}, _, _, +most} Tuple{a, Tuple{b, Tuple{_, c}}}:
      Tuple{Equal.trans(Nat, L.Link.cap(m), L.Link.cap(l), cap, ec, a), Tuple{(%Equal.sym(Spoken(), L.Side.user(L.Link.side(m, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), Pl9.user.eq(l, m, L.Who.one{}, s)) : Ps9.Le(Sz9.Word.size(_), long); b),
        Tuple{(%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), None{}, ha) : Ps9.Le(Sz9.Ask.size(_), most); K.le.of_zero(most)), (%Equal.sym(L.Us(), I.Wait.names(L.Side.wait(L.Link.side(m, L.Who.one{}))), I.Wait.names(L.Side.wait(L.Link.side(l, L.Who.one{}))), Pl9.names.eq(l, m, L.Who.one{}, s)) : Ps9.Le(List.length(&2, U32, _), most); c)}}}
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _} _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, _, _, _} _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _} _:
      Unit{}

def small(u: Ps9.Dues, +l: L.Link, +m: L.Link, +ec: {L.Link.cap(m) == L.Link.cap(l) : Nat}, +s: Pl9.Same(l, m, L.Who.one{}), +ha: {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}, h: Ps9.Small(u, l)) -> Ps9.Small(u, m):
  match u h:
    case Ps9.Dues{+all, +one, _, +cap} h:
      small.of(all, one, cap, l, m, ec, s, ha, h)

def counts.at(-n: L.Supply, +t: L.Dict(L.Call), h: Re.Count(n, t, 0n, 0n)) -> K.P2(W.Names.is(n, W.count(~L.Call, t)), {Nat.is_le(I.sum(~L.Call, ~W.call.parts, t, 0), I.sum(~L.Call, ~W.call.is_part, t, 0)) == True{} : Bool}):
  match h:
    case Tuple{a, b}:
      Tuple{a, (%K.add.zero(Re.parts(t)) : Li.Le(_, Re.parted(t)); %K.add.zero(Re.parted(t)) : Li.Le(Nat.add(Re.parts(t), 0n), _); b)}

def counts.see(l: L.Link, h: Re.Count(Re.spare(Re.seen(l)), L.Link.calls(l), 0n, 0n)) -> Re.Count(L.Link.names(l), L.Link.calls(l), 0n, 0n):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} h:
      h

def counts.of(+l: L.Link, +z: I.Ranks(), h: Rs.Rest(l, Ph9.H(z), 0n, 0n)) -> W.Counts(l):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{c, _}}}, _}:
      counts.at(L.Link.names(l), L.Link.calls(l), counts.see(l, c))

def kept.of(all: Ro.Due, one: Ro.Due, +cap: Nat, +l: L.Link, +is_last: Bool, +c: W.Counts(l), k: Ps9.Covers.role(all, one, cap), s: Ps9.Covers.said(all, one, cap), h: Ps9.Small.of(all, one, cap, l)) -> So(Ro.Due.is_kept(all, Sz9.Out.bytes(L.Link.out_of(l, is_last)))):
  match all one k s h:
    case Ro.Due{True{}, +fuel, +long, +most} Ro.Due{True{}, _, _, +n} _ +s Tuple{+a, Tuple{_, Tuple{+q, +w}}}:
      K.le.trans(Sz9.Out.bytes(L.Link.out_of(l, is_last)), Du9.Said(L.Link.cap(l), n), most, Du9.pair(l, is_last, fuel, long, n, c, q, w), (%Equal.sym(Nat, L.Link.cap(l), cap, a) : Ps9.Le(Du9.Said(_, n), most); s))
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _} k _ _:
      Empty.absurd(So(Ro.Due.is_kept(all, Sz9.Out.bytes(L.Link.out_of(l, is_last)))), k)
    case Ro.Due{False{}, _, _, _} Ro.Due{_, _, _, _} _ _ _:
      {==}

def kept(u: Ps9.Dues, +l: L.Link, +is_last: Bool, +c: W.Counts(l), k: Ps9.Covers(u), h: Ps9.Small(u, l)) -> So(Ro.Due.is_kept(Ps9.Dues.all(u), Sz9.Out.bytes(L.Link.out_of(l, is_last)))):
  match u k h:
    case Ps9.Dues{+all, +one, _, +cap} Tuple{a, Tuple{_, b}} h:
      kept.of(all, one, cap, l, is_last, c, a, b, h)

# Between two steps again
# -----------------------

def gone.words(l: L.Link) -> {L.Link.with_gone(l, Nil{}) == Wo.words(l, Wo.places(l), L.Link.ask(l), I.asked(l), Nil{}) : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def gone.self(l: L.Link) -> {L.Link.with_gone(l, L.Link.gone(l)) == l : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def gone.main(l: L.Link) -> {L.Link.main(L.Link.with_gone(l, Nil{})) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def gone.cap(l: L.Link) -> {L.Link.cap(L.Link.with_gone(l, Nil{})) == L.Link.cap(l) : Nat}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def gone.ask(l: L.Link) -> {L.Link.ask(L.Link.with_gone(l, Nil{})) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def gone.shapes(l: L.Link) -> {L.Link.shapes(L.Link.with_gone(l, Nil{})) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def gone.same(+l: L.Link) -> Lt.Same(l, L.Link.with_gone(l, Nil{})):
  %Equal.sym(L.Link, L.Link.with_gone(l, Nil{}), Wo.words(l, Wo.places(l), L.Link.ask(l), I.asked(l), Nil{}), gone.words(l)) : Lt.Same(l, _)
  Wo.same(l, Wo.places(l), L.Link.ask(l), I.asked(l), Nil{})

def gone.alike(+l: L.Link) -> Lo.Alike(l, L.Link.with_gone(l, Nil{})):
  %Equal.sym(L.Link, L.Link.with_gone(l, Nil{}), Wo.words(l, Wo.places(l), L.Link.ask(l), I.asked(l), Nil{}), gone.words(l)) : Lo.Alike(l, _)
  Wo.alike(l, Wo.places(l), L.Link.ask(l), I.asked(l), Nil{})

def user.none(m: Spoken(), e: {Maybe.is_some(&2, Ro.Say<L.Body>, m) == False{} : Bool}) -> {m == None{} : Spoken()}:
  match m e:
    case None{} _:
      {==}
    case Some{_} e:
      K.ft({m == None{} : Spoken()}, e)

def mean(+d: I.Items(), +c: L.Dict(T.Bytes()), +o: I.Ranks(), +ns: Bo.Names) -> Bl.Mean:
  Bl.Mean{d, c, o, ns}

# l: the link before, m: that of the message, n: without the bodies that go. (nm, c): the heap that is left, x: the sizes in it, v: the talk of the outside now
def begin(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +u: Ps9.Dues, +l: L.Link, +m: L.Link, +nm: L.Supply, +c: L.Dict(T.Bytes()), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +x: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk,
  tok: Tk.Tokens(r, m, d), hk: Ph9.Kept(m, Nil{}, nm, c, x), +fl: Pr9.Fine(m, d, g, z), +ht: Me.Talks(m, d, v), ra: Sk.Rl(m, d, L.Who.one{}, a), rb: Sk.Rl(m, d, L.Who.two{}, b), +hb: Bl.Blocks(m, mean(d, c, o, ns)), aw: R.Awake(m, L.Who.out{}), +s: Pl9.Same(l, m, L.Who.one{}),
  hm: {main == L.Link.main(l) : Bool}, em: {L.Link.main(m) == L.Link.main(l) : Bool}, ec: {L.Link.cap(m) == L.Link.cap(l) : Nat}, ea: {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}, hd: Su9.Fa(main && I.s.dead(l, L.Who.one{})), +hu: {I.s.word(l, L.Who.one{}) == False{} : Bool}, k: Knows(l, a, v), sm: Ps9.Small(u, l)) ->
  Pp9.Begin(Pp9.Env{r, main, ns, u}, v, L.Link.with_gone(m, Nil{}), Ne.Heap{nm, c}, a, b):
  match hk:
    case Tuple{hr, Tuple{hf, hs}}:
      +n = {L.Link.with_gone(m, Nil{}) : L.Link}
      +q = {gone.same(m) : Lt.Same(m, n)}
      +s1 = {Pl9.same.then(l, m, n, L.Who.one{}, s, Pl9.same.on(m, n, L.Who.one{}, Pl9.gone.is(m, Nil{}))) : Pl9.Same(l, n, L.Who.one{})}
      +en = {Equal.trans(Maybe<&2, L.Body>, L.Link.ask(n), L.Link.ask(m), None{}, gone.ask(m), ea) : {L.Link.ask(n) == None{} : Maybe<&2, L.Body>}}
      Tuple{d, Tuple{g, Tuple{x, Tuple{o, Tuple{Tuple{Tuple{Ln.tokens.calls(r, m, n, d, Lt.calls.eq(m, n, q), tok),
        Tuple{Tuple{Tuple{Al.alike(m, d, g, n, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, Fr.fine.spots(m, Wa.plain(d, g, Ph9.H(z)), Nil{}, 0n, 0n, fl), gone.alike(m)), hr},
          Tuple{Bl.fewer(m, n, mean(d, c, o, ns), R.fewer.bones(m, n, Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), y => Tc.bones(y), L.Link.shapes(n), L.Link.shapes(m), gone.shapes(m))), hb), Tuple{Tuple{hf, hs}, Tuple{Mz.talks.same(d, m, n, v, ht, Tuple{Lt.calls.eq(m, n, q), Lt.seen.eq(m, n, L.Who.out{}, q)}), Pl9.awake.on(m, n, Pl9.gone.is(m, Nil{}), aw)}}}},
        Tuple{Equal.trans(Bool, main, L.Link.main(l), L.Link.main(n), hm, Equal.sym(Bool, L.Link.main(n), L.Link.main(l), Equal.trans(Bool, L.Link.main(n), L.Link.main(m), L.Link.main(l), gone.main(m), em))),
        Tuple{(%Equal.sym(Bool, I.s.dead(n, L.Who.one{}), I.s.dead(l, L.Who.one{}), Pl9.dead.eq(l, n, L.Who.one{}, s1)) : Su9.Fa(main && _); hd), Tuple{Lt.rl.looks(m, n, d, L.Who.one{}, a, q, ra), Lt.rl.looks(m, n, d, L.Who.two{}, b, q, rb)}}}}},
        Tuple{Equal.trans(Spoken(), L.Side.user(L.Link.side(n, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), None{}, Pl9.user.eq(l, n, L.Who.one{}, s1), user.none(L.Side.user(L.Link.side(l, L.Who.one{})), hu)), knows.asked(l, n, a, v, s1, hu, en, k)}},
        Tuple{small(u, l, n, Equal.trans(Nat, L.Link.cap(n), L.Link.cap(m), L.Link.cap(l), gone.cap(m), ec), s1, en, sm),
          Pf9.quiet(Ne.Heap{nm, c}, n, Equal.trans(Spoken(), L.Side.user(L.Link.side(n, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), None{}, Pl9.user.eq(l, n, L.Who.one{}, s1), user.none(L.Side.user(L.Link.side(l, L.Who.one{})), hu)))}}}}}}

def flags(+l: L.Link, +m: L.Link, +w: L.Who, +s: Pl9.Same(l, m, w)) -> Pp9.Flags(l, m, w):
  Tuple{Pl9.runs.eq(l, m, w, s), Pl9.dead.eq(l, m, w, s)}

def Shows(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +w: Ro.Tell, +h: Pp9.Heap(), +t: Ro.Talk, +v: Ro.Talk) -> Type:
  @-N: Nn.Talks() -> N(v) -> Ro.Tell.is_right(~Pp9.Heap(), ~Pp9.look, w, r, main, ns, h, t, N)

# y: the link of the row, k: that before the row
def sent(x: L.Out, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +u: Ps9.Dues, +t: Ro.Talk, +l: L.Link, +k: L.Link, +y: L.Link, +names: L.Supply, +b0: L.Dict(T.Bytes()), +nm: L.Supply, +c: L.Dict(T.Bytes()), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, +b: Ro.Talk,
  +ex: {Ne.Heap{nm, c} == Ne.Heap.free(~T.Bytes(), L.Link.gone(k), Ne.Heap{names, b0}) : Pp9.Heap()}, +ey: {L.Link.gone(y) == L.Link.gone(k) : L.Us()}, h: Ol.Right(fix(r, main, ns, t, l, nm, c, d, g, z, o), x, a, b, L.Link.ask(l), Gs.left(y)), +ry: Row(l, y), hp: Pl9.On(y, Pl9.Out.link(x)), dk: So(Ro.Due.is_kept(Ps9.Dues.all(u), Sz9.Out.bytes(x))),
  hf: Su9.Free(~T.Bytes(), names, b0), hs: Ph9.Sizes(b0, z), hm: {main == L.Link.main(l) : Bool}, hd: Su9.Fa(main && I.s.dead(l, L.Who.one{})), +hu: {I.s.word(l, L.Who.one{}) == False{} : Bool}, +hw: {W.wait(t) == Ro.Wait.none{} : Ro.Wait}, ha: Has(L.Link.ask(l), b0, c), ho: Owed(r, main, t, l, b0, a, L.Link.ask(l)), sm: Ps9.Small(u, l)) ->
  Pp9.Sent(Pp9.Env{r, main, ns, u}, t, l, Ne.Heap{names, b0}, a, b, x):
  match x h hp dk:
    case L.Out{+m, +w} Tuple{+on, Tuple{+v, Tuple{+ki, Tuple{tf, Tuple{tok, Tuple{Tuple{+fl, Tuple{+ht, Tuple{+ra, Tuple{+rb, +hb}}}}, +lf}}}}}} +hp dk:
      +gs = {goes.of(y, m, lf, said.see(y)) : Goes(y, m)}
      +e1 = {row.fst(l, y, ry) : {R.aside(Tc.calm(y), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}}
      +s1 = {Pl9.same.then(l, y, m, L.Who.one{}, Pl9.quiet(l, y, L.Who.one{}, Unit{}, e1), Pl9.same.on(y, m, L.Who.one{}, hp)) : Pl9.Same(l, m, L.Who.one{})}
      +s2 = {Pl9.same.then(l, y, m, L.Who.two{}, Pl9.quiet(l, y, L.Who.two{}, Unit{}, e1), Pl9.same.on(y, m, L.Who.two{}, hp)) : Pl9.Same(l, m, L.Who.two{})}
      +eg = {Equal.trans(L.Us(), L.Link.gone(m), L.Link.gone(y), L.Link.gone(k), goes.gone(y, m, gs), ey) : {L.Link.gone(m) == L.Link.gone(k) : L.Us()}}
      +ez = {(%Equal.sym(L.Us(), L.Link.gone(m), L.Link.gone(k), eg) : {Ne.Heap{nm, c} == Ne.Heap.free(~T.Bytes(), _, Ne.Heap{names, b0}) : Pp9.Heap()}; ex) : {Ne.Heap{nm, c} == Ne.Heap.free(~T.Bytes(), L.Link.gone(m), Ne.Heap{names, b0}) : Pp9.Heap()}}
      +v2 = {Ol.close(L.Link.ask(l), on, c, v) : Ro.Talk}
      %ez : Sigma<Ro.Talk, j => (@-N: (Ro.Talk -> Type) -> N(j) -> Ro.Tell.is_right(~Pp9.Heap(), ~Pp9.look, w, r, main, ns, _, t, N)) & Pp9.Begin(Pp9.Env{r, main, ns, u}, j, L.Link.with_gone(m, Nil{}), _, a, b) &
        K.P2({Ro.Due.is_kept(Ps9.Dues.all(u), Nat.add(Ro.size(Ro.Tell.bytes(w)), Ro.Tell.size(w))) == True{} : Bool}, K.P2(Pp9.Flags(l, m, L.Who.one{}), Pp9.Flags(l, m, L.Who.two{})))>
      Tuple{v2, Tuple{N => nx => Pr9.tell(fix(r, main, ns, t, l, nm, c, d, g, z, o), w, N, tf(N)(nx)),
        Tuple{begin(r, main, ns, u, l, m, nm, c, d, g, z, Ph9.dels(L.Link.gone(m), z), o, a, b, v2, tok,
          (%Equal.sym(Pp9.Heap(), Ne.Heap{nm, c}, Ne.Heap.free(~T.Bytes(), L.Link.gone(m), Ne.Heap{names, b0}), ez) : Ph9.KeptIn(m, _, Ph9.dels(L.Link.gone(m), z));
            Ph9.free(L.Link.gone(m), m, names, b0, z, Tuple{(%Equal.sym(L.Link, L.Link.with_gone(m, L.Link.gone(m)), m, gone.self(m)) : Rs.Rest(_, Ph9.H(z), 0n, 0n); Fr.fine.rest(m, Wa.plain(d, g, Ph9.H(z)), Nil{}, 0n, 0n, fl)), Tuple{hf, hs}})),
          fl, ht, ra, rb, hb, Pl9.awake.on(y, m, hp, row.snd(l, y, ry)), s1, hm, Equal.trans(Bool, L.Link.main(m), L.Link.main(y), L.Link.main(l), goes.main(y, m, gs), row.main(l, y, e1)), Equal.trans(Nat, L.Link.cap(m), L.Link.cap(y), L.Link.cap(l), goes.cap(y, m, gs), row.cap(l, y, e1)), goes.ask(y, m, gs), hd, hu,
          knows(L.Link.ask(l), on, r, main, ns, t, l, names, b0, c, d, g, z, o, a, v, hw, hu, even(t, v, ki), ha, ho), sm),
        Tuple{dk, Tuple{flags(l, m, L.Who.one{}, s1), flags(l, m, L.Who.two{}, s2)}}}}}

# The part
# --------

def has.of(ask: Maybe<&2, L.Body>, +l: L.Link, +k: L.Link, +e: {L.Link.ask(l) == ask : Maybe<&2, L.Body>}, +ek: {L.Link.ask(k) == L.Link.ask(l) : Maybe<&2, L.Body>}, +z: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), +n: Ph9.Nodes(k, z)) -> Has(ask, b, Pr9.Left(L.Link.gone(k), names, b)):
  match ask e:
    case None{} _:
      Unit{}
    case Some{L.Body{+j, +size}} +e:
      Pr9.ask.stays(k, z, names, b, j, size, Equal.trans(Maybe<&2, L.Body>, L.Link.ask(k), L.Link.ask(l), Some{L.Body{j, size}}, ek, e), n)

def ROW(+l: L.Link) -> L.Line:
  L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}))

def AFTER(+l: L.Link) -> L.Link:
  Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{})

def both(x: L.Line, +f: R.Fix, h: Mz.Sent(f, x, False{})) -> Row(R.Fix.l0(f), L.Line.link(x)) & Mz.Sent(f, x, False{}):
  match x h:
    case L.Line{_, _, _, _} Tuple{e, Tuple{u, Tuple{a, Tuple{b, Tuple{c, Tuple{Tuple{d, Tuple{g, Tuple{i, Tuple{+q, j}}}}, Tuple{k, Tuple{+aw, m}}}}}}}}:
      Tuple{Tuple{q, aw}, Tuple{e, Tuple{u, Tuple{a, Tuple{b, Tuple{c, Tuple{Tuple{d, Tuple{g, Tuple{i, Tuple{q, j}}}}, Tuple{k, Tuple{aw, m}}}}}}}}}

# what the message is, and what its row left
def Said(+f: R.Fix, +l: L.Link, +is_last: Bool, +a: Ro.Talk, +b: Ro.Talk) -> Type:
  Row(R.Fix.l0(f), L.Line.link(ROW(l))) & Ol.Right(f, L.Link.out_of(l, is_last), a, b, L.Link.ask(l), Gs.left(L.Line.link(ROW(l))))

def message.out(+f: R.Fix, x: L.Line, +is_last: Bool, +a: Ro.Talk, +b: Ro.Talk, +ask: Maybe<&2, L.Body>, +ha: Sk.Rl(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), +hb: Sk.Rl(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b), +ea: {L.Link.ask(L.Line.link(x)) == ask : Maybe<&2, L.Body>}, +hn: {I.asked(L.Line.link(x)) == Nil{} : L.Us()}, h: Row(R.Fix.l0(f), L.Line.link(x)) & Mz.Sent(f, x, False{}), hs: Ol.Asks(ask, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), W.asked(R.Fix.t(f)))) -> Row(R.Fix.l0(f), L.Line.link(x)) & Ol.Right(f, L.Line.out(x, is_last), a, b, ask, Gs.left(L.Line.link(x))):
  match h:
    case Tuple{p, q}:
      Tuple{p, Ol.out(f, x, is_last, a, b, ask, ha, hb, ea, hn, q, hs)}

def message.all(+f: R.Fix, +l: L.Link, +is_last: Bool, +a: Ro.Talk, +b: Ro.Talk, +e0: {R.Fix.l0(f) == l : L.Link}, +fl: St.Fine(l, Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n), hb: Bl.Blocks(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), R.mean(f)), +aw: R.Awake(l, L.Who.out{}), +ht: Me.Talks(l, R.Fix.d(f), R.Fix.t(f)), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)),
  +ra: Sk.Rl(l, R.Fix.d(f), L.Who.one{}, a), +rb: Sk.Rl(l, R.Fix.d(f), L.Who.two{}, b), +hn: {I.asked(l) == Nil{} : L.Us()}, tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)), hs: Ol.Asks(L.Link.ask(l), R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), W.asked(R.Fix.t(f)))) -> Said(f, l, is_last, a, b):
  +us = {Rw.heard.main(l, L.Who.out{}, R.Fix.d(f), R.Fix.g(f), I.X.none(), Fr.fine.spots(l, Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n, fl)) : {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}}
  +v = {Ol.gave.veil(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), Ec.given(Ec.turned(l, L.Who.out{})), Ol.second(St.Fine(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n), Ec.Gave(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{}))), Ec.evict(l, L.Who.out{}, Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n, fl))) : Rg.Veiled(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Who.out{})}
  +st = {Ol.stays(l, v, us) : Ol.Stays(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}))))}
  message.out(f, L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})), is_last, a, b, L.Link.ask(l), (%Equal.sym(L.Link, R.Fix.l0(f), l, e0) : Sk.Rl(_, R.Fix.d(f), L.Who.one{}, a); ra), (%Equal.sym(L.Link, R.Fix.l0(f), l, e0) : Sk.Rl(_, R.Fix.d(f), L.Who.two{}, b); rb),
    Equal.trans(Maybe<&2, L.Body>, L.Link.ask(L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})))), L.Link.ask(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{})), L.Link.ask(l), Ol.ask.eq(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}))), st), Ol.ask.veil(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), v)), Equal.trans(L.Us(), I.asked(L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})))), I.asked(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{})), Nil{}, Ol.asked.eq(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}))), st), Equal.trans(L.Us(), I.asked(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{})), I.asked(l), Nil{}, Ol.asked.veil(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), v), hn)),
    both(ROW(l), f, Mz.message(f, l, e0, fl, hb, aw, ht, hm, hz, tok)), hs)

def say.sent(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +u: Ps9.Dues, +t: Ro.Talk, +l: L.Link, +is_last: Bool, +names: L.Supply, +b0: L.Dict(T.Bytes()), +nm: L.Supply, +c: L.Dict(T.Bytes()), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, +b: Ro.Talk,
  +ex: {Ne.Heap{nm, c} == Ne.Heap.free(~T.Bytes(), L.Link.gone(AFTER(l)), Ne.Heap{names, b0}) : Pp9.Heap()}, +ey: {L.Link.gone(L.Line.link(ROW(l))) == L.Link.gone(AFTER(l)) : L.Us()}, h: Said(fix(r, main, ns, t, l, nm, c, d, g, z, o), l, is_last, a, b), +fl: Pr9.Fine(l, d, g, z), hf: Su9.Free(~T.Bytes(), names, b0), hs: Ph9.Sizes(b0, z),
  hm: {main == L.Link.main(l) : Bool}, hd: Su9.Fa(main && I.s.dead(l, L.Who.one{})), +hu: {I.s.word(l, L.Who.one{}) == False{} : Bool}, +hw: {W.wait(t) == Ro.Wait.none{} : Ro.Wait}, hh: Has(L.Link.ask(l), b0, c), ho: Owed(r, main, t, l, b0, a, L.Link.ask(l)), cv: Ps9.Covers(u), +sm: Ps9.Small(u, l)) -> Pp9.Sent(Pp9.Env{r, main, ns, u}, t, l, Ne.Heap{names, b0}, a, b, L.Link.out_of(l, is_last)):
  match h:
    case Tuple{row, right}:
      sent(L.Link.out_of(l, is_last), r, main, ns, u, t, l, AFTER(l), L.Line.link(ROW(l)), names, b0, nm, c, d, g, z, o, a, b, ex, ey, right, row, Pl9.out(ROW(l), is_last), kept(u, l, is_last, counts.of(l, z, Fr.fine.rest(l, Wa.plain(d, g, Ph9.H(z)), Nil{}, 0n, 0n, fl)), cv, sm), hf, hs, hm, hd, hu, hw, hh, ho, sm)

def say.at(h: Pp9.Heap(), +r: Ro.Run, +main: Bool, +ns: Bo.Names, +u: Ps9.Dues, +t: Ro.Talk, +l: L.Link, +is_last: Bool, +names: L.Supply, +b0: L.Dict(T.Bytes()), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, +b: Ro.Talk,
  +ex: {h == Ne.Heap.free(~T.Bytes(), L.Link.gone(AFTER(l)), Ne.Heap{names, b0}) : Pp9.Heap()}, tok: Tk.Tokens(r, l, d), +fl: Pr9.Fine(l, d, g, z), +fk: Pr9.Fine(AFTER(l), d, g, z), +gv: Ec.Gave(l, AFTER(l), L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{}))), +hb: Bl.Blocks(AFTER(l), mean(d, b0, o, ns)), +ht: Me.Talks(l, d, t), +aw: R.Awake(l, L.Who.out{}),
  +hf: Su9.Free(~T.Bytes(), names, b0), +hs: Ph9.Sizes(b0, z), +hm: {main == L.Link.main(l) : Bool}, +hd: Su9.Fa(main && I.s.dead(l, L.Who.one{})), +ra: Sk.Rl(l, d, L.Who.one{}, a), +rb: Sk.Rl(l, d, L.Who.two{}, b), +hw: {W.wait(t) == Ro.Wait.none{} : Ro.Wait}, +hn: {I.asked(l) == Nil{} : L.Us()}, +ho: Owed(r, main, t, l, b0, a, L.Link.ask(l)),
  +hu: {I.s.word(l, L.Who.one{}) == False{} : Bool}, +cv: Ps9.Covers(u), +sm: Ps9.Small(u, l)) -> Pp9.Sent(Pp9.Env{r, main, ns, u}, t, l, Ne.Heap{names, b0}, a, b, L.Link.out_of(l, is_last)):
  match h ex:
    case Ne.Heap{+nm, +c} +ex:
      +k = {AFTER(l) : L.Link}
      +f = {fix(r, main, ns, t, l, nm, c, d, g, z, o) : R.Fix}
      +nk = {Pr9.nodes.of(k, d, g, z, fk) : Ph9.Nodes(k, z)}
      +ec = {Equal.cong(Pp9.Heap(), L.Dict(T.Bytes()), y => Ph9.bytes(y), Ne.Heap{nm, c}, Ne.Heap.free(~T.Bytes(), L.Link.gone(k), Ne.Heap{names, b0}), ex) : {c == Pr9.Left(L.Link.gone(k), names, b0) : L.Dict(T.Bytes())}}
      +bk = {(%Equal.sym(L.Dict(T.Bytes()), c, Pr9.Left(L.Link.gone(k), names, b0), ec) : Bl.Blocks(k, mean(d, _, o, ns)); Pr9.blocks(k, z, names, d, b0, o, ns, nk, hb)) : Bl.Blocks(k, mean(d, c, o, ns))}
      +wz = {(%Equal.sym(L.Dict(T.Bytes()), c, Pr9.Left(L.Link.gone(k), names, b0), ec) : Et.Weighs(z, _); Pr9.weighs(L.Link.gone(k), names, b0, z, Pr9.weighs.of(b0, z, hs))) : Et.Weighs(z, c)}
      +vl = {Ol.gave.veil(l, k, Ec.given(Ec.turned(l, L.Who.out{})), gv) : Rg.Veiled(l, k, L.Who.out{})}
      +us = {Rw.heard.main(l, L.Who.out{}, d, g, I.X.none(), Fr.fine.spots(l, Wa.plain(d, g, Ph9.H(z)), Nil{}, 0n, 0n, fl)) : {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Spoken()}}
      +hh = {(%Equal.sym(L.Dict(T.Bytes()), c, Pr9.Left(L.Link.gone(k), names, b0), ec) : Has(L.Link.ask(l), b0, _); has.of(L.Link.ask(l), l, k, {==}, Ol.ask.veil(l, k, vl), z, names, b0, nk)) : Has(L.Link.ask(l), b0, c)}
      say.sent(r, main, ns, u, t, l, is_last, names, b0, nm, c, d, g, z, o, a, b, ex, stays.gone(k, L.Line.link(ROW(l)), Ol.stays(l, vl, us)),
        message.all(f, l, is_last, a, b, {==}, fl, bk, aw, ht, hm, wz, ra, rb, hn, tok, asks(L.Link.ask(l), r, main, ns, t, l, names, b0, c, d, g, z, o, a, hh, ho)), fl, hf, hs, hm, hd, hu, hw, hh, ho, cv, sm)

def say.env(e: Pp9.Env, h: Pp9.Heap(), cv: Ps9.Covers(Pp9.Env.d(e)), +t: Ro.Talk, +l: L.Link, +a: Ro.Talk, +b: Ro.Talk, +is_last: Bool, k: Pp9.Good(e, t, l, h, a, b), +hu: {I.s.word(l, L.Who.one{}) == False{} : Bool}) -> Pp9.Sent(e, t, l, h, a, b, L.Link.out_of(l, is_last)):
  match e h cv k:
    case Pp9.Env{+r, +main, +ns, +u} Ne.Heap{+names, +b0} cv Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{Tuple{Tuple{tok, Tuple{Tuple{+fl, Tuple{+hb, Tuple{Tuple{hf, hs}, Tuple{ht, aw}}}}, Tuple{hm, Tuple{hd, Tuple{ra, rb}}}}}, Tuple{Tuple{hw, Tuple{hn, _}}, ho}}, Tuple{sm, _}}}}}}:
      +ev = {Ec.evict(l, L.Who.out{}, Wa.plain(d, g, Ph9.H(z)), Nil{}, 0n, 0n, fl) : K.P2(Pr9.Fine(AFTER(l), d, g, z), Ec.Gave(l, AFTER(l), L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{}))))}
      +gv = {K.p2.snd(Pr9.Fine(AFTER(l), d, g, z), Ec.Gave(l, AFTER(l), L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{}))), ev) : Ec.Gave(l, AFTER(l), L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{})))}
      say.at(Ne.Heap.free(~T.Bytes(), L.Link.gone(AFTER(l)), Ne.Heap{names, b0}), r, main, ns, u, t, l, is_last, names, b0, d, g, z, o, a, b, {==}, tok, fl, K.p2.fst(Pr9.Fine(AFTER(l), d, g, z), Ec.Gave(l, AFTER(l), L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{}))), ev), gv,
        Bl.fewer(l, AFTER(l), mean(d, b0, o, ns), gave.few(l, AFTER(l), Ec.given(Ec.turned(l, L.Who.out{})), gv), hb), ht, aw, hf, hs, hm, hd, ra, rb, hw, hn, owed(L.Link.ask(l), r, main, ns, t, l, names, b0, d, g, z, o, a, ho), hu, cv, sm)

# LAW: the part Say of a step
def Say(-u: Unit) -> Pp9.Say(u):
  +e => cv => +t => +l => +h => +a => +b => +is_last => k => +hu => say.env(e, h, cv, t, l, a, b, is_last, k, hu)
