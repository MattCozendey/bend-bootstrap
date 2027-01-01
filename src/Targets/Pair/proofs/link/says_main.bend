# Main hears the user
# ===================
#
# LAW begin, LAW response: the outside brings the word of the user for main of the pair. The talk of role one waits for the same word.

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

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What the pair waits for
# -----------------------

# main waits for the user, and has no word: so its talk waits for the user
def Asks(+l: L.Link, +a: Ro.Talk) -> Data:
  So(Tt.so(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))), I.Wait.is_asking(W.wait(a))))

def ask.p(p: Bool, q: Bool, w: Bool, -x: Bool, -y: Bool, h: {Tt.same(p && q && Bool.not(w), True{}) && Tt.so(True{}, Tt.same(x, y)) == True{} : Bool}) -> K.P2(So(p), K.P2(So(q), K.P2({w == False{} : Bool}, So(Tt.same(x, y))))):
  match p q w:
    case True{} True{} False{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, h}}}
    case True{} True{} True{}:
      K.ff(K.P2(So(True{}), K.P2(So(True{}), K.P2({True{} == False{} : Bool}, So(Tt.same(x, y))))), h)
    case True{} False{} _:
      K.ff(K.P2(So(True{}), K.P2(So(False{}), K.P2({w == False{} : Bool}, So(Tt.same(x, y))))), h)
    case False{} _ _:
      K.ff(K.P2(So(False{}), K.P2(So(q), K.P2({w == False{} : Bool}, So(Tt.same(x, y))))), h)

def Facts(+l: L.Link, +a: Ro.Talk, +tw: Ro.Wait) -> Data:
  K.P2(So(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{})))), K.P2(So(Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{})))), K.P2({I.s.word(l, L.Who.one{}) == False{} : Bool}, So(Tt.same(I.Wait.is_begin(W.wait(a)), I.Wait.is_begin(tw))))))

def facts(+l: L.Link, +a: Ro.Talk, tw: Ro.Wait, hk: So(I.Wait.is_asking(tw)), h: {I.is.asked(l, W.wait(a), tw) == True{} : Bool}) -> Facts(l, a, tw):
  match tw:
    case Ro.Wait.begin{}:
      ask.p(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))), I.s.word(l, L.Who.one{}), I.Wait.is_begin(W.wait(a)), True{}, h)
    case Ro.Wait.response{}:
      ask.p(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))), I.s.word(l, L.Who.one{}), I.Wait.is_begin(W.wait(a)), False{}, h)
    case Ro.Wait.none{}:
      K.ff(Facts(l, a, Ro.Wait.none{}), hk)
    case Ro.Wait.any{+ts}:
      K.ff(Facts(l, a, Ro.Wait.any{ts}), hk)

def is.begin(w: Ro.Wait, hb: So(Tt.same(I.Wait.is_begin(w), True{}))) -> {w == Ro.Wait.begin{} : Ro.Wait}:
  match w:
    case Ro.Wait.begin{}:
      {==}
    case Ro.Wait.none{}:
      K.ff({Ro.Wait.none{} == Ro.Wait.begin{} : Ro.Wait}, hb)
    case Ro.Wait.response{}:
      K.ff({Ro.Wait.response{} == Ro.Wait.begin{} : Ro.Wait}, hb)
    case Ro.Wait.any{+ts}:
      K.ff({Ro.Wait.any{ts} == Ro.Wait.begin{} : Ro.Wait}, hb)

def is.response(w: Ro.Wait, hb: So(Tt.same(I.Wait.is_begin(w), False{})), ha: So(I.Wait.is_asking(w))) -> {w == Ro.Wait.response{} : Ro.Wait}:
  match w:
    case Ro.Wait.response{}:
      {==}
    case Ro.Wait.begin{}:
      K.ff({Ro.Wait.begin{} == Ro.Wait.response{} : Ro.Wait}, hb)
    case Ro.Wait.none{}:
      K.ff({Ro.Wait.none{} == Ro.Wait.response{} : Ro.Wait}, ha)
    case Ro.Wait.any{+ts}:
      K.ff({Ro.Wait.any{ts} == Ro.Wait.response{} : Ro.Wait}, ha)

def both(a: Bool, -b: Bool, h: So(a), g: So(b)) -> So(a && b):
  match a:
    case True{}:
      g
    case False{}:
      h

def no.user(m: Maybe<&2, Ro.Say<L.Body>>, h: {Maybe.is_some(&2, Ro.Say<L.Body>, m) == False{} : Bool}) -> {m == None{} : Maybe<&2, Ro.Say<L.Body>>}:
  match m:
    case Some{+x}:
      K.ft({Some{x} == None{} : Maybe<&2, Ro.Say<L.Body>>}, h)
    case None{}:
      {==}

# What the pair asks after the word
# ---------------------------------

def last.no(p: Bool) -> {Tt.same(p && Bool.not(True{}), False{}) == True{} : Bool}:
  match p:
    case True{}:
      {==}
    case False{}:
      {==}

def ask.same(l: L.Link, -s: Ro.Say<L.Body>) -> {L.Link.ask(Wd.spoken(l, s)) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def heard.wait(t: Ro.Talk, -rs: List<&2, T.Bytes()>) -> {W.wait(Wd.heard(t, rs)) == Ro.Wait.none{} : Ro.Wait}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def heard.asked(t: Ro.Talk, -rs: List<&2, T.Bytes()>) -> {W.asked(Wd.heard(t, rs)) == W.asked(t) : List<&2, I.Bs()>}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def heard.rest(t: Ro.Talk, -rs: List<&2, T.Bytes()>) -> {W.rest(Wd.heard(t, rs)) == rs : List<&2, I.Bs()>}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def rests.old(b: Bool, -c: Bool, -as: List<&2, I.Bs()>, -ts: List<&2, I.Bs()>, e: {b == False{} : Bool}, h: W.Rests(b && c, as, ts)) -> {as == ts : List<&2, I.Bs()>}:
  match b:
    case True{}:
      K.ft({as == ts : List<&2, I.Bs()>}, e)
    case False{}:
      h

def asked(+l: L.Link, +s: Ro.Say<L.Body>, +a: Ro.Talk, +t: Ro.Talk, +rs: List<&2, T.Bytes()>, h: W.Asked(l, a, t), hr: W.Rests(True{} && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), rs)) -> W.Asked(Wd.spoken(l, s), a, Wd.heard(t, rs)):
  match h:
    case Tuple{_, Tuple{b, Tuple{c, _}}}:
      +m = {Wd.spoken(l, s) : L.Link}
      +sd = {L.Link.side(m, L.Who.one{}) : L.Side}
      +eu = {Wd.spoken.user(l, s) : {L.Side.user(sd) == Some{s} : Maybe<&2, Ro.Say<L.Body>>}}
      Tuple{(%Equal.sym(Ro.Wait, W.wait(Wd.heard(t, rs)), Ro.Wait.none{}, heard.wait(t, rs)) : {I.is.asked(m, W.wait(a), _) == True{} : Bool};
          %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(sd), Some{s}, eu) : {Tt.same(I.is_user(L.Side.wait(sd)) && Bool.not(L.Side.runs(sd)) && Bool.not(Maybe.is_some(&2, Ro.Say<L.Body>, _)), False{}) && Tt.so(False{}, Tt.same(I.Wait.is_begin(W.wait(a)), False{})) == True{} : Bool};
          %Equal.sym(Bool, Tt.same(I.is_user(L.Side.wait(sd)) && Bool.not(L.Side.runs(sd)) && Bool.not(True{}), False{}), True{}, last.no(I.is_user(L.Side.wait(sd)) && Bool.not(L.Side.runs(sd)))) : {_ && True{} == True{} : Bool}; {==}),
        Tuple{(%Equal.sym(List<&2, I.Bs()>, W.asked(Wd.heard(t, rs)), W.asked(t), heard.asked(t, rs)) : {W.asked(a) == _ : List<&2, I.Bs()>}; b), Tuple{(%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), ask.same(l, s)) : {_ == None{} : Maybe<&2, L.Body>}; c),
          (%Equal.sym(List<&2, I.Bs()>, W.rest(Wd.heard(t, rs)), rs, heard.rest(t, rs)) : W.Rests(I.s.word(m, L.Who.one{}) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), _);
            %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(sd), Some{s}, eu) : W.Rests(Maybe.is_some(&2, Ro.Say<L.Body>, _) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), rs); hr)}}}

# The step
# --------

def step(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +bs: T.Bytes(), +s: Ro.Say<L.Body>, +rs: List<&2, T.Bytes()>, +no: Su.Fa(L.Supply.is_full(names)),
  +hs: {L.Say.body(s) == [L.Supply.next(names)] : L.Us()}, +hm: {L.Link.main(l) == True{} : Bool}, +hw: {I.s.waits_user(l, L.Who.one{}) == True{} : Bool}, +hu: {L.Side.user(L.Link.side(l, L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, wa: W.Asked(Wd.spoken(l, s), a, Wd.heard(t, rs)),
  ws: Ln.Speaks(As.fix(r, main, a, Wd.spoken(l, s), d, g, Tr.Tree.add(~Nat, h, L.Supply.next(names), Ro.size(bs)), o, ns, L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)), Some{s}), tk: Tk.Tokens(r, l, d), st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b))) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Wd.heard(t, rs), Wd.spoken(l, s), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)):
  match st:
    case Tuple{+f, Tuple{+hb, Tuple{Tuple{+hf, +hz}, Tuple{+ht, +ha}}}}:
      +n = {L.Supply.next(names) : U32}
      +m = {Wd.spoken(l, s) : L.Link}
      +e = {Bl.Mean{d, b, o, ns} : Bl.Mean}
      +hh = {Rm.size.none(h, b, n, hz, Rm.none(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, n), Su.next(~T.Bytes(), names, b, hf))) : {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}}
      +q = {Sv0.q0(d, g, h) : St.Mid}
      +sh = {Rm.shape.none(l, Re.Held{h, Nil{}}, n, Rm.node.of(l, q, Re.Held{h, Nil{}}, 0n, 0n, n, Sb.rest.of(l, q, f)), hh) : {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}}
      Tuple{d, Tuple{Tr.Tree.add(~Nat, h, n, Ro.size(bs)), Tuple{o, Tuple{Tuple{Ln.tokens.calls(r, l, m, d, Wd.spoken.calls(l, s), tk),
            Tuple{Tuple{Wd.fine(l, d, g, h, n, Ro.size(bs), s, hs, hh, hu, hm, hw, f), Tuple{Rk.blocks(l, m, Wd.more(e, n, bs), Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(m), L.Link.shapes(l), Wd.spoken.shapes(l, s)), Ev.in(~Wd.Mb, ~Wd.more.know, ~Wd.more.goal, ~Wd.more.each, Wd.Mb{l, e, n, bs}, Tuple{sh, hb})),
                  Tuple{Sb.heaped(names, b, h, bs, no, hf, hz), Tuple{Wd.talks(d, l, s, t, rs, ht), (%Equal.sym(L.Side, L.Link.side(m, L.Who.out{}), L.Link.side(l, L.Who.out{}), Wd.spoken.out(l, s)) : {L.Side.is_idle(_) == True{} : Bool}; ha)}}}},
              Tuple{wa, (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.one{})), Some{s}, Wd.spoken.user(l, s)) : Ln.Speaks(As.fix(r, main, a, m, d, g, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), o, ns, L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, n, bs)), _); ws)}}},
          Wd.beside(d, l, s)}}}}

def body.new(+b: L.Dict(T.Bytes()), +n: U32, +bs: T.Bytes()) -> {As.bytes(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n)) == bs : T.Bytes()}:
  %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n), Some{bs}, Tp.get.same(~T.Bytes(), b, n, bs)) : {As.bytes(_) == bs : T.Bytes()}
  {==}

def input.is(r: Ro.Run, +bs: T.Bytes(), h: Ro.Claim.holds(r, Ro.Claim.input{bs})) -> {bs == Ln.Inp(r) : T.Bytes()}:
  match r:
    case Ro.Run{_, _, _, _}:
      h

def same.is(r: Ro.Run, +x: T.Bytes(), +y: T.Bytes(), h: Ro.Claim.holds(r, Ro.Claim.same{x, y})) -> {x == y : T.Bytes()}:
  match r:
    case Ro.Run{_, _, _, _}:
      h

# what one knows when the pair waits for the user
def Known(+l: L.Link, +a: Ro.Talk, +t: Ro.Talk) -> Data:
  K.P2(Facts(l, a, W.wait(t)), {W.rest(a) == W.rest(t) : List<&2, I.Bs()>})

def no.word(+l: L.Link, -a: Ro.Talk, -tw: Ro.Wait, h: Facts(l, a, tw)) -> {I.s.word(l, L.Who.one{}) == False{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def known(+l: L.Link, +a: Ro.Talk, +t: Ro.Talk, +hk: So(I.Wait.is_asking(W.wait(t))), h: W.Asked(l, a, t)) -> Known(l, a, t):
  match h:
    case Tuple{+x, Tuple{_, Tuple{_, w}}}:
      +f = {facts(l, a, W.wait(t), hk, x) : Facts(l, a, W.wait(t))}
      Tuple{f, rests.old(I.s.word(l, L.Who.one{}), Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t), no.word(l, a, W.wait(t), f), w)}

def words.of(+f: R.Fix, +a: Ro.Talk, h: Sl.Words(f, a)) -> W.Asked(R.Fix.l0(f), a, R.Fix.t(f)):
  match h:
    case Tuple{x, _}:
      x

def begin.at(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +bs: T.Bytes(), +no: Su.Fa(L.Supply.is_full(names)), +hr: {main == True{} : Bool}, +hm: {L.Link.main(l) == True{} : Bool},
  +et: {W.wait(t) == Ro.Wait.begin{} : Ro.Wait}, k: Ro.Claim.holds(r, Ro.Claim.input{bs}), kn: Known(l, a, t), +wa: W.Asked(l, a, t), tk: Tk.Tokens(r, l, d), st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b))) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Wd.heard(t, W.rest(t)), L.Link.user(l, Ro.Say.begin{L.Body{L.Supply.next(names), Ro.size(bs)}}), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)):
  match kn:
    case Tuple{Tuple{+p, Tuple{_, Tuple{+w, +x}}}, +er}:
      +n = {L.Supply.next(names) : U32}
      +s = {Ro.Say.begin{L.Body{n, Ro.size(bs)}} : Ro.Say<L.Body>}
      +ea = {is.begin(W.wait(a), (%et : So(Tt.same(I.Wait.is_begin(W.wait(a)), I.Wait.is_begin(_))); x)) : {W.wait(a) == Ro.Wait.begin{} : Ro.Wait}}
      step(r, main, t, l, d, g, h, o, ns, names, b, a, bs, s, W.rest(t), no, {==}, hm, p, no.user(L.Side.user(L.Link.side(l, L.Who.one{})), w),
        asked(l, s, a, t, W.rest(t), wa, (%Equal.sym(Ro.Wait, W.wait(a), Ro.Wait.begin{}, ea) : W.Rests(True{} && Bool.not(I.Wait.is_begin(_)), W.rest(a), W.rest(t)); er)),
        Tuple{hr, Tuple{ea, Equal.trans(T.Bytes(), As.bytes(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n)), bs, Ln.Inp(r), body.new(b, n, bs), input.is(r, bs, k))}}, tk, st)

# LAW: the input
def begin(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +bs: T.Bytes(), +no: Su.Fa(L.Supply.is_full(names)), +hr: {main == True{} : Bool}, +hm: {L.Link.main(l) == True{} : Bool},
  +et: {W.wait(t) == Ro.Wait.begin{} : Ro.Wait}, k: Ro.Claim.holds(r, Ro.Claim.input{bs}), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Wd.heard(t, W.rest(t)), L.Link.user(l, Ro.Say.begin{L.Body{L.Supply.next(names), Ro.size(bs)}}), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)):
  match y:
    case Tuple{tk, Tuple{st, wd}}:
      +wa = {words.of(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, wd) : W.Asked(l, a, t)}
      begin.at(r, main, t, l, d, g, h, o, ns, names, b, a, bs, no, hr, hm, et, k, known(l, a, t, (%Equal.sym(Ro.Wait, W.wait(t), Ro.Wait.begin{}, et) : So(I.Wait.is_asking(_)); {==}), wa), wa, tk, st)

def response.at(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +bs: T.Bytes(), +x0: T.Bytes(), +rs: List<&2, T.Bytes()>, +no: Su.Fa(L.Supply.is_full(names)), +hr: {main == True{} : Bool}, +hm: {L.Link.main(l) == True{} : Bool},
  +et: {W.wait(t) == Ro.Wait.response{} : Ro.Wait}, +ex: {W.rest(t) == Con{x0, rs} : List<&2, I.Bs()>}, k: Ro.Claim.holds(r, Ro.Claim.same{bs, x0}), +hk: Asks(l, a), kn: Known(l, a, t), +wa: W.Asked(l, a, t), tk: Tk.Tokens(r, l, d), st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b))) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Wd.heard(t, rs), L.Link.user(l, Ro.Say.response{L.Body{L.Supply.next(names), Ro.size(bs)}}), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)):
  match kn:
    case Tuple{Tuple{+p, Tuple{+q, Tuple{+w, +x}}}, +er}:
      +n = {L.Supply.next(names) : U32}
      +s = {Ro.Say.response{L.Body{n, Ro.size(bs)}} : Ro.Say<L.Body>}
      +ey = {Equal.trans(List<&2, I.Bs()>, W.rest(a), W.rest(t), Con{x0, rs}, er, ex) : {W.rest(a) == Con{x0, rs} : List<&2, I.Bs()>}}
      +ea = {is.response(W.wait(a), (%et : So(Tt.same(I.Wait.is_begin(W.wait(a)), I.Wait.is_begin(_))); x), Tt.so.get(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))), I.Wait.is_asking(W.wait(a)), both(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))), p, q), hk)) : {W.wait(a) == Ro.Wait.response{} : Ro.Wait}}
      step(r, main, t, l, d, g, h, o, ns, names, b, a, bs, s, rs, no, {==}, hm, p, no.user(L.Side.user(L.Link.side(l, L.Who.one{})), w),
        asked(l, s, a, t, rs, wa, (%Equal.sym(Ro.Wait, W.wait(a), Ro.Wait.response{}, ea) : W.Rests(True{} && Bool.not(I.Wait.is_begin(_)), W.rest(a), rs); %Equal.sym(List<&2, I.Bs()>, W.rest(a), Con{x0, rs}, ey) : W.Rests(True{}, _, rs); {==})),
        Tuple{hr, Tuple{ea, (%Equal.sym(List<&2, I.Bs()>, W.rest(a), Con{x0, rs}, ey) : {_ == Con{As.bytes(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n)), Ln.after(_)} : List<&2, I.Bs()>};
          %Equal.sym(T.Bytes(), As.bytes(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n)), x0, Equal.trans(T.Bytes(), As.bytes(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n)), bs, x0, body.new(b, n, bs), same.is(r, bs, x0, k))) : {Con{x0, rs} == Con{_, rs} : List<&2, I.Bs()>}; {==})}}, tk, st)

# LAW: a response
def response(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +bs: T.Bytes(), +x0: T.Bytes(), +rs: List<&2, T.Bytes()>, +no: Su.Fa(L.Supply.is_full(names)), +hr: {main == True{} : Bool}, +hm: {L.Link.main(l) == True{} : Bool},
  +et: {W.wait(t) == Ro.Wait.response{} : Ro.Wait}, +ex: {W.rest(t) == Con{x0, rs} : List<&2, I.Bs()>}, k: Ro.Claim.holds(r, Ro.Claim.same{bs, x0}), +hk: Asks(l, a), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Wd.heard(t, rs), L.Link.user(l, Ro.Say.response{L.Body{L.Supply.next(names), Ro.size(bs)}}), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)):
  match y:
    case Tuple{tk, Tuple{st, wd}}:
      +wa = {words.of(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, wd) : W.Asked(l, a, t)}
      response.at(r, main, t, l, d, g, h, o, ns, names, b, a, bs, x0, rs, no, hr, hm, et, ex, k, hk, known(l, a, t, (%Equal.sym(Ro.Wait, W.wait(t), Ro.Wait.response{}, et) : So(I.Wait.is_asking(_)); {==}), wa), wa, tk, st)
