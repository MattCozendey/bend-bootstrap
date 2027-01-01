# All calls of a role that ended
# ==============================
#
# Written by mkends.py. Link.end_all ends each call that the role ran, and Link.close_all closes each one that it offered.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./rest_steps.bend as Rs
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./edits.bend as Ed
import ./close.bend as Cs
import ./over.bend as Ov
import ./ended.bend as En
import ./facts.bend as Fc
import ./to_tidy.bend as Tt2
import ./bare_new.bend as Bn
import ./bare_none.bend as Bz

# A call that nobody has lists nothing
# ------------------------------------

type Bare is Data:
  Bare{l: L.Link, q: St.Mid, c: U32, zs: L.Us(), x: L.Call}

def is_had(x: L.Call) -> Bool:
  Maybe.is_some(&2, Tc.Has, Tc.Call.has(x))

def bare.know(b: Bare) -> Data:
  match b:
    case Bare{+l, +q, +c, +zs, +x}:
      K.P2(St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}), K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, K.P2({is_had(x) == False{} : Bool}, Ks.Fit(Unit, L.Call.parts(x)))))

def bare.goal(b: Bare, +k: U32) -> Data:
  match b:
    case Bare{_, _, _, _, +x}:
      {I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k) == False{} : Bool}

def not.had(r: L.Runs, -n: U32, -w: L.Who, -t: U32, -u: Maybe<&2, U32>, -s: Maybe<&2, U32>, -b: Bool, -a: L.Answer, -p: L.Marks(), -y: L.Marks(), v: L.Who, h: {is_had(L.Call{n, w, t, u, s, b, r, a, p, y}) == False{} : Bool}) ->
  K.P2(Cs.So(Bool.not(L.Runs.is_at(r, v))), Cs.So(Bool.not(L.Runs.is_stop(r, v)))):
  match r:
    case L.Runs.at{z}:
      K.ft(K.P2(Cs.So(Bool.not(L.Who.is_same(z, v))), Cs.So(Bool.not(False{}))), h)
    case L.Runs.stop{z}:
      K.ft(K.P2(Cs.So(Bool.not(False{})), Cs.So(Bool.not(L.Who.is_same(z, v)))), h)
    case L.Runs.new{_}:
      Tuple{{==}, {==}}
    case L.Runs.none{}:
      Tuple{{==}, {==}}

def not.with(x: L.Call, v: L.Who, h: {is_had(x) == False{} : Bool}) -> K.P2(Cs.So(Bool.not(L.Runs.is_at(L.Call.runs(x), v))), Cs.So(Bool.not(L.Runs.is_stop(L.Call.runs(x), v)))):
  match x:
    case L.Call{n, w, t, u, s, b, r, a, p, y}:
      not.had(r, n, w, t, u, s, b, a, p, y, v, h)

def seven(-p: Bool, -a: Bool, -b: Bool, -c: Bool, -d: Bool, -e: Bool, -f: Bool, hp: Cs.So(p), x: K.P2(Cs.So(a), Cs.So(d)), y: K.P2(Cs.So(b), Cs.So(e)), z: K.P2(Cs.So(c), Cs.So(f))) -> Cs.So(p && (a && (b && (c && (d && (e && f)))))):
  match x y z:
    case Tuple{ha, hd} Tuple{hb, he} Tuple{hc, hf}:
      %Equal.sym(Bool, p, True{}, hp) : Cs.So(_ && (a && (b && (c && (d && (e && f))))))
      %Equal.sym(Bool, a, True{}, ha) : Cs.So(_ && (b && (c && (d && (e && f)))))
      %Equal.sym(Bool, b, True{}, hb) : Cs.So(_ && (c && (d && (e && f))))
      %Equal.sym(Bool, c, True{}, hc) : Cs.So(_ && (d && (e && f)))
      %Equal.sym(Bool, d, True{}, hd) : Cs.So(_ && (e && f))
      %Equal.sym(Bool, e, True{}, he) : Cs.So(_ && f)
      hf

def with.at(+l: L.Link, +c: U32, +x: L.Call, +v: L.Who, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, h: K.P2(Cs.So(Bool.not(L.Runs.is_at(L.Call.runs(x), v))), Cs.So(Bool.not(L.Runs.is_stop(L.Call.runs(x), v))))) -> K.P2(Cs.So(Bool.not(I.c.at(l, c, v))), Cs.So(Bool.not(I.c.stop(l, c, v)))):
  match h:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Bool, I.c.at(l, c, v), L.Runs.is_at(L.Call.runs(x), v), At.of.at(l, c, x, y => L.Runs.is_at(L.Call.runs(y), v), hx)) : Cs.So(Bool.not(_)); a),
        (%Equal.sym(Bool, I.c.stop(l, c, v), L.Runs.is_stop(L.Call.runs(x), v), At.of.at(l, c, x, y => L.Runs.is_stop(L.Call.runs(y), v), hx)) : Cs.So(Bool.not(_)); b)}

def bare.each(+b: Bare, +hs: bare.know(b), +k: U32) -> bare.goal(b, k):
  match b hs:
    case Bare{+l, +q, +c, +zs, +x} Tuple{+old, Tuple{+hx, Tuple{+hw, +hf}}}:
      Equal.trans(Bool, I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k), L.Dict.has(~Unit, L.Call.parts(x), k), False{}, Ks.keys(~Unit, L.Call.parts(x), k, hf), Cs.not.false(L.Dict.has(~Unit, L.Call.parts(x), k),
        (%At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), k), hx) : Cs.So(Bool.not(_));
          Tt.so.get(I.c.has(l, c) && (Bool.not(I.c.at(l, c, L.Who.one{})) && (Bool.not(I.c.at(l, c, L.Who.two{})) && (Bool.not(I.c.at(l, c, L.Who.out{})) && (Bool.not(I.c.stop(l, c, L.Who.one{})) && (Bool.not(I.c.stop(l, c, L.Who.two{})) && Bool.not(I.c.stop(l, c, L.Who.out{}))))))), Bool.not(I.c.part(l, c, k)),
            seven(I.c.has(l, c), Bool.not(I.c.at(l, c, L.Who.one{})), Bool.not(I.c.at(l, c, L.Who.two{})), Bool.not(I.c.at(l, c, L.Who.out{})), Bool.not(I.c.stop(l, c, L.Who.one{})), Bool.not(I.c.stop(l, c, L.Who.two{})), Bool.not(I.c.stop(l, c, L.Who.out{})),
              Fr.at.has(l, c, Some{x}, hx), with.at(l, c, x, L.Who.one{}, hx, not.with(x, L.Who.one{}, hw)), with.at(l, c, x, L.Who.two{}, hx, not.with(x, L.Who.two{}, hw)), with.at(l, c, x, L.Who.out{}, hx, not.with(x, L.Who.out{}, hw))),
            Fc.facts.no_parts(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, L.Who.one{}, 0, k, 0)))))

def parts.nil(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +x: L.Call, +old: St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}), +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +hw: {is_had(x) == False{} : Bool}, +hf: Ks.Fit(Unit, L.Call.parts(x))) -> {Tr.Tree.keys(~Unit, L.Call.parts(x)) == Nil{} : L.Us()}:
  Cs.nil.of(Tr.Tree.keys(~Unit, L.Call.parts(x)), Ev.in(~Bare, ~bare.know, ~bare.goal, ~bare.each, Bare{l, q, c, zs, x}, Tuple{old, Tuple{hx, Tuple{hw, hf}}}))

# A call that nobody has ends
# ---------------------------

# the parts were none, so only the call itself is looked at
def light(+x: L.Call, +l: L.Link, +c: U32) -> L.Link:
  L.Link.free(L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})), c)

def edit.is(+l: L.Link, +c: U32, +x: L.Call, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}) -> {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) == L.Link.put(l, c, L.Call.with_parts(x, Tr.Tree.none{})) : L.Link}:
  Equal.cong(Maybe<&2, L.Call>, L.Link, m => L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, c, L.Call.with_parts(St.read(m), Tr.Tree.none{})), I.call(l, c), Some{x}, h)

def edited(+l: L.Link, +c: U32, +x: L.Call, +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}) -> {I.call(L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})), c) == Some{L.Call.with_parts(x, Tr.Tree.none{})} : Maybe<&2, L.Call>}:
  %Equal.sym(L.Link, L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})), L.Link.put(l, c, L.Call.with_parts(x, Tr.Tree.none{})), edit.is(l, c, x, h)) : {I.call(_, c) == Some{L.Call.with_parts(x, Tr.Tree.none{})} : Maybe<&2, L.Call>}
  St.call.put(l, c, L.Call.with_parts(x, Tr.Tree.none{}))

def no.count(+parts: L.Marks(), h: {Tr.Tree.keys(~Unit, parts) == Nil{} : L.Us()}, +p: Nat) -> {Nat.add(W.count(~Unit, parts), p) == p : Nat}:
  %St.length.keys(parts) : {Nat.add(_, p) == p : Nat}
  %Equal.sym(L.Us(), Tr.Tree.keys(~Unit, parts), Nil{}, h) : {Nat.add(St.length(_), p) == p : Nat}
  {==}

def light.none(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}} : Maybe<&2, L.Call>}, +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> Ov.Over(l, light(L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, l, c), Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c):
  +old = {Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{})}
  +r = {Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : Rs.Rest(l, St.Mid.h(q), p, 0n)}
  +hf = {Ov.fit.parts(parts, away, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, hx, r)) : Ks.Fit(Unit, parts)}
  +nl = {parts.nil(l, q, c, zs, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, old, hx, {==}, hf) : {Tr.Tree.keys(~Unit, parts) == Nil{} : L.Us()}}
  +a = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +t = {Tc.turn.bare(l, c) : Tc.Turn(l, a, Nil{}, Nil{})}
  +ha = {edited(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, hx) : {I.call(a, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, Tr.Tree.none{}, away}} : Maybe<&2, L.Call>}}
  +g = {Tuple{Tt2.to_tidy(a, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, Nil{}, Nil{}, Nil{}, Con{c, St.Mid.bs(q)}, St.Mid.ov(q), St.Mid.di(q), Bz.bare_none(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, ans, parts, away, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, old)),
    (%no.count(parts, nl, p) : Rs.Rest(a, St.Mid.h(q), _, 0n); Rs.rest.bare(l, c, St.Mid.h(q), node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away, p, 0n, hx, r))} : St.Fine(a, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)}
  %Equal.sym(Maybe<&2, L.Call>, I.call(a, c), Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, Tr.Tree.none{}, away}}, ha) : Ov.Over(l, Fr.freed(_, a, c), Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c)
  Tuple{Tuple{g, Tc.turn.then(l, a, a, Nil{}, Nil{}, Nil{}, [c], t, Fr.turn.none(a, c, Tuple{Tc.ask.at(Tc.Has, a, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, Tr.Tree.none{}, away}, Tc.Call.has, ha), Tc.ask.at(Tc.Has, a, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, Tr.Tree.none{}, away}, Tc.Call.new, ha)}))}, At.of.at(a, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, Tr.Tree.none{}, away}, y => L.Runs.is_none(L.Call.runs(y)), ha)}

def light.new(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> Ov.Over(l, light(L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, l, c), Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c):
  +old = {Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{})}
  +r = {Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : Rs.Rest(l, St.Mid.h(q), p, 0n)}
  +hf = {Ov.fit.parts(parts, away, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, hx, r)) : Ks.Fit(Unit, parts)}
  +nl = {parts.nil(l, q, c, zs, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, old, hx, {==}, hf) : {Tr.Tree.keys(~Unit, parts) == Nil{} : L.Us()}}
  +a = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +t = {Tc.turn.bare(l, c) : Tc.Turn(l, a, Nil{}, Nil{})}
  +ha = {edited(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, hx) : {I.call(a, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, Tr.Tree.none{}, away}} : Maybe<&2, L.Call>}}
  +b0 = {Bn.bare_new(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, old, hf) : W.Spots(y => I.Local(a, St.Mid.d(q), St.Mid.g(q), I.X{Nil{}, zs, Nil{}, Nil{}, Tr.Tree.keys(~Unit, parts), Con{c, St.Mid.bs(q)}, St.Mid.ov(q), St.Mid.di(q)}, y))}
  +g = {Tuple{(%nl : W.Spots(y => I.Local(a, St.Mid.d(q), St.Mid.g(q), I.X{Nil{}, zs, Nil{}, Nil{}, _, Con{c, St.Mid.bs(q)}, St.Mid.ov(q), St.Mid.di(q)}, y)); b0),
    (%no.count(parts, nl, p) : Rs.Rest(a, St.Mid.h(q), _, 0n); Rs.rest.bare(l, c, St.Mid.h(q), node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away, p, 0n, hx, r))} : St.Fine(a, Fr.with(Ov.barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)}
  %Equal.sym(Maybe<&2, L.Call>, I.call(a, c), Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, Tr.Tree.none{}, away}}, ha) : Ov.Over(l, Fr.freed(_, a, c), Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c)
  Tuple{Ov.over.then(l, a, a, Fr.unrun(a, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, Tr.Tree.none{}, away}, w0, root), Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c, t, Tc.turn.same(a), Ov.leave.new(a, q, c, zs, node, w1, t0, under, root, is_open, w0, ans, Tr.Tree.none{}, away, p, ha, g)), Ov.idle.unrun(a, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, Tr.Tree.none{}, away}, w0, root, {==})}

def ended.none(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +a: L.Answer, +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}} : Maybe<&2, L.Call>}, +g: En.Good(a, St.Mid.d(q), l), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Thens(En.valued(a), l, L.Link.ended(l, c, a), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]):
  +m = {light(L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, l, c) : L.Link}
  +r = {light.none(l, q, c, zs, node, w1, t0, under, root, is_open, ans, parts, away, p, hx, f) : Ov.Over(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c)}
  +t = {Fr.then.turn(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c], Ov.over.is(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c, r)) : Tc.Turn(l, m, Nil{}, [c])}
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}}, hx) : Fr.Thens(En.valued(a), l, L.Link.tidy(L.Link.answer(Ov.over.of(St.read(_), l, c), c, a), c), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c])
  %Equal.sym(L.Us(), Tr.Tree.keys(~Unit, parts), Nil{}, parts.nil(l, q, c, zs, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f), hx, {==}, Ov.fit.parts(parts, away, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, hx, Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f))))) :
    Fr.Thens(En.valued(a), l, L.Link.tidy(L.Link.answer(L.Link.free(L.Link.close_all(_, L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}))), c), c, a), c), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c])
  En.ended.then(l, m, q, c, zs, a, p, Nil{}, t, Ov.over.idle(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c, r), En.good.on(a, St.Mid.d(q), l, m, Nil{}, [c], t, g), En.unbarred(m, q, c, zs, p, Fr.then.fine(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c], Ov.over.is(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c, r))))

def ended.new(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +a: L.Answer, +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +g: En.Good(a, St.Mid.d(q), l), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Thens(En.valued(a), l, L.Link.ended(l, c, a), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]):
  +m = {light(L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, l, c) : L.Link}
  +r = {light.new(l, q, c, zs, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, hx, f) : Ov.Over(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c)}
  +t = {Fr.then.turn(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c], Ov.over.is(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c, r)) : Tc.Turn(l, m, Nil{}, [c])}
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}}, hx) : Fr.Thens(En.valued(a), l, L.Link.tidy(L.Link.answer(Ov.over.of(St.read(_), l, c), c, a), c), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c])
  %Equal.sym(L.Us(), Tr.Tree.keys(~Unit, parts), Nil{}, parts.nil(l, q, c, zs, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f), hx, {==}, Ov.fit.parts(parts, away, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, hx, Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f))))) :
    Fr.Thens(En.valued(a), l, L.Link.tidy(L.Link.answer(L.Link.free(L.Link.close_all(_, L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}))), c), c, a), c), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c])
  En.ended.then(l, m, q, c, zs, a, p, Nil{}, t, Ov.over.idle(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c, r), En.good.on(a, St.Mid.d(q), l, m, Nil{}, [c], t, g), En.unbarred(m, q, c, zs, p, Fr.then.fine(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c], Ov.over.is(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Nil{}, c, r))))

# Any call
# --------

def cut.of(m: Maybe<&2, L.Call>) -> L.Us():
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, parts, _}}:
      List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{})
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, parts, _}}:
      List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{})
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}}:
      Nil{}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      Nil{}
    case None{}:
      Nil{}

# w has the call, when somebody has it
def is_of(m: Maybe<&2, Tc.Has>, w: L.Who) -> Bool:
  match m:
    case Some{Tc.Has{_, v, _}}:
      L.Who.is_same(v, w)
    case None{}:
      True{}

# w waits for nothing by its name
def mute(s: Tc.CalmSide) -> Bool:
  match s:
    case Tc.CalmSide{_, _, wait, _, _, _, _, _}:
      Bool.not(L.Us.are(I.Wait.names(wait)))

def mute.side(s: L.Side) -> {mute(Tc.calm.side(s)) == Bool.not(L.Us.are(I.Wait.names(L.Side.wait(s)))) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def who.is(a: L.Who, b: L.Who, h: Cs.So(L.Who.is_same(a, b))) -> {a == b : L.Who}:
  match a b:
    case L.Who.one{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.out{}:
      {==}
    case L.Who.one{} L.Who.two{}:
      K.ff({L.Who.one{} == L.Who.two{} : L.Who}, h)
    case L.Who.one{} L.Who.out{}:
      K.ff({L.Who.one{} == L.Who.out{} : L.Who}, h)
    case L.Who.two{} L.Who.one{}:
      K.ff({L.Who.two{} == L.Who.one{} : L.Who}, h)
    case L.Who.two{} L.Who.out{}:
      K.ff({L.Who.two{} == L.Who.out{} : L.Who}, h)
    case L.Who.out{} L.Who.one{}:
      K.ff({L.Who.out{} == L.Who.one{} : L.Who}, h)
    case L.Who.out{} L.Who.two{}:
      K.ff({L.Who.out{} == L.Who.two{} : L.Who}, h)

def last.true(a: Bool, b: Bool) -> Cs.So(a || (b || True{})):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def quiet(+l: L.Link, +w: L.Who, +v: L.Who, +a: Bool, +b: Bool, h: Cs.So(L.Who.is_same(v, w)), hm: Cs.So(mute(Tc.calm.side(L.Link.side(l, w))))) -> Cs.So(a || (b || Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, v))))))):
  %Equal.sym(L.Who, v, w, who.is(v, w, h)) : Cs.So(a || (b || Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, _)))))))
  %mute.side(L.Link.side(l, w)) : Cs.So(a || (b || _))
  %Equal.sym(Bool, mute(Tc.calm.side(L.Link.side(l, w))), True{}, hm) : Cs.So(a || (b || _))
  last.true(a, b)

def over.gone(+l: L.Link, +c: U32, +h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}) -> {L.Link.over(l, c) == l : L.Link}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, h) : {L.Link.free(L.Link.close_all(Tr.Tree.keys(~Unit, L.Call.parts(St.read(_))), L.Link.edit.if(Maybe.is_some(&2, L.Call, _), l, c, L.Call.with_parts(St.read(_), Tr.Tree.none{}))), c) == l : L.Link}
  Equal.cong(Maybe<&2, L.Call>, L.Link, m => Fr.freed(m, l, c), I.call(l, c), None{}, h)

def answer.gone(+l: L.Link, +c: U32, h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}) -> {L.Link.answer(l, c, L.Answer.local{}) == l : L.Link}:
  Equal.cong(Maybe<&2, L.Call>, L.Link, m => St.answered.of(St.read(m), l, c), I.call(l, c), None{}, h)

def ended.gone(+l: L.Link, +c: U32, +h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}) -> {L.Link.ended(l, c, L.Answer.local{}) == l : L.Link}:
  %Equal.sym(L.Link, L.Link.over(l, c), l, over.gone(l, c, h)) : {L.Link.tidy(L.Link.answer(_, c, L.Answer.local{}), c) == l : L.Link}
  %Equal.sym(L.Link, L.Link.answer(l, c, L.Answer.local{}), l, answer.gone(l, c, h)) : {L.Link.tidy(_, c) == l : L.Link}
  Equal.cong(Maybe<&2, L.Call>, L.Link, m => Fr.tidied(m, l, c), I.call(l, c), None{}, h)

# a is local. w has the call when somebody has it
def ended.any(m: Maybe<&2, L.Call>, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +w: L.Who, +p: Nat, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, hw: Cs.So(is_of(I.by(L.Call, Tc.Has, m, Tc.Call.has), w)),
  +hm: Cs.So(mute(Tc.calm.side(L.Link.side(l, w)))), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> Fr.Then(l, L.Link.ended(l, c, L.Answer.local{}), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, cut.of(m), [c]):
  match m:
    case None{}:
      %Equal.sym(L.Link, L.Link.ended(l, c, L.Answer.local{}), l, ended.gone(l, c, hx)) : Fr.Then(l, _, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c])
      Tuple{f, Fr.turn.none(l, c, Tuple{(%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : {I.by(L.Call, Tc.Has, _, Tc.Call.has) == None{} : Maybe<&2, Tc.Has>}; {==}), (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : {I.by(L.Call, Tc.Has, _, Tc.Call.new) == None{} : Maybe<&2, Tc.Has>}; {==})})}
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.at{+w0}, +ans, +parts, +away}}:
      En.ended.at(l, q, c, zs, node, w1, t0, under, root, is_open, w0, ans, parts, away, L.Answer.local{}, p, hx, quiet(l, w, w0, I.s.runs(l, w0), I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w0), hw, hm), Unit{}, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.stop{+w0}, +ans, +parts, +away}}:
      En.ended.stop(l, q, c, zs, node, w1, t0, under, root, is_open, w0, ans, parts, away, L.Answer.local{}, p, hx, quiet(l, w, w0, I.s.runs(l, w0), I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w0), hw, hm), Unit{}, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.new{+w0}, +ans, +parts, +away}}:
      ended.new(l, q, c, zs, node, w1, t0, under, root, is_open, w0, ans, parts, away, L.Answer.local{}, p, hx, Unit{}, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      ended.none(l, q, c, zs, node, w1, t0, under, root, is_open, ans, parts, away, L.Answer.local{}, p, hx, Unit{}, f)

# All that w has
# --------------

def Of(-l: L.Link, +cs: L.Us(), -w: L.Who) -> Data:
  Ev.Every(k => Cs.So(Tt.so(I.has(cs, k), is_of(Tc.has(l, k), w))))

type Step is Data:
  Step{l: L.Link, m: L.Link, c: U32, cs: L.Us(), w: L.Who, cut: L.Us()}

def of.know(b: Step) -> Data:
  match b:
    case Step{l, m, c, +cs, w, cut}:
      K.P2(Of(l, Con{c, cs}, w), Ev.Every(k => Tc.Turn.at(l, m, cut, [c], k)))

def of.goal(b: Step, +k: U32) -> Data:
  match b:
    case Step{_, m, _, cs, w, _}:
      Cs.So(Tt.so(I.has(cs, k), is_of(Tc.has(m, k), w)))

def of.pick(b: Bool, d: Bool, e: Bool, -m: Maybe<&2, Tc.Has>, -w: L.Who, h: Cs.So(Tt.so(d || e, is_of(m, w)))) -> Cs.So(Tt.so(e, is_of(Tb.pick(Tc.Has, b, None{}, m), w))):
  match b d e:
    case _ _ False{}:
      {==}
    case True{} _ True{}:
      {==}
    case False{} True{} True{}:
      h
    case False{} False{} True{}:
      h

def of.each(+b: Step, +hs: of.know(b), +k: U32) -> of.goal(b, k):
  match b hs:
    case Step{+l, +m, +c, +cs, +w, +cut} Tuple{+r, +t}:
      %Equal.sym(Maybe<&2, Tc.Has>, Tc.has(m, k), Tb.pick(Tc.Has, I.has([c], k), None{}, Tc.has(l, k)), Ov.turn.has(l, m, cut, [c], k, Ev.out(j => Tc.Turn.at(l, m, cut, [c], j), t, k))) : Cs.So(Tt.so(I.has(cs, k), is_of(_, w)))
      of.pick(I.has([c], k), U32.is_eq(c, k), I.has(cs, k), Tc.has(l, k), w, Ev.out(j => Cs.So(Tt.so(I.has(Con{c, cs}, j), is_of(Tc.has(l, j), w))), r, k))

def of.next(+l: L.Link, +m: L.Link, +c: U32, +cs: L.Us(), +w: L.Who, +cut: L.Us(), +r: Of(l, Con{c, cs}, w), +t: Tc.Turn(l, m, cut, [c])) -> Of(m, cs, w):
  Ev.in(~Step, ~of.know, ~of.goal, ~of.each, Step{l, m, c, cs, w, cut}, Tuple{r, Ov.turn.every(l, m, cut, [c], t)})

def calm.at(c: Tc.Calm, w: L.Who) -> Tc.CalmSide:
  match c w:
    case Tc.Calm{_, _, _, _, s, _, _, _, _, _, _} L.Who.one{}:
      s
    case Tc.Calm{_, _, _, _, _, s, _, _, _, _, _} L.Who.two{}:
      s
    case Tc.Calm{_, _, _, _, _, _, s, _, _, _, _} L.Who.out{}:
      s

def side.calm(l: L.Link, w: L.Who) -> {calm.at(Tc.calm(l), w) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# what stays of a side
def side.turn(+l: L.Link, +m: L.Link, -cut: L.Us(), -done: L.Us(), +w: L.Who, t: Tc.Turn(l, m, cut, done)) -> {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}:
  match t:
    case Tuple{e, _}:
      %side.calm(m, w) : {_ == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}
      %side.calm(l, w) : {calm.at(Tc.calm(m), w) == _ : Tc.CalmSide}
      Equal.cong(Tc.Calm, Tc.CalmSide, z => calm.at(z, w), Tc.calm(m), Tc.calm(l), e)

def mute.turn(+l: L.Link, +m: L.Link, -cut: L.Us(), -done: L.Us(), +w: L.Who, t: Tc.Turn(l, m, cut, done), h: Cs.So(mute(Tc.calm.side(L.Link.side(l, w))))) -> Cs.So(mute(Tc.calm.side(L.Link.side(m, w)))):
  %Equal.sym(Tc.CalmSide, Tc.calm.side(L.Link.side(m, w)), Tc.calm.side(L.Link.side(l, w)), side.turn(l, m, cut, done, w, t)) : Cs.So(mute(_))
  h

def cuts(cs: L.Us(), +l: L.Link) -> L.Us():
  match cs:
    case Nil{}:
      Nil{}
    case Con{+c, rest}:
      List.append(&2, U32, cuts(rest, L.Link.ended(l, c, L.Answer.local{})), cut.of(I.call(l, c)))

def all.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, +c1: L.Us(), +c: U32, +c2: L.Us(), +cs: L.Us(), t: Tc.Turn(l, a, c1, [c]), g: Fr.Then(a, m, q, Nil{}, p, 0n, c2, Fr.undone(cs))) ->
  Fr.Then(l, m, q, Nil{}, p, 0n, List.append(&2, U32, c2, c1), Fr.undone(Con{c, cs})):
  match g:
    case Tuple{f, u}:
      Tuple{f, Tc.turn.then(l, a, m, c1, [c], c2, Fr.undone(cs), t, u)}

def end.all(cs: L.Us(), +l: L.Link, +q: St.Mid, +zs: L.Us(), +w: L.Who, +p: Nat, +hw: Of(l, cs, w), +hm: Cs.So(mute(Tc.calm.side(L.Link.side(l, w)))), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> Fr.Then(l, L.Link.end_all(cs, l), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, cuts(cs, l), Fr.undone(cs)):
  match cs:
    case Nil{}:
      Tuple{f, Tc.turn.same(l)}
    case Con{+c, +rest}:
      +a = {L.Link.ended(l, c, L.Answer.local{}) : L.Link}
      +k1 = {cut.of(I.call(l, c)) : L.Us()}
      +g = {ended.any(I.call(l, c), l, q, c, zs, w, p, {==}, Tt.so.get(I.has(Con{c, rest}, c), is_of(Tc.has(l, c), w), Fr.has.first(c, I.has(rest, c)), Ev.out(k => Cs.So(Tt.so(I.has(Con{c, rest}, k), is_of(Tc.has(l, k), w))), hw, c)), hm, f) : Fr.Then(l, a, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, k1, [c])}
      +t = {Fr.then.turn(l, a, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, k1, [c], g) : Tc.Turn(l, a, k1, [c])}
      all.then(l, a, L.Link.end_all(rest, a), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), p, k1, c, cuts(rest, a), rest, t,
        end.all(rest, a, q, zs, w, p, of.next(l, a, c, rest, w, k1, hw, t), mute.turn(l, a, k1, [c], w, t, hm), Fr.then.fine(l, a, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, k1, [c], g)))

# All that w offered
# ------------------

def is_from(m: Maybe<&2, Tc.Opn>, w: L.Who) -> Bool:
  match m:
    case Some{Tc.Opn{_, v, _, _, _}}:
      L.Who.is_same(v, w)
    case None{}:
      True{}

def From(-l: L.Link, +cs: L.Us(), -w: L.Who) -> Data:
  Ev.Every(k => Cs.So(Tt.so(I.has(cs, k), is_from(Tc.opn(l, k), w))))

def from.know(b: Step) -> Data:
  match b:
    case Step{l, m, c, +cs, w, _}:
      K.P2(From(l, Con{c, cs}, w), Ev.Every(k => Tc.Turn.at(l, m, [c], Nil{}, k)))

def from.goal(b: Step, +k: U32) -> Data:
  match b:
    case Step{_, m, _, cs, w, _}:
      Cs.So(Tt.so(I.has(cs, k), is_from(Tc.opn(m, k), w)))

def from.pick(b: Bool, d: Bool, e: Bool, -m: Maybe<&2, Tc.Opn>, -w: L.Who, h: Cs.So(Tt.so(d || e, is_from(m, w)))) -> Cs.So(Tt.so(e, is_from(Tb.pick(Tc.Opn, b, None{}, m), w))):
  match b d e:
    case _ _ False{}:
      {==}
    case True{} _ True{}:
      {==}
    case False{} True{} True{}:
      h
    case False{} False{} True{}:
      h

def from.each(+b: Step, +hs: from.know(b), +k: U32) -> from.goal(b, k):
  match b hs:
    case Step{+l, +m, +c, +cs, +w, _} Tuple{+r, +t}:
      %Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(m, k), Tb.pick(Tc.Opn, I.has([c], k), None{}, Tc.opn(l, k)), Ov.turn.opn(l, m, [c], Nil{}, k, Ev.out(j => Tc.Turn.at(l, m, [c], Nil{}, j), t, k))) : Cs.So(Tt.so(I.has(cs, k), is_from(_, w)))
      from.pick(I.has([c], k), U32.is_eq(c, k), I.has(cs, k), Tc.opn(l, k), w, Ev.out(j => Cs.So(Tt.so(I.has(Con{c, cs}, j), is_from(Tc.opn(l, j), w))), r, k))

def from.next(+l: L.Link, +m: L.Link, +c: U32, +cs: L.Us(), +w: L.Who, +r: From(l, Con{c, cs}, w), +t: Tc.Turn(l, m, [c], Nil{})) -> From(m, cs, w):
  Ev.in(~Step, ~from.know, ~from.goal, ~from.each, Step{l, m, c, cs, w, [c]}, Tuple{r, Ov.turn.every(l, m, [c], Nil{}, t)})

# what w does not wait for by any name, he does not wait for by this one
def unnamed(+l: L.Link, +w: L.Who, +v: L.Who, +c: U32, -b: Bool, h: Cs.So(L.Who.is_same(v, w)), hm: Cs.So(mute(Tc.calm.side(L.Link.side(l, w))))) -> Cs.So(Bool.not(I.s.named(l, v, c)) || b):
  Fr.or.left(Bool.not(I.s.named(l, v, c)), b, Tt.so.get(Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, v))))), Bool.not(I.s.named(l, v, c)), quiet(l, w, v, False{}, False{}, h, hm), Ed.nil.no(I.Wait.names(L.Side.wait(L.Link.side(l, v))), c)))

def role.is(+w: L.Who, +v: L.Who, h: Cs.So(L.Who.is_same(v, w)), g: Cs.So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> Cs.So(Bool.not(L.Who.is_same(v, L.Who.out{}))):
  %Equal.sym(L.Who, v, w, who.is(v, w, h)) : Cs.So(Bool.not(L.Who.is_same(_, L.Who.out{})))
  g

def close.any(m: Maybe<&2, L.Call>, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +w: L.Who, +p: Nat, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, +hw: Cs.So(is_from(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), w)), hr: Cs.So(Bool.not(L.Who.is_same(w, L.Who.out{}))),
  +hm: Cs.So(mute(Tc.calm.side(L.Link.side(l, w)))), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> Fr.Then(l, Ov.closed.at(m, l, c), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, [c], Nil{}):
  match m:
    case None{}:
      Tuple{f, Ov.turn.gone(l, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : {I.by(L.Call, Tc.Opn, _, Tc.Call.opn) == None{} : Maybe<&2, Tc.Opn>}; {==}))}
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      Tuple{f, Ov.turn.gone(l, c, Tc.ask.at(Tc.Opn, l, c, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, away}, Tc.Call.opn, hx))}
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      %Ov.at.open(l, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, {==}) : Fr.Then(l, _, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, [c], Nil{})
      Cs.close.role(l, q, c, zs, Nil{}, node, w1, t0, under, root, runs, ans, parts, away, p, p, hx, role.is(w, w1, hw, hr),
        Cs.listed.of(under, l, q, c, zs, p, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, hx, {==}, {==}, Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f)),
        Cs.to.part(l, q, c, zs, Nil{}, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, p, hx, unnamed(l, w, w1, c, I.s.runs(l, w1) || I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w1), hw, hm), f))

def close.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, +c: U32, +cs: L.Us(), t: Tc.Turn(l, a, [c], Nil{}), g: Fr.Then(a, m, q, Nil{}, p, 0n, Fr.undone(cs), Nil{})) -> Fr.Then(l, m, q, Nil{}, p, 0n, Fr.undone(Con{c, cs}), Nil{}):
  match g:
    case Tuple{f, u}:
      Tuple{f, Tc.turn.then(l, a, m, [c], Nil{}, Fr.undone(cs), Nil{}, t, u)}

def close.all(cs: L.Us(), +l: L.Link, +q: St.Mid, +zs: L.Us(), +w: L.Who, +p: Nat, +hw: From(l, cs, w), +hr: Cs.So(Bool.not(L.Who.is_same(w, L.Who.out{}))), +hm: Cs.So(mute(Tc.calm.side(L.Link.side(l, w)))), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Then(l, L.Link.close_all(cs, l), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Fr.undone(cs), Nil{}):
  match cs:
    case Nil{}:
      Tuple{f, Tc.turn.same(l)}
    case Con{+c, +rest}:
      +a = {L.Link.close(l, c) : L.Link}
      +g = {close.any(I.call(l, c), l, q, c, zs, w, p, {==}, Tt.so.get(I.has(Con{c, rest}, c), is_from(Tc.opn(l, c), w), Fr.has.first(c, I.has(rest, c)), Ev.out(k => Cs.So(Tt.so(I.has(Con{c, rest}, k), is_from(Tc.opn(l, k), w))), hw, c)), hr, hm, f) : Fr.Then(l, a, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, [c], Nil{})}
      +t = {Fr.then.turn(l, a, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, [c], Nil{}, g) : Tc.Turn(l, a, [c], Nil{})}
      close.then(l, a, L.Link.close_all(rest, a), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), p, c, rest, t, close.all(rest, a, q, zs, w, p, from.next(l, a, c, rest, w, hw, t), hr, mute.turn(l, a, [c], Nil{}, w, t, hm), Fr.then.fine(l, a, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, [c], Nil{}, g)))
