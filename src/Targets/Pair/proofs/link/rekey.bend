# The keys of the outside change
# ==============================
#
# After a block or without a key. The roles see nothing of it. The outside has another table of cells, and all else as before.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/path.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./look.bend as Lo
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./rows.bend as R
import ./row_start.bend as Rw
import ./line.bend as Ln
import ./wide.bend as Wi
import ./aside.bend as As
import ./says_law.bend as Sl

# The sides
# ---------

def bare.seen(s: L.Side) -> {Ts.seen(Lo.bare(s)) == Ts.seen(s) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def hush.seen(+l: L.Link, +m: L.Link, +w: L.Who, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> {Ts.seen(L.Link.side(m, w)) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}:
  %bare.seen(L.Link.side(m, w)) : {_ == Ts.seen(L.Link.side(l, w)) : Ts.Seen}
  %bare.seen(L.Link.side(l, w)) : {Ts.seen(Lo.bare(L.Link.side(m, w))) == _ : Ts.Seen}
  Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), Lo.bare(L.Link.side(m, w)), Lo.bare(L.Link.side(l, w)), Rn.side.eq(l, m, w, e))

def bare.idle(s: L.Side) -> {L.Side.is_idle(Lo.bare(s)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}

def awake.hush(+l: L.Link, +m: L.Link, +w: L.Who, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}, h: R.Awake(l, w)) -> R.Awake(m, w):
  %bare.idle(L.Link.side(m, w)) : {_ == True{} : Bool}
  %Equal.sym(L.Side, Lo.bare(L.Link.side(m, w)), Lo.bare(L.Link.side(l, w)), Rn.side.eq(l, m, w, e)) : {L.Side.is_idle(_) == True{} : Bool}
  %Equal.sym(Bool, L.Side.is_idle(Lo.bare(L.Link.side(l, w))), L.Side.is_idle(L.Link.side(l, w)), bare.idle(L.Link.side(l, w))) : {_ == True{} : Bool}
  h

def keys.idle(s: L.Side, -t: L.Dict(U32)) -> {L.Side.is_idle(L.Side.with_keys(s, t)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}

def rekeyed(+l: L.Link, +w: L.Who, +t: L.Dict(U32)) -> L.Link:
  L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), t))

def awake.keys(+l: L.Link, +w: L.Who, +t: L.Dict(U32), h: R.Awake(l, w)) -> R.Awake(rekeyed(l, w, t), w):
  %Equal.sym(L.Side, L.Link.side(rekeyed(l, w, t), w), L.Side.with_keys(L.Link.side(l, w), t), Rw.side.set(l, w, L.Side.with_keys(L.Link.side(l, w), t))) : {L.Side.is_idle(_) == True{} : Bool}
  %Equal.sym(Bool, L.Side.is_idle(L.Side.with_keys(L.Link.side(l, w), t)), L.Side.is_idle(L.Link.side(l, w)), keys.idle(L.Link.side(l, w), t)) : {_ == True{} : Bool}
  h

def Seen.keys(s: Ts.Seen, t: L.Dict(U32)) -> Ts.Seen:
  match s:
    case Ts.Seen{v, _, o}:
      Ts.Seen{v, t, o}

def keys.seen(s: L.Side, -t: L.Dict(U32)) -> {Ts.seen(L.Side.with_keys(s, t)) == Seen.keys(Ts.seen(s), t) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rekeyed.seen(+l: L.Link, +w: L.Who, +t: L.Dict(U32)) -> {Ts.seen(L.Link.side(rekeyed(l, w, t), w)) == Seen.keys(Ts.seen(L.Link.side(l, w)), t) : Ts.Seen}:
  %Equal.sym(L.Side, L.Link.side(rekeyed(l, w, t), w), L.Side.with_keys(L.Link.side(l, w), t), Rw.side.set(l, w, L.Side.with_keys(L.Link.side(l, w), t))) : {Ts.seen(_) == Seen.keys(Ts.seen(L.Link.side(l, w)), t) : Ts.Seen}
  keys.seen(L.Link.side(l, w), t)

# The outside
# -----------

def four.keys(+d: I.Items(), +cs: L.Dict(L.Call), s: Ts.Seen, +t: L.Dict(U32), +k: U32) -> {Ts.out.of(d, cs, Seen.keys(s, t), k) == Rt.with4(Ts.out.of(d, cs, s, k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, t, k), n => I.item(d, n))) : Ta.Four}:
  match s:
    case Ts.Seen{_, _, _}:
      {==}

def out4.keys(+d: I.Items(), +l: L.Link, +m: L.Link, +t: L.Dict(U32), +k: U32, ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, es: {Ts.seen(L.Link.side(m, L.Who.out{})) == Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), t) : Ts.Seen}) ->
  {Ta.out4(d, m, k) == Rt.with4(Ta.out4(d, l, k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, t, k), n => I.item(d, n))) : Ta.Four}:
  +x = {I.by(U32, Bo.Item, Tr.Tree.get(~U32, t, k), n => I.item(d, n)) : Maybe<&2, Bo.Item>}
  %Equal.sym(Ta.Four, Ta.side4(d, m, L.Who.out{}, k), Ts.side.of(d, L.Link.calls(m), Ts.seen(L.Link.side(m, L.Who.out{})), L.Who.out{}, k), Ts.side.is(d, m, L.Who.out{}, k)) : {_ == Rt.with4(Ta.out4(d, l, k), x) : Ta.Four}
  %Equal.sym(Ta.Four, Ta.side4(d, l, L.Who.out{}, k), Ts.side.of(d, L.Link.calls(l), Ts.seen(L.Link.side(l, L.Who.out{})), L.Who.out{}, k), Ts.side.is(d, l, L.Who.out{}, k)) : {Ts.out.of(d, L.Link.calls(m), Ts.seen(L.Link.side(m, L.Who.out{})), k) == Rt.with4(_, x) : Ta.Four}
  %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), ec) : {Ts.out.of(d, _, Ts.seen(L.Link.side(m, L.Who.out{})), k) == Rt.with4(Ts.out.of(d, L.Link.calls(l), Ts.seen(L.Link.side(l, L.Who.out{})), k), x) : Ta.Four}
  %Equal.sym(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), t), es) : {Ts.out.of(d, L.Link.calls(l), _, k) == Rt.with4(Ts.out.of(d, L.Link.calls(l), Ts.seen(L.Link.side(l, L.Who.out{})), k), x) : Ta.Four}
  four.keys(d, L.Link.calls(l), Ts.seen(L.Link.side(l, L.Who.out{})), t, k)

# d, e: the items before and after. l, m: the link. t: the new keys. c: the cells of the talk after it
type Ke is Data:
  Ke{d: I.Items(), e: I.Items(), g: I.Ranks(), x: I.X, l: L.Link, m: L.Link, t: L.Dict(U32), u: Ro.Talk, c: Ro.Blocks()}

def Cells(-c: Ro.Blocks(), -t: L.Dict(U32), -e: I.Items()) -> Data:
  Ev.Every(k => {Ro.Table.get(~Bo.Item, c, k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, t, k), n => I.item(e, n)) : Maybe<&2, Bo.Item>})

def keys.know(q: Ke) -> Data:
  match q:
    case Ke{+d, +e, g, x, +l, +m, +t, +u, c}:
      K.P2(Wi.Spots(l, d, g, x), K.P2(Wi.Wide(l, d, e), K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, K.P2({Ts.seen(L.Link.side(m, L.Who.out{})) == Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), t) : Ts.Seen},
        K.P2(Cells(c, t, e), Ev.Every(k => {Ta.talk4(u, k) == Ta.out4(d, l, k) : Ta.Four}))))))

def keys.goal(q: Ke, +k: U32) -> Data:
  match q:
    case Ke{_, e, _, _, _, m, _, u, c}:
      {Ta.talk4(Sa.with(u, c), k) == Ta.out4(e, m, k) : Ta.Four}

def keys.each(+q: Ke, +h: keys.know(q), +k: U32) -> keys.goal(q, k):
  match q h:
    case Ke{+d, +e, +g, +x, +l, +m, +t, +u, +c} Tuple{+s, Tuple{+w, Tuple{ec, Tuple{es, Tuple{+hc, +ht}}}}}:
      +y = {I.by(U32, Bo.Item, Tr.Tree.get(~U32, t, k), n => I.item(e, n)) : Maybe<&2, Bo.Item>}
      %Equal.sym(Ta.Four, Ta.out4(e, m, k), Rt.with4(Ta.out4(e, l, k), y), out4.keys(e, l, m, t, k, ec, es)) : {Ta.talk4(Sa.with(u, c), k) == _ : Ta.Four}
      %Equal.sym(Ta.Four, Ta.out4(e, l, k), Ta.out4(d, l, k), Wi.out4(d, e, l, g, x, s, w, k)) : {Ta.talk4(Sa.with(u, c), k) == Rt.with4(_, y) : Ta.Four}
      %Ev.out(j => {Ta.talk4(u, j) == Ta.out4(d, l, j) : Ta.Four}, ht, k) : {Ta.talk4(Sa.with(u, c), k) == Rt.with4(_, y) : Ta.Four}
      %Ev.out(j => {Ro.Table.get(~Bo.Item, c, j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, t, j), n => I.item(e, n)) : Maybe<&2, Bo.Item>}, hc, k) : {Ta.talk4(Sa.with(u, c), k) == Rt.with4(Ta.talk4(u, k), _) : Ta.Four}
      Rt.with.tab(u, c, k)

# LAW: the talk of the outside with its new cells
def talks(+d: I.Items(), +e: I.Items(), +g: I.Ranks(), +x: I.X, +l: L.Link, +m: L.Link, +t: L.Dict(U32), +u: Ro.Talk, +c: Ro.Blocks(), +s: Wi.Spots(l, d, g, x), +w: Wi.Wide(l, d, e), +ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, +es: {Ts.seen(L.Link.side(m, L.Who.out{})) == Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), t) : Ts.Seen},
  +hc: Cells(c, t, e), ho: Op.Once(~Bo.Item, c), h: Sl.Talks(l, d, u)) -> Sl.Talks(m, e, Sa.with(u, c)):
  match h:
    case Tuple{+a, b}:
      Tuple{Ev.in(~Ke, ~keys.know, ~keys.goal, ~keys.each, Ke{d, e, g, x, l, m, t, u, c}, Tuple{s, Tuple{w, Tuple{ec, Tuple{es, Tuple{hc, a}}}}}), Rt.with.once(u, c, ho, b)}

# The roles
# ---------

type Two is Data:
  Two{d: I.Items(), e: I.Items(), g: I.Ranks(), x: I.X, l: L.Link, m: L.Link, w: L.Who}

def role.know(q: Two) -> Data:
  match q:
    case Two{+d, e, g, x, +l, m, +w}:
      K.P2(Wi.Spots(l, d, g, x), K.P2(Wi.Wide(l, d, e), K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, {Ts.seen(L.Link.side(m, w)) == Ts.seen(L.Link.side(l, w)) : Ts.Seen})))

def role.goal(q: Two, +k: U32) -> Data:
  match q:
    case Two{d, e, _, _, l, m, w}:
      Sl.Same.at(d, l, e, m, w, k)

def role.each(+q: Two, +h: role.know(q), +k: U32) -> role.goal(q, k):
  match q h:
    case Two{+d, +e, +g, +x, +l, +m, +w} Tuple{+s, Tuple{+wi, Tuple{ec, es}}}:
      Equal.trans(Ta.Four, Ta.role4(e, m, w, k), Ta.role4(e, l, w, k), Ta.role4(d, l, w, k), Ln.role.same(e, l, m, w, k, ec, es), Wi.role4(d, e, l, g, x, s, wi, w, k))

# LAW: the roles see nothing of it
def beside(+d: I.Items(), +e: I.Items(), +g: I.Ranks(), +x: I.X, +l: L.Link, +m: L.Link, +s: Wi.Spots(l, d, g, x), +w: Wi.Wide(l, d, e), +ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, e1: {Ts.seen(L.Link.side(m, L.Who.one{})) == Ts.seen(L.Link.side(l, L.Who.one{})) : Ts.Seen}, e2: {Ts.seen(L.Link.side(m, L.Who.two{})) == Ts.seen(L.Link.side(l, L.Who.two{})) : Ts.Seen}, n: As.Near(l, m)) -> Sl.Beside(d, l, e, m):
  Tuple{As.roles(l, m, n), Tuple{Ev.in(~Two, ~role.know, ~role.goal, ~role.each, Two{d, e, g, x, l, m, L.Who.one{}}, Tuple{s, Tuple{w, Tuple{ec, e1}}}), Tuple{Ev.in(~Two, ~role.know, ~role.goal, ~role.each, Two{d, e, g, x, l, m, L.Who.two{}}, Tuple{s, Tuple{w, Tuple{ec, e2}}}), As.older.calls(l, m, ec)}}}

# The blocks
# ----------

def bone.at(w: Pt.Path, t: L.Dict(L.Shape)) -> {Tp.at(Maybe<&2, L.Shape>, w, Tc.bones(t), None{}) == Tc.bone(Unit{}, Tp.at(Maybe<&2, L.Shape>, w, t, None{})) : Maybe<&2, L.Shape>}:
  match w t:
    case Pt.Path.here{} Tr.Tree.none{}:
      {==}
    case Pt.Path.lo{_} Tr.Tree.none{}:
      {==}
    case Pt.Path.hi{_} Tr.Tree.none{}:
      {==}
    case Pt.Path.here{} Tr.Tree.node{_, _, _}:
      {==}
    case Pt.Path.lo{r} Tr.Tree.node{_, a, _}:
      bone.at(r, a)
    case Pt.Path.hi{r} Tr.Tree.node{_, _, b}:
      bone.at(r, b)

def bone.get(+t: L.Dict(L.Shape), +k: U32) -> {Tr.Tree.get(~L.Shape, Tc.bones(t), k) == Tc.bone(Unit{}, Tr.Tree.get(~L.Shape, t, k)) : Maybe<&2, L.Shape>}:
  +w = Tp.way(Nu.n33(), k)
  %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.at(~Maybe<&2, L.Shape>, ~None{}, Tc.bones(t), k), Tp.at(Maybe<&2, L.Shape>, w, Tc.bones(t), None{}), Tp.at.of(~Maybe<&2, L.Shape>, ~None{}, Tc.bones(t), k)) : {_ == Tc.bone(Unit{}, Tr.Tree.get(~L.Shape, t, k)) : Maybe<&2, L.Shape>}
  %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.at(~Maybe<&2, L.Shape>, ~None{}, t, k), Tp.at(Maybe<&2, L.Shape>, w, t, None{}), Tp.at.of(~Maybe<&2, L.Shape>, ~None{}, t, k)) : {Tp.at(Maybe<&2, L.Shape>, w, Tc.bones(t), None{}) == Tc.bone(Unit{}, _) : Maybe<&2, L.Shape>}
  bone.at(w, t)

type Bo2 is Data:
  Bo2{l: L.Link, m: L.Link, e: Bl.Mean}

def bone.know(q: Bo2) -> Data:
  match q:
    case Bo2{+l, m, e}:
      K.P2({Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}, Bl.Blocks(l, e))

def bone.goal(q: Bo2, +k: U32) -> Data:
  match q:
    case Bo2{_, m, e}:
      Bl.Block.at(Tc.bone(Unit{}, I.shape(m, k)), e, k)

def bone.each(+q: Bo2, +h: bone.know(q), +k: U32) -> bone.goal(q, k):
  match q h:
    case Bo2{+l, +m, +e} Tuple{+a, +b}:
      %bone.get(L.Link.shapes(m), k) : Bl.Block.at(_, e, k)
      %Equal.sym(L.Dict(L.Shape), Tc.bones(L.Link.shapes(m)), Tc.bones(L.Link.shapes(l)), a) : Bl.Block.at(Tr.Tree.get(~L.Shape, _, k), e, k)
      %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, Tc.bones(L.Link.shapes(l)), k), Tc.bone(Unit{}, I.shape(l, k)), bone.get(L.Link.shapes(l), k)) : Bl.Block.at(_, e, k)
      Ev.out(j => Bl.Block.at(Tc.bone(Unit{}, I.shape(l, j)), e, j), b, k)

# LAW: the counts say nothing of the bytes
def blocks(+l: L.Link, +m: L.Link, +e: Bl.Mean, +h: {Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}, +b: Bl.Blocks(l, e)) -> Bl.Blocks(m, e):
  Ev.in(~Bo2, ~bone.know, ~bone.goal, ~bone.each, Bo2{l, m, e}, Tuple{h, b})
