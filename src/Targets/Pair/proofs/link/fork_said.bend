# The bond holds after a new call
# ===============================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../shared/target.bend as T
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
import ./rest.bend as Re
import ./stops.bend as St
import ./sees.bend as Se
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./release_run.bend as Rn
import ./rows.bend as R
import ./row_submit.bend as Su
import ./entries.bend as Et
import ./wake.bend as Wa
import ../../../../Shared/proofs/tree.bend as Tp
import ./left.bend as Gs
import ./build.bend as Nb
import ./relabel.bend as Rb
import ./going.bend as Go
import ./supply.bend as Su9
import ./bond.bend as Bd
import ./kids_read.bend as Kr
import ./new_block.bend as Nk
import ./fork_rest.bend as Fk
import ./fork_look.bend as Fo
import ./fork_born.bend as Fb
import ./add_call.bend as Ac
import ./fork_end.bend as Fe
import ./fork_choice.bend as Fc9
import ./fork_talks.bend as Ft9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The order of the calls
# ----------------------

def above(m: Maybe<&2, U32>, g: I.Ranks()) -> Nat:
  match m:
    case Some{k}:
      I.rank(g, k)
    case None{}:
      0n

type Rk4 is Data:
  Rk4{l: L.Link, g: I.Ranks(), c: U32, y: Nat}

def rk.know(q: Rk4) -> Data:
  match q:
    case Rk4{+l, _, +c, _}:
      Fo.New(l, c)

def rk.goal(q: Rk4, +j: U32) -> Data:
  match q:
    case Rk4{+l, +g, +c, +y}:
      Rb.On(I.c.has(l, j), {I.rank(Tr.Tree.add(~Nat, g, c, y), j) == I.rank(g, j) : Nat})

def rank.old(+l: L.Link, +g: I.Ranks(), +c: U32, +y: Nat, +j: U32, hn: Fo.New(l, c), hp: So(I.c.has(l, j))) -> {I.rank(Tr.Tree.add(~Nat, g, c, y), j) == I.rank(g, j) : Nat}:
  %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, g, c, y), j), Tb.pick(Nat, U32.is_eq(c, j), Some{y}, Tr.Tree.get(~Nat, g, j)), Tb.dict.add(~Nat, g, c, y, j)) : {Maybe.default(&2, Nat, _, 0n) == I.rank(g, j) : Nat}
  %Equal.sym(Bool, U32.is_eq(c, j), False{}, Fo.other(l, c, j, hn, hp)) : {Maybe.default(&2, Nat, Tb.pick(Nat, _, Some{y}, Tr.Tree.get(~Nat, g, j)), 0n) == I.rank(g, j) : Nat}
  {==}

def on.if(b: Bool, -P: Data, f: So(b) -> P) -> Rb.On(b, P):
  match b:
    case True{}:
      f({==})
    case False{}:
      Unit{}

def rk.each(+q: Rk4, +h: rk.know(q), +j: U32) -> rk.goal(q, j):
  match q:
    case Rk4{+l, +g, +c, +y}:
      on.if(I.c.has(l, j), {I.rank(Tr.Tree.add(~Nat, g, c, y), j) == I.rank(g, j) : Nat}, i => rank.old(l, g, c, y, j, h, i))

def ranks(+l: L.Link, +g: I.Ranks(), +c: U32, +y: Nat, +h: Fo.New(l, c)) -> Rb.Ranks(l, g, Tr.Tree.add(~Nat, g, c, y)):
  Ev.in(~Rk4, ~rk.know, ~rk.goal, ~rk.each, Rk4{l, g, c, y}, h)

type It is Data:
  It{l: L.Link, d: I.Items()}

def it.goal(q: It, +n: U32) -> Data:
  match q:
    case It{+l, +d}:
      Rb.On(I.l.node(l, n), {I.item(d, n) == I.item(d, n) : Maybe<&2, Bo.Item>})

def it.each(+q: It, +h: Unit, +n: U32) -> it.goal(q, n):
  match q:
    case It{+l, +d}:
      Nk.on.intro(I.l.node(l, n), {I.item(d, n) == I.item(d, n) : Maybe<&2, Bo.Item>}, {==})

def items.same(+l: L.Link, +d: I.Items()) -> Rb.Items(l, d, d):
  Ev.in(~It, ~q => Unit, ~it.goal, ~it.each, It{l, d}, Unit{})

# the parent is there
def Up.has(-l: L.Link, +under: Maybe<&2, U32>) -> Data:
  Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(l, j))))

type Ls is Data:
  Ls{l: L.Link, g: I.Ranks(), c: U32, under: Maybe<&2, U32>}

def ls.know(q: Ls) -> Data:
  match q:
    case Ls{+l, _, +c, +under}:
      K.P2(Fo.New(l, c), Up.has(l, under))

def ls.goal(q: Ls, +j: U32) -> Data:
  match q:
    case Ls{_, +g, +c, +under}:
      So(Tt.so(I.is_at(under, j), I.g.less(Tr.Tree.add(~Nat, g, c, 1n+above(under, g)), j, c)))

def ls.at(under: Maybe<&2, U32>, +l: L.Link, +g: I.Ranks(), +c: U32, +j: U32, +hn: Fo.New(l, c), +i: So(I.is_at(under, j)), hp: So(I.c.has(l, j))) -> So(I.g.less(Tr.Tree.add(~Nat, g, c, 1n+above(under, g)), j, c)):
  match under:
    case Some{+k}:
      %Equal.sym(U32, k, j, Q.eq.of(k, j, i)) : So(Nat.is_lt(I.rank(Tr.Tree.add(~Nat, g, c, 1n+I.rank(g, _)), j), I.rank(Tr.Tree.add(~Nat, g, c, 1n+I.rank(g, _)), c)))
      %Equal.sym(Nat, I.rank(Tr.Tree.add(~Nat, g, c, 1n+I.rank(g, j)), j), I.rank(g, j), rank.old(l, g, c, 1n+I.rank(g, j), j, hn, hp)) : So(Nat.is_lt(_, I.rank(Tr.Tree.add(~Nat, g, c, 1n+I.rank(g, j)), c)))
      %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, g, c, 1n+I.rank(g, j)), c), Some{1n+I.rank(g, j)}, Nk.got.new(~Nat, g, c, 1n+I.rank(g, j))) : So(Nat.is_lt(I.rank(g, j), Maybe.default(&2, Nat, _, 0n)))
      K.lt.next(I.rank(g, j))
    case None{}:
      K.ff(So(I.g.less(Tr.Tree.add(~Nat, g, c, 1n), j, c)), i)

def ls.each(+q: Ls, +h: ls.know(q), +j: U32) -> ls.goal(q, j):
  match q h:
    case Ls{+l, +g, +c, +under} Tuple{+hn, +a}:
      Nk.so.intro(I.is_at(under, j), I.g.less(Tr.Tree.add(~Nat, g, c, 1n+above(under, g)), j, c), +i => ls.at(under, l, g, c, j, hn, i, Rb.mp(I.is_at(under, j), I.c.has(l, j), Ev.out(z => So(Tt.so(I.is_at(under, z), I.c.has(l, z))), a, j), i)))

# Before the call
# ---------------

def free.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), -cs: L.Us(), -vs: L.Us(), f: Go.Going(l, d, g, h, cs, vs)) -> Su9.Free(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l)):
  match f:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a

def not.of(-b: Bool, h: {b == False{} : Bool}) -> So(Bool.not(b)):
  %Equal.sym(Bool, b, False{}, h) : So(Bool.not(_))
  {==}

def fresh(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +cs: L.Us(), +vs: L.Us(), +f: Go.Going(l, d, g, h, cs, vs)) -> Fo.New(l, L.Supply.next(Re.spare(Re.seen(l)))):
  not.of(I.c.has(l, L.Supply.next(Re.spare(Re.seen(l)))), Su9.next(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l), free.of(l, d, g, h, cs, vs, f)))

def no.if(b: Bool, h: So(b) -> Empty) -> So(Bool.not(b)):
  match b:
    case True{}:
      Empty.absurd(So(False{}), h({==}))
    case False{}:
      {==}

def runs.no(s: L.Side, h: So(L.Side.is_idle(s))) -> So(Bool.not(L.Side.runs(s))):
  Su.runs.no(s, h)

def named.at(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +w: L.Who, +c: U32, i: So(I.s.named(l, w, c)), hr: So(Bool.not(I.s.runs(l, w)))) -> So(I.c.open(l, c)):
  Se.and.l(I.c.open(l, c), I.c.from(l, c, w) && Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, w, c)), Se.and.r(I.s.awaits(l, w, c), I.c.open(l, c) && (I.c.from(l, c, w) && Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, w, c))),
    Rb.mp(Bool.not(I.s.runs(l, w)) && (Bool.not(I.x.over(I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, w)) && I.s.named(l, w, c)), I.s.awaits(l, w, c) && (I.c.open(l, c) && (I.c.from(l, c, w) && Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, w, c)))), Ge.named(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, w, c, 0, 0),
      Kr.and.of(Bool.not(I.s.runs(l, w)), I.s.named(l, w, c), hr, i))))

# nobody waits for a call that is not there
def named.no(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +w: L.Who, +c: U32, +hn: Fo.New(l, c), +aw: R.Awake(l, w)) -> So(Bool.not(I.s.named(l, w, c))):
  no.if(I.s.named(l, w, c), i => Fo.two.no(I.c.has(l, c), Rb.has.of(I.call(l, c), z => L.Call.is_open(z), named.at(l, d, g, old, w, c, i, runs.no(L.Link.side(l, w), aw))), hn))

def known(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +w: L.Who, +c: U32, +hn: Fo.New(l, c), +aw: R.Awake(l, w), ho: So(Bool.not(I.s.dead(l, L.Who.out{})))) -> Fc9.Known(l, w, c):
  Tuple{hn, Tuple{named.no(l, d, g, old, w, c, hn, aw), ho}}

# no call lists it
def part.no(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +k: U32, +c: U32, +hn: Fo.New(l, c)) -> So(Bool.not(I.c.part(l, k, c))):
  no.if(I.c.part(l, k, c), i => Fo.two.no(I.c.has(l, c), Rb.has.of(I.call(l, c), z => L.Call.is_open(z), Se.and.l(I.c.open(l, c), I.c.under(l, c, k), Rb.mp(I.c.part(l, k, c), I.c.open(l, c) && I.c.under(l, c, k), Ge.parts(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, L.Who.one{}, k, c, 0), i))), hn))

def lacks(m: Maybe<&2, L.Call>, -c: U32, hp: So(Maybe.is_some(&2, L.Call, m)), h: So(Bool.not(I.there(L.Call, m, x => L.Dict.has(~Unit, L.Call.parts(x), c))))) -> So(I.there(L.Call, m, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), c)))):
  match m:
    case Some{_}:
      h
    case None{}:
      hp

def parent(under: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +node: U32, +w: L.Who, +t: U32, +under2: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hn: Fo.New(l, L.Supply.next(Re.spare(Re.seen(l)))), +hp: Up.has(l, under)) -> Fk.Parent(under, L.Link.open(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under2, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, L.Supply.next(Re.spare(Re.seen(l)))), L.Supply.next(Re.spare(Re.seen(l)))):
  match under:
    case Some{+k}:
      +hk = {Rb.mp(U32.is_eq(k, k), I.c.has(l, k), Ev.out(z => So(Tt.so(I.is_at(Some{k}, z), I.c.has(l, z))), hp, k), At.eq.refl(k)) : So(I.c.has(l, k))}
      +b = {Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under2, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}) : L.Link}
      %Equal.sym(Bool, I.of(L.Link.open(b, w, t, L.Supply.next(Re.spare(Re.seen(l)))), k, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), L.Supply.next(Re.spare(Re.seen(l)))))), I.of(b, k, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), L.Supply.next(Re.spare(Re.seen(l)))))), At.of.to(b, L.Link.open(b, w, t, L.Supply.next(Re.spare(Re.seen(l)))), k, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), L.Supply.next(Re.spare(Re.seen(l))))), At.set.calls(b, w, L.Side.with_open(L.Link.side(b, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(b, w)), t, L.Supply.next(Re.spare(Re.seen(l)))))))) : So(_)
      %Equal.sym(Bool, I.of(b, k, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), L.Supply.next(Re.spare(Re.seen(l)))))), Tt.pick(U32.is_eq(L.Supply.next(Re.spare(Re.seen(l))), k), Bool.not(L.Dict.has(~Unit, L.Call.parts(L.Call{node, w, t, under2, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), L.Supply.next(Re.spare(Re.seen(l))))), I.of(l, k, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), L.Supply.next(Re.spare(Re.seen(l))))))), Nb.born.of(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under2, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, k, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), L.Supply.next(Re.spare(Re.seen(l))))))) : So(_)
      %Equal.sym(Bool, U32.is_eq(L.Supply.next(Re.spare(Re.seen(l))), k), False{}, Fo.other(l, L.Supply.next(Re.spare(Re.seen(l))), k, hn, hk)) : So(Tt.pick(_, Bool.not(L.Dict.has(~Unit, L.Call.parts(L.Call{node, w, t, under2, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), L.Supply.next(Re.spare(Re.seen(l))))), I.of(l, k, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), L.Supply.next(Re.spare(Re.seen(l))))))))
      lacks(I.call(l, k), L.Supply.next(Re.spare(Re.seen(l))), hk, part.no(l, d, g, old, k, L.Supply.next(Re.spare(Re.seen(l))), hn))
    case None{}:
      Unit{}

# The call itself
# ---------------

def put.other(+l: L.Link, +k: U32, +z: L.Call, +c: U32, +u: Maybe<&2, L.Call>, e: {U32.is_eq(k, c) == False{} : Bool}, h: {I.call(l, c) == u : Maybe<&2, L.Call>}) -> {I.call(L.Link.put(l, k, z), c) == u : Maybe<&2, L.Call>}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, k, z)), Tr.Tree.add(~L.Call, L.Link.calls(l), k, z), At.put.calls(l, k, z)) : {Tr.Tree.get(~L.Call, _, c) == u : Maybe<&2, L.Call>}
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), k, z), c), Tb.pick(L.Call, U32.is_eq(k, c), Some{z}, I.call(l, c)), Tb.dict.add(~L.Call, L.Link.calls(l), k, z, c)) : {_ == u : Maybe<&2, L.Call>}
  %Equal.sym(Bool, U32.is_eq(k, c), False{}, e) : {Tb.pick(L.Call, _, Some{z}, I.call(l, c)) == u : Maybe<&2, L.Call>}
  h

def edit.other(b: Bool, +l: L.Link, +k: U32, +z: L.Call, +c: U32, +u: Maybe<&2, L.Call>, e: {U32.is_eq(k, c) == False{} : Bool}, h: {I.call(l, c) == u : Maybe<&2, L.Call>}) -> {I.call(L.Link.edit.if(b, l, k, z), c) == u : Maybe<&2, L.Call>}:
  match b:
    case True{}:
      put.other(l, k, z, c, u, e, h)
    case False{}:
      h

def eq.flip(+a: U32, +b: U32, e: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  Fk.no.is(U32.is_eq(b, a), no.if(U32.is_eq(b, a), i => Fo.two.no(U32.is_eq(a, b), Rb.mp(U32.is_eq(b, a), U32.is_eq(a, b), At.eq.sym(b, a), i), not.of(U32.is_eq(a, b), e))))

def part.call(under: Maybe<&2, U32>, +l: L.Link, +l0: L.Link, +c: U32, +u: Maybe<&2, L.Call>, +hn: Fo.New(l0, c), +hp: Up.has(l0, under), h: {I.call(l, c) == u : Maybe<&2, L.Call>}) -> {I.call(L.Link.part(l, under, c), c) == u : Maybe<&2, L.Call>}:
  match under:
    case Some{+k}:
      edit.other(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, Nb.part.f(c, L.Link.call(l, k)), c, u, eq.flip(c, k, Fo.other(l0, c, k, hn, Rb.mp(U32.is_eq(k, k), I.c.has(l0, k), Ev.out(z => So(Tt.so(I.is_at(Some{k}, z), I.c.has(l0, z))), hp, k), At.eq.refl(k)))), h)
    case None{}:
      h

def new.call(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hn: Fo.New(l, L.Supply.next(Re.spare(Re.seen(l)))), +hp: Up.has(l, under)) -> {I.call(L.Link.part(L.Link.open(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, L.Supply.next(Re.spare(Re.seen(l)))), under, L.Supply.next(Re.spare(Re.seen(l)))), L.Supply.next(Re.spare(Re.seen(l)))) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}} : Maybe<&2, L.Call>}:
  part.call(under, L.Link.open(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, L.Supply.next(Re.spare(Re.seen(l)))), l, L.Supply.next(Re.spare(Re.seen(l))), Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}}, hn, hp, St.call.to(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), L.Link.open(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, L.Supply.next(Re.spare(Re.seen(l)))), L.Supply.next(Re.spare(Re.seen(l))), Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}}, At.set.calls(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, L.Supply.next(Re.spare(Re.seen(l)))))),
    (%Equal.sym(L.Dict(L.Call), L.Link.calls(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), Tr.Tree.add(~L.Call, L.Link.calls(l), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), Nb.born.calls(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})) : {Tr.Tree.get(~L.Call, _, L.Supply.next(Re.spare(Re.seen(l)))) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}} : Maybe<&2, L.Call>}; Tp.get.same(~L.Call, L.Link.calls(l), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}))))

type Uh is Data:
  Uh{l: L.Link, w: L.Who, under: Maybe<&2, U32>}

def uh.know(q: Uh) -> Data:
  match q:
    case Uh{+l, +w, +under}:
      Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.at(l, j, w) || I.c.stop(l, j, w))))

def uh.goal(q: Uh, +j: U32) -> Data:
  match q:
    case Uh{+l, _, +under}:
      So(Tt.so(I.is_at(under, j), I.c.has(l, j)))

def with.has(m: Maybe<&2, L.Call>, -w: L.Who, h: So(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), w)) || I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), w)))) -> So(Maybe.is_some(&2, L.Call, m)):
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

def uh.each(+q: Uh, +h: uh.know(q), +j: U32) -> uh.goal(q, j):
  match q:
    case Uh{+l, +w, +under}:
      Rb.so.map(I.is_at(under, j), I.c.at(l, j, w) || I.c.stop(l, j, w), I.c.has(l, j), Ev.out(z => So(Tt.so(I.is_at(under, z), I.c.at(l, z, w) || I.c.stop(l, z, w))), h, j), _ => i => with.has(I.call(l, j), w, i))

# LAW: the call is there, and nobody has it
def mid(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +fd: So(I.l.node(l, node)), +fo: So(Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, node)))), +ne: Su9.Fa(L.Supply.is_full(Re.spare(Re.seen(l)))), +ft: Ev.Every(j => So(Bool.not(I.s.open(l, w, t, j)))), +fl: So(Bool.not(I.s.dead(l, w))), +fu: Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.at(l, j, w) || I.c.stop(l, j, w)))), +fw: So(Tt.pick(L.Who.is_same(w, L.Who.out{}), Bool.not(L.Link.main(l)) && (Bool.not(Maybe.is_some(&2, U32, under)) && Bool.not(Maybe.is_some(&2, U32, root))), Tt.same(Maybe.is_some(&2, U32, root), Bool.not(L.Link.main(l))) && Tt.same(Maybe.is_some(&2, U32, under), Bool.not(L.Link.main(l) && L.Who.is_same(w, L.Who.one{}))))), +fr: Ev.Every(k => Ev.Every(r => So(Tt.so(I.is_at(under, k), Tt.same(I.is_at(root, r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r))))))), +f: Go.Going(l, d, g, h, Nil{}, [node])) -> Fe.Mid(l, L.Link.part(L.Link.open(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, L.Supply.next(Re.spare(Re.seen(l)))), under, L.Supply.next(Re.spare(Re.seen(l)))), d, Tr.Tree.add(~Nat, g, L.Supply.next(Re.spare(Re.seen(l))), 1n+above(under, g)), h, L.Supply.next(Re.spare(Re.seen(l))), node, w, t, under, root, Tr.Tree.none{}, Tr.Tree.none{}):
  +hn = {fresh(l, d, g, h, Nil{}, [node], f) : Fo.New(l, L.Supply.next(Re.spare(Re.seen(l))))}
  +hp = {Ev.in(~Uh, ~uh.know, ~uh.goal, ~uh.each, Uh{l, w, under}, fu) : Up.has(l, under)}
  +old = {Go.spots(l, d, g, h, Nil{}, [node], f) : W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y))}
  Tuple{Ac.add_call(l, d, Tr.Tree.add(~Nat, g, L.Supply.next(Re.spare(Re.seen(l))), 1n+above(under, g)), L.Supply.next(Re.spare(Re.seen(l))), L.Supply.take(Re.spare(Re.seen(l))), node, w, t, under, root, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, Rb.spots(l, d, d, g, Tr.Tree.add(~Nat, g, L.Supply.next(Re.spare(Re.seen(l))), 1n+above(under, g)), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, items.same(l, d), ranks(l, g, L.Supply.next(Re.spare(Re.seen(l))), 1n+above(under, g), hn)), hn, ft, fl, fo, fd, fu,
      Ev.in(~Ls, ~ls.know, ~ls.goal, ~ls.each, Ls{l, g, L.Supply.next(Re.spare(Re.seen(l))), under}, Tuple{hn, hp}), fw, fr),
    Tuple{Fb.rest(l, d, g, h, node, w, t, under, root, Fo.none.is(I.call(l, L.Supply.next(Re.spare(Re.seen(l)))), hn), ne, parent(under, l, d, g, old, node, w, t, under, root, hn, hp), f), Tuple{new.call(l, d, g, h, node, w, t, under, root, hn, hp), Fb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), node, w, t, under, root)}}}

# After the choice
# ----------------

def born.fewer(-l: L.Link, -n: L.Link, -w: L.Who, -t: U32, -c: U32, -y: L.Call, b: Fb.Born(l, n, w, t, c, y)) -> Rn.Fewer(l, n):
  match b:
    case Tuple{_, Tuple{_, Tuple{_, a}}}:
      a

def close.at(+p: Bd.P, +l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +u: Ro.Talk, +c: U32, +node: U32, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +of: Pa.Offer, +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +hb: Bl.Blocks(l, Bl.Mean{d, b, o, Bd.P.ns(p)}), +wg: Et.Weighs(h, b), ow: Bd.Own(l, d, Bd.P.w(p), u), aw: R.Awake(l, Bd.P.w(p)), st: Bd.Seats(l, d, Bd.P.w(p), p), lf: {Gs.left(l) == Bd.P.left(p) : Gs.Left},
  +ho: {Ro.Item.offer(I.item(d, node)) == Some{of} : Maybe<&2, Pa.Offer>}, t0: Ro.Claim.holds(Bd.P.r(p), Ro.Claim.real{of}), tk: Tk.Tokens(Bd.P.r(p), l, d), x: K.P2(St.Fine(n, Wa.plain(d, g2, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Fb.Born(l, n, Bd.P.w(p), t, c, Fe.gone(to, node, Bd.P.w(p), t, under, root, Tr.Tree.none{}, Tr.Tree.none{})))) ->
  Bd.Bonds(p, n, Bd.Z{d, g2, h, b, o}, Ft9.add(Bd.P.w(p), u, t, under, of)):
  match x:
    case Tuple{f, +e}:
      Tuple{Tuple{f, Tuple{Bl.fewer(l, n, Bl.Mean{d, b, o, Bd.P.ns(p)}, born.fewer(l, n, Bd.P.w(p), t, c, Fe.gone(to, node, Bd.P.w(p), t, under, root, Tr.Tree.none{}, Tr.Tree.none{}), e), hb), Tuple{wg, Tuple{Bd.own.of(n, d, Bd.P.w(p), Ft9.add(Bd.P.w(p), u, t, under, of), Ft9.tabs(l, n, d, g, c, node, Bd.P.w(p), t, under, root, Tr.Tree.none{}, Tr.Tree.none{}, to, old, hn, e, u, of, ho, Bd.own.to(l, d, Bd.P.w(p), u, ow))),
        Tuple{Ft9.awake(l, n, d, g, c, node, Bd.P.w(p), t, under, root, Tr.Tree.none{}, Tr.Tree.none{}, to, old, hn, e, Bd.P.w(p), aw), Tuple{Ft9.seats(l, n, d, g, c, node, Bd.P.w(p), t, under, root, Tr.Tree.none{}, Tr.Tree.none{}, to, old, hn, e, p, st), Equal.trans(Gs.Left, Gs.left(n), Gs.left(l), Bd.P.left(p), Fc9.left(l, n, Bd.P.w(p), t, c, Fe.gone(to, node, Bd.P.w(p), t, under, root, Tr.Tree.none{}, Tr.Tree.none{}), e), lf)}}}}}}, Ft9.tokens(l, n, d, g, c, node, Bd.P.w(p), t, under, root, Tr.Tree.none{}, Tr.Tree.none{}, to, old, hn, e, Bd.P.r(p), of, ho, t0, tk)}

# LAW: the bond with the new call
def close(+p: Bd.P, +l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +u: Ro.Talk, +c: U32, +node: U32, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +of: Pa.Offer, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +hb: Bl.Blocks(l, Bl.Mean{d, b, o, Bd.P.ns(p)}), +wg: Et.Weighs(h, b), ow: Bd.Own(l, d, Bd.P.w(p), u), aw: R.Awake(l, Bd.P.w(p)), st: Bd.Seats(l, d, Bd.P.w(p), p), lf: {Gs.left(l) == Bd.P.left(p) : Gs.Left},
  +ho: {Ro.Item.offer(I.item(d, node)) == Some{of} : Maybe<&2, Pa.Offer>}, t0: Ro.Claim.holds(Bd.P.r(p), Ro.Claim.real{of}), tk: Tk.Tokens(Bd.P.r(p), l, d), x: Fe.End(l, n, d, g2, h, c, node, Bd.P.w(p), t, under, root, Tr.Tree.none{}, Tr.Tree.none{})) ->
  Bd.Bonds(p, n, Bd.Z{d, g2, h, b, o}, Ft9.add(Bd.P.w(p), u, t, under, of)):
  (+to, +e) = x
  close.at(p, l, n, d, g, g2, h, b, o, u, c, node, t, under, root, of, to, old, hn, hb, wg, ow, aw, st, lf, ho, t0, tk, e)
