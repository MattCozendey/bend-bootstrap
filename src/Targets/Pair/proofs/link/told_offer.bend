# Link.offer, whatever the places are
# ===================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./firm.bend as Fm
import ./answer.bend as An
import ./serve.bend as Sv
import ./build.bend as Nb
import ./add_near.bend as Ad
import ./told_born.bend as Br
import ./told_send.bend as Sn

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# It is back
# ----------

# LAW: nobody gets it, and its parent may have to stop
def no(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due, +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hx: {I.call(l, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}} : Maybe<&2, L.Call>},
  +hl: Sn.Listed(l, c, under), f: St.Fine(l, Br.M(d, g, h, [c], [c], ov, di), Nil{}, 0n, 0n)) -> Sv.Sent(l, L.Link.no(l, c), Br.M(d, g, h, Nil{}, Nil{}, ov, di), 0n, c, Sv.Fresh{node, w, t, under, root}):
  match f:
    case Tuple{+old, +r}:
      +y = {L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      +z = {L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      +p = {L.Link.put(l, c, z) : L.Link}
      +a = {L.Link.far(p, w, c) : L.Link}
      +b = {L.Dict.has(~Unit, L.Side.awaits(L.Link.side(a, w)), c) : Bool}
      +m = {L.Link.push(a, w, b, L.What.answer{}, c) : L.Link}
      +e = {Sv.far.push(l, c, z, w, b) : Sv.Only(l, m, c, z)}
      +g1 = {Tuple{An.answer(l, d, g, c, node, w, t, under, root, L.Runs.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, [c], Nil{}, Nil{}, [c], Nil{}, ov, di, hx, old, {==}),
          Rs.rest.push(a, w, b, L.What.answer{}, c, h, 0n, 0n, Rs.rest.far(p, w, c, h, 0n, 0n, Rs.rest.put(l, h, c, y, z, 0n, 0n, 0n, 0n, hx, {==}, Rs.fits.of(l, h, 0n, 0n, c, y, hx, r), Rs.step.same(0n, I.one_if(Maybe.is_some(&2, U32, under)), 0n, 0n), r)))} : St.Fine(m, Br.M(d, g, h, [c], [c], ov, di), Nil{}, 0n, 0n)}
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{y}, hx) : Sv.Sent(l, L.Link.answer.if(L.Call.is_open(St.read(_)) && L.Answer.is_none(L.Call.answer(St.read(_))), l, c, St.read(_), L.Answer.local{}), Br.M(d, g, h, Nil{}, Nil{}, ov, di), 0n, c, Sv.Fresh{node, w, t, under, root})
      Tuple{L.Runs.none{}, Tuple{L.Answer.local{}, Tuple{Sn.back.part(l, m, d, g, h, ov, di, c, node, w, t, under, root, hx, hl, e, g1), Tuple{{==}, e}}}}

# What does not change it
# -----------------------

# only what a side keeps of its calls, and the places
def Alike(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, Fm.Same(l, m))

def only.from(-l: L.Link, +k: L.Link, -m: L.Link, +c: U32, -y: L.Call, a: Alike(l, k), e: Sv.Only(k, m, c, y)) -> Sv.Only(l, m, c, y):
  match a e:
    case Tuple{+a1, a2} Tuple{e1, e2}:
      Tuple{(%a1 : {L.Link.calls(m) == Tr.Tree.add(~L.Call, _, c, y) : L.Dict(L.Call)}; e1), Fm.then(l, k, m, a2, e2)}

def sent.from(+l: L.Link, +k: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, +c: U32, +x: Sv.Fresh, +a: Alike(l, k), s: Sv.Sent(k, m, q, p, c, x)) -> Sv.Sent(l, m, q, p, c, x):
  match s:
    case Tuple{+r, Tuple{+n, Tuple{f, Tuple{h, e}}}}:
      Tuple{r, Tuple{n, Tuple{f, Tuple{h, only.from(l, k, m, c, Sv.call(x, r, n), a, e)}}}}

type Args is Data:
  Args{d: I.Items(), g: I.Ranks(), h: Re.Held, ov: Maybe<&2, L.Who>, di: I.Due}

def Args.ov(q: Args) -> Maybe<&2, L.Who>:
  match q:
    case Args{_, _, _, ov, _}:
      ov

def Args.di(q: Args) -> I.Due:
  match q:
    case Args{_, _, _, _, di}:
      di

def mid(q: Args) -> St.Mid:
  match q:
    case Args{d, g, h, ov, di}:
      Br.M(d, g, h, Nil{}, Nil{}, ov, di)

# v is to have it near when it goes to the other role
def Near(+l: L.Link, +m: L.Link, +q: Args, +b: Bool, +c: U32, +x: Sv.Fresh, +v: L.Who) -> Data:
  K.P2(Alike(l, m), K.P2(Sv.Waits(m, mid(q), 0n, c, x), So(Tt.so(b, I.s.near(m, v, c)))))

def near.set(+l: L.Link, +v: L.Who, +c: U32) -> So(I.s.near(L.Link.set(l, v, L.Side.with_near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c))), v, c)):
  +s = {L.Side.with_near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c)) : L.Side}
  %Equal.sym(Bool, I.s.near(L.Link.set(l, v, s), v, c), Tt.pick(L.Who.is_same(v, v), L.Dict.has(~Unit, L.Side.near(s), c), I.s.near(l, v, c)), At.set.new(l, v, s, v, z => L.Dict.has(~Unit, L.Side.near(z), c))) : So(_)
  %Equal.sym(Bool, L.Who.is_same(v, v), True{}, At.who.refl(v)) : So(Tt.pick(_, L.Dict.has(~Unit, L.Side.near(s), c), I.s.near(l, v, c)))
  %Equal.sym(Bool, L.Dict.has(~Unit, L.Side.near(s), c), Tt.pick(U32.is_eq(c, c), True{}, L.Dict.has(~Unit, L.Side.near(L.Link.side(l, v)), c)), Nb.near.in(L.Link.side(l, v), c, c)) : So(_)
  %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : So(Tt.pick(_, True{}, L.Dict.has(~Unit, L.Side.near(L.Link.side(l, v)), c)))
  {==}

def near.if(b: Bool, +l: L.Link, +q: Args, +c: U32, +x: Sv.Fresh, +v: L.Who, w0: Sv.Waits(l, mid(q), 0n, c, x)) -> Near(l, L.Link.nears(b, l, v, c), q, b, c, x, v):
  match b q w0:
    case True{} Args{+d, +g, +h, +ov, +di} Tuple{Tuple{+old, Tuple{+tb, +fi}}, +hx}:
      +s = {L.Side.with_near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c)) : L.Side}
      +m = {L.Link.set(l, v, s) : L.Link}
      +ec = {At.set.calls(l, v, s) : {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}
      Tuple{Tuple{ec, Fm.nears(l, v, c)},
        Tuple{Tuple{Tuple{Ad.add_near(l, d, g, v, c, Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, ov, di, old),
              Rs.rest.keep(l, m, h, 0n, 0n, Re.set.seen(l, v, s, Re.far.kept(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c))), ec, Rs.fitted.set(l, v, s, Rs.fit.near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c), Rs.fitted.at(l, v, fi)), fi), tb)},
            (%Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), ec) : {Tr.Tree.get(~L.Call, _, c) == Some{Sv.call(x, L.Runs.none{}, L.Answer.none{})} : Maybe<&2, L.Call>}; hx)}, near.set(l, v, c)}}
    case False{} +q1 +w1:
      Tuple{Tuple{{==}, {==}}, Tuple{w1, {==}}}

# Whether it can go there
# -----------------------

def same.dead(+l: L.Link, +m: L.Link, +w: L.Who, e: Fm.Same(l, m)) -> {I.s.dead(m, w) == I.s.dead(l, w) : Bool}:
  %Fm.dead.is(L.Link.side(m, w)) : {_ == I.s.dead(l, w) : Bool}
  %Fm.dead.is(L.Link.side(l, w)) : {Fm.Still.dead(Fm.still(L.Link.side(m, w))) == _ : Bool}
  Equal.cong(Fm.Still, Bool, z => Fm.Still.dead(z), Fm.still(L.Link.side(m, w)), Fm.still(L.Link.side(l, w)), Fm.side(l, m, w, e))

# v gives it to w
def Can(+m: L.Link, +v: L.Who, +w: L.Who, +c: U32) -> Data:
  K.P2(So(Bool.not(I.s.dead(m, w))), K.P2(So(Tt.so(L.Link.main(m), Bool.not(L.Who.is_same(w, L.Who.one{})))), K.P2(So(Bool.not(L.Who.is_same(v, w))), So(Tt.so(L.Runs.is_near(L.Runs.new{w}), L.Who.is_same(v, L.Who.out{}) || I.s.near(m, v, c))))))

def or.right(a: Bool, -b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.left(a: Bool, -b: Bool, h: So(a)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(So(b), h)

def can.role(+l: L.Link, +m: L.Link, +v: L.Who, +w: L.Who, +c: U32, hv: So(Bool.not(L.Who.is_same(v, w))), +hc: So(L.Link.can(l, w, c)), +e: Fm.Same(l, m), hn: So(Tt.so(L.Link.can(l, w, c), I.s.near(m, v, c)))) -> K.P2(So(Bool.not(I.s.dead(m, w))), K.P2(So(Tt.so(L.Link.main(m), Bool.not(L.Who.is_same(w, L.Who.one{})))), K.P2(So(Bool.not(L.Who.is_same(v, w))), So(L.Who.is_same(v, L.Who.out{}) || I.s.near(m, v, c))))):
  +d = {Sv.can.dead(l, w, c, hc) : K.P2(So(Bool.not(I.s.dead(l, w))), So(Tt.so(L.Link.main(l), Bool.not(L.Who.is_same(w, L.Who.one{})))))}
  Tuple{(%Equal.sym(Bool, I.s.dead(m, w), I.s.dead(l, w), same.dead(l, m, w, e)) : So(Bool.not(_)); K.p2.fst(So(Bool.not(I.s.dead(l, w))), So(Tt.so(L.Link.main(l), Bool.not(L.Who.is_same(w, L.Who.one{})))), d)),
    Tuple{(%Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Fm.main(l, m, e)) : So(Tt.so(_, Bool.not(L.Who.is_same(w, L.Who.one{})))); K.p2.snd(So(Bool.not(I.s.dead(l, w))), So(Tt.so(L.Link.main(l), Bool.not(L.Who.is_same(w, L.Who.one{})))), d)),
      Tuple{hv, or.right(L.Who.is_same(v, L.Who.out{}), I.s.near(m, v, c), (%hc : So(Tt.so(_, I.s.near(m, v, c))); hn))}}}

def can.of(w: L.Who, +l: L.Link, +m: L.Link, +v: L.Who, +c: U32, ho: So(Bool.not(I.s.dead(l, L.Who.out{}))), +hb: So(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(l, w, c))), +e: Fm.Same(l, m), hn: So(Tt.so(L.Link.can(l, w, c), I.s.near(m, v, c)))) -> Can(m, v, w, c):
  match w:
    case L.Who.one{}:
      can.role(l, m, v, L.Who.one{}, c, K.and.l(Bool.not(L.Who.is_same(v, L.Who.one{})), L.Link.can(l, L.Who.one{}, c), hb), K.and.r(Bool.not(L.Who.is_same(v, L.Who.one{})), L.Link.can(l, L.Who.one{}, c), hb), e, hn)
    case L.Who.two{}:
      can.role(l, m, v, L.Who.two{}, c, K.and.l(Bool.not(L.Who.is_same(v, L.Who.two{})), L.Link.can(l, L.Who.two{}, c), hb), K.and.r(Bool.not(L.Who.is_same(v, L.Who.two{})), L.Link.can(l, L.Who.two{}, c), hb), e, hn)
    case L.Who.out{}:
      Tuple{(%Equal.sym(Bool, I.s.dead(m, L.Who.out{}), I.s.dead(l, L.Who.out{}), same.dead(l, m, L.Who.out{}, e)) : So(Bool.not(_)); ho), Tuple{Sv.so.true(L.Link.main(m)), Tuple{K.and.l(Bool.not(L.Who.is_same(v, L.Who.out{})), True{}, hb), {==}}}}

# To somebody
# -----------

def there(+q: Args, +m: L.Link, +c: U32, +node: U32, +v: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +w: L.Who, h: So(Tt.so(L.Runs.is_near(L.Runs.new{w}), L.Who.is_same(v, L.Who.out{}) || I.s.near(m, v, c))), ho: So(I.x.over(Br.X0(Args.ov(q), Args.di(q)), v))) -> Sv.Free(m, mid(q), c, v, w):
  match q:
    case Args{+d, +g, +h1, +ov, +di}:
      Tuple{h, or.right(I.s.runs(m, v), I.x.over(I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, ov, di}, v) || Bool.not(I.s.named(m, v, c)), or.left(I.x.over(I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, ov, di}, v), Bool.not(I.s.named(m, v, c)), ho))}

def give(+m: L.Link, +q: Args, +c: U32, +node: U32, +v: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +w: L.Who, +ho: So(I.x.over(Br.X0(Args.ov(q), Args.di(q)), v)), w0: Sv.Waits(m, mid(q), 0n, c, Sv.Fresh{node, v, t, under, root}), h: Can(m, v, w, c)) ->
  Sv.Sent(m, L.Link.send(True{}, m, c, w, z => z), Sv.done(mid(q)), 0n, c, Sv.Fresh{node, v, t, under, root}):
  match h:
    case Tuple{hd, Tuple{hm, Tuple{hv, hn}}}:
      Sv.give(m, mid(q), 0n, c, Sv.Fresh{node, v, t, under, root}, w, w0, hd, hm, hv, there(q, m, c, node, v, t, under, root, w, hn, ho))

def to(+l: L.Link, +v: L.Who, +w: L.Who, +c: U32) -> Bool:
  Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(l, w, c))

# what comes of it
def Offered(+l: L.Link, +m: L.Link, +q: Args, +c: U32, +x: Sv.Fresh) -> Type:
  Sv.Sent(l, m, Sv.done(mid(q)), 0n, c, x)

def sends(b: Bool, +l: L.Link, +q: Args, +c: U32, +node: U32, +v: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +w: L.Who, +hb: {to(l, v, w, c) == b : Bool}, +hv: So(I.x.over(Br.X0(Args.ov(q), Args.di(q)), v)), ho: So(Bool.not(I.s.dead(l, L.Who.out{}))),
  h: Near(l, L.Link.nears(L.Link.can(l, w, c), l, v, c), q, L.Link.can(l, w, c), c, Sv.Fresh{node, v, t, under, root}, v)) ->
  Offered(l, L.Link.send(b, L.Link.nears(L.Link.can(l, w, c), l, v, c), c, w, k => L.Link.no(k, c)), q, c, Sv.Fresh{node, v, t, under, root}):
  match b h:
    case True{} Tuple{+a, Tuple{+w0, hn}}:
      +m = {L.Link.nears(L.Link.can(l, w, c), l, v, c) : L.Link}
      sent.from(l, m, L.Link.send(True{}, m, c, w, z => z), Sv.done(mid(q)), 0n, c, Sv.Fresh{node, v, t, under, root}, a, give(m, q, c, node, v, t, under, root, w, hv, w0, can.of(w, l, m, v, c, ho, hb, K.p2.snd({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, Fm.Same(l, m), a), hn)))
    case False{} Tuple{+a, Tuple{+w0, _}}:
      +m = {L.Link.nears(L.Link.can(l, w, c), l, v, c) : L.Link}
      sent.from(l, m, L.Link.no(m, c), Sv.done(mid(q)), 0n, c, Sv.Fresh{node, v, t, under, root}, a, Sv.no(m, mid(q), 0n, c, Sv.Fresh{node, v, t, under, root}, w0))

def goes(+l: L.Link, +q: Args, +c: U32, +node: U32, +v: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +w: L.Who, +hv: So(I.x.over(Br.X0(Args.ov(q), Args.di(q)), v)), ho: So(Bool.not(I.s.dead(l, L.Who.out{}))), w0: Sv.Waits(l, mid(q), 0n, c, Sv.Fresh{node, v, t, under, root})) ->
  Offered(l, L.Link.send(to(l, v, w, c), L.Link.nears(L.Link.can(l, w, c), l, v, c), c, w, k => L.Link.no(k, c)), q, c, Sv.Fresh{node, v, t, under, root}):
  sends(to(l, v, w, c), l, q, c, node, v, t, under, root, w, {==}, hv, ho, near.if(L.Link.can(l, w, c), l, q, c, Sv.Fresh{node, v, t, under, root}, v, w0))

def shift.alike(+l: L.Link, +ps: List<&2, L.Who>) -> Alike(l, Sv.placed(l, ps)):
  Tuple{Sv.shift.calls(l, ps), Sv.shift.firm(l, ps)}

# LAW: whatever the places are
def place(l: L.Link, +q: Args, +c: U32, +node: U32, +v: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hv: So(I.x.over(Br.X0(Args.ov(q), Args.di(q)), v)), +ho: So(Bool.not(I.s.dead(l, L.Who.out{}))), +w0: Sv.Waits(l, mid(q), 0n, c, Sv.Fresh{node, v, t, under, root})) -> Offered(l, L.Link.offer(True{}, l, c, v), q, c, Sv.Fresh{node, v, t, under, root}):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Con{+w, +ps}, +ask, +asked, +loose, +gone}:
      +a = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, Con{w, ps}, ask, asked, loose, gone} : L.Link}
      +b = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, ps, ask, asked, loose, gone} : L.Link}
      sent.from(a, b, L.Link.send(to(b, v, w, c), L.Link.nears(L.Link.can(b, w, c), b, v, c), c, w, k => L.Link.no(k, c)), Sv.done(mid(q)), 0n, c, Sv.Fresh{node, v, t, under, root}, shift.alike(a, ps),
        goes(b, q, c, node, v, t, under, root, w, hv, ho, Sv.shift(a, ps, mid(q), 0n, c, Sv.Fresh{node, v, t, under, root}, w0)))
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Nil{}, +ask, +asked, +loose, +gone}:
      Sv.no(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, asked, loose, gone}, mid(q), 0n, c, Sv.Fresh{node, v, t, under, root}, w0)

# LAW: Link.offer. When its parent has to stop, the call is back at once
def offer(b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due, +c: U32, +node: U32, +v: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hx: {I.call(l, c) == Some{L.Call{node, v, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}} : Maybe<&2, L.Call>},
  +hl: Sn.Listed(l, c, under), hg: {b == True{} : Bool} -> Sn.Goes(l, under), hv: So(I.x.over(Br.X0(ov, di), v)), ho: So(Bool.not(I.s.dead(l, L.Who.out{}))), f: St.Fine(l, Br.M(d, g, h, [c], [c], ov, di), Nil{}, 0n, 0n)) ->
  Sv.Sent(l, L.Link.offer(b, l, c, v), Br.M(d, g, h, Nil{}, Nil{}, ov, di), 0n, c, Sv.Fresh{node, v, t, under, root}):
  match b:
    case True{}:
      place(l, Args{d, g, h, ov, di}, c, node, v, t, under, root, hv, ho, Sn.waits(l, d, g, h, ov, di, c, node, v, t, under, root, hx, hl, hg({==}), f))
    case False{}:
      no(l, d, g, h, ov, di, c, node, v, t, under, root, hx, hl, f)
