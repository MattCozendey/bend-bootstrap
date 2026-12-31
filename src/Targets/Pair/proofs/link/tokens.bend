# What one may count on
# =====================
#
# A call that nobody heard of yet comes with one proof that the program needs it, and an open call with a value comes with one proof that the value is right. Such a proof is a Type, so it can be used once.
# The tokens of a link are these proofs, in the order of a list of calls. A call that is twice in the list has one token.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../partner.bend as Pa
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./traces.bend as Tc

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# One call
# --------

def Real(+r: Ro.Run, o: Maybe<&2, Pa.Offer>) -> Type:
  match o:
    case Some{t}:
      Ro.Claim.holds(r, Ro.Claim.real{t})
    case None{}:
      Unit

def Gives(+r: Ro.Run, o: Maybe<&2, Pa.Offer>, v: Maybe<&2, Fl.Val>) -> Type:
  match o v:
    case Some{t} Some{x}:
      Ro.Claim.holds(r, Ro.Claim.gives{t, x})
    case _ _:
      Unit

def New(+r: Ro.Run, +d: I.Items(), n: Maybe<&2, Tc.Has>) -> Type:
  match n:
    case Some{Tc.Has{node, _, _}}:
      Real(r, Ro.Item.offer(I.item(d, node)))
    case None{}:
      Unit

def Val(+r: Ro.Run, +d: I.Items(), v: Maybe<&2, Tc.Val>) -> Type:
  match v:
    case Some{Tc.Val{node, u}}:
      Gives(r, Ro.Item.offer(I.item(d, node)), Ro.Item.value(I.item(d, u)))
    case None{}:
      Unit

def Tok(+r: Ro.Run, -l: L.Link, +d: I.Items(), +c: U32) -> Type:
  New(r, d, Tc.new(l, c)) & Val(r, d, Tc.val(l, c))

def Tok.if(b: Bool, +r: Ro.Run, -l: L.Link, +d: I.Items(), +c: U32) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Tok(r, l, d, c)

# xs: the calls that come without one
def Toks(cs: L.Us(), +xs: L.Us(), +r: Ro.Run, -l: L.Link, +d: I.Items()) -> Type:
  match cs:
    case Nil{}:
      Unit
    case Con{+c, rest}:
      Tok.if(I.has(xs, c), r, l, d, c) & Toks(rest, Con{c, xs}, r, l, d)

# Another link, or another list
# -----------------------------

def Ok.at(y: Bool, x: Bool, -l: L.Link, -m: L.Link, +k: U32) -> Data:
  match y x:
    case True{} _:
      Unit
    case False{} False{}:
      K.P2(Tc.Few(Tc.Has, Tc.new(m, k), Tc.new(l, k)), Tc.Few(Tc.Val, Tc.val(m, k), Tc.val(l, k)))
    case False{} True{}:
      K.P2({Tc.new(m, k) == None{} : Maybe<&2, Tc.Has>}, {Tc.val(m, k) == None{} : Maybe<&2, Tc.Val>})

def Ok(-l: L.Link, -m: L.Link, +xs: L.Us(), +ys: L.Us()) -> Data:
  Ev.Every(k => Ok.at(I.has(ys, k), I.has(xs, k), l, m, k))

def new.few(n: Maybe<&2, Tc.Has>, -a: Maybe<&2, Tc.Has>, +r: Ro.Run, -d: I.Items(), f: Tc.Few(Tc.Has, n, a), t: New(r, d, a)) -> New(r, d, n):
  match n:
    case Some{Tc.Has{node, w, root}}:
      %f : New(r, d, _)
      t
    case None{}:
      Unit{}

def val.few(n: Maybe<&2, Tc.Val>, -a: Maybe<&2, Tc.Val>, +r: Ro.Run, -d: I.Items(), f: Tc.Few(Tc.Val, n, a), t: Val(r, d, a)) -> Val(r, d, n):
  match n:
    case Some{Tc.Val{node, u}}:
      %f : Val(r, d, _)
      t
    case None{}:
      Unit{}

def tok.none(+r: Ro.Run, -l: L.Link, -d: I.Items(), -c: U32, a: {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}, b: {Tc.val(l, c) == None{} : Maybe<&2, Tc.Val>}) -> Tok(r, l, d, c):
  %Equal.sym(Maybe<&2, Tc.Has>, Tc.new(l, c), None{}, a) : New(r, d, _) & Val(r, d, Tc.val(l, c))
  %Equal.sym(Maybe<&2, Tc.Val>, Tc.val(l, c), None{}, b) : Unit & Val(r, d, _)
  Tuple{Unit{}, Unit{}}

def tok.step(y: Bool, x: Bool, +r: Ro.Run, +l: L.Link, +m: L.Link, -d: I.Items(), +c: U32, h: Ok.at(y, x, l, m, c), t: Tok.if(x, r, l, d, c)) -> Tok.if(y, r, m, d, c):
  match y x h t:
    case True{} _ _ _:
      Unit{}
    case False{} False{} Tuple{a, b} Tuple{u, v}:
      Tuple{new.few(Tc.new(m, c), Tc.new(l, c), r, d, a, u), val.few(Tc.val(m, c), Tc.val(l, c), r, d, b, v)}
    case False{} True{} Tuple{a, b} _:
      tok.none(r, m, d, c, a, b)

type Cons is Data:
  Cons{l: L.Link, m: L.Link, xs: L.Us(), ys: L.Us(), c: U32}

def cons.know(q: Cons) -> Data:
  match q:
    case Cons{l, m, +xs, +ys, _}:
      Ok(l, m, xs, ys)

def cons.goal(q: Cons, +k: U32) -> Data:
  match q:
    case Cons{l, m, xs, ys, +c}:
      Ok.at(U32.is_eq(c, k) || I.has(ys, k), U32.is_eq(c, k) || I.has(xs, k), l, m, k)

def cons.at(b: Bool, -y: Bool, -x: Bool, -l: L.Link, -m: L.Link, -k: U32, h: Ok.at(y, x, l, m, k)) -> Ok.at(b || y, b || x, l, m, k):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

def cons.each(+q: Cons, +h: cons.know(q), +k: U32) -> cons.goal(q, k):
  match q:
    case Cons{+l, +m, +xs, +ys, +c}:
      cons.at(U32.is_eq(c, k), I.has(ys, k), I.has(xs, k), l, m, k, Ev.out(j => Ok.at(I.has(ys, j), I.has(xs, j), l, m, j), h, k))

def toks.step(cs: L.Us(), +xs: L.Us(), +ys: L.Us(), +r: Ro.Run, +l: L.Link, +m: L.Link, -d: I.Items(), +h: Ok(l, m, xs, ys), t: Toks(cs, xs, r, l, d)) -> Toks(cs, ys, r, m, d):
  match cs t:
    case Nil{} _:
      Unit{}
    case Con{+c, +rest} Tuple{a, b}:
      Tuple{tok.step(I.has(ys, c), I.has(xs, c), r, l, m, d, c, Ev.out(j => Ok.at(I.has(ys, j), I.has(xs, j), l, m, j), h, c), a),
        toks.step(rest, Con{c, xs}, Con{c, ys}, r, l, m, d, Ev.in(~Cons, ~cons.know, ~cons.goal, ~cons.each, Cons{l, m, xs, ys, c}, h), b)}

# more calls come without one
def sub.know(q: Cons) -> Data:
  match q:
    case Cons{_, _, +xs, +ys, _}:
      Ev.Every(k => So(Tt.so(I.has(xs, k), I.has(ys, k))))

def sub.goal(q: Cons, +k: U32) -> Data:
  match q:
    case Cons{l, _, xs, ys, _}:
      Ok.at(I.has(ys, k), I.has(xs, k), l, l, k)

def ok.same(l: L.Link, +k: U32) -> K.P2(Tc.Few(Tc.Has, Tc.new(l, k), Tc.new(l, k)), Tc.Few(Tc.Val, Tc.val(l, k), Tc.val(l, k))):
  +m = {l : L.Link}
  Tuple{Tc.few.same(Tc.Has, Tc.new(m, k)), Tc.few.same(Tc.Val, Tc.val(m, k))}

def sub.at(y: Bool, x: Bool, l: L.Link, +k: U32, h: So(Tt.so(x, y))) -> Ok.at(y, x, l, l, k):
  match y x:
    case True{} _:
      Unit{}
    case False{} False{}:
      ok.same(l, k)
    case False{} True{}:
      K.ff(Ok.at(False{}, True{}, l, l, k), h)

def sub.each(+q: Cons, +h: sub.know(q), +k: U32) -> sub.goal(q, k):
  match q:
    case Cons{+l, _, +xs, +ys, _}:
      sub.at(I.has(ys, k), I.has(xs, k), l, k, Ev.out(j => So(Tt.so(I.has(xs, j), I.has(ys, j))), h, k))

def toks.sub(cs: L.Us(), +xs: L.Us(), +ys: L.Us(), +r: Ro.Run, +l: L.Link, -d: I.Items(), +h: Ev.Every(k => So(Tt.so(I.has(xs, k), I.has(ys, k)))), t: Toks(cs, xs, r, l, d)) -> Toks(cs, ys, r, l, d):
  toks.step(cs, xs, ys, r, l, l, d, Ev.in(~Cons, ~sub.know, ~sub.goal, ~sub.each, Cons{l, l, xs, ys, 0}, h), t)

# The token of one call
# ---------------------

type Swap is Data:
  Swap{a: U32, b: U32, xs: L.Us()}

def swap.know(q: Swap) -> Data:
  Unit

def swap.goal(q: Swap, +k: U32) -> Data:
  match q:
    case Swap{+a, +b, +xs}:
      So(Tt.so(I.has(Con{a, Con{b, xs}}, k), I.has(Con{b, Con{a, xs}}, k)))

def swap.at(a: Bool, b: Bool, x: Bool) -> So(Tt.so(a || (b || x), b || (a || x))):
  match a b x:
    case True{} True{} _:
      {==}
    case True{} False{} _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def swap.each(+q: Swap, +h: Unit, +k: U32) -> swap.goal(q, k):
  match q:
    case Swap{+a, +b, +xs}:
      swap.at(U32.is_eq(a, k), U32.is_eq(b, k), I.has(xs, k))

def same.goal(q: Swap, +k: U32) -> Data:
  match q:
    case Swap{+a, _, +xs}:
      So(Tt.so(I.has(Con{a, xs}, k), I.has(Con{a, Con{a, xs}}, k)))

def same.at(a: Bool, x: Bool) -> So(Tt.so(a || x, a || (a || x))):
  match a x:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def same.each(+q: Swap, +h: Unit, +k: U32) -> same.goal(q, k):
  match q:
    case Swap{+a, _, +xs}:
      same.at(U32.is_eq(a, k), I.has(xs, k))

def take.not(b: Bool, -x: Bool, +r: Ro.Run, -l: L.Link, -d: I.Items(), -c: U32, h: {b == False{} : Bool}, t: Tok.if(x, r, l, d, c)) -> Tok.if(b || x, r, l, d, c):
  match b:
    case True{}:
      K.ft(Tok.if(True{}, r, l, d, c), h)
    case False{}:
      t

def take.this(x: Bool, +r: Ro.Run, -l: L.Link, -d: I.Items(), -c: U32, h: {x == False{} : Bool}, t: Tok.if(x, r, l, d, c)) -> Tok(r, l, d, c):
  match x:
    case True{}:
      K.ft(Tok(r, l, d, c), h)
    case False{}:
      t

def eq.both(p: Bool, q: Bool, +a: U32, +b: U32, ep: {U32.is_eq(a, b) == p : Bool}, eq: {U32.is_eq(b, a) == q : Bool}) -> {p == q : Bool}:
  match p q:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.trans(Bool, True{}, U32.is_eq(b, a), False{}, (%Q.eq.of(a, b, ep) : {True{} == U32.is_eq(_, a) : Bool}; Equal.sym(Bool, U32.is_eq(a, a), True{}, At.eq.refl(a))), eq)
    case False{} True{}:
      Equal.trans(Bool, False{}, U32.is_eq(a, b), True{}, Equal.sym(Bool, U32.is_eq(a, b), False{}, ep), (%Q.eq.of(b, a, eq) : {U32.is_eq(_, b) == True{} : Bool}; At.eq.refl(b)))

def eq.sym(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  eq.both(U32.is_eq(a, b), U32.is_eq(b, a), a, b, {==}, {==})

def take.else(+j: U32, +rest: L.Us(), +xs: L.Us(), +r: Ro.Run, +l: L.Link, -d: I.Items(), +c: U32, a: Tok.if(U32.is_eq(c, j) || I.has(xs, j), r, l, d, j), h: (Tok(r, l, d, c) & Toks(rest, Con{c, Con{j, xs}}, r, l, d))) -> (Tok(r, l, d, c) & (Tok.if(U32.is_eq(c, j) || I.has(xs, j), r, l, d, j) & Toks(rest, Con{j, Con{c, xs}}, r, l, d))):
  match h:
    case Tuple{x, y}:
      Tuple{x, Tuple{a, toks.sub(rest, Con{c, Con{j, xs}}, Con{j, Con{c, xs}}, r, l, d, Ev.in(~Swap, ~swap.know, ~swap.goal, ~swap.each, Swap{c, j, xs}, Unit{}), y)}}

def take.if(b: Bool, +j: U32, +rest: L.Us(), +xs: L.Us(), +r: Ro.Run, +l: L.Link, -d: I.Items(), +c: U32, +e: {U32.is_eq(j, c) == b : Bool}, no: {I.has(xs, c) == False{} : Bool}, hc: So(b || I.has(rest, c)), a: Tok.if(I.has(xs, j), r, l, d, j), t: Toks(rest, Con{j, xs}, r, l, d),
  ih: {b || I.has(xs, c) == False{} : Bool} -> So(I.has(rest, c)) -> Toks(rest, Con{j, xs}, r, l, d) -> (Tok(r, l, d, c) & Toks(rest, Con{c, Con{j, xs}}, r, l, d))) -> (Tok(r, l, d, c) & (Tok.if(U32.is_eq(c, j) || I.has(xs, j), r, l, d, j) & Toks(rest, Con{j, Con{c, xs}}, r, l, d))):
  match b:
    case True{}:
      +ej = {Q.eq.of(j, c, e) : {j == c : U32}}
      Tuple{(%ej : Tok(r, l, d, _); take.this(I.has(xs, j), r, l, d, j, (%Equal.sym(U32, j, c, ej) : {I.has(xs, _) == False{} : Bool}; no), a)),
        Tuple{(%Equal.sym(U32, j, c, ej) : Tok.if(U32.is_eq(c, _) || I.has(xs, _), r, l, d, _); %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : Tok.if(_ || I.has(xs, c), r, l, d, c); Unit{}),
          toks.sub(rest, Con{j, xs}, Con{j, Con{c, xs}}, r, l, d, (%ej : Ev.Every(k => So(Tt.so(I.has(Con{j, xs}, k), I.has(Con{j, Con{_, xs}}, k)))); Ev.in(~Swap, ~swap.know, ~same.goal, ~same.each, Swap{j, j, xs}, Unit{})), t)}}
    case False{}:
      take.else(j, rest, xs, r, l, d, c, take.not(U32.is_eq(c, j), I.has(xs, j), r, l, d, j, Equal.trans(Bool, U32.is_eq(c, j), U32.is_eq(j, c), False{}, eq.sym(c, j), e), a), ih(no)(hc)(t))

def toks.take(cs: L.Us(), +xs: L.Us(), +r: Ro.Run, +l: L.Link, -d: I.Items(), +c: U32, no: {I.has(xs, c) == False{} : Bool}, hc: So(I.has(cs, c)), t: Toks(cs, xs, r, l, d)) -> (Tok(r, l, d, c) & Toks(cs, Con{c, xs}, r, l, d)):
  match cs t:
    case Nil{} _:
      K.ff((Tok(r, l, d, c) & Toks(Nil{}, Con{c, xs}, r, l, d)), hc)
    case Con{+j, +rest} Tuple{a, b}:
      take.if(U32.is_eq(j, c), j, rest, xs, r, l, d, c, {==}, no, hc, a, b, x => y => z => toks.take(rest, Con{j, xs}, r, l, d, c, x, y, z))

# All of them
# -----------

# the calls with a token are in the list
def Cover.at(+l: L.Link, +cs: L.Us(), +k: U32) -> Data:
  So(Tt.so(Maybe.is_some(&2, Tc.Has, Tc.new(l, k)) || Maybe.is_some(&2, Tc.Val, Tc.val(l, k)), I.has(cs, k)))

def Tokens(+r: Ro.Run, +l: L.Link, +d: I.Items()) -> Type:
  Sigma<L.Us(), cs => Ev.Every(k => Cover.at(l, cs, k)) & Toks(cs, Nil{}, r, l, d)>

# xs: the calls that lose their tokens
def cover.know(q: Cons) -> Data:
  match q:
    case Cons{l, m, +xs, +cs, _}:
      K.P2(Ok(l, m, xs, Nil{}), Ev.Every(k => Cover.at(l, cs, k)))

def cover.goal(q: Cons, +k: U32) -> Data:
  match q:
    case Cons{_, m, _, cs, _}:
      Cover.at(m, cs, k)

def some.few(-A: Data, n: Maybe<&2, A>, -a: Maybe<&2, A>, f: Tc.Few(A, n, a)) -> So(Tt.so(Maybe.is_some(&2, A, n), Maybe.is_some(&2, A, a))):
  match n:
    case Some{x}:
      %Equal.sym(Maybe<&2, A>, a, Some{x}, f) : So(Maybe.is_some(&2, A, _))
      {==}
    case None{}:
      {==}

def cover.pick(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: So(Tt.so(a, c)), g: So(Tt.so(b, d)), h: So(Tt.so(c || d, e))) -> So(Tt.so(a || b, e)):
  Tt.by(5n, [Tt.F.so{Tt.F.v{0n}, Tt.F.v{2n}}, Tt.F.so{Tt.F.v{1n}, Tt.F.v{3n}}, Tt.F.so{Tt.F.or{Tt.F.v{2n}, Tt.F.v{3n}}, Tt.F.v{4n}}], Tt.F.so{Tt.F.or{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.v{4n}}, [a, b, c, d, e], Tuple{f, Tuple{g, Tuple{h, Unit{}}}}, Unit{}, {==})

def cover.at(x: Bool, +l: L.Link, +m: L.Link, +cs: L.Us(), +k: U32, o: Ok.at(False{}, x, l, m, k), h: Cover.at(l, cs, k)) -> Cover.at(m, cs, k):
  match x o:
    case False{} Tuple{a, b}:
      cover.pick(Maybe.is_some(&2, Tc.Has, Tc.new(m, k)), Maybe.is_some(&2, Tc.Val, Tc.val(m, k)), Maybe.is_some(&2, Tc.Has, Tc.new(l, k)), Maybe.is_some(&2, Tc.Val, Tc.val(l, k)), I.has(cs, k), some.few(Tc.Has, Tc.new(m, k), Tc.new(l, k), a), some.few(Tc.Val, Tc.val(m, k), Tc.val(l, k), b), h)
    case True{} Tuple{a, b}:
      %Equal.sym(Maybe<&2, Tc.Has>, Tc.new(m, k), None{}, a) : So(Tt.so(Maybe.is_some(&2, Tc.Has, _) || Maybe.is_some(&2, Tc.Val, Tc.val(m, k)), I.has(cs, k)))
      %Equal.sym(Maybe<&2, Tc.Val>, Tc.val(m, k), None{}, b) : So(Tt.so(Maybe.is_some(&2, Tc.Val, _), I.has(cs, k)))
      {==}

def cover.each(+q: Cons, +hs: cover.know(q), +k: U32) -> cover.goal(q, k):
  match q hs:
    case Cons{+l, +m, +xs, +cs, _} Tuple{+a, +b}:
      cover.at(I.has(xs, k), l, m, cs, k, Ev.out(j => Ok.at(I.has(Nil{}, j), I.has(xs, j), l, m, j), a, k), Ev.out(j => Cover.at(l, cs, j), b, k))

# LAW: a step that makes nothing new keeps the tokens
def move(+r: Ro.Run, +l: L.Link, +m: L.Link, -d: I.Items(), +h: Ok(l, m, Nil{}, Nil{}), t: Tokens(r, l, d)) -> Tokens(r, m, d):
  match t:
    case Tuple{+cs, Tuple{+a, b}}:
      Tuple{cs, Tuple{Ev.in(~Cons, ~cover.know, ~cover.goal, ~cover.each, Cons{l, m, Nil{}, cs, 0}, Tuple{h, a}), toks.step(cs, Nil{}, Nil{}, r, l, m, d, h, b)}}

def take.on(+r: Ro.Run, +l: L.Link, +m: L.Link, -d: I.Items(), +c: U32, +cs: L.Us(), +h: Ok(l, m, [c], Nil{}), +a: Ev.Every(k => Cover.at(l, cs, k)), t: (Tok(r, l, d, c) & Toks(cs, [c], r, l, d))) -> (Tok(r, l, d, c) & Tokens(r, m, d)):
  match t:
    case Tuple{x, y}:
      Tuple{x, Tuple{cs, Tuple{Ev.in(~Cons, ~cover.know, ~cover.goal, ~cover.each, Cons{l, m, [c], cs, 0}, Tuple{h, a}), toks.step(cs, [c], Nil{}, r, l, m, d, h, y)}}}

# LAW: the token of the call c can be taken once
def take(+r: Ro.Run, +l: L.Link, +m: L.Link, -d: I.Items(), +c: U32, +h: Ok(l, m, [c], Nil{}), hc: So(Maybe.is_some(&2, Tc.Has, Tc.new(l, c)) || Maybe.is_some(&2, Tc.Val, Tc.val(l, c))), t: Tokens(r, l, d)) -> (Tok(r, l, d, c) & Tokens(r, m, d)):
  match t:
    case Tuple{+cs, Tuple{+a, b}}:
      take.on(r, l, m, d, c, cs, h, a, toks.take(cs, Nil{}, r, l, d, c, {==}, Tt.so.get(Maybe.is_some(&2, Tc.Has, Tc.new(l, c)) || Maybe.is_some(&2, Tc.Val, Tc.val(l, c)), I.has(cs, c), hc, Ev.out(j => Cover.at(l, cs, j), a, c)), b))

# LAW: a call can get a token
def add.know(q: Cons) -> Data:
  match q:
    case Cons{l, m, +cs, _, +c}:
      K.P2(Ok(l, m, Nil{}, [c]), Ev.Every(k => Cover.at(l, cs, k)))

def add.goal(q: Cons, +k: U32) -> Data:
  match q:
    case Cons{_, m, cs, _, c}:
      Cover.at(m, Con{c, cs}, k)

def so.true(a: Bool) -> So(Tt.so(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def add.at(b: Bool, +l: L.Link, +m: L.Link, +cs: L.Us(), +k: U32, o: Ok.at(b || False{}, False{}, l, m, k), h: Cover.at(l, cs, k)) -> So(Tt.so(Maybe.is_some(&2, Tc.Has, Tc.new(m, k)) || Maybe.is_some(&2, Tc.Val, Tc.val(m, k)), b || I.has(cs, k))):
  match b:
    case True{}:
      so.true(Maybe.is_some(&2, Tc.Has, Tc.new(m, k)) || Maybe.is_some(&2, Tc.Val, Tc.val(m, k)))
    case False{}:
      cover.at(False{}, l, m, cs, k, o, h)

def add.each(+q: Cons, +hs: add.know(q), +k: U32) -> add.goal(q, k):
  match q hs:
    case Cons{+l, +m, +cs, _, +c} Tuple{+a, +b}:
      add.at(U32.is_eq(c, k), l, m, cs, k, Ev.out(j => Ok.at(I.has([c], j), I.has(Nil{}, j), l, m, j), a, k), Ev.out(j => Cover.at(l, cs, j), b, k))

def add(+r: Ro.Run, +l: L.Link, +m: L.Link, -d: I.Items(), +c: U32, +h: Ok(l, m, Nil{}, [c]), n: Tok(r, m, d, c), t: Tokens(r, l, d)) -> Tokens(r, m, d):
  match t:
    case Tuple{+cs, Tuple{+a, b}}:
      Tuple{Con{c, cs}, Tuple{Ev.in(~Cons, ~add.know, ~add.goal, ~add.each, Cons{l, m, cs, Nil{}, c}, Tuple{h, a}), Tuple{n, toks.step(cs, Nil{}, [c], r, l, m, d, h, b)}}}

# After a step
# ------------

def turn.know(q: Tc.Four) -> Data:
  match q:
    case Tc.Four{l, m, cut, done}:
      Ev.Every(k => Tc.Turn.at(l, m, cut, done, k))

def turn.goal(q: Tc.Four, +k: U32) -> Data:
  match q:
    case Tc.Four{l, m, _, _}:
      Ok.at(I.has(Nil{}, k), I.has(Nil{}, k), l, m, k)

def gone.few(b: Bool, -m: Maybe<&2, Tc.Has>, -a: Maybe<&2, Tc.Has>, g: Tc.Gone(Tc.Has, b, m, a)) -> Tc.Few(Tc.Has, m, a):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Tc.Has>, m, None{}, g) : Tc.Few(Tc.Has, _, a)
      Unit{}
    case False{}:
      g

def turn.at(-l: L.Link, -m: L.Link, -cut: L.Us(), done: L.Us(), +k: U32, h: Tc.Turn.at(l, m, cut, done, k)) -> Ok.at(False{}, False{}, l, m, k):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, b}}}:
      Tuple{gone.few(I.has(done, k), Tc.new(m, k), Tc.new(l, k), a), b}

def turn.each(+q: Tc.Four, +h: turn.know(q), +k: U32) -> turn.goal(q, k):
  match q:
    case Tc.Four{+l, +m, +cut, +done}:
      turn.at(l, m, cut, done, k, Ev.out(j => Tc.Turn.at(l, m, cut, done, j), h, k))

def turn(+r: Ro.Run, +l: L.Link, +m: L.Link, -d: I.Items(), +cut: L.Us(), +done: L.Us(), h: Tc.Turn(l, m, cut, done), t: Tokens(r, l, d)) -> Tokens(r, m, d):
  match h:
    case Tuple{_, +e}:
      move(r, l, m, d, Ev.in(~Tc.Four, ~turn.know, ~turn.goal, ~turn.each, Tc.Four{l, m, cut, done}, e), t)
