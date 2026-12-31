# The link looks which offers the other role has
# ==============================================
#
# A role that waits by name keeps a list of the calls to look at. A look makes the list shorter, and changes nothing else. When there is none, the other role has no call that this role waits for.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./rest.bend as Re
import ./stops.bend as St
import ./free.bend as Fr
import ./waits.bend as Wt
import ./row_submit.bend as Su
import ./row_end.bend as Ed0
import ./wake.bend as Wa
import ./to_look.bend as Tl
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../../Shared/path.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The calls that the other role has
# ---------------------------------

def and.three(a: Bool, b: Bool, c: Bool) -> {a && b && c == a && (b && c) : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} _:
      {==}
    case False{} _ _:
      {==}

def and.none(a: Bool) -> So(Tt.so(a && False{}, False{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def so.and(a: Bool, b: Bool) -> So(Tt.so(a && b, b)):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def test.is(m: Maybe<&2, L.Call>, +w: L.Who) -> {(L.Call.is_open(St.read(m)) && L.Who.is_same(L.Call.from(St.read(m)), w) && L.Answer.is_none(L.Call.answer(St.read(m))) && L.Runs.is_near(L.Call.runs(St.read(m)))) ==
  (I.there(L.Call, m, x => L.Call.is_open(x)) && (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), w)) && (I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))) && I.there(L.Call, m, x => L.Runs.is_near(L.Call.runs(x)))))) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      {==}
    case Some{L.Call{_, +v, _, _, _, True{}, +r, +a, _, _}}:
      and.three(L.Who.is_same(v, w), L.Answer.is_none(a), L.Runs.is_near(r))

def test.open(+m: Maybe<&2, L.Call>, +w: L.Who, -c: Bool, e: {c == False{} : Bool}, h: {c == (I.there(L.Call, m, x => L.Call.is_open(x)) && (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), w)) && (I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))) && I.there(L.Call, m, x => L.Runs.is_near(L.Call.runs(x)))))) : Bool}) ->
  {(I.there(L.Call, m, x => L.Call.is_open(x)) && (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), w)) && (I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))) && I.there(L.Call, m, x => L.Runs.is_near(L.Call.runs(x)))))) == False{} : Bool}:
  %h : {_ == False{} : Bool}
  e

def not.one(-a: Bool, -r: Bool, -s: Bool, e: {a == False{} : Bool}) -> So(Tt.so(a && r, s)):
  %Equal.sym(Bool, a, False{}, e) : So(Tt.so(_ && r, s))
  {==}

def not.it(b: Bool, +c: U32, +j: U32, +l: L.Link, +w: L.Who, -r: Bool, -s: Bool, +e: {U32.is_eq(c, j) == b : Bool}, +h: {L.Call.is_open(L.Link.call(l, c)) && L.Who.is_same(L.Call.from(L.Link.call(l, c)), w) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))) && L.Runs.is_near(L.Call.runs(L.Link.call(l, c))) == False{} : Bool}, ih: So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))) && r, s))) -> So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))) && (b || r), s)):
  match b:
    case False{}:
      ih
    case True{}:
      not.one(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), True{}, s, (%Q.eq.of(c, j, e) : {I.c.open(l, _) && (I.c.from(l, _, w) && (I.c.silent(l, _) && I.c.near(l, _))) == False{} : Bool}; test.open(I.call(l, c), w, L.Call.is_open(L.Link.call(l, c)) && L.Who.is_same(L.Call.from(L.Link.call(l, c)), w) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))) && L.Runs.is_near(L.Call.runs(L.Link.call(l, c))), h, test.is(I.call(l, c), w))))

def near.if(b: Bool, +c: U32, +r: L.Us(), +l: L.Link, +w: L.Who, +j: U32, +e: {L.Call.is_open(L.Link.call(l, c)) && L.Who.is_same(L.Call.from(L.Link.call(l, c)), w) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))) && L.Runs.is_near(L.Call.runs(L.Link.call(l, c))) == b : Bool}, ih: So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))) && I.has(r, j), I.has(L.Calls.near(r, l, w), j)))) -> So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))) && I.has(Con{c, r}, j), I.has(L.Us.from(b, c, r, u => L.Calls.near(r, l, w)), j))):
  match b:
    case True{}:
      so.and(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), I.has(Con{c, r}, j))
    case False{}:
      not.it(U32.is_eq(c, j), c, j, l, w, I.has(r, j), I.has(L.Calls.near(r, l, w), j), {==}, e, ih)

def near.has(cs: L.Us(), +l: L.Link, +w: L.Who, +j: U32) -> So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))) && I.has(cs, j), I.has(L.Calls.near(cs, l, w), j))):
  match cs:
    case Nil{}:
      and.none(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))))
    case Con{+c, +r}:
      near.if(L.Call.is_open(L.Link.call(l, c)) && L.Who.is_same(L.Call.from(L.Link.call(l, c)), w) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))) && L.Runs.is_near(L.Call.runs(L.Link.call(l, c))), c, r, l, w, j, {==}, near.has(r, l, w, j))

# After a look
# ------------

# all but the calls to look at
def blur.wait(x: L.Wait) -> L.Wait:
  match x:
    case L.Wait.named{cs, _}:
      L.Wait.named{cs, Nil{}}
    case y:
      y

def blur.side(+s: L.Side) -> L.Side:
  L.Side.with_wait(s, blur.wait(L.Side.wait(s)))

def blur(l: L.Link) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, +one, +two, +out, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, names, shapes, calls, blur.side(one), blur.side(two), blur.side(out), places, ask, asked, loose, gone}

def Looks(-l: L.Link, -m: L.Link) -> Data:
  {blur(m) == blur(l) : L.Link}

def side.eta(s: L.Side) -> {L.Side.with_wait(s, L.Side.wait(s)) == s : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def side.two(s: L.Side, -x: L.Wait, -y: L.Wait) -> {L.Side.with_wait(L.Side.with_wait(s, x), y) == L.Side.with_wait(s, y) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def side.wait(s: L.Side, -x: L.Wait) -> {L.Side.wait(L.Side.with_wait(s, x)) == x : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def blur.look(+s: L.Side, +cs: L.Us(), +a: L.Us(), +b: L.Us(), +h: {L.Side.wait(s) == L.Wait.named{cs, a} : L.Wait}) -> {blur.side(L.Side.with_wait(s, L.Wait.named{cs, b})) == blur.side(s) : L.Side}:
  %Equal.sym(L.Wait, L.Side.wait(s), L.Wait.named{cs, a}, h) : {blur.side(L.Side.with_wait(s, L.Wait.named{cs, b})) == L.Side.with_wait(s, blur.wait(_)) : L.Side}
  %Equal.sym(L.Wait, L.Side.wait(L.Side.with_wait(s, L.Wait.named{cs, b})), L.Wait.named{cs, b}, side.wait(s, L.Wait.named{cs, b})) : {L.Side.with_wait(L.Side.with_wait(s, L.Wait.named{cs, b}), blur.wait(_)) == L.Side.with_wait(s, L.Wait.named{cs, Nil{}}) : L.Side}
  side.two(s, L.Wait.named{cs, b}, L.Wait.named{cs, Nil{}})

def blur.set(l: L.Link, w: L.Who, +s: L.Side, h: {blur.side(s) == blur.side(L.Link.side(l, w)) : L.Side}) -> Looks(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone} L.Who.one{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, z, blur.side(two), blur.side(out), places, ask, asked, loose, gone}, blur.side(s), blur.side(one), h)
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone} L.Who.two{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, blur.side(one), z, blur.side(out), places, ask, asked, loose, gone}, blur.side(s), blur.side(two), h)
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone} L.Who.out{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, blur.side(one), blur.side(two), z, places, ask, asked, loose, gone}, blur.side(s), blur.side(out), h)

type Lk is Data:
  Lk{l: L.Link, w: L.Who, cs: L.Us(), wake: L.Us()}

def look.know(q: Lk) -> Data:
  match q:
    case Lk{l, w, cs, wake}:
      {L.Side.wait(L.Link.side(l, w)) == L.Wait.named{cs, wake} : L.Wait}

def look.goal(q: Lk, +j: U32) -> Data:
  match q:
    case Lk{+l, +w, +cs, +wake}:
      {Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && (I.c.near(l, j) && I.s.wakes(l, w, j)))), I.has(L.Calls.near(wake, l, w), j)) == True{} : Bool}

def assoc4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +g: Bool, +h: So(Tt.so((a && (b && (c && d))) && e, g))) -> So(Tt.so(a && (b && (c && (d && e))), g)):
  Tt.by(6n, [Tt.F.so{Tt.F.and{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}}}, Tt.F.v{4n}}, Tt.F.v{5n}}], Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.and{Tt.F.v{3n}, Tt.F.v{4n}}}}}, Tt.F.v{5n}}, [a, b, c, d, e, g], Tuple{h, Unit{}}, Unit{}, {==})

def look.each(+q: Lk, +h: look.know(q), +j: U32) -> look.goal(q, j):
  match q:
    case Lk{+l, +w, +cs, +wake}:
      %Equal.sym(L.Wait, L.Side.wait(L.Link.side(l, w)), L.Wait.named{cs, wake}, h) : {Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && (I.c.near(l, j) && I.has(I.Wait.wakes(_), j)))), I.has(L.Calls.near(wake, l, w), j)) == True{} : Bool}
      assoc4(I.c.open(l, j), I.c.from(l, j, w), I.c.silent(l, j), I.c.near(l, j), I.has(wake, j), I.has(L.Calls.near(wake, l, w), j), near.has(wake, l, w, j))

def kept.wait(s: L.Side, -x: L.Wait) -> {Re.kept(L.Side.with_wait(s, x)) == Re.kept(s) : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def fits.wait(s: L.Side, -x: L.Wait, h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_wait(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

# w has no call at the other role that it waits for
def Far(-l: L.Link, -w: L.Who, -x: L.Wait) -> Data:
  Ev.Every(j => So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), Bool.not(I.has(I.Wait.names(x), j) || L.Wait.is_any(x)))))

def None.far(m: Maybe<&2, U32>, G: Data) -> Data:
  match m:
    case None{}:
      G
    case Some{_}:
      Unit

def Near(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +w: L.Who, x: L.Woken) -> Data:
  match x:
    case L.Woken{+m, +c}:
      K.P2(Looks(l, m), K.P2(St.Fine(m, Wa.plain(d, g, h), Nil{}, 0n, 0n), None.far(c, Far(l, w, L.Side.wait(L.Link.side(l, w))))))

# by name
# -------

type Nm is Data:
  Nm{l: L.Link, d: I.Items(), g: I.Ranks(), w: L.Who, cs: L.Us(), wake: L.Us()}

def named.know(q: Nm) -> Data:
  match q:
    case Nm{l, d, g, w, cs, wake}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X.none(), y)), K.P2({L.Side.wait(L.Link.side(l, w)) == L.Wait.named{cs, wake} : L.Wait}, K.P2({L.Calls.near(wake, l, w) == Nil{} : L.Us()}, So(Bool.not(I.s.runs(l, w))))))

def named.goal(q: Nm, +j: U32) -> Data:
  match q:
    case Nm{+l, _, _, +w, _, _}:
      So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), Bool.not(I.s.named(l, w, j) || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))))))

def named.no(+o: Bool, +f: Bool, +a: Bool, +n: Bool, +nm: Bool, +wk: Bool, +rn: Bool, +aw: Bool, +h1: So(Tt.so((o && (f && (a && n))) && wk, False{})), +h2: So(Bool.not(rn)), +h3: So(Tt.so(Bool.not(rn) && (True{} && nm), aw && (o && (f && Tt.so(a && n, wk)))))) -> So(Tt.so(o && (f && (a && n)), Bool.not(nm || False{}))):
  Tt.by(8n, [Tt.F.so{Tt.F.and{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}}}, Tt.F.v{5n}}, Tt.F.not{Tt.F.t{}}}, Tt.F.not{Tt.F.v{6n}}, Tt.F.so{Tt.F.and{Tt.F.not{Tt.F.v{6n}}, Tt.F.and{Tt.F.t{}, Tt.F.v{4n}}}, Tt.F.and{Tt.F.v{7n}, Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.so{Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}, Tt.F.v{5n}}}}}}],
    Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}}}, Tt.F.not{Tt.F.or{Tt.F.v{4n}, Tt.F.not{Tt.F.t{}}}}}, [o, f, a, n, nm, wk, rn, aw], Tuple{h1, Tuple{h2, Tuple{h3, Unit{}}}}, Unit{}, {==})

def named.each(+q: Nm, +hs: named.know(q), +j: U32) -> named.goal(q, j):
  match q hs:
    case Nm{+l, +d, +g, +w, +cs, +wake} Tuple{+old, Tuple{+hx, Tuple{+hn, +hr}}}:
      %Equal.sym(L.Wait, L.Side.wait(L.Link.side(l, w)), L.Wait.named{cs, wake}, hx) : So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), Bool.not(I.has(I.Wait.names(_), j) || L.Wait.is_any(_))))
      named.no(I.c.open(l, j), I.c.from(l, j, w), I.c.silent(l, j), I.c.near(l, j), I.has(cs, j), I.has(wake, j), I.s.runs(l, w), I.s.awaits(l, w, j), (%hn : So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))) && I.has(wake, j), I.has(_, j))); near.has(wake, l, w, j)), hr,
        (%hx : So(Tt.so(Bool.not(I.s.runs(l, w)) && (True{} && I.has(I.Wait.names(_), j)), I.s.awaits(l, w, j) && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), I.has(I.Wait.wakes(_), j)))))); Ge.named(l, d, g, I.X.none(), old, w, j, 0, 0)))

# any offer
# ---------

def first.or(a: Maybe<&2, U32>, -f: Unit -> Maybe<&2, U32>, h: {Tr.Tree.first.or(a, f) == None{} : Maybe<&2, U32>}) -> K.P2({a == None{} : Maybe<&2, U32>}, {f(Unit{}) == None{} : Maybe<&2, U32>}):
  match a:
    case None{}:
      Tuple{{==}, h}
    case Some{+k}:
      K.none.some(U32, K.P2({Some{k} == None{} : Maybe<&2, U32>}, {f(Unit{}) == None{} : Maybe<&2, U32>}), k, Equal.sym(Maybe<&2, U32>, Some{k}, None{}, h))

def first.at(w: Pt.Path, t: L.Marks(), +a: U32, +b: U32, h: {Tr.Tree.first.go(~Unit, t, a, b) == None{} : Maybe<&2, U32>}) -> {Tp.at(Maybe<&2, Unit>, w, t, None{}) == None{} : Maybe<&2, Unit>}:
  match w t:
    case Pt.Path.here{} Tr.Tree.none{}:
      {==}
    case Pt.Path.lo{_} Tr.Tree.none{}:
      {==}
    case Pt.Path.hi{_} Tr.Tree.none{}:
      {==}
    case Pt.Path.here{} Tr.Tree.node{Some{+x}, +lo, +hi}:
      K.none.some(U32, {Tp.at(Maybe<&2, Unit>, Pt.Path.here{}, Tr.Tree.node{Some{x}, lo, hi}, None{}) == None{} : Maybe<&2, Unit>}, a, Equal.sym(Maybe<&2, U32>, Some{a}, None{}, h))
    case Pt.Path.lo{+r} Tr.Tree.node{Some{+x}, +lo, +hi}:
      K.none.some(U32, {Tp.at(Maybe<&2, Unit>, Pt.Path.lo{r}, Tr.Tree.node{Some{x}, lo, hi}, None{}) == None{} : Maybe<&2, Unit>}, a, Equal.sym(Maybe<&2, U32>, Some{a}, None{}, h))
    case Pt.Path.hi{+r} Tr.Tree.node{Some{+x}, +lo, +hi}:
      K.none.some(U32, {Tp.at(Maybe<&2, Unit>, Pt.Path.hi{r}, Tr.Tree.node{Some{x}, lo, hi}, None{}) == None{} : Maybe<&2, Unit>}, a, Equal.sym(Maybe<&2, U32>, Some{a}, None{}, h))
    case Pt.Path.here{} Tr.Tree.node{None{}, _, _}:
      {==}
    case Pt.Path.lo{r} Tr.Tree.node{None{}, +lo, +hi}:
      first.at(r, lo, U32.add(a, b), U32.add(b, b), K.p2.fst({Tr.Tree.first.go(~Unit, lo, U32.add(a, b), U32.add(b, b)) == None{} : Maybe<&2, U32>}, {Tr.Tree.first.go(~Unit, hi, U32.add(a, U32.add(b, b)), U32.add(b, b)) == None{} : Maybe<&2, U32>}, first.or(Tr.Tree.first.go(~Unit, lo, U32.add(a, b), U32.add(b, b)), u => Tr.Tree.first.go(~Unit, hi, U32.add(a, U32.add(b, b)), U32.add(b, b)), h)))
    case Pt.Path.hi{r} Tr.Tree.node{None{}, +lo, +hi}:
      first.at(r, hi, U32.add(a, U32.add(b, b)), U32.add(b, b), K.p2.snd({Tr.Tree.first.go(~Unit, lo, U32.add(a, b), U32.add(b, b)) == None{} : Maybe<&2, U32>}, {Tr.Tree.first.go(~Unit, hi, U32.add(a, U32.add(b, b)), U32.add(b, b)) == None{} : Maybe<&2, U32>}, first.or(Tr.Tree.first.go(~Unit, lo, U32.add(a, b), U32.add(b, b)), u => Tr.Tree.first.go(~Unit, hi, U32.add(a, U32.add(b, b)), U32.add(b, b)), h)))

def first.get(+t: L.Marks(), +k: U32, h: {Tr.Tree.first(~Unit, t) == None{} : Maybe<&2, U32>}) -> {Tr.Tree.get(~Unit, t, k) == None{} : Maybe<&2, Unit>}:
  +w = Tp.way(Nu.n33(), k)
  %Equal.sym(Maybe<&2, Unit>, Tr.Tree.at(~Maybe<&2, Unit>, ~None{}, t, k), Tp.at(Maybe<&2, Unit>, w, t, None{}), Tp.at.of(~Maybe<&2, Unit>, ~None{}, t, k)) : {_ == None{} : Maybe<&2, Unit>}
  first.at(w, t, 0, 1, h)

type An is Data:
  An{l: L.Link, d: I.Items(), g: I.Ranks(), w: L.Who}

def any.know(q: An) -> Data:
  match q:
    case An{l, d, g, w}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X.none(), y)), K.P2({Tr.Tree.first(~Unit, L.Side.near(L.Link.side(l, w))) == None{} : Maybe<&2, U32>}, So(Bool.not(L.Who.is_same(w, L.Who.out{})))))

def any.goal(q: An, +j: U32) -> Data:
  match q:
    case An{+l, _, _, +w}:
      So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), Bool.not(I.s.named(l, w, j) || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))))))

def any.no(+o: Bool, +f: Bool, +a: Bool, +n: Bool, +wo: Bool, +g: Bool, +h1: So(Bool.not(wo)), +h2: So(Tt.so(Bool.not(wo) && (True{} && (o && (f && (a && n)))), False{}))) -> So(Tt.so(o && (f && (a && n)), Bool.not(g))):
  Tt.by(6n, [Tt.F.not{Tt.F.v{4n}}, Tt.F.so{Tt.F.and{Tt.F.not{Tt.F.v{4n}}, Tt.F.and{Tt.F.t{}, Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}}}}}, Tt.F.not{Tt.F.t{}}}],
    Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}}}, Tt.F.not{Tt.F.v{5n}}}, [o, f, a, n, wo, g], Tuple{h1, Tuple{h2, Unit{}}}, Unit{}, {==})

def any.each(+q: An, +hs: any.know(q), +j: U32) -> any.goal(q, j):
  match q hs:
    case An{+l, +d, +g, +w} Tuple{+old, Tuple{+hn, +hw}}:
      any.no(I.c.open(l, j), I.c.from(l, j, w), I.c.silent(l, j), I.c.near(l, j), L.Who.is_same(w, L.Who.out{}), I.s.named(l, w, j) || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))), hw,
        (%first.get(L.Side.near(L.Link.side(l, w)), j, hn) : So(Tt.so(Bool.not(L.Who.is_same(w, L.Who.out{})) && (True{} && (I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))))), Maybe.is_some(&2, Unit, _))); Ge.near(l, d, g, I.X.none(), old, w, j, 0, 0)))

# neither
type Ne2 is Data:
  Ne2{l: L.Link, w: L.Who, x: L.Wait}

def Quiet(x: L.Wait) -> Data:
  match x:
    case L.Wait.none{}:
      Unit
    case L.Wait.user{}:
      Unit
    case _:
      Empty

def calm.know(q: Ne2) -> Data:
  match q:
    case Ne2{l, w, x}:
      K.P2(Quiet(x), {L.Side.wait(L.Link.side(l, w)) == x : L.Wait})

def calm.goal(q: Ne2, +j: U32) -> Data:
  match q:
    case Ne2{+l, +w, _}:
      So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), Bool.not(I.s.named(l, w, j) || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))))))

def calm.no(x: L.Wait, +a: Bool, +j: U32, q: Quiet(x)) -> So(Tt.so(a, Bool.not(I.has(I.Wait.names(x), j) || L.Wait.is_any(x)))):
  match x q:
    case L.Wait.none{} _:
      Wt.so.some(a)
    case L.Wait.user{} _:
      Wt.so.some(a)
    case L.Wait.named{+a1, +b1} e:
      Empty.absurd(So(Tt.so(a, Bool.not(I.has(I.Wait.names(L.Wait.named{a1, b1}), j) || L.Wait.is_any(L.Wait.named{a1, b1})))), e)
    case L.Wait.any{} e:
      Empty.absurd(So(Tt.so(a, Bool.not(I.has(I.Wait.names(L.Wait.any{}), j) || L.Wait.is_any(L.Wait.any{})))), e)

def calm.each(+q: Ne2, +hs: calm.know(q), +j: U32) -> calm.goal(q, j):
  match q hs:
    case Ne2{+l, +w, +x} Tuple{+a, +e}:
      %Equal.sym(L.Wait, L.Side.wait(L.Link.side(l, w)), x, e) : So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), Bool.not(I.has(I.Wait.names(_), j) || L.Wait.is_any(_))))
      calm.no(x, I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), j, a)

# The look
# --------

def head.far(m: L.Us(), -G: Data, f: {m == Nil{} : L.Us()} -> G) -> None.far(L.Us.head(m), G):
  match m:
    case Nil{}:
      f({==})
    case Con{_, _}:
      Unit{}

def near.far(m: Maybe<&2, U32>, -G: Data, f: {m == None{} : Maybe<&2, U32>} -> G) -> None.far(m, G):
  match m:
    case None{}:
      f({==})
    case Some{_}:
      Unit{}

def near.at(x: L.Wait, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +w: L.Who, +hr: So(Bool.not(I.s.runs(l, w))), +hw: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), +fl: St.Fine(l, Wa.plain(d, g, h), Nil{}, 0n, 0n), +hx: {L.Side.wait(L.Link.side(l, w)) == x : L.Wait}) -> Near(l, d, g, h, w, L.Wait.near(x, l, w)):
  match x:
    case L.Wait.none{}:
      Tuple{{==}, Tuple{fl, Ev.in(~Ne2, ~calm.know, ~calm.goal, ~calm.each, Ne2{l, w, L.Wait.none{}}, Tuple{Unit{}, hx})}}
    case L.Wait.user{}:
      Tuple{{==}, Tuple{fl, Ev.in(~Ne2, ~calm.know, ~calm.goal, ~calm.each, Ne2{l, w, L.Wait.user{}}, Tuple{Unit{}, hx})}}
    case L.Wait.any{}:
      Tuple{{==}, Tuple{fl, near.far(Tr.Tree.first(~Unit, L.Side.near(L.Link.side(l, w))), Far(l, w, L.Side.wait(L.Link.side(l, w))), e => Ev.in(~An, ~any.know, ~any.goal, ~any.each, An{l, d, g, w}, Tuple{Fr.fine.spots(l, Wa.plain(d, g, h), Nil{}, 0n, 0n, fl), Tuple{e, hw}}))}}
    case L.Wait.named{+cs, +wake}:
      +more = {L.Calls.near(wake, l, w) : L.Us()}
      +s = {L.Link.side(l, w) : L.Side}
      Tuple{blur.set(l, w, L.Side.with_wait(s, L.Wait.named{cs, more}), blur.look(s, cs, wake, more, hx)),
        Tuple{Tuple{Tl.to_look(l, d, g, w, cs, wake, more, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, Fr.fine.spots(l, Wa.plain(d, g, h), Nil{}, 0n, 0n, fl), hx, Ev.in(~Lk, ~look.know, ~look.goal, ~look.each, Lk{l, w, cs, wake}, hx)),
            Ed0.rest.side(l, w, L.Side.with_wait(s, L.Wait.named{cs, more}), h, 0n, 0n, kept.wait(s, L.Wait.named{cs, more}), z => fits.wait(s, L.Wait.named{cs, more}, z), Fr.fine.rest(l, Wa.plain(d, g, h), Nil{}, 0n, 0n, fl))},
          head.far(more, Far(l, w, L.Side.wait(L.Link.side(l, w))), e => Ev.in(~Nm, ~named.know, ~named.goal, ~named.each, Nm{l, d, g, w, cs, wake}, Tuple{Fr.fine.spots(l, Wa.plain(d, g, h), Nil{}, 0n, 0n, fl), Tuple{hx, Tuple{e, hr}}}))}}

def and.fst(a: Bool, -b: Bool, h: So(a && b)) -> So(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# the role is stuck: it can not run, and heard nothing that ends its wait
def Stuck(+l: L.Link, +w: L.Who) -> Bool:
  L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w)))

def Then(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +w: L.Who, b: Bool, x: L.Woken) -> Data:
  match b x:
    case True{} y:
      Near(l, d, g, h, w, y)
    case False{} L.Woken{m, _}:
      {m == l : L.Link}

def near.if2(b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +w: L.Who, +hw: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), +fl: St.Fine(l, Wa.plain(d, g, h), Nil{}, 0n, 0n), +e: {Stuck(l, w) == b : Bool}) -> Then(l, d, g, h, w, b, L.Woken.if(b, l, w)):
  match b:
    case False{}:
      {==}
    case True{}:
      near.at(L.Side.wait(L.Link.side(l, w)), l, d, g, h, w, Su.runs.no(L.Link.side(l, w), and.fst(L.Side.is_idle(L.Link.side(l, w)), Bool.not(L.Side.hears(L.Link.side(l, w))), e)), hw, fl, {==})

# LAW: the look of the role w
def near(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +w: L.Who, +hw: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), +fl: St.Fine(l, Wa.plain(d, g, h), Nil{}, 0n, 0n)) -> Then(l, d, g, h, w, Stuck(l, w), L.Link.near(l, w)):
  near.if2(Stuck(l, w), l, d, g, h, w, hw, fl, {==})
