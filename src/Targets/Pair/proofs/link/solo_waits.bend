# What main waits for is with role two, when only the user is outside
# ===================================================================
#
# From the clauses of inv.bend: the premise Waits of solo_goes.bend.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./whole.bend as W
import ./marks_new.bend as Mn
import ./goes.bend as G
import ./goes_end.bend as En
import ./alone_link.bend as Al
import ./solo.bend as So0
import ./solo_goes.bend as Sg

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Statement
# ---------

# what the wait of main says (is.waiting of inv.bend): c: a call that it waits for
def Says(x: L.Wait, +l: L.Link, +c: U32) -> Data:
  match x:
    case L.Wait.none{}:
      Empty
    case L.Wait.user{}:
      So(Maybe.is_some(&2, L.Body, L.Link.ask(l)))
    case L.Wait.any{}:
      So(I.c.open(l, c) && I.c.from(l, c, L.Who.one{}))
    case L.Wait.named{+cs, _}:
      So(I.has(cs, c))

def Waits.law(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32) -> Type:
  W.Spots(y => I.Local(l, d, g, I.X.none(), y)) -> So(L.Link.main(l)) -> So0.Homes(L.Link.calls(l)) -> Ks.Fit(Unit, L.Side.near(G.one(l))) -> So(En.waiting(G.one(l))) -> Says(L.Side.wait(G.one(l)), l, c) -> Sg.Waits(l)

# Who has it
# ----------

def from.new(a: Bool, h: So(Bool.not((a || (True{} || False{})) || False{}))) -> So(False{}):
  match a:
    case True{}:
      h
    case False{}:
      h

def from.at(a: Bool, h: So(Bool.not((a || (False{} || False{})) || True{}))) -> So(False{}):
  match a:
    case True{}:
      h
    case False{}:
      h

def home(m: Maybe<&2, L.Call>, h: So(Bool.not(I.there(L.Call, m, So0.far)))) -> So(Bool.not(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), L.Who.out{})) || I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.out{})))):
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, +w, _, _, _, +o, L.Runs.new{L.Who.out{}}, _, _, _}}:
      from.new(o && L.Who.is_same(w, L.Who.out{}), h)
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, +w, _, _, _, +o, L.Runs.at{L.Who.out{}}, _, _, _}}:
      from.at(o && L.Who.is_same(w, L.Who.out{}), h)

def near.two(m: Maybe<&2, L.Call>) -> So(Tt.so(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), L.Who.two{})) || I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.two{})), I.there(L.Call, m, x => L.Runs.is_near(L.Call.runs(x))))):
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}}:
      {==}

# LAW: an open offer without an answer is near
def is.near(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +m: So(L.Link.main(l)), +o: So0.Homes(L.Link.calls(l)), +c: U32) -> So(Tt.so(I.c.open(l, c) && I.c.silent(l, c), I.c.near(l, c))):
  Tt.by(14n, [Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.or{Tt.F.v{2n}, Tt.F.or{Tt.F.v{3n}, Tt.F.v{4n}}}}, Tt.F.not{Tt.F.v{3n}}, Tt.F.not{Tt.F.v{4n}}, Tt.F.so{Tt.F.v{2n}, Tt.F.or{Tt.F.or{Tt.F.v{5n}, Tt.F.v{6n}}, Tt.F.or{Tt.F.or{Tt.F.v{8n}, Tt.F.v{9n}}, Tt.F.or{Tt.F.v{10n}, Tt.F.v{11n}}}}}, Tt.F.so{Tt.F.v{12n}, Tt.F.not{Tt.F.or{Tt.F.v{5n}, Tt.F.or{Tt.F.v{6n}, Tt.F.v{7n}}}}}, Tt.F.v{12n}, Tt.F.not{Tt.F.or{Tt.F.v{10n}, Tt.F.v{11n}}}, Tt.F.so{Tt.F.or{Tt.F.v{8n}, Tt.F.v{9n}}, Tt.F.v{13n}}], Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.v{13n}}, [I.c.open(l, c), I.c.silent(l, c), I.c.goes(l, c), I.x.tidies(I.X.none(), c), I.x.freed(l, I.X.none(), c), I.c.new(l, c, L.Who.one{}), I.c.at(l, c, L.Who.one{}), I.c.stop(l, c, L.Who.one{}), I.c.new(l, c, L.Who.two{}), I.c.at(l, c, L.Who.two{}), I.c.new(l, c, L.Who.out{}), I.c.at(l, c, L.Who.out{}), L.Link.main(l), I.c.near(l, c)], Tuple{Ge.goes(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), Tuple{{==}, Tuple{Al.bare(I.call(l, c)), Tuple{Al.somebody(I.call(l, c)), Tuple{Ge.main(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), Tuple{m, Tuple{home(I.call(l, c), Ev.out(k => So(Bool.not(I.there(L.Call, Tr.Tree.get(~L.Call, L.Link.calls(l), k), So0.far))), o, c)), Tuple{near.two(I.call(l, c)), Unit{}}}}}}}}}, Unit{}, {==})

def named.at(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +m: So(L.Link.main(l)), +o: So0.Homes(L.Link.calls(l)), +c: U32, +r: So(Bool.not(I.s.runs(l, L.Who.one{}))), +n: So(I.s.named(l, L.Who.one{}, c)), +f: So(Bool.not(I.s.first(l, L.Who.one{}, c)))) ->
  So(I.s.wakes(l, L.Who.one{}, c) && (I.c.open(l, c) && (I.c.from(l, c, L.Who.one{}) && (I.c.silent(l, c) && I.c.near(l, c))))):
  Tt.by(12n, [Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.v{2n}}, Tt.F.so{Tt.F.and{Tt.F.not{Tt.F.v{3n}}, Tt.F.and{Tt.F.not{Tt.F.v{4n}}, Tt.F.v{6n}}}, Tt.F.and{Tt.F.v{7n}, Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{8n}, Tt.F.so{Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}, Tt.F.v{9n}}}}}}, Tt.F.so{Tt.F.and{Tt.F.not{Tt.F.v{3n}}, Tt.F.and{Tt.F.not{Tt.F.v{4n}}, Tt.F.and{Tt.F.not{Tt.F.v{5n}}, Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{8n}, Tt.F.and{Tt.F.not{Tt.F.v{1n}}, Tt.F.v{7n}}}}}}}, Tt.F.or{Tt.F.v{10n}, Tt.F.v{11n}}}, Tt.F.not{Tt.F.v{3n}}, Tt.F.not{Tt.F.v{4n}}, Tt.F.not{Tt.F.v{5n}}, Tt.F.v{6n}, Tt.F.not{Tt.F.v{10n}}, Tt.F.not{Tt.F.v{11n}}], Tt.F.and{Tt.F.v{9n}, Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{8n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}}}, [I.c.open(l, c), I.c.silent(l, c), I.c.near(l, c), I.s.runs(l, L.Who.one{}), I.x.over(I.X.none(), L.Who.one{}), I.x.dies(I.X.none(), L.Who.one{}), I.s.named(l, L.Who.one{}, c), I.s.awaits(l, L.Who.one{}, c), I.c.from(l, c, L.Who.one{}), I.s.wakes(l, L.Who.one{}, c), I.s.first(l, L.Who.one{}, c), I.x.row_f(I.X.none(), L.Who.one{}, c)], Tuple{is.near(l, d, g, h, m, o, c), Tuple{Ge.named(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), Tuple{Ge.first(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), Tuple{r, Tuple{{==}, Tuple{{==}, Tuple{n, Tuple{f, Tuple{{==}, Unit{}}}}}}}}}}, Unit{}, {==})

def any.at(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +m: So(L.Link.main(l)), +o: So0.Homes(L.Link.calls(l)), +c: U32, +n: So(I.c.open(l, c) && I.c.from(l, c, L.Who.one{})), +f: So(Bool.not(I.s.answers(l, L.Who.one{}, c)))) -> So(I.s.near(l, L.Who.one{}, c)):
  Tt.by(9n, [Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.v{2n}}, Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{4n}, Tt.F.and{Tt.F.not{Tt.F.v{1n}}, Tt.F.not{Tt.F.v{3n}}}}}, Tt.F.or{Tt.F.v{5n}, Tt.F.v{6n}}}, Tt.F.so{Tt.F.and{Tt.F.not{Tt.F.v{7n}}, Tt.F.and{Tt.F.not{Tt.F.v{3n}}, Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{4n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}}}}, Tt.F.v{8n}}, Tt.F.not{Tt.F.v{3n}}, Tt.F.not{Tt.F.v{6n}}, Tt.F.not{Tt.F.v{7n}}, Tt.F.and{Tt.F.v{0n}, Tt.F.v{4n}}, Tt.F.not{Tt.F.v{5n}}], Tt.F.v{8n}, [I.c.open(l, c), I.c.silent(l, c), I.c.near(l, c), I.x.dies(I.X.none(), L.Who.one{}), I.c.from(l, c, L.Who.one{}), I.s.answers(l, L.Who.one{}, c), I.x.row_a(I.X.none(), L.Who.one{}, c), L.Who.is_same(L.Who.one{}, L.Who.out{}), I.s.near(l, L.Who.one{}, c)], Tuple{is.near(l, d, g, h, m, o, c), Tuple{Ge.heard(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), Tuple{Ge.near(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{n, Tuple{f, Unit{}}}}}}}}}, Unit{}, {==})

# The look finds it
# -----------------

def left(a: Bool, b: Bool, c: Bool, d: Bool, h: So(a && (b && (c && d)))) -> So(a && b && c && d):
  match a b c d:
    case True{} True{} True{} True{}:
      h
    case True{} True{} True{} False{}:
      h
    case True{} True{} False{} True{}:
      h
    case True{} True{} False{} False{}:
      h
    case True{} False{} True{} True{}:
      h
    case True{} False{} True{} False{}:
      h
    case True{} False{} False{} True{}:
      h
    case True{} False{} False{} False{}:
      h
    case False{} True{} True{} True{}:
      h
    case False{} True{} True{} False{}:
      h
    case False{} True{} False{} True{}:
      h
    case False{} True{} False{} False{}:
      h
    case False{} False{} True{} True{}:
      h
    case False{} False{} True{} False{}:
      h
    case False{} False{} False{} True{}:
      h
    case False{} False{} False{} False{}:
      h

def five(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.one{})) && (I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))) && I.there(L.Call, m, x => L.Runs.is_near(L.Call.runs(x))))))) ->
  So(L.Call.is_open(Maybe.default(&2, L.Call, m, L.Call.none())) && L.Who.is_same(L.Call.from(Maybe.default(&2, L.Call, m, L.Call.none())), L.Who.one{}) && L.Answer.is_none(L.Call.answer(Maybe.default(&2, L.Call, m, L.Call.none()))) && L.Runs.is_near(L.Call.runs(Maybe.default(&2, L.Call, m, L.Call.none())))):
  match m:
    case Some{+x}:
      left(L.Call.is_open(x), L.Who.is_same(L.Call.from(x), L.Who.one{}), L.Answer.is_none(L.Call.answer(x)), L.Runs.is_near(L.Call.runs(x)), h)
    case None{}:
      K.ff(So(False{}), h)

def Some.c(m: Maybe<&2, U32>) -> Data:
  So(Maybe.is_some(&2, U32, m))

def from.some(b: Bool, +c: U32, -r: L.Us(), -y: L.Us(), h: So(Bool.not(b)) -> Some.c(L.Us.head(y))) -> Some.c(L.Us.head(L.Us.from(b, c, r, _ => y))):
  match b:
    case True{}:
      {==}
    case False{}:
      h({==})

def on(b: Bool, -Z: Data, h: So(b), g: So(Bool.not(b))) -> Z:
  match b:
    case True{}:
      K.ff(Z, g)
    case False{}:
      K.ff(Z, h)

def pick(b: Bool, +j: U32, +c: U32, +l: L.Link, -r: L.Us(), -y: L.Us(), e: {U32.is_eq(j, c) == b : Bool}, g: So(En.is_near(L.Link.calls(l), c)), i: So(b || I.has(r, c)), ih: So(I.has(r, c)) -> Some.c(L.Us.head(y))) -> Some.c(L.Us.head(L.Us.from(En.is_near(L.Link.calls(l), j), j, r, _ => y))):
  match b:
    case True{}:
      from.some(En.is_near(L.Link.calls(l), j), j, r, y, n => on(En.is_near(L.Link.calls(l), j), Some.c(L.Us.head(y)), (%Equal.sym(U32, j, c, Q.eq.of(j, c, e)) : So(En.is_near(L.Link.calls(l), _)); g), n))
    case False{}:
      from.some(En.is_near(L.Link.calls(l), j), j, r, y, _ => ih(i))

def nears(cs: L.Us(), +l: L.Link, +c: U32, +g: So(En.is_near(L.Link.calls(l), c)), i: So(I.has(cs, c))) -> Some.c(L.Us.head(L.Calls.near(cs, l, L.Who.one{}))):
  match cs:
    case Nil{}:
      K.ff(Some.c(None{}), i)
    case Con{+j, +rest}:
      pick(U32.is_eq(j, c), j, c, l, rest, L.Calls.near(rest, l, L.Who.one{}), {==}, g, i, k => nears(rest, l, c, g, k))

def head.some(ks: L.Us(), -c: U32, h: So(I.has(ks, c))) -> Some.c(L.Us.head(ks)):
  match ks:
    case Nil{}:
      K.ff(Some.c(None{}), h)
    case Con{_, _}:
      {==}

def or.none(m: Maybe<&2, U32>) -> {m == Tr.Tree.first.or(m, u => None{}) : Maybe<&2, U32>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def marked(+ms: L.Marks(), +c: U32, f: Ks.Fit(Unit, ms), h: So(L.Dict.has(~Unit, ms, c))) -> Some.c(Tr.Tree.first(~Unit, ms)):
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.first(~Unit, ms), L.Us.head(Tr.Tree.keys(~Unit, ms)), Equal.trans(Maybe<&2, U32>, Tr.Tree.first(~Unit, ms), Tr.Tree.first.or(Tr.Tree.first(~Unit, ms), u => None{}), L.Us.head(Tr.Tree.keys(~Unit, ms)), or.none(Tr.Tree.first(~Unit, ms)), Mn.first.keys(~Unit, ms, 0, 1, Nil{}))) : Some.c(_)
  head.some(Tr.Tree.keys(~Unit, ms), c, (%Equal.sym(Bool, I.has(Tr.Tree.keys(~Unit, ms), c), L.Dict.has(~Unit, ms, c), Ks.keys(~Unit, ms, c, f)) : So(_); h))

# Main hears nothing
# ------------------

def none.first(fs: L.Us(), -b: Bool, h: So(Bool.not(L.Us.are(fs) || b))) -> {fs == Nil{} : L.Us()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      K.ff({Con{x, r} == Nil{} : L.Us()}, h)

def hears.first(-x: L.Wait, +s: L.Side, -cs: L.Us(), -wake: L.Us(), e: {x == L.Wait.named{cs, wake} : L.Wait}, h: So(Bool.not(L.Side.hears.of(x, s)))) -> So(Bool.not(L.Us.are(L.Side.first(s)) || L.News.can_end(L.Side.news(s), False{}))):
  (%e : So(Bool.not(L.Side.hears.of(_, s))); h)

def news.none(n: L.News, +c: U32, h: So(Bool.not(L.News.can_end(n, True{})))) -> So(Bool.not(I.in_queue(I.answers(n), c))):
  match n:
    case L.News{L.Queue{Nil{}, Nil{}}, _, _}:
      {==}
    case L.News{L.Queue{Con{+x, +r}, +q}, +s, _}:
      K.ff(So(Bool.not(I.in_queue(L.Queue{Con{x, r}, q}, c))), h)
    case L.News{L.Queue{Nil{}, Con{+x, +r}}, +s, _}:
      K.ff(So(Bool.not(I.in_queue(L.Queue{Nil{}, Con{x, r}}, c))), h)

def rests(s: L.Side, h: So(En.waiting(s))) -> So(Bool.not(L.Side.runs(s))):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, _}:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +b1, +b2, +b3, True{}, +b5}:
      K.ff(So(False{}), h)

def quiet.first(+s: L.Side, -cs: L.Us(), -wake: L.Us(), +c: U32, e: {L.Side.wait(s) == L.Wait.named{cs, wake} : L.Wait}, h: So(Bool.not(L.Side.hears(s)))) -> So(Bool.not(I.has(L.Side.first(s), c))):
  %Equal.sym(L.Us(), L.Side.first(s), Nil{}, none.first(L.Side.first(s), L.News.can_end(L.Side.news(s), False{}), hears.first(L.Side.wait(s), s, cs, wake, e, h))) : So(Bool.not(I.has(_, c)))
  {==}

def quiet.any(s: L.Side, +c: U32, e: {L.Side.wait(s) == L.Wait.any{} : L.Wait}, h: So(Bool.not(L.Side.hears(s)))) -> So(Bool.not(I.in_queue(I.answers(L.Side.news(s)), c))):
  news.none(L.Side.news(s), c, (%e : So(Bool.not(L.Side.hears.of(_, s))); h))

# The law
# -------

def found(x: L.Wait, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +m: So(L.Link.main(l)), +o: So0.Homes(L.Link.calls(l)), +f: Ks.Fit(Unit, L.Side.near(G.one(l))), +w: So(En.waiting(G.one(l))), s: Says(x, l, c), +e: {L.Side.wait(G.one(l)) == x : L.Wait}) ->
  G.Alt<So(Maybe.is_some(&2, L.Body, L.Link.ask(l))), Some.c(En.Woken.c(L.Wait.near(x, l, L.Who.one{})))>:
  match x:
    case L.Wait.none{}:
      Empty.absurd(G.Alt<So(Maybe.is_some(&2, L.Body, L.Link.ask(l))), Some.c(None{})>, s)
    case L.Wait.user{}:
      G.Alt.l{s}
    case L.Wait.any{}:
      G.Alt.r{marked(L.Side.near(G.one(l)), c, f, any.at(l, d, g, h, m, o, c, s, quiet.any(G.one(l), c, e, K.and.r(L.Side.is_idle(G.one(l)), Bool.not(L.Side.hears(G.one(l))), w))))}
    case L.Wait.named{+cs, +wake}:
      +q = {named.at(l, d, g, h, m, o, c, rests(G.one(l), w), (%Equal.sym(L.Wait, L.Side.wait(G.one(l)), L.Wait.named{cs, wake}, e) : So(I.has(I.Wait.names(_), c)); s), quiet.first(G.one(l), cs, wake, c, e, K.and.r(L.Side.is_idle(G.one(l)), Bool.not(L.Side.hears(G.one(l))), w))) :
        So(I.s.wakes(l, L.Who.one{}, c) && (I.c.open(l, c) && (I.c.from(l, c, L.Who.one{}) && (I.c.silent(l, c) && I.c.near(l, c)))))}
      +r = {I.c.open(l, c) && (I.c.from(l, c, L.Who.one{}) && (I.c.silent(l, c) && I.c.near(l, c))) : Bool}
      G.Alt.r{nears(wake, l, c, five(I.call(l, c), K.and.r(I.s.wakes(l, L.Who.one{}, c), r, q)), (%e : So(I.has(I.Wait.wakes(_), c)); K.and.l(I.s.wakes(l, L.Who.one{}, c), r, q)))}

def looked(+l: L.Link, w: So(En.waiting(G.one(l))), a: G.Alt<So(Maybe.is_some(&2, L.Body, L.Link.ask(l))), Some.c(En.Woken.c(L.Wait.near(L.Side.wait(G.one(l)), l, L.Who.one{})))>) -> G.Alt<So(Maybe.is_some(&2, L.Body, L.Link.ask(l))), Some.c(En.Woken.c(L.Link.near(l, L.Who.one{})))>:
  match a:
    case G.Alt.l{h}:
      G.Alt.l{h}
    case G.Alt.r{h}:
      G.Alt.r{(%Equal.sym(L.Woken, L.Link.near(l, L.Who.one{}), L.Wait.near(L.Side.wait(G.one(l)), l, L.Who.one{}), Sg.near.is(En.waiting(G.one(l)), l, w)) : Some.c(En.Woken.c(_)); h)}

# LAW
def waits(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32) -> Waits.law(l, d, g, c):
  h => m => o => f => w => s =>
    +v = {w : So(En.waiting(G.one(l)))}
    Tuple{v, looked(l, v, found(L.Side.wait(G.one(l)), l, d, g, c, h, m, o, f, v, s, {==}))}
