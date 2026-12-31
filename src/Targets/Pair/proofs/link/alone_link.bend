# The link beside a role that ended: nothing starts there, and no offer is left behind
# ====================================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./gets.bend as Ge
import ./whole.bend as W
import ./goes.bend as G
import ./alone.bend as Al

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# No offer is left behind
# -----------------------

def somebody(m: Maybe<&2, L.Call>) -> So(Tt.so(I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x))),
  (I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), L.Who.one{})) || I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.one{}))) ||
    ((I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), L.Who.two{})) || I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.two{}))) ||
      (I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), L.Who.out{})) || I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.out{})))))):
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

def bare(m: Maybe<&2, L.Call>) -> So(Bool.not(I.there(L.Call, m, y => I.there(U32, L.Call.root(y), (+r) => I.x.is_freed(I.X.none(), r))))):
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, None{}, _, _, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, Some{_}, _, _, _, _, _}}:
      {==}

# a role that ended has no work
def no.work(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +e: So(I.s.dead(l, L.Who.two{})), +c: U32) -> So(Bool.not(I.s.work(l, L.Who.two{}, c))):
  Tt.by(7n, [Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.not{Tt.F.v{1n}}}, Tt.F.and{Tt.F.not{Tt.F.v{2n}}, Tt.F.and{Tt.F.not{Tt.F.v{3n}}, Tt.F.and{Tt.F.not{Tt.F.v{4n}}, Tt.F.and{Tt.F.not{Tt.F.v{5n}}, Tt.F.not{Tt.F.v{6n}}}}}}}, Tt.F.v{0n}, Tt.F.not{Tt.F.v{1n}}], Tt.F.not{Tt.F.v{5n}}, [I.s.dead(l, L.Who.two{}), I.x.dies(I.X.none(), L.Who.two{}), I.s.cell(l, L.Who.two{}, c, 0), I.s.key(l, L.Who.two{}, c, 0), I.s.open(l, L.Who.two{}, c, 0), I.s.work(l, L.Who.two{}, c), I.s.runs(l, L.Who.two{})], Tuple{Ge.dead(l, d, g, I.X.none(), h, L.Who.two{}, c, 0, 0), Tuple{e, Tuple{{==}, Unit{}}}}, Unit{}, {==})

def rest.at(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +m: So(L.Link.main(l)), +e: So(I.s.dead(l, L.Who.two{})), +c: U32) -> So(Tt.so(I.c.open(l, c) && I.c.silent(l, c), Al.Out.has(l, c))):
  Tt.by(15n, [Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.or{Tt.F.v{2n}, Tt.F.or{Tt.F.v{3n}, Tt.F.v{4n}}}}, Tt.F.not{Tt.F.v{3n}}, Tt.F.not{Tt.F.v{4n}}, Tt.F.so{Tt.F.v{2n}, Tt.F.or{Tt.F.or{Tt.F.v{5n}, Tt.F.v{6n}}, Tt.F.or{Tt.F.or{Tt.F.v{8n}, Tt.F.v{9n}}, Tt.F.or{Tt.F.v{11n}, Tt.F.v{12n}}}}}, Tt.F.so{Tt.F.v{13n}, Tt.F.not{Tt.F.or{Tt.F.v{5n}, Tt.F.or{Tt.F.v{6n}, Tt.F.v{7n}}}}}, Tt.F.v{13n}, Tt.F.same{Tt.F.v{14n}, Tt.F.or{Tt.F.v{8n}, Tt.F.or{Tt.F.v{9n}, Tt.F.v{10n}}}}, Tt.F.not{Tt.F.v{14n}}], Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.or{Tt.F.v{11n}, Tt.F.v{12n}}}, [I.c.open(l, c), I.c.silent(l, c), I.c.goes(l, c), I.x.tidies(I.X.none(), c), I.x.freed(l, I.X.none(), c), I.c.new(l, c, L.Who.one{}), I.c.at(l, c, L.Who.one{}), I.c.stop(l, c, L.Who.one{}), I.c.new(l, c, L.Who.two{}), I.c.at(l, c, L.Who.two{}), I.c.stop(l, c, L.Who.two{}), I.c.new(l, c, L.Who.out{}), I.c.at(l, c, L.Who.out{}), L.Link.main(l), I.s.work(l, L.Who.two{}, c)], Tuple{Ge.goes(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), Tuple{{==}, Tuple{bare(I.call(l, c)), Tuple{somebody(I.call(l, c)), Tuple{Ge.main(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), Tuple{m, Tuple{Ge.work(l, d, g, I.X.none(), h, L.Who.two{}, c, 0, 0), Tuple{no.work(l, d, g, h, e, c), Unit{}}}}}}}}}, Unit{}, {==})

type Ghost is Data:
  Ghost{l: L.Link, d: I.Items(), g: I.Ranks()}

def rest.know(q: Ghost) -> Data:
  match q:
    case Ghost{+l, +d, +g}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X.none(), y)), K.P2(So(L.Link.main(l)), So(I.s.dead(l, L.Who.two{}))))

def rest.goal(q: Ghost, +c: U32) -> Data:
  match q:
    case Ghost{+l, _, _}:
      So(Tt.so(I.c.open(l, c) && I.c.silent(l, c), Al.Out.has(l, c)))

def rest.each(+q: Ghost, +hs: rest.know(q), +c: U32) -> rest.goal(q, c):
  match q hs:
    case Ghost{+l, +d, +g} Tuple{+h, Tuple{+m, +e}}:
      rest.at(l, d, g, h, m, e, c)

# LAW
def rest(+l: L.Link, +d: I.Items(), +g: I.Ranks()) -> Al.Rest.law(l, d, g):
  h => m => e => Ev.in(~Ghost, ~rest.know, ~rest.goal, ~rest.each, Ghost{l, d, g}, Tuple{h, Tuple{m, e}})

# Role two does nothing
# ---------------------

def dead.idle(s: L.Side, h: So(L.Side.is_dead(s))) -> No(L.Side.is_idle(s)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +b1, +b2, +b3, +b4, False{}}:
      K.ff(No(L.Side.is_idle(L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, False{}})), h)

def launch.none(+l: L.Link, e: So(I.s.dead(l, L.Who.two{}))) -> So(Al.Launch.is_none(L.Link.launch(l, L.Who.two{}))):
  +s = {L.Link.side(l, L.Who.two{}) : L.Side}
  +r = {L.Side.hears(s) || (L.Wait.is_none(L.Side.wait(s)) && ((L.Link.main(l) && False{}) || Nat.is_lt(0n, L.Side.count(s)))) : Bool}
  %Equal.sym(Bool, L.Side.is_idle(s), False{}, dead.idle(s, e)) : So(Al.Launch.is_none(L.Link.launch.if(_ && r, l, L.Who.two{})))
  {==}

# the look at an offer leaves the other marks of a side as they are
def Quiet(+l: L.Link) -> Data:
  So(Bool.not(I.s.runs(l, L.Who.two{})))

def set.runs(l: L.Link, w: L.Who, -x: L.Wait, h: Quiet(l)) -> Quiet(L.Link.set(l, w, L.Side.with_wait(L.Link.side(l, w), x))):
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      h
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      h
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      h

def near(x: L.Wait, +l: L.Link, +w: L.Who, h: Quiet(l)) -> Quiet(G.Woken.link(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.named{+cs, +wake}:
      set.runs(l, w, L.Wait.named{cs, L.Calls.near(wake, l, w)}, h)
    case L.Wait.any{}:
      h
    case L.Wait.none{}:
      h
    case L.Wait.user{}:
      h

def near.if(b: Bool, +l: L.Link, +w: L.Who, h: Quiet(l)) -> Quiet(G.Woken.link(L.Woken.if(b, l, w))):
  match b:
    case True{}:
      near(L.Side.wait(L.Link.side(l, w)), l, w, h)
    case False{}:
      h

def looked(+l: L.Link, +w: L.Who, h: Quiet(l)) -> Quiet(G.Woken.link(L.Link.near(l, w))):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), l, w, h)

def Fine(x: L.Acting) -> Data:
  So(Bool.not(Al.Act.asks_two(x)))

def woken(x: L.Woken, -next: L.Link -> L.Acting, h: Quiet(G.Woken.link(x)), ih: @+m: L.Link -> Quiet(m) -> Fine(next(m))) -> Fine(L.Woken.act(x, next)):
  match x:
    case L.Woken{_, Some{_}}:
      {==}
    case L.Woken{+l, None{}}:
      ih(l)(h)

def take(b: Bool, +l: L.Link, w: L.Who, -next: L.Link -> L.Acting, h: Quiet(l), e: {L.Side.runs(L.Link.side(l, w)) == b : Bool}, ih: @+m: L.Link -> Quiet(m) -> Fine(next(m))) -> Fine(L.Runs.act(b, l, w, next)):
  match b w:
    case True{} L.Who.one{}:
      {==}
    case True{} L.Who.out{}:
      {==}
    case True{} L.Who.two{}:
      K.ff(So(Bool.not(True{})), (%e : So(Bool.not(_)); h))
    case False{} +v:
      woken(L.Link.near(l, v), next, looked(l, v, h), ih)

def act(+l: L.Link, +w: L.Who, h: Quiet(l)) -> Fine(L.Link.act(l, w)):
  take(L.Side.runs(L.Link.side(l, w)), l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), h, {==},
    +m => i => take(L.Side.runs(L.Link.side(m, L.Who.other(w))), m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, i, {==}, +k => j => {==}))

# LAW
def idle(+l: L.Link, +w: L.Who) -> Al.Idle.law(l, w):
  e => h => _ => Tuple{launch.none(l, e), act(l, w, h)}

# A later offer
# -------------

def loud.pick(b: Bool, -x: Bool, -y: Bool, h: So(b), n: No(x)) -> So(Bool.not(Tt.pick(b, x, y))):
  match b:
    case True{}:
      %Equal.sym(Bool, x, False{}, n) : So(Bool.not(_))
      {==}
    case False{}:
      K.ff(So(Bool.not(y)), h)

def answered(x: L.Call) -> No(L.Answer.is_none(L.Call.answer(L.Call.with_answer(x, L.Answer.local{})))):
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def both(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))))) -> So(L.Call.is_open(Maybe.default(&2, L.Call, m, L.Call.none())) && L.Answer.is_none(L.Call.answer(Maybe.default(&2, L.Call, m, L.Call.none())))):
  match m:
    case Some{_}:
      h
    case None{}:
      K.ff(So(False{}), h)

# local at once
def no(+l: L.Link, +c: U32, +h: So(I.c.open(l, c) && I.c.silent(l, c))) -> So(Bool.not(I.c.silent(L.Link.no(l, c), c))):
  +x = L.Link.call(l, c)
  +y = {L.Call.with_answer(x, L.Answer.local{}) : L.Call}
  +p = {L.Link.put(l, c, y) : L.Link}
  +w = {L.Call.from(x) : L.Who}
  +t = {L.Side.with_near(L.Link.side(p, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(p, w)), c)) : L.Side}
  +m = {L.Link.set(p, w, t) : L.Link}
  +f = {L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, w)), c) : Bool}
  +n = {L.Link.push(m, w, f, L.What.answer{}, c) : L.Link}
  %Equal.sym(Bool, L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), True{}, both(I.call(l, c), h)) : So(Bool.not(I.c.silent(L.Link.answer.if(_, l, c, x, L.Answer.local{}), c)))
  %At.of.eq(m, n, c, z => L.Answer.is_none(L.Call.answer(z)), At.push.calls(m, w, f, L.What.answer{}, c)) : So(Bool.not(_))
  %At.of.eq(p, m, c, z => L.Answer.is_none(L.Call.answer(z)), At.set.calls(p, w, t)) : So(Bool.not(_))
  %Equal.sym(Bool, I.c.silent(p, c), Tt.pick(U32.is_eq(c, c), L.Answer.is_none(L.Call.answer(y)), I.c.silent(l, c)), At.of.put(l, c, y, c, z => L.Answer.is_none(L.Call.answer(z)))) : So(Bool.not(_))
  loud.pick(U32.is_eq(c, c), L.Answer.is_none(L.Call.answer(y)), I.c.silent(l, c), At.eq.refl(c), answered(x))

# a mark says nothing of the calls
def nears(b: Bool, +l: L.Link, +w: L.Who, +c: U32, h: So(I.c.open(l, c) && I.c.silent(l, c))) -> So(I.c.open(L.Link.nears(b, l, w, c), c) && I.c.silent(L.Link.nears(b, l, w, c), c)):
  match b:
    case False{}:
      h
    case True{}:
      +s = {L.Side.with_near(L.Link.side(l, w), L.Marks.add(L.Side.near(L.Link.side(l, w)), c)) : L.Side}
      %At.of.eq(l, L.Link.set(l, w, s), c, z => L.Call.is_open(z), At.set.calls(l, w, s)) : So(_ && I.c.silent(L.Link.set(l, w, s), c))
      %At.of.eq(l, L.Link.set(l, w, s), c, z => L.Answer.is_none(L.Call.answer(z)), At.set.calls(l, w, s)) : So(I.c.open(l, c) && _)
      h

def helper.no(b: Bool, -c: Bool, h: So(b)) -> No(Bool.not(b) && c):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(No(True{} && c), h)

def offer(l: L.Link, +c: U32, e: So(I.s.dead(l, L.Who.two{})), h: So(I.c.open(l, c) && I.c.silent(l, c)), g: So(Bool.not(Al.goes_out(Al.places(l))))) -> So(Bool.not(I.c.silent(L.Link.offer(True{}, l, c, L.Who.one{}), c))):
  match l:
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, Nil{}, +q, +qs, +lo, +go}:
      no(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, Nil{}, q, qs, lo, go}, c, h)
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, Con{L.Who.one{}, +r}, +q, +qs, +lo, +go}:
      +m = {L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, r, q, qs, lo, go} : L.Link}
      no(L.Link.nears(L.Link.can(m, L.Who.one{}, c), m, L.Who.one{}, c), c, nears(L.Link.can(m, L.Who.one{}, c), m, L.Who.one{}, c, h))
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, Con{L.Who.two{}, +r}, +q, +qs, +lo, +go}:
      +m = {L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, r, q, qs, lo, go} : L.Link}
      +n = {L.Link.nears(L.Link.can(m, L.Who.two{}, c), m, L.Who.one{}, c) : L.Link}
      %Equal.sym(Bool, L.Link.can(m, L.Who.two{}, c), False{}, helper.no(L.Side.is_dead(x2), U32.is_lt(c, s0), e)) : So(Bool.not(I.c.silent(L.Link.send(_, n, c, L.Who.two{}, k => L.Link.no(k, c)), c)))
      no(n, c, nears(L.Link.can(m, L.Who.two{}, c), m, L.Who.one{}, c, h))
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, Con{L.Who.out{}, +r}, +q, +qs, +lo, +go}:
      +m = {L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, Con{L.Who.out{}, r}, q, qs, lo, go} : L.Link}
      K.ff(So(Bool.not(I.c.silent(L.Link.offer(True{}, m, c, L.Who.one{}), c))), g)

# LAW
def offers(+l: L.Link, +c: U32) -> Al.Offer.law(l, c):
  e => h => g => offer(l, c, e, h, g)
