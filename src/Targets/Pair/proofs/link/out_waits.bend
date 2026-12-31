# Who waits for the outside
# =========================
#
# A role that is stuck waits for a call of its own. The other role does not have it, and it has no answer. The outside heard of all that is new. So the outside has the call, and the pair can wait for it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./free.bend as Fr
import ./waits.bend as Wt
import ./message_make.bend as Me

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# One call
# --------

def runs.out(m: Maybe<&2, L.Call>) -> So(Tt.so(I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x))), I.there(L.Call, m, x => L.Runs.is_near(L.Call.runs(x))) || (I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), L.Who.out{})) || I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.out{}))))):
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

def freed.no(m: Maybe<&2, L.Call>) -> {I.there(L.Call, m, x => I.there(U32, L.Call.root(x), (+r) => I.has(Nil{}, r))) == False{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, None{}, _, _, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, Some{_}, _, _, _, _, _}}:
      {==}

def queue.no(todo: L.Us(), late: L.Us(), +j: U32, h: So(Bool.not(L.Us.are(todo) || L.Us.are(late)))) -> {(I.has(todo, j) || I.has(late, j)) == False{} : Bool}:
  match todo late:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+a, +b}:
      K.ff({I.has(Con{a, b}, j) == False{} : Bool}, h)
    case Con{+a, +b} +c:
      K.ff({(I.has(Con{a, b}, j) || I.has(c, j)) == False{} : Bool}, h)

def or.not(a: Bool, b: Bool, c: Bool, h: So(Bool.not((a || b) || c))) -> So(Bool.not(b)):
  match a b c:
    case _ False{} _:
      {==}
    case True{} True{} _:
      h
    case False{} True{} _:
      h

def news.no(n: L.News, +j: U32, h: So(Bool.not(L.News.is_some(n)))) -> {I.in_queue(I.submits(n), j) == False{} : Bool}:
  match n:
    case L.News{L.Queue{+a, +b}, L.Queue{+c, +e}, L.Queue{+p, +q}}:
      queue.no(c, e, j, or.not((L.Us.are(a) || L.Us.are(b)), (L.Us.are(c) || L.Us.are(e)), (L.Us.are(p) || L.Us.are(q)), h))

def at.of(+o: Bool, +a: Bool, +go: Bool, +fr: Bool, +n: Bool, +wo: Bool, +ao: Bool, +qs: Bool, +hoa: So(o && a), +hn: So(Bool.not(n)), +hg: So(Tt.so(o && a, go || (False{} || fr))), +hf: So(Bool.not(fr)), +hr: So(Tt.so(go, n || (wo || ao))), +hs: So(Tt.so(wo && True{}, qs || False{})), +hq: So(Bool.not(qs))) -> So(ao):
  Tt.by(8n, [Tt.F.and{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.not{Tt.F.v{4n}}, Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.or{Tt.F.v{2n}, Tt.F.or{Tt.F.not{Tt.F.t{}}, Tt.F.v{3n}}}}, Tt.F.not{Tt.F.v{3n}}, Tt.F.so{Tt.F.v{2n}, Tt.F.or{Tt.F.v{4n}, Tt.F.or{Tt.F.v{5n}, Tt.F.v{6n}}}}, Tt.F.so{Tt.F.and{Tt.F.v{5n}, Tt.F.t{}}, Tt.F.or{Tt.F.v{7n}, Tt.F.not{Tt.F.t{}}}}, Tt.F.not{Tt.F.v{7n}}],
    Tt.F.v{6n}, [o, a, go, fr, n, wo, ao, qs], Tuple{hoa, Tuple{hn, Tuple{hg, Tuple{hf, Tuple{hr, Tuple{hs, Tuple{hq, Unit{}}}}}}}}, Unit{}, {==})

def not.of(-a: Bool, h: {a == False{} : Bool}) -> So(Bool.not(a)):
  %Equal.sym(Bool, a, False{}, h) : So(Bool.not(_))
  {==}

# LAW: the outside has the call
def at.out(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +j: U32, +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +hn: So(Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))), +ho: So(I.c.open(l, j) && I.c.silent(l, j)), +hf: So(Bool.not(I.c.near(l, j)))) -> So(I.c.at(l, j, L.Who.out{})):
  at.of(I.c.open(l, j), I.c.silent(l, j), I.c.goes(l, j), I.x.freed(l, I.X.none(), j), I.c.near(l, j), I.c.new(l, j, L.Who.out{}), I.c.at(l, j, L.Who.out{}), I.s.submits(l, L.Who.out{}, j), ho, hf, Ge.goes(l, d, g, I.X.none(), old, L.Who.one{}, j, 0, 0), not.of(I.x.freed(l, I.X.none(), j), freed.no(I.call(l, j))), runs.out(I.call(l, j)),
    Ge.submit(l, d, g, I.X.none(), old, L.Who.out{}, j, 0, 0), not.of(I.s.submits(l, L.Who.out{}, j), news.no(L.Side.news(L.Link.side(l, L.Who.out{})), j, hn)))

def opened.some(m: Maybe<&2, Pa.Offer>, -p: Maybe<&2, U32>, h: So(Maybe.is_some(&2, Pa.Offer, m))) -> So(Maybe.is_some(&2, Ro.Open, I.opened(p, m))):
  match m:
    case None{}:
      h
    case Some{_}:
      {==}

def open.see(m: Maybe<&2, L.Call>, +d: I.Items(), -t: L.Call -> Maybe<&2, U32>, h: So(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.out{}))), o: So(I.there(L.Call, m, x => Maybe.is_some(&2, Pa.Offer, I.offer(d, x))))) -> So(Maybe.is_some(&2, Ro.Open, I.by(L.Call, Ro.Open, m, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(t(x), I.offer(d, x)), None{})))):
  match m:
    case None{}:
      h
    case Some{L.Call{+n, +w1, +j, +u, +r, +b, L.Runs.at{L.Who.out{}}, +a, +p, +y}}:
      opened.some(Ro.Item.offer(I.item(d, n)), t(L.Call{n, w1, j, u, r, b, L.Runs.at{L.Who.out{}}, a, p, y}), o)
    case Some{L.Call{+n, +w1, +j, +u, +r, +b, L.Runs.at{L.Who.one{}}, +a, +p, +y}}:
      K.ff(So(Maybe.is_some(&2, Ro.Open, I.by(L.Call, Ro.Open, Some{L.Call{n, w1, j, u, r, b, L.Runs.at{L.Who.one{}}, a, p, y}}, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(t(x), I.offer(d, x)), None{})))), h)
    case Some{L.Call{+n, +w1, +j, +u, +r, +b, L.Runs.at{L.Who.two{}}, +a, +p, +y}}:
      K.ff(So(Maybe.is_some(&2, Ro.Open, I.by(L.Call, Ro.Open, Some{L.Call{n, w1, j, u, r, b, L.Runs.at{L.Who.two{}}, a, p, y}}, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(t(x), I.offer(d, x)), None{})))), h)
    case Some{L.Call{+n, +w1, +j, +u, +r, +b, L.Runs.new{+z}, +a, +p, +y}}:
      h
    case Some{L.Call{+n, +w1, +j, +u, +r, +b, L.Runs.none{}, +a, +p, +y}}:
      h
    case Some{L.Call{+n, +w1, +j, +u, +r, +b, L.Runs.stop{+z}, +a, +p, +y}}:
      K.ff(So(Maybe.is_some(&2, Ro.Open, I.by(L.Call, Ro.Open, Some{L.Call{n, w1, j, u, r, b, L.Runs.stop{z}, a, p, y}}, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(t(x), I.offer(d, x)), None{})))), h)

def has.open(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)))) -> So(Maybe.is_some(&2, L.Call, m)):
  match m:
    case None{}:
      h
    case Some{_}:
      {==}

# LAW: so the pair offers it to the outside
def open.out(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +j: U32, +v: Ro.Talk, +ht: Me.Talks(l, d, v), +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +ho: So(I.c.open(l, j)), +ha: So(I.c.at(l, j, L.Who.out{}))) -> So(Ro.Opens.have(W.open(v), j)):
  %Equal.sym(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, W.open(v), j), I.out.open(d, l, j), Me.open.at(l, d, v, ht, j)) : So(Maybe.is_some(&2, Ro.Open, _))
  open.see(I.call(l, j), d, x => I.ticket(l, L.Call.root(x)), ha, Tt.so.get(I.c.has(l, j), I.d.offer(l, d, j), has.open(I.call(l, j), ho), Ge.offer(l, d, g, I.X.none(), old, L.Who.one{}, j, 0, 0)))

# The calls that a role waits for
# -------------------------------

def named.go(+o: Bool, +f: Bool, +a: Bool, +n: Bool, +nm: Bool, +wk: Bool, +rn: Bool, +aw: Bool, +fs: Bool, +y: Bool, +h0: So(nm), +h1: So(Bool.not(rn)), +h2: So(Tt.so(Bool.not(rn) && (True{} && nm), aw && (o && (f && Tt.so(a && n, wk))))), +h3: So(Tt.so(o && (f && (a && n)), Bool.not(nm || y))), +h4: So(Tt.so(Bool.not(rn) && (True{} && (True{} && (o && (f && (Bool.not(a) && aw))))), fs || False{})), +h5: So(Bool.not(fs))) -> So((o && a) && Bool.not(n)):
  Tt.by(10n, [Tt.F.v{4n}, Tt.F.not{Tt.F.v{6n}}, Tt.F.so{Tt.F.and{Tt.F.not{Tt.F.v{6n}}, Tt.F.and{Tt.F.t{}, Tt.F.v{4n}}}, Tt.F.and{Tt.F.v{7n}, Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.so{Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}, Tt.F.v{5n}}}}}}, Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}}}, Tt.F.not{Tt.F.or{Tt.F.v{4n}, Tt.F.v{9n}}}},
      Tt.F.so{Tt.F.and{Tt.F.not{Tt.F.v{6n}}, Tt.F.and{Tt.F.t{}, Tt.F.and{Tt.F.t{}, Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.not{Tt.F.v{2n}}, Tt.F.v{7n}}}}}}}, Tt.F.or{Tt.F.v{8n}, Tt.F.not{Tt.F.t{}}}}, Tt.F.not{Tt.F.v{8n}}], Tt.F.and{Tt.F.and{Tt.F.v{0n}, Tt.F.v{2n}}, Tt.F.not{Tt.F.v{3n}}},
    [o, f, a, n, nm, wk, rn, aw, fs, y], Tuple{h0, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Tuple{h5, Unit{}}}}}}}, Unit{}, {==})

def any.go(+o: Bool, +f: Bool, +a: Bool, +n: Bool, +nm: Bool, +qa: Bool, +h0: So(o && f), +h3: So(Tt.so(o && (f && (a && n)), Bool.not(nm || True{}))), +h4: So(Tt.so(o && (f && (Bool.not(a) && True{})), qa || False{})), +h5: So(Bool.not(qa))) -> So((o && a) && Bool.not(n)):
  Tt.by(6n, [Tt.F.and{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}}}, Tt.F.not{Tt.F.or{Tt.F.v{4n}, Tt.F.t{}}}}, Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.not{Tt.F.v{2n}}, Tt.F.t{}}}}, Tt.F.or{Tt.F.v{5n}, Tt.F.not{Tt.F.t{}}}}, Tt.F.not{Tt.F.v{5n}}], Tt.F.and{Tt.F.and{Tt.F.v{0n}, Tt.F.v{2n}}, Tt.F.not{Tt.F.v{3n}}},
    [o, f, a, n, nm, qa], Tuple{h0, Tuple{h3, Tuple{h4, Tuple{h5, Unit{}}}}}, Unit{}, {==})

def first.none(fs: L.Us(), +j: U32, -b: Bool, h: So(Bool.not(L.Us.are(fs) || b))) -> So(Bool.not(I.has(fs, j))):
  match fs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      K.ff(So(Bool.not(I.has(Con{x, r}, j))), h)

def or.fst(a: Bool, -b: Bool, h: So(Bool.not((True{} && a) || b))) -> So(Bool.not(a)):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def stuck.first(s: L.Side, +cs: L.Us(), +wake: L.Us(), +j: U32, e: {L.Side.wait(s) == L.Wait.named{cs, wake} : L.Wait}, h: So(Bool.not(L.Side.hears(s)))) -> So(Bool.not(I.has(L.Side.first(s), j))):
  match s:
    case L.Side{+a1, +a2, +a3, +a4, +a5, +x, +a7, +a8, +a9, +a10, +fs, +ns, +a13, +a14}:
      first.none(fs, j, L.News.can_end(ns, False{}), (%e : So(Bool.not(L.Side.hears.of(_, L.Side{a1, a2, a3, a4, a5, x, a7, a8, a9, a10, fs, ns, a13, a14}))); h))

def stuck.answer(s: L.Side, +j: U32, e: {L.Side.wait(s) == L.Wait.any{} : L.Wait}, h: So(Bool.not(L.Side.hears(s)))) -> So(Bool.not(I.in_queue(I.answers(L.Side.news(s)), j))):
  match s:
    case L.Side{+a1, +a2, +a3, +a4, +a5, +x, +a7, +a8, +a9, +a10, +fs, L.News{L.Queue{+a, +b}, +ss, +cs}, +a13, +a14}:
      not.of(I.has(a, j) || I.has(b, j), queue.no(a, b, j, or.fst(L.Us.are(a) || L.Us.are(b), L.Queue.is_some(ss), (%e : So(Bool.not(L.Side.hears.of(_, L.Side{a1, a2, a3, a4, a5, x, a7, a8, a9, a10, fs, L.News{L.Queue{a, b}, ss, cs}, a13, a14}))); h))))

# The call j of w. named: w waits for it by its name
def by.name(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +cs: L.Us(), +wake: L.Us(), +j: U32, +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +hx: {L.Side.wait(L.Link.side(l, w)) == L.Wait.named{cs, wake} : L.Wait}, +hr: So(Bool.not(I.s.runs(l, w))), +hh: So(Bool.not(L.Side.hears(L.Link.side(l, w)))), +hf: So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), Bool.not(I.s.named(l, w, j) || L.Wait.is_any(L.Side.wait(L.Link.side(l, w)))))), +hj: So(I.has(cs, j))) -> So((I.c.open(l, j) && I.c.silent(l, j)) && Bool.not(I.c.near(l, j))):
  named.go(I.c.open(l, j), I.c.from(l, j, w), I.c.silent(l, j), I.c.near(l, j), I.s.named(l, w, j), I.s.wakes(l, w, j), I.s.runs(l, w), I.s.awaits(l, w, j), I.s.first(l, w, j), L.Wait.is_any(L.Side.wait(L.Link.side(l, w))), (%Equal.sym(L.Wait, L.Side.wait(L.Link.side(l, w)), L.Wait.named{cs, wake}, hx) : So(I.has(I.Wait.names(_), j)); hj), hr,
    Ge.named(l, d, g, I.X.none(), old, w, j, 0, 0), hf, Ge.first(l, d, g, I.X.none(), old, w, j, 0, 0), stuck.first(L.Link.side(l, w), cs, wake, j, hx, hh))

def by.any(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +j: U32, +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +hx: {L.Side.wait(L.Link.side(l, w)) == L.Wait.any{} : L.Wait}, +hh: So(Bool.not(L.Side.hears(L.Link.side(l, w)))), +hf: So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), Bool.not(I.s.named(l, w, j) || L.Wait.is_any(L.Side.wait(L.Link.side(l, w)))))), +ho: So(I.c.open(l, j) && I.c.from(l, j, w))) -> So((I.c.open(l, j) && I.c.silent(l, j)) && Bool.not(I.c.near(l, j))):
  any.go(I.c.open(l, j), I.c.from(l, j, w), I.c.silent(l, j), I.c.near(l, j), I.s.named(l, w, j), I.s.answers(l, w, j), ho, (%hx : So(Tt.so(I.c.open(l, j) && (I.c.from(l, j, w) && (I.c.silent(l, j) && I.c.near(l, j))), Bool.not(I.s.named(l, w, j) || L.Wait.is_any(_)))); hf), Ge.heard(l, d, g, I.X.none(), old, w, j, 0, 0), stuck.answer(L.Link.side(l, w), j, hx, hh))

# So it is open for the pair
def goes.out(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +j: U32, +v: Ro.Talk, +ht: Me.Talks(l, d, v), +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +hn: So(Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))), +h: So((I.c.open(l, j) && I.c.silent(l, j)) && Bool.not(I.c.near(l, j)))) -> So(Ro.Opens.have(W.open(v), j)):
  +a = {Wt.and.l(I.c.open(l, j) && I.c.silent(l, j), Bool.not(I.c.near(l, j)), h) : So(I.c.open(l, j) && I.c.silent(l, j))}
  open.out(l, d, g, j, v, ht, old, Wt.and.l(I.c.open(l, j), I.c.silent(l, j), a), at.out(l, d, g, j, old, hn, a, Wt.and.r(I.c.open(l, j) && I.c.silent(l, j), Bool.not(I.c.near(l, j)), h)))

# All of them
# -----------

type Tl2 is Data:
  Tl2{c: U32, r: L.Us(), os: Ro.Table(Ro.Open)}

def tail.know(q: Tl2) -> Data:
  match q:
    case Tl2{c, +r, +os}:
      Ev.Every(j => So(Tt.so(I.has(Con{c, r}, j), Ro.Opens.have(os, j))))

def tail.goal(q: Tl2, +j: U32) -> Data:
  match q:
    case Tl2{_, +r, +os}:
      So(Tt.so(I.has(r, j), Ro.Opens.have(os, j)))

def or.so(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a || b, c))) -> So(Tt.so(b, c)):
  match a b:
    case _ False{}:
      {==}
    case True{} True{}:
      h
    case False{} True{}:
      h

def tail.each(+q: Tl2, +h: tail.know(q), +j: U32) -> tail.goal(q, j):
  match q:
    case Tl2{+c, +r, +os}:
      or.so(U32.is_eq(c, j), I.has(r, j), Ro.Opens.have(os, j), Ev.out(i => So(Tt.so(I.has(Con{c, r}, i), Ro.Opens.have(os, i))), h, j))

def all.open(cs: L.Us(), +os: Ro.Table(Ro.Open), +f: Ev.Every(j => So(Tt.so(I.has(cs, j), Ro.Opens.have(os, j))))) -> So(Ro.Opens.have_all(cs, os)):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      Wt.and.in(Ro.Opens.have(os, c), Ro.Opens.have_all(r, os), Tt.so.get(I.has(Con{c, r}, c), Ro.Opens.have(os, c), Fr.has.first(c, I.has(r, c)), Ev.out(j => So(Tt.so(I.has(Con{c, r}, j), Ro.Opens.have(os, j))), f, c)), all.open(r, os, Ev.in(~Tl2, ~tail.know, ~tail.goal, ~tail.each, Tl2{c, r, os}, f)))

def some.name(os: Ro.Table(Ro.Open), +j: U32, h: So(Ro.Opens.have(os, j))) -> So(Ro.List.has_one(Ro.Opens.names(os))):
  match os:
    case Nil{}:
      h
    case Con{Ro.Row{_, _}, _}:
      {==}
