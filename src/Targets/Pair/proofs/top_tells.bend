# What a message of a role and a row leave alone
# ==============================================
#
# Main offers with a place for each offer: then no place is left. Without places an offer comes back, and takes none.

import Base
import ../../../Shared/tree.bend as Tr
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ./top_flags.bend as F

def with_flags(p: F.Flags, ps: List<&2, L.Who>) -> F.Flags:
  match p:
    case F.Flags{a, b, c, _, main}: F.Flags{a, b, c, ps, main}

def places(p: F.Flags) -> List<&2, L.Who>:
  match p:
    case F.Flags{_, _, _, ps, _}: ps

# m has the flags of l, and the places ps
def G(-l: L.Link, -m: L.Link, -ps: List<&2, L.Who>) -> Data:
  {F.flags(m) == with_flags(F.flags(l), ps) : F.Flags}

def flags.same(p: F.Flags) -> {with_flags(p, places(p)) == p : F.Flags}:
  match p:
    case F.Flags{_, _, _, _, _}: {==}

def flags.twice(p: F.Flags, -ps: List<&2, L.Who>, -qs: List<&2, L.Who>) -> {with_flags(with_flags(p, ps), qs) == with_flags(p, qs) : F.Flags}:
  match p:
    case F.Flags{_, _, _, _, _}: {==}

def flags.at(p: F.Flags, -ps: List<&2, L.Who>) -> {places(with_flags(p, ps)) == ps : List<&2, L.Who>}:
  match p:
    case F.Flags{_, _, _, _, _}: {==}

def g.after(-l: L.Link, -m: L.Link, -n: L.Link, -ps: List<&2, L.Who>, a: G(l, m, ps), b: F.E(m, n)) -> G(l, n, ps):
  Equal.trans(F.Flags, F.flags(n), F.flags(m), with_flags(F.flags(l), ps), b, a)

def g.before(-l: L.Link, -m: L.Link, -n: L.Link, -ps: List<&2, L.Who>, a: F.E(l, m), b: G(m, n, ps)) -> G(l, n, ps):
  Equal.trans(F.Flags, F.flags(n), with_flags(F.flags(m), ps), with_flags(F.flags(l), ps), b, Equal.cong(F.Flags, F.Flags, z => with_flags(z, ps), F.flags(m), F.flags(l), a))

def g.tr(+l: L.Link, -m: L.Link, -n: L.Link, -ps: List<&2, L.Who>, -qs: List<&2, L.Who>, a: G(l, m, ps), b: G(m, n, qs)) -> G(l, n, qs):
  Equal.trans(F.Flags, F.flags(n), with_flags(F.flags(m), qs), with_flags(F.flags(l), qs), b,
    Equal.trans(F.Flags, with_flags(F.flags(m), qs), with_flags(with_flags(F.flags(l), ps), qs), with_flags(F.flags(l), qs),
      Equal.cong(F.Flags, F.Flags, z => with_flags(z, qs), F.flags(m), with_flags(F.flags(l), ps), a), flags.twice(F.flags(l), ps, qs)))

# the places of a link with these flags
def Ps(-l: L.Link, -ps: List<&2, L.Who>) -> Data:
  {places(F.flags(l)) == ps : List<&2, L.Who>}

def ps.after(-l: L.Link, -m: L.Link, -ps: List<&2, L.Who>, e: F.E(l, m), h: Ps(l, ps)) -> Ps(m, ps):
  Equal.trans(List<&2, L.Who>, places(F.flags(m)), places(F.flags(l)), ps, Equal.cong(F.Flags, List<&2, L.Who>, z => places(z), F.flags(m), F.flags(l), e), h)

def ps.of(+l: L.Link, -m: L.Link, -ps: List<&2, L.Who>, g: G(l, m, ps)) -> Ps(m, ps):
  Equal.trans(List<&2, L.Who>, places(F.flags(m)), places(with_flags(F.flags(l), ps)), ps, Equal.cong(F.Flags, List<&2, L.Who>, z => places(z), F.flags(m), with_flags(F.flags(l), ps), g), flags.at(F.flags(l), ps))

def g.same(+l: L.Link, -ps: List<&2, L.Who>, h: Ps(l, ps)) -> G(l, l, ps):
  %h : {F.flags(l) == with_flags(F.flags(l), _) : F.Flags}
  Equal.sym(F.Flags, with_flags(F.flags(l), places(F.flags(l))), F.flags(l), flags.same(F.flags(l)))

# An offer
# --------

def nears(b: Bool, +l: L.Link, +v: L.Who, +c: U32) -> F.E(l, L.Link.nears(b, l, v, c)):
  match b:
    case True{}: F.set(l, v, L.Side.with_near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c)), F.s.near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c)))
    case False{}: {==}

def no(+l: L.Link, +c: U32) -> F.E(l, L.Link.no(l, c)):
  F.answer(l, c, L.Answer.local{})

def send(b: Bool, +l: L.Link, +c: U32, +w: L.Who) -> F.E(l, L.Link.send(b, l, c, w, k => L.Link.no(k, c))):
  match b:
    case False{}: no(l, c)
    case True{}:
      +m: L.Link = L.Link.edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w}))
      +n: L.Link = L.Link.set(m, w, L.Side.add_work(L.Link.side(m, w), c))
      F.tr(l, m, L.Link.push(n, w, False{}, L.What.submit{}, c), F.edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w})),
        F.tr(m, n, L.Link.push(n, w, False{}, L.What.submit{}, c), F.set(m, w, L.Side.add_work(L.Link.side(m, w), c), F.s.add_work(L.Link.side(m, w), c)), F.push(n, w, False{}, L.What.submit{}, c)))

def sent(+m: L.Link, +c: U32, +v: L.Who, +w: L.Who, +b: Bool) -> F.E(m, L.Link.send(b, L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c))):
  +n: L.Link = L.Link.nears(L.Link.can(m, w, c), m, v, c)
  F.tr(m, n, L.Link.send(b, n, c, w, k => L.Link.no(k, c)), nears(L.Link.can(m, w, c), m, v, c), send(b, n, c, w))

# the places after k offers
def rest(k: Nat, ps: List<&2, L.Who>) -> List<&2, L.Who>:
  match k ps:
    case 0n qs: qs
    case 1n+_ Nil{}: Nil{}
    case 1n+m Con{_, qs}: rest(m, qs)

def offer.at(l: L.Link, +c: U32, +v: L.Who) -> G(l, L.Link.offer(True{}, l, c, v), rest(1n, places(F.flags(l)))):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Con{+w, +ps}, +ask, +asked, +loose, +gone}:
      +m: L.Link = L.Link{main, cap, slots, names, shapes, calls, one, two, out, ps, ask, asked, loose, gone}
      sent(m, c, v, w, Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)))
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Nil{}, +ask, +asked, +loose, +gone}:
      no(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, asked, loose, gone}, c)

def offer(+l: L.Link, +c: U32, +v: L.Who, -ps: List<&2, L.Who>, h: Ps(l, ps)) -> G(l, L.Link.offer(True{}, l, c, v), rest(1n, ps)):
  %h : G(l, L.Link.offer(True{}, l, c, v), rest(1n, _))
  offer.at(l, c, v)

def Named.l(n: L.Named) -> L.Link:
  match n:
    case L.Named{l, _}: l

def add(l: L.Link, -x: L.Call) -> F.E(l, Named.l(L.Link.add(l, x))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def open(+l: L.Link, +w: L.Who, +t: U32, +c: U32) -> F.E(l, L.Link.open(l, w, t, c)):
  F.set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)), F.s.open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)))

def part(+l: L.Link, p: Maybe<&2, U32>, +c: U32) -> F.E(l, L.Link.part(l, p, c)):
  match p:
    case Some{+k}: F.edit(l, k, (+x) => L.Call.with_parts(x, L.Marks.add(L.Call.parts(x), c)))
    case None{}: {==}

def named.fork(n: L.Named, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +ps: List<&2, L.Who>, h: Ps(Named.l(n), ps)) -> G(Named.l(n), L.Named.fork(n, w, t, p, True{}), rest(1n, ps)):
  match n:
    case L.Named{+l, +c}:
      +a: L.Link = L.Link.open(l, w, t, c)
      +b: L.Link = L.Link.part(a, p, c)
      +e: F.E(l, b) = F.tr(l, a, b, open(l, w, t, c), part(a, p, c))
      g.before(l, b, L.Link.offer(True{}, b, c, w), rest(1n, ps), e, offer(b, c, w, ps, ps.after(l, b, ps, e, h)))

# an offer that is no part of another one
def fork(+l: L.Link, +w: L.Who, +t: U32, +at: U32, +ps: List<&2, L.Who>, h: Ps(l, ps)) -> G(l, L.Link.fork(l, w, None{}, t, at), rest(1n, ps)):
  +a: L.Link = L.Link.use(l, L.Link.node(l, w, at))
  +n: L.Named = L.Link.add(a, L.Call{L.Link.node(l, w, at), w, t, None{}, L.Under.root(None{}, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})
  +e: F.E(l, Named.l(n)) = F.tr(l, a, Named.l(n), F.use(l, L.Link.node(l, w, at)), add(a, L.Call{L.Link.node(l, w, at), w, t, None{}, L.Under.root(None{}, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}))
  g.before(l, Named.l(n), L.Link.fork(l, w, None{}, t, at), rest(1n, ps), e, named.fork(n, w, t, None{}, ps, ps.after(l, Named.l(n), ps, e, h)))

# Without places
# --------------

def offer.none(b: Bool, +l: L.Link, +c: U32, +v: L.Who, +h: Ps(l, Nil{})) -> F.E(l, L.Link.offer(b, l, c, v)):
  match b:
    case False{}: no(l, c)
    case True{}: Equal.trans(F.Flags, F.flags(L.Link.offer(True{}, l, c, v)), with_flags(F.flags(l), Nil{}), F.flags(l), offer(l, c, v, Nil{}, h), Equal.sym(F.Flags, F.flags(l), with_flags(F.flags(l), Nil{}), g.same(l, Nil{}, h)))

def named.fork.none(n: L.Named, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool, h: Ps(Named.l(n), Nil{})) -> F.E(Named.l(n), L.Named.fork(n, w, t, p, b)):
  match n:
    case L.Named{+l, +c}:
      +a: L.Link = L.Link.open(l, w, t, c)
      +b2: L.Link = L.Link.part(a, p, c)
      +e: F.E(l, b2) = F.tr(l, a, b2, open(l, w, t, c), part(a, p, c))
      F.tr(l, b2, L.Link.offer(b, b2, c, w), e, offer.none(b, b2, c, w, ps.after(l, b2, Nil{}, e, h)))

def fork.none(+l: L.Link, +w: L.Who, +p: Maybe<&2, U32>, +t: U32, +at: U32, h: Ps(l, Nil{})) -> F.E(l, L.Link.fork(l, w, p, t, at)):
  +a: L.Link = L.Link.use(l, L.Link.node(l, w, at))
  +n: L.Named = L.Link.add(a, L.Call{L.Link.node(l, w, at), w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})
  +e: F.E(l, Named.l(n)) = F.tr(l, a, Named.l(n), F.use(l, L.Link.node(l, w, at)), add(a, L.Call{L.Link.node(l, w, at), w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}))
  F.tr(l, Named.l(n), L.Link.fork(l, w, p, t, at), e, named.fork.none(n, w, t, p, L.Under.is_ok(p, l, w), ps.after(l, Named.l(n), Nil{}, e, h)))

# Blocks and notes
# ----------------

def key.set(l: L.Link, +t: L.Dict(L.Shape), w: L.Who, +k: U32, +n: U32) -> F.E(L.Link.with_shapes(l, t), L.Link.set(L.Link.with_shapes(l, t), w, L.Side.key(L.Link.side(l, w), k, n))):
  match l w:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone} L.Who.one{}:
      F.set(L.Link{main, cap, slots, names, t, calls, one, two, out, places, ask, asked, loose, gone}, L.Who.one{}, L.Side.key(one, k, n), F.s.keys(one, Tr.Tree.add(~U32, L.Side.keys(one), k, n)))
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone} L.Who.two{}:
      F.set(L.Link{main, cap, slots, names, t, calls, one, two, out, places, ask, asked, loose, gone}, L.Who.two{}, L.Side.key(two, k, n), F.s.keys(two, Tr.Tree.add(~U32, L.Side.keys(two), k, n)))
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone} L.Who.out{}:
      F.set(L.Link{main, cap, slots, names, t, calls, one, two, out, places, ask, asked, loose, gone}, L.Who.out{}, L.Side.key(out, k, n), F.s.keys(out, Tr.Tree.add(~U32, L.Side.keys(out), k, n)))

def block(+l: L.Link, +w: L.Who, s: Ro.Slice<L.Body>) -> F.E(l, L.Link.block(l, w, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +v: L.Side = L.Link.side(l, w)
      +ns: L.Us() = L.Us.map(kids, L.Side.keys(v))
      +a: L.Link = L.Link.with_shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}))
      +b: L.Link = L.Link.set(a, w, L.Side.key(v, k, n))
      +c: L.Link = L.Link.use_all(ns, b)
      +d: L.Link = L.Link.use(c, n)
      +z: L.Link = L.Link.lose_maybe(d, Tr.Tree.get(~U32, L.Side.keys(v), k))
      F.tr(l, a, z, F.shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n})), F.tr(a, b, z, key.set(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}), w, k, n),
        F.tr(b, c, z, F.use_all(ns, b), F.tr(c, d, z, F.use(c, n), F.lose_maybe(d, Tr.Tree.get(~U32, L.Side.keys(v), k))))))

def unkeys(ks: L.Us(), +w: L.Who, +l: L.Link) -> F.E(l, L.Link.unkeys(ks, w, l)):
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}:
      +s: L.Side = L.Link.side(l, w)
      +a: L.Link = L.Link.set(l, w, L.Side.unkey(s, k))
      +b: L.Link = L.Link.lose_maybe(a, Tr.Tree.get(~U32, L.Side.keys(s), k))
      F.tr(l, a, L.Link.unkeys(rest, w, b), F.set(l, w, L.Side.unkey(s, k), F.s.keys(s, Tr.Tree.del(~U32, L.Side.keys(s), k))), F.tr(a, b, L.Link.unkeys(rest, w, b), F.lose_maybe(a, Tr.Tree.get(~U32, L.Side.keys(s), k)), unkeys(rest, w, b)))

def parts(ps: List<&2, L.Part>, +w: L.Who, +l: L.Link) -> F.E(l, L.Link.parts(ps, w, l)):
  match ps:
    case Nil{}: {==}
    case Con{L.Part.block{+s}, +rest}: F.tr(l, L.Link.block(l, w, s), L.Link.parts(rest, w, L.Link.block(l, w, s)), block(l, w, s), parts(rest, w, L.Link.block(l, w, s)))
    case Con{L.Part.retire{+k}, +rest}: F.tr(l, L.Link.unkeys([k], w, l), L.Link.parts(rest, w, L.Link.unkeys([k], w, l)), unkeys([k], w, l), parts(rest, w, L.Link.unkeys([k], w, l)))

def drop(+l: L.Link, c: Maybe<&2, U32>) -> F.E(l, L.Link.drop(l, c)):
  match c:
    case Some{+k}: F.close(l, k)
    case None{}: {==}

def note.none(n: Ro.Note, +w: L.Who, +l: L.Link, h: Ps(l, Nil{})) -> F.E(l, L.Link.note(n, w, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}: fork.none(l, w, p, t, at, h)
    case Ro.Note.ready{+c, +at}: F.ended(l, c, L.Answer.value{L.Link.node(l, w, at)})
    case Ro.Note.none{+c}: F.ended(l, c, L.Answer.local{})
    case Ro.Note.drop{+t}: drop(l, L.Link.by_ticket(l, w, t))

# without places nothing changes
def notes.none(ns: List<&2, Ro.Note>, +w: L.Who, +l: L.Link, +h: Ps(l, Nil{})) -> F.E(l, L.Link.notes(ns, w, l)):
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}:
      +m: L.Link = L.Link.note(n, w, l)
      +e: F.E(l, m) = note.none(n, w, l, h)
      F.tr(l, m, L.Link.notes(rest, w, m), e, notes.none(rest, w, m, ps.after(l, m, Nil{}, e, h)))

# how many offers
def forks(ns: List<&2, Ro.Note>) -> Nat:
  match ns:
    case Nil{}: 0n
    case Con{Ro.Note.fork{_, _, _}, rest}: 1n+forks(rest)
    case Con{Ro.Note.ready{_, _}, rest}: forks(rest)
    case Con{Ro.Note.none{_}, rest}: forks(rest)
    case Con{Ro.Note.drop{_}, rest}: forks(rest)

# no offer is a part of another call
def Own(ns: List<&2, Ro.Note>) -> Data:
  match ns:
    case Nil{}: Unit
    case Con{Ro.Note.fork{Some{_}, _, _}, _}: Empty
    case Con{Ro.Note.fork{None{}, _, _}, rest}: Own(rest)
    case Con{Ro.Note.ready{_, _}, rest}: Own(rest)
    case Con{Ro.Note.none{_}, rest}: Own(rest)
    case Con{Ro.Note.drop{_}, rest}: Own(rest)

def rest.nil(k: Nat) -> {rest(k, Nil{}) == Nil{} : List<&2, L.Who>}:
  match k:
    case 0n: {==}
    case 1n+_: {==}

def rest.one(k: Nat, ps: List<&2, L.Who>) -> {rest(k, rest(1n, ps)) == rest(1n+k, ps) : List<&2, L.Who>}:
  match ps:
    case Con{_, _}: {==}
    case Nil{}: rest.nil(k)

def notes.step(+l: L.Link, +m: L.Link, +ns: List<&2, Ro.Note>, +w: L.Who, +ps: List<&2, L.Who>, +e: F.E(l, m), g: G(m, L.Link.notes(ns, w, m), rest(forks(ns), ps))) -> G(l, L.Link.notes(ns, w, m), rest(forks(ns), ps)):
  g.before(l, m, L.Link.notes(ns, w, m), rest(forks(ns), ps), e, g)

# each offer takes one place
def notes(ns: List<&2, Ro.Note>, +w: L.Who, +l: L.Link, +ps: List<&2, L.Who>, +h: Ps(l, ps), own: Own(ns)) -> G(l, L.Link.notes(ns, w, l), rest(forks(ns), ps)):
  match ns:
    case Nil{}: g.same(l, ps, h)
    case Con{Ro.Note.fork{None{}, +t, +at}, +more}:
      +m: L.Link = L.Link.fork(l, w, None{}, t, at)
      +g: G(l, m, rest(1n, ps)) = fork(l, w, t, at, ps, h)
      %rest.one(forks(more), ps) : G(l, L.Link.notes(more, w, m), _)
      g.tr(l, m, L.Link.notes(more, w, m), rest(1n, ps), rest(forks(more), rest(1n, ps)), g, notes(more, w, m, rest(1n, ps), ps.of(l, m, rest(1n, ps), g), own))
    case Con{Ro.Note.fork{Some{_}, _, _}, _}: Empty.absurd(G(l, L.Link.notes(ns, w, l), rest(forks(ns), ps)), own)
    case Con{Ro.Note.ready{+c, +at}, +more}:
      +m: L.Link = L.Link.ended(l, c, L.Answer.value{L.Link.node(l, w, at)})
      +e: F.E(l, m) = F.ended(l, c, L.Answer.value{L.Link.node(l, w, at)})
      notes.step(l, m, more, w, ps, e, notes(more, w, m, ps, ps.after(l, m, ps, e, h), own))
    case Con{Ro.Note.none{+c}, +more}:
      +m: L.Link = L.Link.ended(l, c, L.Answer.local{})
      +e: F.E(l, m) = F.ended(l, c, L.Answer.local{})
      notes.step(l, m, more, w, ps, e, notes(more, w, m, ps, ps.after(l, m, ps, e, h), own))
    case Con{Ro.Note.drop{+t}, +more}:
      +m: L.Link = L.Link.drop(l, L.Link.by_ticket(l, w, t))
      +e: F.E(l, m) = drop(l, L.Link.by_ticket(l, w, t))
      notes.step(l, m, more, w, ps, e, notes(more, w, m, ps, ps.after(l, m, ps, e, h), own))

def last(x: Ro.Last, +w: L.Who, +l: L.Link, +q: Maybe<&2, L.Body>) -> F.E(l, L.Link.last(x, w, l, q)):
  match x:
    case Ro.Last.go{}: F.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}), F.s.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.ask{_}:
      +m: L.Link = L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}))
      F.tr(l, m, L.Link.with_ask(m, q), F.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}), F.s.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})), F.ask(m, q))
    case Ro.Last.wait{Nil{}}: F.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}), F.s.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.wait{Con{+t, +ts}}:
      F.set(l, w, L.Side.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})), F.s.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})))

# LEMMA: a message without places
def told.none(+l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>, +h: Ps(l, Nil{})) -> F.E(l, L.Link.told(l, w, ps, ns, x, q)):
  +a: L.Link = L.Link.parts(ps, w, l)
  +b: L.Link = L.Link.notes(ns, w, a)
  +e: F.E(l, a) = parts(ps, w, l)
  F.tr(l, a, L.Link.told(l, w, ps, ns, x, q), e, F.tr(a, b, L.Link.told(l, w, ps, ns, x, q), notes.none(ns, w, a, ps.after(l, a, Nil{}, e, h)), last(x, w, b, q)))

# LEMMA: a message whose offers take the places zs
def told(+l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>, +zs: List<&2, L.Who>, +h: Ps(l, zs), own: Own(ns)) -> G(l, L.Link.told(l, w, ps, ns, x, q), rest(forks(ns), zs)):
  +a: L.Link = L.Link.parts(ps, w, l)
  +b: L.Link = L.Link.notes(ns, w, a)
  +e: F.E(l, a) = parts(ps, w, l)
  g.before(l, a, L.Link.told(l, w, ps, ns, x, q), rest(forks(ns), zs), e, g.after(a, b, L.Link.told(l, w, ps, ns, x, q), rest(forks(ns), zs), notes(ns, w, a, zs, ps.after(l, a, zs, e, h), own), last(x, w, b, q)))
