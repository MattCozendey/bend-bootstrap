# A program that fits never stops a turn
# ======================================
#
# When no name of the new program comes twice and it has few pieces, each step of the turn has a new name and enough room.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/proofs/home_order.bend as Or
import ../../../shared/proofs/label_sorted.bend as Ls
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cache_homes.bend as Ch
import ./cells_row.bend as R
import ./first_slots.bend as S
import ./fit_order.bend as Fo
import ./fit_sizes.bend as Z
import ./fun_edits.bend as Fe
import ./fun_homes.bend as Fh
import ./fun_runs.bend as Ru
import ./fun_state.bend as Fa
import ./fun_steps.bend as Fu
import ./order.bend as Od
import ./pack_all.bend as Pk
import ./pieces.bend as P
import ./run_count.bend as Rc
import ./store_steps.bend as Sp

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

def has.name(-d: Dn(), -z: Bool, -xs: P.Fs(), -m0: R.Names(), +f: Fs(), +k: S.Name(), h: Fu.Has<d, z, xs, m0, f>, +e: {Fo.Has(k, f) == False{} : Bool}) -> Fu.NoName(d, k):
  match h:
    case Fu.Has{+cs, st, _, _, +ord}:
      Fa.no.name(d, cs, xs, m0, None{}, st, f, ord, k, e)

def has.dist(-d: Dn(), -z: Bool, -xs: P.Fs(), -m0: R.Names(), +f: Fs(), h: Fu.Has<d, z, xs, m0, f>) -> {Fo.Dist(f) == True{} : Bool}:
  match h:
    case Fu.Has{+cs, st, _, _, +ord}:
      Fa.dist.st(d, cs, xs, m0, None{}, st, f, ord)

def new.has(+d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +b: Cd.Body, +ok: Fu.Ok(z, b), +f: Fs(), +n: Nat, +sn: P.Small(n), h: Fu.Has<d, z, xs, m0, f>, no: Fu.NoName(d, Sp.Key(b)), low: Fu.Low(Ru.New(b, d), n)) -> Fu.Has<Ru.New(b, d), z, xs, m0, Con{b, f}>:
  match h:
    case Fu.Has{+cs, st, +thin, +grow, +ord}:
      Fu.new.st(z, b, ok, d, cs, xs, m0, None{}, st, Unit{}, thin, grow, f, ord, n, sn, no, low)

# the pieces so far and those to come
def Room(+c: Nat, +t: Nat, +n: Nat) -> Data:
  Z.Le(Nat.add(c, t), n)

def room.next(+c: Nat, +p: Nat, +t: Nat, +n: Nat, +a: Nat, +h: Room(c, Nat.add(p, t), n), g: Z.Le(a, Nat.add(c, p))) -> Room(a, t, n):
  K.le.trans(Nat.add(a, t), Nat.add(Nat.add(c, p), t), n, Z.le.both(a, Nat.add(c, p), t, t, g, K.le.refl(t)), (%Equal.sym(Nat, Nat.add(Nat.add(c, p), t), Nat.add(c, Nat.add(p, t)), K.add.assoc(c, p, t)) : Z.Le(_, n); h))

def room.now(+c: Nat, +t: Nat, +n: Nat, +h: Room(c, t, n)) -> Z.Le(c, n):
  K.le.trans(c, Nat.add(c, t), n, K.le.add(c, t), h)

def room.head(+c: Nat, +p: Nat, +t: Nat, +n: Nat, +h: Room(c, Nat.add(p, t), n)) -> Room(c, p, n):
  room.now(Nat.add(c, p), t, n, room.next(c, p, t, n, Nat.add(c, p), h, K.le.refl(Nat.add(c, p))))

# New functions
# -------------

def news.ahead(bs: Fs(), +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +f: Fs(), +n: Nat, +sn: P.Small(n), +ok: Fe.Oks(z, bs), +h: Fu.Has<d, z, xs, m0, f>, +dist: {Fo.Dist(Od.Cat(bs, f)) == True{} : Bool}, +room: Room(Rc.Cnt(d), Rc.All(bs), n)) -> Ru.NewsGo(bs, d, n):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      +d1 = Ru.New(b, d)
      +k = Lk.Body.key(b)
      +far = Fh.dist.apart(Con{b, rest}, f, dist)
      +no = has.name(d, z, xs, m0, f, k, h, K.p2.fst({Fo.Has(k, f) == False{} : Bool}, Fh.Apart(rest, f), far))
      +r1 = room.next(Rc.Cnt(d), Fu.Ps(b), Rc.All(rest), n, Rc.Cnt(d1), room, Rc.new.cnt(b, d))
      +low = Rc.low.cnt(d1, n, room.now(Rc.Cnt(d1), Rc.All(rest), n, r1))
      +h1 = new.has(d, z, xs, m0, b, K.p2.fst(Fu.Ok(z, b), Fe.Oks(z, rest), ok), f, n, sn, h, no, low)
      (no, (low, news.ahead(rest, d1, z, xs, m0, Con{b, f}, n, sn, K.p2.snd(Fu.Ok(z, b), Fe.Oks(z, rest), ok), h1,
        (%Fo.dist.order(Con{b, Od.Cat(rest, f)}, Od.Cat(rest, Con{b, f}), Od.move(rest, b, f)) : {_ == True{} : Bool}; dist), r1)))

# One list for another
# --------------------

def next.ahead(c: Bool, +x: Cd.Body, +us: Fs(), +b: Cd.Body, +vs: Fs(), +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +f: Fs(), +n: Nat, +sn: P.Small(n), +ok: Fe.Oks(z, Con{b, vs}), +h: Fu.Has<d, z, xs, m0, Con{x, Od.Cat(us, f)}>,
  +dist: {Fo.Dist(Con{b, Od.Cat(vs, f)}) == True{} : Bool}, +room: Room(Rc.Cnt(d), Rc.All(Con{b, vs}), n), +e: {Nt.Fn.is_eq(Ru.Fn.of(x), Ru.Fn.of(b)) == c : Bool},
  ih: Fu.Has<Ru.Turn(x, b, d), z, xs, m0, Od.Cat(us, Con{b, f})> -> Room(Rc.Cnt(Ru.Turn(x, b, d)), Rc.All(vs), n) -> Ru.ReplaceGo(us, vs, Ru.Turn(x, b, d), n)) -> Ru.NextGo(c, x, us, b, vs, d, n, Ru.ReplaceGo(us, vs, Ru.Turn(x, b, d), n)):
  match c:
    case True{}:
      +d1 = Ru.Turn(x, b, d)
      +r1 = room.next(Rc.Cnt(d), Fu.Ps(b), Rc.All(vs), n, Rc.Cnt(d1), room, Rc.turn.cnt(x, b, d))
      +low = Rc.low.cnt(d1, n, room.now(Rc.Cnt(d1), Rc.All(vs), n, r1))
      (low, ih(Fu.has.order(d1, z, xs, m0, Con{b, Od.Cat(us, f)}, Od.Cat(us, Con{b, f}), Fe.turn.if(Ru.Same(x, b), d, z, xs, m0, x, b, K.p2.fst(Fu.Ok(z, b), Fe.Oks(z, vs), ok), e, Od.Cat(us, f), n, sn, h, {==}, low), Od.move(us, b, f)), r1))
    case False{}:
      +d1 = Rl.Relocation.drop(Con{x, us}, d)
      news.ahead(Con{b, vs}, d1, z, xs, m0, f, n, sn, ok, Fe.drop.st(Con{x, us}, d, z, xs, m0, f, h), dist, (%Equal.sym(Nat, Rc.Cnt(d1), Rc.Cnt(d), Rc.drop.cnt(Con{x, us}, d)) : Room(_, Rc.All(Con{b, vs}), n); room))

def replace.ahead(us: Fs(), ys: Fs(), +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +f: Fs(), +n: Nat, +sn: P.Small(n), +ok: Fe.Oks(z, ys), +h: Fu.Has<d, z, xs, m0, Od.Cat(us, f)>, +dist: {Fo.Dist(Od.Cat(ys, f)) == True{} : Bool}, +room: Room(Rc.Cnt(d), Rc.All(ys), n)) -> Ru.ReplaceGo(us, ys, d, n):
  match us ys:
    case Nil{} +vs:
      news.ahead(vs, d, z, xs, m0, f, n, sn, ok, h, dist, room)
    case Con{_, _} Nil{}:
      Unit{}
    case Con{+x, +ks} Con{+b, +vs}:
      next.ahead(Nt.Fn.is_eq(Ru.Fn.of(x), Ru.Fn.of(b)), x, ks, b, vs, d, z, xs, m0, f, n, sn, ok, h, dist, room, {==},
        a => g => replace.ahead(ks, vs, Ru.Turn(x, b, d), z, xs, m0, Con{b, f}, n, sn, K.p2.snd(Fu.Ok(z, b), Fe.Oks(z, vs), ok), a, (%Fo.dist.order(Con{b, Od.Cat(vs, f)}, Od.Cat(vs, Con{b, f}), Od.move(vs, b, f)) : {_ == True{} : Bool}; dist), g))

# Edits
# -----

# the new objects of the edits are of their homes
def EsHomed(es: Fe.Es()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{+h, _, p}, rest}:
      K.P2(Fh.In(h, Pk.Of(p)), EsHomed(rest))

def get.end(+rest: Fe.Es(), +i: Nt.Home, +p: Maybe<&2, Fs()>, +g: Ch.Reg(), +ig: G.Is(Fs(), g), +e: {Tu.Edited(Fs(), rest, i) == None{} : Maybe<&2, Be.Edit<Fs()>>}) -> {G.Get(Fs(), G.Reg.edits(Fs(), rest, G.Reg.put(Fs(), g, i, p)), i) == p : Maybe<&2, Fs()>}:
  +g1 = G.Reg.put(Fs(), g, i, p)
  %Equal.sym(Maybe<&2, Fs()>, G.Get(Fs(), G.Reg.edits(Fs(), rest, g1), i), G.After(Fs(), rest, i, G.Get(Fs(), g1, i)), G.edits.get(Fs(), rest, g1, i, G.put.is(Fs(), p, g, i, ig))) : {_ == p : Maybe<&2, Fs()>}
  %Equal.sym(Maybe<&2, Fs()>, G.Get(Fs(), g1, i), Ls.At(Fs(), Hm.Home.cmp(i, i), p, G.Get(Fs(), g, i)), G.get.put(Fs(), p, g, i, i, ig)) : {G.After(Fs(), rest, i, _) == p : Maybe<&2, Fs()>}
  Tu.after.here(Fs(), rest, g, i, p, e)

def none.get(+g: Ch.Reg(), +i: Nt.Home, +ig: G.Is(Fs(), g)) -> {G.Get(Fs(), G.Reg.put(Fs(), g, i, None{}), i) == None{} : Maybe<&2, Fs()>}:
  %Equal.sym(Maybe<&2, Fs()>, G.Get(Fs(), G.Reg.put(Fs(), g, i, None{}), i), Ls.At(Fs(), Hm.Home.cmp(i, i), None{}, G.Get(Fs(), g, i)), G.get.put(Fs(), None{}, g, i, i, ig)) : {_ == None{} : Maybe<&2, Fs()>}
  %Equal.sym(Cmp, Hm.Home.cmp(i, i), EQ{}, Or.home.refl(i)) : {Ls.At(Fs(), _, None{}, G.Get(Fs(), g, i)) == None{} : Maybe<&2, Fs()>}
  {==}

# the new object p of the home i clashes with nothing. lst: the homes at the end
def edit.dist(+i: Nt.Home, +o: Maybe<&2, Fs()>, +p: Maybe<&2, Fs()>, +g: Ch.Reg(), +r: Fs(), +lst: Ch.Reg(), +ig: G.Is(Fs(), g), +homed: Fh.Homed(g), +hp: Fh.In(i, Pk.Of(p)), +ep: {G.Get(Fs(), lst, i) == p : Maybe<&2, Fs()>}, +eo: {G.Get(Fs(), g, i) == o : Maybe<&2, Fs()>},
  +now: {Fo.Dist(Od.Cat(Ch.Flat(g), r)) == True{} : Bool}, +last: {Fo.Dist(Od.Cat(Ch.Flat(lst), r)) == True{} : Bool}) -> {Fo.Dist(Od.Cat(Pk.Of(p), Od.Cat(Fe.Less(g, i), r))) == True{} : Bool}:
  +y = Pk.Of(p)
  +l = Fe.Less(g, i)
  +end : {Fo.Dist(Od.Cat(Od.Cat(y, Fe.Less(lst, i)), r)) == True{} : Bool} = (%Fo.dist.order(Od.Cat(Ch.Flat(lst), r), Od.Cat(Od.Cat(y, Fe.Less(lst, i)), r), Od.app.r(Ch.Flat(lst), Od.Cat(y, Fe.Less(lst, i)), r, Fe.less.old(lst, i, p, ep))) : {_ == True{} : Bool}; last)
  +end2 : {Fo.Dist(Od.Cat(y, Od.Cat(Fe.Less(lst, i), r))) == True{} : Bool} = (%K.app.assoc(Cd.Body, y, Fe.Less(lst, i), r) : {Fo.Dist(_) == True{} : Bool}; end)
  +x = Pk.Of(o)
  +was : {Fo.Dist(Od.Cat(Od.Cat(x, l), r)) == True{} : Bool} = (%Fo.dist.order(Od.Cat(Ch.Flat(g), r), Od.Cat(Od.Cat(x, l), r), Od.app.r(Ch.Flat(g), Od.Cat(x, l), r, Fe.less.old(g, i, o, eo))) : {_ == True{} : Bool}; now)
  +was2 : {Fo.Dist(Od.Cat(x, Od.Cat(l, r))) == True{} : Bool} = (%K.app.assoc(Cd.Body, x, l, r) : {Fo.Dist(_) == True{} : Bool}; was)
  +cut = G.Reg.put(Fs(), g, i, None{})
  Fh.dist.cat(y, Od.Cat(l, r), Fh.dist.l(y, Od.Cat(Fe.Less(lst, i), r), end2), Fh.dist.r(x, Od.Cat(l, r), was2),
    Fh.apart.cat(y, l, r, Fh.apart.none(y, i, cut, hp, Fh.cut.homed(g, i, homed), G.put.is(Fs(), None{}, g, i, ig), none.get(g, i, ig)),
      Fh.apart.behind(y, Fe.Less(lst, i), r, Fh.dist.apart(y, Od.Cat(Fe.Less(lst, i), r), end2))))

def edits.ahead(es: Fe.Es(), +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +g: Ch.Reg(), +r: Fs(), +n: Nat, +sn: P.Small(n), -old: Ch.Reg(), +ig: G.Is(Fs(), g), +fair: Tu.Fair(Fs(), es, old), +same: Fe.Same(es, g), +ok: Fe.EditsOk(z, es), +homed: Fh.Homed(g), +eh: EsHomed(es),
  +h: Fu.Has<d, z, xs, m0, Od.Cat(Ch.Flat(g), r)>, +last: {Fo.Dist(Od.Cat(Ch.Flat(G.Reg.edits(Fs(), es, g)), r)) == True{} : Bool}, +room: Room(Rc.Cnt(d), Rc.Added(es), n)) -> Ru.EditsGo(es, d, n):
  match es fair same ok eh:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{Be.Edit{+i, +o, +p}, +rest} Tuple{+df, Tuple{_, Tuple{+e, +more}}} Tuple{+a, +others} Tuple{+k, +oks} Tuple{+hi, +ehs}:
      +g1 = G.Reg.put(Fs(), g, i, p)
      +l = Fe.Less(g, i)
      +x = Pk.Of(o)
      +y = Pk.Of(p)
      +lst = G.Reg.edits(Fs(), rest, g1)
      +d1 = Ru.Swap(o, p, d)
      +h0 = Fu.has.order(d, z, xs, m0, Od.Cat(Ch.Flat(g), r), Od.Cat(x, Od.Cat(l, r)), h, (%K.app.assoc(Cd.Body, x, l, r) : Od.Ord(Od.Cat(Ch.Flat(g), r), _); Od.app.r(Ch.Flat(g), Od.Cat(x, l), r, Fe.less.old(g, i, o, a))))
      +dist = edit.dist(i, o, p, g, r, lst, ig, homed, hi, get.end(rest, i, p, g, ig, e), a, has.dist(d, z, xs, m0, Od.Cat(Ch.Flat(g), r), h), last)
      +r0 : Room(Rc.Cnt(d), Rc.All(y), n) = room.head(Rc.Cnt(d), Rc.All(y), Rc.Added(rest), n, room)
      +now = replace.ahead(x, y, d, z, xs, m0, Od.Cat(l, r), n, sn, k, h0, dist, r0)
      +h1 = Fu.has.order(d1, z, xs, m0, Od.Cat(y, Od.Cat(l, r)), Od.Cat(Ch.Flat(g1), r), Fe.replace.st(x, y, d, z, xs, m0, Od.Cat(l, r), n, sn, k, h0, now),
        (%K.app.assoc(Cd.Body, y, l, r) : Od.Ord(_, Od.Cat(Ch.Flat(g1), r)); Od.app.r(Od.Cat(y, l), Ch.Flat(g1), r, Fe.less.new(g, i, o, p, a))))
      (now, edits.ahead(rest, d1, z, xs, m0, g1, r, n, sn, old, G.put.is(Fs(), p, g, i, ig), more, Fe.same.put(rest, i, p, g, ig, e, others), oks, Fh.put.homed(p, g, i, df, hi, homed), ehs, h1, last,
        room.next(Rc.Cnt(d), Rc.All(y), Rc.Added(rest), n, Rc.Cnt(d1), room, Rc.replace.cnt(x, y, d))))
