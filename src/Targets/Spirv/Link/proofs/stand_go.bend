# What each step of a turn needs
# ==============================
#
# It holds when the turn ends with a store that 32 bits count, and also when the new program fits.

import Base
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../../shared/proofs/label_sorted.bend as Ls
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../../shared/homes.bend as Hm
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cache_homes.bend as Ch
import ./cell_sums.bend as Cs
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_order.bend as Fd
import ./fit_order.bend as Fo
import ./fit_sizes.bend as Z
import ./fun_edits.bend as Fe
import ./fun_homes.bend as Fh
import ./fun_runs.bend as Ru
import ./fun_steps.bend as Fu
import ./made_real.bend as Mr
import ./made_short.bend as Ms
import ./order.bend as Od
import ./pack_all.bend as Pk
import ./pieces.bend as P
import ./run_ahead.bend as Ra
import ./run_count.bend as Rc
import ./stand.bend as St
import ./stand_run.bend as Sr
import ./stand_size.bend as Sz
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

# all that the steps of a turn need
def Go(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +top: Nat, +st0: Fs(), +st1: Fs(), +es: Fe.Es(), +n: Nat) -> Data:
  +d2 = Sr.AfterEdits(es, cs, names, cl, count, st0, st1)
  K.P2(Ru.ReplaceGo(st0, st1, Sr.Start(cs, names, cl, count), n), K.P2(Ru.EditsGo(es, Sr.AfterStart(cs, names, cl, count, st0, st1), n), Sr.BootGo(Nat.is_eq(Sr.TopOf(d2), top), d2, top, n)))

# After a good end
# ----------------

def boot.back(b: Bool, +d: Dn(), +top: Nat, +n: Nat, +h: Ru.Good(Ct.If(~Dn(), b, u => d, u => Rl.Relocation.replace([Rl.Boot.body(Lk.Box{}, top)], [Rl.Boot.body(Lk.Box{}, Sr.TopOf(d))], d)), n)) -> K.P2(Ru.Good(d, n), Sr.BootGo(b, d, top, n)):
  match b:
    case True{}:
      (h, Unit{})
    case False{}:
      +x : Fs() = [Rl.Boot.body(Lk.Box{}, top)]
      +y : Fs() = [Rl.Boot.body(Lk.Box{}, Sr.TopOf(d))]
      (Ru.replace.good(x, y, d, n, h), Ru.replace.go(x, y, d, n, h))

# FACT: a turn that ends well had all that its steps need
def go.back(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +top: Nat, +st0: Fs(), +st1: Fs(), +es: Fe.Es(), +n: Nat, +h: Ru.Good(Sr.Booted(Sr.AfterEdits(es, cs, names, cl, count, st0, st1), top), n)) -> Go(cs, names, cl, count, top, st0, st1, es, n):
  +d1 = Sr.AfterStart(cs, names, cl, count, st0, st1)
  +d2 = Sr.AfterEdits(es, cs, names, cl, count, st0, st1)
  +b = Nat.is_eq(Sr.TopOf(d2), top)
  +two = boot.back(b, d2, top, n, h)
  +h2 = K.p2.fst(Ru.Good(d2, n), Sr.BootGo(b, d2, top, n), two)
  (Ru.replace.go(st0, st1, Sr.Start(cs, names, cl, count), n, Ru.edits.good(es, d1, n, h2)), (Ru.edits.go(es, d1, n, h2), K.p2.snd(Ru.Good(d2, n), Sr.BootGo(b, d2, top, n), two)))

# Few pieces
# ----------

def Twice(a: Nat, +b: Nat) -> Data:
  Z.Le(a, Nat.double(b))

def twice.add(+a: Nat, +b: Nat, +c: Nat, +e: Nat, +h: Twice(a, b), +g: Twice(c, e)) -> Twice(Nat.add(a, c), Nat.add(b, e)):
  %Equal.sym(Nat, Nat.double(Nat.add(b, e)), Nat.add(Nat.double(b), Nat.double(e)), Dou.double.add(b, e)) : Z.Le(Nat.add(a, c), _)
  Z.le.both(a, Nat.double(b), c, Nat.double(e), h, g)

# a thin row has at most two pieces for each word
def thin.count(cs: R.Cells(), +i: Nat, +n: Nat, +row: R.Row(cs, i, n), h: Fu.Thin(True{}, cs)) -> Z.Le(n, Nat.add(Nat.double(Cs.Total(cs)), i)):
  match cs h:
    case Nil{} _:
      %row : Z.Le(_, i)
      K.le.refl(i)
    case Con{Rl.Cell{+j, +w, +p, +o}, +rest} Tuple{+a, more}:
      +t = Cs.Total(rest)
      +ih = thin.count(rest, Nat.add(p, i), n, R.row.rest(Rl.Cell{j, w, p, o}, rest, i, n, row), more)
      %Equal.sym(Nat, Nat.double(Nat.add(w, t)), Nat.add(Nat.double(w), Nat.double(t)), Dou.double.add(w, t)) : Z.Le(n, Nat.add(_, i))
      %Equal.sym(Nat, Nat.add(Nat.add(Nat.double(w), Nat.double(t)), i), Nat.add(Nat.double(w), Nat.add(Nat.double(t), i)), K.add.assoc(Nat.double(w), Nat.double(t), i)) : Z.Le(n, _)
      K.le.trans(n, Nat.add(Nat.double(t), Nat.add(p, i)), Nat.add(Nat.double(w), Nat.add(Nat.double(t), i)), ih,
        (%Equal.sym(Nat, Nat.add(Nat.double(t), Nat.add(p, i)), Nat.add(p, Nat.add(Nat.double(t), i)), K.add.swap(p, Nat.double(t), i)) : Z.Le(_, Nat.add(Nat.double(w), Nat.add(Nat.double(t), i)));
          Z.le.both(p, Nat.double(w), Nat.add(Nat.double(t), i), Nat.add(Nat.double(t), i), a, K.le.refl(Nat.add(Nat.double(t), i)))))

def short.all(bs: Fs(), h: Ms.Short(bs)) -> Twice(Rc.All(bs), Z.Lens(bs)):
  match bs h:
    case Nil{} _:
      {==}
    case Con{+b, +rest} Tuple{+a, more}:
      twice.add(Fu.Ps(b), Z.Body.len(b), Rc.All(rest), Z.Lens(rest), a, short.all(rest, more))

def all.order(-xs: Fs(), -ys: Fs(), h: Od.Ord(xs, ys)) -> {Rc.All(xs) == Rc.All(ys) : Nat}:
  Fo.total.order(~Rc.Pc, Nil{}, xs, ys, h)

def all.cat(xs: Fs(), +ys: Fs()) -> {Rc.All(Od.Cat(xs, ys)) == Nat.add(Rc.All(xs), Rc.All(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +p = Fu.Ps(x)
      %Equal.sym(Nat, Nat.add(Nat.add(p, Rc.All(rest)), Rc.All(ys)), Nat.add(p, Nat.add(Rc.All(rest), Rc.All(ys))), K.add.assoc(p, Rc.All(rest), Rc.All(ys))) : {Nat.add(p, Rc.All(Od.Cat(rest, ys))) == _ : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(p, n), Rc.All(Od.Cat(rest, ys)), Nat.add(Rc.All(rest), Rc.All(ys)), all.cat(rest, ys))

# each edit of es gives the object that lst has for its home
def Ends(es: Fe.Es(), +lst: Ch.Reg()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{h, _, p}, rest}:
      K.P2({G.Get(Fs(), lst, h) == p : Maybe<&2, Fs()>}, Ends(rest, lst))

def one.other(+i: Nt.Home, +h: Nt.Home, +o: Maybe<&2, Fs()>, +q: Maybe<&2, Fs()>, +rest: Fe.Es(), +e: {Tu.Edited(Fs(), Con{Be.Edit{i, o, q}, rest}, h) == None{} : Maybe<&2, Be.Edit<Fs()>>}) -> {Cmp.is_eq(Hm.Home.cmp(i, h)) == False{} : Bool}:
  +c = Hm.Home.cmp(h, i)
  +ne = Tu.none.l(Fs(), Cmp.is_eq(c), Be.Edit{i, o, q}, Tu.Edited(Fs(), rest, h), e)
  %Equal.sym(Cmp, Hm.Home.cmp(i, h), Ord.flip(c), G.flip.is(h, i, c, {==})) : {Cmp.is_eq(_) == False{} : Bool}
  Fd.flip.no(c, ne)

def one.keep(+i: Nt.Home, +h: Nt.Home, +g: Ch.Reg(), +q: Maybe<&2, Fs()>, +ig: G.Is(Fs(), g), +ni: {Cmp.is_eq(Hm.Home.cmp(i, h)) == False{} : Bool}, a: {G.Get(Fs(), g, i) == q : Maybe<&2, Fs()>}) -> {G.Get(Fs(), G.Reg.put(Fs(), g, h, None{}), i) == q : Maybe<&2, Fs()>}:
  K.trans3(Maybe<&2, Fs()>, G.Get(Fs(), G.Reg.put(Fs(), g, h, None{}), i), Ls.At(Fs(), Hm.Home.cmp(i, h), None{}, G.Get(Fs(), g, i)), G.Get(Fs(), g, i), q,
    G.get.put(Fs(), None{}, g, h, i, ig), G.at.no(Fs(), Hm.Home.cmp(i, h), None{}, G.Get(Fs(), g, i), ni), a)

def ends.put(es: Fe.Es(), +h: Nt.Home, +g: Ch.Reg(), +ig: G.Is(Fs(), g), +e: {Tu.Edited(Fs(), es, h) == None{} : Maybe<&2, Be.Edit<Fs()>>}, n: Ends(es, g)) -> Ends(es, G.Reg.put(Fs(), g, h, None{})):
  match es n:
    case Nil{} _:
      Unit{}
    case Con{Be.Edit{+i, +o, +q}, +rest} Tuple{a, more}:
      (one.keep(i, h, g, q, ig, one.other(i, h, o, q, rest, e), a), ends.put(rest, h, g, ig, Tu.none.r(Fs(), Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, q}, Tu.Edited(Fs(), rest, h), e), more))

# FACT: fair edits give what is there at the end
def ends.all(es: Fe.Es(), +g: Ch.Reg(), -old: Ch.Reg(), +ig: G.Is(Fs(), g), f: Tu.Fair(Fs(), es, old)) -> Ends(es, G.Reg.edits(Fs(), es, g)):
  match es f:
    case Nil{} _:
      Unit{}
    case Con{Be.Edit{+i, +o, +p}, +rest} Tuple{_, Tuple{_, Tuple{+e, more}}}:
      (Ra.get.end(rest, i, p, g, ig, e), ends.all(rest, G.Reg.put(Fs(), g, i, p), old, G.put.is(Fs(), p, g, i, ig), more))

# FACT: the edits add no more pieces than the homes have at the end
def added.le(es: Fe.Es(), +lst: Ch.Reg(), -old: Ch.Reg(), +il: G.Is(Fs(), lst), f: Tu.Fair(Fs(), es, old), h: Ends(es, lst)) -> Z.Le(Rc.Added(es), Rc.All(Ch.Flat(lst))):
  match es f h:
    case Nil{} _ _:
      K.le.of_zero(Rc.All(Ch.Flat(lst)))
    case Con{Be.Edit{+i, +o, +p}, +rest} Tuple{_, Tuple{_, Tuple{+e, more}}} Tuple{+a, others}:
      +l = Fe.Less(lst, i)
      %Equal.sym(Nat, Rc.All(Ch.Flat(lst)), Nat.add(Rc.All(Pk.Of(p)), Rc.All(l)), Equal.trans(Nat, Rc.All(Ch.Flat(lst)), Rc.All(Od.Cat(Pk.Of(p), l)), Nat.add(Rc.All(Pk.Of(p)), Rc.All(l)),
        all.order(Ch.Flat(lst), Od.Cat(Pk.Of(p), l), Fe.less.old(lst, i, p, a)), all.cat(Pk.Of(p), l))) : Z.Le(Nat.add(Rc.All(Pk.Of(p)), Rc.Added(rest)), _)
      K.le.mono(Rc.All(Pk.Of(p)), Rc.Added(rest), Rc.All(l), added.le(rest, G.Reg.put(Fs(), lst, i, None{}), old, G.put.is(Fs(), None{}, lst, i, il), more, ends.put(rest, i, lst, il, e, others)))

# When the new program fits
# -------------------------

# all pieces that come in the turn
def Sum(+a: Nat, +b: Nat, +c: Nat) -> Nat:
  Nat.add(a, Nat.add(b, c))

def Coming(+g: Ch.Reg(), +rt: Fs(), +st1: Fs(), +es: Fe.Es()) -> Nat:
  Sum(Rc.All(st1), Rc.Added(es), Fu.Ps(Fl.Boot(Sr.Prog(G.Reg.edits(Fs(), es, g), rt, st1))))

def EsReal(es: Fe.Es()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{_, _, +p}, rest}:
      K.P2(Mr.Real(Pk.Of(p)), EsReal(rest))

def real.oks(es: Fe.Es(), h: EsReal(es)) -> Fe.EditsOk(False{}, es):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{Be.Edit{_, _, +p}, +rest} Tuple{a, more}:
      (Sz.oks.free(Pk.Of(p), a), real.oks(rest, more))

def boot.ok(+bs: Fs()) -> Fu.Ok(False{}, Fl.Boot(bs)):
  (Ff.out.sized(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(Fl.Top(bs))), Lk.Fn.boot(), 0n), Unit{})

def boot.ahead(b: Bool, +d: Dn(), +xs: P.Fs(), +m0: R.Names(), +top: Nat, +bs: Fs(), +n: Nat, +sn: P.Small(n), +et: {Sr.TopOf(d) == Lk.Bodies.top(bs, 8n) : Nat}, +h: Fu.Has<d, False{}, xs, m0, Sr.With(Rl.Boot.body(Lk.Box{}, top), bs)>, +dist: {Fo.Dist(Ff.Whole(bs)) == True{} : Bool}, +room: Ra.Room(Rc.Cnt(d), Fu.Ps(Fl.Boot(bs)), n)) -> Sr.BootGo(b, d, top, n):
  match b:
    case True{}:
      Unit{}
    case False{}:
      %Equal.sym(Nat, Sr.TopOf(d), Lk.Bodies.top(bs, 8n), et) : Ru.ReplaceGo([Rl.Boot.body(Lk.Box{}, top)], [Rl.Boot.body(Lk.Box{}, _)], d, n)
      Ra.replace.ahead([Rl.Boot.body(Lk.Box{}, top)], [Fl.Boot(bs)], d, False{}, xs, m0, Fl.Tail(bs), n, sn, (boot.ok(bs), Unit{}), h, dist,
        (%Equal.sym(Nat, Nat.add(Fu.Ps(Fl.Boot(bs)), 0n), Fu.Ps(Fl.Boot(bs)), K.add.zero(Fu.Ps(Fl.Boot(bs)))) : Ra.Room(Rc.Cnt(d), _, n); room))

def boots.key(+bs: Fs(), +top: Nat) -> {Lk.Body.key(Fl.Boot(bs)) == Lk.Body.key(Rl.Boot.body(Lk.Box{}, top)) : List<&2, Word(8n)>}:
  +k = Lk.Fn.key(Lk.Fn.boot())
  Equal.trans(List<&2, Word(8n)>, Lk.Body.key(Fl.Boot(bs)), k, Lk.Body.key(Rl.Boot.body(Lk.Box{}, top)), St.boot.key(bs), Equal.sym(List<&2, Word(8n)>, Lk.Body.key(Rl.Boot.body(Lk.Box{}, top)), k, St.out.key(Sr.BootOut(top), Lk.Fn.boot(), 0n)))

# another boot has the same name
def boots.apart(xs: Fs(), +a: Cd.Body, +b: Cd.Body, +f: Fs(), +k: {Lk.Body.key(a) == Lk.Body.key(b) : List<&2, Word(8n)>}, h: Fh.Apart(xs, Con{a, f})) -> Fh.Apart(xs, Con{b, f}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{e, more}:
      ((%k : {Bool.or(Sd.Name.is_eq(_, Lk.Body.key(x)), Fo.Has(Lk.Body.key(x), f)) == False{} : Bool}; e), boots.apart(rest, a, b, f, k, more))

def boots.dist(+a: Cd.Body, +b: Cd.Body, +f: Fs(), +k: {Lk.Body.key(a) == Lk.Body.key(b) : List<&2, Word(8n)>}, h: {Fo.Dist(Con{a, f}) == True{} : Bool}) -> {Fo.Dist(Con{b, f}) == True{} : Bool}:
  %k : {(Bool.not(Fo.Has(_, f)) && Fo.Dist(f)) == True{} : Bool}
  h

def start.dist(+g: Ch.Reg(), +rt: Fs(), +st0: Fs(), +st1: Fs(), +top: Nat, +bs1: Fs(), +lst: Ch.Reg(), +eb: {bs1 == Sr.Prog(lst, rt, st1) : Fs()}, +homed: Fh.Homed(g), +hs: Fh.In(Nt.Home.rt{}, st1), +now: {Fo.Dist(Sr.With(Rl.Boot.body(Lk.Box{}, top), Sr.Prog(g, rt, st0))) == True{} : Bool}, +dist: {Fo.Dist(Ff.Whole(bs1)) == True{} : Bool}) ->
  {Fo.Dist(Od.Cat(st1, Sr.With(Rl.Boot.body(Lk.Box{}, top), Od.Cat(Ch.Flat(g), rt)))) == True{} : Bool}:
  +b0 = Rl.Boot.body(Lk.Box{}, top)
  +b1 = Fl.Boot(bs1)
  +f = Ch.Flat(g)
  +was : {Fo.Dist(Od.Cat(st0, Sr.With(b0, Od.Cat(f, rt)))) == True{} : Bool} = (%Fo.dist.order(Sr.With(b0, Sr.Prog(g, rt, st0)), Od.Cat(st0, Sr.With(b0, Od.Cat(f, rt))), Sr.start.front(b0, g, rt, st0)) : {_ == True{} : Bool}; now)
  +end : {Fo.Dist(Od.Cat(st1, Sr.With(b1, Od.Cat(Ch.Flat(lst), rt)))) == True{} : Bool} = (%Fo.dist.order(Sr.With(b1, Sr.Prog(lst, rt, st1)), Od.Cat(st1, Sr.With(b1, Od.Cat(Ch.Flat(lst), rt))), Sr.start.front(b1, lst, rt, st1)) : {_ == True{} : Bool};
    (%eb : {Fo.Dist(Sr.With(b1, _)) == True{} : Bool}; dist))
  Fh.dist.cat(st1, Sr.With(b0, Od.Cat(f, rt)), Fh.dist.l(st1, Sr.With(b1, Od.Cat(Ch.Flat(lst), rt)), end), Fh.dist.r(st0, Sr.With(b0, Od.Cat(f, rt)), was),
    Fh.apart.order(st1, Od.Cat(f, Sr.With(b0, rt)), Sr.With(b0, Od.Cat(f, rt)), Fh.apart.cat(st1, f, Sr.With(b0, rt), Fh.apart.rt(st1, g, hs, homed), boots.apart(st1, b1, b0, Fl.Tail(rt), boots.key(bs1, top),
        Fh.apart.behind(st1, Ch.Flat(lst), Sr.With(b1, rt), Fh.apart.order(st1, Sr.With(b1, Od.Cat(Ch.Flat(lst), rt)), Od.Cat(Ch.Flat(lst), Sr.With(b1, rt)), Fh.dist.apart(st1, Sr.With(b1, Od.Cat(Ch.Flat(lst), rt)), end), Sr.with.past(b1, Ch.Flat(lst), rt))))),
      Od.sym(Sr.With(b0, Od.Cat(f, rt)), Od.Cat(f, Sr.With(b0, rt)), Sr.with.past(b0, f, rt))))

# FACT: when the names of the new program differ, and there is room for all pieces that come, no step stops
def go.ahead(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +reals: L.Reals(cs), +top: Nat, +g: Ch.Reg(), +rt: Fs(), +st0: Fs(), +st1: Fs(), +es: Fe.Es(),
  +ord: Od.Ord(Sa.Funs(cs), Sr.With(Rl.Boot.body(Lk.Box{}, top), Sr.Prog(g, rt, st0))), +ig: G.Is(Fs(), g), +fair: Tu.Fair(Fs(), es, g),
  +homed: Fh.Homed(g), +eh: Ra.EsHomed(es), +hs: Fh.In(Nt.Home.rt{}, st1), +oe: Fe.EditsOk(False{}, es), +os: Fe.Oks(False{}, st1), +n: Nat, +sn: P.Small(n), +dist: {Fo.Dist(Ff.Whole(Sr.Prog(G.Reg.edits(Fs(), es, g), rt, st1))) == True{} : Bool}, +room: Ra.Room(count, Coming(g, rt, st1, es), n)) ->
  Go(cs, names, cl, count, top, st0, st1, es, n):
  +b = Rl.Boot.body(Lk.Box{}, top)
  +xs = R.Frags(cs)
  +m0 = Sa.Names.of(cs)
  +d0 = Sr.Start(cs, names, cl, count)
  +d1 = Sr.AfterStart(cs, names, cl, count, st0, st1)
  +d2 = Sr.AfterEdits(es, cs, names, cl, count, st0, st1)
  +new = G.Reg.edits(Fs(), es, g)
  +bs = Sr.Prog(new, rt, st1)
  +mid = Od.Cat(Ch.Flat(g), rt)
  +bp = Fu.Ps(Fl.Boot(bs))
  +tail = Od.Cat(rt, st1)
  +hz = Sr.start.has(False{}, cs, names, cl, count, small, row, tr, reals, Unit{}, Sr.With(b, Sr.Prog(g, rt, st0)), ord)
  +h0 = Fu.has.order(d0, False{}, xs, m0, Sr.With(b, Sr.Prog(g, rt, st0)), Od.Cat(st0, Sr.With(b, mid)), hz, Sr.start.front(b, g, rt, st0))
  +now = Ra.has.dist(d0, False{}, xs, m0, Sr.With(b, Sr.Prog(g, rt, st0)), hz)
  +g1 = Ra.replace.ahead(st0, st1, d0, False{}, xs, m0, Sr.With(b, mid), n, sn, os, h0, start.dist(g, rt, st0, st1, top, bs, new, {==}, homed, hs, now, dist), Ra.room.head(count, Rc.All(st1), Nat.add(Rc.Added(es), bp), n, room))
  +r1 = Ra.room.next(count, Rc.All(st1), Nat.add(Rc.Added(es), bp), n, Rc.Cnt(d1), room, Rc.replace.cnt(st0, st1, d0))
  +h1 = Fu.has.order(d1, False{}, xs, m0, Od.Cat(st1, Sr.With(b, mid)), Od.Cat(Ch.Flat(g), Sr.With(b, tail)), Fe.replace.st(st0, st1, d0, False{}, xs, m0, Sr.With(b, mid), n, sn, os, h0, g1),
    Od.then(Od.Cat(st1, Sr.With(b, mid)), Sr.With(b, Sr.Prog(g, rt, st1)), Od.Cat(Ch.Flat(g), Sr.With(b, tail)), Od.sym(Sr.With(b, Sr.Prog(g, rt, st1)), Od.Cat(st1, Sr.With(b, mid)), Sr.start.front(b, g, rt, st1)), Sr.homes.front(b, g, rt, st1)))
  +last : {Fo.Dist(Od.Cat(Ch.Flat(new), Sr.With(b, tail))) == True{} : Bool} = (%Fo.dist.order(Sr.With(b, bs), Od.Cat(Ch.Flat(new), Sr.With(b, tail)), Sr.homes.front(b, new, rt, st1)) : {_ == True{} : Bool};
    boots.dist(Fl.Boot(bs), b, Fl.Tail(bs), boots.key(bs, top), dist))
  +g2 = Ra.edits.ahead(es, d1, False{}, xs, m0, g, Sr.With(b, tail), n, sn, g, ig, fair, Fe.same.fair(es, g, fair), oe, homed, eh, h1, last, Ra.room.head(Rc.Cnt(d1), Rc.Added(es), bp, n, r1))
  +h2 = Fu.has.order(d2, False{}, xs, m0, Od.Cat(Ch.Flat(new), Sr.With(b, tail)), Sr.With(b, bs), Fe.edits.st(es, d1, False{}, xs, m0, g, Sr.With(b, tail), n, sn, g, ig, fair, Fe.same.fair(es, g, fair), oe, h1, g2),
    Od.sym(Sr.With(b, bs), Od.Cat(Ch.Flat(new), Sr.With(b, tail)), Sr.homes.front(b, new, rt, st1)))
  +et = Equal.trans(Nat, Sr.TopOf(d2), Lk.Bodies.top(Sr.With(b, bs), 8n), Lk.Bodies.top(bs, 8n), Sr.top.at(d2, False{}, xs, m0, Sr.With(b, bs), h2), Sr.whole.top(top, bs))
  (g1, (g2, boot.ahead(Nat.is_eq(Sr.TopOf(d2), top), d2, xs, m0, top, bs, n, sn, et, h2, dist, Ra.room.next(Rc.Cnt(d1), Rc.Added(es), bp, n, Rc.Cnt(d2), r1, Rc.edits.cnt(es, d1)))))
