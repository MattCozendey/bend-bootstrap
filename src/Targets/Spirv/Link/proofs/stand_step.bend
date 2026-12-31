# A turn after others
# ===================
#
# The step fits exactly when the fresh program does, and then the linker has the program of its functions.

import Base
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cache_homes.bend as Ch
import ./cell_sums.bend as Cs
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./delta_count.bend as Dc
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./fit_order.bend as Fo
import ./fit_sizes.bend as Z
import ./fun_edits.bend as Fe
import ./fun_homes.bend as Fh
import ./fun_runs.bend as Ru
import ./fun_steps.bend as Fu
import ./order.bend as Od
import ./pieces.bend as P
import ./run_ahead.bend as Ra
import ./run_count.bend as Rc
import ./stand.bend as St
import ./stand_fine.bend as Sn
import ./stand_fit.bend as Sf
import ./stand_go.bend as Sg
import ./stand_plain.bend as Sl
import ./stand_run.bend as Sr
import ./stand_size.bend as Sz
import ./store_ops.bend as So
import ./store_steps.bend as Sp
import ./trace.bend as Tc
import ../../Code/impl.bend as Cd

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

# what holds of the edits es of a turn with the start st, on the homes g with the runtime rt
type Given<-es: Fe.Es(), -g: Ch.Reg(), -rt: Fs(), -st: Fs()> is Data:
  Given{ig: G.Is(Fs(), g), fair: Tu.Fair(Fs(), es, g), homed: Fh.Homed(g), eh: Ra.EsHomed(es), hs: Fh.In(Nt.Home.rt{}, st), ef: Sn.EsFine(es), gf: Sn.Fine(Ch.Flat(g)), rf: Sn.Fine(Od.Cat(rt, st))}

def New(+es: Fe.Es(), +g: Ch.Reg(), +rt: Fs(), +st: Fs()) -> Fs():
  Sr.Prog(G.Reg.edits(Fs(), es, g), rt, st)

def ready.fine(+es: Fe.Es(), +g: Ch.Reg(), +rt: Fs(), +st: Fs(), r: Given<es, g, rt, st>) -> Sn.Fine(New(es, g, rt, st)):
  match r:
    case Given{_, _, _, _, _, ef, gf, rf}:
      +lst = G.Reg.edits(Fs(), es, g)
      Sn.fine.cat(Ch.Flat(lst), Od.Cat(rt, st), Sn.edits.fine(es, g, ef, gf), rf)

# Room
# ----

# the parts that come are parts of the program
def parts.le(+s: Nat, +a: Nat, +b: Nat, +t: Nat, +f: Nat, +r: Nat, +h: Z.Le(a, f)) -> Z.Le(Nat.add(s, Nat.add(a, b)), Nat.add(b, Nat.add(t, Nat.add(f, Nat.add(r, s))))):
  +rs = Nat.add(r, s)
  +one : {Nat.add(s, Nat.add(a, b)) == Nat.add(b, Nat.add(a, s)) : Nat} = K.trans3(Nat, Nat.add(s, Nat.add(a, b)), Nat.add(a, Nat.add(s, b)), Nat.add(a, Nat.add(b, s)), Nat.add(b, Nat.add(a, s)), K.add.swap(a, s, b),
    Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(s, b), Nat.add(b, s), K.add.comm(s, b)), K.add.swap(b, a, s))
  %Equal.sym(Nat, Nat.add(s, Nat.add(a, b)), Nat.add(b, Nat.add(a, s)), one) : Z.Le(_, Nat.add(b, Nat.add(t, Nat.add(f, rs))))
  K.le.mono(b, Nat.add(a, s), Nat.add(t, Nat.add(f, rs)), K.le.trans(Nat.add(a, s), Nat.add(f, rs), Nat.add(t, Nat.add(f, rs)), Z.le.both(a, f, s, rs, h, K.le.right(r, s)), K.le.right(t, Nat.add(f, rs))))

def whole.is(+bs: Fs()) -> {Con{Fl.Boot(bs), Con{M.Turn(), bs}} == Ff.Whole(bs) : Fs()}:
  {==}

# for any bodies, so that a checker does not count the pieces of boot and turn
def all.three(+b: Cd.Body, +t: Cd.Body, +bs: Fs()) -> {Rc.All(Con{b, Con{t, bs}}) == Nat.add(Fu.Ps(b), Nat.add(Fu.Ps(t), Rc.All(bs))) : Nat}:
  {==}

def prog.open(+es: Fe.Es(), +g: Ch.Reg(), +rt: Fs(), +st: Fs()) -> {Od.Cat(Ch.Flat(G.Reg.edits(Fs(), es, g)), Od.Cat(rt, st)) == New(es, g, rt, st) : Fs()}:
  {==}

def coming.le(+es: Fe.Es(), +g: Ch.Reg(), +rt: Fs(), +st: Fs(), +ig: G.Is(Fs(), g), +fair: Tu.Fair(Fs(), es, g)) -> Z.Le(Sg.Coming(g, rt, st, es), Rc.All(Ff.Whole(New(es, g, rt, st)))):
  +lst = G.Reg.edits(Fs(), es, g)
  +bs = New(es, g, rt, st)
  +b = Fu.Ps(Fl.Boot(bs))
  +t = Fu.Ps(M.Turn())
  +f = Rc.All(Ch.Flat(lst))
  %whole.is(bs) : Z.Le(Sg.Coming(g, rt, st, es), Rc.All(_))
  %Equal.sym(Nat, Rc.All(Con{Fl.Boot(bs), Con{M.Turn(), bs}}), Nat.add(b, Nat.add(t, Rc.All(bs))), all.three(Fl.Boot(bs), M.Turn(), bs)) : Z.Le(Sg.Coming(g, rt, st, es), _)
  %prog.open(es, g, rt, st) : Z.Le(Sg.Coming(g, rt, st, es), Nat.add(b, Nat.add(t, Rc.All(_))))
  %Equal.sym(Nat, Rc.All(Od.Cat(Ch.Flat(lst), Od.Cat(rt, st))), Nat.add(f, Rc.All(Od.Cat(rt, st))), Sg.all.cat(Ch.Flat(lst), Od.Cat(rt, st))) : Z.Le(Sg.Coming(g, rt, st, es), Nat.add(b, Nat.add(t, _)))
  %Equal.sym(Nat, Rc.All(Od.Cat(rt, st)), Nat.add(Rc.All(rt), Rc.All(st)), Sg.all.cat(rt, st)) : Z.Le(Sg.Coming(g, rt, st, es), Nat.add(b, Nat.add(t, Nat.add(f, _))))
  parts.le(Rc.All(st), Rc.Added(es), b, t, f, Rc.All(rt), Sg.added.le(es, lst, g, G.edits.is(Fs(), es, g, ig), fair, Sg.ends.all(es, g, g, ig, fair)))

def double.twice(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {Nat.double(1n+p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, x => 1n+1n+x, Nat.double(p), Nat.add(p, p), double.twice(p))

# for any limit l, so that a checker does not count to the real one
def four.fits(+l: Nat, h: {N.fits(30n, l) == True{} : Bool}) -> {N.fits(Nu.n32(), Z.Four(l)) == True{} : Bool}:
  Dou.fits.times2(2n, 30n, l, h)

def small.at(+l: Nat, +n: Nat, +h: Z.Le(n, Z.Four(l)), f: {N.fits(30n, l) == True{} : Bool}) -> P.Small(n):
  N.fits.le(Nu.n32(), n, Z.Four(l), h, four.fits(l, f))

def four.small(+n: Nat, +h: Z.Le(n, Z.Four(Sz.Lim()))) -> P.Small(n):
  small.at(U32.to_nat(Ff.Lim()), n, h, Z.low.fits(Ff.Lim(), Z.High(Ff.Lim()), {==}))

def under.two(+a: Nat, +b: Nat, +h: Sg.Twice(a, b), +le: Z.Le(Nat.add(5n, b), Sz.Lim())) -> Sg.Twice(a, Sz.Lim()):
  K.le.trans(a, Nat.double(b), Nat.double(Sz.Lim()), h, K.double.le(b, Sz.Lim(), K.le.trans(b, Nat.add(5n, b), Sz.Lim(), K.le.right(5n, b), le)))

# FACT: 32 bits count the pieces of the row and those of a program that fits
def sum.small(+cs: R.Cells(), +count: Nat, +row: R.Row(cs, 0n, count), +thin: Fu.Thin(True{}, cs), +room: Z.Le(Nat.add(5n, Cs.Total(cs)), Sz.Lim()), +bs: Fs(), +fine: Sn.Fine(bs), +few: {Ff.Few(Ff.Whole(bs), Ff.Lim()) == True{} : Bool}) -> P.Small(Nat.add(count, Rc.All(Ff.Whole(bs)))):
  +all = Ff.Whole(bs)
  +c2 : Sg.Twice(count, Cs.Total(cs)) = (%K.add.zero(Nat.double(Cs.Total(cs))) : Z.Le(count, _); Sg.thin.count(cs, 0n, count, row, thin))
  +a = under.two(count, Cs.Total(cs), c2, room)
  +b = under.two(Rc.All(all), Z.Lens(all), Sg.short.all(all, Sn.fine.short(all, Sn.whole.fine(bs, fine))), few)
  four.small(Nat.add(count, Rc.All(all)), (%Equal.sym(Nat, Nat.double(Nat.double(Sz.Lim())), Nat.add(Nat.double(Sz.Lim()), Nat.double(Sz.Lim())), double.twice(Nat.double(Sz.Lim()))) : Z.Le(Nat.add(count, Rc.All(all)), _);
    Z.le.both(count, Nat.double(Sz.Lim()), Rc.All(all), Nat.double(Sz.Lim()), a, b)))

# The run of the turn
# -------------------

def End(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +top: Nat, +st0: Fs(), +st1: Fs(), +es: Fe.Es()) -> Dn():
  Sr.Booted(Sr.AfterEdits(es, cs, names, cl, count, st0, st1), top)

def thin.any(z: Bool, cs: R.Cells(), h: Fu.Thin(True{}, cs)) -> Fu.Thin(z, cs):
  match z:
    case True{}:
      h
    case False{}:
      Unit{}

def go.split(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +top: Nat, +st0: Fs(), +st1: Fs(), +es: Fe.Es(), +n: Nat, -G: Data, h: Sg.Go(cs, names, cl, count, top, st0, st1, es, n),
  f: Ru.ReplaceGo(st0, st1, Sr.Start(cs, names, cl, count), n) -> Ru.EditsGo(es, Sr.AfterStart(cs, names, cl, count, st0, st1), n) ->
    Sr.BootGo(Nat.is_eq(Sr.TopOf(Sr.AfterEdits(es, cs, names, cl, count, st0, st1)), top), Sr.AfterEdits(es, cs, names, cl, count, st0, st1), top, n) -> G) -> G:
  match h:
    case Tuple{a, Tuple{b, c}}:
      f(a)(b)(c)

# with all that the steps need, the store has the functions of the new program
def run.has(+z: Bool, +cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +reals: L.Reals(cs), +thin: Fu.Thin(True{}, cs), +top: Nat, +g: Ch.Reg(), +rt: Fs(), +st0: Fs(), +st1: Fs(), +es: Fe.Es(),
  +ord: Od.Ord(Sa.Funs(cs), Sr.With(Rl.Boot.body(Lk.Box{}, top), Sr.Prog(g, rt, st0))), +room: Z.Le(Nat.add(5n, Cs.Total(cs)), Sz.Lim()), r: Given<es, g, rt, st1>, +n: Nat, +sn: P.Small(n), +ok: Fe.Oks(z, Ff.Whole(New(es, g, rt, st1))), +go: Sg.Go(cs, names, cl, count, top, st0, st1, es, n)) ->
  Fu.Has<End(cs, names, cl, count, top, st0, st1, es), z, R.Frags(cs), Sa.Names.of(cs), Ff.Whole(New(es, g, rt, st1))>:
  match r:
    case Given{+ig, +fair, _, _, _, _, _, _}:
      +lst = G.Reg.edits(Fs(), es, g)
      go.split(cs, names, cl, count, top, st0, st1, es, n, Fu.Has<End(cs, names, cl, count, top, st0, st1, es), z, R.Frags(cs), Sa.Names.of(cs), Ff.Whole(New(es, g, rt, st1))>, go,
        a => b => c => Sr.turn.has(z, cs, names, cl, count, small, row, tr, reals, thin.any(z, cs, thin), top, g, rt, st0, st1, es, ord, n, sn, ig, fair,
          Sn.oks.edits(z, es, lst, Sg.ends.all(es, g, g, ig, fair), Sn.oks.homes(z, lst, rt, st1, ok)), Sn.oks.start(z, lst, rt, st1, ok), Sn.oks.boot(z, New(es, g, rt, st1), ok), a, b, c))

def asks.few(+bs: Fs(), +most: U32, +e: {Ff.Asks(bs, most) == True{} : Bool}) -> {Ff.Few(Ff.Whole(bs), Ff.Lim()) == True{} : Bool}:
  +lab = Ff.LabelsFit(Ff.Whole(bs))
  +few = Ff.Few(Ff.Whole(bs), Ff.Lim())
  K.and.r(lab, few, K.and.r(Ff.Free(bs), lab && few, K.and.r(Ff.Top.fits(bs, most), Ff.Free(bs) && (lab && few), e)))

def asks.free(+bs: Fs(), +most: U32, +e: {Ff.Asks(bs, most) == True{} : Bool}) -> {Fo.Dist(Ff.Whole(bs)) == True{} : Bool}:
  +lab = Ff.LabelsFit(Ff.Whole(bs))
  +few = Ff.Few(Ff.Whole(bs), Ff.Lim())
  %Sf.free.dist(bs) : {_ == True{} : Bool}
  K.and.l(Ff.Free(bs), lab && few, K.and.r(Ff.Top.fits(bs, most), Ff.Free(bs) && (lab && few), e))

def ahead(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +reals: L.Reals(cs), +thin: Fu.Thin(True{}, cs), +top: Nat, +g: Ch.Reg(), +rt: Fs(), +st0: Fs(), +st1: Fs(), +es: Fe.Es(),
  +ord: Od.Ord(Sa.Funs(cs), Sr.With(Rl.Boot.body(Lk.Box{}, top), Sr.Prog(g, rt, st0))), +room: Z.Le(Nat.add(5n, Cs.Total(cs)), Sz.Lim()), r: Given<es, g, rt, st1>, +n: Nat, +sn: P.Small(n), +ok: Fe.Oks(False{}, Ff.Whole(New(es, g, rt, st1))), +dist: {Fo.Dist(Ff.Whole(New(es, g, rt, st1))) == True{} : Bool}, +le: Z.Le(Nat.add(count, Rc.All(Ff.Whole(New(es, g, rt, st1)))), n)) -> Sg.Go(cs, names, cl, count, top, st0, st1, es, n):
  match r:
    case Given{+ig, +fair, +homed, +eh, +hs, _, _, _}:
      +lst = G.Reg.edits(Fs(), es, g)
      Sg.go.ahead(cs, names, cl, count, small, row, tr, reals, top, g, rt, st0, st1, es, ord, ig, fair, homed, eh, hs, Sn.oks.edits(False{}, es, lst, Sg.ends.all(es, g, g, ig, fair), Sn.oks.homes(False{}, lst, rt, st1, ok)), Sn.oks.start(False{}, lst, rt, st1, ok), n, sn, dist,
        K.le.trans(Nat.add(count, Sg.Coming(g, rt, st1, es)), Nat.add(count, Rc.All(Ff.Whole(New(es, g, rt, st1)))), n, K.le.mono(count, Sg.Coming(g, rt, st1, es), Rc.All(Ff.Whole(New(es, g, rt, st1))), coming.le(es, g, rt, st1, ig, fair)), le))

# FACT: the turn of a program that fits does not stop
def fits.has(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +reals: L.Reals(cs), +thin: Fu.Thin(True{}, cs), +top: Nat, +g: Ch.Reg(), +rt: Fs(), +st0: Fs(), +st1: Fs(), +es: Fe.Es(),
  +ord: Od.Ord(Sa.Funs(cs), Sr.With(Rl.Boot.body(Lk.Box{}, top), Sr.Prog(g, rt, st0))), +room: Z.Le(Nat.add(5n, Cs.Total(cs)), Sz.Lim()), +r: Given<es, g, rt, st1>, +most: U32, +e: {Ff.Asks(New(es, g, rt, st1), most) == True{} : Bool}) ->
  Fu.Has<End(cs, names, cl, count, top, st0, st1, es), False{}, R.Frags(cs), Sa.Names.of(cs), Ff.Whole(New(es, g, rt, st1))>:
  +bs = New(es, g, rt, st1)
  +fine = ready.fine(es, g, rt, st1, r)
  +n = Nat.add(count, Rc.All(Ff.Whole(bs)))
  +sn = sum.small(cs, count, row, thin, room, bs, fine, asks.few(bs, most, e))
  +ok = Sn.free.oks(bs, fine)
  run.has(False{}, cs, names, cl, count, small, row, tr, reals, thin, top, g, rt, st0, st1, es, ord, room, r, n, sn, ok, ahead(cs, names, cl, count, small, row, tr, reals, thin, top, g, rt, st0, st1, es, ord, room, r, n, sn, ok, asks.free(bs, most, e), K.le.refl(n)))

# The step
# --------

def Is.dup(d: Dn()) -> Bool:
  match d:
    case Rl.Relocation.duplicate{}:
      True{}
    case Rl.Relocation{_, _}:
      False{}

def dup.has(-G: Type, -z: Bool, -xs: P.Fs(), -m0: R.Names(), -f: Fs(), h: Fu.Has<Rl.Relocation.duplicate{}, z, xs, m0, f>) -> G:
  match h:
    case Fu.Has{+cs, So.St{+names, +cl, +count, +js, _, at, _, _, _, _, _, _}, _, _, _}:
      K.ff(G, Equal.cong(Dn(), Bool, d => Is.dup(d), Fi.Store.at(names, cl, Sp.Tab(cs), count, js), Rl.Relocation.duplicate{}, at))

# a store that needs no pack has pieces that 32 bits count
def packs.good(d: Dn(), h: {Sl.Packs(d) == False{} : Bool}) -> K.P2(Ru.Good(d, Rc.Cnt(d)), P.Small(Rc.Cnt(d))):
  match d:
    case Rl.Relocation.duplicate{}:
      K.ft(K.P2({True{} == False{} : Bool}, P.Small(0n)), h)
    case Rl.Relocation{Rl.Store{+names, _, +t, +count}, _}:
      +size = Rl.Size.pack(Rl.Table.size(t), Lk.Box{}, count)
      +boot = Bool.not(Nat.is_eq(Maybe.default(&2, Nat, Nm.Trie.get(Nat, St.Key(), names), 1n), 0n))
      (K.le.refl(count), Fl.fits.small(count, K.p2.snd(Z.Le(Nat.add(5n, Cs.Size.total(Rl.Table.size(t))), Sz.Lim()), {Nt.Nat.fits(count) == True{} : Bool}, Sl.size.facts(Rl.Table.size(t), count, Bls.or.f.l(size, boot, h)))))

# FACT: without a pack, the step makes the new program
def plain(+z: Bool, +cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +reals: L.Reals(cs), +thin: Fu.Thin(True{}, cs), +top: Nat, +g: Ch.Reg(), +rt: Fs(), +st0: Fs(), +st1: Fs(), +es: Fe.Es(),
  +ord: Od.Ord(Sa.Funs(cs), Sr.With(Rl.Boot.body(Lk.Box{}, top), Sr.Prog(g, rt, st0))), +room: Z.Le(Nat.add(5n, Cs.Total(cs)), Sz.Lim()), +r: Given<es, g, rt, st1>, +os: Lc.Ops(), +agree: Lc.Agree(os, Dc.Ops(R.Frags(cs), Nil{})), +hs: Rl.Objects(), +most: U32, +ok: Fe.Oks(z, Ff.Whole(New(es, g, rt, st1))), +c: {Sl.Packs(End(cs, names, cl, count, top, st0, st1, es)) == False{} : Bool}) ->
  St.Made<Sl.Next(End(cs, names, cl, count, top, st0, st1, es), cs, count, os, top, st1, hs, rt, most), z, st1, hs, New(es, g, rt, st1), most, True{}>:
  +d = End(cs, names, cl, count, top, st0, st1, es)
  +n = Rc.Cnt(d)
  +two = packs.good(d, c)
  +good = K.p2.fst(Ru.Good(d, n), P.Small(n), two)
  +sn = K.p2.snd(Ru.Good(d, n), P.Small(n), two)
  Sl.plain.made(d, z, cs, count, row, os, agree, top, st1, hs, rt, most, New(es, g, rt, st1), run.has(z, cs, names, cl, count, small, row, tr, reals, thin, top, g, rt, st0, st1, es, ord, room, r, n, sn, ok, Sg.go.back(cs, names, cl, count, top, st0, st1, es, n, good)), c)
