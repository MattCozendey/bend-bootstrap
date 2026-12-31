# collector of a lane: Major.code, from its start
# ===============================================
#
# major.run is the whole function. major.young is what Gather.code needs, outside of a stop: there the registers of the lane stay.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_copy.bend as Cp
import ./gc_move.bend as Mv
import ./gc_pass.bend as Ps
import ./gc_slide.bend as Sl
import ./gc_marks.bend as Mk
import ./gc_young.bend as Yo
import ./gc_funs.bend as Fu
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_major.bend as Mj
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_major.bend as M
import ./lane_whole.bend as W
import ../../../Shared/proofs/nums.bend as Nu

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# the most words that the memory of g may have
def Most(+g: Hp.Eng) -> Nat:
  Nat.mul(Hp.Eng.max(g), Nt.Page.words())

# The address that it asks for
# ----------------------------

# held: the words from b to t that are no gaps
def Held(+t: Nat, +b: Nat, +gp: Nat) -> Nat:
  Nat.sub(Nat.sub(t, b), gp)

def Arg(+n: Nat, +t: Nat, +b: Nat, +gp: Nat) -> Nat:
  Nat.add(Held(t, b, gp), Nat.add(n, t))

def Held.exp(+t: Nat, +b: Nat, w: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.sub{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{t}, Nt.Wd.adr{b}), w)

def sub.most(+a: Nat, +b: Nat, +c: Nat, +le: Sp.Le(b, a), +ac: Sp.Le(a, c)) -> Sp.Le(Nat.sub(a, b), c):
  K.le.trans(Nat.sub(a, b), a, c, Sl.sub.le(a, b, le), ac)

def held.exp(+us: Words(), +t: Nat, +b: Nat, +gp: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +te: Sp.Le(t, end), +bt: Sp.Le(b, t), +gt: Sp.Le(gp, Nat.sub(t, b)), eg: {Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{gp}} : Maybe<&2, Nt.Wd>}) ->
  {Held.exp(t, b, Nt.Wds.get(us, 6n)) == Some{Nt.Wd.num{Held(t, b, gp)}} : Maybe<&2, Nt.Wd>}:
  +s = Nat.sub(t, b)
  +se = sub.most(t, b, end, bt, te)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(us, 6n), Some{Nt.Wd.num{gp}}, eg) : {Held.exp(t, b, _) == Some{Nt.Wd.num{Held(t, b, gp)}} : Maybe<&2, Nt.Wd>}
  Mv.with(Nt.Op.sub{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{t}, Nt.Wd.adr{b}), Nt.Wd.num{s}, Nt.Wd.num{gp}, Some{Nt.Wd.num{Held(t, b, gp)}}, O.span(t, b, bt, Ft.below(s, end, c, se)), O.sub(s, gp, gt, Ft.below(Held(t, b, gp), end, c, sub.most(s, gp, end, gt, se))))

def arg.exp(+us: Words(), +n: Nat, +t: Nat, +b: Nat, +gp: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, Nu.n40()), +te: Sp.Le(t, end), +bt: Sp.Le(b, t), +gt: Sp.Le(gp, Nat.sub(t, b)), +eg: {Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{gp}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{t}, Nt.Wd.num{n}), Held.exp(t, b, Nt.Wds.get(us, 6n))), Some{Nil{}}) == Some{[Nt.Wd.adr{Arg(n, t, b, gp)}]} : Maybe<&2, Words()>}:
  +h = Held(t, b, gp)
  +he = sub.most(Nat.sub(t, b), gp, end, gt, sub.most(t, b, end, bt, te))
  +p1 = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{t}, Nt.Wd.num{n})
  +p2 = Held.exp(t, b, Nt.Wds.get(us, 6n))
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, p1, p2), Nt.Wd.adr{Arg(n, t, b, gp)}, Sl.both(Nt.Op.plus{}, p1, p2, Nt.Wd.adr{Nat.add(n, t)}, Nt.Wd.num{h}, Some{Nt.Wd.adr{Arg(n, t, b, gp)}}, O.plus(t, n, Mj.roots.fit(n, t, end, c, few, te)), held.exp(us, t, b, gp, end, c, te, bt, gt, eg),
    O.plus(Nat.add(n, t), h, Ft.near(Nat.add(h, Nat.add(n, t)), end, c, Rm.room.sum(h, n, t, end, U32.to_nat(Sp.Ask.most()), he, Mj.ask.few(n, Sp.Ask.most(), few, {==}), te)))))

# The start
# ---------

def got.back(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Rm.Got, +gr: En.Grown(g, h), got: Lm.Got.is(y, q, lq, fl, dn, ks, m0, h, xs, a, e)) -> Lm.Got.is(y, q, lq, fl, dn, ks, m0, g, xs, a, e):
  match e got:
    case Rm.Got.goes{+r, +m, +rg, +k, +cs} Tuple{fm, Tuple{st, Tuple{f, Tuple{p, Tuple{ok, Tuple{gk, rest}}}}}}:
      (fm, (st, (f, (p, (ok, (Re.grown.join(g, h, k, gr, gk), rest))))))
    case Rm.Got.full{_, _, +k} Tuple{gk, Tuple{no, why}}:
      (Re.grown.join(g, h, k, gr, gk), (no, Re.stopped.join(y, g, h, k, gr, why)))

# the registers before it
def Regs.at(+start: Nat, +lim: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}

def copy.wrap(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +m: Words(), +start: Nat, +lim: Nat, +to: Nt.Wd, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng, +us: Words(), +vs: Words(), +xs: Sp.Tree, +e2: Nat,
  +args: {Nt.State.exps(Lm.St(m, Regs.at(start, lim, b, to, t, full, end, next), g, us), [Rt.Plus(Rt.Plus(Rt.L(3n), Rt.L(1n)), Rl.Exp.held(Rt.L(4n)))], [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}]) == Some{[Nt.Wd.adr{e2}]} : Maybe<&2, Words()>},
  +run1: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e2}], Lm.St(m, Regs.at(start, lim, b, to, t, full, end, next), g, us), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m, Regs.at(start, lim, b, to, t, full, end1, next), h, us)} : Nt.Res}, +m1: Words(),
  +run2: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{r}, Nt.Wd.adr{t}, Nt.Wd.num{n}], Lm.St(m, Regs.at(start, lim, b, to, t, full, end1, next), h, us), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m1, Regs.at(start, lim, b, to, t, full, end1, next), h, us)} : Nt.Res},
  +gr: En.Grown(g, h), rest: M.Ends(y, q, lq, fl, dn, ks, m0, h, xs, a, vs, M.Code.scan(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(m1, Regs.at(start, lim, b, to, t, full, end1, next), h, us), fs)) ->
  M.Ends(y, q, lq, fl, dn, ks, m0, g, xs, a, vs, M.Code.major(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, Regs.at(start, lim, b, to, t, full, end, next), g, us), fs):
  (+e, (rst, got)) = rest
  (e, ((Nt.Wd.adr{t}, ({==}, (Nt.Wd.adr{b}, ({==}, ([Nt.Wd.adr{e2}], (Nt.Wd.num{0n}, (Lm.St(m, Regs.at(start, lim, b, to, t, full, end1, next), h, us), (args, (run1, Inr{({==},
    ([Nt.Wd.adr{r}, Nt.Wd.adr{t}, Nt.Wd.num{n}], (Nt.Wd.num{0n}, (Lm.St(m1, Regs.at(start, lim, b, to, t, full, end1, next), h, us), ({==}, (run2, rst))))))}))))))))), got.back(y, q, lq, fl, dn, ks, m0, g, h, xs, a, e, gr, got)))

# Majored: the end e of the function, with the registers vs from 8 on and the places q2
def Majored(+y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Words(), +vs: Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), vs) : Nt.Res}, Lm.Got.is(y, q2, lq, fl, dn, ks, m0, g, xs, a, e)))

def majored(+y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Words(), +vs: Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.major()}) == Some{M.Major.fun(y)} : Maybe<&2, Nt.Fun>},
  h: M.Ends(y, q2, lq, fl, dn, ks, m0, g, xs, a, vs, M.Code.major(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs)) -> Majored(y, q2, lq, fl, dn, ks, m0, 1n+k, r, n, a, m, rg, g, us, vs, xs, fs):
  (+e, (run, got)) = h
  (e, (D.fun.run(M.Major.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), vs), found, {==}, run), got))

# What is there before
# --------------------

# the old space cs of the lane is from o to t, its young cells are those from b on, and they have room when the words gp from b to t are no cells
def There(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +m: Words(), +cs: Spots(), +us: Words(), +gp: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat) -> Data:
  +q2 = {R.Places{start, lim, M.Olds(y, b, o)} : R.Places}
  Sp.And(R.Placed(us, R.Places{start, lim, o}), Sp.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{gp}} : Maybe<&2, Nt.Wd>}, Sp.And(Lm.Alone(lq, y, q2), Sp.And(Lm.Places.fine(y, q2, end), Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
    Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k), Sp.And(Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), Sp.And(Sp.And(Sp.And(Sp.Le(4n, o), Sp.Le(4n, M.Olds(y, b, o))), Sp.And(Sp.Le(o, M.Dest(y, b)), Sp.Le(M.Dest(y, b), t))), Sp.And(Sp.Spots.aged(cs, o, t, b),
      Sp.And(Yo.Shut(Yo.Under(cs), M.Olds(y, b, o), M.Dest(y, b)), Sp.And(M.Fresh(dn, M.Olds(y, b, o), M.Dest(y, b)), Sp.And(Sp.Le(Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.sub(t, b)), Sp.And(Sp.And(Sp.Le(t, end), Sp.Le(Nat.add(Sp.Tree.count(xs), r), t)),
        Sp.And(Sp.And(M.Counted(lq, y, Yo.Young(cs), Sp.Tree.count(xs), b, o, t), Sp.And(Re.Bound(y, lq, g, full), Sp.And(Mj.Later(y, lq, b, a, t, end), Re.Roomy(y, lq, g, Arg(Sp.Tree.count(xs), t, b, gp))))),
          Sp.And(Sp.And(W.Outside(ks, o, Most(g)), Sp.And(Sh.Cells(ks), Sh.High(ks))), Sp.And(Sh.Stays(ks, m0, m), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sh.Sees.list(xs, m, Nil{}, cs, ks, r)))))))))))))))))))

# The proof
# ---------

def size.held(+gp: Nat, +z: Nat, +s: Nat, +h: Sp.Le(Nat.add(gp, z), s)) -> Sp.Le(z, Nat.sub(s, gp)):
  L.le.less(gp, z, Nat.sub(s, gp), (%Equal.sym(Nat, Nat.add(gp, Nat.sub(s, gp)), s, K.le.sub(gp, s, K.le.trans(gp, Nat.add(gp, z), s, K.le.add(gp, z), h))) : Sp.Le(Nat.add(gp, z), _); h))

def pages.up(+y: Rt.Layout, +g: Hp.Eng, +h: Hp.Eng, sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), gr: En.Grown(g, h)) -> Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(h)):
  (_, (le, _)) = gr
  K.le.trans(Rt.Layout.pages(y), Hp.Eng.pages(g), Hp.Eng.pages(h), sp, le)

def end.most(+g: Hp.Eng, +h: Hp.Eng, +end: Nat, ok: En.Engine(h), pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h)) -> Sp.Le(end, Most(g)):
  %Re.max.later(g, h, gr) : Sp.Le(end, Nat.mul(_, Nt.Page.words()))
  Rm.end.most(h, end, ok, pg)

# the memory of the engine h reaches end1, and js are the shown cells that the roots need
def major.reached(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: W.Fixed(y, lq, f0, fs, xs, a), +m: Words(), +cs: Spots(), +us: Words(), +gp: Nat, +g: Hp.Eng, +r: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +th: There(k, y, start, lim, o, lq, fl, dn, ks, m0, m, cs, us, gp, g, xs, a, r, b, t, full, end),
  +h: Hp.Eng, +end1: Nat, +ok1: En.Engine(h), +pg1: {end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: En.Grown(g, h), +up: Sp.Le(end, end1), +le: Sp.Le(Arg(Sp.Tree.count(xs), t, b, gp), end1), rc: Sh.Reached(xs, m, Nil{}, cs, ks, Sp.At.list{r})) ->
  M.Ends(y, R.Places{start, lim, M.Olds(y, b, o)}, lq, fl, dn, ks, m0, h, xs, a, M.With.old(M.With.gaps(us), M.Olds(y, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(Cp.Copied(Sp.Tree.count(xs), m, r, t), Regs.at(start, lim, b, to, t, full, end1, next), h, us), fs):
  (+placed, (+eg, (+al, ((+hs, +se), (+pg, (+ok, (+enough, (+sp, (((+fo, +fo2), (+od, +dt)), (+ages, (+shut2, (+fr, (+held, ((+te, +rn), ((+co, (+bd, (+lt, +room))), ((+out, (+ck, +hk)), (+st, (+wf, +see)))))))))))))))))) = th
  (+js, (+cj, (+cl, (+sj, +sjs)))) = rc
  +n = Sp.Tree.count(xs)
  +m1 = Cp.Copied(n, m, r, t)
  +hi = Most(g)
  +fb = Wr.aged.from(cs, o, t, b, ages)
  +ob = L.fst(Sp.Le(o, b), Sp.Le(b, t), fb)
  +bt = L.snd(Sp.Le(o, b), Sp.Le(b, t), fb)
  +ot = K.le.trans(o, b, t, ob, bt)
  +four = K.le.trans(4n, o, t, fo, ot)
  +fy = Yo.parts.young(cs, o, t, b, ages)
  +shut = Yo.parts.under(cs, o, t, b, ages)
  +enough1 = Mj.enough.later(g, h, k, gr, enough)
  +eh = end.most(g, h, end1, ok1, pg1, gr)
  +nt1 = K.le.trans(Nat.add(n, t), Arg(n, t, b, gp), end1, L.le.up(Held(t, b, gp), Nat.add(n, t)), le)
  +nt = K.le.trans(Nat.add(n, t), end1, hi, nt1, eh)
  +he = K.le.trans(Nat.add(Mk.Size(Yo.Young(cs)), Nat.add(n, t)), Arg(n, t, b, gp), end1, L.le.right(Mk.Size(Yo.Young(cs)), Held(t, b, gp), Nat.add(n, t), size.held(gp, Mk.Size(Yo.Young(cs)), Nat.sub(t, b), held)), le)
  +sk = W.keeps.last(cs, ks, m, m1, W.copied.keeps(m, cs, ks, n, r, t, o, b, hi, ages, out, four, ot, nt))
  +oj = W.outside.sub(js, ks, o, hi, out, sj)
  +sjj = W.keeps.last(cs, js, m, m1, W.copied.keeps(m, cs, js, n, r, t, o, b, hi, ages, oj, four, ot, nt))
  +hj = Sh.high.sub(js, ks, hk, sj)
  +cl1 = Sh.closed.stay(js, js, m, m1, sjj, L.fst(Hp.Spots.same(js, m, m1), {Hp.Mem.words(2n, m1, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : Words()}, sjj), cl)
  W.go.roots(k, y, start, lim, o, lq, fl, dn, ks, m0, f0, fs, xs, a, fx, us, h, b, t, full, end1, next, hi, Yo.Young(cs), Yo.Under(cs), (placed, (al, ((hs, K.le.trans(start, end, end1, se, up)), (pg1, (ok1, (enough1, (((fo, fo2), (od, dt)), ((ob, bt), ((shut, shut2), (fy, (fr, (he, ((co, (Re.bound.later(y, lq, g, h, full, gr, bd), Mj.later.up(y, lq, b, a, t, end, end1, lt, up))), ((out, eh), (ck, hk))))))))))))))),
    r, to, Nt.Wd.num{0n}, Nt.Wd.num{0n}, pages.up(y, g, h, sp, gr), m1, js, ((cj, (cl1, sj)), (M.stays.trans(ks, m0, m, m1, st, sk), (Mj.flat.low(m, Hp.Mem.words(n, m, r), t, fl, K.le.trans(2n, 4n, t, {==}, four), wf),
      W.copied.sees(xs, m, cs, js, r, t, o, b, hi, ages, oj, fo, ot, nt, cj, hj, cl1, sjs)))))

# the memory is there
def major.there(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: W.Fixed(y, lq, f0, fs, xs, a), +m: Words(), +cs: Spots(), +us: Words(), +gp: Nat, +g: Hp.Eng, +r: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +th: There(k, y, start, lim, o, lq, fl, dn, ks, m0, m, cs, us, gp, g, xs, a, r, b, t, full, end),
  +h: Hp.Eng, +end1: Nat, +run: {Sp.Fn.run(1n+k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{Arg(Sp.Tree.count(xs), t, b, gp)}], Lm.St(m, Regs.at(start, lim, b, to, t, full, end, next), g, us), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m, Regs.at(start, lim, b, to, t, full, end1, next), h, us)} : Nt.Res},
  +pg1: {end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: En.Grown(g, h), +up: Sp.Le(end, end1), +le: Sp.Le(Arg(Sp.Tree.count(xs), t, b, gp), end1)) ->
  M.Ends(y, R.Places{start, lim, M.Olds(y, b, o)}, lq, fl, dn, ks, m0, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(y, b, o)), M.Code.major(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Lm.St(m, Regs.at(start, lim, b, to, t, full, end, next), g, us), fs):
  (+fine, ((+old, (+new0, (+froom, (+fslide, +fmajor)))), (+few, (+asks, +ask)))) = fx
  (+placed, (+eg, (+al, ((+hs, +se), (+pg, (+ok, (+enough, (+sp, (((+fo, +fo2), (+od, +dt)), (+ages, (+shut2, (+fr, (+held, ((+te, +rn), ((+co, (+bd, (+lt, +room))), ((+out, (+ck, +hk)), (+st, (+wf, +see)))))))))))))))))) = th
  +n = Sp.Tree.count(xs)
  +fb = Wr.aged.from(cs, o, t, b, ages)
  +ob = L.fst(Sp.Le(o, b), Sp.Le(b, t), fb)
  +bt = L.snd(Sp.Le(o, b), Sp.Le(b, t), fb)
  +ok1 = Re.engine.later(g, h, gr, ok)
  +c = En.cap.of(g, end, ok, pg)
  +c1 = En.cap.of(h, end1, ok1, pg1)
  +nt = K.le.trans(Nat.add(n, t), Arg(n, t, b, gp), end1, L.le.up(Held(t, b, gp), Nat.add(n, t)), le)
  +gt = K.le.trans(gp, Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.sub(t, b), K.le.add(gp, Mk.Size(Yo.Young(cs))), held)
  +rg1 = Regs.at(start, lim, b, to, t, full, end1, next)
  copy.wrap(1n+k, y, R.Places{start, lim, M.Olds(y, b, o)}, lq, fl, dn, ks, m0, fs, r, n, a, t, b, m, start, lim, to, full, end, end1, next, g, h, us, M.With.old(M.With.gaps(us), M.Olds(y, b, o)), xs, Arg(n, t, b, gp), arg.exp(us, n, t, b, gp, end, c, few, te, bt, gt, eg), run, Cp.Copied(n, m, r, t),
    W.lane.ret(9n, 1n+k, [Nt.Wd.adr{r}, Nt.Wd.adr{t}, Nt.Wd.num{n}], m, rg1, h, us, R.Places{start, lim, o}, placed, y, f0, fs, (old, (new0, (froom, (fslide, fmajor)))), {==}, Cp.Done(n, m, rg1, h, r, t),
      Cp.copy.run(1n+k, n, m, rg1, h, f0, Fu.copy(y, f0, old), r, t, end1, pg1, c1, (rn, nt), K.le.trans(2n, 4n, t, {==}, K.le.trans(4n, o, t, fo, K.le.trans(o, b, t, ob, bt))), Mj.steps.below(h, k, n, end1, ok1, pg1, Mj.enough.later(g, h, k, gr, enough), K.le.trans(n, Nat.add(n, t), end1, K.le.add(n, t), nt)))),
    gr, major.reached(k, y, start, lim, o, lq, fl, dn, ks, m0, f0, fs, xs, a, fx, m, cs, us, gp, g, r, b, to, t, full, end, next, th, h, end1, ok1, pg1, gr, up, le, Sh.reach(xs, m, Nil{}, cs, ks, Sp.At.list{r}, see)))

# there is no more
def major.none(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: W.Fixed(y, lq, f0, fs, xs, a), +m: Words(), +cs: Spots(), +us: Words(), +gp: Nat, +g: Hp.Eng, +r: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +th: There(k, y, start, lim, o, lq, fl, dn, ks, m0, m, cs, us, gp, g, xs, a, r, b, t, full, end),
  +h: Hp.Eng, +end1: Nat, +run: {Sp.Fn.run(1n+k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{Arg(Sp.Tree.count(xs), t, b, gp)}], Lm.St(m, Regs.at(start, lim, b, to, t, full, end, next), g, us), fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(m, Regs.at(start, lim, b, to, t, full, end1, next), h, us)} : Nt.Res},
  +why: Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h)))) ->
  M.Ends(y, R.Places{start, lim, M.Olds(y, b, o)}, lq, fl, dn, ks, m0, g, xs, a, us, M.Code.major(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Lm.St(m, Regs.at(start, lim, b, to, t, full, end, next), g, us), fs):
  (_, (_, (+few, _))) = fx
  (+placed, (+eg, (+al, ((+hs, +se), (+pg, (+ok, (+enough, (+sp, (((+fo, +fo2), (+od, +dt)), (+ages, (+shut2, (+fr, (+held, ((+te, +rn), ((+co, (+bd, (+lt, +room))), ((+out, (+ck, +hk)), (+st, (+wf, +see)))))))))))))))))) = th
  +n = Sp.Tree.count(xs)
  +bt = L.snd(Sp.Le(o, b), Sp.Le(b, t), Wr.aged.from(cs, o, t, b, ages))
  +gt = K.le.trans(gp, Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.sub(t, b), K.le.add(gp, Mk.Size(Yo.Young(cs))), held)
  +rg1 = Regs.at(start, lim, b, to, t, full, end1, next)
  (Rm.Got.full{m, rg1, h}, ((Nt.Wd.adr{t}, ({==}, (Nt.Wd.adr{b}, ({==}, ([Nt.Wd.adr{Arg(n, t, b, gp)}], (Nt.Wd.none{}, (Lm.St(m, rg1, h, us), (arg.exp(us, n, t, b, gp, end, En.cap.of(g, end, ok, pg), few, te, bt, gt, eg), (run,
    Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))))), why))
