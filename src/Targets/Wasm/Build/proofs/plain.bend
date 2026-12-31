# Build: the module of the plain code
# ===================================
#
# A book of at most 2^26 - 2^18 nodes has a module when the optimizer has no fuel. The walk
# finds homes with plain objects (plain_items.bend), the runtime is small (plain_rt.bend), and
# such a program fits (plain_fits.bend).

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as H32
import ../../shared/proofs/access.bend as A
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Build/proofs/start_funs.bend as Csf
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Gn
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../shared/label.bend as Slb
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../../../shared/proofs/registry.bend as G
import ../../Link/proofs/num_tree.bend as R
import ../../Link/proofs/num_state.bend as St
import ../../Link/proofs/num_hash.bend as Hs
import ../../Link/proofs/num_long.bend as Lo
import ../../Link/proofs/num_form.bend as Fo
import ../../Link/proofs/num_made.bend as Mk
import ../../Link/proofs/num_new.bend as Nw
import ../../Link/proofs/num_known.bend as Kn
import ../../Link/proofs/num_whole.bend as W
import ../../Link/proofs/module_laws.bend as Ml
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status_sums.bend as Su
import ./status.bend as Ss
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_ends.bend as E
import ../../../shared/proofs/walk_ok.bend as O
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./walk_same.bend as Wm
import ./walk_sound.bend as Ws
import ./plain_form.bend as Pf
import ./plain_size.bend as Sz
import ./plain_labs.bend as Lb
import ./plain_names.bend as Na
import ./plain_walk.bend as Wa
import ./plain_items.bend as It
import ./plain_rt.bend as Pr
import ./plain_distinct.bend as Pd
import ./plain_fits.bend as Pt
# the proofs of the laws below weight, few and start: nothing else imports them
import ../../Flat/proofs/bytes_real.bend as Fw1
import ../../Flat/proofs/weight_sides.bend as Fw2
import ../../../../Compiler/Flat/proofs/weight_trim.bend as Fw3
import ../../../../Compiler/Flat/proofs/weight_wait.bend as Fw4
import ../../../../Compiler/Flat/proofs/weight_arg.bend as Fw5
import ../../../../Compiler/Flat/proofs/weight_mat.bend as Fw6
import ../../../../Compiler/Flat/proofs/weight_unit.bend as Fw7
import ../../../../Compiler/Flat/proofs/weight_lam.bend as Fw8
import ../../../../Compiler/Flat/proofs/weight_prj.bend as Fw9
import ../../../../Compiler/Flat/proofs/weight_one.bend as Fw10
import ../../../../Compiler/Flat/proofs/weight_two.bend as Fw11
import ../../../../Compiler/Flat/proofs/weight_let.bend as Fw12
import ../../../../Compiler/Flat/proofs/weight_tup.bend as Fw13
import ../../../../Compiler/Flat/proofs/weight_lift.bend as Fw14
import ../../../../Compiler/Flat/proofs/weight_run.bend as Fw15
import ../../Flat/proofs/few.bend as Few
import ../../Flat/proofs/start.bend as Fst
import ../../Flat/proofs/weight_def.bend as Wd
import ../impl.bend as Bui
import ../../../shared/walk.bend as Wk
import ../../../shared/proofs/walk_book.bend as Swb
import ../../../shared/proofs/walk_prog.bend as P
import ../program.bend as Bup
import ../../../shared/parts.bend as Pt2
import ../../../../Shared/proofs/nums.bend as Nu

# A program
# ---------

def edits.count(ps: List<&2, Nb.Part>, +n: Nat) -> {Lk.Edits.count(Nb.Parts.edits(ps), n) == Nat.add(n, Sz.Count(ps)) : Nat}:
  match ps:
    case Nil{}:
      Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n))
    case Con{Pt2.Part{_, +o}, +rest}:
      +c = Lk.Obj.count(o)
      %K.add.assoc(n, c, Sz.Count(rest)) : {Lk.Edits.count(Nb.Parts.edits(rest), Nat.sub(Nat.add(n, c), 0n)) == _ : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.add(n, c), 0n), Nat.add(n, c), K.sub.zero(Nat.add(n, c))) : {Lk.Edits.count(Nb.Parts.edits(rest), _) == Nat.add(Nat.add(n, c), Sz.Count(rest)) : Nat}
      edits.count(rest, Nat.add(n, c))

def edited.count(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Lk.Linked.count(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))) == Sz.Count(ps) : Nat}:
  edits.count(ps, 0n)

def linked.count(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Lk.Linked.count(Nb.Parts.linked(rt, ps)) == Sz.Count(ps) : Nat}:
  +es = Nb.Parts.edits(ps)
  +m = Lk.Linked.edited(Lk.Linked.empty(), rt, es)
  %Equal.sym(Lk.Linked, Nb.Parts.linked(rt, ps), Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), m, es, Lk.Pages.depth())), Mk.parts(rt, ps)) : {Lk.Linked.count(_) == Sz.Count(ps) : Nat}
  Equal.trans(Nat, Lk.Linked.count(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), m, es, Lk.Pages.depth()))), Lk.Linked.count(m), Sz.Count(ps), Nw.step.count(Lk.Linked.empty(), m, es, Lk.Pages.depth()), edited.count(rt, ps))

# the program of rt and ps fits (plain_fits.bend)
def program(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +s: Nat, +q: Nat, +w: Nat, +new: {Nb.Parts.are_new(ps, [Pt2.Part{Nt.Home.rt{}, rt}]) == True{} : Bool},
  +lab: {Nat.is_le(Nat.mul(8n, Lb.Len(Slb.Labels.others(Lk.Linked.labels(Nb.Parts.linked(rt, ps))))), Nat.add(Nat.mul(8n, Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt))), Nat.add(Nu.n56(), s))) == True{} : Bool},
  +f1: {Nat.is_le(Sz.Load(ps), Nat.mul(Nu.n64(), s)) == True{} : Bool}, +f2: {Nat.is_le(Nat.mul(2n, Sz.Count(ps)), s) == True{} : Bool}, +f4: {Nat.is_le(Na.Names(ps), Nat.mul(2n, s)) == True{} : Bool}, +f5: It.Lows(ps), +f6: Na.Defs(ps), +fk: {Nat.is_le(Sz.Large(Sz.Load(ps)), Nat.add(q, q)) == True{} : Bool},
  +r1: {Nat.is_le(Lk.Obj.count(rt), Nu.n255()) == True{} : Bool}, +r2: {Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt)), Nu.n127()) == True{} : Bool}, +r3: Pt.Lows(rt), +fr: {Nat.is_le(So.Bodies.room(Oj.Obj.bs(rt)), q) == True{} : Bool}, +ew: {w == Pt.Heads() : Nat}, +hw: {N.fits(Nu.n16(), w) == True{} : Bool}, +wq: {Nat.is_le(w, q) == True{} : Bool}, +hq: {Nat.is_le(Nu.n5000(), q) == True{} : Bool}, +hv: {Nat.is_le(Pf.More(Fo.Few(Sz.Count(ps)), Sz.Count(ps)), Nat.mul(Nu.n144(), q)) == True{} : Bool}, +hy: {N.fits(Nu.n26(), Nat.add(s, q)) == True{} : Bool}) ->
  {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}:
  +l = Nb.Parts.linked(rt, ps)
  +d = Lk.Pages.depth()
  +c27 = Pt.count.fits(Sz.Count(ps), s, q, f2, hy)
  +ec = linked.count(rt, ps)
  +p = {Nw.paged.few(rt, ps, new, (%Equal.sym(Nat, Lk.Linked.count(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))), Sz.Count(ps), edited.count(rt, ps)) : {N.fits(Nu.n27(), _) == True{} : Bool}; c27)) : St.Paged(d, St.Homes.of(ps), l)}
  +tl = Ml.linked.tail(l)
  Pt.tests(d, l, rt, ps, s, q, w, Hs.deep(), {==}, tl, Kn.runtime.is(rt, ps), ec, lab, new, p, f1, f2, f4, f5, f6, fk, r1, r2, r3, fr, ew, hw, wq, hq, (%Equal.sym(Nat, Lk.Linked.count(l), Sz.Count(ps), ec) : {Nat.is_le(Pf.More(Fo.Few(_), _), Nat.mul(Nu.n144(), q)) == True{} : Bool}; hv), hy,
    W.facts(d, St.Homes.of(ps), l, G.edits.is(Ob.Obj, Nb.Parts.edits(ps), Nil{}, Unit{}), Hs.deep(), W.few.at(d, l, {==}, Pf.wide(l, (%Equal.sym(Nat, Lk.Linked.count(l), Sz.Count(ps), ec) : {N.fits(Nu.n27(), _) == True{} : Bool}; c27))), tl, p))

# The numbers
# -----------

# what fits in e bits is at most 2^e. The exponent is a variable here: with 17 no checker
# compares two powers without counting up to them
def half.le(+e: Nat, +x: Nat, +he: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, h: {N.fits(e, x) == True{} : Bool}) -> {Nat.is_le(x, Lk.Pages.half(e)) == True{} : Bool}:
  %Equal.sym(Nat, Lk.Pages.half(e), R.Two(e), R.half.two(e, he)) : {Nat.is_le(x, _) == True{} : Bool}
  K.lt.weak(x, R.Two(e), W.fits.two(e, x, h))

def half.two(+e: Nat, +x: Nat, +he: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, h: {N.fits(1n+e, x) == True{} : Bool}) -> {Nat.is_le(x, Nat.add(Lk.Pages.half(e), Lk.Pages.half(e))) == True{} : Bool}:
  %Equal.sym(Nat, Lk.Pages.half(e), R.Two(e), R.half.two(e, he)) : {Nat.is_le(x, Nat.add(_, _)) == True{} : Bool}
  %R.two.step(e) : {Nat.is_le(x, _) == True{} : Bool}
  K.lt.weak(x, R.Two(1n+e), W.fits.two(1n+e, x, h))

# at most 64 s bytes, in units of 2^14
def large.le(+e: Nat, +x: Nat, +s: Nat, +q: Nat, +he: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, +e18: {Nu.n18() == 1n+e : Nat}, h: {Nat.is_le(x, Nat.mul(Nu.n64(), s)) == True{} : Bool}, +hy: {N.fits(Nu.n26(), Nat.add(s, q)) == True{} : Bool}) -> {Nat.is_le(Sz.Large(x), Nat.add(Lk.Pages.half(e), Lk.Pages.half(e))) == True{} : Bool}:
  half.two(e, Sz.Large(x), he, (%e18 : {N.fits(_, Sz.Large(x)) == True{} : Bool}; Pf.halved.fits(14n, Nu.n18(), x, Pt.fits.up(6n, Nu.n26(), x, s, K.le.trans(x, Nat.mul(Nu.n64(), s), Q.times2(6n, s), h, Pf.sixty.up(s)), N.fits.add(Nu.n26(), s, q, hy)))))

# n functions, when there are fewer than 2^(4 + e): 9 n is at most 144 * 2^e
def more.fit(b: Bool, +n: Nat, +e: Nat, +q: Nat, +he: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, +e21: {Nu.n21() == 4n+e : Nat}, +eq: {q == Lk.Pages.half(e) : Nat}, +hn: {N.fits(Nu.n27(), n) == True{} : Bool}, eb: {Fo.Few(n) == b : Bool}) -> {Nat.is_le(Pf.More(b, n), Nat.mul(Nu.n144(), q)) == True{} : Bool}:
  match b:
    case True{}:
      +w = {K.lt.weak(n, R.Two(4n+e), W.fits.two(4n+e, n, (%e21 : {N.fits(_, n) == True{} : Bool}; Fo.few.bits(n, hn, eb)))) : {Nat.is_le(n, R.Two(4n+e)) == True{} : Bool}}
      +m = {(%Equal.sym(Nat, Nat.mul(Nu.n16(), R.Two(e)), Q.times2(e, Nu.n16()), A.mul.times2(e, Nu.n16())) : {Nat.is_le(n, _) == True{} : Bool}; w) : {Nat.is_le(n, Nat.mul(Nu.n16(), R.Two(e))) == True{} : Bool}}
      +d = {Equal.trans(Nat, q, Lk.Pages.half(e), R.Two(e), eq, R.half.two(e, he)) : {q == R.Two(e) : Nat}}
      Li.lin([n, q], [Li.Hy{9n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n16(), Li.Ex.v{1n}}}], Li.Ex.mul{9n, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n144(), Li.Ex.v{1n}}, {==}, ((%Equal.sym(Nat, q, R.Two(e), d) : {Nat.is_le(n, Nat.mul(Nu.n16(), _)) == True{} : Bool}; m), {==}))
    case False{}:
      K.le.of_zero(Nat.mul(Nu.n144(), q))

# s nodes, and 2^e. a and u are literals: u is 2^e, and v is 5000. The premise stands here as
# the law writes it: else a checker counts up to a, to compare the two
def big.fits(+s: Nat, +e: Nat, +a: U32, +u: U32, +eu: {U32.shln(1, e) == u : U32}, h: {Nat.is_le(s, U32.to_nat(a)) == True{} : Bool}, c: {H32.carry(a, u) == False{} : Bool}, l: {U32.is_lt(U32.add(a, u), 67108864) == True{} : Bool}) -> {N.fits(Nu.n26(), Nat.add(s, Lk.Pages.half(e))) == True{} : Bool}:
  +x = U32.to_nat(a)
  +b = U32.to_nat(u)
  %Equal.sym(Nat, Lk.Pages.half(e), b, Equal.cong(U32, Nat, t => U32.to_nat(t), U32.shln(1, e), u, eu)) : {N.fits(Nu.n26(), Nat.add(s, _)) == True{} : Bool}
  N.fits.le(Nu.n26(), Nat.add(s, b), Nat.add(x, b), (%K.add.comm(b, s) : {Nat.is_le(_, Nat.add(x, b)) == True{} : Bool}; (%K.add.comm(b, x) : {Nat.is_le(Nat.add(b, s), _) == True{} : Bool}; K.le.mono(b, s, x, h))),
    (%Equal.sym(Nat, Nat.add(x, b), U32.to_nat(U32.add(a, u)), Gn.lit.add(a, u, c)) : {N.fits(Nu.n26(), _) == True{} : Bool}; Lo.lt.few(U32.add(a, u), l)))

def big.some(+e: Nat, +u: U32, +v: U32, +eu: {U32.shln(1, e) == u : U32}, +ev: {U32.to_nat(v) == Nu.n5000() : Nat}, h: {U32.is_le(v, u) == True{} : Bool}) -> {Nat.is_le(Nu.n5000(), Lk.Pages.half(e)) == True{} : Bool}:
  %Equal.sym(Nat, Lk.Pages.half(e), U32.to_nat(u), Equal.cong(U32, Nat, t => U32.to_nat(t), U32.shln(1, e), u, eu)) : {Nat.is_le(Nu.n5000(), _) == True{} : Bool}
  %ev : {Nat.is_le(_, U32.to_nat(u)) == True{} : Bool}
  Q.le.nat(v, u, h)

def heads.fit() -> {N.fits(Nu.n16(), Pt.Heads()) == True{} : Bool}:
  {==}

# A book
# ------

# rs: the functions of the runtime, which Bend must not evaluate
def runtime(+rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +h: {Ss.Few(Oj.Funs.put(rs)) == True{} : Bool}, +m: {Ss.Small(Sm.Funs.most(Oj.Funs.put(rs))) == True{} : Bool}) -> Pr.Small(Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(Bd.Known.of(~Tune.limits(), 0n, ds)))):
  +kn = Bd.Known.of(~Tune.limits(), 0n, ds)
  +ns = {Nm.Trie.empty{} : Nm.Trie<Fc.Info>}
  +g = Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), Bd.Known.sigs(kn))
  %Ws.with.made(rs, Bd.Start.funs(kn)) : Pr.Small(_)
  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(kn), Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Nv.Book.start(Bd.Known.sigs(kn), Pg.Program.name.main()))), Csf.funs.is(~Tune.limits(), kn, ns)) :
    Pr.Small(Ws.Made(List.append(&2, Em.Body, Oj.Funs.put(rs), List.append(&2, Em.Body, Oj.Funs.put(_), Ws.Ends()))))
  Pr.both(Oj.Funs.put(rs), Pr.Start.of(ns, g), h, m, Pr.start.little(ns, g))

# The walk of a book
# ------------------

# the program that the walk k of the book ds links fits. qs: the items of k
def items.fit(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +qs: Wa.Qs(), +e: Nat, +q: Nat, +w: Nat, +o: E.Once(Ob.Obj, qs), +a: It.All(ds, qs), +he: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, +e18: {Nu.n18() == 1n+e : Nat}, +eq: {q == Lk.Pages.half(e) : Nat}, +sm: Pr.Small(rt), +fr: {Nat.is_le(So.Bodies.room(Oj.Obj.bs(rt)), q) == True{} : Bool},
  +ew: {w == Pt.Heads() : Nat}, +hw: {N.fits(Nu.n16(), w) == True{} : Bool}, +wq: {Nat.is_le(w, q) == True{} : Bool}, +hq: {Nat.is_le(Nu.n5000(), q) == True{} : Bool}, +hy: {N.fits(Nu.n26(), Nat.add(Pg.Form.size.defs(ds), q)) == True{} : Bool}, +f: It.Fit(ds, Wb.Items.parts(qs, Nil{}))) -> {Lk.Linked.fits(Nb.Parts.linked(rt, Wb.Items.parts(qs, Nil{}))) == True{} : Bool}:
  +ps = Wb.Items.parts(qs, Nil{})
  +s = Pg.Form.size.defs(ds)
  +f1 = It.fit.load(ds, ps, f)
  program(rt, ps, s, q, w, Wm.parts.once(qs, rt, o), Pd.others(rt, ds, qs, a), f1, It.fit.count(ds, ps, f), It.fit.names(ds, ps, f), It.fit.lows(ds, ps, f), It.fit.defs(ds, ps, f), (%Equal.sym(Nat, q, Lk.Pages.half(e), eq) : {Nat.is_le(Sz.Large(Sz.Load(ps)), Nat.add(_, _)) == True{} : Bool}; large.le(e, Sz.Load(ps), s, q, he, e18, f1, hy)), Pr.small.count(rt, sm), Pr.small.labs(rt, sm), Pr.small.low(rt, sm), fr, ew, hw, wq, hq,
    more.fit(Fo.Few(Sz.Count(ps)), Sz.Count(ps), e, q, he, Equal.cong(Nat, Nat, k => 3n+k, Nu.n18(), 1n+e, e18), eq, Pt.count.fits(Sz.Count(ps), s, q, It.fit.count(ds, ps, f), hy), {==}), hy)

# what a walk of the book has: its state is the book
def Same(+ds: List<&2, Bk.Def>, y: Bd.Book) -> Data:
  {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)} : Bd.Book}

def walk.items(+ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, +k: Wk.Walk<Bd.Book, Ob.Obj>, +qs: Wa.Qs(), x: O.Ended(Ob.Obj, Bui.Obj.homes, Bd.Book, k, ss, g => Wp.The.obj(0n, ds, g), y => q => Same(ds, y), qs)) -> S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => Wp.The.obj(0n, ds, g)):
  Wp.facts.items(qs, ss, g => Wp.The.obj(0n, ds, g), Swb.ended.facts(Ob.Obj, Bui.Obj.homes, Bd.Book, k, ss, g => Wp.The.obj(0n, ds, g), y => q => Same(ds, y), qs, x))

# the program that a walk k of the book ds links fits
def walk.fit(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, +k: Wk.Walk<Bd.Book, Ob.Obj>, +e: Nat, +q: Nat, +w: Nat, +he: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, +e18: {Nu.n18() == 1n+e : Nat}, +eq: {q == Lk.Pages.half(e) : Nat}, +sm: Pr.Small(rt), +fr: {Nat.is_le(So.Bodies.room(Oj.Obj.bs(rt)), q) == True{} : Bool},
  +ew: {w == Pt.Heads() : Nat}, +hw: {N.fits(Nu.n16(), w) == True{} : Bool}, +wq: {Nat.is_le(w, q) == True{} : Bool}, +hq: {Nat.is_le(Nu.n5000(), q) == True{} : Bool}, +hy: {N.fits(Nu.n26(), Nat.add(Pg.Form.size.defs(ds), q)) == True{} : Bool}, h: O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, k, ss, g => Wp.The.obj(0n, ds, g), y => q => Same(ds, y))) -> {Lk.Linked.fits(Bui.Walk.linked(k, rt)) == True{} : Bool}:
  (+qs, +x) = h
  +ps = Wb.Items.parts(qs, Nil{})
  +o = {E.ok.once(~Ob.Obj, ~Bui.Obj.homes, qs, ss, g => Wp.The.obj(0n, ds, g), walk.items(ds, ss, k, qs, x)) : E.Once(Ob.Obj, qs)}
  +a = {It.all(qs, ds, ss, walk.items(ds, ss, k, qs, x)) : It.All(ds, qs)}
  %Equal.sym(Lk.Linked, Bui.Walk.linked(k, rt), Nb.Parts.linked(rt, ps), Wb.linked.same(k, rt, qs, ss, g => Wp.The.obj(0n, ds, g), y => q => Same(ds, y), x)) : {Lk.Linked.fits(_) == True{} : Bool}
  items.fit(rt, ds, qs, e, q, w, o, a, he, e18, eq, sm, fr, ew, hw, wq, hq, hy, It.fit(ds, qs, o, a))

# The module
# ----------

def Homes(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> List<&2, Nt.Home>:
  Wp.Start.homes(rt, Bd.Known.of(~Tune.limits(), 0n, ds))

# rt with the functions that start the book ds
def Start(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> Ob.Obj:
  Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))))

def Walk(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> Wk.Walk<Bd.Book, Ob.Obj>:
  Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), Homes(rt, ds), Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)})

# the module of the book is that of what the walk links
def module.is(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, e: {Lk.Linked.module(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> {Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}:
  +kn = Bd.Known.of(~Tune.limits(), 0n, ds)
  +t = Bd.Defs.of(ds)
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Bui.Book.module(rt, t, kn), Lk.Linked.module(Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, t, Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn)), Nil{}), Bd.Book{t, kn}), Lk.Runtime.with(rt, Bd.Start.funs(kn)))), Wp.book.same(rt, t, kn)) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(kn), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), kn)), P.start.same(~Tune.limits(), kn)) : {Lk.Linked.module(Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, t, Ob.Obj.homes(Lk.Runtime.with(rt, _), Nil{}), Bd.Book{t, kn}), Lk.Runtime.with(rt, _))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(List<&2, Nt.Home>, Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), kn))), Nil{}), Wp.Start.homes(rt, kn), Wp.homes.is(rt, kn)) : {Lk.Linked.module(Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, t, _, Bd.Book{t, kn}), Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), kn))))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  e

def walked(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, Walk(rt, ds), Homes(rt, ds), g => Wp.The.obj(0n, ds, g), y => q => Same(ds, y)):
  %Wp.obj.is(0n, ds) : O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, Walk(rt, ds), Homes(rt, ds), g => _(g), y => q => Same(ds, y))
  Wb.defs.walk(Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds), Homes(rt, ds))

# the program of the book ds fits, when the runtime with its start is small. e: 17
def book.fit(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +e: Nat, +w: Nat, +he: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, +e18: {Nu.n18() == 1n+e : Nat}, +e17: {Nu.n17() == e : Nat}, +ew: {w == Pt.Heads() : Nat}, +hw: {N.fits(Nu.n16(), w) == True{} : Bool}, +hq: {Nat.is_le(Nu.n5000(), Lk.Pages.half(e)) == True{} : Bool}, +hy: {N.fits(Nu.n26(), Nat.add(Pg.Form.size.defs(ds), Lk.Pages.half(e))) == True{} : Bool}, +sm: Pr.Small(Start(rt, ds))) ->
  {Lk.Linked.fits(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds))) == True{} : Bool}:
  walk.fit(Start(rt, ds), ds, Homes(rt, ds), Walk(rt, ds), e, Lk.Pages.half(e), w, he, e18, {==}, sm,
    half.le(e, So.Bodies.room(Oj.Obj.bs(Start(rt, ds))), he, (%e17 : {N.fits(_, So.Bodies.room(Oj.Obj.bs(Start(rt, ds)))) == True{} : Bool}; Pr.small.room(Start(rt, ds), sm))), ew, hw,
    half.le(e, w, he, (%e17 : {N.fits(_, w) == True{} : Bool}; N.fits.more(Nu.n16(), 1n, w, hw))), hq, hy, walked(rt, ds))

# the bytes of its module
def Bytes(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Lk.Linked.bytes(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds)))

# rs: the functions of the runtime, which no checker should evaluate. a: the most nodes, which
# with 2^17 for the runtime are less than 2^26
def module.of(+a: U32, +rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +h: {Ss.Few(Oj.Funs.put(rs)) == True{} : Bool}, +m: {Ss.Small(Sm.Funs.most(Oj.Funs.put(rs))) == True{} : Bool}, +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(a)) == True{} : Bool}, c: {H32.carry(a, 131072) == False{} : Bool}, l: {U32.is_lt(U32.add(a, 131072), 67108864) == True{} : Bool}) ->
  {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)) == Some{Bytes(Ob.Obj.of(rs), ds)} : Maybe<&2, List<&2, Word(8n)>>}:
  +rt = Ob.Obj.of(rs)
  +kn = Bd.Known.of(~Tune.limits(), 0n, ds)
  module.is(rt, ds, Bytes(rt, ds), Ss.module.bytes(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds)),
    book.fit(rt, ds, Nu.n17(), Pt.Heads(), {==}, {==}, {==}, {==}, heads.fit(), big.some(Nu.n17(), 131072, 5000, {==}, {==}, {==}), big.fits(Pg.Form.size.defs(ds), Nu.n17(), a, 131072, {==}, few, c, l),
      (%P.start.same(~Tune.limits(), kn) : Pr.Small(Lk.Runtime.with(rt, _)); runtime(rs, ds, h, m)))))

# LAW
def Bup.module.plain(ds, few):
  (Bytes(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), ds), module.of(66846720, Rt.Runtime.funs(~Tune.layout()), ds, Ss.runtime.few(), Pr.runtime.small(), few, {==}, {==}))

# so has one of up to 2^26 - 2^17 nodes, less one
def module.wide(+ds: List<&2, Bk.Def>, few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(66977791)) == True{} : Bool}) -> &w: List<&2, Word(8n)> -> {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}:
  (Bytes(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), ds), module.of(66977791, Rt.Runtime.funs(~Tune.layout()), ds, Ss.runtime.few(), Pr.runtime.small(), few, {==}, {==}))
