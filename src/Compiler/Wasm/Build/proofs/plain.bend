# Build: the module of the plain code
# ===================================
#
# A book of at most 2^26 - 2^18 nodes has a module when the optimizer has no fuel. The walk
# finds homes with plain objects (plain_items.bend), the runtime is small (plain_rt.bend), and
# such a program fits (plain_fits.bend).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as H32
import ../../../Face/impl.bend as Fc
import ../../../Names/impl.bend as Nm
import ../../../Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as L
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_num.bend as Gn
import ../../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_reg.bend as G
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
import ../../../Build/impl.bend as Bd
import ../../../Build/program.bend as Bp
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status.bend as Ss
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_ok.bend as O
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./walk_same.bend as Wm
import ./walk_sound.bend as Ws
import ./plain_form.bend as Pf
import ./plain_size.bend as Sz
import ./plain_names.bend as Na
import ./plain_walk.bend as Wa
import ./plain_items.bend as It
import ./plain_rt.bend as Pr
import ./plain_distinct.bend as Pd
import ./plain_fits.bend as Pt
# the proofs of the laws below weight, few and start: nothing else imports them
import ../../Flat/proofs/bytes_real.bend as Fw1
import ../../Flat/proofs/weight_sides.bend as Fw2
import ../../../Flat/proofs/weight_trim.bend as Fw3
import ../../../Flat/proofs/weight_wait.bend as Fw4
import ../../../Flat/proofs/weight_arg.bend as Fw5
import ../../../Flat/proofs/weight_mat.bend as Fw6
import ../../../Flat/proofs/weight_unit.bend as Fw7
import ../../../Flat/proofs/weight_lam.bend as Fw8
import ../../../Flat/proofs/weight_prj.bend as Fw9
import ../../../Flat/proofs/weight_one.bend as Fw10
import ../../../Flat/proofs/weight_two.bend as Fw11
import ../../../Flat/proofs/weight_let.bend as Fw12
import ../../../Flat/proofs/weight_tup.bend as Fw13
import ../../../Flat/proofs/weight_lift.bend as Fw14
import ../../../Flat/proofs/weight_run.bend as Fw15
import ../../Flat/proofs/few.bend as Few
import ../../Flat/proofs/start.bend as Fst
import ../../Flat/proofs/weight_def.bend as Wd
import ../impl.bend as Bui
import ../program.bend as Bup
import ./status_sums.bend as Su
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/double.bend as Dou
import ../../Emit/impl.bend as Imp
import ./status_fits.bend as Sta
import ../../shared/proofs/access.bend as Acc
import ../../Link/proofs/num_first.bend as Num
import ../../Link/proofs/num_labels.bend as Num2
import ../../Flat/proofs/few_keys.bend as Few2
import ./plain_labs.bend as Pla
import ../../Link/proofs/num_sorted.bend as Num3
import ../../Link/proofs/num_order.bend as Num4
import ./status_labs.bend as Sta2
import ../../../Spirv/Build/proofs/terms.bend as Te

# A program
# ---------

def edits.count(ps: List<&2, Nb.Part>, +n: Nat) -> {Lk.Edits.count(Nb.Parts.edits(ps), n) == Nat.add(n, Sz.Count(ps)) : Nat}:
  match ps:
    case Nil{}:
      Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n))
    case Con{Nb.Part{_, +o}, +rest}:
      +c = Lk.Obj.count(o)
      %K.add.assoc(n, c, Sz.Count(rest)) : {Lk.Edits.count(Nb.Parts.edits(rest), Nat.sub(Nat.add(n, c), 0n)) == _ : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.add(n, c), 0n), Nat.add(n, c), K.sub.zero(Nat.add(n, c))) : {Lk.Edits.count(Nb.Parts.edits(rest), _) == Nat.add(Nat.add(n, c), Sz.Count(rest)) : Nat}
      edits.count(rest, Nat.add(n, c))

def edited.count(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Lk.Linked.count(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))) == Sz.Count(ps) : Nat}:
  edits.count(ps, 0n)

# The numbers
# -----------

# what fits in e bits is at most 2^e. The exponent is a variable here: with 17 no checker
# compares two powers without counting up to them
def half.le(+e: Nat, +x: Nat, +he: K.Yes(Nat.is_le(1n+e, 32n)), h: K.Yes(N.fits(e, x))) -> K.Yes(Nat.is_le(x, Lk.Pages.half(e))):
  %Equal.sym(Nat, Lk.Pages.half(e), R.Two(e), R.half.two(e, he)) : K.Yes(Nat.is_le(x, _))
  K.lt.weak(x, R.Two(e), W.fits.two(e, x, h))

# what a walk of the book has: its state is the book
def Same(+ds: List<&2, Bk.Def>, y: Bd.Book) -> Data:
  {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(0n, ds)} : Bd.Book}

def walk.items(+ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, +k: Bui.Walk<Bd.Book>, +qs: Wa.Qs(), x: O.Ended(Bd.Book, k, ss, g => Wp.The.obj(0n, ds, g), y => q => Same(ds, y), qs)) -> S.Items.ok(qs, ss, g => Wp.The.obj(0n, ds, g)):
  Wp.facts.items(qs, ss, g => Wp.The.obj(0n, ds, g), Wp.walk.facts(k, ss, g => Wp.The.obj(0n, ds, g), y => q => Same(ds, y), qs, x))

# The module
# ----------

def Homes(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> List<&2, Nt.Home>:
  Wp.Start.homes(rt, Bd.Known.of(0n, ds))

# rt with the functions that start the book ds
def Start(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> Ob.Obj:
  Lk.Runtime.with(rt, Te.funs.blocks(ds))

def Walk(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> Bui.Walk<Bd.Book>:
  Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Defs.of(ds), Homes(rt, ds), Bd.Book{Bd.Defs.of(ds), Bd.Known.of(0n, ds)})

# the program of the book ds fits, when the runtime with its start is small. e: 17
def book.fit(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +e: Nat, +w: Nat, +he: K.Yes(Nat.is_le(1n+e, 32n)), +e18: {18n == 1n+e : Nat}, +e17: {17n == e : Nat}, +ew: {w == Pt.Heads() : Nat}, +hw: K.Yes(N.fits(16n, w)), +hq: K.Yes(Nat.is_le(5000n, Lk.Pages.half(e))), +hy: K.Yes(N.fits(26n, Nat.add(Pg.Form.size.defs(ds), Lk.Pages.half(e)))), +sm: Pr.Small(Start(rt, ds))) ->
  K.Yes(Lk.Linked.fits(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds)))):
  -t11 = Bui.Walk.linked(Walk(rt, ds), Start(rt, ds))
  +t9 = Lk.Linked.empty()
  {\{Tuple: +qs => +x => (+t8 = Wb.Items.parts(qs, Nil{}); (+t7 = walk.items(ds, Homes(rt, ds), Walk(rt, ds), qs, x); (+ps = t8; +o = {E.ok.once(qs, Homes(rt, ds), g => Wp.The.obj(0n, ds, g), t7) : E.Once(qs)}; +a = {It.all(qs, ds, Homes(rt, ds), t7) : It.All(ds, qs)}; +t1 = It.fit(ds, qs, o, a); %Equal.sym(Lk.Linked, t11, Nb.Parts.linked(Start(rt, ds), ps), Wb.linked.same(Walk(rt, ds), Start(rt, ds), qs, Homes(rt, ds), g => Wp.The.obj(0n, ds, g), y => q2 => Same(ds, y), x)) : K.Yes(Lk.Linked.fits(_)); +ps2 = t8; +t4 = Nb.Parts.linked(Start(rt, ds), ps2); +s = Pg.Form.size.defs(ds); +t2 = Pt.count.fits(Sz.Count(ps2), s, Lk.Pages.half(e), It.fit.count(ds, ps2, t1), hy); +f1 = It.fit.load(ds, ps2, t1); (+l = t4; +d2 = Lk.Pages.depth(); +c27 = t2; +ec = {(+es = Nb.Parts.edits(ps2); +m2 = Lk.Linked.edited(t9, Start(rt, ds), es); -t3 = Lk.Step.linked(Lk.Step.on(t9, m2, es, Lk.Pages.depth())); %Equal.sym(Lk.Linked, t4, t3, Mk.parts(Start(rt, ds), ps2)) : {Lk.Linked.count(_) == Sz.Count(ps2) : Nat}; (%edited.count(Start(rt, ds), ps2) : {Lk.Linked.count(t3) == _ : Nat}; Nw.step.count(t9, m2, es, Lk.Pages.depth()))) : {Lk.Linked.count(t4) == Sz.Count(ps2) : Nat}}; +p = {Nw.paged.few(Start(rt, ds), ps2, Wm.parts.once(qs, Start(rt, ds), o), (%Equal.sym(Nat, Lk.Linked.count(Lk.Linked.edited(t9, Start(rt, ds), Nb.Parts.edits(ps2))), Sz.Count(ps2), edited.count(Start(rt, ds), ps2)) : K.Yes(N.fits(27n, _)); c27)) : St.Paged(d2, St.Homes.of(ps2), l)}; +tl = Ml.linked.tail(l); Pt.tests(d2, l, Start(rt, ds), ps2, s, Lk.Pages.half(e), w, Hs.deep(), {==}, tl, Kn.runtime.is(Start(rt, ds), ps2), ec, (+ps = t8; +t10 = Num.Parts.ops(ps, Nil{}); +os = Num.Program.ops(Start(rt, ds), ps); +js = Lk.Labels.others(Num2.Run(os)); +tr = Lk.Obj.labels(Start(rt, ds)); +t6 = Num2.Of(Num2.More(tr, Nil{})); +pre = t6; +ls = Pd.Longs(ds); -t5 = Nat.add(Sc.Trie.count(Ob.Place, tr), Nat.add(7n, Sd.Names.len(ls))); +ys = Few2.Pre(ls); +zs = Few2.Cat(Num2.Of(Num2.More(Lk.Obj.labels(Start(rt, ds)), Nil{})), Few2.Pre(Pd.Longs(ds))); wp = Pd.parts.within(ps, Nil{}, pre, ys, Pd.items.keys(qs, ds, Nil{}, a, Unit{}), Unit{}); wo = {(%Equal.sym(Num2.Names(), Num2.Of(os), Few2.Cat(pre, Num2.Of(t10)), Pd.more.of(tr, t10)) : Pla.Within(_, zs); Pd.within.cat(pre, Num2.Of(t10), zs, Pd.within.cat.l(pre, pre, ys, Pd.within.self(pre)), wp)) : Pla.Within(Num2.Of(os), zs)}; wj = Pd.within.trans(js, Num2.Of(os), zs, Pla.others.here(js, os, Num3.self.all(~Num2.Name(), ~Lk.Name.cmp, ~Num4.name.flip, ~Num4.name.trans, ~Num4.name.refl, js, Num2.others.is(os))), wo); pg = Pla.pigeon(js, zs, Num2.others.is(os), wj); ez = Equal.trans(Nat, Sd.Names.len(zs), Nat.add(Sd.Names.len(pre), Sd.Names.len(ys)), t5, Pd.cat.len(pre, ys), (%Equal.sym(Nat, Sd.Names.len(pre), Sc.Trie.count(Ob.Place, tr), (%K.add.zero(Sc.Trie.count(Ob.Place, tr)) : {Sd.Names.len(t6) == _ : Nat}; %Sta2.ops.len(tr, Nil{}) : {Sd.Names.len(t6) == _ : Nat}; Pla.of.len(Num2.More(tr, Nil{})))) : {Nat.add(_, Sd.Names.len(ys)) == t5 : Nat}; Equal.cong(Nat, Nat, m => Nat.add(Sc.Trie.count(Ob.Place, tr), m), Sd.Names.len(ys), Nat.add(7n, Sd.Names.len(ls)), Pd.cat.len(Few2.Fixed(), ls)))); %Equal.sym(Lk.Labels, Lk.Linked.labels(Nb.Parts.linked(Start(rt, ds), ps)), Num2.Run(os), Num.first.labels(Start(rt, ds), ps)) : K.Yes(Nat.is_le(Nat.mul(8n, Sd.Names.len(Lk.Labels.others(_))), Nat.add(Nat.mul(8n, Sc.Trie.count(Ob.Place, tr)), Nat.add(56n, Pg.Form.size.defs(ds))))); L.le([Sd.Names.len(js), Sc.Trie.count(Ob.Place, tr), Sd.Names.len(ls), Few2.Cost(ls), Pg.Form.size.defs(ds)], [L.W{8n, L.V{0n}, L.P{L.V{1n}, L.P{L.C{7n}, L.V{2n}}}}, L.F{L.M{8n, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], L.M{8n, L.V{0n}}, L.P{L.M{8n, L.V{1n}}, L.P{L.C{56n}, L.V{4n}}}, ((%ez : K.Yes(Nat.is_le(Sd.Names.len(js), _)); pg), (Pd.cost.len(ls), (Pd.longs.cost(ds), {==}))))), Wm.parts.once(qs, Start(rt, ds), o), p, f1, It.fit.count(ds, ps2, t1), It.fit.names(ds, ps2, t1), It.fit.lows(ds, ps2, t1), It.fit.defs(ds, ps2, t1), (%Equal.sym(Nat, Lk.Pages.half(e), Lk.Pages.half(e), {==}) : K.Yes(Nat.is_le(Sz.Large(Sz.Load(ps2)), Nat.add(_, _))); (%Equal.sym(Nat, Lk.Pages.half(e), R.Two(e), R.half.two(e, he)) : K.Yes(Nat.is_le(Sz.Large(Sz.Load(ps2)), Nat.add(_, _))); %R.two.step(e) : K.Yes(Nat.is_le(Sz.Large(Sz.Load(ps2)), _)); K.lt.weak(Sz.Large(Sz.Load(ps2)), R.Two(1n+e), W.fits.two(1n+e, Sz.Large(Sz.Load(ps2)), (%e18 : K.Yes(N.fits(_, Sz.Large(Sz.Load(ps2)))); Pf.halved.fits(14n, 18n, Sz.Load(ps2), Pt.fits.up(6n, 26n, Sz.Load(ps2), s, K.le.trans(Sz.Load(ps2), Nat.mul(64n, s), Q.times2(6n, s), f1, Pf.sixty.up(s)), N.fits.add(26n, s, Lk.Pages.half(e), hy)))))))), Pr.small.count(Start(rt, ds), sm), Pr.small.labs(Start(rt, ds), sm), Pr.small.low(Start(rt, ds), sm), half.le(e, So.Bodies.room(Oj.Obj.bs(Start(rt, ds))), he, (%e17 : K.Yes(N.fits(_, So.Bodies.room(Oj.Obj.bs(Start(rt, ds))))); Pr.small.room(Start(rt, ds), sm))), ew, hw, half.le(e, w, he, (%e17 : K.Yes(N.fits(_, w)); N.fits.more(16n, 1n, w, hw))), hq, (%Equal.sym(Nat, Lk.Linked.count(l), Sz.Count(ps2), ec) : K.Yes(Nat.is_le(Pf.More(Fo.Few(_), _), Nat.mul(144n, Lk.Pages.half(e)))); By.bool.of(Fo.Few(Sz.Count(ps2)), b => K.Yes(Nat.is_le(Pf.More(b, Sz.Count(ps2)), Nat.mul(144n, Lk.Pages.half(e)))), eb => (+w2 = {K.lt.weak(Sz.Count(ps2), R.Two(4n+e), W.fits.two(4n+e, Sz.Count(ps2), (%e18 : K.Yes(N.fits(3n+_, Sz.Count(ps2))); Fo.few.bits(Sz.Count(ps2), t2, eb)))) : K.Yes(Nat.is_le(Sz.Count(ps2), R.Two(4n+e)))}; +m = {(%Equal.sym(Nat, Nat.mul(16n, R.Two(e)), Q.times2(e, 16n), Dou.mul.times2(e, 16n)) : K.Yes(Nat.is_le(Sz.Count(ps2), _)); w2) : K.Yes(Nat.is_le(Sz.Count(ps2), Nat.mul(16n, R.Two(e))))}; +d = {Equal.trans(Nat, Lk.Pages.half(e), Lk.Pages.half(e), R.Two(e), {==}, R.half.two(e, he)) : {Lk.Pages.half(e) == R.Two(e) : Nat}}; L.le([Sz.Count(ps2), Lk.Pages.half(e)], [L.W{9n, L.V{0n}, L.M{16n, L.V{1n}}}], L.M{9n, L.V{0n}}, L.M{144n, L.V{1n}}, ((%Equal.sym(Nat, Lk.Pages.half(e), R.Two(e), d) : K.Yes(Nat.is_le(Sz.Count(ps2), Nat.mul(16n, _))); m), {==}))), eb => K.le.of_zero(Nat.mul(144n, Lk.Pages.half(e))))), hy, W.facts(d2, St.Homes.of(ps2), l, G.edits.is(Nb.Parts.edits(ps2), Nil{}, Unit{}), Hs.deep(), W.few.at(d2, l, {==}, Pf.wide(l, (%Equal.sym(Nat, Lk.Linked.count(l), Sz.Count(ps2), ec) : K.Yes(N.fits(27n, _)); c27))), tl, p)))))); \{}} : @h2: O.Walked(Bd.Book, Walk(rt, ds), Homes(rt, ds), g2 => Wp.The.obj(0n, ds, g2), y2 => q3 => Same(ds, y2)) -> K.Yes(Lk.Linked.fits(t11))}((%Wp.obj.is(0n, ds) : O.Walked(Bd.Book, Walk(rt, ds), Homes(rt, ds), g3 => _(g3), y3 => q => Same(ds, y3)); Wb.defs.walk(Bd.Defs.of(ds), Bd.Known.of(0n, ds), Homes(rt, ds))))

# the bytes of its module
def Bytes(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Lk.Linked.bytes(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds)))

# rs: the functions of the runtime, which no checker should evaluate. a: the most nodes, which
# with 2^17 for the runtime are less than 2^26
def module.of(+a: U32, +rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +h: K.Yes(Ss.Few(Oj.Funs.put(rs))), +m: K.Yes(Ss.Small(Sm.Funs.most(Oj.Funs.put(rs)))), +few: K.Yes(Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(a))), c: K.No(H32.carry(a, 131072)), l: K.Yes(U32.is_lt(U32.add(a, 131072), 67108864))) ->
  {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == Some{Bytes(Ob.Obj.of(rs), ds)} : Maybe<&2, List<&2, Word(8n)>>}:
  +rt = Ob.Obj.of(rs)
  +kn = Bd.Known.of(0n, ds)
  +kn3 = Bd.Known.of(0n, ds)
  -t1 = Sl.Home.funs(Bp.Start.blocks(kn3))
  +t2 = Bd.Defs.of(ds)
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Bui.Book.module(rt, t2, kn3), Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn3)), Nil{}), Bd.Book{t2, kn3}), Lk.Runtime.with(rt, Bd.Start.funs(kn3)))), Wp.book.same(rt, t2, kn3)) : {_ == Some{Bytes(rt, ds)} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(kn3), t1, Wp.start.same(kn3)) : {Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, Ob.Obj.homes(Lk.Runtime.with(rt, _), Nil{}), Bd.Book{t2, kn3}), Lk.Runtime.with(rt, _))) == Some{Bytes(rt, ds)} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(List<&2, Nt.Home>, Ob.Obj.homes(Lk.Runtime.with(rt, t1), Nil{}), Wp.Start.homes(rt, kn3), Wp.homes.is(rt, kn3)) : {Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, _, Bd.Book{t2, kn3}), Lk.Runtime.with(rt, t1))) == Some{Bytes(rt, ds)} : Maybe<&2, List<&2, Word(8n)>>}
  Ss.module.bytes(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds)), book.fit(rt, ds, 17n, Pt.Heads(), {==}, {==}, {==}, {==}, {==}, (%Equal.sym(U32, U32.shln(1, 17n), 131072, {==}) : K.Yes(Nat.is_le(5000n, U32.to_nat(_))); %{{==} : {U32.to_nat(5000) == 5000n : Nat}} : K.Yes(Nat.is_le(_, U32.to_nat(131072))); Q.le.nat(5000, 131072, {==})), (+x = U32.to_nat(a); +b = U32.to_nat(131072); %Equal.sym(U32, U32.shln(1, 17n), 131072, {==}) : K.Yes(N.fits(26n, Nat.add(Pg.Form.size.defs(ds), U32.to_nat(_)))); N.fits.le(26n, Nat.add(Pg.Form.size.defs(ds), b), Nat.add(x, b), (%K.add.comm(b, Pg.Form.size.defs(ds)) : K.Yes(Nat.is_le(_, Nat.add(x, b))); (%K.add.comm(b, x) : K.Yes(Nat.is_le(Nat.add(b, Pg.Form.size.defs(ds)), _)); K.le.mono(b, Pg.Form.size.defs(ds), x, few))), (%Equal.sym(Nat, Nat.add(x, b), U32.to_nat(U32.add(a, 131072)), Gn.lit.add(a, 131072, c)) : K.Yes(N.fits(26n, _)); Lo.lt.few(U32.add(a, 131072), l)))), (%Wp.start.same(kn) : Pr.Small(Lk.Runtime.with(rt, _)); (+kn2 = Bd.Known.of(0n, ds); +ns = {Nm.Trie.empty{} : Nm.Trie<Fc.Info>}; +g = Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), Bd.Known.sigs(kn2)); %Ws.with.made(rs, Bd.Start.funs(kn2)) : Pr.Small(_); Pr.both(Oj.Funs.put(rs), Pr.Start.of(ns, g), h, m, Pr.start.little(ns, g))))))

# LAW
def Bup.module.plain(ds, few):
  (Bytes(Ob.Obj.of(Rt.Runtime.funs()), ds), module.of(66846720, Rt.Runtime.funs(), ds, Ss.runtime.few(), Pr.runtime.small(), few, {==}, {==}))
