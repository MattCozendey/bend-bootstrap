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
import ../../shared/proofs/access.bend as A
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

# the program of rt and ps fits (plain_fits.bend)
def program(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +s: Nat, +q: Nat, +w: Nat, +new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool},
  +lab: {Nat.is_le(Nat.mul(8n, Lb.Len(Lk.Labels.others(Lk.Linked.labels(Nb.Parts.linked(rt, ps))))), Nat.add(Nat.mul(8n, Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt))), Nat.add(56n, s))) == True{} : Bool},
  +f1: {Nat.is_le(Sz.Load(ps), Nat.mul(64n, s)) == True{} : Bool}, +f2: {Nat.is_le(Nat.mul(2n, Sz.Count(ps)), s) == True{} : Bool}, +f4: {Nat.is_le(Na.Names(ps), Nat.mul(2n, s)) == True{} : Bool}, +f5: It.Lows(ps), +f6: Na.Defs(ps), +fk: {Nat.is_le(Sz.Large(Sz.Load(ps)), Nat.add(q, q)) == True{} : Bool},
  +r1: {Nat.is_le(Lk.Obj.count(rt), 255n) == True{} : Bool}, +r2: {Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt)), 127n) == True{} : Bool}, +r3: Pt.Lows(rt), +fr: {Nat.is_le(So.Bodies.room(Oj.Obj.bs(rt)), q) == True{} : Bool}, +ew: {w == Pt.Heads() : Nat}, +hw: {N.fits(16n, w) == True{} : Bool}, +wq: {Nat.is_le(w, q) == True{} : Bool}, +hq: {Nat.is_le(5000n, q) == True{} : Bool}, +hv: {Nat.is_le(Pf.More(Fo.Few(Sz.Count(ps)), Sz.Count(ps)), Nat.mul(144n, q)) == True{} : Bool}, +hy: {N.fits(26n, Nat.add(s, q)) == True{} : Bool}) ->
  {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}:
  +l = Nb.Parts.linked(rt, ps)
  +d = Lk.Pages.depth()
  +c27 = Pt.count.fits(Sz.Count(ps), s, q, f2, hy)
  +ec = {(+es = Nb.Parts.edits(ps); +m = Lk.Linked.edited(Lk.Linked.empty(), rt, es); %Equal.sym(Lk.Linked, Nb.Parts.linked(rt, ps), Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), m, es, Lk.Pages.depth())), Mk.parts(rt, ps)) : {Lk.Linked.count(_) == Sz.Count(ps) : Nat}; Equal.trans(Nat, Lk.Linked.count(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), m, es, Lk.Pages.depth()))), Lk.Linked.count(m), Sz.Count(ps), Nw.step.count(Lk.Linked.empty(), m, es, Lk.Pages.depth()), edited.count(rt, ps))) : {Lk.Linked.count(Nb.Parts.linked(rt, ps)) == Sz.Count(ps) : Nat}}
  +p = {Nw.paged.few(rt, ps, new, (%Equal.sym(Nat, Lk.Linked.count(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))), Sz.Count(ps), edited.count(rt, ps)) : {N.fits(27n, _) == True{} : Bool}; c27)) : St.Paged(d, St.Homes.of(ps), l)}
  +tl = Ml.linked.tail(l)
  Pt.tests(d, l, rt, ps, s, q, w, Hs.deep(), {==}, tl, Kn.runtime.is(rt, ps), ec, lab, new, p, f1, f2, f4, f5, f6, fk, r1, r2, r3, fr, ew, hw, wq, hq, (%Equal.sym(Nat, Lk.Linked.count(l), Sz.Count(ps), ec) : {Nat.is_le(Pf.More(Fo.Few(_), _), Nat.mul(144n, q)) == True{} : Bool}; hv), hy,
    W.facts(d, St.Homes.of(ps), l, G.edits.is(Nb.Parts.edits(ps), Nil{}, Unit{}), Hs.deep(), W.few.at(d, l, {==}, Pf.wide(l, (%Equal.sym(Nat, Lk.Linked.count(l), Sz.Count(ps), ec) : {N.fits(27n, _) == True{} : Bool}; c27))), tl, p))

# The numbers
# -----------

# what fits in e bits is at most 2^e. The exponent is a variable here: with 17 no checker
# compares two powers without counting up to them
def half.le(+e: Nat, +x: Nat, +he: {Nat.is_le(1n+e, 32n) == True{} : Bool}, h: {N.fits(e, x) == True{} : Bool}) -> {Nat.is_le(x, Lk.Pages.half(e)) == True{} : Bool}:
  %Equal.sym(Nat, Lk.Pages.half(e), R.Two(e), R.half.two(e, he)) : {Nat.is_le(x, _) == True{} : Bool}
  K.lt.weak(x, R.Two(e), W.fits.two(e, x, h))

def big.some(+e: Nat, +u: U32, +v: U32, +eu: {U32.shln(1, e) == u : U32}, +ev: {U32.to_nat(v) == 5000n : Nat}, h: {U32.is_le(v, u) == True{} : Bool}) -> {Nat.is_le(5000n, Lk.Pages.half(e)) == True{} : Bool}:
  %Equal.sym(Nat, Lk.Pages.half(e), U32.to_nat(u), Equal.cong(U32, Nat, t => U32.to_nat(t), U32.shln(1, e), u, eu)) : {Nat.is_le(5000n, _) == True{} : Bool}
  %ev : {Nat.is_le(_, U32.to_nat(u)) == True{} : Bool}
  Q.le.nat(v, u, h)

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
  Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))))

def Walk(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> Bui.Walk<Bd.Book>:
  Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Defs.of(ds), Homes(rt, ds), Bd.Book{Bd.Defs.of(ds), Bd.Known.of(0n, ds)})

# the program of the book ds fits, when the runtime with its start is small. e: 17
def book.fit(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +e: Nat, +w: Nat, +he: {Nat.is_le(1n+e, 32n) == True{} : Bool}, +e18: {18n == 1n+e : Nat}, +e17: {17n == e : Nat}, +ew: {w == Pt.Heads() : Nat}, +hw: {N.fits(16n, w) == True{} : Bool}, +hq: {Nat.is_le(5000n, Lk.Pages.half(e)) == True{} : Bool}, +hy: {N.fits(26n, Nat.add(Pg.Form.size.defs(ds), Lk.Pages.half(e))) == True{} : Bool}, +sm: Pr.Small(Start(rt, ds))) ->
  {Lk.Linked.fits(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds))) == True{} : Bool}:
  {\{Tuple: +qs => +x => (+ps = Wb.Items.parts(qs, Nil{}); +o = {E.ok.once(qs, Homes(rt, ds), g => Wp.The.obj(0n, ds, g), walk.items(ds, Homes(rt, ds), Walk(rt, ds), qs, x)) : E.Once(qs)}; +a = {It.all(qs, ds, Homes(rt, ds), walk.items(ds, Homes(rt, ds), Walk(rt, ds), qs, x)) : It.All(ds, qs)}; %Equal.sym(Lk.Linked, Bui.Walk.linked(Walk(rt, ds), Start(rt, ds)), Nb.Parts.linked(Start(rt, ds), ps), Wb.linked.same(Walk(rt, ds), Start(rt, ds), qs, Homes(rt, ds), g => Wp.The.obj(0n, ds, g), y => q2 => Same(ds, y), x)) : {Lk.Linked.fits(_) == True{} : Bool}; +ps2 = Wb.Items.parts(qs, Nil{}); +s = Pg.Form.size.defs(ds); +f1 = It.fit.load(ds, ps2, It.fit(ds, qs, o, a)); program(Start(rt, ds), ps2, s, Lk.Pages.half(e), w, Wm.parts.once(qs, Start(rt, ds), o), Pd.others(Start(rt, ds), ds, qs, a), f1, It.fit.count(ds, ps2, It.fit(ds, qs, o, a)), It.fit.names(ds, ps2, It.fit(ds, qs, o, a)), It.fit.lows(ds, ps2, It.fit(ds, qs, o, a)), It.fit.defs(ds, ps2, It.fit(ds, qs, o, a)), (%Equal.sym(Nat, Lk.Pages.half(e), Lk.Pages.half(e), {==}) : {Nat.is_le(Sz.Large(Sz.Load(ps2)), Nat.add(_, _)) == True{} : Bool}; (%Equal.sym(Nat, Lk.Pages.half(e), R.Two(e), R.half.two(e, he)) : {Nat.is_le(Sz.Large(Sz.Load(ps2)), Nat.add(_, _)) == True{} : Bool}; %R.two.step(e) : {Nat.is_le(Sz.Large(Sz.Load(ps2)), _) == True{} : Bool}; K.lt.weak(Sz.Large(Sz.Load(ps2)), R.Two(1n+e), W.fits.two(1n+e, Sz.Large(Sz.Load(ps2)), (%e18 : {N.fits(_, Sz.Large(Sz.Load(ps2))) == True{} : Bool}; Pf.halved.fits(14n, 18n, Sz.Load(ps2), Pt.fits.up(6n, 26n, Sz.Load(ps2), s, K.le.trans(Sz.Load(ps2), Nat.mul(64n, s), Q.times2(6n, s), f1, Pf.sixty.up(s)), N.fits.add(26n, s, Lk.Pages.half(e), hy)))))))), Pr.small.count(Start(rt, ds), sm), Pr.small.labs(Start(rt, ds), sm), Pr.small.low(Start(rt, ds), sm), half.le(e, So.Bodies.room(Oj.Obj.bs(Start(rt, ds))), he, (%e17 : {N.fits(_, So.Bodies.room(Oj.Obj.bs(Start(rt, ds)))) == True{} : Bool}; Pr.small.room(Start(rt, ds), sm))), ew, hw, half.le(e, w, he, (%e17 : {N.fits(_, w) == True{} : Bool}; N.fits.more(16n, 1n, w, hw))), hq, By.bool.of(Fo.Few(Sz.Count(ps2)), b => {Nat.is_le(Pf.More(b, Sz.Count(ps2)), Nat.mul(144n, Lk.Pages.half(e))) == True{} : Bool}, eb => (+w2 = {K.lt.weak(Sz.Count(ps2), R.Two(4n+e), W.fits.two(4n+e, Sz.Count(ps2), (%Equal.cong(Nat, Nat, k2 => 3n+k2, 18n, 1n+e, e18) : {N.fits(_, Sz.Count(ps2)) == True{} : Bool}; Fo.few.bits(Sz.Count(ps2), Pt.count.fits(Sz.Count(ps2), s, Lk.Pages.half(e), It.fit.count(ds, ps2, It.fit(ds, qs, o, a)), hy), eb)))) : {Nat.is_le(Sz.Count(ps2), R.Two(4n+e)) == True{} : Bool}}; +m = {(%Equal.sym(Nat, Nat.mul(16n, R.Two(e)), Q.times2(e, 16n), A.mul.times2(e, 16n)) : {Nat.is_le(Sz.Count(ps2), _) == True{} : Bool}; w2) : {Nat.is_le(Sz.Count(ps2), Nat.mul(16n, R.Two(e))) == True{} : Bool}}; +d = {Equal.trans(Nat, Lk.Pages.half(e), Lk.Pages.half(e), R.Two(e), {==}, R.half.two(e, he)) : {Lk.Pages.half(e) == R.Two(e) : Nat}}; L.le([Sz.Count(ps2), Lk.Pages.half(e)], [L.W{9n, L.V{0n}, L.M{16n, L.V{1n}}}], L.M{9n, L.V{0n}}, L.M{144n, L.V{1n}}, ((%Equal.sym(Nat, Lk.Pages.half(e), R.Two(e), d) : {Nat.is_le(Sz.Count(ps2), Nat.mul(16n, _)) == True{} : Bool}; m), {==}))), eb => K.le.of_zero(Nat.mul(144n, Lk.Pages.half(e)))), hy)); \{}} : @h2: O.Walked(Bd.Book, Walk(rt, ds), Homes(rt, ds), g2 => Wp.The.obj(0n, ds, g2), y2 => q3 => Same(ds, y2)) -> {Lk.Linked.fits(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds))) == True{} : Bool}}((%Wp.obj.is(0n, ds) : O.Walked(Bd.Book, Walk(rt, ds), Homes(rt, ds), g3 => _(g3), y3 => q => Same(ds, y3)); Wb.defs.walk(Bd.Defs.of(ds), Bd.Known.of(0n, ds), Homes(rt, ds))))

# the bytes of its module
def Bytes(+rt: Ob.Obj, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Lk.Linked.bytes(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds)))

# rs: the functions of the runtime, which no checker should evaluate. a: the most nodes, which
# with 2^17 for the runtime are less than 2^26
def module.of(+a: U32, +rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +h: {Ss.Few(Oj.Funs.put(rs)) == True{} : Bool}, +m: {Ss.Small(Sm.Funs.most(Oj.Funs.put(rs))) == True{} : Bool}, +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(a)) == True{} : Bool}, c: {H32.carry(a, 131072) == False{} : Bool}, l: {U32.is_lt(U32.add(a, 131072), 67108864) == True{} : Bool}) ->
  {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == Some{Bytes(Ob.Obj.of(rs), ds)} : Maybe<&2, List<&2, Word(8n)>>}:
  +rt = Ob.Obj.of(rs)
  +kn = Bd.Known.of(0n, ds)
  +kn3 = Bd.Known.of(0n, ds)
  +t2 = Bd.Defs.of(ds)
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Bui.Book.module(rt, t2, kn3), Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn3)), Nil{}), Bd.Book{t2, kn3}), Lk.Runtime.with(rt, Bd.Start.funs(kn3)))), Wp.book.same(rt, t2, kn3)) : {_ == Some{Bytes(rt, ds)} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(kn3), Sl.Home.funs(Bp.Start.blocks(kn3)), Wp.start.same(kn3)) : {Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, Ob.Obj.homes(Lk.Runtime.with(rt, _), Nil{}), Bd.Book{t2, kn3}), Lk.Runtime.with(rt, _))) == Some{Bytes(rt, ds)} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(List<&2, Nt.Home>, Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(kn3))), Nil{}), Wp.Start.homes(rt, kn3), Wp.homes.is(rt, kn3)) : {Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, _, Bd.Book{t2, kn3}), Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(kn3))))) == Some{Bytes(rt, ds)} : Maybe<&2, List<&2, Word(8n)>>}
  Ss.module.bytes(Bui.Walk.linked(Walk(rt, ds), Start(rt, ds)), book.fit(rt, ds, 17n, Pt.Heads(), {==}, {==}, {==}, {==}, {==}, big.some(17n, 131072, 5000, {==}, {==}, {==}), (+x = U32.to_nat(a); +b = U32.to_nat(131072); %Equal.sym(Nat, Lk.Pages.half(17n), b, Equal.cong(U32, Nat, t => U32.to_nat(t), U32.shln(1, 17n), 131072, {==})) : {N.fits(26n, Nat.add(Pg.Form.size.defs(ds), _)) == True{} : Bool}; N.fits.le(26n, Nat.add(Pg.Form.size.defs(ds), b), Nat.add(x, b), (%K.add.comm(b, Pg.Form.size.defs(ds)) : {Nat.is_le(_, Nat.add(x, b)) == True{} : Bool}; (%K.add.comm(b, x) : {Nat.is_le(Nat.add(b, Pg.Form.size.defs(ds)), _) == True{} : Bool}; K.le.mono(b, Pg.Form.size.defs(ds), x, few))), (%Equal.sym(Nat, Nat.add(x, b), U32.to_nat(U32.add(a, 131072)), Gn.lit.add(a, 131072, c)) : {N.fits(26n, _) == True{} : Bool}; Lo.lt.few(U32.add(a, 131072), l)))), (%Wp.start.same(kn) : Pr.Small(Lk.Runtime.with(rt, _)); (+kn2 = Bd.Known.of(0n, ds); +ns = {Nm.Trie.empty{} : Nm.Trie<Fc.Info>}; +g = Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), Bd.Known.sigs(kn2)); %Ws.with.made(rs, Bd.Start.funs(kn2)) : Pr.Small(_); Pr.both(Oj.Funs.put(rs), Pr.Start.of(ns, g), h, m, Pr.start.little(ns, g))))))

# LAW
def Bup.module.plain(ds, few):
  (Bytes(Ob.Obj.of(Rt.Runtime.funs()), ds), module.of(66846720, Rt.Runtime.funs(), ds, Ss.runtime.few(), Pr.runtime.small(), few, {==}, {==}))

# so has one of up to 2^26 - 2^17 nodes, less one
def module.wide(+ds: List<&2, Bk.Def>, few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(66977791)) == True{} : Bool}) -> &w: List<&2, Word(8n)> -> {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}:
  (Bytes(Ob.Obj.of(Rt.Runtime.funs()), ds), module.of(66977791, Rt.Runtime.funs(), ds, Ss.runtime.few(), Pr.runtime.small(), few, {==}, {==}))
