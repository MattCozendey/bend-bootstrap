# selection: the operations that make a cell
# ==========================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./valid.bend as Vd
import ./valid_head.bend as H
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ../../../Shared/proofs/lin.bend as L
import ./rt_kit.bend as Srt_kit
import ./valid_env.bend as Svalid_
import ./sim_row.bend as Ssim_ro
import ./sim_pair.bend as Ssim_pa
import ./terms.bend as Te

# The step of an operation
# ------------------------

# s is wrong, or m is some value v and s goes to f(v)
def Has(+bs: List<&2, Fl.Block>, +s: Fl.State, +m: Maybe<&2, Fl.Val>, +fine: Bool, -f: Fl.Val -> Fl.Step) -> Data:
  Gc.Alt({Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step}, Hp.Ex(Fl.Val, v => Gc.And({m == Some{v} : Maybe<&2, Fl.Val>}, Gc.And(K.Yes(fine), {Fl.State.step(bs, s) == f(v) : Fl.Step}))))

def has.step(m: Maybe<&2, Fl.Val>, b: Bool, +bs: List<&2, Fl.Block>, +s: Fl.State, -f: Fl.Val -> Fl.Step, e: {Fl.State.is_fine(s) == b : Bool}, g: {Fl.State.step.of(bs, s) == Fl.Step.with(m, f) : Fl.Step}) -> Has(bs, s, m, b, f):
  match m b:
    case Some{+v} True{}:
      Inr{(v, ({==}, ({==}, Sn.step.fine(bs, s, f(v), e, g))))}
    case Some{_} False{}:
      Inl{Sn.step.unfine(bs, s, e)}
    case None{} b0:
      Inl{Sw.step.bad(b0, bs, s, e, g)}

def with.op(-x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, -m: Maybe<&2, Fl.Val>, -b: Bool, -f: Fl.Val -> Fl.Step, -r: Nt.Res, o: Has(Ss.Fix.bs(x), s, m, b, f),
  go: @+v: Fl.Val -> {m == Some{v} : Maybe<&2, Fl.Val>} -> K.Yes(b) -> Ss.Ends(x, y, k, n, f(v), r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{fine, es}}}}:
      Sn.ends.go(x, y, k, n, s, f(v), r, r, es, {==}, go(v, ev, fine))

# two atoms that have values
def Both(+a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, w => Gc.And({a == Some{u} : Maybe<&2, Fl.Val>}, Gc.And({b == Some{w} : Maybe<&2, Fl.Val>}, {f(u, w) == Some{v} : Maybe<&2, Fl.Val>}))))

def both(a: Maybe<&2, Fl.Val>, b: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +v: Fl.Val, e: {Maybe.bind(&2, Fl.Val, Fl.Val, a, x => Maybe.bind(&2, Fl.Val, Fl.Val, b, y => f(x, y))) == Some{v} : Maybe<&2, Fl.Val>}) -> Both(a, b, f, v):
  match a b:
    case Some{+u} Some{+w}:
      (u, (w, ({==}, ({==}, e))))
    case Some{+u} None{}:
      K.none.some(Fl.Val, Both(a, b, f, v), v, e)
    case None{} +b0:
      K.none.some(Fl.Val, Both(a, b0, f, v), v, e)

def term.of(-m: Maybe<&2, Fl.Val>, +u: Fl.Val, e: {m == Some{u} : Maybe<&2, Fl.Val>}, h: K.Yes(Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.nil{})))) -> K.Yes(Fl.Val.is_term(u)):
  %e : K.Yes(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))
  h

# Pairs
# -----

def cell.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree,
  exps: {Ss.exps.state(h, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +all: Ss.Here.all(h, zs, ws), +shape: Hp.Cell.shape(t, ws), +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == Re.Tree.of(v) : Gc.Tree},
  +len: {List.length(&2, Nt.Wd, ws) == a : Nat}, good: K.Yes(Re.is_good.value(v)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), Nt.Ins.run(n, Nt.Ins.cell{t, es, Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  Sa.cell.use(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), t, es, Sn.code.gen(d, env, m, k), ls, h, Ss.Fix.fs(x), ws, zs, exps,
    Sh.cell(x, fine, h, Sa.at.live(x, Nat.add(a, room), env, k, m, ls, h, e, fs, at), t, ws, zs, all, shape, (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), a, len) : Ss.Here.room(h, _); Sa.at.room(x, a, room, env, k, m, ls, h, e, fs, at, (%len : K.Yes(Nat.is_lt(0n, _)); Sh.shape.some(t, ws, shape))))),
    +w => +i => live => after => holds => Sa.bind.point(x, n, d, a, room, env, k, m, ls, h, e, fs, at, v, i, live, (%len : Ss.Here.after(_, h, i); after), w, (%tree : Ss.Here.holds(i, _, w); holds), good, ih))

def cell.eq(+t: Nt.Cell, +a: Bool, +b: Bool, +zs: Gc.Tree, e: {a == b : Bool}) -> {Gc.Tree.cell{t, a, zs} == Gc.Tree.cell{t, b, zs} : Gc.Tree}:
  Equal.cong(Bool, Gc.Tree, d => Gc.Tree.cell{t, d, zs}, a, b, e)

def sim.tup(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(2n, room)), +fits: K.Yes(Fl.Op.fits(Fl.Op.tup{q1, a, b})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.tup{q1, a, b}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t7 = Sl.Atom.exp(env, b)
      +t5: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      +t4: Fl.Op = Fl.Op.tup{q1, a, b}
      -t1 = Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sl.Atom.exp(env, a), t7], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))
      +s = {Fl.State{Fl.Code.op{t4, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.snoc(d, env, m, k), 2n, i => Sl.Op.ins(t4, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(t4, e), Fl.Op.is_fine(t4, e), v => Te.next.State(d, e, v, fs), Nt.Ins.run(n, Sl.Op.ins(t4, env, m, Sn.code.gen(d, env, m, k)), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          has.step(Fl.Op.run(t4, e), Fl.Op.is_fine(t4, e), Ss.Fix.bs(x), s, v => Te.next.State(d, e, v, fs), {==}, {==}),
          +v => ev => +terms => {\{Tuple: +u1 => \{Tuple: +u2 => (+t6: Fl.Val = Fl.Val.tup{q1, u1, u2}; \{Tuple: +e1 => (+t2 = term.of(Fl.Atom.val(e, a), u1, e1, K.and.l(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, b), terms)); \{Tuple: +e2 => e3 => (+t3 = term.of(Fl.Atom.val(e, b), u2, e2, K.and.r(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, b), terms)); (%K.some.inj(Fl.Val, t6, v, e3) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, t1); {\{Tuple: \{Tuple: +w => \{Tuple: g1 => +h1 => +o1 => \{Tuple: \{Tuple: +y2 => \{Tuple: g2 => +h2 => +o2 => cell.op(x, fine, n, d, 2n, room, env, k, m, ls, h, e, fs, at, t6, Nt.Cell.pair{q1}, [Sl.Atom.exp(env, a), t7], [w, y2], Re.trees.of(u1, u2), Srt_kit.exps.con(h, Sl.Atom.exp(env, a), [t7], ls, w, [y2], g1, Sc.exps.one(h, t7, ls, y2, g2)), Srt_kit.all.two(h, Re.Tree.of(u1), Re.Tree.of(u2), w, y2, h1, h2), {==}, cell.eq(Nt.Cell.pair{q1}, Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y2]), Fl.Val.is_data(t6), Re.trees.of(u1, u2), Sa.pair.data(q1, u1, u2, w, y2, Sa.word.is_data(u1, w, h, t2, o1, h1), Sa.word.is_data(u2, y2, h, t3, o2, h2))), {==}, K.and.i(Fl.Val.is_term(u1) && Fl.Val.is_term(u2) && Re.is_good.value(u1), Re.is_good.value(u2), K.and.i(Fl.Val.is_term(u1) && Fl.Val.is_term(u2), Re.is_good.value(u1), K.and.i(Fl.Val.is_term(u1), Fl.Val.is_term(u2), t2, t3), o1), o2), ih); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @w12: Sn.Atom.word(t5, a, u1) -> @w22: Sn.Atom.word(t5, b, u2) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, t6), fs}}, t1)}(Sn.atom.word(a, t5, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u1, e1), Sn.atom.word(b, t5, x, fine, Nat.add(2n, room), at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u2, e2)))); \{}}); \{}}); \{}}; \{}} : @i2: Both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x2 => y3 => Some{Fl.Val.tup{q1, x2, y3}}, v) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), t1)}(both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.tup{q1, x, y}}, v, ev))))

def Mapped(+m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val, +v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, vs => Gc.And({m == Some{vs} : Maybe<&2, Fl.Val>}, {f(vs) == v : Fl.Val}))

def mapped(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val, +v: Fl.Val, e: {Maybe.map(&2, Fl.Val, Fl.Val, f, m) == Some{v} : Maybe<&2, Fl.Val>}) -> Mapped(m, f, v):
  match m:
    case Some{+vs}:
      (vs, ({==}, (%e : {f(vs) == Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}) : Fl.Val}; {==})))
    case None{}:
      K.none.some(Fl.Val, Mapped(m, f, v), v, e)

# the first word of a cell of m words
def frame.shape(+m: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, -x: Nat, e: {x == m : Nat}, len: {m == 1n+List.length(&2, Nt.Wd, ws) : Nat}, low: Gc.Le(2n, m), high: Gc.Le(x, Nt.Cell.limit())) -> Hp.Cell.shape(Nt.Cell.frame{}, Con{Nt.Wd.hdr{m, f}, ws}):
  (len, (low, (%e : Gc.Le(_, Nt.Cell.limit()); high)))

def held.eq(+n: Nat, +p: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, e: {n == 1n+p : Nat}) -> {Gc.Tree.cell{t, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}} == Re.Held.tree(n, w, t, f, xs) : Gc.Tree}:
  %Equal.sym(Nat, n, 1n+p, e) : {Gc.Tree.cell{t, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}} == Re.Held.tree(_, w, t, f, xs) : Gc.Tree}
  {==}

# the number of the values, as Select counts them
def rest.length(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +env: Sl.Env, +e: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(e, Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>}) -> {Fl.Val.length(vs) == 1n+Te.length.of2(env, rest) : Nat}:
  %Equal.sym(Nat, Te.length.of2(env, rest), Te.length.of3(rest), Svalid_.atoms.length(rest, env)) : {Fl.Val.length(vs) == 1n+_ : Nat}
  Sa.vals.length(Con{a, rest}, e, vs, h)

def sim.fun(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: K.Yes(Fl.Op.fits(Fl.Op.fun{f, as})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.fun{f, as}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t12: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      +t8: Fl.Op = Fl.Op.fun{f, as}
      +t7 = Ss.Here.state(h)
      +t2 = Sn.code.gen(d, env, m, k)
      -t5 = Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, t2), ls, t7, Ss.Fix.fs(x))
      -t4 = Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Nil{}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, t2), ls, t7, Ss.Fix.fs(x))
      +s = {Fl.State{Fl.Code.op{t8, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.snoc(d, env, m, k), 1n+List.length(&2, Fl.Atom, as), i => Sl.Op.ins(t8, env, m, i), ls, t7, Ss.Fix.fs(x),
        with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(t8, e), Fl.Op.is_fine(t8, e), v => Te.next.State(d, e, v, fs), Nt.Ins.run(n, Sl.Op.ins(t8, env, m, t2), ls, t7, Ss.Fix.fs(x)),
          has.step(Fl.Op.run(t8, e), Fl.Op.is_fine(t8, e), Ss.Fix.bs(x), s, v => Te.next.State(d, e, v, fs), {==}, {==}),
          +v => ev => terms => {\{Tuple: +vs2 => (+t11 = Re.Val.tree(vs2, True{}); (-t10: Fl.Step = Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.fun{f, vs2}), fs}}; \{Tuple: ev3 => e3 => (%e3 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, t5); {\{Nil: +at2 => fits3 => ev2 => (%K.some.inj(Fl.Val, Fl.Val.nil{}, vs2, ev2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.fun{f, _}), fs}}, t4); St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.fun{f, Fl.Val.nil{}}), fs}}, t4, Nt.Ins.run(n, t2, Nt.Wds.snoc(ls, Nt.Wd.fun{f}), t7, Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.imm{Nt.Wd.fun{f}}, t2, ls, t7, Ss.Fix.fs(x), Nt.Wd.fun{f}, Se.exp.imm(h, Nt.Wd.fun{f}, ls)), Sa.bind.point(x, n, d, 1n, room, env, k, m, ls, h, e, fs, at2, Fl.Val.fun{f, Fl.Val.nil{}}, h, Sa.at.live(x, Nat.add(1n, room), env, k, m, ls, h, e, fs, at2), Ssim_pa.after.same(1n, h), Nt.Wd.fun{f}, Ssim_ro.leaf.holds(h, Nt.Wd.fun{f}, {==}), {==}, ih))); \{Con: +a => +rest => +at2 => fits3 => +ev2 => (+t9 = Sl.Atom.exps(env, Con{a, rest}); (+t3 = Te.hdr.of2(env, rest, f); (-t1 = Ss.Ends(x, Sn.Code.steps(x), 1n, n, t10, Nt.Ins.run(n, Sl.Hold.cell(t9, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, t2), ls, t7, Ss.Fix.fs(x))); {\{Tuple: fits2 => high => {\{Tuple: +good => \{Tuple: +ws => (-t6 = List.length(&2, Nt.Wd, ws); \{Tuple: g => +all => (+lw = Equal.trans(Nat, t6, Fl.Val.length(vs2), 1n+Te.length.of2(env, rest), Sa.all.length(h, vs2, ws, good, all), rest.length(a, rest, env, e, vs2, ev2)); cell.op(x, fine, n, d, 2n+Te.length.of3(rest), room, env, k, m, ls, h, e, fs, at2, Fl.Val.fun{f, vs2}, Nt.Cell.fun{}, Con{Nt.Exp.imm{t3}, t9}, Con{t3, ws}, Gc.Tree.con{Gc.Tree.leaf{t3}, t11}, Srt_kit.exps.con(h, Nt.Exp.imm{t3}, t9, ls, t3, ws, Se.exp.imm(h, t3, ls), g), Sa.all.con(h, Gc.Tree.leaf{t3}, t11, t3, ws, Ssim_ro.leaf.holds(h, t3, {==}), all), (Equal.cong(Nat, Nat, x2 => 1n+x2, 1n+Te.length.of2(env, rest), t6, Equal.sym(Nat, t6, 1n+Te.length.of2(env, rest), lw)), (K.le.add(2n, Te.length.of2(env, rest)), (%Equal.sym(Nat, Te.length.of2(env, rest), Te.length.of3(rest), Svalid_.atoms.length(rest, env)) : Gc.Le(2n+_, Nt.Cell.limit()); high))), held.eq(Fl.Val.length(vs2), Te.length.of2(env, rest), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, t11, rest.length(a, rest, env, e, vs2, ev2)), (%Svalid_.atoms.length(rest, env) : {1n+t6 == 2n+_ : Nat}; (%lw : {1n+t6 == 1n+_ : Nat}; {==})), good, ih)); \{}}); \{}}; \{}} : @w2: Sa.Atoms.word(t12, Con{a, rest}, vs2) -> t1}(Sa.atoms.word(Con{a, rest}, t12, x, fine, Nat.add(2n+Te.length.of3(rest), room), at2, fits2, vs2, ev2)); \{}} : @p2: K.P2(K.Yes(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(1n, 1n+Te.length.of3(rest)), Nt.Cell.limit())) -> t1}(H.hold.con(a, rest, 1n, fits3))))); \{}}} : @as2: List<&2, Fl.Atom> -> @+at2: Sp.At(x, t12, Nat.add(1n+List.length(&2, Fl.Atom, as2), room)) -> @fits3: K.Yes(Fl.Atoms.hold(as2, 1n)) -> @+ev2: {Fl.Atom.vals(e, as2) == Some{vs2} : Maybe<&2, Fl.Val>} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, t10, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as2), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, t2), ls, t7, Ss.Fix.fs(x)))}(as, at, fits, ev3)); \{}})); \{}} : @i2: Mapped(Fl.Atom.vals(e, as), vs3 => Fl.Val.fun{f, vs3}, v) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), t5)}(mapped(Fl.Atom.vals(e, as), vs => Fl.Val.fun{f, vs}, v, ev))))

def sim.exp(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: K.Yes(Fl.Op.fits(Fl.Op.exp{f, as})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.exp{f, as}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t12: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      +t8: Fl.Op = Fl.Op.exp{f, as}
      +t7 = Ss.Here.state(h)
      +t2 = Sn.code.gen(d, env, m, k)
      -t5 = Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, t2), ls, t7, Ss.Fix.fs(x))
      -t4 = Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Nil{}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, t2), ls, t7, Ss.Fix.fs(x))
      +s = {Fl.State{Fl.Code.op{t8, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.snoc(d, env, m, k), 1n+List.length(&2, Fl.Atom, as), i => Sl.Op.ins(t8, env, m, i), ls, t7, Ss.Fix.fs(x),
        with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(t8, e), Fl.Op.is_fine(t8, e), v => Te.next.State(d, e, v, fs), Nt.Ins.run(n, Sl.Op.ins(t8, env, m, t2), ls, t7, Ss.Fix.fs(x)),
          has.step(Fl.Op.run(t8, e), Fl.Op.is_fine(t8, e), Ss.Fix.bs(x), s, v => Te.next.State(d, e, v, fs), {==}, {==}),
          +v => ev => terms => {\{Tuple: +vs2 => (+t11 = Re.Val.tree(vs2, True{}); (-t10: Fl.Step = Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.exp{f, vs2}), fs}}; \{Tuple: ev3 => e3 => (%e3 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, t5); {\{Nil: +at2 => fits3 => ev2 => (%K.some.inj(Fl.Val, Fl.Val.nil{}, vs2, ev2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.exp{f, _}), fs}}, t4); St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.exp{f, Fl.Val.nil{}}), fs}}, t4, Nt.Ins.run(n, t2, Nt.Wds.snoc(ls, Nt.Wd.exp{f}), t7, Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.imm{Nt.Wd.exp{f}}, t2, ls, t7, Ss.Fix.fs(x), Nt.Wd.exp{f}, Se.exp.imm(h, Nt.Wd.exp{f}, ls)), Sa.bind.point(x, n, d, 1n, room, env, k, m, ls, h, e, fs, at2, Fl.Val.exp{f, Fl.Val.nil{}}, h, Sa.at.live(x, Nat.add(1n, room), env, k, m, ls, h, e, fs, at2), Ssim_pa.after.same(1n, h), Nt.Wd.exp{f}, Ssim_ro.leaf.holds(h, Nt.Wd.exp{f}, {==}), {==}, ih))); \{Con: +a => +rest => +at2 => fits3 => +ev2 => (+t9 = Sl.Atom.exps(env, Con{a, rest}); (+t3 = Te.hdr.of2(env, rest, f); (-t1 = Ss.Ends(x, Sn.Code.steps(x), 1n, n, t10, Nt.Ins.run(n, Sl.Hold.cell(t9, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, t2), ls, t7, Ss.Fix.fs(x))); {\{Tuple: fits2 => high => {\{Tuple: +good => \{Tuple: +ws => (-t6 = List.length(&2, Nt.Wd, ws); \{Tuple: g => +all => (+lw = Equal.trans(Nat, t6, Fl.Val.length(vs2), 1n+Te.length.of2(env, rest), Sa.all.length(h, vs2, ws, good, all), rest.length(a, rest, env, e, vs2, ev2)); cell.op(x, fine, n, d, 2n+Te.length.of3(rest), room, env, k, m, ls, h, e, fs, at2, Fl.Val.exp{f, vs2}, Nt.Cell.exp{}, Con{Nt.Exp.imm{t3}, t9}, Con{t3, ws}, Gc.Tree.con{Gc.Tree.leaf{t3}, t11}, Srt_kit.exps.con(h, Nt.Exp.imm{t3}, t9, ls, t3, ws, Se.exp.imm(h, t3, ls), g), Sa.all.con(h, Gc.Tree.leaf{t3}, t11, t3, ws, Ssim_ro.leaf.holds(h, t3, {==}), all), (Equal.cong(Nat, Nat, x2 => 1n+x2, 1n+Te.length.of2(env, rest), t6, Equal.sym(Nat, t6, 1n+Te.length.of2(env, rest), lw)), (K.le.add(2n, Te.length.of2(env, rest)), (%Equal.sym(Nat, Te.length.of2(env, rest), Te.length.of3(rest), Svalid_.atoms.length(rest, env)) : Gc.Le(2n+_, Nt.Cell.limit()); high))), held.eq(Fl.Val.length(vs2), Te.length.of2(env, rest), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, t11, rest.length(a, rest, env, e, vs2, ev2)), (%Svalid_.atoms.length(rest, env) : {1n+t6 == 2n+_ : Nat}; (%lw : {1n+t6 == 1n+_ : Nat}; {==})), good, ih)); \{}}); \{}}; \{}} : @w2: Sa.Atoms.word(t12, Con{a, rest}, vs2) -> t1}(Sa.atoms.word(Con{a, rest}, t12, x, fine, Nat.add(2n+Te.length.of3(rest), room), at2, fits2, vs2, ev2)); \{}} : @p2: K.P2(K.Yes(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(1n, 1n+Te.length.of3(rest)), Nt.Cell.limit())) -> t1}(H.hold.con(a, rest, 1n, fits3))))); \{}}} : @as2: List<&2, Fl.Atom> -> @+at2: Sp.At(x, t12, Nat.add(1n+List.length(&2, Fl.Atom, as2), room)) -> @fits3: K.Yes(Fl.Atoms.hold(as2, 1n)) -> @+ev2: {Fl.Atom.vals(e, as2) == Some{vs2} : Maybe<&2, Fl.Val>} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, t10, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as2), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, t2), ls, t7, Ss.Fix.fs(x)))}(as, at, fits, ev3)); \{}})); \{}} : @i2: Mapped(Fl.Atom.vals(e, as), vs3 => Fl.Val.exp{f, vs3}, v) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), t5)}(mapped(Fl.Atom.vals(e, as), vs => Fl.Val.exp{f, vs}, v, ev))))
# Frames
# ------


def sim.push(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Te.add.of2(as), room)), +fits: K.Yes(Fl.Atoms.hold(as, 2n)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.push{f, as, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t8: Nt.Cell = Nt.Cell.frame{}
      +t7: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      +t6 = Sl.Atom.exps(env, as)
      +t2: Nt.Wd = Nt.Wd.hdr{Te.add.of2(as), f}
      -t1 = Nt.Ins.run(n, Nt.Ins.cell{t8, Con{Nt.Exp.imm{t2}, Con{k, t6}}, Sn.Gen.code(Te.gen.loc(d, env, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))
      +s = {Fl.State{Fl.Code.push{f, as, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.loc(d, env, m), Te.add.of2(as), i => Nt.Ins.cell{t8, Con{Nt.Exp.imm{t2}, Con{k, t6}}, i}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Atom.vals(e, as), True{}, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, t1,
          has.step(Fl.Atom.vals(e, as), True{}, Ss.Fix.bs(x), s, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, {==}, {==}),
          +vs => +ev => _ => (-t11: Fl.Step = Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}; (+t5 = Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}); (-t4 = Ss.Ends(x, Sn.Code.steps(x), 1n, n, t11, t1); (+t3: Gc.Tree = Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}; {\{Tuple: fits3 => high2 => {\{Tuple: +good => \{Tuple: +ws => \{Tuple: g => +all => \{Tuple: +wk => \{Tuple: gk => hk => (+lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), List.length(&2, Fl.Atom, as), Sa.all.length(h, vs, ws, good, all), Sa.vals.length(as, e, vs, ev)); +ys = {Con{t2, Con{wk, ws}} : List<&2, Nt.Wd>}; -t10 = List.length(&2, Nt.Wd, ys); +zs = {Gc.Tree.con{Gc.Tree.leaf{t2}, t3} : Gc.Tree}; +len = {Equal.cong(Nat, Nat, x2 => 2n+x2, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : {t10 == Te.add.of2(as) : Nat}}; Sa.cell.use(x, Sn.Code.steps(x), 1n, n, t11, t8, Con{Nt.Exp.imm{t2}, Con{k, t6}}, Sn.Gen.code(Te.gen.loc(d, env, m)), ls, h, Ss.Fix.fs(x), ys, zs, Srt_kit.exps.con(h, Nt.Exp.imm{t2}, Con{k, t6}, ls, t2, Con{wk, ws}, Se.exp.imm(h, t2, ls), Srt_kit.exps.con(h, k, t6, ls, wk, ws, gk, g)), Sh.cell(x, fine, h, Sa.at.live(x, Nat.add(Te.add.of2(as), room), env, k, m, ls, h, e, fs, at), t8, ys, zs, Sa.all.con(h, Gc.Tree.leaf{t2}, t3, t2, Con{wk, ws}, Ssim_ro.leaf.holds(h, t2, {==}), Sa.all.con(h, Re.Frames.tree(fs), Re.Val.tree(vs, True{}), wk, ws, hk, all)), frame.shape(Te.add.of2(as), f, Con{wk, ws}, Te.add.of2(as), {==}, Equal.sym(Nat, t10, Te.add.of2(as), len), K.le.add(2n, List.length(&2, Fl.Atom, as)), high2), (%Equal.sym(Nat, t10, Te.add.of2(as), len) : Ss.Here.room(h, _); Sa.at.room(x, Te.add.of2(as), room, env, k, m, ls, h, e, fs, at, {==}))), w => i2 => live => after => holds => (+p0 = {t7 : Sp.Pt}; +p1 = Sp.Pt.local(p0, w, i2); ih(Sp.Pt.frame(p1, Nt.Exp.loc{m}, Fl.Frame{f, vs}), Sp.at.frame(x, room, p1, Sp.at.local(x, Te.add.of2(as), room, p0, at, w, i2, live, (%len : Ss.Here.after(_, h, i2); after)), Nt.Exp.loc{m}, f, vs, Sp.at.last(x, Nat.add(Te.add.of2(as), room), p0, at, w, i2, t5, (%{(%Equal.sym(Nat, Te.add.of2(as), 2n+Fl.Val.length(vs), (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), Sa.vals.length(as, e, vs, ev)) : {2n+List.length(&2, Fl.Atom, as) == 2n+_ : Nat}; {==})) : {Gc.Tree.cell{t8, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{_, f}}, t3}} == t5 : Gc.Tree}; {==}) : {Gc.Tree.cell{t8, Nt.Cell.is_data(t8, ys), zs} == t5 : Gc.Tree}} : Ss.Here.holds(i2, _, w); holds)), good))))); \{}}; \{}}; \{}}; \{}}; \{}} : @w12: Sa.Atoms.word(t7, as, vs) -> @w22: Se.Evals(k, Re.Frames.tree(fs), ls, h) -> t4}(Sa.atoms.word(as, t7, x, fine, Nat.add(Te.add.of2(as), room), at, fits3, vs, ev), Sn.frame.word(t7, x, fine, Nat.add(Te.add.of2(as), room), at)); \{}} : @p3: K.P2(K.Yes(Fl.Atoms.fit(as)), Gc.Le(Te.add.of2(as), Nt.Cell.limit())) -> t4}({\{Nil: h2 => ({==}, {==}); \{Con: +a => +rest => h2 => (-t9 = Nat.add(2n, List.length(&2, Fl.Atom, Con{a, rest})); {\{Tuple: fits2 => high => (fits2, (%{{==} : {Nat.add(2n, 1n+Te.length.of3(rest)) == t9 : Nat}} : Gc.Le(_, Nt.Cell.limit()); high)); \{}} : @p2: K.P2(K.Yes(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(2n, 1n+Te.length.of3(rest)), Nt.Cell.limit())) -> K.P2(K.Yes(Fl.Atoms.fit(Con{a, rest})), Gc.Le(t9, Nt.Cell.limit()))}(H.hold.con(a, rest, 2n, h2))); \{}}} : @as2: List<&2, Fl.Atom> -> @h2: K.Yes(Fl.Atoms.hold(as2, 2n)) -> K.P2(K.Yes(Fl.Atoms.fit(as2)), Gc.Le(Te.add.of2(as2), Nt.Cell.limit()))}(as, fits))))))))

# Operations of words
# -------------------

def op.one(+h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +r: Maybe<&2, Nt.Wd>, g: {Ss.exp.state(h, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Op.run(o, w, Nt.Wd.none{}) == r : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{o, e, Sl.Exp.any()}, ls) == r : Maybe<&2, Nt.Wd>}:
  Srt_kit.exp.op(h, o, e, Sl.Exp.any(), ls, w, Nt.Wd.none{}, r, g, Se.exp.imm(h, Nt.Wd.none{}, ls), t)

# Operations of words
# -------------------

def op.two(h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +e2: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, +r: Maybe<&2, Nt.Wd>, g1: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), e2, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Op.run(o, w, y) == r : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{o, e, e2}, ls) == r : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r0, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r0, g0), e, ls), Some{w}, g1) : {Nt.Exp.op.run(o, _, Nt.State.exp(Hp.State.of(m, r0, g0), e2, ls)) == r : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r0, g0), e2, ls), Some{y}, g2) : {Nt.Exp.op.run(o, Some{w}, _) == r : Maybe<&2, Nt.Wd>}
      t

