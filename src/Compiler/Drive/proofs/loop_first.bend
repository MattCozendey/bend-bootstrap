# Drive: the first block of a loop
# ================================
#
# It tests whether its values are numbers of the kinds that the loop knows. When they are, it
# goes to the block that knows them, else to the plain version. Both start at the same place
# of K, where the def is called.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./call_few.bend as F
import ./call_take.bend as Ta
import ./call_goes.bend as Go
import ./drive_plain.bend as Pn
import ./drive_tpl.bend as Dt
import ./made_vals.bend as Mv
import ./made_arith.bend as Ma
import ./loop_place.bend as Lp
# the laws of other packages that the proofs use are filled in these files
import ./val_den.bend as Vd
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L
import ./terms.bend as Te

# The values of the block
# -----------------------

# one of its n values
def Value(-env: Fl.Val, -j: Nat) -> Data:
  Sigma<&2, &2, Fl.Val, v => K1.P2({Fl.Val.at(env, j) == Some{v} : Maybe<&2, Fl.Val>}, K1.Yes(Fl.Val.is_term(v)))>

def value.at(n: Nat, j: Nat, +env: Fl.Val, +ys: Cd.Val, +E: D.Env, +dy: R.Is(D.Val.den(E, env), ys), +t: K1.Yes(Ks.Val.are_terms(ys)), +l: {Fl.Val.length(env) == n : Nat}, h: K1.Yes(Nat.is_lt(j, n))) -> Value(env, j):
  match n j:
    case 0n 0n:
      K1.ff(Value(env, 0n), h)
    case 0n 1n+q:
      K1.ff(Value(env, 1n+q), h)
    case 1n+(+p) 0n:
      Mv.more.use(env, ys, E, p, e => w => Value(e, 0n), dy, t, l, v => rest => y => zs => dv => dr => ty => tr => lr => (v, ({==}, (%ty : {Fl.Val.is_term(v) == _ : Bool}; V.val.term(E, v, y, dv)))))
    case 1n+(+p) 1n+(+q):
      Mv.more.use(env, ys, E, p, e => w => Value(e, 1n+q), dy, t, l, v => rest => y => zs => dv => dr => ty => tr => lr => value.at(p, q, rest, zs, E, dr, tr, lr, h))

# one value for each argument
def same.of(ds: List<&2, Bool>, +env: Fl.Val, +ys: Cd.Val, +E: D.Env, +dy: R.Is(D.Val.den(E, env), ys), +t: K1.Yes(Ks.Val.are_terms(ys)), +l: {Fl.Val.length(env) == F.len(ds) : Nat}) -> Ta.Same(ds, ys):
  match ds:
    case Nil{}:
      Mv.none.use(env, ys, E, e => w => Ta.Same(ds, w), dy, t, l, Unit{})
    case Con{+d, +r}:
      Mv.more.use(env, ys, E, F.len(r), e => w => Ta.Same(ds, w), dy, t, l, v => rest => y => zs => dv => dr => ty => tr => lr => same.of(r, rest, zs, E, dr, tr, lr))

# the block goes on with yes when its values are of the kinds ks, else with no
def tests.runs(ks: Dr.Kinds(), +i: Nat, +no: Fl.Code, +yes: Fl.Code, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +ys: Cd.Val, +dy: R.is.den(x, env, ys), +t: K1.Yes(Ks.Val.are_terms(ys)), +lv: {Fl.Val.length(env) == m : Nat}, +l: Ki.Le(Nat.add(Te.length.of2(ks), i), m),
  +rn: N.Runs(p, x, n, q, Fl.State{no, env, fs}), ry: @h: Lp.Kinds.from(ks, env, i) -> N.Runs(p, x, n, q, Fl.State{yes, env, fs})) -> N.Runs(p, x, n, q, Fl.State{Dr.Kinds.code(ks, i, no, yes), env, fs}):
  match ks:
    case Nil{}:
      ry(Unit{})
    case Con{None{}, +rest}:
      tests.runs(rest, 1n+i, no, yes, p, x, n, q, env, fs, m, ys, dy, t, lv, (%Equal.sym(Nat, Nat.add(Te.length.of2(rest), 1n+i), 1n+Nat.add(Te.length.of2(rest), i), K1.add.succ(Te.length.of2(rest), i)) : Ki.Le(_, m); l), rn, h => ry(({==}, h)))
    case Con{Some{+u}, +rest}:
      -t1 = N.Runs(p, x, n, q, Fl.State{Dr.Kinds.code(ks, i, no, yes), env, fs})
      Ki.sig.use(Fl.Val, v => K1.P2({Fl.Val.at(env, i) == Some{v} : Maybe<&2, Fl.Val>}, K1.Yes(Fl.Val.is_term(v))), t1,
        value.at(m, i, env, ys, R.Cx.env(x), dy, t, lv, K1.le.lt(i, m, K1.le.trans(1n+i, 1n+Nat.add(Te.length.of2(rest), i), m, L.le.up(Te.length.of2(rest), i), l))),
        v => w => K1.both({Fl.Val.at(env, i) == Some{v} : Maybe<&2, Fl.Val>}, K1.Yes(Fl.Val.is_term(v)), t1, w, a => ft => Ma.num.runs(u, i, Dr.Kinds.code(rest, 1n+i, no, yes), no, p, x, n, q, env, fs, v, a, ft,
            By.bool.of(Fl.Val.is_num(u, v), b => N.Runs(p, x, n, q, Fl.State{Ma.pick(b, Dr.Kinds.code(rest, 1n+i, no, yes), no), env, fs}), e => tests.runs(rest, 1n+i, no, yes, p, x, n, q, env, fs, m, ys, dy, t, lv, (%Equal.sym(Nat, Nat.add(Te.length.of2(rest), 1n+i), 1n+Nat.add(Te.length.of2(rest), i), K1.add.succ(Te.length.of2(rest), i)) : Ki.Le(_, m); l), rn, h => ry(((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, i), Some{v}, a) : K1.Yes(D.Sort.has(Dr.Sort.num{u}, _)); e), h))), e => rn))))

# Jumps
# -----

def f0(k: List<&2, Word(8n)>) -> Nt.Fn:
  Te.def.call(k)

def fu(k: List<&2, Word(8n)>, u: Nat) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, k, 1n+u}

# the block ends with a jump to a block of a smaller rank, which starts at the same place of K
# with the same values
def goes.runs(+k: List<&2, Word(8n)>, +u: Nat, +b: Dr.Body, +t2: Dr.Tab, +sl: Bool, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, own: W.Own(R.Cx.env(x), fu(k, u), Dr.Tpl{Fl.Way.run{}, b, t2, sl}), be: N.Below.env(x, fs, kf),
  pl: R.Place(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, x, n, env, kf), lt: K1.Yes(Nat.is_lt(N.Slow.rank(sl), q)), +as: List<&2, Fl.Atom>, a: {Fl.Atom.vals(env, as) == Some{env} : Maybe<&2, Fl.Val>}) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.jump{fu(k, u), as}, env, fs}):
  (spec, o1) = own
  (gets, o2) = o1
  (_, gives) = o2
  Rk.end(p, x, n, q, Fl.State{Fl.Code.jump{fu(k, u), as}, env, fs}, (env, (a, (Dr.Tpl{Fl.Way.run{}, b, t2, sl}, (n, (kf, ({==}, (Ma.later.same(n, q, N.Slow.rank(sl), lt),
    (spec, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), fu(k, u)), False{}, gives) : N.Below(R.Cx.env(x), _, fs, kf); be),
      ((%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), fu(k, u)), D.Fit.terms{}, gets) : N.Place(_, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, x, n, env, kf); pl), Unit{})))))))))))

# u: the block that knows the kinds ks; v: the plain version
def code(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, ks: Dr.Kinds(), u: Nat, v: Nat) -> Fl.Code:
  +as = Dr.Levels.of(F.len(ds), 0n)
  Dr.Kinds.code(ks, 0n, Fl.Code.jump{fu(k, v), as}, Fl.Code.jump{fu(k, u), as})

# K is at the start of the def's code there, and held the list of the arguments
def held.at(+c: Cd.Code, +x: R.Cx, -n: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, e: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step}, h: R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n)))) -> R.Held(x, n, 4n, R.Gives(Sy.one(xs), kf)):
  (%e : R.Held(x, n, 4n, R.Step.size(_)); h)

def count.is(+ds: List<&2, Bool>, -c: Cd.Code) -> {Dr.Tpl.count(Dr.Def.entry(ds, c)) == F.len(ds) : Nat}:
  %Go.args.tab(F.len(ds)) : {Dr.Tab.vals(Dr.Tab.args(F.len(ds))) == Dr.Tab.vals(_) : Nat}
  {==}

def block.at(+k: List<&2, Word(8n)>, +d: Cd.Def, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), +u: Nat, +v: Nat, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +hd: {Cd.Def.find(R.Cx.defs(x), k) == Some{d} : Maybe<&2, Cd.Def>},
  +na: {Fc.Info.args(R.of.book(x, k)) == Con{e, r} : List<&2, Bool>}, +lk: {Te.length.of2(ks) == 1n+F.len(r) : Nat}, mine: W.Own(R.Cx.env(x), f0(k), Dr.Def.entry(Con{e, r}, Dr.Def.code(d))), +ou: W.Own(R.Cx.env(x), fu(k, u), Dr.Loop.tpl(k, Con{e, r}, ks)),
  +ov: W.Own(R.Cx.env(x), fu(k, v), Dr.Loop.plain(k, Con{e, r})), +b: N.Begins(f0(k), Dr.Def.entry(Con{e, r}, Dr.Def.code(d)), x, n, env, fs, kf)) -> N.Runs(p, x, n, 3n, Fl.State{code(k, Con{e, r}, ks, u, v), env, fs}):
  (_, b1) = b
  (_, b2) = b1
  (_, +cl) = b2
  {\{Tuple: +ys => \{Tuple: +dy => \{Tuple: +t => \{Tuple: l0 => \{Tuple: pos => \{Tuple: +be => _ => (+ds = {Con{e, r} : List<&2, Bool>}; +t4 = Dr.Tab.args(F.len(ds)); +t2 = Ta.zip(ds, ys); -t3 = Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), t2, kf); +t1 = Dr.Levels.of(F.len(ds), 0n); +c = Dr.Def.code(d); +E = R.Cx.env(x); +l = {Equal.trans(Nat, Fl.Val.length(env), Dr.Tpl.count(Dr.Def.entry(ds, c)), F.len(ds), l0, count.is(ds, c)) : {Fl.Val.length(env) == F.len(ds) : Nat}}; +s = {same.of(ds, env, ys, E, dy, t, l) : Ta.Same(ds, ys)}; +g = {Ma.def.call(d, E, k, t2, kf, hd, e, r, na) : {t3 == Cd.Step.next{Cd.State{c, Sy.one(t2), kf}} : Cd.Step}}; +k0 = {Ma.call.at(ds, c, k, x, n, env, ys, kf, pos, dy, s, t, g) : {R.Cx.at(x, n) == t3 : Cd.Step}}; +E = R.Cx.env(x); +s2 = {same.of(ds, env, ys, E, dy, t, l) : Ta.Same(ds, ys)}; +a = {(%l : {Fl.Atom.vals(env, Dr.Levels.of(_, 0n)) == Some{env} : Maybe<&2, Fl.Val>}; {\{Tuple: +vs => e2 => (%Equal.sym(Fl.Val, env, Fl.Val.append(env, vs), e2) : {Fl.Atom.vals(_, Dr.Levels.of(Fl.Val.length(env), 0n)) == Some{env} : Maybe<&2, Fl.Val>}; Pn.first.vals(env, vs, E, ys, dy, t)); \{}} : @h22: T.Longer(env, env) -> {Fl.Atom.vals(env, Dr.Levels.of(Fl.Val.length(env), 0n)) == Some{env} : Maybe<&2, Fl.Val>}}(Dt.longer.refl(env))) : {Fl.Atom.vals(env, t1) == Some{env} : Maybe<&2, Fl.Val>}}; +l02 = Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), 0n)); tests.runs(ks, 0n, Fl.Code.jump{fu(k, v), t1}, Fl.Code.jump{fu(k, u), t1}, p, x, n, 3n, env, fs, F.len(ds), ys, dy, t, l, (%Equal.sym(Nat, Nat.add(Te.length.of2(ks), 0n), Te.length.of2(ks), K1.add.zero(Te.length.of2(ks))) : Ki.Le(_, F.len(ds)); %Equal.sym(Nat, Te.length.of2(ks), F.len(ds), lk) : Ki.Le(_, F.len(ds)); K1.le.refl(F.len(ds))), goes.runs(k, v, Dr.Body.args{k, l02}, t4, True{}, p, x, n, 3n, env, fs, kf, ov, be, Lp.body.place(k, ds, t4, True{}, x, n, env, ys, kf, dy, s2, t, (%Equal.sym(Dr.Tab, t4, Go.table(ds), Go.args.tab(F.len(ds))) : Lp.Names(_, D.Env.defs(E), env, ys); (Go.seq.fits(F.len(ds), env, Go.flow.length(ds, env, E, ys, dy, s2)), Go.table.eval(ds, ys, s2, D.Env.defs(E)))), k0, held.at(c, x, n, t2, kf, (%g : {R.Cx.at(x, n) == _ : Cd.Step}; k0), cl)), By.nat(3n, q2 => @h2: K1.Yes(Nat.is_lt(1n, q2)) -> K1.Yes(Nat.is_lt(0n, q2)), h2 => h2, _ => h2 => {==})({==}), t1, a), h => goes.runs(k, u, Dr.Body.args{k, l02}, Te.kinds.Tab(ks), False{}, p, x, n, 3n, env, fs, kf, ou, be, Lp.body.place(k, ds, Te.kinds.Tab(ks), False{}, x, n, env, ys, kf, dy, s2, t, Lp.kinds.names(ks, ds, E, env, ys, dy, s2, h, lk), k0, held.at(c, x, n, t2, kf, (%g : {R.Cx.at(x, n) == _ : Cd.Step}; k0), cl)), {==}, t1, a))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @o6: Ma.Open(Con{e, r}, Dr.Def.code(d), x, n, env, fs, kf) -> N.Runs(p, x, n, 3n, Fl.State{code(k, Con{e, r}, ks, u, v), env, fs})}(Ma.open(Con{e, r}, Dr.Def.code(d), k, x, n, env, fs, kf, mine, b))
