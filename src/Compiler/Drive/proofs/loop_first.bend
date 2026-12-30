# Drive: the first block of a loop
# ================================
#
# It tests whether its values are numbers of the kinds that the loop knows. When they are, it
# goes to the block that knows them, else to the plain version. Both start at the same place
# of K, where the def is called.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/tree.bend as Tr
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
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

# The values of the block
# -----------------------

# one of its n values
def Value(-env: Fl.Val, -j: Nat) -> Data:
  Sigma<&2, &2, Fl.Val, v => R.P2({Fl.Val.at(env, j) == Some{v} : Maybe<&2, Fl.Val>}, R.True(Fl.Val.is_term(v)))>

def value.at(n: Nat, j: Nat, +env: Fl.Val, +ys: Cd.Val, +E: D.Env, +dy: R.Is(D.Val.den(E, env), ys), +t: R.True(Ks.Val.are_terms(ys)), +l: {Fl.Val.length(env) == n : Nat}, h: R.True(Nat.is_lt(j, n))) -> Value(env, j):
  match n j:
    case 0n 0n:
      K.ff(Value(env, 0n), h)
    case 0n 1n+q:
      K.ff(Value(env, 1n+q), h)
    case 1n+(+p) 0n:
      Mv.more.use(env, ys, E, p, e => w => Value(e, 0n), dy, t, l, v => rest => y => zs => dv => dr => ty => tr => lr => (v, ({==}, Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(y), True{}, V.val.term(E, v, y, dv), ty))))
    case 1n+(+p) 1n+(+q):
      Mv.more.use(env, ys, E, p, e => w => Value(e, 1n+q), dy, t, l, v => rest => y => zs => dv => dr => ty => tr => lr => value.at(p, q, rest, zs, E, dr, tr, lr, h))

# one value for each argument
def same.of(ds: List<&2, Bool>, +env: Fl.Val, +ys: Cd.Val, +E: D.Env, +dy: R.Is(D.Val.den(E, env), ys), +t: R.True(Ks.Val.are_terms(ys)), +l: {Fl.Val.length(env) == F.len(ds) : Nat}) -> Ta.Same(ds, ys):
  match ds:
    case Nil{}:
      Mv.none.use(env, ys, E, e => w => Ta.Same(Nil{}, w), dy, t, l, Unit{})
    case Con{+d, +r}:
      Mv.more.use(env, ys, E, F.len(r), e => w => Ta.Same(Con{d, r}, w), dy, t, l, v => rest => y => zs => dv => dr => ty => tr => lr => same.of(r, rest, zs, E, dr, tr, lr))

# the levels name them
def levels.if(+env: Fl.Val, +ys: Cd.Val, +E: D.Env, dy: R.Is(D.Val.den(E, env), ys), t: R.True(Ks.Val.are_terms(ys)), h: T.Longer(env, env)) -> {Fl.Atom.vals(env, Dr.Levels.of(Fl.Val.length(env), 0n)) == Some{env} : Maybe<&2, Fl.Val>}:
  (+vs, +e) = h
  %Equal.sym(Fl.Val, env, Fl.Val.append(env, vs), e) : {Fl.Atom.vals(_, Dr.Levels.of(Fl.Val.length(env), 0n)) == Some{env} : Maybe<&2, Fl.Val>}
  Pn.first.vals(env, vs, E, ys, dy, t)

def levels.of(+env: Fl.Val, +ys: Cd.Val, +E: D.Env, dy: R.Is(D.Val.den(E, env), ys), t: R.True(Ks.Val.are_terms(ys)), +n: Nat, l: {Fl.Val.length(env) == n : Nat}) -> {Fl.Atom.vals(env, Dr.Levels.of(n, 0n)) == Some{env} : Maybe<&2, Fl.Val>}:
  %l : {Fl.Atom.vals(env, Dr.Levels.of(_, 0n)) == Some{env} : Maybe<&2, Fl.Val>}
  levels.if(env, ys, E, dy, t, Dt.longer.refl(env))

# Tests
# -----

def test.pick(b: Bool, +u: Nt.Num, +i: Nat, +v: Fl.Val, +env: Fl.Val, -h: Fl.Code, -no: Fl.Code, -p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, -fs: List<&2, Fl.Frame>, e: {Fl.Val.is_num(u, v) == b : Bool}, a: {Fl.Val.at(env, i) == Some{v} : Maybe<&2, Fl.Val>},
  rn: N.Runs(p, x, n, q, Fl.State{no, env, fs}), ry: @f: R.True(D.Sort.has(Dr.Sort.num{u}, Fl.Val.at(env, i))) -> N.Runs(p, x, n, q, Fl.State{h, env, fs})) -> N.Runs(p, x, n, q, Fl.State{Ma.pick(b, h, no), env, fs}):
  match b:
    case True{}:
      ry((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, i), Some{v}, a) : R.True(D.Sort.has(Dr.Sort.num{u}, _)); e))
    case False{}:
      rn

# the block goes on with yes when its values are of the kinds ks, else with no
def tests.runs(ks: Dr.Kinds(), +i: Nat, +no: Fl.Code, +yes: Fl.Code, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +ys: Cd.Val, +dy: R.Is(D.Val.den(R.Cx.env(x), env), ys), +t: R.True(Ks.Val.are_terms(ys)), +lv: {Fl.Val.length(env) == m : Nat}, +l: Ki.Le(Nat.add(List.length(&2, Maybe<&2, Nt.Num>, ks), i), m),
  +rn: N.Runs(p, x, n, q, Fl.State{no, env, fs}), ry: @h: Lp.Kinds.from(ks, env, i) -> N.Runs(p, x, n, q, Fl.State{yes, env, fs})) -> N.Runs(p, x, n, q, Fl.State{Dr.Kinds.code(ks, i, no, yes), env, fs}):
  match ks:
    case Nil{}:
      ry(Unit{})
    case Con{None{}, +rest}:
      tests.runs(rest, 1n+i, no, yes, p, x, n, q, env, fs, m, ys, dy, t, lv, (%Equal.sym(Nat, Nat.add(List.length(&2, Maybe<&2, Nt.Num>, rest), 1n+i), 1n+Nat.add(List.length(&2, Maybe<&2, Nt.Num>, rest), i), K.add_succ(List.length(&2, Maybe<&2, Nt.Num>, rest), i)) : Ki.Le(_, m); l), rn, h => ry(({==}, h)))
    case Con{Some{+u}, +rest}:
      Ki.sig.use(Fl.Val, v => R.P2({Fl.Val.at(env, i) == Some{v} : Maybe<&2, Fl.Val>}, R.True(Fl.Val.is_term(v))), N.Runs(p, x, n, q, Fl.State{Dr.Kinds.code(Con{Some{u}, rest}, i, no, yes), env, fs}),
        value.at(m, i, env, ys, R.Cx.env(x), dy, t, lv, Ki.lt.of(i, m, Ki.le.trans(1n+i, 1n+Nat.add(List.length(&2, Maybe<&2, Nt.Num>, rest), i), m, Ki.le.after(List.length(&2, Maybe<&2, Nt.Num>, rest), i), l))),
        v => w => Ki.p2.use({Fl.Val.at(env, i) == Some{v} : Maybe<&2, Fl.Val>}, R.True(Fl.Val.is_term(v)), N.Runs(p, x, n, q, Fl.State{Dr.Kinds.code(Con{Some{u}, rest}, i, no, yes), env, fs}), w,
          a => ft => Ma.num.runs(u, i, Dr.Kinds.code(rest, 1n+i, no, yes), no, p, x, n, q, env, fs, v, a, ft,
            test.pick(Fl.Val.is_num(u, v), u, i, v, env, Dr.Kinds.code(rest, 1n+i, no, yes), no, p, x, n, q, fs, {==}, a, rn,
              f => tests.runs(rest, 1n+i, no, yes, p, x, n, q, env, fs, m, ys, dy, t, lv, (%Equal.sym(Nat, Nat.add(List.length(&2, Maybe<&2, Nt.Num>, rest), 1n+i), 1n+Nat.add(List.length(&2, Maybe<&2, Nt.Num>, rest), i), K.add_succ(List.length(&2, Maybe<&2, Nt.Num>, rest), i)) : Ki.Le(_, m); l), rn, h => ry((f, h)))))))

# Jumps
# -----

def f0(k: List<&2, Word(8n)>) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, k, 0n}

def fu(k: List<&2, Word(8n)>, u: Nat) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, k, 1n+u}

# the block ends with a jump to a block of a smaller rank, which starts at the same place of K
# with the same values
def goes.runs(+k: List<&2, Word(8n)>, +u: Nat, +b: Dr.Body, +t2: Dr.Tab, +sl: Bool, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, own: W.Own(R.Cx.env(x), fu(k, u), Dr.Tpl{Fl.Way.run{}, b, t2, sl}), be: N.Below(R.Cx.env(x), False{}, fs, kf),
  pl: R.Place(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, x, n, env, kf), lt: R.True(Nat.is_lt(N.Slow.rank(sl), q)), +as: List<&2, Fl.Atom>, a: {Fl.Atom.vals(env, as) == Some{env} : Maybe<&2, Fl.Val>}) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.jump{fu(k, u), as}, env, fs}):
  (spec, o1) = own
  (gets, o2) = o1
  (_, gives) = o2
  Rk.end(p, x, n, q, Fl.State{Fl.Code.jump{fu(k, u), as}, env, fs}, (env, (a, (Dr.Tpl{Fl.Way.run{}, b, t2, sl}, (n, (kf, ({==}, (Pn.later.same(n, q, N.Slow.rank(sl), lt),
    (spec, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), fu(k, u)), False{}, gives) : N.Below(R.Cx.env(x), _, fs, kf); be),
      ((%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), fu(k, u)), D.Fit.terms{}, gets) : N.Place(_, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, x, n, env, kf); pl), Unit{})))))))))))

# The block
# ---------

def lt.less(q: Nat, h: R.True(Nat.is_lt(1n, q))) -> R.True(Nat.is_lt(0n, q)):
  match q:
    case 0n:
      h
    case 1n+_:
      {==}

# u: the block that knows the kinds ks; v: the plain version
def code(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, ks: Dr.Kinds(), u: Nat, v: Nat) -> Fl.Code:
  +as = Dr.Levels.of(F.len(ds), 0n)
  Dr.Kinds.code(ks, 0n, Fl.Code.jump{fu(k, v), as}, Fl.Code.jump{fu(k, u), as})

# the block starts with the values env, which are ys in K, where K calls the def
def block.vals(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ks: Dr.Kinds(), +u: Nat, +v: Nat, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +ys: Cd.Val, +dy: R.Is(D.Val.den(R.Cx.env(x), env), ys), +t: R.True(Ks.Val.are_terms(ys)),
  +l: {Fl.Val.length(env) == F.len(ds) : Nat}, +lk: {List.length(&2, Maybe<&2, Nt.Num>, ks) == F.len(ds) : Nat}, +ou: W.Own(R.Cx.env(x), fu(k, u), Dr.Loop.tpl(k, ds, ks)), +ov: W.Own(R.Cx.env(x), fu(k, v), Dr.Loop.plain(k, ds)), +be: N.Below(R.Cx.env(x), False{}, fs, kf),
  +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf) : Cd.Step}, +m: R.Held(x, n, 4n, R.Gives(Sy.one(Ta.zip(ds, ys)), kf)), +q: Nat, +lt: R.True(Nat.is_lt(1n, q))) -> N.Runs(p, x, n, q, Fl.State{code(k, ds, ks, u, v), env, fs}):
  +E = R.Cx.env(x)
  +s = {same.of(ds, env, ys, E, dy, t, l) : Ta.Same(ds, ys)}
  +a = {levels.of(env, ys, E, dy, t, F.len(ds), l) : {Fl.Atom.vals(env, Dr.Levels.of(F.len(ds), 0n)) == Some{env} : Maybe<&2, Fl.Val>}}
  +l0 = Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), 0n))
  tests.runs(ks, 0n, Fl.Code.jump{fu(k, v), Dr.Levels.of(F.len(ds), 0n)}, Fl.Code.jump{fu(k, u), Dr.Levels.of(F.len(ds), 0n)}, p, x, n, q, env, fs, F.len(ds), ys, dy, t, l,
    (%Equal.sym(Nat, Nat.add(List.length(&2, Maybe<&2, Nt.Num>, ks), 0n), List.length(&2, Maybe<&2, Nt.Num>, ks), K.add_zero(List.length(&2, Maybe<&2, Nt.Num>, ks))) : Ki.Le(_, F.len(ds)); %Equal.sym(Nat, List.length(&2, Maybe<&2, Nt.Num>, ks), F.len(ds), lk) : Ki.Le(_, F.len(ds)); Ki.le.refl(F.len(ds))),
    goes.runs(k, v, Dr.Body.args{k, l0}, Dr.Tab.args(F.len(ds)), True{}, p, x, n, q, env, fs, kf, ov, be, Lp.body.place(k, ds, Dr.Tab.args(F.len(ds)), True{}, x, n, env, ys, kf, dy, s, t, Lp.plain.names(ds, E, env, ys, dy, s), k0, m), lt.less(q, lt), Dr.Levels.of(F.len(ds), 0n), a),
    h => goes.runs(k, u, Dr.Body.args{k, l0}, Dr.Tab.kinds(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n}), False{}, p, x, n, q, env, fs, kf, ou, be, Lp.body.place(k, ds, Dr.Tab.kinds(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n}), False{}, x, n, env, ys, kf, dy, s, t, Lp.kinds.names(ks, ds, E, env, ys, dy, s, h, lk), k0, m), lt, Dr.Levels.of(F.len(ds), 0n), a))

# K is at the start of the def's code there, and held the list of the arguments
def held.at(+c: Cd.Code, +x: R.Cx, -n: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, e: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step}, h: R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n)))) -> R.Held(x, n, 4n, R.Gives(Sy.one(xs), kf)):
  (%e : R.Held(x, n, 4n, R.Step.size(_)); h)

def count.is(+ds: List<&2, Bool>, -c: Cd.Code) -> {Dr.Tpl.count(Dr.Def.entry(ds, c)) == F.len(ds) : Nat}:
  Equal.cong(Dr.Tab, Nat, z => Dr.Tab.vals(z), Dr.Tab.args(F.len(ds)), Go.table(ds), Go.args.tab(F.len(ds)))

# d has the first argument e, and the others r
def block.open(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +d: Cd.Def, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), +u: Nat, +v: Nat, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +hd: {Cd.Def.find(R.Cx.defs(x), k) == Some{d} : Maybe<&2, Cd.Def>},
  +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k)) == Con{e, r} : List<&2, Bool>}, +lk: {List.length(&2, Maybe<&2, Nt.Num>, ks) == 1n+F.len(r) : Nat}, +ou: W.Own(R.Cx.env(x), fu(k, u), Dr.Loop.tpl(k, Con{e, r}, ks)), +ov: W.Own(R.Cx.env(x), fu(k, v), Dr.Loop.plain(k, Con{e, r})),
  cl: R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n))), o: Ma.Open(Con{e, r}, Dr.Def.code(d), x, n, env, fs, kf)) -> N.Runs(p, x, n, 3n, Fl.State{code(k, Con{e, r}, ks, u, v), env, fs}):
  (+ys, o1) = o
  (+dy, o2) = o1
  (+t, o3) = o2
  (l0, o4) = o3
  (+pos, o5) = o4
  (+be, _) = o5
  +ds = {Con{e, r} : List<&2, Bool>}
  +c = Dr.Def.code(d)
  +E = R.Cx.env(x)
  +l = {Equal.trans(Nat, Fl.Val.length(env), Dr.Tpl.count(Dr.Def.entry(ds, c)), F.len(ds), l0, count.is(ds, c)) : {Fl.Val.length(env) == F.len(ds) : Nat}}
  +s = {same.of(ds, env, ys, E, dy, t, l) : Ta.Same(ds, ys)}
  +g = {Ma.def.call(~limits, d, E, k, Ta.zip(ds, ys), kf, hd, e, r, na) : {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}} : Cd.Step}}
  +k0 = {Ma.call.at(ds, c, k, x, n, env, ys, kf, pos, dy, s, t, g) : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf) : Cd.Step}}
  block.vals(k, ds, ks, u, v, p, x, n, env, fs, kf, ys, dy, t, l, lk, ou, ov, be, k0,
    held.at(c, x, n, Ta.zip(ds, ys), kf, Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf), Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}, k0, g), cl), 3n, {==})

def block.at(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +d: Cd.Def, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), +u: Nat, +v: Nat, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +hd: {Cd.Def.find(R.Cx.defs(x), k) == Some{d} : Maybe<&2, Cd.Def>},
  +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k)) == Con{e, r} : List<&2, Bool>}, +lk: {List.length(&2, Maybe<&2, Nt.Num>, ks) == 1n+F.len(r) : Nat}, mine: W.Own(R.Cx.env(x), f0(k), Dr.Def.entry(Con{e, r}, Dr.Def.code(d))), +ou: W.Own(R.Cx.env(x), fu(k, u), Dr.Loop.tpl(k, Con{e, r}, ks)),
  +ov: W.Own(R.Cx.env(x), fu(k, v), Dr.Loop.plain(k, Con{e, r})), +b: N.Begins(f0(k), Dr.Def.entry(Con{e, r}, Dr.Def.code(d)), x, n, env, fs, kf)) -> N.Runs(p, x, n, 3n, Fl.State{code(k, Con{e, r}, ks, u, v), env, fs}):
  (_, b1) = b
  (_, b2) = b1
  (_, cl) = b2
  block.open(~limits, k, d, e, r, ks, u, v, p, x, n, env, fs, kf, hd, na, lk, ou, ov, cl, Ma.open(Con{e, r}, Dr.Def.code(d), k, x, n, env, fs, kf, mine, b))

def block.of(~limits: Cfg.Limits, +E: D.Env, +k: List<&2, Word(8n)>, +d: Cd.Def, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), +u: Nat, +v: Nat, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +q: {R.Cx.env(x) == E : D.Env}, hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>},
  na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == Con{e, r} : List<&2, Bool>}, lk: {List.length(&2, Maybe<&2, Nt.Num>, ks) == 1n+F.len(r) : Nat}, mine: W.Own(E, f0(k), Dr.Def.entry(Con{e, r}, Dr.Def.code(d))), ou: W.Own(E, fu(k, u), Dr.Loop.tpl(k, Con{e, r}, ks)), ov: W.Own(E, fu(k, v), Dr.Loop.plain(k, Con{e, r})),
  b: N.Begins(f0(k), Dr.Def.entry(Con{e, r}, Dr.Def.code(d)), x, n, env, fs, kf)) -> N.Runs(p, x, n, 3n, Fl.State{code(k, Con{e, r}, ks, u, v), env, fs}):
  +s = Equal.sym(D.Env, R.Cx.env(x), E, q)
  block.at(~limits, k, d, e, r, ks, u, v, p, x, n, env, fs, kf, (%s : {Cd.Def.find(D.Env.defs(_), k) == Some{d} : Maybe<&2, Cd.Def>}; hd), (%s : {Fc.Info.args(D.Info.of(~limits, D.Env.book(_), k)) == Con{e, r} : List<&2, Bool>}; na), lk,
    (%s : W.Own(_, f0(k), Dr.Def.entry(Con{e, r}, Dr.Def.code(d))); mine), (%s : W.Own(_, fu(k, u), Dr.Loop.tpl(k, Con{e, r}, ks)); ou), (%s : W.Own(_, fu(k, v), Dr.Loop.plain(k, Con{e, r})); ov), b)

# LEMMA: it does what K does
def block.right(~limits: Cfg.Limits, +E: D.Env, +k: List<&2, Word(8n)>, +d: Cd.Def, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), +u: Nat, +v: Nat, +p: Fs.Prog, +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>}, +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == Con{e, r} : List<&2, Bool>},
  +lk: {List.length(&2, Maybe<&2, Nt.Num>, ks) == 1n+F.len(r) : Nat}, +mine: W.Own(E, f0(k), Dr.Def.entry(Con{e, r}, Dr.Def.code(d))), +ou: W.Own(E, fu(k, u), Dr.Loop.tpl(k, Con{e, r}, ks)), +ov: W.Own(E, fu(k, v), Dr.Loop.plain(k, Con{e, r}))) ->
  N.Block.right(p, E, f0(k), Dr.Def.entry(Con{e, r}, Dr.Def.code(d)), code(k, Con{e, r}, ks, u, v)):
  x => n => env => fs => kf => q => b => real => block.of(~limits, E, k, d, e, r, ks, u, v, p, x, n, env, fs, kf, q, hd, na, lk, mine, ou, ov, b)
