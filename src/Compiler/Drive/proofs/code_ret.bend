# Drive, codes: values for frames
# ===============================
#
# The first frame of a state gets a value (Dr.St.ret): it goes on in a copy of its code,
# or the block ends with a jump to the block of the frames, or with the value.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./waits.bend as Wa
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_act.bend as Ac
import ./code_tail.bend as Ta
import ./code_pop.bend as Po
# the laws of other packages that the proofs use are filled in these files
import ./tab_join.bend as Tj

# The end of the block
# --------------------

# the block ends with the value v of the symbol y, which the frames gs get
def ret.end(as: List<&2, Fl.Atom>, +x: R.Cx, +env: Fl.Val, +n: Nat, +v: Cd.Val, +gs: List<&2, Cd.Frame>, i: Ta.Each(as, R.Cx.env(x), env, Sy.one(v)), w: R.True(Ks.Val.are_terms(Sy.one(v))), l: Ki.Lt(R.Cx.start(x), n),
  k: {R.Cx.at(x, n) == Cd.Step.ret(v, gs) : Cd.Step}, m: R.Held(x, n, 4n, R.Hands(v, gs))) -> R.End.is(Dr.Fin.end(Dr.Fin.ret{}, as), x, env, gs):
  match as:
    case Nil{}:
      Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.ret{}, Nil{}), x, env, gs), i)
    case Con{+a, rest}:
      (p, _) = i
      (v, ((p, K.and.l(Ks.Val.is_term(v), True{}, w)), (n, (l, (k, m)))))

# the block of a state that has done a step did one since its start
def went.now(+go: Bool, -x: R.Cx, -n: Nat, w: R.Went(go, x, n), q: {go == True{} : Bool}) -> Ki.Lt(R.Cx.start(x), n):
  (%q : R.Went(_, x, n); w : R.Went(True{}, x, n))

# a state whose frames get the value of y ends with it
def tail.ret(~limits: Cfg.Limits, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.val{y}, fs, t, o}, x, env, r, n)) ->
  R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.val{y}, fs, t, o}, Dr.Mode.goes(o), [y], Dr.Fin.ret{}), x, env):
  St.ok.use(Dr.Run.val{y}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.val{y}, fs, t, o}, Dr.Mode.goes(o), [y], Dr.Fin.ret{}), x, env), h,
    tb => at => w => m => tk => p => St.give.use(y, fs, t, o, x, r, n, R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.val{y}, fs, t, o}, Dr.Mode.goes(o), [y], Dr.Fin.ret{}), x, env), at,
      v => gs => a => b => k => Ta.tail.ok(~limits, Dr.Run.val{y}, fs, t, o, Dr.Mode.goes(o), [y], Dr.Fin.ret{}, x, env, r, n, h, gs, a, Sy.one(v), Sy.syms.one(y, R.Cx.defs(x), r, v, b), Unit{},
        as => i => u => q => ret.end(as, x, env, n, v, gs, i, u, went.now(Dr.Mode.goes(o), x, n, w, q), k, Po.room.val(y, fs, Dr.Mode.start(o), x, r, n, m, gs, a, v, b)))))

# The block of the frames
# -----------------------

# a jump to the block g with the value at a, on the frames gs
def join.goto(~limits: Cfg.Limits, +y: Dr.Sym, +f: Dr.Fr, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.val{y}, Con{f, fs}, t, o}, x, env, r, n),
  +w: R.Went(Dr.Mode.goes(o), x, n), +v: Cd.Val, +hs: List<&2, Cd.Frame>, +k: {R.Cx.at(x, n) == Cd.Step.ret(v, hs) : Cd.Step}, +m: R.Held(x, n, 4n, R.Hands(v, hs)), +gs: List<&2, Cd.Frame>, +a: St.Below(Dr.Frs.older(~limits, Con{f, fs}), x, r, gs),
  +g: Dr.Tpl, +as: List<&2, Fl.Atom>, +j: T.Jumps(g, as, False{}, x, env, gs, Cd.Step.ret(v, hs), R.Hands(v, hs))) ->
  R.Act.is(Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{f, fs}, t, o}), Dr.Frs.older(~limits, Con{f, fs})), Dr.Mode.goes(o), Dr.St{Dr.Run.val{y}, Con{f, fs}, t, o}, Dr.End.goto{g, as}), x, env):
  Ta.push.ok(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), Dr.Run.val{y}, Con{f, fs}, t, o, Dr.Mode.goes(o), Dr.Frs.older(~limits, Con{f, fs}), Dr.End.goto{g, as}, x, env, r, n, h, gs, a, Wa.need.fine(Dr.Frs.older(~limits, Con{f, fs}), Dr.End.goto{g, as}, R.Cx.defs(x), r, R.Cx.frames(x), gs, a, Wa.drop.fine(Con{f, fs}, True{}, Cfg.limit(~Dr.Frs.room(limits)))),
    q => Ta.enters.of(g, as, False{}, x, env, gs, Cd.Step.ret(v, hs), R.Hands(v, hs), j, n, went.now(Dr.Mode.goes(o), x, n, w, q), k, m))

def join.few(~limits: Cfg.Limits, few: Bool, +y: Dr.Sym, +f: Dr.Fr, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.val{y}, Con{f, fs}, t, o}, x, env, r, n),
  +g: Dr.Tpl, +as: List<&2, Fl.Atom>,
  j: R.Act.is(Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{f, fs}, t, o}), Dr.Frs.older(~limits, Con{f, fs})), Dr.Mode.goes(o), Dr.St{Dr.Run.val{y}, Con{f, fs}, t, o}, Dr.End.goto{g, as}), x, env)) ->
  R.Act.is(Dr.St.join.if(~limits, few, Dr.St{Dr.Run.val{y}, Con{f, fs}, t, o}, y, g, as), x, env):
  match few:
    case True{}:
      j
    case False{}:
      tail.ret(~limits, y, Con{f, fs}, t, o, x, env, r, n, h)

# m: the template of the block of the first frames. Else the value goes to a copy
def join.made(~limits: Cfg.Limits, m: Dr.Made, +y: Dr.Sym, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n), +w: R.Went(Dr.Mode.goes(o), x, n), +v: Cd.Val, +hs: List<&2, Cd.Frame>, +k: {R.Cx.at(x, n) == Cd.Step.ret(v, hs) : Cd.Step},
  +l: R.Held(x, n, 4n, R.Hands(v, hs)), +gs: List<&2, Cd.Frame>, +a: St.Below(Dr.Frs.older(~limits, Con{Dr.Fr{f, vs, mk}, fs}), x, r, gs), +at: Fl.Atom,
  j: T.Made.jumps(T.Made.first(m, at), False{}, x, env, r, gs, Cd.Step.ret(v, hs), R.Hands(v, hs))) ->
  R.Act.is(Dr.St.join.made(~limits, m, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, [at]), x, env):
  match m:
    case Dr.Made.ok{+g, +bs}:
      join.few(~limits, Nat.is_le(List.length(&2, Fl.Atom, Con{at, bs}), Cfg.limit(~Dr.Jump.limit(limits))), y, Dr.Fr{f, vs, mk}, fs, t, o, x, env, r, n, h, g, Con{at, bs},
        join.goto(~limits, y, Dr.Fr{f, vs, mk}, fs, t, o, x, env, r, n, h, w, v, hs, k, l, gs, a, g, Con{at, bs}, j))
    case Dr.Made.miss{+i, _}:
      Ac.task.act(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n, h, i, j)
    case Dr.Made.no{}:
      Po.pop.ok(y, f, vs, mk, fs, t, o, x, env, r, n, h)

def later(fs: List<&2, Dr.Fr>) -> List<&2, Dr.Fr>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# the frames after the first one that go into its block
def top.rest(~limits: Cfg.Limits, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>) -> List<&2, Dr.Fr>:
  later(Dr.Frs.top(~limits, Con{Dr.Fr{f, vs, mk}, fs}))

def join.one(~limits: Cfg.Limits, as: List<&2, Fl.Atom>, +y: Dr.Sym, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n), +w: R.Went(Dr.Mode.goes(o), x, n), +v: Cd.Val, +hs: List<&2, Cd.Frame>, +a: St.Below(Con{Dr.Fr{f, vs, mk}, fs}, x, r, hs),
  +k: {R.Cx.at(x, n) == Cd.Step.ret(v, hs) : Cd.Step}, +l: R.Held(x, n, 4n, R.Hands(v, hs)), i: Ta.Each(as, R.Cx.env(x), env, Sy.one(v)), u: R.True(Ks.Val.are_terms(Sy.one(v)))) ->
  R.Act.is(Dr.St.join.made(~limits, Dr.Frs.tpl(~limits, t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), x, env):
  match as:
    case Con{+at, Nil{}}:
      (p, _) = i
      Ki.sig.use(List<&2, Cd.Frame>, gs => R.P2({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(~limits, Con{Dr.Fr{f, vs, mk}, fs}), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
        {D.Frs.den(R.Cx.defs(x), r, Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)}, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}),
        R.Act.is(Dr.St.join.made(~limits, Dr.Frs.tpl(~limits, t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, [at]), x, env),
        Ta.frs.part(Con{Dr.Fr{f, vs, mk}, fs}, Dr.Frs.count(Con{Dr.Fr{f, vs, mk}, fs}, True{}, Cfg.limit(~Dr.Frs.room(limits))), R.Cx.defs(x), r, R.Cx.frames(x), hs, a),
        gs => q => Ki.p2.use({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(~limits, Con{Dr.Fr{f, vs, mk}, fs}), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
          {D.Frs.den(R.Cx.defs(x), r, Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)}, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>},
          R.Act.is(Dr.St.join.made(~limits, Dr.Frs.tpl(~limits, t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, [at]), x, env), q,
          b => c => join.made(~limits, Dr.Frs.tpl(~limits, t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), y, f, vs, mk, fs, t, o, x, env, r, n, h, w, v, hs, k, l, gs, b, at,
            T.join.ok(~limits, t, x, env, r, St.tab.of(Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o, x, env, r, n, h), Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}), Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs), gs, hs, c, at, v, p,
              K.and.l(Ks.Val.is_term(v), True{}, u)))))
    case Nil{}:
      Empty.absurd(R.Act.is(Dr.St.join.made(~limits, Dr.Frs.tpl(~limits, t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, Nil{}), x, env), i)
    case Con{+at, Con{+at2, +rest}}:
      (_, q) = i
      Empty.absurd(R.Act.is(Dr.St.join.made(~limits, Dr.Frs.tpl(~limits, t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, Con{at, Con{at2, rest}}), x, env), q)

def tab.is(+u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode) -> {Dr.St.tab(Dr.St{u, fs, t, o}) == t : Dr.Tab}:
  {==}

def top.is(~limits: Cfg.Limits, +y: Dr.Sym, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode) -> {Dr.Frs.top(~limits, Dr.St.frames(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})) == Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)} : List<&2, Dr.Fr>}:
  {==}

def join.got(~limits: Cfg.Limits, g: Dr.Got, +y: Dr.Sym, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n), +w: R.Went(Dr.Mode.goes(o), x, n), +v: Cd.Val, +hs: List<&2, Cd.Frame>, +a: St.Below(Con{Dr.Fr{f, vs, mk}, fs}, x, r, hs),
  +k: {R.Cx.at(x, n) == Cd.Step.ret(v, hs) : Cd.Step}, +l: R.Held(x, n, 4n, R.Hands(v, hs)), q: T.Got.is(g, x, env, r, Sy.one(v))) ->
  R.Act.is(Dr.St.join.got(~limits, g, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env):
  match g:
    case Dr.Got.ok{+as}:
      Ki.p2.use(Sigma<&2, &2, Fl.Val, us => R.Atoms.are(R.Cx.env(x), env, as, us, Sy.one(v))>, R.True(Ks.Val.are_terms(Sy.one(v))), R.Act.is(Dr.St.join.got(~limits, Dr.Got.ok{as}, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env), q,
        i => u => (%Equal.sym(Dr.Act, Dr.St.join.got(~limits, Dr.Got.ok{as}, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), Dr.St.join.made(~limits, Dr.Frs.tpl(~limits, Dr.St.tab(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}), Fl.Way.run{}, Dr.Frs.top(~limits, Dr.St.frames(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), Fu.join.is(~limits, as, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y)) : R.Act.is(_, x, env);
          %Equal.sym(Dr.Tab, Dr.St.tab(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}), t, tab.is(Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o)) : R.Act.is(Dr.St.join.made(~limits, Dr.Frs.tpl(~limits, _, Fl.Way.run{}, Dr.Frs.top(~limits, Dr.St.frames(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), x, env);
          %Equal.sym(List<&2, Dr.Fr>, Dr.Frs.top(~limits, Dr.St.frames(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Con{Dr.Fr{f, vs, mk}, top.rest(~limits, f, vs, mk, fs)}, top.is(~limits, y, f, vs, mk, fs, t, o)) : R.Act.is(Dr.St.join.made(~limits, Dr.Frs.tpl(~limits, t, Fl.Way.run{}, _, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), x, env);
          join.one(~limits, as, y, f, vs, mk, fs, t, o, x, env, r, n, h, w, v, hs, a, k, l, Ta.each.got(as, R.Cx.env(x), env, Sy.one(v), i), u)))
    case Dr.Got.miss{+i}:
      Ac.task.act(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n, h, i, q)
    case Dr.Got.no{}:
      Unit{}

# The first frame
# ---------------

def give.if(~limits: Cfg.Limits, copy: Bool, +y: Dr.Sym, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n)) -> R.Act.is(Dr.St.give(~limits, copy, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env):
  match copy:
    case True{}:
      Po.pop.ok(y, f, vs, mk, fs, t, o, x, env, r, n, h)
    case False{}:
      St.ok.use(Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o, x, env, r, n, R.Act.is(Dr.St.join.got(~limits, Dr.Tab.atoms(t, [y]), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env), h,
        tb => at => w => m => tk => p => St.give.use(y, Con{Dr.Fr{f, vs, mk}, fs}, t, o, x, r, n, R.Act.is(Dr.St.join.got(~limits, Dr.Tab.atoms(t, [y]), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env), at,
          v => hs => a => b => k => join.got(~limits, Dr.Tab.atoms(t, [y]), y, f, vs, mk, fs, t, o, x, env, r, n, h, w, v, hs, a, k, Po.room.val(y, Con{Dr.Fr{f, vs, mk}, fs}, Dr.Mode.start(o), x, r, n, m, hs, a, v, b),
            T.atoms.ok(t, x, env, r, tb, [y], Sy.one(v), Sy.syms.one(y, R.Cx.defs(x), r, v, b)))))

# the first frame gets the value y
def A.ret.ok(limits, x, u, fs, t, o, y, env, r, n, h):
  match fs:
    case Nil{}:
      tail.ret(~limits, y, Nil{}, t, o, x, env, r, n, h)
    case Con{Dr.Fr{+f, +vs, +mk}, +rest}:
      give.if(~limits, Dr.Bool.any(Bool.not(Bool.and(Dr.Mark.is_two(mk), Dr.Mode.goes(o))), u => Dr.Fr.copies(~limits, Dr.Tab.look(t, y), f, vs)), y, f, vs, mk, rest, t, o, x, env, r, n, h)
