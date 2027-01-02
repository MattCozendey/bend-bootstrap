# Drive, codes: values for frames
# ===============================
#
# The first frame of a state gets a value (Dr.St.ret): it goes on in a copy of its code,
# or the block ends with a jump to the block of the frames, or with the value.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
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
import ../../../Shared/proofs/split.bend as By

# The end of the block
# --------------------

# the block ends with the value v of the symbol y, which the frames gs get

# the block of a state that has done a step did one since its start
def went.now(+go: Bool, -x: R.Cx, -n: Nat, w: R.Went(go, x, n), q: {go == True{} : Bool}) -> Ki.Lt(R.Cx.start(x), n):
  (%q : R.Went(_, x, n); w : R.Went(True{}, x, n))

# a state whose frames get the value of y ends with it
def tail.ret(+y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.val{y}, fs, t, o}, x, env, r, n)) ->
  R.Act.is(Dr.St.tail(Dr.St{Dr.Run.val{y}, fs, t, o}, Dr.Mode.goes(o), [y], Dr.Fin.ret{}), x, env):
  St.ok.use(Dr.Run.val{y}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(Dr.St{Dr.Run.val{y}, fs, t, o}, Dr.Mode.goes(o), [y], Dr.Fin.ret{}), x, env), h,
    tb => at => w => m => tk => p => St.give.use(y, fs, t, o, x, r, n, R.Act.is(Dr.St.tail(Dr.St{Dr.Run.val{y}, fs, t, o}, Dr.Mode.goes(o), [y], Dr.Fin.ret{}), x, env), at,
      +v => gs => a => b => k => Ta.tail.ok(Dr.Run.val{y}, fs, t, o, Dr.Mode.goes(o), [y], Dr.Fin.ret{}, x, env, r, n, h, gs, a, Sy.one(v), Sy.syms.one(y, R.Cx.defs(x), r, v, b),
        as => i => u => q => {\{Nil: i2 => Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.ret{}, Nil{}), x, env, gs), i2); \{Con: +a2 => _ => \{Tuple: p2 => _ => (v, ((p2, K.and.l(Ks.Val.is_term(v), True{}, u)), (n, (went.now(Dr.Mode.goes(o), x, n, w, q), (k, Po.room.val(y, fs, Dr.Mode.start(o), x, r, n, m, gs, a, v, b)))))); \{}}; \{}}} : @as2: List<&2, Fl.Atom> -> @i2: Ta.Each(as2, R.Cx.env(x), env, Sy.one(v)) -> R.End.is(Dr.Fin.end(Dr.Fin.ret{}, as2), x, env, gs)}(as, i))))

# the frames after the first one that go into its block
def top.rest(+f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>) -> List<&2, Dr.Fr>:
  {\{Nil: Nil{}; \{Con: _ => rest => rest; \{}}} : @fs2: List<&2, Dr.Fr> -> List<&2, Dr.Fr>}(Dr.Frs.top(Con{Dr.Fr{f, vs, mk}, fs}))

def join.one(as: List<&2, Fl.Atom>, +y: Dr.Sym, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n), +w: R.Went(Dr.Mode.goes(o), x, n), +v: Cd.Val, +hs: List<&2, Cd.Frame>, +a: St.Below(Con{Dr.Fr{f, vs, mk}, fs}, x, r, hs),
  +k: {R.Cx.at(x, n) == Cd.Step.ret(v, hs) : Cd.Step}, +l: R.Held(x, n, 4n, R.Hands(v, hs)), i: Ta.Each(as, R.Cx.env(x), env, Sy.one(v)), u: R.True(Ks.Val.are_terms(Sy.one(v)))) ->
  R.Act.is(Dr.St.join.made(Dr.Frs.tpl(t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), x, env):
  match as:
    case Con{+at, Nil{}}:
      (p, _) = i
      Ki.sig.use(List<&2, Cd.Frame>, gs => R.P2({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(Con{Dr.Fr{f, vs, mk}, fs}), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
        {D.Frs.den(R.Cx.defs(x), r, Con{Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs)}, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}),
        R.Act.is(Dr.St.join.made(Dr.Frs.tpl(t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, [at]), x, env),
        Ta.frs.part(Con{Dr.Fr{f, vs, mk}, fs}, Dr.Frs.count(Con{Dr.Fr{f, vs, mk}, fs}, True{}, Dr.Frs.room()), R.Cx.defs(x), r, R.Cx.frames(x), hs, a),
        +gs => q => Ki.p2.use({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(Con{Dr.Fr{f, vs, mk}, fs}), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
          {D.Frs.den(R.Cx.defs(x), r, Con{Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs)}, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>},
          R.Act.is(Dr.St.join.made(Dr.Frs.tpl(t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, [at]), x, env), q,
          b => c => {\{Dr.Made.ok: +g => +bs => j2 => By.bool(Nat.is_le(List.length(&2, Fl.Atom, Con{at, bs}), Dr.Jump.limit()), few => R.Act.is(Dr.St.join.if(few, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, g, Con{at, bs}), x, env), Ta.push.ok(Dr.Abs.fuel(), Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o, Dr.Mode.goes(o), Dr.Frs.older(Con{Dr.Fr{f, vs, mk}, fs}), Dr.End.goto{g, Con{at, bs}}, x, env, r, n, h, gs, b, q2 => Ta.enters.of(g, Con{at, bs}, False{}, x, env, gs, Cd.Step.ret(v, hs), R.Hands(v, hs), j2, n, went.now(Dr.Mode.goes(o), x, n, w, q2), k, l)), tail.ret(y, Con{Dr.Fr{f, vs, mk}, fs}, t, o, x, env, r, n, h)); \{Dr.Made.miss: +i2 => _ => j2 => Ac.task.act(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n, h, i2, j2); \{Dr.Made.no: j2 => Po.pop.ok(y, f, vs, mk, fs, t, o, x, env, r, n, h); \{}}}} : @m2: Dr.Made -> @j2: T.Made.jumps(T.Made.first(m2, at), False{}, x, env, r, gs, Cd.Step.ret(v, hs), R.Hands(v, hs)) -> R.Act.is(Dr.St.join.made(m2, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, [at]), x, env)}(Dr.Frs.tpl(t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), T.join.ok(t, x, env, r, St.tab.of(Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o, x, env, r, n, h), Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}), Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs), gs, hs, c, at, v, p, K.and.l(Ks.Val.is_term(v), True{}, u)))))
    case Nil{}:
      Empty.absurd(R.Act.is(Dr.St.join.made(Dr.Frs.tpl(t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), x, env), i)
    case Con{_, Con{_, _}}:
      (_, q) = i
      Empty.absurd(R.Act.is(Dr.St.join.made(Dr.Frs.tpl(t, Fl.Way.run{}, Con{Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs)}, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), x, env), q)

# The first frame
# ---------------

def give.if(copy: Bool, +y: Dr.Sym, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n)) -> R.Act.is(Dr.St.give(copy, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env):
  match copy:
    case True{}:
      Po.pop.ok(y, f, vs, mk, fs, t, o, x, env, r, n, h)
    case False{}:
      St.ok.use(Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o, x, env, r, n, R.Act.is(Dr.St.join.got(Dr.Tab.atoms(t, [y]), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env), h,
        tb => at => w => m => tk => p => St.give.use(y, Con{Dr.Fr{f, vs, mk}, fs}, t, o, x, r, n, R.Act.is(Dr.St.join.got(Dr.Tab.atoms(t, [y]), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env), at,
          +v => hs => a => b => k => {\{Dr.Got.ok: +as => q2 => Ki.p2.use(Sigma<&2, &2, Fl.Val, us => R.Atoms.are(R.Cx.env(x), env, as, us, Sy.one(v))>, R.True(Ks.Val.are_terms(Sy.one(v))), R.Act.is(Dr.St.join.got(Dr.Got.ok{as}, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env), q2, i => u => (%Equal.sym(Dr.Act, Dr.St.join.got(Dr.Got.ok{as}, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), Dr.St.join.made(Dr.Frs.tpl(Dr.St.tab(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}), Fl.Way.run{}, Dr.Frs.top(Dr.St.frames(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), Fu.join.is(as, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y)) : R.Act.is(_, x, env); %Equal.sym(Dr.Tab, Dr.St.tab(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}), t, {==}) : R.Act.is(Dr.St.join.made(Dr.Frs.tpl(_, Fl.Way.run{}, Dr.Frs.top(Dr.St.frames(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), x, env); %Equal.sym(List<&2, Dr.Fr>, Dr.Frs.top(Dr.St.frames(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Con{Dr.Fr{f, vs, mk}, top.rest(f, vs, mk, fs)}, {==}) : R.Act.is(Dr.St.join.made(Dr.Frs.tpl(t, Fl.Way.run{}, _, Dr.St.is_slow(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o})), Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y, as), x, env); join.one(as, y, f, vs, mk, fs, t, o, x, env, r, n, h, w, v, hs, a, k, Po.room.val(y, Con{Dr.Fr{f, vs, mk}, fs}, Dr.Mode.start(o), x, r, n, m, hs, a, v, b), Ta.each.got(as, R.Cx.env(x), env, Sy.one(v), i), u))); \{Dr.Got.miss: +i => q2 => Ac.task.act(Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, x, env, r, n, h, i, q2); \{Dr.Got.no: q2 => Unit{}; \{}}}} : @g2: Dr.Got -> @q2: T.Got.is(g2, x, env, r, Sy.one(v)) -> R.Act.is(Dr.St.join.got(g2, Dr.St{Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o}, y), x, env)}(Dr.Tab.atoms(t, [y]), T.atoms.ok(t, x, env, r, tb, [y], Sy.one(v), Sy.syms.one(y, R.Cx.defs(x), r, v, b)))))

# the first frame gets the value y
def A.ret.ok(x, u, fs, t, o, y, env, r, n, h):
  match fs:
    case Nil{}:
      tail.ret(y, fs, t, o, x, env, r, n, h)
    case Con{Dr.Fr{+f, +vs, +mk}, +rest}:
      give.if(Dr.Bool.any(Bool.not(Bool.and(Dr.Mark.is_two(mk), Dr.Mode.goes(o))), u => Dr.Fr.copies(Dr.Tab.look(t, y), f, vs)), y, f, vs, mk, rest, t, o, x, env, r, n, h)
