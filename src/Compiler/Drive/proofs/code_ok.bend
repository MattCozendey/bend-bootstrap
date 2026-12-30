# Drive, codes: laws code.ok and act.ok
# =====================================
#
# code.ok has one lemma for each instruction; the calls and the tests are laws of their
# own. act.ok: the tasks first, then what the state does next, or another block.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_st.bend as St
import ./code_tail.bend as Ta
import ./code_leave.bend as Le
import ./code_out.bend as Ou
import ./code_ret.bend as Re
import ./code_bind.bend as Bi
import ./code_go.bend as Go
import ./code_end.bend as Ed
import ./code_check.bend as Ch
import ./code_rfl.bend as Rf
import ./code_split.bend as Sp
import ./code_eval.bend as Ev
# the laws of other packages that the proofs use are filled in these files
import ./test_code.bend as Tt
import ./call_code.bend as Ca
import ./name_act.bend as Na

# Codes
# -----

def A.code.ok(limits, x, cx, hc, c, e, fs, t, o, env, r, n, h, hn, hm, hk):
  match c:
    case Cd.Code.ret{+a}:
      Ed.code.ret(~limits, x, cx, a, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.lit{+v}:
      Bi.code.lit(~limits, x, cx, v, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.eval{+a}:
      Ev.code.eval(~limits, x, cx, a, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.app{+d, +f, +y}:
      A.code.calls(~limits, x, cx, hc, Cd.Code.app{d, f, y}, {==}, e, fs, t, o, env, r, n, h, hn, hm)
    case Cd.Code.apply{+d, +f, +p}:
      A.code.calls(~limits, x, cx, hc, Cd.Code.apply{d, f, p}, {==}, e, fs, t, o, env, r, n, h, hn, hm)
    case Cd.Code.call{+k, +as}:
      A.code.calls(~limits, x, cx, hc, Cd.Code.call{k, as}, {==}, e, fs, t, o, env, r, n, h, hn, hm)
    case Cd.Code.jump{+k}:
      A.code.calls(~limits, x, cx, hc, Cd.Code.jump{k}, {==}, e, fs, t, o, env, r, n, h, hn, hm)
    case Cd.Code.push{+f, +as, +c2}:
      Bi.code.push(~limits, x, cx, f, as, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.tup{+q, +a, +b, +c2}:
      Bi.code.tup(~limits, x, cx, q, a, b, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.con{+a, +b, +c2}:
      Bi.code.con(~limits, x, cx, a, b, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.clo{+d, +f, +as, +c2}:
      Bi.code.clo(~limits, x, cx, d, f, as, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.exp{+f, +as, +c2}:
      Bi.code.exp(~limits, x, cx, f, as, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.pap{+k, +d, +a, +c2}:
      Bi.code.pap(~limits, x, cx, k, d, a, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.open{+a, +c2}:
      Go.code.open(~limits, x, cx, a, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.split{+d, +a, +c2}:
      Sp.code.split(~limits, x, cx, d, a, c2, e, fs, t, o, env, r, n, h, hn, hm, hk)
    case Cd.Code.unpair{+a, +c2}:
      Sp.code.unpair(~limits, x, cx, a, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.data{+a, +c2}:
      Ch.code.data(~limits, x, cx, a, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.mat{+a, +k, +c1, +c2}:
      A.code.tests(~limits, x, cx, hc, Cd.Code.mat{a, k, c1, c2}, {==}, e, fs, t, o, env, r, n, h, hn, hm)
    case Cd.Code.case{+a, +k, +j, +c1, +c2}:
      A.code.tests(~limits, x, cx, hc, Cd.Code.case{a, k, j, c1, c2}, {==}, e, fs, t, o, env, r, n, h, hn, hm)
    case Cd.Code.rfl{+a, +c2}:
      Rf.code.rfl(~limits, x, cx, a, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.min{+a, +b}:
      Ed.code.min(~limits, x, cx, a, b, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.cut{+as, +c2}:
      Go.code.cut(~limits, x, cx, as, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.more{+a, +c1, +c2}:
      Go.code.more(~limits, x, cx, a, c1, c2, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.stuck{}:
      Go.code.stuck(~limits, x, cx, e, fs, t, o, env, r, n, h)

# States
# ------

def run.ok(~limits: Cfg.Limits, u: Dr.Run, +x: R.Cx, +cx: Dr.Ctx, hc: R.Ctx.fits(~limits, cx, R.Cx.env(x)), +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n),
  hn: A.Sane(x, n), hm: A.Sane(x, 1n+n), hk: A.Sane(x, 2n+n)) -> R.Act.is(Dr.St.run(~limits, u, cx, Dr.St{u, fs, t, o}), x, env):
  match u:
    case Dr.Run.code{+c, +e}:
      A.code.ok(~limits, x, cx, hc, c, e, fs, t, o, env, r, n, h, hn, hm, hk)
    case Dr.Run.val{+y}:
      A.ret.ok(~limits, x, Dr.Run.val{y}, fs, t, o, y, env, r, n, h)
    case Dr.Run.app{+d, +f, +y}:
      A.call.ok(~limits, x, cx, hc, d, f, y, fs, t, o, env, r, n, h, hn)
    case Dr.Run.args{+k, +p}:
      A.args.ok(~limits, x, cx, hc, k, p, fs, t, o, env, r, n, h, hn)

def do.ok(~limits: Cfg.Limits, o: Dr.Mode, +u: Dr.Run, +x: R.Cx, +cx: Dr.Ctx, hc: R.Ctx.fits(~limits, cx, R.Cx.env(x)), +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n),
  hn: A.Sane(x, n), hm: A.Sane(x, 1n+n), hk: A.Sane(x, 2n+n)) -> R.Act.is(Dr.St.do(~limits, cx, Dr.St{u, fs, t, o}), x, env):
  match o:
    case Dr.Mode{Con{+i, +tk}, +sh, +no, +sl, +pl, +go, +ev}:
      A.build.ok(~limits, x, cx, hc, u, fs, t, Dr.Mode{tk, sh, no, sl, pl, go, ev}, i, env, r, n, h)
    case Dr.Mode{Nil{}, +sh, +no, +sl, +pl, +go, +ev}:
      run.ok(~limits, u, x, cx, hc, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, go, ev}, env, r, n, h, hn, hm, hk)

# Another block
# -------------

# a failure in place of a step
def leave.step.ok(a: Dr.Act, -x: R.Cx, +env: Fl.Val, h: R.Act.is(a, x, env)) -> R.Act.is(Dr.Leave.step(a), x, env):
  match a:
    case Dr.Act.step{_}:
      Unit{}
    case Dr.Act.bind{_, _}:
      h
    case Dr.Act.hold{_, _, _, _, _}:
      h
    case Dr.Act.fork{_, _, _}:
      h
    case Dr.Act.guard{_, _, _}:
      h
    case Dr.Act.shape{_, _, _, _, _, _, _, _}:
      h
    case Dr.Act.ask{_, _, _, _}:
      h
    case Dr.Act.memo{_}:
      h
    case Dr.Act.end{_, _}:
      h
    case Dr.Act.fields{_}:
      h
    case Dr.Act.fail{}:
      h

# the same for Dr.Leave.or
def leave.or.ok(a: Maybe<&2, Dr.Act>, -b: Unit -> Dr.Act, -x: R.Cx, +env: Fl.Val, h: A.Maybe.right(a, x, env), g: R.Act.is(b(Unit{}), x, env)) -> R.Act.is(Dr.Leave.or(a, b), x, env):
  match a:
    case Some{a0}:
      leave.step.ok(a0, x, env, h)
    case None{}:
      g

# the same for Dr.Leave.build
def leave.build.ok(e: Dr.Ent, a: Dr.Act, -x: R.Cx, +env: Fl.Val, h: R.Act.is(a, x, env)) -> R.Act.is(Dr.Leave.build(e, a), x, env):
  match e:
    case Dr.Ent{Some{_}, _, _, _}:
      h
    case Dr.Ent{None{}, nd, _, _}:
      match nd:
        case Dr.Node.any{}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.tup{_, _, _}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.row{_}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.ctor{_, _}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.norm{_}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.view{_, _}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.two{_, _, _}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.fun{_, _, _}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.pap{_, _, _}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.exp{_, _}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.part{_, _, _}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.rest{_, _}:
          h
        case Dr.Node.tail{_, _, _}:
          h
        case Dr.Node.open{_}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.prim{_, _, _}:
          leave.step.ok(a, x, env, h)
        case Dr.Node.pick{_, _, _, _, _}:
          leave.step.ok(a, x, env, h)

# a template of the state with the code c misses the name i: it is a name of the state
def miss.code(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n), +i: Nat, +g: Dr.Tpl,
  +m: {Dr.Go.tpl(~limits, t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(~limits, fs), Dr.Mode.is_slow(o)) == Dr.Made.miss{i, g} : Dr.Made}) -> R.Named(r, i):
  St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, R.Named(r, i), h,
    tb => at => _ => l => _ => _ => St.here.use(c, e, fs, t, o, x, r, n, R.Named(r, i), at,
      xs => hs => b => d => k => Ki.sig.use(List<&2, Cd.Frame>, gs => R.P2({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(~limits, fs), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
        {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(~limits, fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}), R.Named(r, i),
        Ta.frs.part(fs, Dr.Frs.count(fs, True{}, Cfg.limit(~Dr.Frs.room(limits))), R.Cx.defs(x), r, R.Cx.frames(x), hs, b),
        gs => q => Ki.p2.use({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(~limits, fs), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
          {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(~limits, fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, R.Named(r, i), q,
          _ => a2 => Le.miss.of(~limits, i, g, t, x, env, r, T.Way.is_first(Fl.Way.run{}), gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs, Le.held.use(Dr.Mode.start(o), fs, x, r, n, l),
            (%m : Le.Leads(~limits, _, T.Way.is_first(Fl.Way.run{}), t, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs);
              Le.tpl.leads(~limits, Fl.Way.run{}, c, e, Dr.Frs.top(~limits, fs), Dr.Mode.is_slow(o), t, x, env, r, tb, xs, d, gs, hs, a2)
              : Le.Leads(~limits, Dr.Made.miss{i, g}, T.Way.is_first(Fl.Way.run{}), t, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs)))))))

def is_no(m: Dr.Made) -> Bool:
  match m:
    case Dr.Made.no{}:
      True{}
    case _:
      False{}

def no.miss(-G: Type, -i: Nat, -g: Dr.Tpl, h: {Dr.Made.no{} == Dr.Made.miss{i, g} : Dr.Made}) -> G:
  K.ft(G, Equal.cong(Dr.Made, Bool, m => is_no(m), Dr.Made.no{}, Dr.Made.miss{i, g}, h))

def miss.named(~limits: Cfg.Limits, u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +i: Nat, +g: Dr.Tpl,
  m: {Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{u, fs, t, o})) == Dr.Made.miss{i, g} : Dr.Made}) -> R.Named(r, i):
  match u:
    case Dr.Run.code{+c, +e}:
      miss.code(~limits, c, e, fs, t, o, x, env, r, n, h, i, g, (%Fu.top.is(~limits, c, e, fs, t, o) : {_ == Dr.Made.miss{i, g} : Dr.Made}; m))
    case Dr.Run.val{_}:
      no.miss(R.Named(r, i), i, g, m)
    case Dr.Run.app{_, _, _}:
      no.miss(R.Named(r, i), i, g, m)
    case Dr.Run.args{_, _}:
      no.miss(R.Named(r, i), i, g, m)

# m: the template of the state with its first frames
def leave.made(~limits: Cfg.Limits, m: Dr.Made, +u: Dr.Run, +x: R.Cx, +cx: Dr.Ctx, hc: R.Ctx.fits(~limits, cx, R.Cx.env(x)), +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n),
  hn: A.Sane(x, n), hm: A.Sane(x, 1n+n), hk: A.Sane(x, 2n+n), e: {Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{u, fs, t, o})) == m : Dr.Made}) -> R.Act.is(Dr.St.leave.made(~limits, m, cx, Dr.St{u, fs, t, o}), x, env):
  match m:
    case Dr.Made.ok{+g, +as}:
      leave.or.ok(Dr.St.leave(~limits, Dr.St{u, fs, t, o}, g, as), z => Dr.St.do(~limits, cx, Dr.St{u, fs, t, o}), x, env, A.leave.ok(~limits, x, Dr.St{u, fs, t, o}, env, r, n, h, g, as, e), do.ok(~limits, o, u, x, cx, hc, fs, t, env, r, n, h, hn, hm, hk))
    case Dr.Made.miss{+i, +g}:
      leave.build.ok(Dr.Tab.at(t, i), Dr.St.build(~limits, Dr.Tab.at(t, i), cx, Dr.St.task(Dr.St{u, fs, t, o}, i), i), x, env,
        A.build.ok(~limits, x, cx, hc, u, fs, t, o, i, env, r, n, T.st.task(Dr.St{u, fs, t, o}, x, env, r, n, h, i, miss.named(~limits, u, fs, t, o, x, env, r, n, h, i, g, e))))
    case Dr.Made.no{}:
      Unit{}

# small: the block can still bind values
def act.if(~limits: Cfg.Limits, small: Bool, +u: Dr.Run, +x: R.Cx, +cx: Dr.Ctx, hc: R.Ctx.fits(~limits, cx, R.Cx.env(x)), +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n),
  hn: A.Sane(x, n), hm: A.Sane(x, 1n+n), hk: A.Sane(x, 2n+n)) -> R.Act.is(Dr.St.act.if(~limits, small, cx, Dr.St{u, fs, t, o}), x, env):
  match small:
    case True{}:
      do.ok(~limits, o, u, x, cx, hc, fs, t, env, r, n, h, hn, hm, hk)
    case False{}:
      leave.made(~limits, Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{u, fs, t, o})), u, x, cx, hc, fs, t, o, env, r, n, h, hn, hm, hk, {==})

def A.act.ok(limits, x, cx, hc, s, env, r, n, h, hn, hm, hk):
  match s:
    case Dr.St{+u, +fs, +t, +o}:
      act.if(~limits, Dr.Bool.any(Nat.is_lt(Dr.Tab.vals(t), Cfg.limit(~Dr.Block.limit(limits))), z => Bool.not(Dr.St.can_leave(Dr.St{u, fs, t, o}))), u, x, cx, hc, fs, t, o, env, r, n, h, hn, hm, hk)
