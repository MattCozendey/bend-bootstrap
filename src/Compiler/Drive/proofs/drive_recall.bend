# Drive: a second path to a shared state
# ======================================
#
# Law recall.ok. The path goes to the block of the state, or on in the state itself.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./act_spec.bend as A
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./code_tail.bend as Ta
import ./code_st.bend as St
import ./code_act.bend as Ac
import ./code_leave.bend as Le
import ./code_out.bend as Ou
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ./call_args.bend as Scall_a
import ./terms.bend as Te

# the act of r is right
def Acted.right(r: Dr.Acted, -x: R.Cx, +env: Fl.Val) -> Data:
  match r:
    case Dr.Acted{a, _}:
      R.Act.is(a, x, env)

# go on with s, on this path alone
def on.ok(+s: Dr.St, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> R.Act.is(Dr.Act.step{Dr.St.shared(s, False{})}, x, env):
  Ac.shared.ok(s, False{}, x, env, h)

# The template that the state has
# -------------------------------

# Dr.Recall.go, for the act m of the jump
def Hit.go(copy: Bool, m: Maybe<&2, Dr.Act>, +s: Dr.St, w: Dr.World) -> Dr.Acted:
  match copy:
    case True{}:
      Dr.Acted{Dr.Act.step{Dr.St.shared(s, False{})}, w}
    case False{}:
      Dr.Acted{Dr.Act.or(m, u => Dr.Act.step{Dr.St.shared(s, copy)}), w}

# Dr.Recall.hit, for the act m of the jump
def Hit.acted(i: Dr.Hit, m: Maybe<&2, Dr.Act>, +s: Dr.St, +g: Dr.Tpl, +w: Dr.World) -> Dr.Acted:
  match i:
    case Dr.Hit.none{}:
      Dr.Acted{Dr.Act.step{Dr.St.shared(s, False{})}, Dr.World.memo(w, Dr.Tpl.hash(g), Dr.Memo.tpl{g, None{}})}
    case _:
      Hit.go(Dr.Recall.copies(s, w), m, s, w)

def go.eq(copy: Bool, +s: Dr.St, +g: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World) -> {Dr.Recall.go(copy, s, g, as, w) == Hit.go(copy, Dr.St.goto(s, g, as), s, w) : Dr.Acted}:
  match copy:
    case True{}:
      {==}
    case False{}:
      {==}

def go.ok(copy: Bool, m: Maybe<&2, Dr.Act>, +s: Dr.St, -w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), l: A.Maybe.right(m, x, env)) -> Acted.right(Hit.go(copy, m, s, w), x, env):
  match copy:
    case True{}:
      on.ok(s, x, env, h)
    case False{}:
      Scall_a.or.ok(m, u => Dr.Act.step{Dr.St.shared(s, copy)}, x, env, l, on.ok(s, x, env, h))

def boxes.ok(copy: Bool, +s: Dr.St, -w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), l: A.Maybe.right(Dr.St.box(s), x, env)) -> Acted.right(Dr.Recall.boxes(copy, s, w), x, env):
  match copy:
    case True{}:
      on.ok(s, x, env, h)
    case False{}:
      Scall_a.or.ok(Dr.St.box(s), u => Dr.Act.step{Dr.St.shared(s, copy)}, x, env, l, on.ok(s, x, env, h))

def code.miss(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n), +i: Nat, +g: Dr.Tpl,
  +m: {Dr.Go.tpl(t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(fs), Dr.Mode.is_slow(o)) == Dr.Made.miss{i, g} : Dr.Made}) -> R.Named(r, i):
  -t2 = T.Way.is_first(Fl.Way.run{})
  -t1 = D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(fs), R.Cx.frames(x))
  St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, R.Named(r, i), h,
    tb => at => _ => l => _ => _ => St.here.use(c, e, fs, t, o, x, r, n, R.Named(r, i), at,
      +xs => +hs => b => d => _ => (-t3 = Te.next.State(c, xs, hs); Ki.sig.use(List<&2, Cd.Frame>, gs => K.P2({t1 == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}), R.Named(r, i), Ta.frs.part(fs, Dr.Frs.count(fs, True{}, Dr.Frs.room()), R.Cx.defs(x), r, R.Cx.frames(x), hs, b), gs => q => K.both({t1 == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, R.Named(r, i), q, a => a2 => Le.miss.of(i, g, t, x, env, r, t2, gs, t3, hs, Le.held.use(Dr.Mode.start(o), fs, x, r, n, l), (%m : Le.Leads(_, t2, t, x, env, r, gs, t3, hs); Le.tpl.leads(Fl.Way.run{}, c, e, Dr.Frs.top(fs), Dr.Mode.is_slow(o), t, x, env, r, tb, xs, d, gs, hs, a2) : Le.Leads(Dr.Made.miss{i, g}, t2, t, x, env, r, gs, t3, hs))))))))

# The law
# -------

# there: the World knows the state
def recall.of(there: Bool, s: Dr.St, +w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> Acted.right(Dr.Recall.of(there, s, Dr.St.topped(s), w), x, env):
  match there s:
    case False{} +s0:
      on.ok(s0, x, env, h)
    case True{} Dr.St{Dr.Run.code{+c, +e}, +fs, +t, +o}:
      (+r, q) = h
      (+n, +ok) = q
      +t1 = Te.st.code(c, e, fs, t, o)
      %Equal.sym(Dr.Acted, Dr.Recall.of(there, s, Dr.St.topped(s), w), Dr.Recall.made(Dr.St.made(Dr.St.topped(s)), s, w), {==}) : Acted.right(_, x, env)
      {\{Dr.Made.ok: +g => +as => q2 => By.bool(Nat.is_le(List.length(&2, Fl.Atom, as), Dr.Jump.limit()), few => @l: A.Maybe.right(Dr.St.leave.if(few, t1, g, as), x, env) -> Acted.right(Dr.Recall.if(few, t1, g, as, w), x, env), l => (+t2 = Dr.Recall.copies(t1, w); +t12 = Dr.St.goto(t1, g, as); %Equal.sym(Dr.Acted, Dr.Recall.hit(Dr.World.find(w, g), t1, g, as, w), Hit.acted(Dr.World.find(w, g), t12, t1, g, w), {\{Dr.Hit.none: {==}; \{Dr.Hit.open: go.eq(t2, t1, g, as, w); \{Dr.Hit.at: _ => go.eq(t2, t1, g, as, w); \{}}}} : @i2: Dr.Hit -> {Dr.Recall.hit(i2, t1, g, as, w) == Hit.acted(i2, t12, t1, g, w) : Dr.Acted}}(Dr.World.find(w, g))) : Acted.right(_, x, env); {\{Dr.Hit.none: on.ok(t1, x, env, (r, (n, ok))); \{Dr.Hit.open: go.ok(t2, t12, t1, w, x, env, (r, (n, ok)), l); \{Dr.Hit.at: _ => go.ok(t2, t12, t1, w, x, env, (r, (n, ok)), l); \{}}}} : @i3: Dr.Hit -> Acted.right(Hit.acted(i3, t12, t1, g, w), x, env)}(Dr.World.find(w, g))), l => {\{Dr.Hit.none: on.ok(t1, x, env, (r, (n, ok))); \{Dr.Hit.open: boxes.ok(Dr.Recall.copies(t1, w), t1, w, x, env, (r, (n, ok)), l); \{Dr.Hit.at: _ => boxes.ok(Dr.Recall.copies(t1, w), t1, w, x, env, (r, (n, ok)), l); \{}}}} : @i2: Dr.Hit -> Acted.right(Dr.Recall.box(i2, t1, g, w), x, env)}(Dr.World.find(w, g)))(Ou.leave.run(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, ok, g, as, q2)); \{Dr.Made.miss: +i => +g => q2 => Ac.task.act(t1, x, env, r, n, ok, i, code.miss(c, e, fs, t, o, x, env, r, n, ok, i, g, (%Fu.top.is(c, e, fs, t, o) : {_ == Dr.Made.miss{i, g} : Dr.Made}; q2))); \{Dr.Made.no: q2 => on.ok(t1, x, env, (r, (n, ok))); \{}}}} : @m2: Dr.Made -> @q2: {Dr.St.made(Dr.St.topped(t1)) == m2 : Dr.Made} -> Acted.right(Dr.Recall.made(m2, t1, w), x, env)}(Dr.St.made(Dr.St.topped(s)), {==})
    case True{} Dr.St{Dr.Run.val{+y}, +fs, +t, +o}:
      on.ok(s, x, env, h)
    case True{} Dr.St{Dr.Run.app{+d, +f, +y}, +fs, +t, +o}:
      on.ok(s, x, env, h)
    case True{} Dr.St{Dr.Run.args{+k, +p}, +fs, +t, +o}:
      on.ok(s, x, env, h)

def W.recall.ok(x, s, env, h, w, a, w2, e):
  %e : Acted.right(_, x, env)
  recall.of(Dr.World.has(w, Dr.St.hash(Dr.St.topped(s))), s, w, x, env, h)
