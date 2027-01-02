# Drive: functions and thunks that are built
# ==========================================
#
# The block of a function or a thunk captures the values of its template. A def with its
# first arguments has a block of its own, which gets them as they are.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_syms.bend as Sm
import ./tab_made.bend as Md
import ./val_kit.bend as K
import ./call_take.bend as Ta
import ./name_pair.bend as N
import ./name_op.bend as O
import ./name_fun.bend as F
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./code_act.bend as Scode_a
import ./run_kit.bend as Srun_ki

# Closures
# --------

# m makes the function or the thunk v, which the name i stands for
def hold.ok(m: Dr.Made, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +i: Nat, +nd: Dr.Node, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: K1.Yes(R.Node.is_closure(nd)), k: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v), a: T.Made.closes(m, x, env, r, v)) ->
  R.Act.is(Dr.Made.hold(m, s, i, nd), x, env):
  match m:
    case Dr.Made.ok{_, _}:
      match a:
        case (+us, (+ys, (b, d))):
          (r, (n, (us, (ys, (v, (h, (b, (d, (hi, (c, k))))))))))
    case Dr.Made.miss{+j, _}:
      Scode_a.task.act(s, x, env, r, n, h, j, a)
    case Dr.Made.no{}:
      Unit{}

def pair.no(-G: Type, +z: Nt.Number, -v: Cd.Val, n: K1.No(R.K.is_pair(v)), e: {v == D.K.num(z) : Cd.Val}, c: Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Cd.Val, ys => K1.P2({D.K.num(z) == D.K.ctor(k, ys) : Cd.Val}, K1.Yes(Ks.Val.are_terms(ys)))>>) -> G:
  match c:
    case (+k, (+ys, (e2, _))):
      K1.ft(G, (%n : {R.K.is_pair(D.K.ctor(k, ys)) == _ : Bool}; Equal.cong(Cd.Val, Bool, w => R.K.is_pair(w), D.K.ctor(k, ys), v, Equal.sym(Cd.Val, v, D.K.ctor(k, ys), (%e2 : {v == _ : Cd.Val}; e)))))

# the name i stands for the def k on the list p of arguments
def pap.ok(+cx: Dr.Ctx, +k: List<&2, Word(8n)>, +x: R.Cx, hk: R.Name.known(cx, R.Cx.env(x), k), +d: Bool, +p: Dr.Sym, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up} : Dr.Ent}, he: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, v), c: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.pap{k, d, p}), v)) ->
  R.Act.is(Dr.St.build.pap(Dr.Args.prefix(Fc.Info.args(Dr.Ctx.info(cx, k)), d, p), s, i, k, d, p), x, env):
  +t6: Dr.Node = Dr.Node.pap{k, d, p}
  K.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{k, d, z},
    +w => @hi: R.Is(D.Rho.at(r, i), w) -> @he: R.EntOk(Dr.Ent{None{}, t6, so, up}, x, i, env, r, w) -> @hk: R.Name.known(cx, R.Cx.env(x), k) -> R.Act.is(Dr.St.build.pap(Dr.Args.prefix(Fc.Info.args(Dr.Ctx.info(cx, k)), d, p), s, i, k, d, p), x, env), v, c,
    +xs => +a => +hi2 => +he2 => hk2 => (+t7 = hold.ok(Dr.Pap.tpl(Dr.St.tab(s), k, d, p), s, x, env, r, n, h, i, Dr.Node.pap{k, d, p}, Cd.Val.pap{k, d, xs}, hi2, {==}, Sm.map.mk(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{k, d, z}, xs, a), T.pap.tpl(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), k, d, p, xs, a)); (+t1: Cd.Val = Cd.Val.pap{k, d, xs}; By.maybe(Fc.Info, Dr.Ctx.info(cx, k), +j => @hj: R.Info.part(j, R.of.book(x, k)) -> R.Act.is(Dr.St.build.pap(Dr.Args.prefix(Fc.Info.args(j), d, p), s, i, k, d, p), x, env), hj => (%{{==} : {None{} == Dr.Args.prefix(Fc.Info.args(None{}), d, p) : Maybe<&2, List<&2, Dr.Sym>>}} : R.Act.is(Dr.St.build.pap(_, s, i, k, d, p), x, env); t7), +j0 => hj => (+t5 = Fc.Info.args(Some{j0}); By.maybe.of(List<&2, Dr.Sym>, Dr.Args.prefix(t5, d, p), m => R.Act.is(Dr.St.build.pap(m, s, i, k, d, p), x, env), em => t7, +ss => em => (+t8 = Nt.Fn.value(k, List.length(&2, Dr.Sym, ss)); {\{Tuple: +ys => \{Tuple: a2 => \{Tuple: b => \{Tuple: g => l => (+t = Dr.St.tab(s); +u = List.length(&2, Dr.Sym, ss); O.got.ok(Dr.Tab.atoms(t, ss), s, x, env, r, n, h, i, t6, so, up, t1, hi2, e, he2, as2 => Fl.Op.fun{t8, as2}, ss, ys, {==}, T.atoms.ok(t, x, env, r, O.tab.of(s, x, env, r, n, h), ss, ys, a2), +as2 => e2 => sp => t2 => {\{Tuple: +vs => (+t4: Fl.Val = Fl.Val.fun{Nt.Fn.value(k, u), vs}; \{Tuple: e4 => dv => (t4, ({==}, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as2), Some{vs}, e4) : {Maybe.map(&2, Fl.Val, Fl.Val, z22 => Fl.Val.fun{Nt.Fn.value(k, u), z22}, _) == Some{t4} : Maybe<&2, Fl.Val>}; {==}), ((%Equal.sym(Cd.Val, xs, Ta.zip(t5, ys), b) : R.Is(D.Val.den(R.Cx.env(x), t4), Cd.Val.pap{k, d, _}); F.value.den(R.Cx.env(x), k, u, t5, ys, d, vs, (%hj : {Fc.Info.args(R.of.book(x, k)) == Fc.Info.args(_) : List<&2, Bool>}; {==}), l, g, t2, dv)), ({\{Dr.Sort.num: t3 => \{Tuple: +z3 => \{Tuple: e3 => _ => pair.no(O.Stores(Dr.Sort.num{t3}, t1, t4), z3, t1, {==}, e3, N.num.ctor(z3)); \{}}; \{}}; \{Dr.Sort.any: g2 => Unit{}; \{Dr.Sort.free: g2 => Unit{}; \{Dr.Sort.data: g2 => Unit{}; \{}}}}} : @so2: Dr.Sort -> @g2: R.Sorted(so2, None{}, x, i, env, t1) -> O.Stores(so2, t1, t4)}(so, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: g3 => _ => g3; \{}}; \{}}; \{}}; \{}} : @h2: R.EntOk(Dr.Ent{None{}, t6, so, up}, x, i, env, r, t1) -> R.Sorted(so, None{}, x, i, env, t1)}(he2)), (Unit{}, Srun_ki.ever.zero(x))))))); \{}}); \{}} : @sp2: O.Spread(as2, R.Cx.env(x), env, ys) -> O.Does(Fl.Op.fun{Nt.Fn.value(k, u), as2}, t6, so, x, env, t1)}(sp))); \{}}; \{}}; \{}}; \{}} : @q2: F.Prefix(t5, ss, d, xs, R.Cx.defs(x), r) -> R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, t6, as => Fl.Op.fun{t8, as}), x, env)}(F.prefix.ok(t5, p, d, R.Cx.defs(x), r, ss, xs, em, a))))))(hk2))))(hi)(he)(hk)
