import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/exec.bend as Ex
import ../impl.bend as Wa
import ../i32/impl.bend as Old
import ../spec.bend as WS
import ./run_rel.bend as R
import ./run_lists.bend as Ls
import ./run_call.bend as Cl
import ./run_host.bend as H

# Run: invocations
# ================
#
# An invocation of an export (impl.bend: Wasm.invoke) of an instance in the
# subset, to i32 arguments, ends as the old one (Wasm/i32/impl.bend), for what the
# host does next (Gn and Go): no such export, or arguments it does not take,
# in both, or calls that stand for each other (Cl.sim.call).

# the old module of the run's fixed parts
def old.fixed(fx: Ex.Wasm.Fixed) -> Old.Wasm.Module:
  match fx:
    case Ex.Wasm.Fixed{m, _, _, _}:
      H.old.module(m)

# the fixed parts of a run of a module of the subset: its types are of i32s,
# its functions are of the subset, its exports of functions or memory 0, of
# names that the old validity keeps apart
def ok.fixed(fx: Ex.Wasm.Fixed) -> Data:
  match fx:
    case Ex.Wasm.Fixed{Sx.Wasm.Module{ts, fs, _, ms, _, _, _, _, _, es}, _, _, _}:
      R.Both(H.ok.types(ts), R.Both(R.ok.funcs(fs), R.Both(H.ok.exports(es),
        {Old.Wasm.valid.exports(H.old.exports(es), U32.from_nat(List.length(&2, Old.Wasm.Func, R.old.funcs(fs))),
          Maybe.is_some(&2, Old.Wasm.Limits, H.old.memory(ms))) == True{} : Bool})))

# i32 arguments, of the types of i32 parameters
def are.eq(+fx: Ex.Wasm.Fixed, vs: List<&2, Sx.Wasm.Value>, ts: List<&2, Sx.Wasm.Valtype>, hv: R.ok.values(vs), ht: R.ok.i32s(ts)) ->
  {Wa.Wasm.are_of(fx, vs, ts) == Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, ts), List.length(&2, U32, R.old.values(vs))) : Bool}:
  match vs:
    case Nil{}:
      match ts:
        case Nil{}:
          {==}
        case Con{t, tr}:
          match t:
            case Sx.Wasm.Valtype.num{nt}:
              match nt:
                case Sx.Wasm.Numtype.i32{}:
                  {==}
                case Sx.Wasm.Numtype.i64{}:
                  match ht:
                case Sx.Wasm.Numtype.f32{}:
                  match ht:
                case Sx.Wasm.Numtype.f64{}:
                  match ht:
            case Sx.Wasm.Valtype.v128{}:
              match ht:
            case Sx.Wasm.Valtype.ref{_, _}:
              match ht:
    case Con{v, vr}:
      match v:
        case Sx.Wasm.Value.i32{x}:
          match ts:
            case Nil{}:
              {==}
            case Con{t, tr}:
              match t:
                case Sx.Wasm.Valtype.num{nt}:
                  match nt:
                    case Sx.Wasm.Numtype.i32{}:
                      (hx, hvr) = hv
                      are.eq(fx, vr, tr, hvr, ht)
                    case Sx.Wasm.Numtype.i64{}:
                      match ht:
                    case Sx.Wasm.Numtype.f32{}:
                      match ht:
                    case Sx.Wasm.Numtype.f64{}:
                      match ht:
                case Sx.Wasm.Valtype.v128{}:
                  match ht:
                case Sx.Wasm.Valtype.ref{_, _}:
                  match ht:
        case Sx.Wasm.Value.i64{_}:
          (hx, hvr) = hv
          match hx:
        case Sx.Wasm.Value.f32{_}:
          (hx, hvr) = hv
          match hx:
        case Sx.Wasm.Value.f64{_}:
          (hx, hvr) = hv
          match hx:
        case Sx.Wasm.Value.v128{_}:
          (hx, hvr) = hv
          match hx:
        case Sx.Wasm.Value.null{_}:
          (hx, hvr) = hv
          match hx:
        case Sx.Wasm.Value.func{_}:
          (hx, hvr) = hv
          match hx:
        case Sx.Wasm.Value.exn{_}:
          (hx, hvr) = hv
          match hx:
        case Sx.Wasm.Value.extern{_}:
          (hx, hvr) = hv
          match hx:

# a call, when the arguments are of the function's type (ok)
def inv.arity(
  -Gn: Wa.Wasm.Invoked -> Wa.Wasm.Outcome, -Go: Old.Wasm.Invoked -> Old.Wasm.Outcome, +fuel: Nat, +fx: Ex.Wasm.Fixed,
  +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +hargs: R.ok.values(args), +hs: R.ok.store(s), +hfs: R.ok.funcs(Ex.Wasm.Fixed.funcs(fx)), +hts: H.ok.types(Ex.Wasm.Fixed.types(fx)),
  hu: {Gn(Wa.Wasm.Invoked.unsupported{}) == WS.Sim.outcome(Go(Old.Wasm.Invoked.unsupported{})) : Wa.Wasm.Outcome},
  hc: @c: Wa.Wasm.Call -> @co: Old.Wasm.Call -> @h: Cl.sim.call(R.lim(fx), c, co) ->
    {Gn(Wa.Wasm.invoked(c, fx)) == WS.Sim.outcome(Go(Old.Wasm.invoked(co, old.fixed(fx)))) : Wa.Wasm.Outcome},
  ok: Bool, +q: Nat, +func: Sx.Wasm.Func, +hfunc: R.ok.func(func)
) -> {Gn(Wa.Wasm.invoke.arity(ok, fuel, fx, q, func, args, s, cs)) == WS.Sim.outcome(Go(Old.Wasm.invoke.arity(ok, Cl.ots(fx), Cl.ofs(fx), q, R.old.func(func), fuel, R.old.values(args), R.old.mem(R.lim(fx), s), cs, old.fixed(fx)))) : Wa.Wasm.Outcome}:
  match ok:
    case True{}:
      hc(Wa.Wasm.call(fuel, fx, q, func, args, s, cs), Old.Wasm.call(fuel, Cl.ots(fx), Cl.ofs(fx), q, R.old.func(func), R.old.values(args), R.old.mem(R.lim(fx), s), cs),
        Cl.call.sim(fuel, fx, q, func, args, s, cs, hfs, hfunc, hargs, hs))
    case False{}:
      hu

# a call of the function func, of the type mt, if any
def inv.typed(
  -Gn: Wa.Wasm.Invoked -> Wa.Wasm.Outcome, -Go: Old.Wasm.Invoked -> Old.Wasm.Outcome, +fuel: Nat, +fx: Ex.Wasm.Fixed,
  +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +hargs: R.ok.values(args), +hs: R.ok.store(s), +hfs: R.ok.funcs(Ex.Wasm.Fixed.funcs(fx)), +hts: H.ok.types(Ex.Wasm.Fixed.types(fx)),
  hu: {Gn(Wa.Wasm.Invoked.unsupported{}) == WS.Sim.outcome(Go(Old.Wasm.Invoked.unsupported{})) : Wa.Wasm.Outcome},
  hc: @c: Wa.Wasm.Call -> @co: Old.Wasm.Call -> @h: Cl.sim.call(R.lim(fx), c, co) ->
    {Gn(Wa.Wasm.invoked(c, fx)) == WS.Sim.outcome(Go(Old.Wasm.invoked(co, old.fixed(fx)))) : Wa.Wasm.Outcome},
  mt: Maybe<&2, Sx.Wasm.Functype>, hmt: H.ok.mtype(mt), +func: Sx.Wasm.Func, +hfunc: R.ok.func(func)
) -> {Gn(Wa.Wasm.invoke.typed(mt, func, fuel, fx, args, s, cs)) == WS.Sim.outcome(Go(Old.Wasm.invoke.typed(Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), mt), Cl.ots(fx), Cl.ofs(fx), R.old.func(func), fuel, R.old.values(args), R.old.mem(R.lim(fx), s), cs, old.fixed(fx)))) : Wa.Wasm.Outcome}:
  match mt:
    case None{}:
      hu
    case Some{t}:
      match t:
        case Sx.Wasm.Functype{+ps, +qs}:
          (hp, hq) = hmt
          +q = List.length(&2, Sx.Wasm.Valtype, qs)
          %are.eq(fx, args, ps, hargs, hp) :
            {Gn(Wa.Wasm.invoke.arity(Wa.Wasm.are_of(fx, args, ps), fuel, fx, q, func, args, s, cs)) == WS.Sim.outcome(Go(Old.Wasm.invoke.arity(_, Cl.ots(fx), Cl.ofs(fx), q, R.old.func(func), fuel, R.old.values(args), R.old.mem(R.lim(fx), s), cs, old.fixed(fx)))) : Wa.Wasm.Outcome}
          inv.arity(Gn, Go, fuel, fx, args, s, cs, hargs, hs, hfs, hts, hu, hc, Wa.Wasm.are_of(fx, args, ps), q, func, hfunc)

# a call of the function mf, if any
def inv.func(
  -Gn: Wa.Wasm.Invoked -> Wa.Wasm.Outcome, -Go: Old.Wasm.Invoked -> Old.Wasm.Outcome, +fuel: Nat, +fx: Ex.Wasm.Fixed,
  +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +hargs: R.ok.values(args), +hs: R.ok.store(s), +hfs: R.ok.funcs(Ex.Wasm.Fixed.funcs(fx)), +hts: H.ok.types(Ex.Wasm.Fixed.types(fx)),
  hu: {Gn(Wa.Wasm.Invoked.unsupported{}) == WS.Sim.outcome(Go(Old.Wasm.Invoked.unsupported{})) : Wa.Wasm.Outcome},
  hc: @c: Wa.Wasm.Call -> @co: Old.Wasm.Call -> @h: Cl.sim.call(R.lim(fx), c, co) ->
    {Gn(Wa.Wasm.invoked(c, fx)) == WS.Sim.outcome(Go(Old.Wasm.invoked(co, old.fixed(fx)))) : Wa.Wasm.Outcome},
  mf: Maybe<&2, Sx.Wasm.Func>, hmf: Ls.ok.mfunc(mf)
) -> {Gn(Wa.Wasm.invoke.func(mf, fuel, fx, args, s, cs)) == WS.Sim.outcome(Go(Old.Wasm.invoke.found(Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u), mf), Cl.ots(fx), Cl.ofs(fx), fuel, R.old.values(args), R.old.mem(R.lim(fx), s), cs, old.fixed(fx)))) : Wa.Wasm.Outcome}:
  match mf:
    case None{}:
      hu
    case Some{f}:
      match f:
        case Sx.Wasm.Func{+x, +ls, +body}:
          +ts = Ex.Wasm.Fixed.types(fx)
          +func: Sx.Wasm.Func = Sx.Wasm.Func{x, ls, body}
          %Equal.sym(Maybe<&2, Old.Wasm.Type>, Old.Wasm.type.at(R.old.types(ts), x), Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), Ex.Wasm.at(Sx.Wasm.Functype, ts, x)), Ls.types.at.old(ts, x)) :
            {Gn(Wa.Wasm.invoke.typed(Ex.Wasm.at(Sx.Wasm.Functype, ts, x), func, fuel, fx, args, s, cs)) == WS.Sim.outcome(Go(Old.Wasm.invoke.typed(_, Cl.ots(fx), Cl.ofs(fx), R.old.func(func), fuel, R.old.values(args), R.old.mem(R.lim(fx), s), cs, old.fixed(fx)))) : Wa.Wasm.Outcome}
          inv.typed(Gn, Go, fuel, fx, args, s, cs, hargs, hs, hfs, hts, hu, hc, Ex.Wasm.at(Sx.Wasm.Functype, ts, x), H.types.at.ok(ts, x, hts), func, hmf)

# a call of the export x, if any
def inv.x(
  -Gn: Wa.Wasm.Invoked -> Wa.Wasm.Outcome, -Go: Old.Wasm.Invoked -> Old.Wasm.Outcome, +fuel: Nat, +fx: Ex.Wasm.Fixed,
  +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +hargs: R.ok.values(args), +hs: R.ok.store(s), +hfs: R.ok.funcs(Ex.Wasm.Fixed.funcs(fx)), +hts: H.ok.types(Ex.Wasm.Fixed.types(fx)),
  hu: {Gn(Wa.Wasm.Invoked.unsupported{}) == WS.Sim.outcome(Go(Old.Wasm.Invoked.unsupported{})) : Wa.Wasm.Outcome},
  hc: @c: Wa.Wasm.Call -> @co: Old.Wasm.Call -> @h: Cl.sim.call(R.lim(fx), c, co) ->
    {Gn(Wa.Wasm.invoked(c, fx)) == WS.Sim.outcome(Go(Old.Wasm.invoked(co, old.fixed(fx)))) : Wa.Wasm.Outcome},
  x: Maybe<&2, Sx.Wasm.Externidx>
) -> {Gn(Wa.Wasm.invoke.found(x, fuel, fx, args, s, cs)) == WS.Sim.outcome(Go(Old.Wasm.invoke.found(Maybe.bind(&2, U32, Old.Wasm.Func, H.ex.func(x), i => Old.Wasm.func.at(Cl.ofs(fx), i)), Cl.ots(fx), Cl.ofs(fx), fuel, R.old.values(args), R.old.mem(R.lim(fx), s), cs, old.fixed(fx)))) : Wa.Wasm.Outcome}:
  match x:
    case None{}:
      hu
    case Some{y}:
      match y:
        case Sx.Wasm.Externidx.func{+i}:
          +fs = Ex.Wasm.Fixed.funcs(fx)
          %Equal.sym(Maybe<&2, Old.Wasm.Func>, Old.Wasm.func.at(R.old.funcs(fs), i), Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u), Ex.Wasm.at(Sx.Wasm.Func, fs, i)), Ls.funcs.at.old(fs, i)) :
            {Gn(Wa.Wasm.invoke.func(Ex.Wasm.at(Sx.Wasm.Func, fs, i), fuel, fx, args, s, cs)) == WS.Sim.outcome(Go(Old.Wasm.invoke.found(_, Cl.ots(fx), Cl.ofs(fx), fuel, R.old.values(args), R.old.mem(R.lim(fx), s), cs, old.fixed(fx)))) : Wa.Wasm.Outcome}
          inv.func(Gn, Go, fuel, fx, args, s, cs, hargs, hs, hfs, hts, hu, hc, Ex.Wasm.at(Sx.Wasm.Func, fs, i), Ls.funcs.at.ok(fs, i, hfs))
        case Sx.Wasm.Externidx.table{i}:
          hu
        case Sx.Wasm.Externidx.memory{i}:
          hu
        case Sx.Wasm.Externidx.global{i}:
          hu
        case Sx.Wasm.Externidx.tag{i}:
          hu

# an invocation of the export name, of an instance of the subset, to i32
# arguments, ends as the old one, for what the host does next
def invoke.sim(
  -Gn: Wa.Wasm.Invoked -> Wa.Wasm.Outcome, -Go: Old.Wasm.Invoked -> Old.Wasm.Outcome, +fuel: Nat, fx: Ex.Wasm.Fixed,
  +name: List<&2, Word(8n)>, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hfx: ok.fixed(fx), +hargs: R.ok.values(args), +hs: R.ok.store(s),
  hu: {Gn(Wa.Wasm.Invoked.unsupported{}) == WS.Sim.outcome(Go(Old.Wasm.Invoked.unsupported{})) : Wa.Wasm.Outcome},
  hc: @c: Wa.Wasm.Call -> @co: Old.Wasm.Call -> @h: Cl.sim.call(R.lim(fx), c, co) ->
    {Gn(Wa.Wasm.invoked(c, fx)) == WS.Sim.outcome(Go(Old.Wasm.invoked(co, old.fixed(fx)))) : Wa.Wasm.Outcome}
) -> {Gn(Wa.Wasm.invoke(fuel, Wa.Wasm.Instance{fx, s, cs}, name, args)) ==
    WS.Sim.outcome(Go(Old.Wasm.invoke(fuel, Old.Wasm.Instance{old.fixed(fx), R.old.mem(R.lim(fx), s), cs}, name, R.old.values(args)))) : Wa.Wasm.Outcome}:
  match fx:
    case Ex.Wasm.Fixed{m, +canon, +pages, +r}:
      match m:
        case Sx.Wasm.Module{+ts, +fs, +tb, +ms, +gl, +tg, +el, +ds, +st, +es}:
          (hts, h1) = hfx
          (hfs, h2) = h1
          (hes, hv) = h2
          +fx2: Ex.Wasm.Fixed = Ex.Wasm.Fixed{Sx.Wasm.Module{ts, fs, tb, ms, gl, tg, el, ds, st, es}, canon, pages, r}
          +o = H.old.module(Sx.Wasm.Module{ts, fs, tb, ms, gl, tg, el, ds, st, es})
          %Equal.sym(Maybe<&2, U32>, Old.Wasm.export.find(H.old.exports(es), name), H.ex.func(Wa.Wasm.export(es, name)),
            H.ex.find(es, name, hes, U32.from_nat(List.length(&2, Old.Wasm.Func, R.old.funcs(fs))), Maybe.is_some(&2, Old.Wasm.Limits, H.old.memory(ms)), hv)) :
            {Gn(Wa.Wasm.invoke.found(Wa.Wasm.export(es, name), fuel, fx2, args, s, cs)) ==
              WS.Sim.outcome(Go(Old.Wasm.invoke.found(Maybe.bind(&2, U32, Old.Wasm.Func, _, i => Old.Wasm.func.at(R.old.funcs(fs), i)),
                R.old.types(ts), R.old.funcs(fs), fuel, R.old.values(args), R.old.mem(R.lim(fx2), s), cs, o))) : Wa.Wasm.Outcome}
          inv.x(Gn, Go, fuel, fx2, args, s, cs, hargs, hs, hfs, hts, hu, hc, Wa.Wasm.export(es, name))
