# Link: the host calls an export
# ==============================
#
# An export calls one function of the runtime. Gets: what the code of the export does when
# Native says r of this function. Seen: what the host gets of the call with the fuel g.
# alloc, run: the two exports.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../../Program/impl.bend as Pg
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/calls.bend as Ca
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./world.bend as Wl
import ./does.bend as Do
import ./called.bend as Cl
import ./ins_exps.bend as Ie
import ./ins_call.bend as Ic
import ../../../../Shared/proofs/split.bend as By

def Instrs() -> Data:
  List<&2, Sx.Wasm.Instr>

# What an export does
# -------------------

# it gives the low half of the word w, in the state s
def Gives(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +w: Nt.Wd, +s: Nt.State) -> Data:
  Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => Sigma<&2, &2, Pc.Values(), gl => Sigma<&2, &2, Ms.Two, mem => Sigma<&2, &2, Do.Asks(), ds =>
    K.P2(Re.Is(n, w, hi, lo), K.P2(Do.Glob(fx, n, gl, mem, s), K.P2(Do.Keeps(cs, ds), R.Goes(fx, c, R.Cfg.off{R.End.done{[S.I(lo)]}, Do.Store(o, gl, mem, s), ds}, a, 0n))))>>>>>

def Gets(r: Nt.Res, +k: Nat, -fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks()) -> Data:
  match r:
    case Nt.Res.ret{+w, +s}:
      Either<&2, &2, Do.Refuse(fx, c, a, cs), Gives(fx, c, a, o, n, cs, w, s)>
    case Nt.Res.trap{}:
      Either<&2, &2, Do.Refuse(fx, c, a, cs), Do.Trap(fx, c, a)>
    case Nt.Res.wrong{}:
      Unit
    case Nt.Res.more{}:
      Either<&2, &2, Do.Refuse(fx, c, a, cs), R.Long(k, fx, c)>

def any(r: Nt.Res, -k: Nat, -fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, -o: Ms.Out, -n: Nu.Nums, -cs: Do.Asks(), h: Do.Refuse(fx, c, a, cs)) -> Gets(r, k, fx, c, a, o, n, cs):
  match r:
    case Nt.Res.ret{_, _}:
      Inl{h}
    case Nt.Res.trap{}:
      Inl{h}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Inl{h}

# After the function
# ------------------

# the code after the call
def Rest() -> Instrs():
  C.As.code([C.As.op{C.Op.wrap{}}], Nil{})

# the export while the function runs
def Waits(ls: Pc.Values()) -> Ex.Wasm.Frame:
  Ex.Wasm.Frame{Rest(), Nil{}, 1n, Nil{}, ls}

# the export before the code k
def Pos(cs: Do.Asks(), k: Instrs(), st: Pc.Values(), ls: Pc.Values(), s: Ex.Wasm.Store) -> R.Cfg:
  S.At(S.Env.top(Nil{}, cs), k, st, ls, s)

def got(r: Nt.Res, +p: Nat, +fx: Ex.Wasm.Fixed, +c0: R.Cfg, +c1: R.Cfg, +c2: R.Cfg, +a: Nat, +z: Nat, +q: Nat, +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +cs2: Do.Asks(), +ls: Pc.Values(), +lq: {Nat.is_le(q, z) == True{} : Bool}, +pre: R.Goes(fx, c0, c1, a, 1n+Nat.add(z, 2n)), +st: {R.Cfg.step(fx, c1) == c2 : R.Cfg}, kp: Do.Keeps(cs, cs2),
  h: Do.Does(r, p, fx, c2, q, o, n, [Waits(ls)], cs2)) -> Gets(r, p, fx, c0, a, o, n, cs):
  match r:
    case Nt.Res.ret{+w, +s}:
      match h:
        case Inl{x}:
          Inl{Do.refuse.before(fx, c0, a, cs, cs2, kp, Do.refuse.step(fx, c0, c2, a, q, cs2, Cl.into(fx, c0, c1, c2, a, Nat.add(z, 2n), q, pre, st, K.le.trans(q, z, Nat.add(z, 2n), lq, K.le.add(z, 2n))), x))}
        case Inr{x}:
          Inr{{\{Tuple: +v => \{Tuple: +gl => \{Tuple: +mem => \{Tuple: +ds => \{Tuple: y1 => \{Tuple: y2 => \{Tuple: y3 => g => (+c3 = R.Cfg.returned([v], [Waits(ls)], Do.Store(o, gl, mem, s), ds); {\{Tuple: +hi => \{Tuple: +lo => \{Tuple: +ev => ri => (+st2 = Do.Store(o, gl, mem, s); (hi, (lo, (gl, (mem, (ds, (ri, (y2, (Do.keeps.then(cs, cs2, ds, kp, y3), R.trans(fx, c0, Pos(ds, Rest(), [Ps.Value(hi, lo)], ls, st2), R.Cfg.off{R.End.done{[S.I(lo)]}, st2, ds}, a, 2n, 0n, (%ev : R.Goes(fx, c0, R.Cfg.returned([_], [Waits(ls)], st2, ds), a, 2n); Cl.past(fx, c0, c1, c2, c3, a, z, 2n, q, pre, st, lq, g) : R.Goes(fx, c0, Pos(ds, Rest(), [Ps.Value(hi, lo)], ls, st2), a, 2n)), R.then(fx, Pos(ds, Rest(), [Ps.Value(hi, lo)], ls, st2), Pos(ds, Nil{}, [S.I(lo)], ls, st2), R.Cfg.off{R.End.done{[S.I(lo)]}, st2, ds}, 1n, 0n, (%H.lo.of(hi, lo) : {R.Cfg.step(fx, Pos(ds, Rest(), [Ps.Value(hi, lo)], ls, st2)) == Pos(ds, Nil{}, [S.I(_)], ls, st2) : R.Cfg}; S.wrap(fx, S.Env.top(Nil{}, ds), H.W64(hi, lo), Nil{}, Nil{}, ls, st2)), R.one(fx, Pos(ds, Nil{}, [S.I(lo)], ls, st2), R.Cfg.off{R.End.done{[S.I(lo)]}, st2, ds}, 0n, S.last(fx, Nil{}, ds, S.I(lo), Nil{}, ls, st2))))))))))))); \{}}; \{}}; \{}} : @hv2: Sa.Val(n, w, v) -> Gives(fx, c0, a, o, n, cs, w, s)}(y1)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @x7: Do.Gives(fx, c2, q, o, n, [Waits(ls)], cs2, w, s) -> Gives(fx, c0, a, o, n, cs, w, s)}(x)}
    case Nt.Res.trap{}:
      match h:
        case Inl{x}:
          Inl{Do.refuse.before(fx, c0, a, cs, cs2, kp, Do.refuse.step(fx, c0, c2, a, q, cs2, Cl.into(fx, c0, c1, c2, a, Nat.add(z, 2n), q, pre, st, K.le.trans(q, z, Nat.add(z, 2n), lq, K.le.add(z, 2n))), x))}
        case Inr{x}:
          Inr{Do.trap.step(fx, c0, c2, a, q, Cl.into(fx, c0, c1, c2, a, Nat.add(z, 2n), q, pre, st, K.le.trans(q, z, Nat.add(z, 2n), lq, K.le.add(z, 2n))), x)}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match h:
        case Inl{x}:
          Inl{Do.refuse.before(fx, c0, a, cs, cs2, kp, Do.refuse.step(fx, c0, c2, a, q, cs2, Cl.into(fx, c0, c1, c2, a, Nat.add(z, 2n), q, pre, st, K.le.trans(q, z, Nat.add(z, 2n), lq, K.le.add(z, 2n))), x))}
        case Inr{x}:
          Inr{R.long(p, fx, c0, c2, a, q, Cl.into(fx, c0, c1, c2, a, Nat.add(z, 2n), q, pre, st, K.le.trans(q, z, Nat.add(z, 2n), lq, K.le.add(z, 2n))), x)}

def min.le(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+x 1n+y:
      min.le(x, y)

# Native's call of the function u of the runtime with the words us
def Native(p: Nat, u: Nat, +us: Sa.Wds(), s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Sa.Len(us)), c => Nt.Ins.run(p, c, us, s, fs))

# the export before the call of the function u with the words xs
def Before(+u: Nat, +xs: Pc.Els(), +cs: Do.Asks(), ls: Pc.Values(), s: Ex.Wasm.Store) -> R.Cfg:
  Pos(cs, Con{Sx.Wasm.Instr.call{U32.from_nat(u)}, Rest()}, Ca.Args(Ie.Values(xs), Nil{}), ls, s)

def fn.if(b: Bool, +f: Nt.Fn, +k0: Nat, +c: Nt.Ins, +p: Nat, +u: Nat, +us: Sa.Wds(), +xs: Pc.Els(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +ls: Pc.Values(), +c0: R.Cfg, +a: Nat,
  +eb: {Nat.is_eq(k0, Sa.Len(us)) == b : Bool}, +ef: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>}, +h: K.P2({f == Nt.Fn.rt{u} : Nt.Fn}, Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)), +row: Ie.Row(n, us, xs), +gb: Do.Glob(fx, n, gl, mem, s),
  +pre: R.Goes(fx, c0, Before(u, xs, cs, ls, Do.Store(o, gl, mem, s)), a, 1n+Nat.add(Wl.Most(1n+p, fs, n), 2n)), cal: Ic.Calls(p, fx, o, n, fs, ds)) -> Gets(Nt.Res.code(Nt.Fun.code.if(b, c), c => Nt.Ins.run(p, c, us, s, fs)), p, fx, c0, a, o, n, cs):
  match b:
    case True{}:
      (+e, +h2) = h
      {\{Tuple: +h1 => +w82 => (+d = {Nt.Fun{Nt.Fn.rt{u}, k0, c} : Nt.Fun}; +st = Do.Store(o, gl, mem, s); +body = {C.As.code(Wl.Code(d, n), Nil{}) : Instrs()}; +vts = F.Locals.types(Wl.Body.ls(Em.Fun.put(d))); +ek = {K.eq.nat(k0, Sa.Len(us), eb) : {k0 == Sa.Len(us) : Nat}}; +hn = {Equal.trans(Nat, List.length(&2, Sx.Wasm.Valtype, Wl.Words(k0)), k0, K.len(Sx.Wasm.Value, Ie.Values(xs)), K.len.rep(Sx.Wasm.Valtype, k0, C.i64()), Equal.trans(Nat, k0, Sa.Len(us), K.len(Sx.Wasm.Value, Ie.Values(xs)), ek, Equal.sym(Nat, K.len(Sx.Wasm.Value, Ie.Values(xs)), Sa.Len(us), Ie.row.len(us, xs, n, row)))) : {List.length(&2, Sx.Wasm.Valtype, Wl.Words(k0)) == K.len(Sx.Wasm.Value, Ie.Values(xs)) : Nat}}; By.bool.of(Wm.Wasm.grants.call(cs, 2n), g => Gets(Nt.Ins.run(p, c, us, s, fs), p, fx, c0, a, o, n, cs), +eg => (+cs2 = List.drop(&2, Nat, cs, 1n); +c2 = S.At(S.Env.top([Waits(ls)], cs2), body, Nil{}, Ca.Locals(Ie.Values(xs), vts), st); got(Nt.Ins.run(p, c, us, s, fs), p, fx, c0, Before(u, xs, cs, ls, st), c2, a, Wl.Most(1n+p, fs, n), Co.Cost(Wl.Code(d, n), Wl.Most(p, fs, n)), o, n, cs, cs2, ls, Wl.cost(fs, Nt.Fn.rt{u}, d, n, Wl.Most(p, fs, n), (%e : {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{_, k0, c}} : Maybe<&2, Nt.Fun>}; ef : {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, k0, c}} : Maybe<&2, Nt.Fun>})), pre, Equal.trans(R.Cfg, R.Cfg.step(fx, Before(u, xs, cs, ls, st)), Ca.called(S.Env.top(Nil{}, cs), Ca.Callee(body, Ca.Locals(Ie.Values(xs), vts)), Rest(), Nil{}, ls, st), c2, Ca.call(fx, S.Env.top(Nil{}, cs), U32.from_nat(u), Em.Type.words(k0), Wl.Words(k0), vts, body, Ie.Values(xs), Rest(), Nil{}, ls, st, h1, hn), Ca.granted(S.Env.top(Nil{}, cs), body, Ca.Locals(Ie.Values(xs), vts), Rest(), Nil{}, ls, st, eg)), Cl.next(cs), cal(Nt.Fn.rt{u}, k0, c, us, xs, s, gl, mem, [Waits(ls)], List.drop(&2, Nat, cs, 1n), (%e : {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{_, k0, c}} : Maybe<&2, Nt.Fun>}; ef : {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, k0, c}} : Maybe<&2, Nt.Fun>}), (h1, w82), row, Equal.sym(Nat, k0, Sa.Len(us), ek), gb, (+d2 = Nt.Fn.depth(Nt.Fn.rt{u}, ds); %K.add.comm(2n, d2) : {Nat.is_le(_, Pg.Program.frames()) == True{} : Bool}; min.le(Maybe.default(&2, Nat, List.get(&2, Nat, ds, u), Nt.Call.limit()), Nt.Call.limit()))))), +eg => (+e2 = {R.Cfg.off{R.End.refused{}, st, List.drop(&2, Nat, cs, 1n)} : R.Cfg}; any(Nt.Ins.run(p, c, us, s, fs), p, fx, c0, a, o, n, cs, (Cl.small.if(Do.Holds(cs), cs, 2n, {==}, {==}, eg), (st, (List.drop(&2, Nat, cs, 1n), Cl.into(fx, c0, Before(u, xs, cs, ls, st), e2, a, Nat.add(Wl.Most(1n+p, fs, n), 2n), 0n, pre, Equal.trans(R.Cfg, R.Cfg.step(fx, Before(u, xs, cs, ls, st)), Ca.called(S.Env.top(Nil{}, cs), Ca.Callee(body, Ca.Locals(Ie.Values(xs), vts)), Rest(), Nil{}, ls, st), e2, Ca.call(fx, S.Env.top(Nil{}, cs), U32.from_nat(u), Em.Type.words(k0), Wl.Words(k0), vts, body, Ie.Values(xs), Rest(), Nil{}, ls, st, h1, hn), Ca.refused(S.Env.top(Nil{}, cs), Ca.Callee(body, Ca.Locals(Ie.Values(xs), vts)), Rest(), Nil{}, ls, st, eg)), K.le.of_zero(Nat.add(Wl.Most(1n+p, fs, n), 2n)))))))))); \{}} : @+h3: Wl.Here(Nt.Fun{Nt.Fn.rt{u}, k0, c}, fx, o, n, fs, ds) -> Gets(Nt.Ins.run(p, c, us, s, fs), p, fx, c0, a, o, n, cs)}((%e : Wl.Here(Nt.Fun{_, k0, c}, fx, o, n, fs, ds); h2 : Wl.Here(Nt.Fun{Nt.Fn.rt{u}, k0, c}, fx, o, n, fs, ds)))
    case False{}:
      Unit{}

# the export from its start, when pre is what it does before the call
def export(+p: Nat, +u: Nat, +us: Sa.Wds(), +xs: Pc.Els(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +ls: Pc.Values(), +c0: R.Cfg, +a: Nat, +w: Wl.World(fs, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), +gb: Do.Glob(fx, n, gl, mem, s),
  pre: R.Goes(fx, c0, Before(u, xs, cs, ls, Do.Store(o, gl, mem, s)), a, 1n+Nat.add(Wl.Most(1n+p, fs, n), 2n)), cal: Ic.Calls(p, fx, o, n, fs, ds)) -> Gets(Native(p, u, us, s, fs), p, fx, c0, a, o, n, cs):
  {\{None: +em2 => Unit{}; \{Some: \{Nt.Fun: +f => +k0 => +c => +em2 => fn.if(Nat.is_eq(k0, Sa.Len(us)), f, k0, c, p, u, us, xs, s, fs, ds, fx, o, n, gl, mem, cs, ls, c0, a, {==}, em2, Wl.find(fs, Nt.Fn.rt{u}, Nt.Fun{f, k0, c}, fx, o, n, fs, ds, w, em2), row, gb, pre, cal); \{}}; \{}}} : @m2: Maybe<&2, Nt.Fun> -> @+em2: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == m2 : Maybe<&2, Nt.Fun>} -> Gets(Nt.Res.code(Nt.Fun.code(m2, Sa.Len(us)), c2 => Nt.Ins.run(p, c2, us, s, fs)), p, fx, c0, a, o, n, cs)}(Nt.Fun.find(fs, Nt.Fn.rt{u}), {==})
