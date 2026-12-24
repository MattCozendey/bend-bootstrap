import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as T
import ../live.bend as L
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ./machine.bend as Mp

# The machine: a run keeps its values well scoped
# ===============================================
#
# V.Val.Scoped (../values.bend) is an invariant of M.Machine.run: run_scoped. The table gives
# only closed bodies (V.Table.Agrees). A run that stops for fuel gives M.Val.Stop{}, which is
# well scoped.

# Lists of values
# ---------------

# a well scoped value in front of well scoped values
def con_scoped(-ns: Sh.Names, -l: Nat, v: M.Val, -rest: List<&2, M.Val>, sv: V.Val.Scoped(ns, l, v), sr: V.Env.Scoped(ns, l, rest)) -> V.Env.Scoped(ns, l, Con{v, rest}):
  match v:

    case M.Val.Rigid{M.Head.Var{i}, Nil{}}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Rigid{M.Head.Def{d}, Nil{}}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Rigid{M.Head.Out{k}, Nil{}}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Rigid{M.Head.Cut{f}, Nil{}}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Rigid{M.Head.Rwt{e, P, f, env}, Nil{}}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Lam{q, f, env}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Prj{h, env}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Mat{k, h, m, env}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Efq{}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Typ{q}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Min{a, b}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.All{q, A, B, env}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Sig{q, A, B, env}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Tup{q, a, b}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Enu{ks}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Lab{k}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Eql{a, b, A}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Rfl{}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Lazy{t, env}:
      match sv:
        case (x, _):
          (x, sr)

    case M.Val.Stop{}:
      match sv:
        case (x, _):
          (x, sr)

def head_scoped(-ns: Sh.Names, -l: Nat, v: M.Val, -rest: List<&2, M.Val>, s: V.Env.Scoped(ns, l, Con{v, rest})) -> V.Val.Scoped(ns, l, v):
  match v:

    case M.Val.Rigid{M.Head.Var{i}, Nil{}}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Rigid{M.Head.Def{d}, Nil{}}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Rigid{M.Head.Out{k}, Nil{}}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Rigid{M.Head.Cut{f}, Nil{}}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Rigid{M.Head.Rwt{e, P, f, env}, Nil{}}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Lam{q, f, env}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Prj{h, env}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Mat{k, h, m, env}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Efq{}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Typ{q}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Min{a, b}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.All{q, A, B, env}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Sig{q, A, B, env}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Tup{q, a, b}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Enu{ks}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Lab{k}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Eql{a, b, A}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Rfl{}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Lazy{t, env}:
      match s:
        case (x, _):
          (x, Unit{})

    case M.Val.Stop{}:
      match s:
        case (x, _):
          (x, Unit{})

def tail_scoped(-ns: Sh.Names, -l: Nat, v: M.Val, -rest: List<&2, M.Val>, s: V.Env.Scoped(ns, l, Con{v, rest})) -> V.Env.Scoped(ns, l, rest):
  match v:

    case M.Val.Rigid{M.Head.Var{i}, Nil{}}:
      match s:
        case (_, r):
          r

    case M.Val.Rigid{M.Head.Def{d}, Nil{}}:
      match s:
        case (_, r):
          r

    case M.Val.Rigid{M.Head.Out{k}, Nil{}}:
      match s:
        case (_, r):
          r

    case M.Val.Rigid{M.Head.Cut{f}, Nil{}}:
      match s:
        case (_, r):
          r

    case M.Val.Rigid{M.Head.Rwt{e, P, f, env}, Nil{}}:
      match s:
        case (_, r):
          r

    case M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}:
      match s:
        case (_, r):
          r

    case M.Val.Lam{q, f, env}:
      match s:
        case (_, r):
          r

    case M.Val.Prj{h, env}:
      match s:
        case (_, r):
          r

    case M.Val.Mat{k, h, m, env}:
      match s:
        case (_, r):
          r

    case M.Val.Efq{}:
      match s:
        case (_, r):
          r

    case M.Val.Typ{q}:
      match s:
        case (_, r):
          r

    case M.Val.Min{a, b}:
      match s:
        case (_, r):
          r

    case M.Val.All{q, A, B, env}:
      match s:
        case (_, r):
          r

    case M.Val.Sig{q, A, B, env}:
      match s:
        case (_, r):
          r

    case M.Val.Tup{q, a, b}:
      match s:
        case (_, r):
          r

    case M.Val.Enu{ks}:
      match s:
        case (_, r):
          r

    case M.Val.Lab{k}:
      match s:
        case (_, r):
          r

    case M.Val.Eql{a, b, A}:
      match s:
        case (_, r):
          r

    case M.Val.Rfl{}:
      match s:
        case (_, r):
          r

    case M.Val.Lazy{t, env}:
      match s:
        case (_, r):
          r

    case M.Val.Stop{}:
      match s:
        case (_, r):
          r

# the value of a variable is well scoped: a variable of no value gives M.Val.Stop{}
def at_scoped(-ns: Sh.Names, -l: Nat, env: List<&2, M.Val>, i: Nat, se: V.Env.Scoped(ns, l, env)) -> V.Val.Scoped(ns, l, M.Env.at(env, i)):
  match env i:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{v, rest} 0n:
      head_scoped(ns, l, v, rest, se)
    case Con{v, rest} 1n+j:
      at_scoped(ns, l, rest, j, tail_scoped(ns, l, v, rest, se))

# the arguments of a well scoped call, the first one first
def args_of(-ns: Sh.Names, -l: Nat, sp: List<&2, M.Arg>, -acc: List<&2, M.Arg>, -d: Nat, s: V.Val.Scoped(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), sa: V.Args.Scoped(ns, l, acc)) -> V.Args.Scoped(ns, l, M.Args.of(sp, acc)):
  match sp:
    case Nil{}:
      sa
    case Con{M.Arg{q, x}, rest}:
      match s:
        case ((sx, sr), _):
          args_of(ns, l, rest, Con{M.Arg{q, x}, acc}, d, sr, (sx, sa))

def frames_on(-ns: Sh.Names, -l: Nat, args: List<&2, M.Arg>, -k: List<&2, M.Frame>, sa: V.Args.Scoped(ns, l, args), sk: V.Frames.Scoped(ns, l, k)) -> V.Frames.Scoped(ns, l, Mp.Frames.on(args, k)):
  match args:
    case Nil{}:
      sk
    case Con{M.Arg{q, x}, rest}:
      match sa:
        case (sx, sr):
          (sx, frames_on(ns, l, rest, k, sr, sk))

def on_scoped(+ns: Sh.Names, +l: Nat, args: List<&2, M.Arg>, -mode: M.Mode, -k: List<&2, M.Frame>, st: V.State.Scoped(ns, l, mode, Mp.Frames.on(args, k))) -> V.State.Scoped(ns, l, M.Mode.on(args, mode), k):
  match args:
    case Nil{}:
      st
    case Con{M.Arg{q, x}, rest}:
      on_scoped(ns, l, rest, M.Mode.push{M.Frame.app{q, x}, mode}, k, st)

# Steps
# -----

def sc_def(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, body: Maybe<&2, T.Tm>, +d: Nat, +sp: List<&2, M.Arg>, -k: List<&2, M.Frame>, ea: V.Entry.Agrees(ds, ns, d, body), +s: V.Val.Scoped(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), sk: V.Frames.Scoped(ns, l, k)) -> V.State.Scoped(ns, l, M.Mode.of_def(body, d, sp), k):
  match body:
    case None{}:
      (s, sk)
    case Some{v}:
      match ea:
        case (n, (A, (o, (eg, ec)))):
          ((s, (ec, (Unit{}, args_of(ns, l, sp, Nil{}, d, s, Unit{})))), sk)

def sc_bind(+ns: Sh.Names, +l: Nat, live: Bool, -v: T.Tm, -env: List<&2, M.Val>, -frame: M.Frame, -dead: M.Mode, -k: List<&2, M.Frame>, a: V.State.Scoped(ns, l, M.Mode.eval{v, env}, Con{frame, k}), b: V.State.Scoped(ns, l, dead, k)) -> V.State.Scoped(ns, l, M.Mode.bind(live, v, env, frame, dead), k):
  match live:
    case True{}:
      a
    case False{}:
      b

def sc_mat(+ns: Sh.Names, +l: Nat, same: Bool, -q: Bk.Quan, -j: T.Label, -h: T.Tm, -m: T.Tm, -env: List<&2, M.Val>, -k: List<&2, M.Frame>, a: V.State.Scoped(ns, l, M.Mode.eval{h, env}, k), b: V.State.Scoped(ns, l, M.Mode.eval{m, env}, Con{M.Frame.app{q, M.Val.Lab{j}}, k})) -> V.State.Scoped(ns, l, M.Mode.mat(same, q, j, h, m, env), k):
  match same:
    case True{}:
      a
    case False{}:
      b

def sc_walk_mat(+ns: Sh.Names, +l: Nat, same: Bool, -d: Nat, -sp: List<&2, M.Arg>, -q: Bk.Quan, -j: T.Label, -h: T.Tm, -m: T.Tm, -env: List<&2, M.Val>, -args: List<&2, M.Arg>, -k: List<&2, M.Frame>, a: V.State.Scoped(ns, l, M.Mode.walk{d, sp, h, env, args}, k), b: V.State.Scoped(ns, l, M.Mode.walk{d, sp, m, env, Con{M.Arg{q, M.Val.Lab{j}}, args}}, k)) -> V.State.Scoped(ns, l, M.Mode.walk_mat(same, d, sp, q, j, h, m, env, args), k):
  match same:
    case True{}:
      a
    case False{}:
      b

def sc_walk_app(+ns: Sh.Names, +l: Nat, node: Bool, -d: Nat, -sp: List<&2, M.Arg>, -q: Bk.Quan, -f: T.Tm, -v: Nat, -env: List<&2, M.Val>, -args: List<&2, M.Arg>, -k: List<&2, M.Frame>, a: V.State.Scoped(ns, l, M.Mode.walk{d, sp, f, env, Con{M.Arg{q, M.Env.at(env, v)}, args}}, k), b: V.State.Scoped(ns, l, M.Mode.on(args, M.Mode.eval{T.Tm.App{q, f, T.Tm.Var{v}}, env}), k)) -> V.State.Scoped(ns, l, M.Mode.walk_app(node, d, sp, q, f, v, env, args), k):
  match node:
    case True{}:
      a
    case False{}:
      b

# the meet of two well scoped values, as the machine picks it
def sc_pick(-ns: Sh.Names, -l: Nat, a2: Bool, b2: Bool, a0: Bool, b0: Bool, both1: Bool, -a: M.Val, -b: M.Val, sa: V.Val.Scoped(ns, l, a), sb: V.Val.Scoped(ns, l, b)) -> V.Val.Scoped(ns, l, M.Val.qmin.pick(a2, b2, a0, b0, both1, a, b)):
  match a2:
    case True{}:
      sb
    case False{}:
      match b2:
        case True{}:
          sa
        case False{}:
          match a0:
            case True{}:
              (Unit{}, Unit{})
            case False{}:
              match b0:
                case True{}:
                  (Unit{}, Unit{})
                case False{}:
                  match both1:
                    case True{}:
                      (Unit{}, Unit{})
                    case False{}:
                      ((sa, sb), Unit{})

# The run
# -------

# a run from a well scoped state gives a well scoped value. It takes the hypothesis on the
# table once for each unit of fuel: a function is used once
def run_scoped(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>, ag: V.Many(n, V.Table.Agrees(ds, ns, tb)), mode: M.Mode, k: List<&2, M.Frame>, -log: List<&2, Nat>, inv: V.State.Scoped(ns, l, mode, k)) -> V.Val.Scoped(ns, l, M.Ran.val(M.Machine.run(n, tb, mode, k, log))):
  match n ag mode k:
    case 0n _ _ _:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.push{frame, then} k:
      run_scoped(p, ds, ns, l, tb, ags, then, Con{frame, k}, log, inv)

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Var{+ti}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Env.at(env, ti)}, k, log, (at_scoped(ns, l, env, ti, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Ref{+td}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.of_def(M.Table.get(T.Tm, tb, td), td, Nil{}), k, M.Log.put(log, M.Log.body(td)), sc_def(ds, ns, l, M.Table.get(T.Tm, tb, td), td, Nil{}, k, ag1(td), (Unit{}, Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Out{+tj}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Out{tj}, Nil{}}}, k, log, ((Unit{}, Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Ann{+tx, +tA}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{tx, env}, k, log, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tx), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c), se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Let{+tq, +tv, +tf}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(tq), tv, env, M.Frame.let{tf, env}, M.Mode.eval{tf, Con{M.Val.Lazy{tv, env}, env}}), k, log, sc_bind(ns, l, Ev.Quan.live(tq), tv, env, M.Frame.let{tf, env}, M.Mode.eval{tf, Con{M.Val.Lazy{tv, env}, env}}, k, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tv), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tf), 1n+V.Env.len(env)), c), se), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tv), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tf), 1n+V.Env.len(env)), c), se), sk)), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tv), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tf), 1n+V.Env.len(env)), c), ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tv), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tf), 1n+V.Env.len(env)), c), se), se)), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Typ{+tq}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Typ{M.Val.Lazy{tq, env}}}, k, log, ((((c, se), Unit{}), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Min{+ta, +tb2}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ta, env}, Con{M.Frame.min_a{tb2, env}, k}, log, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.All{+tq, +tA, +tB}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.All{tq, M.Val.Lazy{tA, env}, tB, env}}, k, log, (((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se), Unit{}), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se)), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Lam{+tq, +tf}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Lam{tq, tf, env}}, k, log, (((c, se), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.App{+tq, +tf, +tx}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{tf, env}, Con{M.Frame.arg{tq, tx, env}, k}, log, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tx), V.Env.len(env)), c), se), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tx), V.Env.len(env)), c), se), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Sig{+tq, +tA, +tB}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Sig{tq, M.Val.Lazy{tA, env}, tB, env}}, k, log, (((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se), Unit{}), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se)), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Tup{+tq, +ta, +tb2}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(tq), ta, env, M.Frame.tup_a{tq, tb2, env}, M.Mode.push{M.Frame.tup_b{tq, M.Val.Lazy{ta, env}}, M.Mode.eval{tb2, env}}), k, log, sc_bind(ns, l, Ev.Quan.live(tq), ta, env, M.Frame.tup_a{tq, tb2, env}, M.Mode.push{M.Frame.tup_b{tq, M.Val.Lazy{ta, env}}, M.Mode.eval{tb2, env}}, k, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), sk)), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), (((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), Unit{}), sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Prj{+th}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Prj{th, env}}, k, log, (((c, se), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Enu{+tks}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Enu{tks}}, k, log, ((Unit{}, Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Lab{+tj}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Lab{tj}}, k, log, ((Unit{}, Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Mat{+tj, +th, +tm}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Mat{tj, th, tm, env}}, k, log, (((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, th), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tm), V.Env.len(env)), c), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, th), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tm), V.Env.len(env)), c), se)), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Efq{}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Efq{}}, k, log, ((Unit{}, Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Eql{+ta, +tb2, +tA}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Eql{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}, M.Val.Lazy{tA, env}}}, k, log, (((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c)), se), Unit{}), (((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c)), se), Unit{}), ((K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c), se), Unit{}))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Rfl{}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rfl{}}, k, log, ((Unit{}, Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.eval{T.Tm.Rwt{+te, +tP, +tf}, +env} +k:
      match inv:
        case ((+c, +se), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{te, env}, Con{M.Frame.rwt{tP, tf, env}, k}, log, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), c)), se), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), c)), (K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), c), se)), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Nil{}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Nil{}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Nil{}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.arg{+fq, +fx, +fenv}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.arg{fq, fx, fenv}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.app{+fq, +fx}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.app{+fq, +fx}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.app{fq, fx}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.fun{+fq, +ff}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.fun{+fq, +ff}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.fun{fq, ff}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.let{+ff, +fenv}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.let{+ff, +fenv}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.let{ff, fenv}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.rwt{fP, ff, fenv}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.min_a{+fb, +fenv}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.min_a{+fb, +fenv}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.min_a{fb, fenv}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.min_b{+fa}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.min_b{+fa}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.min_b{fa}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.tup_a{fq, fb, fenv}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.tup_b{+fq, +fa}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.tup_b{+fq, +fa}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.tup_b{fq, fa}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, k}:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, k}:
      match inv:
        case (((c, se), _), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.walk{fd, fsp, ftree, fenv, fq, fargs}, k}, log, ((c, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rigid{ah, asp}}, M.Mode.call{M.Val.Rigid{ah, asp}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rigid{ah, asp}}, M.Mode.call{M.Val.Rigid{ah, asp}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Rigid{ah, asp}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Rigid{ah, asp}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Rigid{ah, asp}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Rigid{ah, asp}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Rigid{ah, asp}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Rigid{ah, asp}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Rigid{ah, asp})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Rigid{ah, asp}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Rigid{ah, asp}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Rigid{ah, asp}, Bk.Quan.Q1{}), fa, M.Val.Rigid{ah, asp}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Rigid{ah, asp}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Rigid{ah, asp}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Rigid{ah, asp}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lam{aq, af, aenv}}, M.Mode.call{M.Val.Lam{aq, af, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lam{aq, af, aenv}}, M.Mode.call{M.Val.Lam{aq, af, aenv}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Lam{aq, af, aenv}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Lam{aq, af, aenv}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Lam{aq, af, aenv}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Lam{aq, af, aenv}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Lam{aq, af, aenv}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Lam{aq, af, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Lam{aq, af, aenv})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Lam{aq, af, aenv}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Lam{aq, af, aenv}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Lam{aq, af, aenv}, Bk.Quan.Q1{}), fa, M.Val.Lam{aq, af, aenv}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Lam{aq, af, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Lam{aq, af, aenv}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Lam{aq, af, aenv}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Prj{ah, aenv}}, M.Mode.call{M.Val.Prj{ah, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Prj{ah, aenv}}, M.Mode.call{M.Val.Prj{ah, aenv}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Prj{ah, aenv}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Prj{ah, aenv}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Prj{ah, aenv}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Prj{ah, aenv}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Prj{ah, aenv}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Prj{ah, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Prj{ah, aenv})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Prj{ah, aenv}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Prj{ah, aenv}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Prj{ah, aenv}, Bk.Quan.Q1{}), fa, M.Val.Prj{ah, aenv}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Prj{ah, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Prj{ah, aenv}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Prj{ah, aenv}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Mat{aj, ah, am, aenv}}, M.Mode.call{M.Val.Mat{aj, ah, am, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Mat{aj, ah, am, aenv}}, M.Mode.call{M.Val.Mat{aj, ah, am, aenv}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Mat{aj, ah, am, aenv}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Mat{aj, ah, am, aenv}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Mat{aj, ah, am, aenv}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Mat{aj, ah, am, aenv}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Mat{aj, ah, am, aenv}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Mat{aj, ah, am, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Mat{aj, ah, am, aenv})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Mat{aj, ah, am, aenv}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Mat{aj, ah, am, aenv}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Mat{aj, ah, am, aenv}, Bk.Quan.Q1{}), fa, M.Val.Mat{aj, ah, am, aenv}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Mat{aj, ah, am, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Mat{aj, ah, am, aenv}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Mat{aj, ah, am, aenv}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Efq{}}, M.Mode.call{M.Val.Efq{}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Efq{}}, M.Mode.call{M.Val.Efq{}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Efq{}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Efq{}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Efq{}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Efq{}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Efq{}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Efq{}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Efq{})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), fa, M.Val.Efq{}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Efq{}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Efq{}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Efq{}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Typ{aq}}, M.Mode.call{M.Val.Typ{aq}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Typ{aq}}, M.Mode.call{M.Val.Typ{aq}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Typ{aq}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Typ{aq}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Typ{aq}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Typ{aq}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Typ{aq}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Typ{aq}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Typ{aq})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Typ{aq}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Typ{aq}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Typ{aq}, Bk.Quan.Q1{}), fa, M.Val.Typ{aq}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Typ{aq}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Typ{aq}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Typ{aq}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Min{aa, ab}}, M.Mode.call{M.Val.Min{aa, ab}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Min{aa, ab}}, M.Mode.call{M.Val.Min{aa, ab}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Min{aa, ab}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Min{aa, ab}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Min{aa, ab}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Min{aa, ab}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Min{aa, ab}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Min{aa, ab}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Min{aa, ab})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Min{aa, ab}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Min{aa, ab}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Min{aa, ab}, Bk.Quan.Q1{}), fa, M.Val.Min{aa, ab}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Min{aa, ab}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Min{aa, ab}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Min{aa, ab}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.All{aq, aA, aB, aenv}}, M.Mode.call{M.Val.All{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.All{aq, aA, aB, aenv}}, M.Mode.call{M.Val.All{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.All{aq, aA, aB, aenv}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.All{aq, aA, aB, aenv}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.All{aq, aA, aB, aenv}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.All{aq, aA, aB, aenv}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.All{aq, aA, aB, aenv}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.All{aq, aA, aB, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.All{aq, aA, aB, aenv})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.All{aq, aA, aB, aenv}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.All{aq, aA, aB, aenv}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.All{aq, aA, aB, aenv}, Bk.Quan.Q1{}), fa, M.Val.All{aq, aA, aB, aenv}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.All{aq, aA, aB, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.All{aq, aA, aB, aenv}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.All{aq, aA, aB, aenv}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Sig{aq, aA, aB, aenv}}, M.Mode.call{M.Val.Sig{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Sig{aq, aA, aB, aenv}}, M.Mode.call{M.Val.Sig{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Sig{aq, aA, aB, aenv}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Sig{aq, aA, aB, aenv}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Sig{aq, aA, aB, aenv}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Sig{aq, aA, aB, aenv}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Sig{aq, aA, aB, aenv}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Sig{aq, aA, aB, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Sig{aq, aA, aB, aenv})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Sig{aq, aA, aB, aenv}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Sig{aq, aA, aB, aenv}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Sig{aq, aA, aB, aenv}, Bk.Quan.Q1{}), fa, M.Val.Sig{aq, aA, aB, aenv}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Sig{aq, aA, aB, aenv}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Sig{aq, aA, aB, aenv}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Sig{aq, aA, aB, aenv}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Tup{aq, aa, ab}}, M.Mode.call{M.Val.Tup{aq, aa, ab}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Tup{aq, aa, ab}}, M.Mode.call{M.Val.Tup{aq, aa, ab}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Tup{aq, aa, ab}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Tup{aq, aa, ab}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Tup{aq, aa, ab}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Tup{aq, aa, ab}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Tup{aq, aa, ab}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Tup{aq, aa, ab}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Tup{aq, aa, ab})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Tup{aq, aa, ab}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Tup{aq, aa, ab}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Tup{aq, aa, ab}, Bk.Quan.Q1{}), fa, M.Val.Tup{aq, aa, ab}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Tup{aq, aa, ab}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Tup{aq, aa, ab}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Tup{aq, aa, ab}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Enu{aks}}, M.Mode.call{M.Val.Enu{aks}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Enu{aks}}, M.Mode.call{M.Val.Enu{aks}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Enu{aks}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Enu{aks}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Enu{aks}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Enu{aks}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Enu{aks}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Enu{aks}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Enu{aks})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Enu{aks}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Enu{aks}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Enu{aks}, Bk.Quan.Q1{}), fa, M.Val.Enu{aks}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Enu{aks}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Enu{aks}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Enu{aks}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lab{aj}}, M.Mode.call{M.Val.Lab{aj}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lab{aj}}, M.Mode.call{M.Val.Lab{aj}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Lab{aj}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Lab{aj}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Lab{aj}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Lab{aj}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Lab{aj}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Lab{aj}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Lab{aj})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Lab{aj}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Lab{aj}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Lab{aj}, Bk.Quan.Q1{}), fa, M.Val.Lab{aj}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Lab{aj}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Lab{aj}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Lab{aj}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Eql{aa, ab, aA}}, M.Mode.call{M.Val.Eql{aa, ab, aA}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Eql{aa, ab, aA}}, M.Mode.call{M.Val.Eql{aa, ab, aA}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Eql{aa, ab, aA}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Eql{aa, ab, aA}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Eql{aa, ab, aA}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Eql{aa, ab, aA}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Eql{aa, ab, aA}, fP, ff, fenv}, Nil{}}}, k, log, (((sv, (cP, (cf, se))), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Eql{aa, ab, aA}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Eql{aa, ab, aA})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Eql{aa, ab, aA}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Eql{aa, ab, aA}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Eql{aa, ab, aA}, Bk.Quan.Q1{}), fa, M.Val.Eql{aa, ab, aA}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Eql{aa, ab, aA}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Eql{aa, ab, aA}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Eql{aa, ab, aA}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Nil{}:
      match inv:
        case (sv, _):
          sv

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      match inv:
        case (+sv, ((+c, +se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rfl{}}, M.Mode.call{M.Val.Rfl{}, fq, M.Val.Lazy{fx, fenv}}), k, log, sc_bind(ns, l, Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rfl{}}, M.Mode.call{M.Val.Rfl{}, fq, M.Val.Lazy{fx, fenv}}, k, ((c, se), (sv, sk)), ((sv, ((c, se), Unit{})), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.app{+fq, +fx}, +k}:
      match inv:
        case (+sv, (sx, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{M.Val.Rfl{}, fq, fx}, k, log, ((sv, sx), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.fun{+fq, +ff}, +k}:
      match inv:
        case (+sv, (sf, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.call{ff, fq, M.Val.Rfl{}}, k, log, ((sf, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.let{+ff, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, Con{M.Val.Rfl{}, fenv}}, k, log, ((c, con_scoped(ns, l, M.Val.Rfl{}, fenv, sv, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      match inv:
        case (+sv, ((cP, (cf, se)), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ff, fenv}, k, log, ((cf, se), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Rfl{}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.min_b{+fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.qmin(fa, M.Val.Rfl{})}, k, log, (sc_pick(ns, l, M.Val.is_quan(fa, Bk.Quan.Q2{}), M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}), M.Val.is_quan(fa, Bk.Quan.Q0{}), M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}), M.Val.is_quan(fa, Bk.Quan.Q1{}) && M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), fa, M.Val.Rfl{}, sa, sv), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      match inv:
        case (+sv, ((c, se), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Rfl{}}, k}, log, ((c, se), (sv, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      match inv:
        case (+sv, (sa, +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Rfl{}}}, k, log, (((sa, sv), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      match inv:
        case (+sv, ((ssp, (ct, (se, sargs))), +sk)):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Rfl{}}, fargs}}, k, log, ((ssp, (ct, (se, (sv, sargs)))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Rigid{M.Head.Var{+hi}, +sp}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Var{hi}, Con{M.Arg{q, x}, sp}}}, k, log, (((sx, sf), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Rigid{M.Head.Def{+hd}, +sp}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.of_def(M.Table.get(T.Tm, tb, hd), hd, Con{M.Arg{q, x}, sp}), k, M.Log.put(log, M.Log.body(hd)), sc_def(ds, ns, l, M.Table.get(T.Tm, tb, hd), hd, Con{M.Arg{q, x}, sp}, k, ag1(hd), ((sx, sf), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Rigid{M.Head.Out{+hj}, +sp}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Out{hj}, Con{M.Arg{q, x}, sp}}}, k, log, (((sx, sf), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Rigid{M.Head.Cut{+hf}, +sp}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{hf}, Con{M.Arg{q, x}, sp}}}, k, log, (((sx, sf), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Rigid{M.Head.Rwt{+he, +hP, +hf, +henv}, +sp}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{he, hP, hf, henv}, Con{M.Arg{q, x}, sp}}}, k, log, (((sx, sf), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Lam{+aq, +af, +aenv}, +q, +x} +k:
      match inv:
        case ((((c, se), _), sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{af, Con{x, aenv}}, k, log, ((c, con_scoped(ns, l, x, aenv, sx, se)), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Rigid{+bh, +bsp}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lam{+bq, +bf, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Prj{+bh, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Prj{bh, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Mat{+bj, +bh, +bm, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Efq{}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Efq{}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Typ{+bq}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Typ{bq}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Min{+ba, +bb}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Min{ba, bb}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.All{+bq, +bA, +bB, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Sig{+bq, +bA, +bB, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Tup{+bq, +ba, +bb}} +k:
      match inv:
        case ((((c, se), _), ((sa, sb), _)), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{ah, aenv}, Con{M.Frame.app{Ev.Quan.fld(bq, q), ba}, Con{M.Frame.app{q, bb}, k}}, log, ((c, se), (sa, (sb, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Enu{+bks}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Enu{bks}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lab{+bj}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Lab{bj}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Eql{+ba, +bb, +bA}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Rfl{}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Rfl{}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lazy{+bt, +benv}} +k:
      match inv:
        case ((sf, ((c, se), _)), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{bt, benv}, Con{M.Frame.fun{q, M.Val.Prj{ah, aenv}}, k}, log, ((c, se), (sf, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Stop{}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Stop{}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Rigid{+bh, +bsp}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lam{+bq, +bf, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Prj{+bh, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Prj{bh, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Mat{+bj, +bh, +bm, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Efq{}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Efq{}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Typ{+bq}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Typ{bq}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Min{+ba, +bb}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Min{ba, bb}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.All{+bq, +bA, +bB, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Sig{+bq, +bA, +bB, +benv}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Tup{+bq, +ba, +bb}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Tup{bq, ba, bb}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Enu{+bks}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Enu{bks}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lab{+bj}} +k:
      match inv:
        case ((((ch, (cm, +se)), _), _), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.mat(T.Label.is_eq(bj, aj), q, bj, ah, am, aenv), k, log, sc_mat(ns, l, T.Label.is_eq(bj, aj), q, bj, ah, am, aenv, k, ((ch, se), sk), ((cm, se), ((Unit{}, Unit{}), sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Eql{+ba, +bb, +bA}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Rfl{}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Rfl{}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lazy{+bt, +benv}} +k:
      match inv:
        case ((sf, ((c, se), _)), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{bt, benv}, Con{M.Frame.fun{q, M.Val.Mat{aj, ah, am, aenv}}, k}, log, ((c, se), (sf, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Stop{}} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Stop{}}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Efq{}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Efq{}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Typ{+aq}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Typ{aq}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Min{+aa, +ab}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Min{aa, ab}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.All{+aq, +aA, +aB, +aenv}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.All{aq, aA, aB, aenv}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Sig{+aq, +aA, +aB, +aenv}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Sig{aq, aA, aB, aenv}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Tup{+aq, +aa, +ab}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Tup{aq, aa, ab}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Enu{+aks}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Enu{aks}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Lab{+aj}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Lab{aj}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Eql{+aa, +ab, +aA}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Eql{aa, ab, aA}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Rfl{}, +q, +x} +k:
      match inv:
        case ((sf, sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Rfl{}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, (((sx, (sf, Unit{})), Unit{}), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Lazy{+at, +aenv}, +q, +x} +k:
      match inv:
        case ((((c, se), _), sx), sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{at, aenv}, Con{M.Frame.app{q, x}, k}, log, ((c, se), (sx, sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.call{M.Val.Stop{}, q, x} k:
      (Unit{}, Unit{})

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Var{+ti}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Var{ti}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Var{ti}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Ref{+td}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Ref{td}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Ref{td}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Out{+tj}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Out{tj}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Out{tj}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Ann{+tx, +tA}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Ann{tx, tA}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Ann{tx, tA}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Let{+tq, +tv, +tf}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Let{tq, tv, tf}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Let{tq, tv, tf}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Typ{+tq}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Typ{tq}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Typ{tq}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Min{+ta, +tb2}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Min{ta, tb2}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Min{ta, tb2}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.All{+tq, +tA, +tB}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.All{tq, tA, tB}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.All{tq, tA, tB}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Lam{+tq, +tf}, +env, Nil{}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Lam{+tq, +tf}, +env, Con{M.Arg{+q, +x}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, (sx, +sr)))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{d, sp, tf, Con{x, env}, rest}, k, log, ((ssp, (ct, (con_scoped(ns, l, x, env, sx, se), sr))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Var{+xi}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk_app(L.Term.takes(L.Term.head(tf)), d, sp, tq, tf, xi, env, args), k, log, sc_walk_app(ns, l, L.Term.takes(L.Term.head(tf)), d, sp, tq, tf, xi, env, args, k, ((ssp, (K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, T.Tm.Var{xi}), V.Env.len(env)), ct), (se, (at_scoped(ns, l, env, xi, se), sargs)))), sk), on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Var{xi}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk)))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Ref{+xd}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ref{xd}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ref{xd}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Out{+xj}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Out{xj}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Out{xj}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Ann{+xx, +xA}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ann{xx, xA}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ann{xx, xA}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Let{+xq, +xv, +xf}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Let{xq, xv, xf}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Let{xq, xv, xf}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Typ{+xq}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Typ{xq}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Typ{xq}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Min{+xa, +xb2}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Min{xa, xb2}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Min{xa, xb2}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.All{+xq, +xA, +xB}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.All{xq, xA, xB}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.All{xq, xA, xB}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Lam{+xq, +xf}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lam{xq, xf}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lam{xq, xf}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.App{+xq, +xf, +xx}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.App{xq, xf, xx}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.App{xq, xf, xx}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Sig{+xq, +xA, +xB}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Sig{xq, xA, xB}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Sig{xq, xA, xB}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Tup{+xq, +xa, +xb2}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Tup{xq, xa, xb2}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Tup{xq, xa, xb2}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Prj{+xh}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Prj{xh}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Prj{xh}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Enu{+xks}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Enu{xks}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Enu{xks}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Lab{+xj}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lab{xj}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lab{xj}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Mat{+xj, +xh, +xm}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Mat{xj, xh, xm}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Mat{xj, xh, xm}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Efq{}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Efq{}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Efq{}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Eql{+xa, +xb2, +xA}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Eql{xa, xb2, xA}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Eql{xa, xb2, xA}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Rfl{}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rfl{}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rfl{}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Rwt{+xe, +xP, +xf}}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rwt{xe, xP, xf}}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rwt{xe, xP, xf}}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Sig{+tq, +tA, +tB}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Sig{tq, tA, tB}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Sig{tq, tA, tB}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Tup{+tq, +ta, +tb2}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Tup{tq, ta, tb2}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Tup{tq, ta, tb2}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Nil{}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Rigid{+bh, +bsp}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lam{+bq, +bf, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Prj{+bh, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Mat{+bj, +bh, +bm, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Efq{}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Typ{+bq}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Min{+ba, +bb}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.All{+bq, +bA, +bB, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Sig{+bq, +bA, +bB, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Tup{+bq, +ba, +bb}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, (((sa, sb), _), +sr)))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk{d, sp, th, env, Con{M.Arg{Ev.Quan.fld(bq, q), ba}, Con{M.Arg{q, bb}, rest}}}, k, log, ((ssp, (ct, (se, (sa, (sb, sr))))), sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Enu{+bks}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lab{+bj}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Eql{+ba, +bb, +bA}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Rfl{}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lazy{+bt, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, (((c, sbe), _), +sr)))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{bt, benv}, Con{M.Frame.walk{d, sp, T.Tm.Prj{th}, env, q, rest}, k}, log, ((c, sbe), ((ssp, (ct, (se, sr))), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Stop{}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Enu{+tks}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Enu{tks}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Enu{tks}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Lab{+tj}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Lab{tj}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Lab{tj}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Nil{}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Rigid{+bh, +bsp}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lam{+bq, +bf, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Prj{+bh, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Mat{+bj, +bh, +bm, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Efq{}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Typ{+bq}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Min{+ba, +bb}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.All{+bq, +bA, +bB, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Sig{+bq, +bA, +bB, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Tup{+bq, +ba, +bb}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Enu{+bks}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lab{+bj}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, (_, +sr)))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.walk_mat(T.Label.is_eq(bj, tj), d, sp, q, bj, th, tm, env, rest), k, log, sc_walk_mat(ns, l, T.Label.is_eq(bj, tj), d, sp, q, bj, th, tm, env, rest, k, ((ssp, (K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, th), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tm), V.Env.len(env)), ct), (se, sr))), sk), ((ssp, (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, th), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tm), V.Env.len(env)), ct), (se, ((Unit{}, Unit{}), sr)))), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Eql{+ba, +bb, +bA}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Rfl{}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lazy{+bt, +benv}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, (((c, sbe), _), +sr)))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.eval{bt, benv}, Con{M.Frame.walk{d, sp, T.Tm.Mat{tj, th, tm}, env, q, rest}, k}, log, ((c, sbe), ((ssp, (ct, (se, sr))), sk)))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Stop{}}, +rest}} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Efq{}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, (ssp, sk))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Eql{+ta, +tb2, +tA}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Eql{ta, tb2, tA}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Eql{ta, tb2, tA}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Rfl{}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Rfl{}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Rfl{}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

    case 1n+p Tuple{ag1, ags} M.Mode.walk{+d, +sp, T.Tm.Rwt{+te, +tP, +tf}, +env, +args} +k:
      match inv:
        case ((+ssp, (+ct, (+se, +sargs))), +sk):
          run_scoped(p, ds, ns, l, tb, ags, M.Mode.on(args, M.Mode.eval{T.Tm.Rwt{te, tP, tf}, env}), k, log, on_scoped(ns, l, args, M.Mode.eval{T.Tm.Rwt{te, tP, tf}, env}, k, ((ct, se), frames_on(ns, l, args, k, sargs, sk))))

# the weak head of a well scoped value is well scoped
def force_scoped(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>, ag: V.Many(n, V.Table.Agrees(ds, ns, tb)), v: M.Val, -log: List<&2, Nat>, sv: V.Val.Scoped(ns, l, v)) -> V.Val.Scoped(ns, l, M.Ran.val(M.Val.force(n, tb, v, log))):
  run_scoped(n, ds, ns, l, tb, ag, M.Mode.ret{v}, Nil{}, log, (sv, Unit{}))
