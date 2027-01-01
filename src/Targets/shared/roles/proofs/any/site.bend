# The run of a code with its sites
# ================================
#
# The code of a block in a main has offers at its sites (Site.ins of ../../main.bend); that of a helper has none (../site_none.bend). Gs is what a run of
# such a code needs: the functions, the numbers of the offers, the frames that can wait (ws), and the locals that are such frames (hs). run is
# Nt.Ins.run of the code with its sites. The lemmas are those of Select/proofs/sim_run.bend for it. Ok says that hs is right at a point, and At is At of
# Select/proofs/sim_pt.bend with it.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Program/impl.bend as Pg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_code.bend as Sc
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_call.bend as Cc
import ../../main.bend as Ma
import ../site_none.bend as No
import ../state.bend as Sa
import ./sim_spec.bend as Ss9
import ./since.bend as Nw

def Funs() -> Data:
  List<&2, Nt.Fun>

def Hs() -> Data:
  List<&2, Ma.Held>

type Gs is Data:
  Gs{fs: List<&2, Nt.Fun>, b: Nat, bs: Nat, ws: List<&2, Ma.Waiter>, hs: List<&2, Ma.Held>}

def fs(g: Gs) -> Funs():
  match g:
    case Gs{fs, _, _, _, _}:
      fs

def b(g: Gs) -> Nat:
  match g:
    case Gs{_, b, _, _, _}:
      b

def bs(g: Gs) -> Nat:
  match g:
    case Gs{_, _, bs, _, _}:
      bs

def ws(g: Gs) -> List<&2, Ma.Waiter>:
  match g:
    case Gs{_, _, _, ws, _}:
      ws

def hs(g: Gs) -> Hs():
  match g:
    case Gs{_, _, _, _, hs}:
      hs

# the same with other locals
def with(+g: Gs, h: Hs()) -> Gs:
  Gs{fs(g), b(g), bs(g), ws(g), h}

# a code with no sites
def plain(f: Funs()) -> Gs:
  Gs{f, 0n, 0n, Nil{}, Nil{}}

def Len(+ls: List<&2, Nt.Wd>) -> Nat:
  List.length(&2, Nt.Wd, ls)

# the code c with its sites, with n locals
def Code(+g: Gs, c: Nt.Ins, +n: Nat) -> Nt.Ins:
  Ma.Site.ins(c, b(g), bs(g), ws(g), n, hs(g))

def run(n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, s: Nt.State, +g: Gs) -> Nt.Res:
  Nt.Ins.run(n, Code(g, c, Len(ls)), ls, s, fs(g))

# One instruction
# ---------------

# one more local
def next(+n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +s: Nt.State, +g: Gs) -> {Nt.Ins.run(n, Code(g, d, 1n+Len(ls)), Nt.Wds.snoc(ls, w), s, fs(g)) == run(n, d, Nt.Wds.snoc(ls, w), s, g) : Nt.Res}:
  %Equal.sym(Nat, Len(Nt.Wds.snoc(ls, w)), 1n+Len(ls), Se.length.snoc(ls, w)) : {Nt.Ins.run(n, Code(g, d, 1n+Len(ls)), Nt.Wds.snoc(ls, w), s, fs(g)) == Nt.Ins.run(n, Code(g, d, _), Nt.Wds.snoc(ls, w), s, fs(g)) : Nt.Res}
  {==}

def run.let(+n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {run(n, Nt.Ins.let{e, d}, ls, s, g) == run(n, d, Nt.Wds.snoc(ls, w), s, g) : Nt.Res}:
  +c = Code(g, d, 1n+Len(ls))
  Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.let{e, c}, ls, s, fs(g)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), s, fs(g)), run(n, d, Nt.Wds.snoc(ls, w), s, g), Sr.run.let(n, e, c, ls, s, fs(g), w, h), next(n, d, ls, w, s, g))

def pick.code(b1: Bool, +g: Gs, +h: Nt.Ins, +m: Nt.Ins, +n: Nat) -> {Sr.Pick(b1, Code(g, h, n), Code(g, m, n)) == Code(g, Sr.Pick(b1, h, m), n) : Nt.Ins}:
  match b1:
    case True{}:
      {==}
    case False{}:
      {==}

def run.if(+n: Nat, +b1: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs, e: {Nt.State.test(s, o, x, y, ls) == Some{b1} : Maybe<&2, Bool>}) ->
  {run(n, Nt.Ins.if{o, x, y, h, m}, ls, s, g) == run(n, Sr.Pick(b1, h, m), ls, s, g) : Nt.Res}:
  +l = Len(ls)
  %pick.code(b1, g, h, m, l) : {run(n, Nt.Ins.if{o, x, y, h, m}, ls, s, g) == Nt.Ins.run(n, _, ls, s, fs(g)) : Nt.Res}
  Sr.run.if(n, b1, o, x, y, Code(g, h, l), Code(g, m, l), ls, s, fs(g), e)

# what a cell says of the frames that can wait
def Found(+g: Gs, t: Nt.Cell, es: List<&2, Nt.Exp>) -> Maybe<&2, Ma.Waiter>:
  Maybe.bind(&2, Nt.Fn, Ma.Waiter, Ma.Frame.fn(t, es), f => Ma.Waits.find(ws(g), f))

# the locals after it
def Grown(+g: Gs, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>) -> Gs:
  with(g, Ma.Held.add(n, Found(g, t, es), hs(g)))

def run.made(+n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs, +xs: List<&2, Nt.Wd>, +w: Nt.Wd, +k: Nt.State,
  a: {Nt.State.exps(s, es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, e: {Nt.State.cell(s, t, xs) == Nt.Made{w, k} : Nt.Made}) -> {run(n, Nt.Ins.cell{t, es, d}, ls, s, g) == run(n, d, Nt.Wds.snoc(ls, w), k, Grown(g, Len(ls), t, es)) : Nt.Res}:
  +g2 = Grown(g, Len(ls), t, es)
  +c = Code(g2, d, 1n+Len(ls))
  Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, s, fs(g)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), k, fs(g)), run(n, d, Nt.Wds.snoc(ls, w), k, g2), Sr.run.cell(n, t, es, c, ls, s, fs(g), xs, w, k, a, e), next(n, d, ls, w, k, g2))

# a cell that is no frame of the program
def run.cell(+n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs, +xs: List<&2, Nt.Wd>, +w: Nt.Wd, +k: Nt.State,
  a: {Nt.State.exps(s, es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, e: {Nt.State.cell(s, t, xs) == Nt.Made{w, k} : Nt.Made}, no: {Found(g, t, es) == None{} : Maybe<&2, Ma.Waiter>}) -> {run(n, Nt.Ins.cell{t, es, d}, ls, s, g) == run(n, d, Nt.Wds.snoc(ls, w), k, g) : Nt.Res}:
  %no : {run(n, Nt.Ins.cell{t, es, d}, ls, s, g) == run(n, d, Nt.Wds.snoc(ls, w), k, with(g, Ma.Held.add(Len(ls), _, hs(g)))) : Nt.Res}
  run.made(n, t, es, d, ls, s, g, xs, w, k, a, e)

def run.ret(+n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {run(n, Nt.Ins.ret{e}, ls, s, g) == Nt.Res.ret{w, s} : Nt.Res}:
  Sr.run.ret(n, e, ls, s, fs(g), w, h)

# Calls
# -----

def then.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -k: Nt.Wd -> Nt.State -> Nt.Res, e: @+w: Nt.Wd -> @+s: Nt.State -> {f(w, s) == k(w, s) : Nt.Res}) -> {Nt.Res.then(r, f) == Nt.Res.then(r, k) : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, +s}:
      e(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def need.if(z: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -k: Nt.Wd -> Nt.State -> Nt.Res, e: {f(w, s) == k(w, s) : Nt.Res}) -> {Nt.Res.need.if(z, w, s, f) == Nt.Res.need.if(z, w, s, k) : Nt.Res}:
  match z:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      e
    case None{}:
      {==}

def need.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -k: Nt.Wd -> Nt.State -> Nt.Res, e: @+w: Nt.Wd -> @+s: Nt.State -> {f(w, s) == k(w, s) : Nt.Res}) -> {Nt.Res.need(r, f) == Nt.Res.need(r, k) : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, k, e(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def run.call(+p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs, +xs: List<&2, Nt.Wd>, +r: Nt.Res,
  a: {Nt.State.exps(s, es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, e: {Gc.Fn.run(p, Nt.Fn.rt{u}, xs, s, fs(g)) == r : Nt.Res}) -> {run(1n+p, Nt.Ins.call{u, es, d}, ls, s, g) == Nt.Res.then(r, w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, g)) : Nt.Res}:
  +c = Code(g, d, 1n+Len(ls))
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, c}, ls, s, fs(g)), Nt.Res.then(r, w => s2 => Nt.Ins.run(1n+p, c, Nt.Wds.snoc(ls, w), s2, fs(g))), Nt.Res.then(r, w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, g)),
    Sr.run.call(p, u, es, c, ls, s, fs(g), xs, r, a, e), then.same(r, w => s2 => Nt.Ins.run(1n+p, c, Nt.Wds.snoc(ls, w), s2, fs(g)), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, g), +w => +s2 => next(1n+p, d, ls, w, s2, g)))

def run.fix.has(+n: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs, +w: Nt.Wd,
  e: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, h: {Nt.State.exp(s, a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {run(n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, g) == run(n, d, Nt.Wds.snoc(ls, w), s, g) : Nt.Res}:
  +c = Code(g, d, 1n+Len(ls))
  Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.fix{o, x, y, a, u, es, c}, ls, s, fs(g)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), s, fs(g)), run(n, d, Nt.Wds.snoc(ls, w), s, g), Sr.run.fix.has(n, o, x, y, a, u, es, c, ls, s, fs(g), w, e, h), next(n, d, ls, w, s, g))

def run.fix.call(+p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs, +xs: List<&2, Nt.Wd>, +r: Nt.Res,
  e: {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}, h: {Nt.State.exps(s, es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, q: {Gc.Fn.run(p, Nt.Fn.rt{u}, xs, s, fs(g)) == r : Nt.Res}) ->
  {run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, g) == Nt.Res.need(r, w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, g)) : Nt.Res}:
  +c = Code(g, d, 1n+Len(ls))
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, c}, ls, s, fs(g)), Nt.Res.need(r, w => s2 => Nt.Ins.run(1n+p, c, Nt.Wds.snoc(ls, w), s2, fs(g))), Nt.Res.need(r, w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, g)),
    Sr.run.fix.call(p, o, x, y, a, u, es, c, ls, s, fs(g), xs, r, e, h, q), need.same(r, w => s2 => Nt.Ins.run(1n+p, c, Nt.Wds.snoc(ls, w), s2, fs(g)), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, g), +w => +s2 => next(1n+p, d, ls, w, s2, g)))

def run.goto(+p: Nat, +i: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs, +xs: List<&2, Nt.Wd>, +w: Nt.Wd, a: {Nt.State.exps(s, es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, e: {Nt.State.exp(s, i, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {run(1n+p, Nt.Ins.goto{i, es}, ls, s, g) == Gc.Wd.run(p, w, xs, s, fs(g)) : Nt.Res}:
  Sr.run.goto(p, i, es, ls, s, fs(g), xs, w, a, e)

# a jump with no frame has no site
def find.none(h: Hs()) -> {None{} == Ma.Helds.find(h, None{}) : Maybe<&2, Ma.Waiter>}:
  match h:
    case Nil{}:
      {==}
    case Con{Ma.Held{_, _}, _}:
      {==}

def run.memory(+n: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs) -> {run(n, Sl.Ins.memory(), ls, s, g) == Nt.Ins.run(n, Sl.Ins.memory(), ls, s, fs(g)) : Nt.Res}:
  %find.none(hs(g)) : {Nt.Ins.run(n, Ma.Site.jump(True{}, b(g), bs(g), _, Nt.Fn.rt{Sl.Rt.output()}, [Nt.Exp.imm{Nt.Wd.ctor{Pg.Program.name.nil()}}, Nt.Exp.imm{Nt.Wd.adr{0n}}, Nt.Exp.imm{Nt.Wd.num{0n}}, Nt.Exp.imm{Nt.Status.memory()}], 4n), ls, s, fs(g)) == Nt.Ins.run(n, Sl.Ins.memory(), ls, s, fs(g)) : Nt.Res}
  {==}

# with no steps left a jump does nothing
def zero.of(k: Bool, w: Maybe<&2, Ma.Waiter>, +b: Nat, +bs: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +n: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: Funs()) -> {Nt.Ins.run(0n, Ma.Site.jump(k, b, bs, w, f, es, n), ls, s, fs) == Nt.Res.more{} : Nt.Res}:
  match k w:
    case True{} Some{Ma.Waiter{_, _, _, _}}:
      {==}
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def run.zero(+f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +g: Gs) -> {run(0n, Nt.Ins.jump{f, es}, ls, s, g) == Nt.Res.more{} : Nt.Res}:
  +m = List.length(&2, Nt.Exp, es)
  zero.of(Nat.is_lt(m, Ma.Args.most()), Ma.Helds.find(hs(g), Ma.Exps.last(es)), b(g), bs(g), f, es, m, ls, s, fs(g))

# The locals that are frames that can wait
# ----------------------------------------

# each of them is one of n
def Below(h: Hs(), +n: Nat) -> Data:
  match h:
    case Nil{}:
      Unit
    case Con{Ma.Held{+i, _}, rest}:
      Gc.And(Gc.Lt(i, n), Below(rest, n))

# the frame on top is the one that w is for
def Top(+ws: List<&2, Ma.Waiter>, w: Maybe<&2, Ma.Waiter>, ks: List<&2, Fl.Frame>) -> Data:
  match w ks:
    case None{} _:
      Unit
    case Some{+x} Con{Fl.Frame{+f, _}, _}:
      {Ma.Waits.find(ws, f) == Some{x} : Maybe<&2, Ma.Waiter>}
    case Some{_} Nil{}:
      Empty

def Last(+g: Gs, es: List<&2, Nt.Exp>, ks: List<&2, Fl.Frame>) -> Data:
  Top(ws(g), Ma.Helds.find(hs(g), Ma.Exps.last(es)), ks)

def Ok(+g: Gs, +p: Sp.Pt) -> Data:
  Gc.And(Below(hs(g), Sp.Pt.n(p)), Last(g, [Sp.Pt.k(p)], Sp.Pt.fs(p)))

def At(+g: Gs, +x: Ss.Fix, +p: Sp.Pt, +a: Nat) -> Data:
  Gc.And(Sp.At(x, p, a), Ok(g, p))

def at0(-g: Gs, -x: Ss.Fix, -p: Sp.Pt, -a: Nat, h: At(g, x, p, a)) -> Sp.At(x, p, a):
  (h, _) = h
  h

def ok(-g: Gs, -x: Ss.Fix, -p: Sp.Pt, -a: Nat, h: At(g, x, p, a)) -> Ok(g, p):
  (_, h) = h
  h

def at.count(-g: Gs, -x: Ss.Fix, -p: Sp.Pt, -a: Nat, h: At(g, x, p, a)) -> {Len(Sp.Pt.ls(p)) == Sp.Pt.n(p) : Nat}:
  (c, _) = h
  (_, c) = c
  (_, c) = c
  (e, _) = c
  e

def ok.below(+g: Gs, +p: Sp.Pt, h: Ok(g, p)) -> Below(hs(g), Sp.Pt.n(p)):
  (a, _) = h
  a

def ok.last(+g: Gs, +p: Sp.Pt, h: Ok(g, p)) -> Last(g, [Sp.Pt.k(p)], Sp.Pt.fs(p)):
  (_, b) = h
  b

def below.up(h: Hs(), +n: Nat, a: Below(h, n)) -> Below(h, 1n+n):
  match h a:
    case Nil{} _:
      Unit{}
    case Con{Ma.Held{+i, _}, +rest} Tuple{lt, more}:
      (K.lt.succ(i, n, lt), below.up(rest, n, more))

# The points that come
# --------------------

def at.less(+g: Gs, +x: Ss.Fix, +p: Sp.Pt, +a: Nat, +c: Nat, +le: Gc.Le(a, c), at1: At(g, x, p, c)) -> At(g, x, p, a):
  (h, o) = at1
  (Sc.at.less(x, p, a, c, le, h), o)

def at.local(+g: Gs, +x: Ss.Fix, +a: Nat, +c: Nat, +p: Sp.Pt, at1: At(g, x, p, Nat.add(a, c)), +w: Nt.Wd, +i: Ss.Here, live: Ss.Here.live(x, i), +after: Ss.Here.after(a, Sp.Pt.h(p), i)) -> At(g, x, Sp.Pt.local(p, w, i), c):
  (h, (be, to)) = at1
  (Sp.at.local(x, a, c, p, h, w, i, live, after), (below.up(hs(g), Sp.Pt.n(p), be), to))

def at.value(+g: Gs, +x: Ss.Fix, +a: Nat, +p: Sp.Pt, at1: At(g, x, p, a), +z: Nt.Exp, +v: Fl.Val, holds: Se.Exp.holds(z, Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> At(g, x, Sp.Pt.value(p, z, v), a):
  (h, o) = at1
  (Sp.at.value(x, a, p, h, z, v, holds, good), o)

# How a run ends
# --------------

def Call.frames(c: Ss.Call) -> List<&2, Fl.Frame>:
  match c:
    case Ss.Call.done{_}:
      Nil{}
    case Ss.Call.block{_, _, _, ks}:
      ks
    case Ss.Call.eval{_, ks}:
      ks
    case Ss.Call.apply{_, _, _, ks}:
      ks
    case Ss.Call.call{_, _, _, _, ks}:
      ks

# what an offer gets besides the n words of the call of f
def Extra(+n: Nat, f: Nt.Fn, w: Ma.Waiter) -> List<&2, Nt.Wd>:
  match w:
    case Ma.Waiter{_, +x, +m, +h}:
      [Nt.Wd.hdr{2n+n, f}, Sl.Wd.of(Fl.Val.u32{x}), Sl.Wd.of(Fl.Val.u32{m}), Nt.Wd.fun{h}]

# the run r is at the offer of the call c, which has the words xs; the frames end that call
def Offered(+g: Gs, +c: Ss.Call, +p: Nat, +xs: List<&2, Nt.Wd>, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Ma.Waiter, w => Gc.And(Top(ws(g), Some{w}, Call.frames(c)), Gc.And(Gc.Lt(Len(xs), Ma.Args.most()),
    Gc.And(Gc.And(Ss.T(Sa.Call.ends_with_frames(c)), Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(c)}, c))),
      {r == Gc.Fn.run(p, Nt.Fn.rt{Ma.Code.offer(b(g), Len(xs), bs(g))}, List.append(&2, Nt.Wd, xs, Extra(Len(xs), Ss.Call.fn(c), w)), s, fs(g)) : Nt.Res}))))

# Is.call of sim_spec.bend; or the offer of this call
def Is.call(+g: Gs, +h0: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(List<&2, Nt.Wd>, xs => Hp.Ex(Ss.Here, h => Gc.And(Gc.Alt({r == Ss.Go.run(p, o, xs, Ss.Here.state(h), fs(g)) : Nt.Res}, Offered(g, c, p, xs, Ss.Here.state(h), r)),
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(o, c))), Gc.And(Ss.Here.tight(x, h), Gc.And(Ss.Here.all(h, Ss.Call.trees(c), xs), Gc.And(Ss.T(Ss.Call.is_good(c)), Nw.Since(x, h0, h)))))))))

def Ends.call(+g: Gs, +h0: Ss.Here, +x: Ss.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, c => Hp.Ex(Nat, p => Gc.And(Ss.Path(i, Ss.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, Gc.And({Ss.Tail.call(s) == Some{c} : Maybe<&2, Ss.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Is.call(g, h0, x, c, p, r)))))))))

def Ends(+g: Gs, +h0: Ss.Here, +x: Ss.Fix, +b1: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, t), Gc.Alt(Ss.Ends.stuck(x, t, r), Gc.Alt(Ss.Ends.more(b1, n, r), Gc.Alt(Ss.Ends.memory(x, t, r), Ends.call(g, h0, x, k, n, t, r)))))

# a test of one word
def run.one(+n: Nat, +b1: Bool, +o: Nt.Test, +e: Nt.Exp, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +g: Gs, +w: Nt.Wd, q: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b1} : Maybe<&2, Bool>}) ->
  {run(n, Nt.Ins.if{o, e, Sl.Exp.any(), i, j}, ls, Ss.Here.state(h), g) == run(n, Sr.Pick(b1, i, j), ls, Ss.Here.state(h), g) : Nt.Res}:
  run.if(n, b1, o, e, Sl.Exp.any(), i, j, ls, Ss.Here.state(h), g, Sn.test.one(h, o, e, ls, w, b1, q, t))

# With no sites
# -------------

def top.none(+w: Ma.Waiter, ks: List<&2, Fl.Frame>, h: Top(Nil{}, Some{w}, ks)) -> Empty:
  match ks h:
    case Nil{} no:
      no
    case Con{Fl.Frame{+f, _}, _} e:
      K.none.some(Ma.Waiter, Empty, w, e)

def call.plain(+f: Funs(), +h0: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, +r: Nt.Res, h: Is.call(plain(f), h0, x, c, p, r)) -> Ss9.Is.call(f, h0, x, c, p, r):
  match h:
    case Tuple{+o, Tuple{+xs, Tuple{+i, Tuple{Inl{e}, more}}}}:
      (o, (xs, (i, (e, more))))
    case Tuple{+o, Tuple{+xs, Tuple{+i, Tuple{Inr{Tuple{+w, Tuple{no, _}}}, _}}}}:
      Empty.absurd(Ss9.Is.call(f, h0, x, c, p, r), top.none(w, Call.frames(c), no))

# FACT: then it is Ends of sim_spec.bend
def ends.plain(+f: Funs(), +h0: Ss.Here, +x: Ss.Fix, +b1: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res, h: Ends(plain(f), h0, x, b1, k, n, t, r)) -> Ss9.Ends(f, h0, x, b1, k, n, t, r):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inr{Inl{a}}}}
    case Inr{Inr{Inr{Inr{Tuple{+i, Tuple{+s, Tuple{+c, Tuple{+p, Tuple{a, Tuple{e, Tuple{q, Tuple{l, z}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{(i, (s, (c, (p, (a, (e, (q, (l, call.plain(f, h0, x, c, p, r, z)))))))))}}}}

# FACT: and the run is that of the code
def run.plain(+f: Funs(), +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State) -> {run(n, c, ls, s, plain(f)) == Nt.Ins.run(n, c, ls, s, f) : Nt.Res}:
  Equal.cong(Nt.Ins, Nt.Res, d => Nt.Ins.run(n, d, ls, s, f), Ma.Site.ins(c, 0n, 0n, Nil{}, Len(ls), Nil{}), c, No.none(c, 0n, 0n, Len(ls)))

# A jump
# ------

def exps.len.of(+h: Ss.Here, +e1: Nt.Exp, +rest: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +xs: List<&2, Nt.Wd>, i: Tl.Cons(Nt.State.exp(Ss.Here.state(h), e1, ls), Nt.State.exps(Ss.Here.state(h), rest, ls), xs), more: @+ys: List<&2, Nt.Wd> -> {Nt.State.exps(Ss.Here.state(h), rest, ls) == Some{ys} : Maybe<&2, List<&2, Nt.Wd>>} -> {List.length(&2, Nt.Exp, rest) == Len(ys) : Nat}) -> {1n+List.length(&2, Nt.Exp, rest) == Len(xs) : Nat}:
  match i:
    case Tuple{+w, Tuple{+ys, Tuple{_, Tuple{e2, q}}}}:
      %q : {1n+List.length(&2, Nt.Exp, rest) == Len(_) : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Exp, rest), Len(ys), more(ys)(e2))

def exps.app.of(+h: Ss.Here, +e1: Nt.Exp, +rest: List<&2, Nt.Exp>, +fs2: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +xs: List<&2, Nt.Wd>, +ys: List<&2, Nt.Wd>, i: Tl.Cons(Nt.State.exp(Ss.Here.state(h), e1, ls), Nt.State.exps(Ss.Here.state(h), rest, ls), xs),
  more: @+zs: List<&2, Nt.Wd> -> {Nt.State.exps(Ss.Here.state(h), rest, ls) == Some{zs} : Maybe<&2, List<&2, Nt.Wd>>} -> {Nt.State.exps(Ss.Here.state(h), List.append(&2, Nt.Exp, rest, fs2), ls) == Some{List.append(&2, Nt.Wd, zs, ys)} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Nt.State.exps(Ss.Here.state(h), Con{e1, List.append(&2, Nt.Exp, rest, fs2)}, ls) == Some{List.append(&2, Nt.Wd, xs, ys)} : Maybe<&2, List<&2, Nt.Wd>>}:
  match i:
    case Tuple{+w, Tuple{+zs, Tuple{e2, Tuple{e3, q}}}}:
      %q : {Nt.State.exps(Ss.Here.state(h), Con{e1, List.append(&2, Nt.Exp, rest, fs2)}, ls) == Some{List.append(&2, Nt.Wd, _, ys)} : Maybe<&2, List<&2, Nt.Wd>>}
      Cc.exps.con(h, e1, List.append(&2, Nt.Exp, rest, fs2), ls, w, List.append(&2, Nt.Wd, zs, ys), e2, more(zs)(e3))

def exps.len(es: List<&2, Nt.Exp>, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +xs: List<&2, Nt.Wd>, e: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}) -> {List.length(&2, Nt.Exp, es) == Len(xs) : Nat}:
  match es:
    case Nil{}:
      Equal.cong(List<&2, Nt.Wd>, Nat, ys => Len(ys), Nil{}, xs, K.some.inj(List<&2, Nt.Wd>, Nil{}, xs, Equal.trans(Maybe<&2, List<&2, Nt.Wd>>, Some{Nil{}}, Nt.State.exps(Ss.Here.state(h), Nil{}, ls), Some{xs}, Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(Ss.Here.state(h), Nil{}, ls), Some{Nil{}}, Cc.exps.nil(h, ls)), e)))
    case Con{+e1, +rest}:
      exps.len.of(h, e1, rest, ls, xs, Tl.exps.inv(h, e1, rest, ls, xs, e), +ys => e2 => exps.len(rest, h, ls, ys, e2))

def exps.app(es: List<&2, Nt.Exp>, +fs2: List<&2, Nt.Exp>, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +xs: List<&2, Nt.Wd>, +ys: List<&2, Nt.Wd>, e: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, +e2: {Nt.State.exps(Ss.Here.state(h), fs2, ls) == Some{ys} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Nt.State.exps(Ss.Here.state(h), List.append(&2, Nt.Exp, es, fs2), ls) == Some{List.append(&2, Nt.Wd, xs, ys)} : Maybe<&2, List<&2, Nt.Wd>>}:
  match es:
    case Nil{}:
      %K.some.inj(List<&2, Nt.Wd>, Nil{}, xs, Equal.trans(Maybe<&2, List<&2, Nt.Wd>>, Some{Nil{}}, Nt.State.exps(Ss.Here.state(h), Nil{}, ls), Some{xs}, Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(Ss.Here.state(h), Nil{}, ls), Some{Nil{}}, Cc.exps.nil(h, ls)), e)) :
        {Nt.State.exps(Ss.Here.state(h), fs2, ls) == Some{List.append(&2, Nt.Wd, _, ys)} : Maybe<&2, List<&2, Nt.Wd>>}
      e2
    case Con{+e1, +rest}:
      exps.app.of(h, e1, rest, fs2, ls, xs, ys, Tl.exps.inv(h, e1, rest, ls, xs, e), +zs => e3 => exps.app(rest, fs2, h, ls, zs, ys, e3, e2))

def Exps.extra(+n: Nat, f: Nt.Fn, w: Ma.Waiter) -> List<&2, Nt.Exp>:
  match w:
    case Ma.Waiter{_, +x, +m, +k}:
      [Rt.W(Nt.Wd.hdr{2n+n, f}), Sl.Exp.u32(x), Sl.Exp.u32(m), Rt.W(Nt.Wd.fun{k})]

def extra.exps(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +n: Nat, +f: Nt.Fn, +w: Ma.Waiter) -> {Nt.State.exps(Ss.Here.state(h), Exps.extra(n, f, w), ls) == Some{Extra(n, f, w)} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h w:
    case Ss.Here{_, _, _, _, _} Ma.Waiter{_, _, _, _}:
      {==}

# where a jump of f goes, by what is found of its last local
def Jumps(+g: Gs, +w: Maybe<&2, Ma.Waiter>, +f: Nt.Fn, +p: Nat, +xs: List<&2, Nt.Wd>, +s: Nt.State, +r: Nt.Res) -> Data:
  Gc.Alt({r == Gc.Fn.run(p, f, xs, s, fs(g)) : Nt.Res}, Hp.Ex(Ma.Waiter, v => Gc.And({w == Some{v} : Maybe<&2, Ma.Waiter>}, Gc.And(Gc.Lt(Len(xs), Ma.Args.most()),
    {r == Gc.Fn.run(p, Nt.Fn.rt{Ma.Code.offer(b(g), Len(xs), bs(g))}, List.append(&2, Nt.Wd, xs, Extra(Len(xs), f, v)), s, fs(g)) : Nt.Res}))))

def jumps.of(k: Bool, w: Maybe<&2, Ma.Waiter>, +g: Gs, +f: Nt.Fn, +p: Nat, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +xs: List<&2, Nt.Wd>, +e: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, +q: {Nat.is_lt(Len(xs), Ma.Args.most()) == k : Bool}) ->
  Jumps(g, w, f, p, xs, Ss.Here.state(h), Nt.Ins.run(1n+p, Ma.Site.jump(k, b(g), bs(g), w, f, es, Len(xs)), ls, Ss.Here.state(h), fs(g))):
  match k w:
    case True{} Some{Ma.Waiter{+j, +x, +m, +l}}:
      +v = {Ma.Waiter{j, x, m, l} : Ma.Waiter}
      +n = Len(xs)
      Inr{(v, ({==}, (q, Sr.run.jump(p, Nt.Fn.rt{Ma.Code.offer(b(g), n, bs(g))}, List.append(&2, Nt.Exp, es, Exps.extra(n, f, v)), ls, Ss.Here.state(h), fs(g), List.append(&2, Nt.Wd, xs, Extra(n, f, v)),
        exps.app(es, Exps.extra(n, f, v), h, ls, xs, Extra(n, f, v), e, extra.exps(h, ls, n, f, v))))))}
    case True{} None{}:
      Inl{Sr.run.jump(p, f, es, ls, Ss.Here.state(h), fs(g), xs, e)}
    case False{} _:
      Inl{Sr.run.jump(p, f, es, ls, Ss.Here.state(h), fs(g), xs, e)}

def jumps(+g: Gs, +f: Nt.Fn, +p: Nat, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +xs: List<&2, Nt.Wd>, +e: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  Jumps(g, Ma.Helds.find(hs(g), Ma.Exps.last(es)), f, p, xs, Ss.Here.state(h), run(1n+p, Nt.Ins.jump{f, es}, ls, Ss.Here.state(h), g)):
  +w = Ma.Helds.find(hs(g), Ma.Exps.last(es))
  +s = Ss.Here.state(h)
  %Equal.sym(Nat, List.length(&2, Nt.Exp, es), Len(xs), exps.len(es, h, ls, xs, e)) : Jumps(g, w, f, p, xs, s, Nt.Ins.run(1n+p, Ma.Site.jump(Nat.is_lt(_, Ma.Args.most()), b(g), bs(g), w, f, es, _), ls, s, fs(g)))
  jumps.of(Nat.is_lt(Len(xs), Ma.Args.most()), w, g, f, p, es, ls, h, xs, e, {==})

# FACT: a jump to the call c makes it, or its offer
def jump.is(+g: Gs, +c: Ss.Call, +p: Nat, +w: Maybe<&2, Ma.Waiter>, +xs: List<&2, Nt.Wd>, +s: Nt.State, +r: Nt.Res, ok1: Top(ws(g), w, Call.frames(c)), ends: Ss.T(Sa.Call.ends_with_frames(c)), suits: Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(c)}, c)), h: Jumps(g, w, Ss.Call.fn(c), p, xs, s, r)) ->
  Gc.Alt({r == Ss.Go.run(p, Ss.Go.jump{Ss.Call.fn(c)}, xs, s, fs(g)) : Nt.Res}, Offered(g, c, p, xs, s, r)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+v, Tuple{ew, Tuple{lt, e}}}}:
      Inr{(v, ((%ew : Top(ws(g), _, Call.frames(c)); ok1), (lt, ((ends, suits), e))))}

# the last local of a jump with the frame k
def last.cons(e: Nt.Exp, +e2: Nt.Exp, +rest: List<&2, Nt.Exp>) -> {Ma.Exps.last(Con{e, Con{e2, rest}}) == Ma.Exps.last(Con{e2, rest}) : Maybe<&2, Nat>}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{_}:
      {==}
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{_, _}:
      {==}
    case Nt.Exp.field{_, _, _}:
      {==}
    case Nt.Exp.byte{_, _}:
      {==}
    case Nt.Exp.op{_, _, _}:
      {==}
    case Nt.Exp.if{_, _, _, _, _}:
      {==}

def last.app(es: List<&2, Nt.Exp>, +k: Nt.Exp) -> {Ma.Exps.last(List.append(&2, Nt.Exp, es, [k])) == Ma.Exps.last([k]) : Maybe<&2, Nat>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, Nil{}}:
      last.cons(e, k, Nil{})
    case Con{+e, Con{+e2, +rest}}:
      Equal.trans(Maybe<&2, Nat>, Ma.Exps.last(Con{e, Con{e2, List.append(&2, Nt.Exp, rest, [k])}}), Ma.Exps.last(Con{e2, List.append(&2, Nt.Exp, rest, [k])}), Ma.Exps.last([k]), last.cons(e, e2, List.append(&2, Nt.Exp, rest, [k])), last.app(Con{e2, rest}, k))

# FACT: so what Ok says of the frame at a point holds for a jump there
def last.ok(+g: Gs, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +ks: List<&2, Fl.Frame>, h: Last(g, [k], ks)) -> Last(g, List.append(&2, Nt.Exp, es, [k]), ks):
  %Equal.sym(Maybe<&2, Nat>, Ma.Exps.last(List.append(&2, Nt.Exp, es, [k])), Ma.Exps.last([k]), last.app(es, k)) : Top(ws(g), Ma.Helds.find(hs(g), _), ks)
  h

# A frame
# -------

def found.old(h: Hs(), +n: Nat, a: Below(h, n)) -> {Ma.Helds.find(h, Some{n}) == None{} : Maybe<&2, Ma.Waiter>}:
  match h a:
    case Nil{} _:
      {==}
    case Con{Ma.Held{+i, +w}, +rest} Tuple{+lt, more}:
      %Equal.sym(Bool, Nat.is_eq(i, n), False{}, K.lt.ne(i, n, lt)) : {Bool.pick(Maybe<&2, Ma.Waiter>, _, Some{w}, Ma.Helds.find(rest, Some{n})) == None{} : Maybe<&2, Ma.Waiter>}
      found.old(rest, n, more)

def top.found(+l: List<&2, Ma.Waiter>, w: Maybe<&2, Ma.Waiter>, +f: Nt.Fn, +vs: Fl.Val, +ks: List<&2, Fl.Frame>, +e: {Ma.Waits.find(l, f) == w : Maybe<&2, Ma.Waiter>}) -> Top(l, w, Con{Fl.Frame{f, vs}, ks}):
  match w:
    case None{}:
      Unit{}
    case Some{_}:
      e

def grown(w: Maybe<&2, Ma.Waiter>, +l: List<&2, Ma.Waiter>, +h: Hs(), +n: Nat, +a: Below(h, n), +f: Nt.Fn, +vs: Fl.Val, +ks: List<&2, Fl.Frame>, +e: {Ma.Waits.find(l, f) == w : Maybe<&2, Ma.Waiter>}) ->
  Gc.And(Below(Ma.Held.add(n, w, h), 1n+n), Top(l, Ma.Helds.find(Ma.Held.add(n, w, h), Some{n}), Con{Fl.Frame{f, vs}, ks})):
  match w:
    case None{}:
      (below.up(h, n, a), (%Equal.sym(Maybe<&2, Ma.Waiter>, Ma.Helds.find(h, Some{n}), None{}, found.old(h, n, a)) : Top(l, _, Con{Fl.Frame{f, vs}, ks}); Unit{}))
    case Some{+x}:
      ((K.lt.next(n), below.up(h, n, a)), (%Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)) : Top(l, Bool.pick(Maybe<&2, Ma.Waiter>, _, Some{x}, Ma.Helds.find(h, Some{n})), Con{Fl.Frame{f, vs}, ks}); e))

# FACT: the frame that a cell makes at the local n
def ok.frame(+g: Gs, +p: Sp.Pt, h: Ok(g, p), +f: Nt.Fn, +vs: Fl.Val, +w: Nt.Wd, +i: Ss.Here) -> Ok(with(g, Ma.Held.add(Sp.Pt.n(p), Ma.Waits.find(ws(g), f), hs(g))), Sp.Pt.frame(Sp.Pt.local(p, w, i), Sp.Pt.loc(p), Fl.Frame{f, vs})):
  (a, _) = h
  grown(Ma.Waits.find(ws(g), f), ws(g), hs(g), Sp.Pt.n(p), a, f, vs, Sp.Pt.fs(p), {==})
