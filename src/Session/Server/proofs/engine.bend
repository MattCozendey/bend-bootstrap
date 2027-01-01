# The compile server: the patches of a compile
# ============================================
#
# Each function that a compile sends says how many bytes it has: its object is one that Object
# made (compile.sized).

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Targets/Wasm/Build/proofs/walk_sound.bend as Wl
import ../../../Shared/proofs/kit.bend as K
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/core.bend as Co
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/link_turns.bend as Lt
import ../../../Incremental/Engine/proofs/link_laws.bend as Li
import ../../../Incremental/Engine/proofs/session.bend as Se
import ../../../Incremental/Engine/proofs/law_compile.bend as Lc
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ./parts.bend as P
import ./sized.bend as Sz
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Incremental/Engine/proofs/prog_names.bend as Pn

# Objects
# -------

def Out.sized(m: Maybe<&2, Wk.Out<Ob.Obj>>) -> Data:
  match m:
    case Some{Wk.Out{ob, _, _}}:
      Sz.Obj.sized(ob)
    case None{}:
      Unit

def opt.sized(o: Dr.Opt, +ks: List<&2, List<&2, Word(8n)>>) -> Out.sized(Some{Wk.Out.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, o, ks)}):
  match o:
    case Dr.Opt{+bs, +lg}:
      Wl.bodies.sized(Ob.Obj.of(Sl.Home.funs(~Tune.limits(), bs)), Wl.of.sized(Sl.Home.funs(~Tune.limits(), bs)))

def known.sized(d: Maybe<&2, Bk.Def>, kn: Bd.Known, +s: Nt.Side) -> Out.sized(Bui.Known.made(d, kn, s)):
  match d kn:
    case Some{+d0} Bd.Known{+n, +sg, +ifs, +fd}:
      +r = Bd.Scope.of(~Tune.limits(), Bd.Def.names(d0), ifs)
      opt.sized(Bd.Def.opt(~Tune.limits(), s, n, fd, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), ifs)), d0), Bd.Scope.names(r))
    case None{} Bd.Known{_, _, _, _}:
      Unit{}

def got.sized(m: Maybe<&2, Wk.Out<Ob.Obj>>, +b: Bd.Book, +o: Ob.Obj, z: Out.sized(m), e: {La.Got.obj(Ob.Obj, Bd.Book, Wk.Got{m, b}) == Some{o} : Maybe<&2, Ob.Obj>}) -> Sz.Obj.sized(o):
  match m:
    case Some{Wk.Out{+ob, _, _}}:
      %K.some.inj(Ob.Obj, ob, o, e) : Sz.Obj.sized(_)
      z
    case None{}:
      K.none.some(Ob.Obj, Sz.Obj.sized(o), o, e)

# FACT: an object of a fresh compile
def object.sized(+f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, +o: Ob.Obj, e: {La.Object(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, f, ds, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> Sz.Obj.sized(o):
  match h:
    case Nt.Home.def{+s, +k}:
      got.sized(Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~Tune.limits(), f, ds), s), Op.Fresh.book(~Tune.limits(), f, ds), o, known.sized(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~Tune.limits(), f, ds), s), e)
    case Nt.Home.rt{}:
      K.none.some(Ob.Obj, Sz.Obj.sized(o), o, e)

def reached.sized(gs: G.Reg(Ob.Obj), +g: G.Reg(Ob.Obj), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, h: La.Reached(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, gs, g, t, ss, f, ds)) -> Sz.Reg.sized(gs):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (a, b) = h
      (_, x) = b
      (_, y) = x
      (_, r) = y
      (object.sized(f, ds, i, o, a), reached.sized(rest, g, t, ss, f, ds, r))

def program.sized(+g: G.Reg(Ob.Obj), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, h: La.Program(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, g, t, ss, f, ds)) -> Sz.Reg.sized(g):
  (_, x) = h
  (_, y) = x
  (_, r) = y
  reached.sized(g, g, t, ss, f, ds, r)

# FACT: the homes of a fresh compile
def fresh.sized(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> Sz.Reg.sized(La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds)):
  program.sized(La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds), La.Walk.table(Ob.Obj, Bd.Book, La.Fresh.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds)), Ob.Obj.homes(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds), Nil{}), f, ds, La.the_fresh_program(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~Pn.names.found, rt, f, ds))

# rt: an object of the functions rs
def with.sized(+rt: Ob.Obj, +rs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, e: {rt == Ob.Obj.of(rs) : Ob.Obj}) -> Sz.Obj.sized(Lk.Runtime.with(rt, fs)):
  %Equal.sym(Ob.Obj, rt, Ob.Obj.of(rs), e) : Sz.Obj.sized(Lk.Runtime.with(_, fs))
  Wl.bodies.sized(Lk.Runtime.with(Ob.Obj.of(rs), fs), Wl.with.sized(rs, fs))

# Compiles
# --------

def Patches.of(c: En.Compiled) -> P.Patches():
  match c:
    case En.Compiled{qs, _, _}:
      qs

# the first turn t. In terms of t, since Bend compares two forms of a step by evaluation
def turn.one(+t: Tn.Turn(Ob.Obj, Ob.Obj), f: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Nil{}), a: Sz.Obj.sized(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t)), b: Sz.Reg.sized(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, Nil{}}))) -> P.All.sized(Tn.Turn.patches(t, Nil{})):
  Sz.turn.sized(t, Nil{}, ((Unit{}, f), (a, b)))

# a program from nothing with sized homes
def whole.sized(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, f: Tu.Fair(Ob.Obj, es, Nil{}), a: Sz.Obj.sized(rt), b: Sz.Reg.sized(G.Reg.edits(Ob.Obj, es, Nil{}))) -> P.All.sized(En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es))):
  %Equal.sym(List<&2, Lk.Patch>, En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)), Tn.Turn.patches(Se.First(rt, es), Nil{}), Se.whole.first(rt, es)) : P.All.sized(_)
  turn.one(Se.First(rt, es), f, a, b)

def status.sized(+rt: Ob.Obj, +rs: List<&2, Nt.Fun>, +w: Nt.Wd, e: {rt == Ob.Obj.of(rs) : Ob.Obj}) -> P.All.sized(En.Step.whole(Bui.Status.step(rt, w))):
  %Equal.sym(Lk.Step, Bui.Status.step(rt, w), Lk.Linked.step(Lk.Linked.empty(), Bui.Status.runtime(rt, w), Nil{}), Lc.status.step(rt, w)) : P.All.sized(En.Step.whole(_))
  whole.sized(Bui.Status.runtime(rt, w), Nil{}, Unit{}, with.sized(rt, rs, [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{w}}}], e), Unit{})

# the program without the optimizer, s, or the one that says that it is too large
def plain.sized(b: Bool, +s: Lk.Step, +st: En.Engine, +rs: List<&2, Nt.Fun>, h: P.All.sized(En.Step.whole(s)), e: {En.Engine.runtime(st) == Ob.Obj.of(rs) : Ob.Obj}) -> P.All.sized(Patches.of(Se.Plain(b, s, st))):
  match b:
    case True{}:
      h
    case False{}:
      status.sized(En.Engine.runtime(st), rs, Nt.Status.memory(), e)

def bare.sized(+st: En.Engine, +rt: Ob.Obj, +rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +es: List<&2, Be.Edit<Ob.Obj>>, e: {Se.Bare(st) == Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es) : Lk.Step}, f: Tu.Fair(Ob.Obj, es, Nil{}),
  eh: {G.Reg.edits(Ob.Obj, es, Nil{}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, 0n, ds) : G.Reg(Ob.Obj)}, er: {rt == Ob.Obj.of(rs) : Ob.Obj}) -> P.All.sized(En.Step.whole(Se.Bare(st))):
  %Equal.sym(Lk.Step, Se.Bare(st), Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), e) : P.All.sized(En.Step.whole(_))
  whole.sized(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es, f, with.sized(rt, rs, Bd.Start.funs(Op.Fresh(~Tune.limits(), 0n, ds)), er), (%Equal.sym(G.Reg(Ob.Obj), G.Reg.edits(Ob.Obj, es, Nil{}), La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, 0n, ds), eh) : Sz.Reg.sized(_); fresh.sized(rt, 0n, ds)))

# the program of the turn t fits, or the plain one goes out (Lc.end.if)
def end.sized(ok: Bool, +qs: List<&2, Lk.Patch>, +st: En.Engine, +rt: Ob.Obj, +rs: List<&2, Nt.Fun>, +f: Nat, +ds: List<&2, Bk.Def>, +t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), eq: {qs == Tn.Turn.patches(t, us) : List<&2, Lk.Patch>}, fr: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, us)), r: Tn.Right(us),
  er: {Tn.Turn.runtime(Ob.Obj, Ob.Obj, t) == La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds) : Ob.Obj}, eh: {Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds) : G.Reg(Ob.Obj)}, +es: {rt == Ob.Obj.of(rs) : Ob.Obj}, ew: {En.Engine.runtime(st) == Ob.Obj.of(rs) : Ob.Obj}, plain: P.All.sized(En.Step.whole(Se.Bare(st)))) -> P.All.sized(Patches.of(En.Compiled.end(Co.Compiled{qs, st, ok}))):
  match ok:
    case True{}:
      %Equal.sym(List<&2, Lk.Patch>, qs, Tn.Turn.patches(t, us), eq) : P.All.sized(_)
      Sz.turn.sized(t, us, ((r, fr), ((%Equal.sym(Ob.Obj, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds), er) : Sz.Obj.sized(_); with.sized(rt, rs, Bd.Start.funs(Op.Fresh(~Tune.limits(), f, ds)), es)),
        (%Equal.sym(G.Reg(Ob.Obj), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}), La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds), eh) : Sz.Reg.sized(_); fresh.sized(rt, f, ds)))))
    case False{}:
      %Lc.end.false(qs, st) : P.All.sized(Patches.of(_))
      plain.sized(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), Se.Bare(st), st, rs, plain, ew)

# the plain program of the engine after the operations g, whatever its last program was
def bare.plain(+n: Op.Seed<Ob.Obj>, +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +rs: List<&2, Nt.Fun>, +ew: {Op.Seed.runtime(Ob.Obj, n) == Ob.Obj.of(rs) : Ob.Obj}, h: Sigma<&2, &2, List<&2, Be.Edit<Ob.Obj>>, es => Li.Plain(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), n, ds, es)>) -> P.All.sized(En.Step.whole(Se.Bare(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)))):
  (+es, p) = h
  (e, q) = p
  (f, eh) = q
  bare.sized(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), Op.Seed.runtime(Ob.Obj, n), rs, ds, es, Equal.trans(Lk.Step, Se.Bare(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), Se.Bare(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)), Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), 0n, ds), es), Equal.sym(Lk.Step, Se.Bare(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)), Se.Bare(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), Se.bare.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), Lc.bare.of(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), 0n, ds), es), e)), f, eh, ew)

def ends.sized(c: La.Tried(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(Ob.Obj, Ob.Obj), +rs: List<&2, Nt.Fun>, +ew: {Op.Seed.runtime(Ob.Obj, n) == Ob.Obj.of(rs) : Ob.Obj}, +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), e: Lt.Ends(c, n, h, ds, ts)) -> P.All.sized(Patches.of(En.Compiled.end(c))):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      (+g, x1) = e
      (+la, x2) = x1
      (+t, x3) = x2
      (+us, x4) = x3
      (+e1, y1) = x4
      (+ek, y2) = y1
      (_, y3) = y2
      (+eq, y4) = y3
      (_, y5) = y4
      (+fr, y6) = y5
      (_, y7) = y6
      (+r, y8) = y7
      (+er, y9) = y8
      (+eh, _) = y9
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), e1) : P.All.sized(Patches.of(En.Compiled.end(Co.Compiled{qs, _, ok})))
      end.sized(ok, qs, En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), Op.Seed.runtime(Ob.Obj, n), rs, Op.Seed.fuel(Ob.Obj, n), ds, t, us, eq, fr, r, er, eh, ew, Equal.trans(Ob.Obj, En.Engine.runtime(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), Op.Seed.runtime(Ob.Obj, n), Ob.Obj.of(rs), Lc.with.run(n, g, la), ew), bare.plain(n, g, la, ds, rs, ew, Li.the_plain_program(n, g, ds, Lc.same.book(ds, g, h, ek, same))))

# FACT: the patches of any compile of the engine after the operations h
def compile.sized(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +rs: List<&2, Nt.Fun>, +ew: {Op.Seed.runtime(Ob.Obj, n) == Ob.Obj.of(rs) : Ob.Obj}, +kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, ts)) -> P.All.sized(Patches.of(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))):
  +ds = Op.book(Ob.Obj, Lk.Linked, h)
  +same = {Ls.same.refl(ds) : Op.Same(Ob.Obj, Lk.Linked, ds, h)}
  %Lc.compile.is(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)) : P.All.sized(Patches.of(_))
  ends.sized(En.Engine.try(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), n, h, ds, ts, rs, ew, same, Lt.compile.turn(n, h, ds, same, ts, kept))
