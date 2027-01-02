# The compile server: the patches of a compile
# ============================================
#
# Each function that a compile sends says how many bytes it has: its object is one that Object
# made (compile.sized).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Wasm/Build/proofs/walk_sound.bend as Wl
import ../../../Shared/proofs/kit.bend as K
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/session.bend as Se
import ../../../Incremental/Engine/proofs/law_compile.bend as Lc
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ./parts.bend as P
import ./sized.bend as Sz
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ../../../Compiler/Drive/proofs/terms.bend as Te

# Objects
# -------

def Out.sized(m: Maybe<&2, Bui.Out>) -> Data:
  match m:
    case Some{Bui.Out{ob, _, _}}:
      Sz.Obj.sized(ob)
    case None{}:
      Unit

def reached.sized(gs: G.Reg(), +g: G.Reg(), +t: Lk.Homes<Bui.Seen>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, h: La.Reached(gs, g, t, ss, f, ds)) -> Sz.Reg.sized(gs):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (a, b) = h
      (_, x) = b
      (_, y) = x
      (_, r) = y
      ({\{Nt.Home.def: +s => +k => e3 => {\{Some: \{Bui.Out: ob => _ => _ => z2 => e2 => (%K.some.inj(Ob.Obj, ob, o, e2) : Sz.Obj.sized(_); z2); \{}}; \{None: z2 => e2 => K.none.some(Ob.Obj, Sz.Obj.sized(o), o, e2); \{}}} : @m2: Maybe<&2, Bui.Out> -> @z2: Out.sized(m2) -> @e2: {La.Got.obj(Bd.Book, Bui.Got{m2, Op.Fresh.book(f, ds)}) == Some{o} : G.Obj()} -> Sz.Obj.sized(o)}(Bui.Known.made(Te.get.of(k, ds), Op.Fresh(f, ds), s), {\{Some: +d0 => \{Bd.Known: n => sg => +ifs => fd => (+r2 = Bd.Scope.of(Bd.Def.names(d0), ifs); {\{Dr.Opt: +bs => _ => Wl.bodies.sized(Ob.Obj.of(Sl.Home.funs(bs)), Wl.of.sized(Sl.Home.funs(bs))); \{}} : @o2: Dr.Opt -> Out.sized(Some{Bui.Out.of(o2, Bd.Scope.names(r2))})}(Bd.Def.opt(s, n, fd, sg, r2, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), ifs)), d0))); \{}}; \{None: \{Bd.Known: _ => _ => _ => _ => Unit{}; \{}}; \{}}} : @d2: Maybe<&2, Bk.Def> -> @kn2: Bd.Known -> Out.sized(Bui.Known.made(d2, kn2, s))}(Te.get.of(k, ds), Op.Fresh(f, ds)), e3); \{Nt.Home.rt: e3 => K.none.some(Ob.Obj, Sz.Obj.sized(o), o, e3); \{}}} : @h2: Nt.Home -> @e3: {La.Object(f, ds, h2) == Some{o} : G.Obj()} -> Sz.Obj.sized(o)}(i, a), reached.sized(rest, g, t, ss, f, ds, r))

def program.sized(+g: G.Reg(), +t: Lk.Homes<Bui.Seen>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, h: La.Program(g, t, ss, f, ds)) -> Sz.Reg.sized(g):
  (_, x) = h
  (_, y) = x
  (_, r) = y
  reached.sized(g, g, t, ss, f, ds, r)

# FACT: the homes of a fresh compile
def fresh.sized(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> Sz.Reg.sized(La.Fresh.homes(rt, f, ds)):
  program.sized(La.Fresh.homes(rt, f, ds), La.Walk.table(Bd.Book, La.Fresh.walk(rt, f, ds)), Ob.Obj.homes(La.Start(rt, f, ds), Nil{}), f, ds, La.the_fresh_program(rt, f, ds))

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

# a program from nothing with sized homes
def whole.sized(+rt: Ob.Obj, +es: List<&2, Lk.Edit>, f: E.Fair(es, Nil{}), a: Sz.Obj.sized(rt), b: Sz.Reg.sized(G.Reg.edits(es, Nil{}))) -> P.All.sized(En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es))):
  %Equal.sym(List<&2, Lk.Patch>, En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)), Tn.Turn.patches(Se.First(rt, es), Nil{}), Se.whole.first(rt, es)) : P.All.sized(_)
  Sz.turn.sized(Se.First(rt, es), Nil{}, ((Unit{}, f), (a, b)))

def status.sized(+rt: Ob.Obj, +rs: List<&2, Nt.Fun>, +w: Nt.Wd, e: {rt == Ob.Obj.of(rs) : Ob.Obj}) -> P.All.sized(En.Step.whole(Bui.Status.step(rt, w))):
  %Equal.sym(Lk.Step, Bui.Status.step(rt, w), Lk.Linked.step(Lk.Linked.empty(), Bui.Status.runtime(rt, w), Nil{}), Lc.status.step(rt, w)) : P.All.sized(En.Step.whole(_))
  whole.sized(Bui.Status.runtime(rt, w), Nil{}, Unit{}, with.sized(rt, rs, [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{w}}}], e), Unit{})

# FACT: the patches of any compile of the engine after the operations h
def compile.sized(+n: Op.Seed, +h: Op.Ops(), +ts: Tn.Turns(), +rs: List<&2, Nt.Fun>, +ew: {Op.Seed.runtime(n) == Ob.Obj.of(rs) : Ob.Obj}, +kept: La.Kept(n, h, ts)) -> P.All.sized(Patches.of(En.Engine.compile(Op.run(h, n)))):
  +ds = Op.book(h)
  +same = {Ls.same.refl(ds) : Op.Same(ds, h)}
  %Lc.compile.is(Op.run(h, n)) : P.All.sized(Patches.of(_))
  {\{En.Compiled: +qs => +st => +ok => \{Tuple: +g => \{Tuple: +la => \{Tuple: +t => \{Tuple: +us => \{Tuple: +e1 => \{Tuple: +ek => \{Tuple: _ => \{Tuple: +eq => \{Tuple: _ => \{Tuple: +fr => \{Tuple: _ => \{Tuple: +r => \{Tuple: +er => \{Tuple: +eh => _ => (%Equal.sym(En.Engine, st, En.Engine.with(Op.run(g, n), la), e1) : P.All.sized(Patches.of(En.Compiled.end(En.Compiled{qs, _, ok}))); By.bool(ok, ok2 => P.All.sized(Patches.of(En.Compiled.end(En.Compiled{qs, En.Engine.with(Op.run(g, n), la), ok2}))), (%Equal.sym(List<&2, Lk.Patch>, qs, Tn.Turn.patches(t, us), eq) : P.All.sized(_); Sz.turn.sized(t, us, ((r, fr), ((%Equal.sym(Ob.Obj, Tn.Turn.runtime(t), La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), er) : Sz.Obj.sized(_); with.sized(Op.Seed.runtime(n), rs, Bd.Start.funs(Op.Fresh(Op.Seed.fuel(n), ds)), ew)), (%Equal.sym(G.Reg(), Tn.Turns.homes(Con{t, us}), La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), eh) : Sz.Reg.sized(_); fresh.sized(Op.Seed.runtime(n), Op.Seed.fuel(n), ds)))))), (%Lc.end.false(qs, En.Engine.with(Op.run(g, n), la)) : P.All.sized(Patches.of(_)); By.bool(Lk.Linked.fits(Lk.Step.linked(Se.Bare(En.Engine.with(Op.run(g, n), la)))), b => P.All.sized(Patches.of(En.Compiled.plain(b, Se.Bare(En.Engine.with(Op.run(g, n), la)), En.Engine.with(Op.run(g, n), la)))), {\{Tuple: +es => \{Tuple: e2 => \{Tuple: f => eh2 => (%Equal.sym(Lk.Step, Se.Bare(En.Engine.with(Op.run(g, n), la)), Lk.Linked.step(Lk.Linked.empty(), La.Start(Op.Seed.runtime(n), 0n, ds), es), Equal.trans(Lk.Step, Se.Bare(En.Engine.with(Op.run(g, n), la)), Se.Bare(Op.run(g, n)), Lk.Linked.step(Lk.Linked.empty(), La.Start(Op.Seed.runtime(n), 0n, ds), es), Equal.sym(Lk.Step, Se.Bare(Op.run(g, n)), Se.Bare(En.Engine.with(Op.run(g, n), la)), Se.bare.with(Op.run(g, n), la)), Lc.bare.of(Op.run(g, n), Lk.Linked.step(Lk.Linked.empty(), La.Start(Op.Seed.runtime(n), 0n, ds), es), e2))) : P.All.sized(En.Step.whole(_)); whole.sized(La.Start(Op.Seed.runtime(n), 0n, ds), es, f, with.sized(Op.Seed.runtime(n), rs, Bd.Start.funs(Op.Fresh(0n, ds)), ew), (%Equal.sym(G.Reg(), G.Reg.edits(es, Nil{}), La.Fresh.homes(Op.Seed.runtime(n), 0n, ds), eh2) : Sz.Reg.sized(_); fresh.sized(Op.Seed.runtime(n), 0n, ds)))); \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, List<&2, Lk.Edit>, es2 => La.Plain(Op.run(g, n), n, ds, es2)> -> P.All.sized(En.Step.whole(Se.Bare(En.Engine.with(Op.run(g, n), la))))}(La.the_plain_program(n, g, ds, Lc.same.book(ds, g, h, ek, same))), status.sized(En.Engine.runtime(En.Engine.with(Op.run(g, n), la)), rs, Nt.Status.memory(), Equal.trans(Ob.Obj, En.Engine.runtime(En.Engine.with(Op.run(g, n), la)), Op.Seed.runtime(n), Ob.Obj.of(rs), Lc.with.run(n, g, la), ew)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @c2: En.Compiled -> @e3: La.Ends(c2, n, h, ds, ts) -> P.All.sized(Patches.of(En.Compiled.end(c2)))}(En.Engine.try(Op.run(h, n)), La.a_compile_is_a_turn(n, h, ds, same, ts, kept))
