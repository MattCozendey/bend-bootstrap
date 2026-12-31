# The program of a role in Flow pushes no hook
# ============================================
#
# FACT flow: when no block of a program pushes a frame of the hook, no block of its helper does: Select joins and recodes the homes, a cut is a part of a
# code, and the hook is stuck. FACT ready: what frames_over.bend asks of the blocks of a helper.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Recode/impl.bend as Rc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../Pair/role.bend as Ro
import ../../../Spirv/tuning.bend as Tuns
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./answer_law.bend as Al
import ./cut_ok.bend as Ck
import ./frames_over.bend as Fo
import ./hook_free.bend as Hk
import ./free_join.bend as Fj
import ./free_recode.bend as Fr
import ./helper_answer.bend as Ha
import ./role_fine.bend as Rf
import ./steps.bend as St
import ./valid_hook.bend as Vh

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Free(+bs: Bls()) -> Data:
  T(Hk.Blocks.free(bs))

# Lists of blocks
# ---------------

def hd(+b: Fl.Block, +r: Bls(), +h: Free(Con{b, r})) -> T(Hk.Block.free(b)):
  K.and.l(Hk.Block.free(b), Hk.Blocks.free(r), h)

def tl(+b: Fl.Block, +r: Bls(), +h: Free(Con{b, r})) -> Free(r):
  K.and.r(Hk.Block.free(b), Hk.Blocks.free(r), h)

def app(as: Bls(), +bs: Bls(), +h: Free(as), +g: Free(bs)) -> Free(List.append(&2, Fl.Block, as, bs)):
  match as:
    case Nil{}:
      g
    case Con{+a, +r}:
      K.and.i(Hk.Block.free(a), Hk.Blocks.free(List.append(&2, Fl.Block, r, bs)), hd(a, r, h), app(r, bs, tl(a, r, h), g))

def left(as: Bls(), +bs: Bls(), +h: Free(List.append(&2, Fl.Block, as, bs))) -> Free(as):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      K.and.i(Hk.Block.free(a), Hk.Blocks.free(r), hd(a, List.append(&2, Fl.Block, r, bs), h), left(r, bs, tl(a, List.append(&2, Fl.Block, r, bs), h)))

def right(as: Bls(), +bs: Bls(), +h: Free(List.append(&2, Fl.Block, as, bs))) -> Free(bs):
  match as:
    case Nil{}:
      h
    case Con{+a, +r}:
      right(r, bs, tl(a, List.append(&2, Fl.Block, r, bs), h))

# Homes
# -----

def join.go(~limits: Cfg.Limits, bs: Bls(), +h: Nt.Home, +all: Bls(), +g: Free(all), +w: Free(bs)) -> Free(Sl.Blocks.join.go(~limits, bs, h, all)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      K.and.i(Hk.Block.free(Sl.Block.join(~limits, b, h, all)), Hk.Blocks.free(Sl.Blocks.join.go(~limits, r, h, all)), Fj.block(~limits, b, h, all, g, hd(b, r, w)), join.go(~limits, r, h, all, g, tl(b, r, w)))

def joined.if(z: Bool, +js: Bls(), +bs: Bls(), +j: Free(js), +w: Free(bs)) -> Free(Sl.Joined.if(z, js, bs)):
  match z:
    case True{}:
      j
    case False{}:
      w

def open.if(~limits: Cfg.Limits, o: Bool, +bs: Bls(), +w: Free(bs)) -> Free(Sl.Open.blocks(~limits, o, bs)):
  match o:
    case True{}:
      joined.if(Sl.Blocks.fit(Sl.Blocks.join(~limits, bs)), Sl.Blocks.join(~limits, bs), bs, join.go(~limits, bs, Sl.Blocks.home(bs), bs, w, w), w)
    case False{}:
      w

def code.or(z: Bool, +c: Fl.Code, +n: Nat, +d: Fl.Code, +m: U32, +w: T(Hk.Code.free(c)), +e: {(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}) && Sl.Code.is_small(d, m)) == z : Bool}) -> T(Hk.Code.free(Sl.Code.or(z, d, c))):
  match z:
    case True{}:
      Fr.walk(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}), Sl.Code.is_small(d, m), e), w)
    case False{}:
      w

def near.if(z: Bool, +c: Fl.Code, +n: Nat, +m: U32, +w: T(Hk.Code.free(c))) -> T(Hk.Code.free(Sl.Code.near.if(z, c, n, m))):
  match z:
    case True{}:
      code.or(Rc.Same.code(c, Rc.Mode.same{}, Sl.Code.near(c, n), Rc.Levels.from(n, 0n), n, Nil{}) && Sl.Code.is_small(Sl.Code.near(c, n), m), c, n, Sl.Code.near(c, n), m, w, {==})
    case False{}:
      w

def recode.one(b: Fl.Block, +m: U32, w: T(Hk.Block.free(b))) -> T(Hk.Block.free(Sl.Block.recode(b, m))):
  match b:
    case Fl.Block{+f, +k, +n, +c}:
      near.if(Sl.Code.wraps(c, False{}), c, n, m, w)

def recode.all(bs: Bls(), +m: U32, +w: Free(bs)) -> Free(Sl.Blocks.recode(bs, m)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      K.and.i(Hk.Block.free(Sl.Block.recode(b, m)), Hk.Blocks.free(Sl.Blocks.recode(r, m)), recode.one(b, m, hd(b, r, w)), recode.all(r, m, tl(b, r, w)))

def recode.if(o: Bool, +bs: Bls(), +m: U32, +w: Free(bs)) -> Free(Sl.Open.recode(o, bs, m)):
  match o:
    case True{}:
      recode.all(bs, m, w)
    case False{}:
      w

def home(~limits: Cfg.Limits, +bs: Bls(), +w: Free(bs)) -> Free(Sl.Home.blocks(~limits, bs)):
  +js = Sl.Home.joined(~limits, bs)
  recode.if(Sl.Blocks.are_open(js), js, Sl.Join.room(), open.if(~limits, Sl.Blocks.are_open(bs), bs, w))

def parts(~limits: Cfg.Limits, ps: Pts(), +w: Free(Fs.Parts.blocks(ps))) -> Free(Fs.Parts.blocks(J.Parts.join(~limits, ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +r}:
      app(Sl.Home.blocks(~limits, bs), Fs.Parts.blocks(J.Parts.join(~limits, r)), home(~limits, bs, left(bs, Fs.Parts.blocks(r), w)), parts(~limits, r, right(bs, Fs.Parts.blocks(r), w)))

# The cuts of a helper
# --------------------

def May(m: Maybe<&2, Fl.Code>) -> Data:
  match m:
    case Some{+c}:
      T(Hk.Code.free(c))
    case None{}:
      Unit

def when(z: Bool, +d: Fl.Code, w: T(Hk.Code.free(d))) -> May(Cu.Code.when(z, d)):
  match z:
    case True{}:
      w
    case False{}:
      Unit{}

def map(m: Maybe<&2, Fl.Code>, -f: Fl.Code -> Fl.Code, k: @+d: Fl.Code -> T(Hk.Code.free(d)) -> T(Hk.Code.free(f(d))), h: May(m)) -> May(Maybe.map(&2, Fl.Code, Fl.Code, f, m)):
  match m:
    case Some{+c}:
      k(c, h)
    case None{}:
      Unit{}

def bind(hs: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Maybe<&2, Fl.Code>, -f: Fl.Code -> Fl.Code, g: @+i: Nc.Holes() -> May(more(i)), k: @+d: Fl.Code -> T(Hk.Code.free(d)) -> T(Hk.Code.free(f(d)))) -> May(Cu.Code.bind(hs, more, f)):
  match hs:
    case Some{+i}:
      map(more(i), f, k, g(i))
    case None{}:
      Unit{}

def cut(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +w: T(Hk.Code.free(c))) -> May(Cu.Code.cut(c, n, hs, Cu.End.call{})):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      when(Cu.Reads.is_last(Nc.Code.scan(d, n, hs, Nil{})), d, K.and.r(Hk.Fn.free(g), Hk.Code.free(d), w))
    case Fl.Code.op{+o, +d}:
      bind(Nc.Op.holes(o, n, hs), h => Cu.Code.cut(d, 1n+n, h, Cu.End.call{}), r => Fl.Code.op{o, r}, i => cut(d, 1n+n, i, w), r => x => x)
    case Fl.Code.open{+a, +d}:
      bind(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), h => Cu.Code.cut(d, 2n+n, h, Cu.End.call{}), r => Fl.Code.open{a, r}, i => cut(d, 2n+n, i, w), r => x => x)
    case Fl.Code.split{+q, +a, +d}:
      bind(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), h => Cu.Code.cut(d, 2n+n, h, Cu.End.call{}), r => Fl.Code.split{q, a, r}, i => cut(d, 2n+n, i, w), r => x => x)
    case Fl.Code.unpair{+a, +d}:
      bind(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), h => Cu.Code.cut(d, 3n+n, h, Cu.End.call{}), r => Fl.Code.unpair{a, r}, i => cut(d, 3n+n, i, w), r => x => x)
    case Fl.Code.pair{+q, +a, +d}:
      bind(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), h => Cu.Code.cut(d, 2n+n, h, Cu.End.call{}), r => Fl.Code.pair{q, a, r}, i => cut(d, 2n+n, i, w), r => x => x)
    case Fl.Code.data{+a, +d}:
      bind(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), h => Cu.Code.cut(d, n, h, Cu.End.call{}), r => Fl.Code.data{a, r}, i => cut(d, n, i, w), r => x => x)
    case Fl.Code.rfl{+a, +d}:
      bind(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), h => Cu.Code.cut(d, n, h, Cu.End.call{}), r => Fl.Code.rfl{a, r}, i => cut(d, n, i, w), r => x => x)
    case Fl.Code.norm{+a, +d}:
      bind(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), h => Cu.Code.cut(d, 1n+n, h, Cu.End.call{}), r => Fl.Code.norm{a, r}, i => cut(d, 1n+n, i, w), r => x => x)
    case Fl.Code.mat{_, _, _, _}:
      Unit{}
    case Fl.Code.arm{_, _, _, _, _, _}:
      Unit{}
    case Fl.Code.more{_, _, _}:
      Unit{}
    case Fl.Code.num{_, _, _, _}:
      Unit{}
    case Fl.Code.test{_, _, _, _, _}:
      Unit{}
    case Fl.Code.len{_, _, _}:
      Unit{}
    case Fl.Code.at{_, _, _, _, _}:
      Unit{}
    case Fl.Code.put{_, _, _, _, _, _}:
      Unit{}
    case Fl.Code.ret{_}:
      Unit{}
    case Fl.Code.eval{_}:
      Unit{}
    case Fl.Code.app{_, _, _}:
      Unit{}
    case Fl.Code.apply{_, _, _}:
      Unit{}
    case Fl.Code.jump{_, _}:
      Unit{}
    case Fl.Code.min{_, _}:
      Unit{}
    case Fl.Code.stuck{}:
      Unit{}

def May.cut(m: Maybe<&2, Cu.Cut>) -> Data:
  match m:
    case Some{Cu.Cut{_, _, _, +b}}:
      T(Hk.Block.free(b))
    case None{}:
      Unit

def cut.when(m: Maybe<&2, Fl.Code>, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, h: May(m)) -> May.cut(Cu.Cut.when(m, f, n, c, g, Cu.End.call{})):
  match m:
    case Some{+d}:
      h
    case None{}:
      Unit{}

def cut.of(z: Bool, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +w: T(Hk.Code.free(c))) -> May.cut(Cu.Cut.of(z, f, n, c, g, Cu.End.call{})):
  match z:
    case True{}:
      cut.when(Cu.Code.cut(c, n, [0n], Cu.End.call{}), f, n, c, g, cut(c, n, [0n], w))
    case False{}:
      Unit{}

def cut.block(b: Fl.Block, +g: Nt.Fn, w: T(Hk.Block.free(b))) -> May.cut(Cu.Block.cut(b, g, Cu.End.call{})):
  match b:
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      cut.of(Nat.is_le(n, 31n), f, n, c, g, w)
    case Fl.Block{_, Fl.Way.run{}, _, _}:
      Unit{}
    case Fl.Block{_, Fl.Way.fun{_}, _, _}:
      Unit{}
    case Fl.Block{_, Fl.Way.exp{}, _, _}:
      Unit{}

def Cuts.free(cs: List<&2, Cu.Cut>) -> Data:
  Free(Cu.Cuts.blocks(cs))

def add(m: Maybe<&2, Cu.Cut>, +u: Nat, -more: Nat -> List<&2, Cu.Cut>, h: May.cut(m), k: @+v: Nat -> Cuts.free(more(v))) -> Cuts.free(Cu.Cuts.add(m, u, more)):
  match m:
    case Some{Cu.Cut{_, _, _, +b}}:
      Fj.both(Hk.Block.free(b), Hk.Blocks.free(Cu.Cuts.blocks(more(1n+u))), h, k(1n+u))
    case None{}:
      k(u)

def cuts.of(bs: Bls(), +u: Nat, +w: Free(bs)) -> Cuts.free(Cu.Blocks.cuts(bs, u, Cu.End.call{})):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      add(Cu.Block.cut(b, Nt.Home.fn(Cu.Home.cuts(), u), Cu.End.call{}), u, v => Cu.Blocks.cuts(r, v, Cu.End.call{}), cut.block(b, Nt.Home.fn(Cu.Home.cuts(), u), hd(b, r, w)), v => cuts.of(r, v, tl(b, r, w)))

def cuts.app(as: List<&2, Cu.Cut>, +bs: List<&2, Cu.Cut>, +h: Cuts.free(as), +g: Cuts.free(bs)) -> Cuts.free(List.append(&2, Cu.Cut, as, bs)):
  match as:
    case Nil{}:
      g
    case Con{Cu.Cut{_, _, _, +b}, +r}:
      K.and.i(Hk.Block.free(b), Hk.Blocks.free(Cu.Cuts.blocks(List.append(&2, Cu.Cut, r, bs))), hd(b, Cu.Cuts.blocks(r), h), cuts.app(r, bs, tl(b, Cu.Cuts.blocks(r), h), g))

def cuts(ps: Pts(), +u: Nat, +w: Free(Fs.Parts.blocks(ps))) -> Cuts.free(Cu.Parts.cuts(ps, u, Cu.End.call{})):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{_, +bs}, +r}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.call{})
      +v = Nat.add(List.length(&2, Cu.Cut, cs), u)
      cuts.app(cs, Cu.Parts.cuts(r, v, Cu.End.call{}), cuts.of(bs, u, left(bs, Fs.Parts.blocks(r), w)), cuts(r, v, right(bs, Fs.Parts.blocks(r), w)))

# The program
# -----------

def parts.app(ps: Pts(), +qs: Pts(), +h: Free(Fs.Parts.blocks(ps)), +g: Free(Fs.Parts.blocks(qs))) -> Free(Fs.Parts.blocks(List.append(&2, Fs.Part, ps, qs))):
  match ps:
    case Nil{}:
      g
    case Con{Fs.Part{_, +bs}, +r}:
      app(bs, Fs.Parts.blocks(List.append(&2, Fs.Part, r, qs)), left(bs, Fs.Parts.blocks(r), h), parts.app(r, qs, right(bs, Fs.Parts.blocks(r), h), g))

# the blocks of the runtime are known: they push no hook
def front(+as: Bls(), +w: Free(as)) -> Free(List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), as}))):
  app(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), as}), {==}, app(Fl.Rt.lists(), Con{Fl.Rt.thunk(), as}, {==}, K.and.i(Hk.Block.free(Fl.Rt.thunk()), Hk.Blocks.free(as), {==}, w)))

def back(+as: Bls(), +w: Free(List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), as})))) -> Free(as):
  tl(Fl.Rt.thunk(), as, right(Fl.Rt.lists(), Con{Fl.Rt.thunk(), as}, right(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), as}), w)))

def flow.of(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +w: Free(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)))) -> Free(Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.call{}))):
  +cs = Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.call{}))
  +hs = {[Vh.Hook.block(Cu.End.call{})] : Bls()}
  +wp = right(st, Fs.Parts.blocks(ps), w)
  +js = J.Parts.join(~limits, ps)
  front(List.append(&2, Fl.Block, Sl.Home.blocks(~limits, st), Fs.Parts.blocks(List.append(&2, Fs.Part, js, Ck.Own(cs, hs)))),
    app(Sl.Home.blocks(~limits, st), Fs.Parts.blocks(List.append(&2, Fs.Part, js, Ck.Own(cs, hs))), home(~limits, st, left(st, Fs.Parts.blocks(ps), w)),
      parts.app(js, Ck.Own(cs, hs), parts(~limits, ps, wp), app(cs, List.append(&2, Fl.Block, hs, Nil{}), cuts(ps, 0n, wp), {==}))))

# FACT
def flow(~limits: Cfg.Limits, p: Fs.Prog, +w: Free(Fs.Prog.blocks(p))) -> Free(Fs.Prog.blocks(Rf.Flow(~limits, p, Cu.End.call{}))):
  match p:
    case Fs.Prog{+st, +ps}:
      flow.of(~limits, st, ps, back(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), w))

def ready.of(p: Fs.Prog, +bs: Bls(), +f: Free(bs), h: Rf.Prog.has(p, Cu.End.call{}, bs)) -> Fo.Ready(bs):
  match p:
    case Fs.Prog{_, _}:
      (_, k) = h
      (f, Ha.hook.has(bs, k))

# FACT
def ready(~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +a: T(Ck.Apart(p)), +w: Free(Fs.Prog.blocks(p))) -> Fo.Ready(Fs.Prog.blocks(Rf.Flow(~limits, p, Cu.End.call{}))):
  ready.of(p, Fs.Prog.blocks(Rf.Flow(~limits, p, Cu.End.call{})), flow(~limits, p, w), Rf.has(~limits, p, Cu.End.call{}, Rf.flow(~limits, p, Cu.End.call{}, ok, a)))

def fine(~limits: Cfg.Limits, +q: Fs.Prog, +w: Free(Fs.Prog.blocks(q)), h: Al.Fine(q)) -> Fo.Ready(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{}))):
  (+ok, +a) = h
  ready(~limits, q, ok, a, w)

# FACT: for the program of a run
def run(~limits: Cfg.Limits, +q: Fs.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +good: St.Run.good(~limits, Ro.Run{q, p, i, rs})) -> Fo.Ready(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{}))):
  fine(~limits, q, Hk.run(~limits, q, p, i, rs, good), Al.good.fine(~limits, q, p, i, rs, good))

# with the limits of each target, so that the solver sees it
def wasm(+q: Fs.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +good: St.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs})) -> Fo.Ready(Fs.Prog.blocks(Rf.Flow(~Tune.limits(), q, Cu.End.call{}))):
  run(~Tune.limits(), q, p, i, rs, good)

def spirv(+q: Fs.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +good: St.Run.good(~Tuns.limits(), Ro.Run{q, p, i, rs})) -> Fo.Ready(Fs.Prog.blocks(Rf.Flow(~Tuns.limits(), q, Cu.End.call{}))):
  run(~Tuns.limits(), q, p, i, rs, good)
