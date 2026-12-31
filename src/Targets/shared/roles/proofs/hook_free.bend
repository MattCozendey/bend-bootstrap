# No code of a program pushes the frame of a hook
# ===============================================
#
# The optimizer and the plain code push only frames of the def that they write, or of the runtime. So when no home of the program has the name
# of the hook (Apart of cut_ok.bend), no block pushes the hook. FACT prog: this, for the program of a book.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Naive/proofs/ghost.bend as Gh
import ../../../../Compiler/Naive/proofs/sigs.bend as Sg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Levels/impl.bend as Lv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/whole.bend as Bw
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Compiler/Drive/proofs/call_defs.bend as Cf
import ../../../../Compiler/Drive/proofs/fast_run.bend as Fr
import ../../../../Program/impl.bend as Pg
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../cut.bend as Cu
import ./cut_ok.bend as Ck
import ./state.bend as Sa
import ./steps.bend as Sp

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# The test
# --------

def Fn.free(f: Nt.Fn) -> Bool:
  Bool.not(Sa.Fn.is_hook(f))

# no push of the code c has the name of the hook
def Code.free(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.op{_, a}:
      Code.free(a)
    case Fl.Code.push{f, _, a}:
      Fn.free(f) && Code.free(a)
    case Fl.Code.open{_, a}:
      Code.free(a)
    case Fl.Code.split{_, _, a}:
      Code.free(a)
    case Fl.Code.unpair{_, a}:
      Code.free(a)
    case Fl.Code.pair{_, _, a}:
      Code.free(a)
    case Fl.Code.data{_, a}:
      Code.free(a)
    case Fl.Code.rfl{_, a}:
      Code.free(a)
    case Fl.Code.mat{_, _, a, b}:
      Code.free(a) && Code.free(b)
    case Fl.Code.norm{_, a}:
      Code.free(a)
    case Fl.Code.arm{_, _, _, a, b, c}:
      Code.free(a) && (Code.free(b) && Code.free(c))
    case Fl.Code.more{_, a, b}:
      Code.free(a) && Code.free(b)
    case Fl.Code.num{_, _, a, b}:
      Code.free(a) && Code.free(b)
    case Fl.Code.test{_, _, _, a, b}:
      Code.free(a) && Code.free(b)
    case Fl.Code.len{_, a, b}:
      Code.free(a) && Code.free(b)
    case Fl.Code.at{_, _, _, a, b}:
      Code.free(a) && Code.free(b)
    case Fl.Code.put{_, _, _, _, a, b}:
      Code.free(a) && Code.free(b)
    case Fl.Code.ret{_}:
      True{}
    case Fl.Code.eval{_}:
      True{}
    case Fl.Code.app{_, _, _}:
      True{}
    case Fl.Code.apply{_, _, _}:
      True{}
    case Fl.Code.jump{_, _}:
      True{}
    case Fl.Code.min{_, _}:
      True{}
    case Fl.Code.stuck{}:
      True{}

def Block.free(b: Fl.Block) -> Bool:
  match b:
    case Fl.Block{_, _, _, c}:
      Code.free(c)

def Blocks.free(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Block.free(b) && Blocks.free(rest)

# the home is not that of the hook
def Clear(+o: Nt.Home) -> Data:
  {Nt.Home.is_eq(o, Cu.Home.hook()) == False{} : Bool}

def home.free(o: Nt.Home, +u: Nat, +h: Clear(o)) -> T(Fn.free(Nt.Home.fn(o, u))):
  match o:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s, k}, Cu.Home.hook()), False{}, h) : T(Bool.not(Bool.and(_, Nat.is_eq(u, 0n))))
      {==}

def two(a: Bool, -b: Bool, h: T(a), g: T(b)) -> T(Bool.and(a, b)):
  K.and.i(a, b, h, g)

# The optimizer: one block
# ------------------------

def Coded.ok(r: Dr.Coded) -> Data:
  match r:
    case Dr.Coded{Some{c}, _}:
      T(Code.free(c))
    case Dr.Coded{None{}, _}:
      Unit

def Driven.ok(r: Dr.Driven) -> Data:
  match r:
    case Dr.Driven{Some{c}, _, _}:
      T(Code.free(c))
    case Dr.Driven{None{}, _, _}:
      Unit

def Ctx.home(cx: Dr.Ctx) -> Nt.Home:
  match cx:
    case Dr.Ctx{o, _, _}:
      o

def ctx.free(cx: Dr.Ctx, +u: Nat, h: Clear(Ctx.home(cx))) -> T(Fn.free(Dr.Ctx.fn(cx, u))):
  match cx h:
    case Dr.Ctx{+o, _, _} +h:
      home.free(o, u, h)

def placed.then(r: Dr.Placed, +cx: Dr.Ctx, -next: Nt.Fn -> Dr.World -> Dr.Coded, k: @+u: Nat -> @+w: Dr.World -> Coded.ok(next(Dr.Ctx.fn(cx, u), w))) -> Coded.ok(Dr.Placed.then(r, cx, next)):
  match r:
    case Dr.Placed{+u, +w}:
      k(u)(w)

def push.codes(~limits: Cfg.Limits, ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +o: Clear(Ctx.home(cx)), +c: Fl.Code, +w: Dr.World, +h: T(Code.free(c))) -> Coded.ok(Dr.Push.codes(~limits, ps, cx, c, w)):
  match ps:
    case Nil{}:
      h
    case Con{Dr.Push{+t, +as}, +rest}:
      placed.then(Dr.World.place(~limits, w, t), cx, u => w2 => Dr.Push.codes(~limits, rest, cx, Fl.Code.push{u, as, c}, w2),
        +u => +w2 => push.codes(~limits, rest, cx, o, Fl.Code.push{Dr.Ctx.fn(cx, u), as, c}, w2, two(Fn.free(Dr.Ctx.fn(cx, u)), Code.free(c), ctx.free(cx, u, o), h)))

def coded.if(ok: Bool, -w: Dr.World, -next: Dr.World -> Dr.Coded, k: Coded.ok(next(w))) -> Coded.ok(Dr.Coded.if(ok, w, next)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      k

def end.code(~limits: Cfg.Limits, e: Dr.End, +ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +o: Clear(Ctx.home(cx)), +w: Dr.World) -> Coded.ok(Dr.End.code(~limits, e, ps, cx, w)):
  match e:
    case Dr.End.ret{+a}:
      push.codes(~limits, ps, cx, o, Fl.Code.ret{a}, w, {==})
    case Dr.End.eval{+a}:
      push.codes(~limits, ps, cx, o, Fl.Code.eval{a}, w, {==})
    case Dr.End.app{+d, +g, +x}:
      push.codes(~limits, ps, cx, o, Fl.Code.app{d, g, x}, w, {==})
    case Dr.End.min{+a, +b}:
      push.codes(~limits, ps, cx, o, Fl.Code.min{a, b}, w, {==})
    case Dr.End.call{+k, +as}:
      coded.if(Dr.Info.takes(Dr.Ctx.info(cx, k), as), w, w1 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w1), push.codes(~limits, ps, cx, o, Fl.Code.jump{Nt.Fn.call(k), as}, w, {==}))
    case Dr.End.goto{+h, +as}:
      coded.if(Dr.Tpl.takes(h, as), w, w1 => Dr.Placed.then(Dr.World.place(~limits, w1, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{u, as}, w2)),
        placed.then(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{u, as}, w2), +u => +w2 => push.codes(~limits, ps, cx, o, Fl.Code.jump{Dr.Ctx.fn(cx, u), as}, w2, {==})))
    case Dr.End.box{+h, +as}:
      placed.then(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.push{u, as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2),
        +u => +w2 => push.codes(~limits, ps, cx, o, Fl.Code.push{Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2, two(Fn.free(Dr.Ctx.fn(cx, u)), True{}, ctx.free(cx, u, o), {==})))
    case Dr.End.stuck{}:
      {==}
    case Dr.End.none{}:
      Unit{}

def coded.driven(r: Dr.Coded, -h: Dr.Chooser, k: Coded.ok(r)) -> Driven.ok(Dr.Coded.driven(r, h)):
  match r:
    case Dr.Coded{Some{_}, _}:
      k
    case Dr.Coded{None{}, _}:
      Unit{}

def bind.free(b: Dr.Bind, -c: Fl.Code, h: T(Code.free(c))) -> T(Code.free(Dr.Bind.code(b, c))):
  match b:
    case Dr.Bind.op{_}:
      h
    case Dr.Bind.split{_, _}:
      h
    case Dr.Bind.unpair{_}:
      h
    case Dr.Bind.data{_}:
      h
    case Dr.Bind.rfl{_}:
      h
    case Dr.Bind.norm{_}:
      h

def driven.bind(+b: Dr.Bind, r: Dr.Driven, k: Driven.ok(r)) -> Driven.ok(Dr.Driven.bind(b, r)):
  match r:
    case Dr.Driven{Some{c}, _, _}:
      bind.free(b, c, k)
    case Dr.Driven{None{}, _, _}:
      Unit{}

def driven.held(b: Maybe<&2, Dr.Bind>, r: Dr.Driven, k: Driven.ok(r)) -> Driven.ok(Dr.Driven.held(b, r)):
  match b:
    case None{}:
      k
    case Some{+o}:
      driven.bind(o, r, k)

def driven.guard(-u: Nt.Num, -a: Fl.Atom, +no: Fl.Code, r: Dr.Driven, j: T(Code.free(no)), k: Driven.ok(r)) -> Driven.ok(Dr.Driven.guard(u, a, no, r)):
  match r:
    case Dr.Driven{Some{+c}, _, _}:
      two(Code.free(c), Code.free(no), k, j)
    case Dr.Driven{None{}, _, _}:
      Unit{}

def fork.free(f: Dr.Fork, +o: Fl.Code, +h: Fl.Code, +m: Fl.Code, a: T(Code.free(o)), b: T(Code.free(h)), c: T(Code.free(m))) -> T(Code.free(Dr.Fork.code(f, o, h, m))):
  match f:
    case Dr.Fork.test{_, _, _}:
      two(Code.free(h), Code.free(m), b, c)
    case Dr.Fork.mat{_, _}:
      two(Code.free(h), Code.free(m), b, c)
    case Dr.Fork.arm{_, _, _}:
      two(Code.free(h), Code.free(o) && Code.free(m), b, two(Code.free(o), Code.free(m), a, c))
    case Dr.Fork.num{_, _}:
      two(Code.free(h), Code.free(m), b, c)

def fork.of(+f: Dr.Fork, +o: Fl.Code, +c: Fl.Code, r: Dr.Driven, a: T(Code.free(o)), b: T(Code.free(c)), k: Driven.ok(r)) -> Driven.ok(Dr.Driven.fork.of(f, o, c, r)):
  match r:
    case Dr.Driven{Some{+d}, _, _}:
      fork.free(f, o, c, d, a, b, k)
    case Dr.Driven{None{}, _, _}:
      Unit{}

def driven.fork(+f: Dr.Fork, +o: Fl.Code, r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, a: T(Code.free(o)), h: Driven.ok(r), k: @+w: Dr.World -> @+h: Dr.Chooser -> Driven.ok(next(w, h))) -> Driven.ok(Dr.Driven.fork(f, o, r, next)):
  match r:
    case Dr.Driven{Some{+c}, +w, +h1}:
      fork.of(f, o, c, next(w, h1), a, h, k(w)(h1))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def plain.new(r: Dr.Placed, +cx: Dr.Ctx, +t: Dr.Tpl, -next: Fl.Code -> Dr.World -> Dr.Driven, k: @+c: Fl.Code -> @+w: Dr.World -> @+j: T(Code.free(c)) -> Driven.ok(next(c, w))) -> Driven.ok(Dr.Plain.new(r, cx, t, next)):
  match r:
    case Dr.Placed{+u, +w}:
      k(Dr.Plain.code(cx, u, t))(Dr.World.plain(w, Some{u}))({==})

def plain.jump(~limits: Cfg.Limits, w: Dr.World, +cx: Dr.Ctx, +t: Dr.Tpl, -next: Fl.Code -> Dr.World -> Dr.Driven, k: @+c: Fl.Code -> @+w: Dr.World -> @+j: T(Code.free(c)) -> Driven.ok(next(c, w))) -> Driven.ok(Dr.Plain.jump(~limits, w, cx, t, next)):
  match w:
    case Dr.World{+u, +ms, +td, +z, Some{+p}}:
      k(Dr.Plain.code(cx, p, t))(Dr.World{u, ms, td, z, Some{p}})({==})
    case Dr.World{+u, +ms, +td, +z, None{}}:
      plain.new(Dr.World.place(~limits, Dr.World{u, ms, td, z, None{}}, Dr.Tpl.plain(t)), cx, t, next, k)

def held.then(r: Dr.Held, -next: Maybe<&2, Dr.Bind> -> Dr.St -> Dr.World -> Dr.Driven, k: @+b: Maybe<&2, Dr.Bind> -> @+s: Dr.St -> @+w: Dr.World -> Driven.ok(next(b, s, w))) -> Driven.ok(Dr.Held.then(r, next)):
  match r:
    case Dr.Held{+b, +s, +w}:
      k(b)(s)(w)

def chosen.go(r: Dr.Chosen, +yes: Dr.St, +no: Dr.St, -next: Dr.St -> Dr.Chooser -> Dr.Driven, k: @+s: Dr.St -> @+h: Dr.Chooser -> Driven.ok(next(s, h))) -> Driven.ok(Dr.Chosen.go(r, yes, no, next)):
  match r:
    case Dr.Chosen{False{}, +h}:
      k(no)(h)
    case Dr.Chosen{True{}, +h}:
      k(yes)(h)

def shape.if(small: Bool, +n: Nat, -yes: Nat -> Dr.Driven, -no: Unit -> Dr.Driven, y: @+n: Nat -> Driven.ok(yes(n)), z: Driven.ok(no(Unit{}))) -> Driven.ok(Dr.Shape.if(small, n, yes, no)):
  match small:
    case False{}:
      z
    case True{}:
      y(n)

def shape.then(r: Maybe<&2, Nat>, -yes: Nat -> Dr.Driven, -no: Unit -> Dr.Driven, y: @+n: Nat -> Driven.ok(yes(n)), z: Driven.ok(no(Unit{}))) -> Driven.ok(Dr.Shape.then(r, yes, no)):
  match r:
    case None{}:
      z
    case Some{+n}:
      shape.if(Nat.is_lt(n, 16n), n, yes, no, y, z)

def run.go(~limits: Cfg.Limits, n: Nat, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +t: Dr.Tpl, r: Dr.Acted, +h: Dr.Chooser) -> Driven.ok(Dr.Drive.run(~limits, n, cx, t, r, h)):
  match n r:
    case 0n Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      coded.driven(Dr.End.code(~limits, e, ps, cx, w), h, end.code(~limits, e, ps, cx, c, w))
    case 1n+_ Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      coded.driven(Dr.End.code(~limits, e, ps, cx, w), h, end.code(~limits, e, ps, cx, c, w))
    case 0n Dr.Acted{Dr.Act.step{_}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.bind{_, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.hold{_, _, _, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.fork{_, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.guard{_, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.shape{_, _, _, _, _, _, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.ask{_, _, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.memo{_}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.fields{_}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.fail{}, _}:
      Unit{}
    case 1n+_ Dr.Acted{Dr.Act.fields{_}, _}:
      Unit{}
    case 1n+_ Dr.Acted{Dr.Act.fail{}, _}:
      Unit{}
    case 1n+(+p) Dr.Acted{Dr.Act.step{+s}, +w}:
      run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, s, w), h)
    case 1n+(+p) Dr.Acted{Dr.Act.bind{+o, +s}, +w}:
      driven.bind(o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, s, w), h))
    case 1n+(+p) Dr.Acted{Dr.Act.hold{+k, +as, +i, +nd, +s}, +w}:
      held.then(Dr.Placed.held(Dr.World.place(~limits, w, k), cx, k, as, i, nd, s), o => s2 => w2 => Dr.Driven.held(o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h)),
        +o => +s2 => +w2 => driven.held(o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h), run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, s2, w2), h)))
    case 1n+(+p) Dr.Acted{Dr.Act.guard{+u, +x, +s}, +w}:
      plain.jump(~limits, w, cx, t, d => w2 => Dr.Driven.guard(u, x, d, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h)),
        +d => +w2 => +j => driven.guard(u, x, d, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h), j, run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, s, w2), h)))
    case 1n+(+p) Dr.Acted{Dr.Act.ask{+z, +k, +yes, +no}, +w}:
      chosen.go(Dr.Chooser.ask(h, z, k), yes, no, s => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h2), +s => +h2 => run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, s, w), h2))
    case 1n+(+p) Dr.Acted{Dr.Act.memo{+s}, +w}:
      run.go(~limits, p, cx, c, t, Dr.World.recall(~limits, s, w), h)
    case 1n+(+p) Dr.Acted{Dr.Act.fork{+k, +s, +m}, +w}:
      driven.fork(k, Fl.Code.stuck{}, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2), {==},
        run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, s, w), h), +w2 => +h2 => run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, m, w2), h2))
    case 1n+(+p) Dr.Acted{Dr.Act.shape{+a, +k, +x, +y, +z, +s, +m, +g}, +w}:
      shape.then(Dr.Drive.guess(~limits, Cfg.limit(~Dr.Guess.limit(limits)), cx, Dr.St.act(~limits, cx, Dr.St.opened(s, y, z, k))),
        q => Dr.Plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2))),
        u => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, g, w), h),
        +q => plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2)),
          +o => +w1 => +j => driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2), j,
            run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), +w2 => +h2 => run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, m, w2), h2))),
        run.go(~limits, p, cx, c, t, Dr.World.next(~limits, cx, g, w), h))

def drive.of(~limits: Cfg.Limits, s: Maybe<&2, Dr.St>, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser) -> Driven.ok(Dr.Tpl.drive.of(~limits, s, cx, t, w, h)):
  match s:
    case Some{+s0}:
      +n = Dr.Drive.depth(Dr.World.left(w))
      +r = Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{}))
      %Equal.sym(Dr.Driven, Dr.Tpl.drive.of(~limits, Some{s0}, cx, t, w, h), Dr.Drive.run(~limits, n, cx, t, r, h), Fr.drive.of(~limits, s0, cx, t, w, h)) : Driven.ok(_)
      run.go(~limits, n, cx, c, t, r, h)
    case None{}:
      Unit{}

# The optimizer: all blocks
# -------------------------

def All.ok(r: Dr.Blocks) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, _, _}:
      T(Blocks.free(bs))
    case Dr.Blocks{None{}, _, _}:
      Unit

def Run() -> Type:
  List<&2, Fl.Block> -> Dr.World -> Dr.Chooser -> Dr.Blocks

def tpl.block(t: Dr.Tpl, -f: Nt.Fn, +c: Fl.Code, +bs: List<&2, Fl.Block>, a: T(Code.free(c)), b: T(Blocks.free(bs))) -> T(Blocks.free(Con{Dr.Tpl.block(t, f, c), bs})):
  match t:
    case Dr.Tpl{_, _, _, _}:
      two(Code.free(c), Blocks.free(bs), a, b)

def driven.block(r: Dr.Driven, +t: Dr.Tpl, +f: Nt.Fn, +bs: List<&2, Fl.Block>, -next: Run(), h: Driven.ok(r), b: T(Blocks.free(bs)), k: @+cs: List<&2, Fl.Block> -> @+w: Dr.World -> @+h: Dr.Chooser -> @+j: T(Blocks.free(cs)) -> All.ok(next(cs, w, h))) ->
  All.ok(Dr.Driven.block(r, c => Dr.Tpl.block(t, f, c), bs, next)):
  match r:
    case Dr.Driven{Some{+c}, +w, +h1}:
      k(Con{Dr.Tpl.block(t, f, c), bs})(w)(h1)(tpl.block(t, f, c, bs, h, b))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def tpl.run(~limits: Cfg.Limits, +t: Dr.Tpl, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +f: Nt.Fn, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, -next: Run(), b: T(Blocks.free(bs)), k: @+cs: List<&2, Fl.Block> -> @+w: Dr.World -> @+h: Dr.Chooser -> @+j: T(Blocks.free(cs)) -> All.ok(next(cs, w, h))) ->
  All.ok(Dr.Tpl.run(~limits, t, cx, f, bs, w, h, next)):
  driven.block(Dr.Tpl.drive(~limits, t, cx, w, h), t, f, bs, next, drive.of(~limits, Dr.Tpl.start(~limits, t, cx), cx, c, t, w, h), b, k)

def todos.run(~limits: Cfg.Limits, td: List<&2, Dr.Todo>, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +b: T(Blocks.free(bs))) -> All.ok(Dr.Todos.run(~limits, td, cx, bs, w, h)):
  match td:
    case Nil{}:
      b
    case Con{Dr.Todo{+u, +t}, +rest}:
      tpl.run(~limits, t, cx, c, Dr.Ctx.fn(cx, u), bs, w, h, bs2 => w2 => h2 => Dr.Todos.run(~limits, rest, cx, bs2, w2, h2), b, +cs => +w2 => +h2 => +j => todos.run(~limits, rest, cx, c, cs, w2, h2, j))

def rounds.if(more: Bool, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, -next: Run(), b: T(Blocks.free(bs)), k: @+j: T(Blocks.free(bs)) -> All.ok(next(bs, w, h))) -> All.ok(Dr.Rounds.if(more, bs, w, h, next)):
  match more b:
    case True{} +b:
      k(b)
    case False{} b:
      b

def rounds.run(~limits: Cfg.Limits, n: Nat, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +u: Nat, r: Dr.Blocks, a: All.ok(r)) -> All.ok(Dr.Rounds.run(~limits, n, cx, u, r)):
  match n r a:
    case 1n+(+p) Dr.Blocks{Some{+bs}, +w, +h} a:
      rounds.if(Nat.is_lt(u, Dr.World.count(w)), bs, w, h, bs2 => +w2 => h2 => Dr.Rounds.run(~limits, p, cx, Dr.World.count(w2), Dr.Todos.run(~limits, Dr.Todos.new(w2, u), cx, bs2, w2, h2)), a,
        +j => rounds.run(~limits, p, cx, c, Dr.World.count(w), Dr.Todos.run(~limits, Dr.Todos.new(w, u), cx, bs, w, h), todos.run(~limits, Dr.Todos.new(w, u), cx, c, bs, w, h, j)))
    case 1n+_ Dr.Blocks{None{}, _, _} _:
      Unit{}
    case 0n Dr.Blocks{_, _, _} _:
      Unit{}

# the first block
def guards.free(ts: List<&2, Nt.Num>, +i: Nat, +no: Fl.Code, +c: Fl.Code, +a: T(Code.free(no)), +b: T(Code.free(c))) -> T(Code.free(Dr.Guards.code(ts, i, no, c))):
  match ts:
    case Nil{}:
      b
    case Con{_, +rest}:
      two(Code.free(Dr.Guards.code(rest, 1n+i, no, c)), Code.free(no), guards.free(rest, 1n+i, no, c, a, b), a)

def kinds.free(ks: Dr.Kinds(), +i: Nat, +no: Fl.Code, +c: Fl.Code, +a: T(Code.free(no)), +b: T(Code.free(c))) -> T(Code.free(Dr.Kinds.code(ks, i, no, c))):
  match ks:
    case Nil{}:
      b
    case Con{Some{_}, +rest}:
      two(Code.free(Dr.Kinds.code(rest, 1n+i, no, c)), Code.free(no), kinds.free(rest, 1n+i, no, c, a, b), a)
    case Con{None{}, +rest}:
      kinds.free(rest, 1n+i, no, c, a, b)

def does.free(d: Fc.Does, +n: Nat) -> T(Code.free(Dr.Does.code(d, n))):
  match d:
    case Fc.Does.prim{_}:
      {==}
    case Fc.Does.rel{_, _, _}:
      {==}
    case Fc.Does.cmp{}:
      {==}
    case Fc.Does.zero{}:
      {==}
    case Fc.Does.max{}:
      {==}
    case Fc.Does.min{}:
      {==}
    case Fc.Does.divmod{}:
      {==}

def last.true(+a: Bool, h: T(a)) -> T(Bool.and(a, True{})):
  two(a, True{}, h, {==})

def arith.free(r: Dr.Placed, +ts: List<&2, Nt.Num>, +d: Fc.Does, +cx: Dr.Ctx, +n: Nat, -h: Dr.Chooser) -> All.ok(Dr.Arith.worker(r, ts, d, cx, n, h)):
  match r:
    case Dr.Placed{+u, _}:
      +no = {Fl.Code.jump{Dr.Ctx.fn(cx, u), Dr.Levels.of(n, 0n)} : Fl.Code}
      last.true(Code.free(Dr.Guards.code(ts, 0n, no, Dr.Does.code(d, n))), guards.free(ts, 0n, no, Dr.Does.code(d, n), {==}, does.free(d, n)))

def tpl.first(~limits: Cfg.Limits, +t: Dr.Tpl, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +w: Dr.World, +h: Dr.Chooser) -> All.ok(Dr.Tpl.first(~limits, t, cx, w, h)):
  tpl.run(~limits, t, cx, c, Dr.Ctx.fn(cx, 0n), Nil{}, w, h, bs => w2 => h2 => Dr.Blocks{Some{bs}, w2, h2}, {==}, +cs => +w2 => +h2 => +j => j)

def worker.free(~limits: Cfg.Limits, i: Fc.Info, +t: Dr.Tpl, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +w: Dr.World, +h: Dr.Chooser) -> All.ok(Dr.Worker.run(~limits, i, t, cx, w, h)):
  match i:
    case Fc.Info{_, _, _, Some{Fc.Arith{+ts, +d}}, _}:
      arith.free(Dr.World.place(~limits, w, t), ts, d, cx, Dr.Tpl.count(t), h)
    case Fc.Info{_, _, _, Some{Fc.Arith.word{_}}, _}:
      tpl.first(~limits, t, cx, c, w, h)
    case Fc.Info{_, _, _, Some{Fc.Arith.nat{}}, _}:
      tpl.first(~limits, t, cx, c, w, h)
    case Fc.Info{_, _, _, Some{Fc.Arith.form{_}}, _}:
      tpl.first(~limits, t, cx, c, w, h)
    case Fc.Info{_, _, _, None{}, _}:
      tpl.first(~limits, t, cx, c, w, h)

def loop.block(r: Dr.Placed, +u: Nat, +ks: Dr.Kinds(), +cx: Dr.Ctx, +n: Nat, -h: Dr.Chooser) -> All.ok(Dr.Loop.block(r, u, ks, cx, n, h)):
  match r:
    case Dr.Placed{+v, _}:
      +no = {Fl.Code.jump{Dr.Ctx.fn(cx, v), Dr.Levels.of(n, 0n)} : Fl.Code}
      +go = {Fl.Code.jump{Dr.Ctx.fn(cx, u), Dr.Levels.of(n, 0n)} : Fl.Code}
      last.true(Code.free(Dr.Kinds.code(ks, 0n, no, go)), kinds.free(ks, 0n, no, go, {==}, {==}))

def loop.placed(~limits: Cfg.Limits, r: Dr.Placed, +t: Dr.Tpl, +ks: Dr.Kinds(), +cx: Dr.Ctx, +n: Nat, -h: Dr.Chooser) -> All.ok(Dr.Loop.placed(~limits, r, t, ks, cx, n, h)):
  match r:
    case Dr.Placed{+u, +w}:
      loop.block(Dr.World.place(~limits, w, t), u, ks, cx, n, h)

def with.home(cx: Dr.Ctx, +l: Dr.Loop, h: Clear(Ctx.home(cx))) -> Clear(Ctx.home(Dr.Ctx.with(cx, l))):
  match cx:
    case Dr.Ctx{_, _, Dr.Infos{_, _}}:
      h

def loop.none(~limits: Cfg.Limits, +d: Cd.Def, +i: Fc.Info, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +or: Dr.Oracle, +z: Nat) ->
  All.ok(Dr.Rounds.run(~limits, Dr.Drive.depth(z), cx, 1n, Dr.Worker.run(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}))):
  +t = Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d))
  +h = {Dr.Chooser{or, Nil{}} : Dr.Chooser}
  rounds.run(~limits, Dr.Drive.depth(z), cx, c, 1n, Dr.Worker.run(~limits, i, t, cx, Dr.Def.world(1n, z), h), worker.free(~limits, i, t, cx, c, Dr.Def.world(1n, z), h))

def loop.calls(~limits: Cfg.Limits, fits: Bool, ks: Maybe<&2, Dr.Kinds()>, +d: Cd.Def, +i: Fc.Info, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +or: Dr.Oracle, +z: Nat) -> All.ok(Dr.Loop.calls(~limits, fits, ks, d, i, cx, or, z)):
  match fits ks:
    case True{} Some{+js}:
      +cy = Dr.Ctx.with(cx, Dr.Loop.at{js})
      +k = Cd.Def.name(d)
      +ds = Dr.Info.ds(i)
      +h = {Dr.Chooser{or, Nil{}} : Dr.Chooser}
      rounds.run(~limits, Dr.Drive.depth(z), cy, with.home(cx, Dr.Loop.at{js}, c), 1n, Dr.Loop.first(~limits, k, ds, js, cy, Dr.Def.world(1n, z), h),
        loop.placed(~limits, Dr.World.place(~limits, Dr.Def.world(1n, z), Dr.Loop.tpl(k, ds, js)), Dr.Loop.plain(k, ds), js, cy, List.length(&2, Bool, ds), h))
    case True{} None{}:
      loop.none(~limits, d, i, cx, c, or, z)
    case False{} _:
      loop.none(~limits, d, i, cx, c, or, z)

def vals.run(~limits: Cfg.Limits, ds: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +cx: Dr.Ctx, +c: Clear(Ctx.home(cx)), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +b: T(Blocks.free(bs))) -> All.ok(Dr.Vals.run(~limits, ds, i, k, all, cx, bs, w, h)):
  match ds:
    case Con{+d, Con{+e, +rest}}:
      tpl.run(~limits, Dr.Def.part(k, d, i, all), cx, c, Dr.Ctx.fn(cx, i), bs, w, h, bs2 => w2 => h2 => Dr.Vals.run(~limits, Con{e, rest}, 1n+i, k, all, cx, bs2, w2, h2), b, +cs => +w2 => +h2 => +j => vals.run(~limits, Con{e, rest}, 1n+i, k, all, cx, c, cs, w2, h2, j))
    case Con{_, Nil{}}:
      b
    case Nil{}:
      Unit{}

# A list of blocks, and a role of it
# ----------------------------------

def rev.free(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: T(Blocks.free(bs)), +g: T(Blocks.free(r))) -> T(Blocks.free(Fa.Blocks.rev(bs, r))):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      rev.free(rest, Con{Fl.Block{f, w, n, c}, r}, K.and.r(Code.free(c), Blocks.free(rest), h), two(Code.free(c), Blocks.free(r), K.and.l(Code.free(c), Blocks.free(rest), h), g))

def app.free(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +h: T(Blocks.free(as)), +g: T(Blocks.free(bs))) -> T(Blocks.free(List.append(&2, Fl.Block, as, bs))):
  match as:
    case Nil{}:
      g
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      two(Code.free(c), Blocks.free(List.append(&2, Fl.Block, rest, bs)), K.and.l(Code.free(c), Blocks.free(rest), h), app.free(rest, bs, K.and.r(Code.free(c), Blocks.free(rest), h), g))

def opt.if(fit: Bool, +bs: List<&2, Fl.Block>, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, h: T(Blocks.free(bs)), g: T(Blocks.free(flat(Unit{})))) -> T(Blocks.free(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)))):
  match fit:
    case True{}:
      rev.free(bs, Nil{}, h, {==})
    case False{}:
      g

def opt.free(r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, h: All.ok(r), g: T(Blocks.free(flat(Unit{})))) -> T(Blocks.free(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)))):
  match r:
    case Dr.Blocks{Some{+bs}, _, Dr.Chooser{_, +lg}}:
      opt.if(Dr.Blocks.fit(bs), bs, lg, flat, h, g)
    case Dr.Blocks{None{}, _, Dr.Chooser{_, _}}:
      g

# The plain code
# --------------

def Flat.ok(r: Fa.Flat) -> Data:
  match r:
    case Fa.Flat{c, bs, _}:
      K.P2(T(Code.free(c)), T(Blocks.free(bs)))

def Next() -> Type:
  List<&2, Fl.Block> -> Nat -> Fa.Flat

def Place.home(p: Fa.Place) -> Nt.Home:
  match p:
    case Fa.Place{o, _}:
      o

def place.free(p: Fa.Place, +u: Nat, h: Clear(Place.home(p))) -> T(Fn.free(Fa.Place.fn(p, u))):
  match p h:
    case Fa.Place{+o, _} +h:
      home.free(o, u, h)

def code.with(+c: Fl.Code, -f: Fl.Code -> Fl.Code, g: @+x: Fl.Code -> @+j: T(Code.free(x)) -> T(Code.free(f(x))), +h: T(Code.free(c))) -> T(Code.free(Fa.Code.with(c, f))):
  match c:
    case Fl.Code.op{+x0, +x1}:
      g(Fl.Code.op{x0, x1})(h)
    case Fl.Code.push{+x0, +x1, +x2}:
      g(Fl.Code.push{x0, x1, x2})(h)
    case Fl.Code.open{+x0, +x1}:
      g(Fl.Code.open{x0, x1})(h)
    case Fl.Code.split{+x0, +x1, +x2}:
      g(Fl.Code.split{x0, x1, x2})(h)
    case Fl.Code.unpair{+x0, +x1}:
      g(Fl.Code.unpair{x0, x1})(h)
    case Fl.Code.pair{+x0, +x1, +x2}:
      g(Fl.Code.pair{x0, x1, x2})(h)
    case Fl.Code.data{+x0, +x1}:
      g(Fl.Code.data{x0, x1})(h)
    case Fl.Code.rfl{+x0, +x1}:
      g(Fl.Code.rfl{x0, x1})(h)
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      g(Fl.Code.mat{x0, x1, x2, x3})(h)
    case Fl.Code.norm{+x0, +x1}:
      g(Fl.Code.norm{x0, x1})(h)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      g(Fl.Code.arm{x0, x1, x2, x3, x4, x5})(h)
    case Fl.Code.more{+x0, +x1, +x2}:
      g(Fl.Code.more{x0, x1, x2})(h)
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      g(Fl.Code.num{x0, x1, x2, x3})(h)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      g(Fl.Code.test{x0, x1, x2, x3, x4})(h)
    case Fl.Code.len{+x0, +x1, +x2}:
      g(Fl.Code.len{x0, x1, x2})(h)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      g(Fl.Code.at{x0, x1, x2, x3, x4})(h)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      g(Fl.Code.put{x0, x1, x2, x3, x4, x5})(h)
    case Fl.Code.ret{+x0}:
      g(Fl.Code.ret{x0})(h)
    case Fl.Code.eval{+x0}:
      g(Fl.Code.eval{x0})(h)
    case Fl.Code.app{+x0, +x1, +x2}:
      g(Fl.Code.app{x0, x1, x2})(h)
    case Fl.Code.apply{+x0, +x1, +x2}:
      g(Fl.Code.apply{x0, x1, x2})(h)
    case Fl.Code.jump{+x0, +x1}:
      g(Fl.Code.jump{x0, x1})(h)
    case Fl.Code.min{+x0, +x1}:
      g(Fl.Code.min{x0, x1})(h)
    case Fl.Code.stuck{}:
      {==}

def code.or(+c: Fl.Code, +d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, g: @+x: Fl.Code -> @+y: Fl.Code -> @+i: T(Code.free(x)) -> @+j: T(Code.free(y)) -> T(Code.free(f(x, y))), +h: T(Code.free(c)), +k: T(Code.free(d))) -> T(Code.free(Fa.Code.or(c, d, f))):
  match c d:
    case Fl.Code.op{+x0, +x1} +d:
      g(Fl.Code.op{x0, x1})(d)(h)(k)
    case Fl.Code.push{+x0, +x1, +x2} +d:
      g(Fl.Code.push{x0, x1, x2})(d)(h)(k)
    case Fl.Code.open{+x0, +x1} +d:
      g(Fl.Code.open{x0, x1})(d)(h)(k)
    case Fl.Code.split{+x0, +x1, +x2} +d:
      g(Fl.Code.split{x0, x1, x2})(d)(h)(k)
    case Fl.Code.unpair{+x0, +x1} +d:
      g(Fl.Code.unpair{x0, x1})(d)(h)(k)
    case Fl.Code.pair{+x0, +x1, +x2} +d:
      g(Fl.Code.pair{x0, x1, x2})(d)(h)(k)
    case Fl.Code.data{+x0, +x1} +d:
      g(Fl.Code.data{x0, x1})(d)(h)(k)
    case Fl.Code.rfl{+x0, +x1} +d:
      g(Fl.Code.rfl{x0, x1})(d)(h)(k)
    case Fl.Code.mat{+x0, +x1, +x2, +x3} +d:
      g(Fl.Code.mat{x0, x1, x2, x3})(d)(h)(k)
    case Fl.Code.norm{+x0, +x1} +d:
      g(Fl.Code.norm{x0, x1})(d)(h)(k)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5} +d:
      g(Fl.Code.arm{x0, x1, x2, x3, x4, x5})(d)(h)(k)
    case Fl.Code.more{+x0, +x1, +x2} +d:
      g(Fl.Code.more{x0, x1, x2})(d)(h)(k)
    case Fl.Code.num{+x0, +x1, +x2, +x3} +d:
      g(Fl.Code.num{x0, x1, x2, x3})(d)(h)(k)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4} +d:
      g(Fl.Code.test{x0, x1, x2, x3, x4})(d)(h)(k)
    case Fl.Code.len{+x0, +x1, +x2} +d:
      g(Fl.Code.len{x0, x1, x2})(d)(h)(k)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4} +d:
      g(Fl.Code.at{x0, x1, x2, x3, x4})(d)(h)(k)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5} +d:
      g(Fl.Code.put{x0, x1, x2, x3, x4, x5})(d)(h)(k)
    case Fl.Code.ret{+x0} +d:
      g(Fl.Code.ret{x0})(d)(h)(k)
    case Fl.Code.eval{+x0} +d:
      g(Fl.Code.eval{x0})(d)(h)(k)
    case Fl.Code.app{+x0, +x1, +x2} +d:
      g(Fl.Code.app{x0, x1, x2})(d)(h)(k)
    case Fl.Code.apply{+x0, +x1, +x2} +d:
      g(Fl.Code.apply{x0, x1, x2})(d)(h)(k)
    case Fl.Code.jump{+x0, +x1} +d:
      g(Fl.Code.jump{x0, x1})(d)(h)(k)
    case Fl.Code.min{+x0, +x1} +d:
      g(Fl.Code.min{x0, x1})(d)(h)(k)
    case Fl.Code.stuck{} Fl.Code.op{+y0, +y1}:
      g(Fl.Code.stuck{})(Fl.Code.op{y0, y1})(h)(k)
    case Fl.Code.stuck{} Fl.Code.push{+y0, +y1, +y2}:
      g(Fl.Code.stuck{})(Fl.Code.push{y0, y1, y2})(h)(k)
    case Fl.Code.stuck{} Fl.Code.open{+y0, +y1}:
      g(Fl.Code.stuck{})(Fl.Code.open{y0, y1})(h)(k)
    case Fl.Code.stuck{} Fl.Code.split{+y0, +y1, +y2}:
      g(Fl.Code.stuck{})(Fl.Code.split{y0, y1, y2})(h)(k)
    case Fl.Code.stuck{} Fl.Code.unpair{+y0, +y1}:
      g(Fl.Code.stuck{})(Fl.Code.unpair{y0, y1})(h)(k)
    case Fl.Code.stuck{} Fl.Code.pair{+y0, +y1, +y2}:
      g(Fl.Code.stuck{})(Fl.Code.pair{y0, y1, y2})(h)(k)
    case Fl.Code.stuck{} Fl.Code.data{+y0, +y1}:
      g(Fl.Code.stuck{})(Fl.Code.data{y0, y1})(h)(k)
    case Fl.Code.stuck{} Fl.Code.rfl{+y0, +y1}:
      g(Fl.Code.stuck{})(Fl.Code.rfl{y0, y1})(h)(k)
    case Fl.Code.stuck{} Fl.Code.mat{+y0, +y1, +y2, +y3}:
      g(Fl.Code.stuck{})(Fl.Code.mat{y0, y1, y2, y3})(h)(k)
    case Fl.Code.stuck{} Fl.Code.norm{+y0, +y1}:
      g(Fl.Code.stuck{})(Fl.Code.norm{y0, y1})(h)(k)
    case Fl.Code.stuck{} Fl.Code.arm{+y0, +y1, +y2, +y3, +y4, +y5}:
      g(Fl.Code.stuck{})(Fl.Code.arm{y0, y1, y2, y3, y4, y5})(h)(k)
    case Fl.Code.stuck{} Fl.Code.more{+y0, +y1, +y2}:
      g(Fl.Code.stuck{})(Fl.Code.more{y0, y1, y2})(h)(k)
    case Fl.Code.stuck{} Fl.Code.num{+y0, +y1, +y2, +y3}:
      g(Fl.Code.stuck{})(Fl.Code.num{y0, y1, y2, y3})(h)(k)
    case Fl.Code.stuck{} Fl.Code.test{+y0, +y1, +y2, +y3, +y4}:
      g(Fl.Code.stuck{})(Fl.Code.test{y0, y1, y2, y3, y4})(h)(k)
    case Fl.Code.stuck{} Fl.Code.len{+y0, +y1, +y2}:
      g(Fl.Code.stuck{})(Fl.Code.len{y0, y1, y2})(h)(k)
    case Fl.Code.stuck{} Fl.Code.at{+y0, +y1, +y2, +y3, +y4}:
      g(Fl.Code.stuck{})(Fl.Code.at{y0, y1, y2, y3, y4})(h)(k)
    case Fl.Code.stuck{} Fl.Code.put{+y0, +y1, +y2, +y3, +y4, +y5}:
      g(Fl.Code.stuck{})(Fl.Code.put{y0, y1, y2, y3, y4, y5})(h)(k)
    case Fl.Code.stuck{} Fl.Code.ret{+y0}:
      g(Fl.Code.stuck{})(Fl.Code.ret{y0})(h)(k)
    case Fl.Code.stuck{} Fl.Code.eval{+y0}:
      g(Fl.Code.stuck{})(Fl.Code.eval{y0})(h)(k)
    case Fl.Code.stuck{} Fl.Code.app{+y0, +y1, +y2}:
      g(Fl.Code.stuck{})(Fl.Code.app{y0, y1, y2})(h)(k)
    case Fl.Code.stuck{} Fl.Code.apply{+y0, +y1, +y2}:
      g(Fl.Code.stuck{})(Fl.Code.apply{y0, y1, y2})(h)(k)
    case Fl.Code.stuck{} Fl.Code.jump{+y0, +y1}:
      g(Fl.Code.stuck{})(Fl.Code.jump{y0, y1})(h)(k)
    case Fl.Code.stuck{} Fl.Code.min{+y0, +y1}:
      g(Fl.Code.stuck{})(Fl.Code.min{y0, y1})(h)(k)
    case Fl.Code.stuck{} Fl.Code.stuck{}:
      {==}

def flat.with(r: Fa.Flat, -f: Fl.Code -> Fl.Code, g: @+x: Fl.Code -> @+j: T(Code.free(x)) -> T(Code.free(f(x))), h: Flat.ok(r)) -> Flat.ok(Fa.Flat.with(r, f)):
  match r h:
    case Fa.Flat{+c, _, _} Tuple{+a, b}:
      (code.with(c, f, g, a), b)

def flat.or.of(r: Fa.Flat, +c: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, g: @+x: Fl.Code -> @+y: Fl.Code -> @+i: T(Code.free(x)) -> @+j: T(Code.free(y)) -> T(Code.free(f(x, y))), +h: T(Code.free(c)), k: Flat.ok(r)) -> Flat.ok(Fa.Flat.or.of(r, c, f)):
  match r k:
    case Fa.Flat{+d, _, _} Tuple{+a, b}:
      (code.or(c, d, f, g, h, a), b)

def flat.or(r: Fa.Flat, next: Next(), -f: Fl.Code -> Fl.Code -> Fl.Code, g: @+x: Fl.Code -> @+y: Fl.Code -> @+i: T(Code.free(x)) -> @+j: T(Code.free(y)) -> T(Code.free(f(x, y))), h: Flat.ok(r), k: @+bs: List<&2, Fl.Block> -> @+u: Nat -> @+j: T(Blocks.free(bs)) -> Flat.ok(next(bs, u))) ->
  Flat.ok(Fa.Flat.or(r, next, f)):
  match r h:
    case Fa.Flat{+c, +bs, +u} Tuple{+a, +b}:
      flat.or.of(next(bs, u), c, f, g, a, k(bs)(u)(b))

def flat.block(r: Fa.Flat, +o: Fa.Place, +w: Fl.Way, +n: Nat, -next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, h: Flat.ok(r), k: @+u: Nat -> @+bs: List<&2, Fl.Block> -> @+v: Nat -> @+j: T(Blocks.free(bs)) -> Flat.ok(next(Fa.Place.fn(o, u), bs, v))) -> Flat.ok(Fa.Flat.block(r, o, w, n, next)):
  match r h:
    case Fa.Flat{+c, +bs, +u} Tuple{a, b}:
      k(u)(Con{Fl.Block{Fa.Place.fn(o, u), w, n, c}, bs})(1n+u)(two(Code.free(c), Blocks.free(bs), a, b))

def flat.push(r: Fa.Caps, +o: Fa.Place, +cl: Clear(Place.home(o)), body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: Next(), hb: @+env: List<&2, Fl.Atom> -> @+n: Nat -> Flat.ok(body(env, n)), hr: @+bs: List<&2, Fl.Block> -> @+u: Nat -> @+j: T(Blocks.free(bs)) -> Flat.ok(rest(bs, u))) ->
  Flat.ok(Fa.Flat.push(r, o, body, rest)):
  match r:
    case Fa.Caps{+as, +env}:
      +n = Nat.add(1n, List.length(&2, Fl.Atom, as))
      flat.block(body(env, n), o, Fl.Way.frame{}, n, f => bs => u => Fa.Flat.with(rest(bs, u), c => Fl.Code.push{f, as, c}), hb(env)(n),
        +u => +bs => +v => +j => flat.with(rest(bs, v), c => Fl.Code.push{Fa.Place.fn(o, u), as, c}, +x => +i => two(Fn.free(Fa.Place.fn(o, u)), Code.free(x), place.free(o, u, cl), i), hr(bs)(v)(j)))

def flat.hold(as: List<&2, Fl.Atom>, +w: Fl.Val, +o: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Fa.Flat, hr: @+a: Fl.Atom -> @+n: Nat -> Flat.ok(rest(a, n))) -> Flat.ok(Fa.Flat.hold(as, w, o, n, rest)):
  match as:
    case Nil{}:
      hr(Fl.Atom.imm{w})(n)
    case Con{_, _}:
      flat.with(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c}, +x => +i => i, hr(Fl.Atom.loc{n})(1n+n))

def flat.clo(r: Fa.Caps, +o: Fa.Place, +d: Bool, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, hb: @+env: List<&2, Fl.Atom> -> @+n: Nat -> Flat.ok(body(env, n)),
  hr: @+bs: List<&2, Fl.Block> -> @+u: Nat -> @+j: T(Blocks.free(bs)) -> @+a: Fl.Atom -> @+n: Nat -> Flat.ok(rest(bs, u, a, n))) -> Flat.ok(Fa.Flat.clo(r, o, d, n, body, rest)):
  match r:
    case Fa.Caps{+as, +env}:
      +m = Nat.add(1n, List.length(&2, Fl.Atom, as))
      flat.block(body(env, m), o, Fl.Way.fun{d}, m, +f => bs => u => Fa.Flat.hold(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u)), hb(env)(m),
        +u => +bs => +v => +j => flat.hold(as, Fl.Val.fun{Fa.Place.fn(o, u), Fl.Val.nil{}}, Fl.Op.fun{Fa.Place.fn(o, u), as}, n, rest(bs, v), hr(bs)(v)(j)))

def flat.exp(r: Fa.Caps, +o: Fa.Place, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, hb: @+env: List<&2, Fl.Atom> -> @+n: Nat -> Flat.ok(body(env, n)),
  hr: @+bs: List<&2, Fl.Block> -> @+u: Nat -> @+j: T(Blocks.free(bs)) -> @+a: Fl.Atom -> @+n: Nat -> Flat.ok(rest(bs, u, a, n))) -> Flat.ok(Fa.Flat.exp(r, o, n, body, rest)):
  match r:
    case Fa.Caps{+as, +env}:
      +m = List.length(&2, Fl.Atom, as)
      flat.block(body(env, m), o, Fl.Way.exp{}, m, +f => bs => u => Fa.Flat.hold(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u)), hb(env)(m),
        +u => +bs => +v => +j => flat.hold(as, Fl.Val.exp{Fa.Place.fn(o, u), Fl.Val.nil{}}, Fl.Op.exp{Fa.Place.fn(o, u), as}, n, rest(bs, v), hr(bs)(v)(j)))

def flat.open(s: Fa.Sym, +n: Nat, body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat, hb: @+x: Fa.Sym -> @+y: Fa.Sym -> @+n: Nat -> Flat.ok(body(x, y, n))) -> Flat.ok(Fa.Flat.open(s, n, body)):
  match s:
    case Fa.Sym.list{_, +a, +b}:
      hb(a)(b)(n)
    case Fa.Sym.atom{+a}:
      flat.with(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, +x => +i => i, hb(Fa.Sym.atom{Fl.Atom.loc{n}})(Fa.Sym.atom{Fl.Atom.loc{1n+n}})(2n+n))

def flat.apart(a: Fl.Atom, -bs: List<&2, Fl.Block>, -u: Nat, -r: Unit -> Fa.Flat, b: T(Blocks.free(bs)), h: Flat.ok(r(Unit{}))) -> Flat.ok(Fa.Flat.apart(a, bs, u, r)):
  match a:
    case Fl.Atom.loc{_}:
      h
    case Fl.Atom.imm{_}:
      ({==}, b)

def flat.if(ok: Bool, -r: Unit -> Fa.Flat, -s: Unit -> Fa.Flat, h: Flat.ok(r(Unit{})), g: Flat.ok(s(Unit{}))) -> Flat.ok(Fa.Flat.if(ok, r, s)):
  match ok:
    case True{}:
      h
    case False{}:
      g

def flat.test(a: Fl.Atom, ok: Fl.Val -> Bool, -bs: List<&2, Fl.Block>, -u: Nat, r: Unit -> Fa.Flat, -f: Fl.Code -> Fl.Code, b: T(Blocks.free(bs)), g: @+x: Fl.Code -> @+j: T(Code.free(x)) -> T(Code.free(f(x))), h: Flat.ok(r(Unit{}))) -> Flat.ok(Fa.Flat.test(a, ok, bs, u, r, f)):
  match a:
    case Fl.Atom.loc{_}:
      flat.with(r(Unit{}), f, g, h)
    case Fl.Atom.imm{v}:
      flat.if(ok(v), r, z => Fa.Flat.stuck(bs, u), h, ({==}, b))

def flat.mat(a: Fl.Atom, +k: List<&2, Word(8n)>, -bs: List<&2, Fl.Block>, -u: Nat, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat, b: T(Blocks.free(bs)), hh: Flat.ok(h(Unit{})), hm: Flat.ok(m(Unit{})), hb: Flat.ok(both(Unit{}))) -> Flat.ok(Fa.Flat.mat(a, k, bs, u, h, m, both)):
  match a:
    case Fl.Atom.loc{_}:
      hb
    case Fl.Atom.imm{Fl.Val.lab{+j}}:
      flat.if(Sd.Name.is_eq(j, k), h, m, hh, hm)
    case Fl.Atom.imm{Fl.Val.opq{}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      ({==}, b)
    case Fl.Atom.imm{Fl.Val.nil{}}:
      ({==}, b)

def flat.more(s: Fa.Sym, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat, hh: Flat.ok(h(Unit{})), hm: Flat.ok(m(Unit{})), hb: Flat.ok(both(Unit{}))) -> Flat.ok(Fa.Flat.more(s, h, m, both)):
  match s:
    case Fa.Sym.list{_, _, _}:
      hh
    case Fa.Sym.atom{Fl.Atom.loc{_}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{_}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{_, _, _}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{_, _}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{_, _}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{_}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{_}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{_, _}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{_}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{_, _}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{_, _}}}:
      hb
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}:
      hm

def split.free(b: Bool, -q: Bool, -a: Fl.Atom, -d: Fl.Code, h: T(Code.free(d))) -> T(Code.free(Fa.Split.code.if(b, q, a, d))):
  match b:
    case True{}:
      h
    case False{}:
      h

def list.free(as: List<&2, Fl.Atom>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, h: @+a: Fl.Atom -> @+n: Nat -> T(Code.free(go(a, n)))) -> T(Code.free(Fa.Atoms.list(as, n, go))):
  match as:
    case Nil{}:
      h(Fl.Atom.imm{Fl.Val.nil{}})(n)
    case Con{+a, +rest}:
      list.free(rest, n, p => +m => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{m}, 1n+m)}, +p => +m => h(Fl.Atom.loc{m})(1n+m))

def call.free(xs: Maybe<&2, List<&2, Fl.Atom>>, +k: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat) -> T(Code.free(Fa.Call.code(xs, k, as, n))):
  match xs:
    case Some{_}:
      {==}
    case None{}:
      list.free(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, +p => +m => {==})

def Go(-go: Fl.Atom -> Nat -> Fl.Code) -> Type:
  @+a: Fl.Atom -> @+n: Nat -> T(Code.free(go(a, n)))

def lit.or(x: Maybe<&2, Fl.Val>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code, h: Go(go), k: Go(go) -> T(Code.free(rest(go)))) -> T(Code.free(Fa.Lit.or(x, n, go, rest))):
  match x:
    case Some{+v}:
      h(Fl.Atom.imm{v}, n)
    case None{}:
      k(h)

def lit.free(+v: Cd.Val, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, h: Go(go)) -> T(Code.free(Fa.Lit.code(v, n, go))):
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      lit.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), n, go, go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)})), h,
        g => lit.free(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), +x => +n2 => lit.free(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, +y => +n3 => g(Fl.Atom.loc{n3}, 1n+n3))))
    case Cd.Val.lab{+k}:
      h(Fl.Atom.imm{Fl.Val.lab{k}}, n)
    case Cd.Val.rfl{}:
      h(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.opq{}:
      h(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.fun{_, _, _}:
      h(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.exp{_, _}:
      h(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.pap{_, _, _}:
      h(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.nil{}:
      h(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.con{_, _}:
      h(Fl.Atom.imm{Fl.Val.rfl{}}, n)

def code.flat(c: Cd.Code, +o: Fa.Place, +cl: Clear(Place.home(o)), +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +b: T(Blocks.free(bs))) -> Flat.ok(Fa.Code.flat(c, o, env, n, bs, u)):
  match c:
    case Cd.Code.ret{_}:
      ({==}, b)
    case Cd.Code.lit{+v}:
      (lit.free(v, n, a => m => Fl.Code.ret{a}, +a => +m => {==}), b)
    case Cd.Code.eval{_}:
      ({==}, b)
    case Cd.Code.app{_, _, _}:
      ({==}, b)
    case Cd.Code.apply{_, _, _}:
      ({==}, b)
    case Cd.Code.call{+k, +as}:
      +xs = Fa.Atoms.flat(env, as)
      (call.free(Fa.Atoms.fit(Fa.Place.args(o, k), xs), k, xs, n), b)
    case Cd.Code.jump{_}:
      ({==}, b)
    case Cd.Code.push{+f, +as, +c2}:
      flat.push(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), o, cl, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(c2, o, env, n, bs2, u2),
        +as2 => +n2 => code.flat(f, o, cl, Fa.Env.of(as2), n2, bs, u, b), +bs2 => +u2 => +j => code.flat(c2, o, cl, env, n, bs2, u2, j))
    case Cd.Code.tup{+q, +x, +y, +c2}:
      flat.with(Fa.Code.flat(c2, o, Fa.Env.level(env, n), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(env, x), Fa.Atom.flat(env, y)}, d}, +z => +i => i, code.flat(c2, o, cl, Fa.Env.level(env, n), 1n+n, bs, u, b))
    case Cd.Code.con{+x, +y, +c2}:
      +p = Fa.Env.sym(env, x)
      +q = Fa.Env.sym(env, y)
      flat.with(Fa.Code.flat(c2, o, Fa.Env.push(env, Fa.Sym.list{n, p, q}), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{Fa.Sym.at(p), Fa.Sym.at(q)}, d}, +z => +i => i, code.flat(c2, o, cl, Fa.Env.push(env, Fa.Sym.list{n, p, q}), 1n+n, bs, u, b))
    case Cd.Code.clo{+d, +f, +as, +c2}:
      flat.clo(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), o, d, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => a => n2 => Fa.Code.flat(c2, o, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2),
        +as2 => +n2 => code.flat(f, o, cl, Fa.Env.of(as2), n2, bs, u, b), +bs2 => +u2 => +j => +a => +n2 => code.flat(c2, o, cl, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, j))
    case Cd.Code.exp{+f, +as, +c2}:
      flat.exp(Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{}), o, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => a => n2 => Fa.Code.flat(c2, o, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2),
        +as2 => +n2 => code.flat(f, o, cl, Fa.Env.of(as2), n2, bs, u, b), +bs2 => +u2 => +j => +a => +n2 => code.flat(c2, o, cl, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, j))
    case Cd.Code.pap{+k, +d, +a, +c2}:
      flat.with(Fa.Code.flat(c2, o, Fa.Env.level(env, n), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, d), [Fa.Atom.flat(env, a)]}, c3}, +z => +i => i, code.flat(c2, o, cl, Fa.Env.level(env, n), 1n+n, bs, u, b))
    case Cd.Code.more{+a, +h, +m}:
      +s = Fa.Env.sym(env, a)
      flat.more(s, z => Fa.Code.flat(h, o, env, n, bs, u), z => Fa.Code.flat(m, o, env, n, bs, u), z => Fa.Flat.or(Fa.Code.flat(h, o, env, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm}),
        code.flat(h, o, cl, env, n, bs, u, b), code.flat(m, o, cl, env, n, bs, u, b), flat.or(Fa.Code.flat(h, o, env, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm}, +x => +y => +i => +j => two(Code.free(x), Code.free(y), i, j), code.flat(h, o, cl, env, n, bs, u, b), +bs2 => +u2 => +j => code.flat(m, o, cl, env, n, bs2, u2, j)))
    case Cd.Code.open{+a, +c2}:
      flat.open(Fa.Env.sym(env, a), n, x => y => n2 => Fa.Code.flat(c2, o, Fa.Env.push(Fa.Env.push(env, x), y), n2, bs, u), +x => +y => +n2 => code.flat(c2, o, cl, Fa.Env.push(Fa.Env.push(env, x), y), n2, bs, u, b))
    case Cd.Code.split{+q, +a, +c2}:
      +x = Fa.Atom.flat(env, a)
      flat.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(2n, n, env), 2n+n, bs, u), d => Fa.Split.code(q, x, n, d)), b, flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(2n, n, env), 2n+n, bs, u), d => Fa.Split.code(q, x, n, d), +d => +i => split.free(Fa.Code.needs_pair(d, n, 8n), q, x, d, i), code.flat(c2, o, cl, Fa.Env.levels(2n, n, env), 2n+n, bs, u, b)))
    case Cd.Code.unpair{+a, +c2}:
      +x = Fa.Atom.flat(env, a)
      flat.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(3n, n, env), 3n+n, bs, u), d => Fl.Code.unpair{x, d}), b, flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(3n, n, env), 3n+n, bs, u), d => Fl.Code.unpair{x, d}, +d => +i => i, code.flat(c2, o, cl, Fa.Env.levels(3n, n, env), 3n+n, bs, u, b)))
    case Cd.Code.data{+a, +c2}:
      +x = Fa.Atom.flat(env, a)
      flat.test(x, v => Fl.Val.is_data(v), bs, u, z => Fa.Code.flat(c2, o, env, n, bs, u), d => Fl.Code.data{x, d}, b, +d => +i => i, code.flat(c2, o, cl, env, n, bs, u, b))
    case Cd.Code.mat{+a, +k, +h, +m}:
      +x0 = Fa.Atom.flat(env, a)
      flat.mat(x0, k, bs, u, z => Fa.Code.flat(h, o, env, n, bs, u), z => Fa.Code.flat(m, o, env, n, bs, u), z => Fa.Flat.or(Fa.Code.flat(h, o, env, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, n, bs2, u2), ch => cm => Fl.Code.mat{x0, k, ch, cm}), b,
        code.flat(h, o, cl, env, n, bs, u, b), code.flat(m, o, cl, env, n, bs, u, b), flat.or(Fa.Code.flat(h, o, env, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, n, bs2, u2), ch => cm => Fl.Code.mat{x0, k, ch, cm}, +x => +y => +i => +j => two(Code.free(x), Code.free(y), i, j), code.flat(h, o, cl, env, n, bs, u, b), +bs2 => +u2 => +j => code.flat(m, o, cl, env, n, bs2, u2, j)))
    case Cd.Code.case{+a, +k, +r, +h, +m}:
      +x0 = Fa.Atom.flat(env, a)
      +env2 = Fa.Env.levels(r, 1n+n, env)
      +n2 = Nat.add(r, 1n+n)
      flat.apart(x0, bs, u, z => Fa.Flat.or(Fa.Code.flat(h, o, env2, n2, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{x0, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}}), b,
        flat.or(Fa.Code.flat(h, o, env2, n2, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{x0, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}}, +x => +y => +i => +j => two(Code.free(x), Code.free(y), i, j), code.flat(h, o, cl, env2, n2, bs, u, b), +bs2 => +u2 => +j => code.flat(m, o, cl, env, 1n+n, bs2, u2, j)))
    case Cd.Code.rfl{+a, +c2}:
      +x = Fa.Atom.flat(env, a)
      flat.test(x, v => Fa.Val.is_rfl(v), bs, u, z => Fa.Code.flat(c2, o, env, n, bs, u), d => Fl.Code.rfl{x, d}, b, +d => +i => i, code.flat(c2, o, cl, env, n, bs, u, b))
    case Cd.Code.min{_, _}:
      ({==}, b)
    case Cd.Code.cut{+as, +c2}:
      code.flat(c2, o, cl, Fa.Env.cut(as, env, Lv.Levels.none(Fa.Sym)), n, bs, u, b)
    case Cd.Code.stuck{}:
      ({==}, b)

def flat.blocks(r: Fa.Flat, -f: Nt.Fn, -n: Nat, +then: List<&2, Fl.Block>, h: Flat.ok(r), +g: T(Blocks.free(then))) -> T(Blocks.free(Fa.Flat.blocks(r, f, n, then))):
  match r h:
    case Fa.Flat{+c, +bs, _} Tuple{a, +b}:
      two(Code.free(c), Blocks.free(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))), a, app.free(then, Fa.Blocks.rev(bs, Nil{}), g, rev.free(bs, Nil{}, b, {==})))

# The sides of a def
# ------------------

def args.free(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n: Nat) -> T(Code.free(Fa.Args.code(k, ds, xs, n))):
  list.free(Fa.Args.zip(ds, xs), n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, +p => +m => {==})

def flat.call(d: Cd.Def, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>) -> T(Blocks.free(Fa.Def.call(ns, ds, d))):
  match d:
    case Cd.Def.fun{+k, _, _}:
      +n = List.length(&2, Bool, ds)
      last.true(Code.free(Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n)), args.free(k, ds, Fa.Atoms.levels(n, 0n), n))
    case Cd.Def.run{+k, +c}:
      +o = {Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns} : Fa.Place}
      +env = Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}])
      flat.blocks(Fa.Code.flat(c, o, env, 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, Nil{}, code.flat(c, o, {==}, env, 0n, Nil{}, 1n, {==}), {==})

def val.free(last: Bool, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>) -> T(Code.free(Fa.Val.code(last, k, i, all))):
  match last:
    case True{}:
      {==}
    case False{}:
      args.free(k, all, Fa.Vals.atoms(i), 1n+i)

def flat.vals(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>) -> T(Blocks.free(Fa.Vals.blocks(ds, k, i, all))):
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      two(Code.free(Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)), Blocks.free(Fa.Vals.blocks(rest, k, 1n+i, all)), val.free(Fa.Bools.is_nil(rest), k, i, all), flat.vals(rest, k, 1n+i, all))

def flat.tree(d: Cd.Def, +ns: Nm.Trie<Fc.Info>) -> T(Blocks.free(Fa.Def.tree(ns, d))):
  match d:
    case Cd.Def.fun{+k, _, +c}:
      +o = {Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns} : Fa.Place}
      +env = Fa.Env.of([Fl.Atom.loc{0n}])
      flat.blocks(Fa.Code.flat(c, o, env, 1n, Nil{}, 4n), Nt.Fn.tree(k), 1n, [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}],
        code.flat(c, o, {==}, env, 1n, Nil{}, 4n, {==}), {==})
    case Cd.Def.run{_, _}:
      {==}

def flat.start(+u: Nat, +ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> T(Blocks.free(Fa.Start.flat(u, ns, c))):
  +o = {Fa.Place{Nt.Home.rt{}, ns} : Fa.Place}
  +env = Fa.Env.of([Fl.Atom.loc{0n}])
  flat.blocks(Fa.Code.flat(c, o, env, 1n, Nil{}, 1n+u), Nt.Fn.rt{u}, 1n, Nil{}, code.flat(c, o, {==}, env, 1n, Nil{}, 1n+u, {==}), {==})

def call.opt(~limits: Cfg.Limits, n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def) -> T(Blocks.free(Bp.Opt.blocks(Dr.Call.opt(~limits, n, ns, i, d)))):
  match n:
    case 0n:
      flat.call(d, Dr.Infos.defs(ns), Dr.Info.ds(i))
    case 1n+(+p):
      +z = Fc.Def.size(d)
      +cx = {Dr.Ctx{Dr.Def.home(d), d, ns} : Dr.Ctx}
      +or = Dr.Oracle.of(~limits, 1n+p, z)
      +a = Dr.Acts.of(~limits, z)
      +ks = Dr.Loop.find(~limits, d, i, cx)
      opt.free(Dr.Def.calls(~limits, d, i, cx, or, a), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d), loop.calls(~limits, Dr.Loop.fits(ks, Dr.Info.ds(i)), ks, d, i, cx, {==}, or, a), flat.call(d, Dr.Infos.defs(ns), Dr.Info.ds(i)))

def value.opt(~limits: Cfg.Limits, n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, +cl: Clear(Dr.Val.home(d))) -> T(Blocks.free(Bp.Opt.blocks(Dr.Value.opt(~limits, n, ns, i, d)))):
  match n:
    case 0n:
      flat.vals(Dr.Info.ds(i), Cd.Def.name(d), 0n, Dr.Info.ds(i))
    case 1n+(+p):
      +z = Fc.Def.size(d)
      +cx = {Dr.Ctx{Dr.Val.home(d), d, ns} : Dr.Ctx}
      +or = Dr.Oracle.of(~limits, 1n+p, z)
      +a = Dr.Acts.of(~limits, z)
      +ds = Dr.Info.ds(i)
      +m = List.length(&2, Bool, ds)
      +h = {Dr.Chooser{or, Nil{}} : Dr.Chooser}
      opt.free(Dr.Def.values(~limits, d, i, cx, or, a), u => Fa.Def.value(Dr.Info.ds(i), d), rounds.run(~limits, Dr.Drive.depth(a), cx, cl, m, Dr.Vals.run(~limits, ds, 0n, Cd.Def.name(d), ds, cx, Nil{}, Dr.Def.world(m, a), h),
        vals.run(~limits, ds, 0n, Cd.Def.name(d), ds, cx, cl, Nil{}, Dr.Def.world(m, a), h, {==})), flat.vals(ds, Cd.Def.name(d), 0n, ds))

def side.opt(~limits: Cfg.Limits, s: Nt.Side, +n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def, cl: Clear(Nt.Home.def{s, Cd.Def.name(d)})) -> T(Blocks.free(Bp.Opt.blocks(Bd.Side.opt(~limits, s, n, ns, i, d)))):
  match s cl:
    case Nt.Side.call{} _:
      call.opt(~limits, n, Dr.Info.own(ns, i, d), i, d)
    case Nt.Side.value{} +cl:
      value.opt(~limits, n, Dr.Info.own(ns, i, d), i, d, cl)
    case Nt.Side.tree{} _:
      flat.tree(d, ns)

# The program
# -----------

def name.eq(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> {k == Cd.Def.name(Bd.Def.code(fd, sg, Cf.core(k, v))) : List<&2, Word(8n)>}:
  Equal.trans(List<&2, Word(8n)>, k, Cd.Def.name(Nv.Def.code(sg, Cf.core(k, v))), Cd.Def.name(Bd.Def.code(fd, sg, Cf.core(k, v))), Sg.name.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, k, v),
    Equal.sym(List<&2, Word(8n)>, Cd.Def.name(Bd.Def.code(fd, sg, Cf.core(k, v))), Cd.Def.name(Nv.Def.code(sg, Cf.core(k, v))), Bw.name.code(fd, sg, Cf.core(k, v))))

def def.free(~limits: Cfg.Limits, kn: Bd.Known, +s: Nt.Side, +k: List<&2, Word(8n)>, +v: Bk.Term, +cl: Clear(Nt.Home.def{s, k})) -> T(Blocks.free(Bp.Def.blocks(~limits, kn, s, Cf.core(k, v)))):
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      +d = Cf.core(k, v)
      side.opt(~limits, s, n, Bd.Scope.infos(Bd.Scope.of(~limits, Bd.Def.names(d), ifs)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), Bd.Def.code(fd, sg, d), (%name.eq(fd, sg, k, v) : Clear(Nt.Home.def{s, _}); cl))

def or.no.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.no.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def core.part(~limits: Cfg.Limits, m: Maybe<Bk.Term>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +ps: List<&2, Fs.Part>, +a: {Fs.Parts.has(Bp.Part.con(~limits, Cf.core.of(m, k), Nt.Home.def{s, k}, s, kn, ps), Cu.Home.hook()) == False{} : Bool},
  ih: {Fs.Parts.has(ps, Cu.Home.hook()) == False{} : Bool} -> T(Blocks.free(Fs.Parts.blocks(ps)))) -> T(Blocks.free(Fs.Parts.blocks(Bp.Part.con(~limits, Cf.core.of(m, k), Nt.Home.def{s, k}, s, kn, ps)))):
  match m:
    case None{}:
      ih(a)
    case Some{+v}:
      +x = Nt.Home.is_eq(Nt.Home.def{s, k}, Cu.Home.hook())
      +y = Fs.Parts.has(ps, Cu.Home.hook())
      app.free(Bp.Def.blocks(~limits, kn, s, Cf.core(k, v)), Fs.Parts.blocks(ps), def.free(~limits, kn, s, k, v, or.no.l(x, y, a)), ih(or.no.r(x, y, a)))

def homes.free(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +ds: List<&2, Bk.Def>, +kn: Bd.Known, +a: {Fs.Parts.has(Bp.Homes.parts(~limits, hs, Bd.Defs.of(ds), kn), Cu.Home.hook()) == False{} : Bool}) -> T(Blocks.free(Fs.Parts.blocks(Bp.Homes.parts(~limits, hs, Bd.Defs.of(ds), kn)))):
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.rt{}, +rest}:
      homes.free(~limits, rest, ds, kn, a)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      +ps = Bp.Homes.parts(~limits, rest, Bd.Defs.of(ds), kn)
      +m = Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))
      +q = {Cf.get(ds, k) : {m == Cf.core.of(Gh.bod(El.Book.get(ds, k)), k) : Maybe<&2, Bk.Def>}}
      %Equal.sym(Maybe<&2, Bk.Def>, m, Cf.core.of(Gh.bod(El.Book.get(ds, k)), k), q) : T(Blocks.free(Fs.Parts.blocks(Bp.Part.con(~limits, _, Nt.Home.def{s, k}, s, kn, ps))))
      core.part(~limits, Gh.bod(El.Book.get(ds, k)), s, k, kn, ps, (%q : {Fs.Parts.has(Bp.Part.con(~limits, _, Nt.Home.def{s, k}, s, kn, ps), Cu.Home.hook()) == False{} : Bool}; a), h => homes.free(~limits, rest, ds, kn, h))

def start.free(~limits: Cfg.Limits, kn: Bd.Known) -> T(Blocks.free(Bp.Start.blocks(~limits, kn))):
  match kn:
    case Bd.Known{_, +sg, +ifs, _}:
      flat.start(Rt.Rt.start(), Bd.Scope.infos(Bd.Scope.of(~limits, [Pg.Program.name.main()], ifs)), Nv.Book.start(sg, Pg.Program.name.main()))

# FACT: no block of the program of a book pushes the hook
def prog(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +a: T(Ck.Apart(Bp.Book.prog(~limits, n, ds, hs)))) -> T(Blocks.free(Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)))):
  +kn = Bd.Known.of(~limits, n, ds)
  +ps = Bp.Homes.parts(~limits, hs, Bd.Defs.of(ds), kn)
  +st = Bp.Start.blocks(~limits, kn)
  +c = Bool.not(Fs.Parts.has(ps, Cu.Home.cuts()))
  +h = {K.not.t(Fs.Parts.has(ps, Cu.Home.hook()), K.and.r(c, Bool.not(Fs.Parts.has(ps, Cu.Home.hook())), a)) : {Fs.Parts.has(ps, Cu.Home.hook()) == False{} : Bool}}
  app.free(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))}), {==},
    app.free(Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))}, {==}, app.free(st, Fs.Parts.blocks(ps), start.free(~limits, kn), homes.free(~limits, hs, ds, kn, h))))

def run.of(~limits: Cfg.Limits, +q: Fs.Prog, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +e: {q == Bp.Book.prog(~limits, n, ds, hs) : Fs.Prog}, +a: T(Ck.Apart(q))) -> T(Blocks.free(Fs.Prog.blocks(q))):
  %Equal.sym(Fs.Prog, q, Bp.Book.prog(~limits, n, ds, hs), e) : T(Blocks.free(Fs.Prog.blocks(_)))
  prog(~limits, n, ds, hs, (%e : T(Ck.Apart(_)); a))

# FACT: the same for the program of a run, as steps.bend has it
def run(~limits: Cfg.Limits, +q: Fs.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs})) -> T(Blocks.free(Fs.Prog.blocks(q))):
  match good:
    case Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{_, Tuple{_, Tuple{+e, Tuple{_, +a}}}}}}}:
      run.of(~limits, q, n, ds, hs, e, a)

# With the numbers of the targets
# -------------------------------

def wasm(+q: Fs.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +good: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs})) -> T(Blocks.free(Fs.Prog.blocks(q))):
  run(~Tune.limits(), q, p, i, rs, good)

def spirv(+q: Fs.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +good: Sp.Run.good(~Stu.limits(), Ro.Run{q, p, i, rs})) -> T(Blocks.free(Fs.Prog.blocks(q))):
  run(~Stu.limits(), q, p, i, rs, good)
