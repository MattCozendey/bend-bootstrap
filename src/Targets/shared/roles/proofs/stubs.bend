# Five blocks more after those that start the program
# ===================================================
#
# A main has functions of its own after those that start its program, and the frame of a join is one of them. So the program of the state
# has a block with the name of each function from the first own one up to the join, and all of them are stuck (state.bend). The program is well
# formed with them, and each run that is not wrong without them is the same with them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_ok.bend as Jo
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ./cut_ok.bend as Ck
import ./more_run.bend as M
import ./state.bend as St

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Bl() -> Data:
  Maybe<&2, Fl.Block>

def Cat(as: Bls(), bs: Bls()) -> Bls():
  List.append(&2, Fl.Block, as, bs)

# Finding
# -------

# no block of a def is a function with a number
def none.if(b: Bool, +x: Fl.Block, +r: Bl(), +e: {b == False{} : Bool}, h: {r == None{} : Bl()}) -> {Fl.Block.find.if(b, x, u => r) == None{} : Bl()}:
  match b:
    case True{}:
      K.ft({Fl.Block.find.if(True{}, x, u => r) == None{} : Bl()}, e)
    case False{}:
      h

def not.rt(b: Fl.Block, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +v: Nat, h: T(Fl.Block.is_at(b, Nt.Fn.def{s, k, u}))) -> {Fl.Block.is_at(b, Nt.Fn.rt{v}) == False{} : Bool}:
  match b:
    case Fl.Block{Nt.Fn.rt{+w}, _, _, _}:
      K.ff({Nat.is_eq(w, v) == False{} : Bool}, h)
    case Fl.Block{Nt.Fn.def{_, _, _}, _, _, _}:
      {==}

def none.of(bs: Bls(), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +v: Nat, +n: T(Fs.Blocks.are_of(bs, Nt.Home.def{s, k}, u))) -> {Fl.Block.find(bs, Nt.Fn.rt{v}) == None{} : Bl()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +a = Fl.Block.is_at(b, Nt.Fn.def{s, k, u})
      +r = Fs.Blocks.are_of(rest, Nt.Home.def{s, k}, 1n+u)
      none.if(Fl.Block.is_at(b, Nt.Fn.rt{v}), b, Fl.Block.find(rest, Nt.Fn.rt{v}), not.rt(b, s, k, u, v, K.and.l(a, r, n)), none.of(rest, s, k, 1n+u, v, K.and.r(a, r, n)))

def none.home(h: Nt.Home, +bs: Bls(), +v: Nat, +n: T(Fs.Blocks.are_of(bs, h, 0n)), no: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> {Fl.Block.find(bs, Nt.Fn.rt{v}) == None{} : Bl()}:
  match h:
    case Nt.Home.rt{}:
      K.ff({Fl.Block.find(bs, Nt.Fn.rt{v}) == None{} : Bl()}, no)
    case Nt.Home.def{+s, +k}:
      none.of(bs, s, k, 0n, v, n)

# the homes of a program have no function with a number
def none.parts(ps: Pts(), +v: Nat, +n: T(Fs.Parts.are_named(ps))) -> {Fl.Block.find(Fs.Parts.blocks(ps), Nt.Fn.rt{v}) == None{} : Bl()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +f = {Nt.Fn.rt{v} : Nt.Fn}
      %Equal.sym(Bl(), Fl.Block.find(Cat(bs, Fs.Parts.blocks(rest)), f), Maybe.or(&2, Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f)), Fi.block.app(bs, Fs.Parts.blocks(rest), f)) : {_ == None{} : Bl()}
      %Equal.sym(Bl(), Fl.Block.find(bs, f), None{}, none.home(h, bs, v, Jb.named.of(h, bs, rest, n), Jb.named.rt(h, bs, rest, n))) : {Maybe.or(&2, Fl.Block, _, Fl.Block.find(Fs.Parts.blocks(rest), f)) == None{} : Bl()}
      none.parts(rest, v, Jb.named.rest(h, bs, rest, n))

def same.refl(a: Bl()) -> M.Same(a, a):
  match a:
    case Some{_}:
      {==}
    case None{}:
      Unit{}

def same.none(-a: Bl(), +b: Bl(), e: {a == None{} : Bl()}) -> M.Same(a, b):
  %Equal.sym(Bl(), a, None{}, e) : M.Same(_, b)
  Unit{}

# the homes after the stubs
def past(+b: Nat, +ps: Pts(), f: Nt.Fn, +n: T(Fs.Parts.are_named(ps))) -> M.Same(Fl.Block.find(Fs.Parts.blocks(ps), f), Fl.Block.find(Cat(St.Stubs(b), Fs.Parts.blocks(ps)), f)):
  match f:
    case Nt.Fn.def{+s, +k, +i}:
      same.refl(Fl.Block.find(Fs.Parts.blocks(ps), Nt.Fn.def{s, k, i}))
    case Nt.Fn.rt{+v}:
      same.none(Fl.Block.find(Fs.Parts.blocks(ps), Nt.Fn.rt{v}), Fl.Block.find(Cat(St.Stubs(b), Fs.Parts.blocks(ps)), Nt.Fn.rt{v}), none.parts(ps, v, n))

# before: all blocks up to the stubs
def Was(+as: Bls(), +ps: Pts()) -> Bls():
  Cat(as, Fs.Parts.blocks(ps))

def Now(+as: Bls(), +b: Nat, +ps: Pts()) -> Bls():
  Cat(as, Cat(St.Stubs(b), Fs.Parts.blocks(ps)))

def grows.if(t: Bool, +x: Fl.Block, +a: Bl(), +c: Bl(), h: M.Same(a, c)) -> M.Same(Fl.Block.find.if(t, x, u => a), Fl.Block.find.if(t, x, u => c)):
  match t:
    case True{}:
      {==}
    case False{}:
      h

def grows(as: Bls(), +b: Nat, +ps: Pts(), +n: T(Fs.Parts.are_named(ps)), +f: Nt.Fn) -> M.Same(Fl.Block.find(Was(as, ps), f), Fl.Block.find(Now(as, b, ps), f)):
  match as:
    case Nil{}:
      past(b, ps, f, n)
    case Con{+x, +rest}:
      grows.if(Fl.Block.is_at(x, f), x, Fl.Block.find(Was(rest, ps), f), Fl.Block.find(Now(rest, b, ps), f), grows(rest, b, ps, n, f))

# Runs
# ----

# FACT: a run of cs that is not wrong is one of ds, which has the blocks of cs
def run(n: Nat, +as: Bls(), +b: Nat, +ps: Pts(), +w: T(Fs.Parts.are_named(ps)), t: Fl.Step) -> M.Agrees(Fl.State.run(n, Was(as, ps), t), Fl.State.run(n, Now(as, b, ps), t)):
  match n t:
    case 0n Fl.Step.next{_}:
      _ => {==}
    case 1n++m Fl.Step.next{+s}:
      +cs = Was(as, ps)
      +ds = Now(as, b, ps)
      +h => (%M.step(cs, ds, +f => grows(as, b, ps, w, f), s)(M.run.on(M.Step.is_wrong(Fl.State.step(cs, s)), m, cs, Fl.State.step(cs, s), {==}, h)) : {Fl.State.run(m, cs, Fl.State.step(cs, s)) == Fl.State.run(m, ds, _) : Fl.Step};
        run(m, as, b, ps, w, Fl.State.step(cs, s), h))
    case _ Fl.Step.done{_}:
      _ => {==}
    case _ Fl.Step.stuck{}:
      _ => {==}
    case _ Fl.Step.wrong{}:
      _ => {==}

# Well formed
# -----------

def takes.same(a: Bl(), +c: Bl(), +n: Nat, s: M.Same(a, c), h: T(Fs.Block.takes(a, n))) -> T(Fs.Block.takes(c, n)):
  match a:
    case Some{+x}:
      %s : T(Fs.Block.takes(_, n))
      h
    case None{}:
      K.ff(T(Fs.Block.takes(c, n)), h)

def takes(+as: Bls(), +b: Nat, +ps: Pts(), +w: T(Fs.Parts.are_named(ps)), +f: Nt.Fn, +n: Nat, h: T(Fs.Block.takes(Fl.Block.find(Was(as, ps), f), n))) -> T(Fs.Block.takes(Fl.Block.find(Now(as, b, ps), f), n)):
  takes.same(Fl.Block.find(Was(as, ps), f), Fl.Block.find(Now(as, b, ps), f), n, grows(as, b, ps, w, f), h)

def two(+x: Fl.Code, +y: Fl.Code, +cs: Bls(), +ds: Bls(), +h: T(Bool.and(Ck.J(x, cs), Ck.J(y, cs))), f: T(Ck.J(x, cs)) -> T(Ck.J(x, ds)), g: T(Ck.J(y, cs)) -> T(Ck.J(y, ds))) -> T(Bool.and(Ck.J(x, ds), Ck.J(y, ds))):
  Ck.both(Ck.J(x, cs), Ck.J(y, cs), Ck.J(x, ds), Ck.J(y, ds), h, f, g)

def jumps(c: Fl.Code, +os: Bls(), +u: Nat, +ps: Pts(), +nm: T(Fs.Parts.are_named(ps)), +h: T(Fs.Code.jumps(c, Was(os, ps)))) -> T(Fs.Code.jumps(c, Now(os, u, ps))):
  match c:
    case Fl.Code.op{_, +d}:
      jumps(d, os, u, ps, nm, h)
    case Fl.Code.push{_, _, +d}:
      jumps(d, os, u, ps, nm, h)
    case Fl.Code.open{_, +d}:
      jumps(d, os, u, ps, nm, h)
    case Fl.Code.split{_, _, +d}:
      jumps(d, os, u, ps, nm, h)
    case Fl.Code.unpair{_, +d}:
      jumps(d, os, u, ps, nm, h)
    case Fl.Code.pair{_, _, +d}:
      jumps(d, os, u, ps, nm, h)
    case Fl.Code.data{_, +d}:
      jumps(d, os, u, ps, nm, h)
    case Fl.Code.rfl{_, +d}:
      jumps(d, os, u, ps, nm, h)
    case Fl.Code.norm{_, +d}:
      jumps(d, os, u, ps, nm, h)
    case Fl.Code.mat{_, _, +x, +y}:
      two(x, y, Was(os, ps), Now(os, u, ps), h, g => jumps(x, os, u, ps, nm, g), g => jumps(y, os, u, ps, nm, g))
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      Ck.both(Bool.and(Ck.J(x, Was(os, ps)), Ck.J(o, Was(os, ps))), Ck.J(y, Was(os, ps)), Bool.and(Ck.J(x, Now(os, u, ps)), Ck.J(o, Now(os, u, ps))), Ck.J(y, Now(os, u, ps)), h, (+g) => two(x, o, Was(os, ps), Now(os, u, ps), g, g => jumps(x, os, u, ps, nm, g), g => jumps(o, os, u, ps, nm, g)), g => jumps(y, os, u, ps, nm, g))
    case Fl.Code.more{_, +x, +y}:
      two(x, y, Was(os, ps), Now(os, u, ps), h, g => jumps(x, os, u, ps, nm, g), g => jumps(y, os, u, ps, nm, g))
    case Fl.Code.num{_, _, +x, +y}:
      two(x, y, Was(os, ps), Now(os, u, ps), h, g => jumps(x, os, u, ps, nm, g), g => jumps(y, os, u, ps, nm, g))
    case Fl.Code.test{_, _, _, +x, +y}:
      two(x, y, Was(os, ps), Now(os, u, ps), h, g => jumps(x, os, u, ps, nm, g), g => jumps(y, os, u, ps, nm, g))
    case Fl.Code.len{_, +x, +y}:
      two(x, y, Was(os, ps), Now(os, u, ps), h, g => jumps(x, os, u, ps, nm, g), g => jumps(y, os, u, ps, nm, g))
    case Fl.Code.at{_, _, _, +x, +y}:
      two(x, y, Was(os, ps), Now(os, u, ps), h, g => jumps(x, os, u, ps, nm, g), g => jumps(y, os, u, ps, nm, g))
    case Fl.Code.put{_, _, _, _, +x, +y}:
      two(x, y, Was(os, ps), Now(os, u, ps), h, g => jumps(x, os, u, ps, nm, g), g => jumps(y, os, u, ps, nm, g))
    case Fl.Code.jump{+f, +as}:
      takes(os, u, ps, nm, f, List.length(&2, Fl.Atom, as), h)
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def block(b: Fl.Block, +os: Bls(), +u: Nat, +ps: Pts(), +nm: T(Fs.Parts.are_named(ps)), +h: T(Fs.Block.is_ok(b, Was(os, ps)))) -> T(Fs.Block.is_ok(b, Now(os, u, ps))):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      +b0 = {Fl.Block{f, w, n, c} : Fl.Block}
      Ck.both(Fl.Block.fits(b0, Fs.Room.most()), Ck.J(c, Was(os, ps)), Fl.Block.fits(b0, Fs.Room.most()), Ck.J(c, Now(os, u, ps)), h, g => g, (+g) => jumps(c, os, u, ps, nm, g))

def blocks(cs: Bls(), +os: Bls(), +u: Nat, +ps: Pts(), +nm: T(Fs.Parts.are_named(ps)), +h: T(Fs.Blocks.are_ok(cs, Was(os, ps)))) -> T(Fs.Blocks.are_ok(cs, Now(os, u, ps))):
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Ck.both(Fs.Block.is_ok(b, Was(os, ps)), Fs.Blocks.are_ok(rest, Was(os, ps)), Fs.Block.is_ok(b, Now(os, u, ps)), Fs.Blocks.are_ok(rest, Now(os, u, ps)), h, (+g) => block(b, os, u, ps, nm, g), (+g) => blocks(rest, os, u, ps, nm, g))

# The program
# -----------

def Front(+st: Bls()) -> Bls():
  Cat(Fl.Rt.blocks(), Cat(Fl.Rt.lists(), Con{Fl.Rt.thunk(), st}))

def len(bs: Bls()) -> Nat:
  List.length(&2, Fl.Block, bs)

# the number after those of st
def Next(+st: Bls()) -> Nat:
  Nat.add(len(st), Fs.Prog.start())

# p: the program without the stubs
def Stubbed(+st: Bls(), +ps: Pts()) -> Fs.Prog:
  Fs.Prog{Cat(st, St.Stubs(Next(st))), ps}

def raw.was(+st: Bls(), +ps: Pts()) -> {J.Raw(Fs.Prog{st, ps}) == Was(Front(st), ps) : Bls()}:
  {==}

def raw.now(+st: Bls(), +u: Nat, +ps: Pts()) -> {J.Raw(Fs.Prog{Cat(st, St.Stubs(u)), ps}) == Now(Front(st), u, ps) : Bls()}:
  +xs = {St.Stubs(u) : Bls()}
  +qs = Fs.Parts.blocks(ps)
  %Equal.sym(Bls(), Cat(Cat(st, xs), qs), Cat(st, Cat(xs, qs)), K.app.assoc(Fl.Block, st, xs, qs)) : {Cat(Fl.Rt.blocks(), Cat(Fl.Rt.lists(), Con{Fl.Rt.thunk(), _})) == Now(Front(st), u, ps) : Bls()}
  {==}

def stubs.of(+u: Nat) -> T(Fs.Blocks.are_of(St.Stubs(u), Nt.Home.rt{}, u)):
  +e = Nat.is_eq(u, u)
  +h = {K.eq.refl(u) : T(e)}
  K.and.i(e, Bool.and(e, Bool.and(e, Bool.and(e, Bool.and(e, True{})))), h, K.and.i(e, Bool.and(e, Bool.and(e, Bool.and(e, True{}))), h, K.and.i(e, Bool.and(e, Bool.and(e, True{})), h, K.and.i(e, Bool.and(e, True{}), h, K.and.i(e, True{}, h, {==})))))

def start.of(st: Bls(), +v: Nat, +n: T(Fs.Blocks.are_of(st, Nt.Home.rt{}, v))) -> T(Fs.Blocks.are_of(Cat(st, St.Stubs(Nat.add(len(st), v))), Nt.Home.rt{}, v)):
  match st:
    case Nil{}:
      stubs.of(v)
    case Con{+x, +rest}:
      +a = Fl.Block.is_at(x, Nt.Fn.rt{v})
      +r = Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+v)
      K.and.i(a, Fs.Blocks.are_of(Cat(rest, St.Stubs(1n+Nat.add(len(rest), v))), Nt.Home.rt{}, 1n+v), K.and.l(a, r, n),
        (%K.add.succ(len(rest), v) : T(Fs.Blocks.are_of(Cat(rest, St.Stubs(_)), Nt.Home.rt{}, 1n+v)); start.of(rest, 1n+v, K.and.r(a, r, n))))

def stubs.ok(+u: Nat, +B: Bls()) -> T(Fs.Blocks.are_ok(St.Stubs(u), B)):
  {==}

# FACT: the program with the stubs is well formed
def ok(+st: Bls(), +ps: Pts(), +w: T(Fs.Prog.is_ok(Fs.Prog{st, ps}))) -> T(Fs.Prog.is_ok(Stubbed(st, ps))):
  +u = Next(st)
  +s2 = Cat(st, St.Stubs(u))
  +os = Front(st)
  +A = {Was(os, ps) : Bls()}
  +B = {Now(os, u, ps) : Bls()}
  +qs = Fs.Parts.blocks(ps)
  +nm = {Jb.ok.parts(st, ps, A, w) : T(Fs.Parts.are_named(ps))}
  +all = {Jb.ok.all(st, ps, A, w) : T(Fs.Blocks.are_ok(Cat(st, qs), A))}
  %Equal.sym(Bls(), J.Raw(Stubbed(st, ps)), B, raw.now(st, u, ps)) : T(Fs.Prog.is_ok.of(s2, ps, _))
  K.and.i(Bool.and(Jb.Ok.names(s2, ps), Jb.Ok.first(B)), Jb.Ok.all(s2, ps, B),
    K.and.i(Jb.Ok.names(s2, ps), Jb.Ok.first(B), K.and.i(Fs.Blocks.are_of(s2, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(ps), start.of(st, Fs.Prog.start(), Jb.ok.start(st, ps, A, w)), nm),
      takes(os, u, ps, nm, Nt.Fn.rt{Fs.Prog.start()}, 1n, Jb.ok.first(st, ps, A, w))),
    Jo.app.i(s2, qs, B, Jo.app.i(st, St.Stubs(u), B, blocks(st, os, u, ps, nm, Jo.app.l(st, qs, A, all)), stubs.ok(u, B)), blocks(qs, os, u, ps, nm, Jo.app.r(st, qs, A, all))))

# FACT: a run that is not wrong without the stubs is the same with them
def runs(+n: Nat, +st: Bls(), +ps: Pts(), +w: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +t: Fl.Step) -> M.Agrees(Fl.State.run(n, J.Raw(Fs.Prog{st, ps}), t), Fl.State.run(n, J.Raw(Stubbed(st, ps)), t)):
  %Equal.sym(Bls(), J.Raw(Stubbed(st, ps)), Now(Front(st), Next(st), ps), raw.now(st, Next(st), ps)) : M.Agrees(Fl.State.run(n, Was(Front(st), ps), t), Fl.State.run(n, _, t))
  run(n, Front(st), Next(st), ps, Jb.ok.parts(st, ps, J.Raw(Fs.Prog{st, ps}), w), t)
