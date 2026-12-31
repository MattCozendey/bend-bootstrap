# A role has the blocks of its program
# ====================================
#
# The program of a role is what Select makes of the source program, with some blocks of the runtime after its start (the stubs of
# state.bend) and some more homes (the cuts and the hook). Each block of the source program is still found under its name.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../Wasm/tuning.bend as Tune
import ./more_run.bend as M
import ./push_place.bend as Pu
import ./role_call.bend as Rc
import ./state.bend as Sa
import ./unjoined.bend as Uj

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def MB() -> Data:
  Maybe<&2, Fl.Block>

def Cat(+as: Bls(), +bs: Bls()) -> Bls():
  List.append(&2, Fl.Block, as, bs)

# all are functions of the runtime
def All.rt(bs: Bls()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Fl.Block{+f, _, _, _}, rest}:
      K.P2({Pu.Fn.is_own(f) == False{} : Bool}, All.rt(rest))

def stubs.rt(+b: Nat) -> All.rt(Sa.Stubs(b)):
  ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))

# Names
# -----

def own.at(+g: Nt.Fn, +f: Nt.Fn, +a: {Pu.Fn.is_own(g) == False{} : Bool}, +b: T(Pu.Fn.is_own(f)), z: Bool, +q: {Nt.Fn.is_eq(g, f) == z : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Pu.Fn.is_own(f), False{}, Equal.sym(Bool, Pu.Fn.is_own(f), True{}, b), (%Sam.fn.eq(g, f, q) : {Pu.Fn.is_own(_) == False{} : Bool}; a))

# no block of the runtime has the name of a def
def skip(ss: Bls(), +zs: Bls(), +f: Nt.Fn, h: All.rt(ss), +own: T(Pu.Fn.is_own(f))) -> {Fl.Block.find(zs, f) == Fl.Block.find(Cat(ss, zs), f) : MB()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Fl.Block{+g, +w, +n, +c}, +rest}:
      (a, r) = h
      %Equal.sym(Bool, Nt.Fn.is_eq(g, f), False{}, own.at(g, f, a, own, Nt.Fn.is_eq(g, f), {==})) : {Fl.Block.find(zs, f) == Fl.Block.find.if(_, Fl.Block{g, w, n, c}, u => Fl.Block.find(Cat(rest, zs), f)) : MB()}
      skip(rest, zs, f, r, own)

def home.not(h: Nt.Home, +g: Nt.Fn, +z: Nat, +u: Nat, no: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), e: T(Nt.Fn.is_eq(g, Nt.Home.fn(h, z)))) -> {Nt.Fn.is_eq(g, Nt.Fn.rt{u}) == False{} : Bool}:
  match h:
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Nt.Fn, g, Nt.Fn.def{s, k, z}, Sam.fn.eq(g, Nt.Fn.def{s, k, z}, e)) : {Nt.Fn.is_eq(_, Nt.Fn.rt{u}) == False{} : Bool}
      {==}
    case Nt.Home.rt{}:
      K.ff({Nt.Fn.is_eq(g, Nt.Fn.rt{u}) == False{} : Bool}, no)

def home.none(bs: Bls(), +zs: Bls(), +h: Nt.Home, +z: Nat, +u: Nat, +no: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), +w: T(Fs.Blocks.are_of(bs, h, z)), e: {Fl.Block.find(zs, Nt.Fn.rt{u}) == None{} : MB()}) -> {Fl.Block.find(Cat(bs, zs), Nt.Fn.rt{u}) == None{} : MB()}:
  match bs:
    case Nil{}:
      e
    case Con{Fl.Block{+g, +y, +n, +c}, +rest}:
      %Equal.sym(Bool, Nt.Fn.is_eq(g, Nt.Fn.rt{u}), False{}, home.not(h, g, z, u, no, K.and.l(Nt.Fn.is_eq(g, Nt.Home.fn(h, z)), Fs.Blocks.are_of(rest, h, 1n+z), w))) :
        {Fl.Block.find.if(_, Fl.Block{g, y, n, c}, v => Fl.Block.find(Cat(rest, zs), Nt.Fn.rt{u})) == None{} : MB()}
      home.none(rest, zs, h, 1n+z, u, no, K.and.r(Nt.Fn.is_eq(g, Nt.Home.fn(h, z)), Fs.Blocks.are_of(rest, h, 1n+z), w), e)

# the homes of a program have no block of the runtime
def parts.none(ps: Pts(), +u: Nat, +n: T(Fs.Parts.are_named(ps))) -> {Fl.Block.find(Fs.Parts.blocks(ps), Nt.Fn.rt{u}) == None{} : MB()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      home.none(bs, Fs.Parts.blocks(rest), h, 0n, u, K.and.l(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)), Jb.named.two(h, bs, rest, n)), Jb.named.of(h, bs, rest, n),
        parts.none(rest, u, Jb.named.rest(h, bs, rest, n)))

# Lists
# -----

def parts.app(ps: Pts(), +qs: Pts()) -> {Cat(Fs.Parts.blocks(ps), Fs.Parts.blocks(qs)) == Fs.Parts.blocks(List.append(&2, Fs.Part, ps, qs)) : Bls()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      Equal.trans(Bls(), Cat(Cat(bs, Fs.Parts.blocks(rest)), Fs.Parts.blocks(qs)), Cat(bs, Cat(Fs.Parts.blocks(rest), Fs.Parts.blocks(qs))), Cat(bs, Fs.Parts.blocks(List.append(&2, Fs.Part, rest, qs))),
        K.app.assoc(Fl.Block, bs, Fs.Parts.blocks(rest), Fs.Parts.blocks(qs)),
        Equal.cong(Bls(), Bls(), x => Cat(bs, x), Cat(Fs.Parts.blocks(rest), Fs.Parts.blocks(qs)), Fs.Parts.blocks(List.append(&2, Fs.Part, rest, qs)), parts.app(rest, qs)))

# ys, and the same with more blocks before and after it
def Wide(+ss: Bls(), +ys: Bls(), +zs: Bls()) -> Bls():
  Cat(ss, Cat(ys, zs))

def wide.of(f: Nt.Fn, +ss: Bls(), +ps: Pts(), +zs: Bls(), +h: All.rt(ss), +n: T(Fs.Parts.are_named(ps))) -> M.Same(Fl.Block.find(Fs.Parts.blocks(ps), f), Fl.Block.find(Wide(ss, Fs.Parts.blocks(ps), zs), f)):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      %skip(ss, Cat(Fs.Parts.blocks(ps), zs), Nt.Fn.def{s, k, u}, h, {==}) : M.Same(Fl.Block.find(Fs.Parts.blocks(ps), Nt.Fn.def{s, k, u}), _)
      M.grows(Fs.Parts.blocks(ps), zs, Nt.Fn.def{s, k, u})
    case Nt.Fn.rt{+u}:
      %Equal.sym(MB(), Fl.Block.find(Fs.Parts.blocks(ps), Nt.Fn.rt{u}), None{}, parts.none(ps, u, n)) : M.Same(_, Fl.Block.find(Wide(ss, Fs.Parts.blocks(ps), zs), Nt.Fn.rt{u}))
      Unit{}

def front.if(z: Bool, +b: Fl.Block, +m: MB(), +k: MB(), h: M.Same(m, k)) -> M.Same(Fl.Block.find.if(z, b, u => m), Fl.Block.find.if(z, b, u => k)):
  match z:
    case True{}:
      {==}
    case False{}:
      h

def front(as: Bls(), +ys: Bls(), +ws: Bls(), +f: Nt.Fn, h: M.Same(Fl.Block.find(ys, f), Fl.Block.find(ws, f))) -> M.Same(Fl.Block.find(Cat(as, ys), f), Fl.Block.find(Cat(as, ws), f)):
  match as:
    case Nil{}:
      h
    case Con{Fl.Block{+g, +w, +n, +c}, +rest}:
      front.if(Nt.Fn.is_eq(g, f), Fl.Block{g, w, n, c}, Fl.Block.find(Cat(rest, ys), f), Fl.Block.find(Cat(rest, ws), f), front(rest, ys, ws, f, h))

# Each block is there
# -------------------

def Is.there(m: MB()) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def there.eq(m: MB(), +k: MB(), e: T(Is.there(m)), h: M.Same(m, k)) -> {m == k : MB()}:
  match m:
    case Some{+y}:
      h
    case None{}:
      K.ff({None{} == k : MB()}, e)

def there.if(z: Bool, +b: Fl.Block, +m: MB(), h: T(Is.there(m))) -> T(Is.there(Fl.Block.find.if(z, b, u => m))):
  match z:
    case True{}:
      {==}
    case False{}:
      h

# each name of as is one of bs
def Names(as: Bls(), +bs: Bls()) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Fl.Block{+f, _, _, _}, rest}:
      K.P2(T(Is.there(Fl.Block.find(bs, f))), Names(rest, bs))

def names.more(as: Bls(), +b: Fl.Block, +bs: Bls(), h: Names(as, bs)) -> Names(as, Con{b, bs}):
  match as:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (a, r) = h
      (there.if(Fl.Block.is_at(b, f), b, Fl.Block.find(bs, f), a), names.more(rest, b, bs, r))

def names(as: Bls()) -> Names(as, as):
  match as:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      ((%Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Sam.fn.refl(f)) : T(Is.there(Fl.Block.find.if(_, Fl.Block{f, w, n, c}, u => Fl.Block.find(rest, f)))); {==}), names.more(rest, Fl.Block{f, w, n, c}, rest, names(rest)))

# the start st of the program, blocks ss of the runtime after it, and the homes qs after ps
def Role.prog(+st: Bls(), +ss: Bls(), +ps: Pts(), +qs: Pts()) -> Fs.Prog:
  Fs.Prog{Cat(st, ss), List.append(&2, Fs.Part, ps, qs)}

def Front(+st: Bls()) -> Bls():
  Cat(Fl.Rt.blocks(), Cat(Fl.Rt.lists(), Con{Fl.Rt.thunk(), st}))

def role.is(+st: Bls(), +ss: Bls(), +ps: Pts(), +qs: Pts()) -> {Cat(Front(st), Wide(ss, Fs.Parts.blocks(ps), Fs.Parts.blocks(qs))) == Fs.Prog.blocks(Role.prog(st, ss, ps, qs)) : Bls()}:
  %parts.app(ps, qs) : {Cat(Front(st), Wide(ss, Fs.Parts.blocks(ps), Fs.Parts.blocks(qs))) == Cat(Front(Cat(st, ss)), _) : Bls()}
  Equal.cong(Bls(), Bls(), x => Cat(Fl.Rt.blocks(), Cat(Fl.Rt.lists(), Con{Fl.Rt.thunk(), x})), Cat(st, Wide(ss, Fs.Parts.blocks(ps), Fs.Parts.blocks(qs))), Cat(Cat(st, ss), Cat(Fs.Parts.blocks(ps), Fs.Parts.blocks(qs))),
    Equal.sym(Bls(), Cat(Cat(st, ss), Cat(Fs.Parts.blocks(ps), Fs.Parts.blocks(qs))), Cat(st, Wide(ss, Fs.Parts.blocks(ps), Fs.Parts.blocks(qs))), K.app.assoc(Fl.Block, st, ss, Cat(Fs.Parts.blocks(ps), Fs.Parts.blocks(qs)))))

def one.found(+f: Nt.Fn, +st: Bls(), +ss: Bls(), +ps: Pts(), +qs: Pts(), +h: All.rt(ss), +n: T(Fs.Parts.are_named(ps))) -> M.Same(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), Fl.Block.find(Fs.Prog.blocks(Role.prog(st, ss, ps, qs)), f)):
  %role.is(st, ss, ps, qs) : M.Same(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), Fl.Block.find(_, f))
  front(Front(st), Fs.Parts.blocks(ps), Wide(ss, Fs.Parts.blocks(ps), Fs.Parts.blocks(qs)), f, wide.of(f, ss, ps, Fs.Parts.blocks(qs), h, n))

def has.all(as: Bls(), +st: Bls(), +ss: Bls(), +ps: Pts(), +qs: Pts(), +h: All.rt(ss), +n: T(Fs.Parts.are_named(ps)), g: Names(as, Fs.Prog.blocks(Fs.Prog{st, ps}))) -> Rc.Has.all(as, Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Prog.blocks(Role.prog(st, ss, ps, qs))):
  match as:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +m, +c}, +rest}:
      (a, r) = g
      (there.eq(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), Fl.Block.find(Fs.Prog.blocks(Role.prog(st, ss, ps, qs)), f), a, one.found(f, st, ss, ps, qs, h, n)), has.all(rest, st, ss, ps, qs, h, n, r))

def has(+st: Bls(), +ss: Bls(), +ps: Pts(), +qs: Pts(), +h: All.rt(ss), +n: T(Fs.Parts.are_named(ps))) -> Rc.Has(Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Prog.blocks(Role.prog(st, ss, ps, qs))):
  has.all(Fs.Prog.blocks(Fs.Prog{st, ps}), st, ss, ps, qs, h, n, names(Fs.Prog.blocks(Fs.Prog{st, ps})))

# What Select makes
# -----------------

def nil.named(+ps: Pts(), n: T(Fs.Parts.are_named(ps))) -> T(Fs.Parts.are_named(Uj.And(ps, Nil{}))):
  %Equal.sym(Pts(), Uj.And(ps, Nil{}), ps, K.app.nil(Fs.Part, ps)) : T(Fs.Parts.are_named(_))
  n

def named.nil(+ps: Pts(), n: T(Fs.Parts.are_named(Uj.And(ps, Nil{})))) -> T(Fs.Parts.are_named(ps)):
  %K.app.nil(Fs.Part, ps) : T(Fs.Parts.are_named(_))
  n

def join.named(~limits: Cfg.Limits, +ps: Pts(), n: T(Fs.Parts.are_named(ps))) -> T(Fs.Parts.are_named(Js.Parts.join(~limits, ps))):
  named.nil(Js.Parts.join(~limits, ps), Uj.new.named(Js.Parts.mid(~limits, ps), Nil{}, Uj.mid.named(~limits, ps, Nil{}, nil.named(ps, n))))

# LAW: a role has each block that Select makes of its source program, whatever stubs ss and homes qs it has more
def a_role_has_the_blocks(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +ss: Bls(), +qs: Pts(), +h: All.rt(ss), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps}))) ->
  Rc.Has(Js.New(~limits, Fs.Prog{st, ps}), Fs.Prog.blocks(Role.prog(Sl.Home.blocks(~limits, st), ss, Js.Parts.join(~limits, ps), qs))):
  has(Sl.Home.blocks(~limits, st), ss, Js.Parts.join(~limits, ps), qs, h, join.named(~limits, ps, Jb.ok.parts(st, ps, Fs.Prog.blocks(Fs.Prog{st, ps}), ok)))

# with the limits of a target, so that the solver sees it
def wasm.has(+st: Bls(), +ps: Pts(), +ss: Bls(), +qs: Pts(), +h: All.rt(ss), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps}))) ->
  Rc.Has(Js.New(~Tune.limits(), Fs.Prog{st, ps}), Fs.Prog.blocks(Role.prog(Sl.Home.blocks(~Tune.limits(), st), ss, Js.Parts.join(~Tune.limits(), ps), qs))):
  a_role_has_the_blocks(~Tune.limits(), st, ps, ss, qs, h, ok)
