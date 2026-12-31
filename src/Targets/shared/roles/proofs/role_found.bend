# The function of a block is in the role
# ======================================
#
# FACT work: a helper has the function of each block of its program in Flow, but for the hook (Got of Select/proofs/found.bend). Three things differ
# from what Select makes of that program: the functions of the collector, the own functions of the role after the start, and the function of the hook.
# whole: the same for any role.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../../../Compiler/Select/proofs/found.bend as Fd
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../Pair/tuning.bend as Tu
import ../../../Spirv/tuning.bend as Tuns
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ../names.bend as Nm
import ../worker.bend as Wo
import ./collect_work.bend as Cw
import ./cut_ok.bend as Ck
import ./role_fine.bend as Rf
import ./role_has.bend as Rh
import ./valid_base.bend as Ba
import ./valid_hook.bend as Vh
import ./valid_role.bend as R
import ./valid_work.bend as Vw

def Funs() -> Data:
  List<&2, Nt.Fun>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def MF() -> Data:
  Maybe<&2, Nt.Fun>

def MB() -> Data:
  Maybe<&2, Fl.Block>

def Cat(+as: Funs(), +bs: Funs()) -> Funs():
  List.append(&2, Nt.Fun, as, bs)

def Else(+a: MF(), +b: MF()) -> MF():
  Maybe.or(&2, Nt.Fun, a, b)

# One after the other
# -------------------

def or.assoc(a: MF(), +b: MF(), +c: MF()) -> {Else(Else(a, b), c) == Else(a, Else(b, c)) : MF()}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      {==}

def or.none(a: MF()) -> {Else(a, None{}) == a : MF()}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      {==}

def no.l(a: MB(), +b: MB(), e: {Maybe.or(&2, Fl.Block, a, b) == None{} : MB()}) -> {a == None{} : MB()}:
  match a:
    case Some{+x}:
      K.none.some(Fl.Block, {Some{x} == None{} : MB()}, x, Equal.sym(MB(), Some{x}, None{}, e))
    case None{}:
      {==}

def no.r(a: MB(), +b: MB(), e: {Maybe.or(&2, Fl.Block, a, b) == None{} : MB()}) -> {b == None{} : MB()}:
  match a:
    case Some{+x}:
      K.none.some(Fl.Block, {b == None{} : MB()}, x, Equal.sym(MB(), Some{x}, None{}, e))
    case None{}:
      e

# homes that have no block f have no function f
def homes.none(ps: Pts(), +f: Nt.Fn, +e: {Fl.Block.find(Fs.Parts.blocks(ps), f) == None{} : MB()}) -> {Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f) == None{} : MF()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +r}:
      +zb = Fs.Parts.blocks(r)
      +yf = Nt.Parts.funs(Raw.Parts.sel(r))
      +e2 = {(%Fi.block.app(bs, zb, f) : {_ == None{} : MB()}; e) : {Maybe.or(&2, Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(zb, f)) == None{} : MB()}}
      %Equal.sym(MF(), Nt.Fun.find(Cat(Sl.Blocks.sel(bs), yf), f), Else(Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(yf, f)), Fi.fun.app(Sl.Blocks.sel(bs), yf, f)) : {_ == None{} : MF()}
      %Equal.sym(MF(), Nt.Fun.find(Sl.Blocks.sel(bs), f), None{}, Fd.part.none(bs, f, no.l(Fl.Block.find(bs, f), Fl.Block.find(zb, f), e2))) : {Else(_, Nt.Fun.find(yf, f)) == None{} : MF()}
      homes.none(r, f, no.r(Fl.Block.find(bs, f), Fl.Block.find(zb, f), e2))

# The own functions of the role
# -----------------------------

# they have numbers, so no def is one of them
def own.none(gs: Funs(), +u: Nat, +s: Nt.Side, +k: List<&2, Word(8n)>, +i: Nat, n: R.Numbers(gs, u)) -> {Nt.Fun.find(gs, Nt.Fn.def{s, k, i}) == None{} : MF()}:
  match gs n:
    case Nil{} _:
      {==}
    case Con{Nt.Fun{+f, +m, +c}, +r} Tuple{e, w}:
      %Equal.sym(Nt.Fn, f, Nt.Fn.rt{u}, e) : {Nt.Fun.find(Con{Nt.Fun{_, m, c}, r}, Nt.Fn.def{s, k, i}) == None{} : MF()}
      own.none(r, 1n+u, s, k, i, w)

# the role has gl after the functions ss of the start, and hs in place of h1
def Alike(+r: Funs(), +ss: Funs(), +gl: Funs(), +h1: Funs(), +hs: Funs(), +f: Nt.Fn) -> Data:
  {Nt.Fun.find(Cat(Cat(r, Cat(ss, gl)), hs), f) == Nt.Fun.find(Cat(Cat(r, ss), h1), f) : MF()}

def two(+a: Funs(), +b: Funs(), +c: Funs(), +f: Nt.Fn) -> {Nt.Fun.find(Cat(Cat(a, b), c), f) == Else(Else(Nt.Fun.find(a, f), Nt.Fun.find(b, f)), Nt.Fun.find(c, f)) : MF()}:
  %Equal.sym(MF(), Nt.Fun.find(Cat(Cat(a, b), c), f), Else(Nt.Fun.find(Cat(a, b), f), Nt.Fun.find(c, f)), Fi.fun.app(Cat(a, b), c, f)) : {_ == Else(Else(Nt.Fun.find(a, f), Nt.Fun.find(b, f)), Nt.Fun.find(c, f)) : MF()}
  Equal.cong(MF(), MF(), m => Else(m, Nt.Fun.find(c, f)), Nt.Fun.find(Cat(a, b), f), Else(Nt.Fun.find(a, f), Nt.Fun.find(b, f)), Fi.fun.app(a, b, f))

def three(+r: Funs(), +ss: Funs(), +gl: Funs(), +hs: Funs(), +f: Nt.Fn) -> {Nt.Fun.find(Cat(Cat(r, Cat(ss, gl)), hs), f) == Else(Else(Nt.Fun.find(r, f), Else(Nt.Fun.find(ss, f), Nt.Fun.find(gl, f))), Nt.Fun.find(hs, f)) : MF()}:
  Equal.trans(MF(), Nt.Fun.find(Cat(Cat(r, Cat(ss, gl)), hs), f), Else(Else(Nt.Fun.find(r, f), Nt.Fun.find(Cat(ss, gl), f)), Nt.Fun.find(hs, f)), Else(Else(Nt.Fun.find(r, f), Else(Nt.Fun.find(ss, f), Nt.Fun.find(gl, f))), Nt.Fun.find(hs, f)), two(r, Cat(ss, gl), hs, f),
    Equal.cong(MF(), MF(), m => Else(Else(Nt.Fun.find(r, f), m), Nt.Fun.find(hs, f)), Nt.Fun.find(Cat(ss, gl), f), Else(Nt.Fun.find(ss, f), Nt.Fun.find(gl, f)), Fi.fun.app(ss, gl, f)))

# for the name of a def
def same.def(+r: Funs(), +ss: Funs(), +gl: Funs(), +h1: Funs(), +hs: Funs(), +f: Nt.Fn, +eg: {Nt.Fun.find(gl, f) == None{} : MF()}, +eh: {Nt.Fun.find(hs, f) == Nt.Fun.find(h1, f) : MF()}) -> Alike(r, ss, gl, h1, hs, f):
  %Equal.sym(MF(), Nt.Fun.find(Cat(Cat(r, Cat(ss, gl)), hs), f), Else(Else(Nt.Fun.find(r, f), Else(Nt.Fun.find(ss, f), Nt.Fun.find(gl, f))), Nt.Fun.find(hs, f)), three(r, ss, gl, hs, f)) : {_ == Nt.Fun.find(Cat(Cat(r, ss), h1), f) : MF()}
  %Equal.sym(MF(), Nt.Fun.find(Cat(Cat(r, ss), h1), f), Else(Else(Nt.Fun.find(r, f), Nt.Fun.find(ss, f)), Nt.Fun.find(h1, f)), two(r, ss, h1, f)) : {Else(Else(Nt.Fun.find(r, f), Else(Nt.Fun.find(ss, f), Nt.Fun.find(gl, f))), Nt.Fun.find(hs, f)) == _ : MF()}
  %Equal.sym(MF(), Nt.Fun.find(gl, f), None{}, eg) : {Else(Else(Nt.Fun.find(r, f), Else(Nt.Fun.find(ss, f), _)), Nt.Fun.find(hs, f)) == Else(Else(Nt.Fun.find(r, f), Nt.Fun.find(ss, f)), Nt.Fun.find(h1, f)) : MF()}
  %Equal.sym(MF(), Else(Nt.Fun.find(ss, f), None{}), Nt.Fun.find(ss, f), or.none(Nt.Fun.find(ss, f))) : {Else(Else(Nt.Fun.find(r, f), _), Nt.Fun.find(hs, f)) == Else(Else(Nt.Fun.find(r, f), Nt.Fun.find(ss, f)), Nt.Fun.find(h1, f)) : MF()}
  Equal.cong(MF(), MF(), m => Else(Else(Nt.Fun.find(r, f), Nt.Fun.find(ss, f)), m), Nt.Fun.find(hs, f), Nt.Fun.find(h1, f), eh)

def some.first(a: MF(), b: MF(), +c: MF(), +d: MF(), +g: Nt.Fun, e: {Else(Else(a, b), None{}) == Some{g} : MF()}) -> {Else(Else(a, Else(b, c)), d) == Some{g} : MF()}:
  match a b:
    case Some{+x} _:
      e
    case None{} Some{+x}:
      e
    case None{} None{}:
      K.none.some(Nt.Fun, {Else(c, d) == Some{g} : MF()}, g, e)

# for a number: no home has it, so it is in the runtime or in the start
def same.rt(+r: Funs(), +ss: Funs(), +gl: Funs(), +h1: Funs(), +hs: Funs(), +f: Nt.Fn, +g: Nt.Fun, +e1: {Nt.Fun.find(h1, f) == None{} : MF()}, +e: {Nt.Fun.find(Cat(Cat(r, ss), h1), f) == Some{g} : MF()}) -> {Nt.Fun.find(Cat(Cat(r, Cat(ss, gl)), hs), f) == Some{g} : MF()}:
  %Equal.sym(MF(), Nt.Fun.find(Cat(Cat(r, Cat(ss, gl)), hs), f), Else(Else(Nt.Fun.find(r, f), Else(Nt.Fun.find(ss, f), Nt.Fun.find(gl, f))), Nt.Fun.find(hs, f)), three(r, ss, gl, hs, f)) : {_ == Some{g} : MF()}
  some.first(Nt.Fun.find(r, f), Nt.Fun.find(ss, f), Nt.Fun.find(gl, f), Nt.Fun.find(hs, f), g,
    (%e1 : {Else(Else(Nt.Fun.find(r, f), Nt.Fun.find(ss, f)), _) == Some{g} : MF()}; %two(r, ss, h1, f) : {_ == Some{g} : MF()}; e))

# The homes
# ---------

def find.one(z: Bool, +d: Nt.Fun, +f: Nt.Fn, e: {Nt.Fun.is_at(d, f) == z : Bool}, no: {z == False{} : Bool}) -> {Nt.Fun.find([d], f) == None{} : MF()}:
  match z:
    case True{}:
      K.ft({Nt.Fun.find([d], f) == None{} : MF()}, no)
    case False{}:
      %Equal.sym(Bool, Nt.Fun.is_at(d, f), False{}, e) : {Nt.Fun.find.if(_, d, u => None{}) == None{} : MF()}
      {==}

def turned(z: Bool, +f: Nt.Fn, +g: Nt.Fn, e: {Nt.Fn.is_eq(g, f) == z : Bool}, +no: {Nt.Fn.is_eq(f, g) == False{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +q = Same.fn.eq(g, f, e)
      +n2 = {(%q : {Nt.Fn.is_eq(f, _) == False{} : Bool}; no) : {Nt.Fn.is_eq(f, f) == False{} : Bool}}
      Equal.trans(Bool, True{}, Nt.Fn.is_eq(f, f), False{}, Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Same.fn.refl(f)), n2)

# the hook, as Select makes it of its block and as the role has it
def hook.sel(+f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}) -> {Nt.Fun.find(Sl.Blocks.sel([Vh.Hook.block(Cu.End.call{})]), f) == None{} : MF()}:
  +b = Vh.Hook.block(Cu.End.call{})
  find.one(Nt.Fun.is_at(Sl.Block.fun(b), f), Sl.Block.fun(b), f, {==}, Equal.trans(Bool, Nt.Fun.is_at(Sl.Block.fun(b), f), Fl.Block.is_at(b, f), False{}, Fi.block.at(b, f), no))

def reply.none(+b: Nat, +f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}) -> {Nt.Fun.find([Wo.Fun.reply(b, Tu.pays())], f) == None{} : MF()}:
  +d = Wo.Fun.reply(b, Tu.pays())
  find.one(Nt.Fun.is_at(d, f), d, f, {==}, no)

# the last two homes: the cuts, and the hook as Select makes it or as the role has it
def Tail(+cs: Bls(), +yf: Nt.Fun) -> List<&2, Nt.Part>:
  [Nt.Part{Cu.Home.cuts(), Sl.Blocks.sel(cs)}, Nt.Part{Cu.Home.hook(), [yf]}]

def tail.same(+cs: Bls(), +yf: Nt.Fun, +f: Nt.Fn, +h1: {Nt.Fun.find([yf], f) == None{} : MF()}, +h2: {Nt.Fun.find(Sl.Blocks.sel([Vh.Hook.block(Cu.End.call{})]), f) == None{} : MF()}) ->
  {Nt.Fun.find(Nt.Parts.funs(Tail(cs, yf)), f) == Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(Ck.Own(cs, [Vh.Hook.block(Cu.End.call{})]))), f) : MF()}:
  +a = Sl.Blocks.sel(cs)
  +b = Sl.Blocks.sel([Vh.Hook.block(Cu.End.call{})])
  Equal.trans(MF(), Nt.Fun.find(Cat(a, [yf]), f), Else(Nt.Fun.find(a, f), None{}), Nt.Fun.find(Cat(a, b), f),
    Equal.trans(MF(), Nt.Fun.find(Cat(a, [yf]), f), Else(Nt.Fun.find(a, f), Nt.Fun.find([yf], f)), Else(Nt.Fun.find(a, f), None{}), Fi.fun.app(a, [yf], f), Equal.cong(MF(), MF(), m => Else(Nt.Fun.find(a, f), m), Nt.Fun.find([yf], f), None{}, h1)),
    Equal.sym(MF(), Nt.Fun.find(Cat(a, b), f), Else(Nt.Fun.find(a, f), None{}), Equal.trans(MF(), Nt.Fun.find(Cat(a, b), f), Else(Nt.Fun.find(a, f), Nt.Fun.find(b, f)), Else(Nt.Fun.find(a, f), None{}), Fi.fun.app(a, b, f), Equal.cong(MF(), MF(), m => Else(Nt.Fun.find(a, f), m), Nt.Fun.find(b, f), None{}, h2))))

# the homes of the program before them are the same
def homes.same(~limits: Cfg.Limits, ps: Pts(), +qs: List<&2, Nt.Part>, +os: Pts(), +f: Nt.Fn, +e: {Nt.Fun.find(Nt.Parts.funs(qs), f) == Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(os)), f) : MF()}) ->
  {Nt.Fun.find(Nt.Parts.funs(List.append(&2, Nt.Part, Cu.Parts.funs(~limits, ps), qs)), f) == Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(List.append(&2, Fs.Part, J.Parts.join(~limits, ps), os))), f) : MF()}:
  match ps:
    case Nil{}:
      e
    case Con{Fs.Part{+h, +bs}, +r}:
      +a = Sl.Home.funs(~limits, bs)
      +x = Nt.Parts.funs(List.append(&2, Nt.Part, Cu.Parts.funs(~limits, r), qs))
      +y = Nt.Parts.funs(Raw.Parts.sel(List.append(&2, Fs.Part, J.Parts.join(~limits, r), os)))
      Equal.trans(MF(), Nt.Fun.find(Cat(a, x), f), Else(Nt.Fun.find(a, f), Nt.Fun.find(x, f)), Nt.Fun.find(Cat(a, y), f), Fi.fun.app(a, x, f),
        Equal.trans(MF(), Else(Nt.Fun.find(a, f), Nt.Fun.find(x, f)), Else(Nt.Fun.find(a, f), Nt.Fun.find(y, f)), Nt.Fun.find(Cat(a, y), f), Equal.cong(MF(), MF(), m => Else(Nt.Fun.find(a, f), m), Nt.Fun.find(x, f), Nt.Fun.find(y, f), homes.same(~limits, r, qs, os, f, e)),
          Equal.sym(MF(), Nt.Fun.find(Cat(a, y), f), Else(Nt.Fun.find(a, f), Nt.Fun.find(y, f)), Fi.fun.app(a, y, f))))

# Any role
# --------

def got.def(+all: Bls(), +r: Funs(), +ss: Funs(), +gl: Funs(), +h1: Funs(), +hs: Funs(), +f: Nt.Fn, +x: Fl.Block, +e: Alike(r, ss, gl, h1, hs, f), g: Fd.Got(all, Nt.Fun.find(Cat(Cat(r, ss), h1), f), x)) -> Fd.Got(all, Nt.Fun.find(Cat(Cat(r, Cat(ss, gl)), hs), f), x):
  %Equal.sym(MF(), Nt.Fun.find(Cat(Cat(r, Cat(ss, gl)), hs), f), Nt.Fun.find(Cat(Cat(r, ss), h1), f), e) : Fd.Got(all, _, x)
  g

def got.rt(+all: Bls(), +r: Funs(), +ss: Funs(), +gl: Funs(), +h1: Funs(), +hs: Funs(), +f: Nt.Fn, +x: Fl.Block, +e1: {Nt.Fun.find(h1, f) == None{} : MF()}, g: Fd.Got(all, Nt.Fun.find(Cat(Cat(r, ss), h1), f), x)) -> Fd.Got(all, Nt.Fun.find(Cat(Cat(r, Cat(ss, gl)), hs), f), x):
  (+w, (+e, i)) = g
  (w, (same.rt(r, ss, gl, h1, hs, f, w, e1, e), i))

# FACT: st, ps: the blocks of the role in Flow. r: its functions of the runtime, gl: its own ones with the numbers from u on, hs: those of its homes
def whole(+r: Funs(), +allr: Fi.All.in(Fi.Prog.rt(), r), no: @+u: Nt.Fn -> @+h: Fi.T(Fi.Fn.is_own(u)) -> {Nt.Fun.find(r, u) == None{} : MF()}, +st: Bls(), +ps: Pts(), +a: Fi.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Fi.T(Fs.Parts.are_named(ps)),
  +gl: Funs(), +u: Nat, +nu: R.Numbers(gl, u), +hs: Funs(), f: Nt.Fn, +eh: {Nt.Fun.find(hs, f) == Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f) : MF()}, +x: Fl.Block, +g: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{x} : MB()}) ->
  Fd.Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(Cat(Cat(r, Cat(Sl.Blocks.sel(st), gl)), hs), f), x):
  match f:
    case Nt.Fn.def{+s, +k, +i}:
      +f0 = {Nt.Fn.def{s, k, i} : Nt.Fn}
      got.def(Fs.Prog.blocks(Fs.Prog{st, ps}), r, Sl.Blocks.sel(st), gl, Nt.Parts.funs(Raw.Parts.sel(ps)), hs, f0, x, same.def(r, Sl.Blocks.sel(st), gl, Nt.Parts.funs(Raw.Parts.sel(ps)), hs, f0, own.none(gl, u, s, k, i, nu), eh), Fd.found.gen(r, allr, no, st, ps, a, n, f0, x, g))
    case Nt.Fn.rt{+i}:
      +f0 = {Nt.Fn.rt{i} : Nt.Fn}
      got.rt(Fs.Prog.blocks(Fs.Prog{st, ps}), r, Sl.Blocks.sel(st), gl, Nt.Parts.funs(Raw.Parts.sel(ps)), hs, f0, x, homes.none(ps, f0, Rh.parts.none(ps, i, n)), Fd.found.gen(r, allr, no, st, ps, a, n, f0, x, g))

# A helper
# --------

def work.in(+b: Nat, +y: Rt.Layout) -> Fi.All.in(Fi.Prog.rt(), Cw.Funs(b, y)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))

def work.none.of(+j: Nat, +b: Nat, +y: Rt.Layout) -> {Nt.Fun.find(Cw.Funs(b, y), Nt.Fn.rt{Nat.add(Nu.n127(), j)}) == None{} : MF()}:
  {==}

def work.none(f: Nt.Fn, +b: Nat, +y: Rt.Layout, h: Fi.T(Fi.Fn.is_own(f))) -> {Nt.Fun.find(Cw.Funs(b, y), f) == None{} : MF()}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      %K.le.sub(Nu.n127(), u, h) : {Nt.Fun.find(Cw.Funs(b, y), Nt.Fn.rt{_}) == None{} : MF()}
      work.none.of(Nat.sub(u, Nu.n127()), b, y)

# what Prog.worker gives has the functions of its block x
def Has(~memory: Rt.Layout, +all: Bls(), +f: Nt.Fn, +x: Fl.Block, +src: Rup.Source) -> Data:
  Fd.Got(all, Nt.Fun.find(Rf.Src.funs(~memory, src), f), x)

def work.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +b: Nat, +ns: Nm.Names, +a: Fi.T(Fs.Blocks.are_of(Sl.Home.blocks(~limits, st), Nt.Home.rt{}, Fs.Prog.start())), +n: Fi.T(Fs.Parts.are_named(Rf.Homes(~limits, ps, Cu.End.call{}))),
  +f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +x: Fl.Block, +g: {Fl.Block.find(Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.call{})), f) == Some{x} : MB()}) ->
  Has(~memory, Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.call{})), f, x, Vw.Source(~memory, ~limits, Sl.Home.funs(~limits, st), ps, b, ns)):
  +cs = Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.call{}))
  +yf = Wo.Fun.reply(b, Tu.pays())
  +os = Ck.Own(cs, [Vh.Hook.block(Cu.End.call{})])
  whole(Cw.Funs(b, memory), work.in(b, memory), +u => +h => work.none(u, b, memory, h), Sl.Home.blocks(~limits, st), Rf.Homes(~limits, ps, Cu.End.call{}), a, n, Vw.Gl(b, memory, ns, Vw.Qs(ps, ns)), b, Vw.numbers(b, memory, ns, Vw.Qs(ps, ns)), Nt.Parts.funs(Vw.Hs(~limits, ps, b)), f,
    homes.same(~limits, ps, Tail(cs, yf), os, f, tail.same(cs, yf, f, reply.none(b, f, no), hook.sel(f, no))), x, g)

def work.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +b: Nat, +ns: Nm.Names, few: Bool, +src: Rup.Source, e: {Wo.Worker.with(~memory, ~limits, ~Tu.pays(), Sl.Home.funs(~limits, st), ps, b, ns, few) == Some{src} : Maybe<&2, Rup.Source>},
  +a: Fi.T(Fs.Blocks.are_of(Sl.Home.blocks(~limits, st), Nt.Home.rt{}, Fs.Prog.start())), +n: Fi.T(Fs.Parts.are_named(Rf.Homes(~limits, ps, Cu.End.call{}))), +f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +x: Fl.Block,
  +g: {Fl.Block.find(Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.call{})), f) == Some{x} : MB()}) -> Has(~memory, Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.call{})), f, x, src):
  match few e:
    case True{} e:
      Rf.src.some(Vw.Source(~memory, ~limits, Sl.Home.funs(~limits, st), ps, b, ns), src, r => Has(~memory, Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.call{})), f, x, r), e, work.of(~memory, ~limits, st, ps, b, ns, a, n, f, no, x, g))
    case False{} e:
      K.none.some(Rup.Source, Has(~memory, Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.call{})), f, x, src), src, e)

# FACT: a helper has the function of the block x under its name f, but for the hook
def work(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +src: Rup.Source, e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +ok: Fi.T(Fs.Prog.is_ok(Rf.Flow(~limits, p, Cu.End.call{}))),
  +f: Nt.Fn, +no: {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}, +x: Fl.Block, +g: {Fl.Block.find(Fs.Prog.blocks(Rf.Flow(~limits, p, Cu.End.call{})), f) == Some{x} : MB()}) -> Has(~memory, Fs.Prog.blocks(Rf.Flow(~limits, p, Cu.End.call{})), f, x, src):
  match p e:
    case Fs.Prog{+st, +ps} e:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      +s2 = Sl.Home.blocks(~limits, st)
      +p2 = Rf.Homes(~limits, ps, Cu.End.call{})
      +B = {J.Raw(Fs.Prog{s2, p2}) : Bls()}
      work.with(~memory, ~limits, st, ps, Ba.At(ss), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, e, Jb.ok.start(s2, p2, B, ok), Jb.ok.parts(s2, p2, B, ok), f, turned(Nt.Fn.is_eq(Cu.Hook.fn(), f), f, Cu.Hook.fn(), {==}, no), x, g)

# with the numbers of the targets, so that the solver sees them
def wasm(+p: Fs.Prog, +src: Rup.Source, +e: {Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +ok: Fi.T(Fs.Prog.is_ok(Rf.Flow(~Tune.limits(), p, Cu.End.call{}))),
  +f: Nt.Fn, +no: {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}, +x: Fl.Block, +g: {Fl.Block.find(Fs.Prog.blocks(Rf.Flow(~Tune.limits(), p, Cu.End.call{})), f) == Some{x} : MB()}) -> Has(~Tune.layout(), Fs.Prog.blocks(Rf.Flow(~Tune.limits(), p, Cu.End.call{})), f, x, src):
  work(~Tune.layout(), ~Tune.limits(), p, src, e, ok, f, no, x, g)

def spirv(+p: Fs.Prog, +src: Rup.Source, +e: {Wo.Prog.worker(~Tuns.layout(), ~Tuns.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +ok: Fi.T(Fs.Prog.is_ok(Rf.Flow(~Tuns.limits(), p, Cu.End.call{}))),
  +f: Nt.Fn, +no: {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}, +x: Fl.Block, +g: {Fl.Block.find(Fs.Prog.blocks(Rf.Flow(~Tuns.limits(), p, Cu.End.call{})), f) == Some{x} : MB()}) -> Has(~Tuns.layout(), Fs.Prog.blocks(Rf.Flow(~Tuns.limits(), p, Cu.End.call{})), f, x, src):
  work(~Tuns.layout(), ~Tuns.limits(), p, src, e, ok, f, no, x, g)
