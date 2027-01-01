# roles: the function of a helper that finds the cut of a frame is valid
# ======================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../../../Compiler/Native/proofs/limits.bend as Li
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../codec.bend as Cd
import ../cut.bend as Cu
import ../names.bend as Nm
import ../worker.bend as Wo
import ./valid_block.bend as B
import ./valid_need.bend as N

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Parts() -> Data:
  List<&2, Wo.Part>

def Cuts() -> Data:
  List<&2, Cu.Cut>

# the word w and the number of its values are constants
def Const(+w: Nt.Wd) -> Data:
  K.P2(T(Nt.Wd.is_const(w)), T(Nt.Wd.is_const(Nt.Wd.num{Wo.Part.args(w)})))

def Fine(ps: Parts()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Wo.Part{_, w}, rest}:
      K.P2(Const(w), Fine(rest))

def with.pick(b: Bool, +n: U32, +w: Nt.Wd, +more: Parts(), h: Const(w), g: Fine(more)) -> Fine(Bool.pick(Parts(), b, Con{Wo.Part{n, w}, more}, more)):
  match b:
    case True{}:
      (h, g)
    case False{}:
      g

def with.fine(ps: Parts(), +bit: U32, +set: Bool, h: Fine(ps)) -> Fine(Wo.Parts.with(ps, bit, set)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Wo.Part{+n, +w}, +rest} Tuple{a, b}:
      with.pick(Bool.xor(U32.is_eq(U32.and(n, bit), 0), set), n, w, Wo.Parts.with(rest, bit, set), a, with.fine(rest, bit, set, b))

def tests.ok(m: Nat, +bit: U32, ps: Parts(), +fs: B.Funs(), +ds: List<&2, Nat>, +d: Nat, +h: Fine(ps)) -> B.Ok(Wo.Parts.tests(m, bit, ps), 2n, fs, ds, d):
  match m ps h:
    case 0n Nil{} _:
      {==}
    case 0n Con{Wo.Part{+n, +w}, Nil{}} Tuple{Tuple{+a, +c}, _}:
      (B.u32.ok(n, 2n), ((c, (a, {==})), {==}))
    case 1n+_ Nil{} _:
      {==}
    case 1n+_ Con{Wo.Part{+n, +w}, Nil{}} Tuple{Tuple{+a, +c}, _}:
      (B.u32.ok(n, 2n), ((c, (a, {==})), {==}))
    case 0n Con{Wo.Part{_, _}, Con{_, _}} _:
      {==}
    case 1n+(+p) Con{Wo.Part{+n, +w}, Con{+y, +rest}} +h:
      +more = {Con{Wo.Part{n, w}, Con{y, rest}} : Parts()}
      (K.and.i(Nt.Exp.is_valid(Cd.Exp.u32(bit), 2n), True{}, B.u32.ok(bit, 2n), {==}),
        (tests.ok(p, U32.shl(bit), Wo.Parts.with(more, bit, False{}), fs, ds, d, with.fine(more, bit, False{}, h)), tests.ok(p, U32.shl(bit), Wo.Parts.with(more, bit, True{}), fs, ds, d, with.fine(more, bit, True{}, h))))

# Cuts
# ----

# a cut has at most 31 values
def Few(cs: Cuts()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{Cu.Cut{_, +n, _, _}, rest}:
      K.P2(T(Nat.is_le(n, 31n)), Few(rest))

def num.ok(+n: Nat, h: T(Nt.Nat.fits(n))) -> T(Nt.Wd.is_const(Nt.Wd.num{n})):
  %Equal.sym(Bool, Nt.Nat.fits(n), True{}, h) : T(Maybe.is_some(&2, Nt.Wd, Nt.Op.fit(_, Nt.Wd.num{n})))
  {==}

def word.ok(n: Nat, +g: Nt.Fn, +h: T(Nat.is_le(n, 31n))) -> Const(Wo.Part.word(n, g)):
  match n:
    case 0n:
      ({==}, {==})
    case 1n:
      ({==}, {==})
    case 2n+(+m):
      ((%Equal.sym(Bool, Nt.Wd.is_const(Nt.Wd.hdr{2n+m, g}), Nat.is_le(2n+m, Nt.Cell.limit()), Nh.is_const.hdr(2n+m, g)) : T(_); K.le.trans(2n+m, 31n, Nt.Cell.limit(), h, {==})), num.ok(1n+m, Li.fits.le(1n+m, 30n, h, {==})))

def parts.fine(cs: Cuts(), +ns: Nm.Names, h: Few(cs)) -> Fine(Wo.Cuts.parts(cs, ns)):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Cu.Cut{+f, +n, +m, Fl.Block{+g, +w, +k, +c}}, +rest} Tuple{a, b}:
      (word.ok(n, g, a), parts.fine(rest, ns, b))

def Opt(c: Maybe<&2, Cu.Cut>) -> Data:
  match c:
    case None{}:
      Unit
    case Some{Cu.Cut{_, +n, _, _}}:
      T(Nat.is_le(n, 31n))

def opt.when(d: Maybe<&2, Fl.Code>, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +e: Cu.End, h: T(Nat.is_le(n, 31n))) -> Opt(Cu.Cut.when(d, f, n, c, g, e)):
  match d:
    case None{}:
      Unit{}
    case Some{_}:
      h

def opt.of(few: Bool, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +e: Cu.End, +h: {Nat.is_le(n, 31n) == few : Bool}) -> Opt(Cu.Cut.of(few, f, n, c, g, e)):
  match few:
    case False{}:
      Unit{}
    case True{}:
      opt.when(Cu.Code.cut(c, n, [0n], e), f, n, c, g, e, h)

def opt.block(b: Fl.Block, +g: Nt.Fn, +e: Cu.End) -> Opt(Cu.Block.cut(b, g, e)):
  match b:
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      opt.of(Nat.is_le(n, 31n), f, n, c, g, e, {==})
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      Unit{}
    case Fl.Block{+f, Fl.Way.fun{_}, +n, +c}:
      Unit{}
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      Unit{}

def few.add(c: Maybe<&2, Cu.Cut>, +u: Nat, -more: Nat -> Cuts(), h: Opt(c), g: @+v: Nat -> Few(more(v))) -> Few(Cu.Cuts.add(c, u, more)):
  match c h:
    case None{} _:
      g(u)
    case Some{Cu.Cut{+f, +n, +m, +b}} h:
      (h, g(1n+u))

def few.blocks(bs: List<&2, Fl.Block>, +u: Nat, +e: Cu.End) -> Few(Cu.Blocks.cuts(bs, u, e)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      few.add(Cu.Block.cut(b, Nt.Home.fn(Cu.Home.cuts(), u), e), u, v => Cu.Blocks.cuts(rest, v, e), opt.block(b, Nt.Home.fn(Cu.Home.cuts(), u), e), v => few.blocks(rest, v, e))

def few.app(xs: Cuts(), +ys: Cuts(), a: Few(xs), b: Few(ys)) -> Few(List.append(&2, Cu.Cut, xs, ys)):
  match xs a:
    case Nil{} _:
      b
    case Con{Cu.Cut{+f, +n, +m, +c}, +rest} Tuple{h, a}:
      (h, few.app(rest, ys, a, b))

def few.parts(ps: List<&2, Fs.Part>, +u: Nat, +e: Cu.End) -> Few(Cu.Parts.cuts(ps, u, e)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = {Cu.Blocks.cuts(bs, u, e) : Cuts()}
      +w = Nat.add(List.length(&2, Cu.Cut, cs), u)
      few.app(cs, Cu.Parts.cuts(rest, w, e), few.blocks(bs, u, e), few.parts(rest, w, e))

# FACT: the function that finds the cut is valid
def part.ok(+b: Nat, +cs: Cuts(), +ns: Nm.Names, +fs: N.Funs(), +ds: N.Nats(), h: Few(cs)) -> N.Is(Rt.Def(Wo.Code.part(b), 2n, Wo.Parts.tests(24n, 1, Wo.Cuts.parts(cs, ns))), 1n, fs, ds):
  ({==}, B.ok.valid(Wo.Parts.tests(24n, 1, Wo.Cuts.parts(cs, ns)), 2n, fs, ds, 1n, tests.ok(24n, 1, Wo.Cuts.parts(cs, ns), fs, ds, 1n, parts.fine(cs, ns, h))))
