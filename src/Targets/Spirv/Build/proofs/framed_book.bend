# frames in time: the frames of the program of each book
# ======================================================
#
# The laws of the builder say that each frame has a block in its object (../../../../Compiler/Drive/proofs/prog_land.bend). So the
# premise of hoisting holds for each book (Sp.Books.are_framed), and a turn that goes early does what the turn of the program does.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Drive/proofs/prog_land.bend as A
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ./hoist_spec.bend as H
import ./framed_better.bend as Be
import ./framed_spec.bend as Sp
import ./hoist_both.bend as Hb
import ./hoist_run.bend as Hr
import ../../../../Compiler/Drive/proofs/prog_whole.bend as Ph
import ../../../../Compiler/Select/proofs/better.bend as Bt

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

# Objects
# -------

def home.refl(h: Nt.Home, +i: Nat, -b: Bool, w: T(b)) -> T(Bool.or(H.Fn.is_rt(Nt.Home.fn(h, i)), Bool.and(H.Fn.is_of(Nt.Home.fn(h, i), h), b))):
  match h:
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), True{}, Same.home.refl(Nt.Home.def{s, k})) : T(Bool.and(_, b))
      w
    case Nt.Home.rt{}:
      {==}

def waits.holds(b: Fl.Block, +n: Nat, w: T(A.Block.waits(Some{b}, n))) -> T(H.Frame.holds(Some{b}, n)):
  match b:
    case Fl.Block{+f, Fl.Way.frame{}, +m, +c}:
      w
    case Fl.Block{+f, Fl.Way.run{}, +m, +c}:
      {==}
    case Fl.Block{+f, Fl.Way.exp{}, +m, +c}:
      {==}
    case Fl.Block{+f, Fl.Way.fun{+q}, +m, +c}:
      {==}

def name.eq(b: Fl.Block, +f: Nt.Fn, +g: Nt.Fn, h: T(Fl.Block.is_at(b, f)), k: T(Fl.Block.is_at(b, g))) -> {f == g : Nt.Fn}:
  match b:
    case Fl.Block{+x, +w, +n, +c}:
      Equal.trans(Nt.Fn, f, x, g, Equal.sym(Nt.Fn, x, f, Same.fn.eq(x, f, h)), Same.fn.eq(x, g, k))

# a frame that has a block in the home h is of this home
def push.if(z: Bool, +b: Fl.Block, -r: Maybe<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, +n: Nat, +e: {Fl.Block.is_at(b, f) == z : Bool}, o: T(Fl.Block.is_at(b, Nt.Home.fn(h, i))), w: T(A.Block.waits(Fl.Block.find.if(z, b, u => r), n)),
  k: T(A.Block.waits(r, n)) -> T(Bool.or(H.Fn.is_rt(f), Bool.and(H.Fn.is_of(f, h), H.Frame.holds(r, n))))) -> T(Bool.or(H.Fn.is_rt(f), Bool.and(H.Fn.is_of(f, h), H.Frame.holds(Fl.Block.find.if(z, b, u => r), n)))):
  match z:
    case True{}:
      %name.eq(b, Nt.Home.fn(h, i), f, o, e) : T(Bool.or(H.Fn.is_rt(_), Bool.and(H.Fn.is_of(_, h), H.Frame.holds(Some{b}, n))))
      home.refl(h, i, H.Frame.holds(Some{b}, n), waits.holds(b, n, w))
    case False{}:
      k(w)

def push.of(cs: Bls(), +h: Nt.Home, +i: Nat, +f: Nt.Fn, +n: Nat, +o: T(Fs.Blocks.are_of(cs, h, i)), w: T(A.Block.waits(Fl.Block.find(cs, f), n))) -> T(H.Push.is_framed(f, n, h, cs)):
  match cs:
    case Nil{}:
      K.ff(T(H.Push.is_framed(f, n, h, Nil{})), w)
    case Con{+b, +rest}:
      push.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), h, i, f, n, {==}, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o), w,
        z => push.of(rest, h, 1n+i, f, n, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o), z))

def code.of(~limits: Cfg.Limits, c: Fl.Code, +cs: Bls(), +h: Nt.Home, +ds: List<&2, Bk.Def>, +nm: T(Fs.Blocks.are_of(cs, h, 0n)), w: A.Code.land(~limits, c, cs, ds)) -> T(H.Code.is_framed(c, h, cs)):
  match c:
    case Fl.Code.open{_, +d}:
      code.of(~limits, d, cs, h, ds, nm, w)
    case Fl.Code.split{_, _, +d}:
      code.of(~limits, d, cs, h, ds, nm, w)
    case Fl.Code.unpair{_, +d}:
      code.of(~limits, d, cs, h, ds, nm, w)
    case Fl.Code.pair{_, _, +d}:
      code.of(~limits, d, cs, h, ds, nm, w)
    case Fl.Code.data{_, +d}:
      code.of(~limits, d, cs, h, ds, nm, w)
    case Fl.Code.rfl{_, +d}:
      code.of(~limits, d, cs, h, ds, nm, w)
    case Fl.Code.norm{_, +d}:
      code.of(~limits, d, cs, h, ds, nm, w)
    case Fl.Code.op{_, +d}:
      code.of(~limits, d, cs, h, ds, nm, w)
    case Fl.Code.push{+f, +xs, +d}:
      (i, j) = w
      K.and.i(H.Push.is_framed(f, List.length(&2, Fl.Atom, xs), h, cs), H.Code.is_framed(d, h, cs), push.of(cs, h, 0n, f, List.length(&2, Fl.Atom, xs), nm, i), code.of(~limits, d, cs, h, ds, nm, j))
    case Fl.Code.mat{_, _, +x, +y}:
      (i, j) = w
      K.and.i(H.Code.is_framed(x, h, cs), H.Code.is_framed(y, h, cs), code.of(~limits, x, cs, h, ds, nm, i), code.of(~limits, y, cs, h, ds, nm, j))
    case Fl.Code.more{_, +x, +y}:
      (i, j) = w
      K.and.i(H.Code.is_framed(x, h, cs), H.Code.is_framed(y, h, cs), code.of(~limits, x, cs, h, ds, nm, i), code.of(~limits, y, cs, h, ds, nm, j))
    case Fl.Code.num{_, _, +x, +y}:
      (i, j) = w
      K.and.i(H.Code.is_framed(x, h, cs), H.Code.is_framed(y, h, cs), code.of(~limits, x, cs, h, ds, nm, i), code.of(~limits, y, cs, h, ds, nm, j))
    case Fl.Code.test{_, _, _, +x, +y}:
      (i, j) = w
      K.and.i(H.Code.is_framed(x, h, cs), H.Code.is_framed(y, h, cs), code.of(~limits, x, cs, h, ds, nm, i), code.of(~limits, y, cs, h, ds, nm, j))
    case Fl.Code.len{_, +x, +y}:
      (i, j) = w
      K.and.i(H.Code.is_framed(x, h, cs), H.Code.is_framed(y, h, cs), code.of(~limits, x, cs, h, ds, nm, i), code.of(~limits, y, cs, h, ds, nm, j))
    case Fl.Code.at{_, _, _, +x, +y}:
      (i, j) = w
      K.and.i(H.Code.is_framed(x, h, cs), H.Code.is_framed(y, h, cs), code.of(~limits, x, cs, h, ds, nm, i), code.of(~limits, y, cs, h, ds, nm, j))
    case Fl.Code.put{_, _, _, _, +x, +y}:
      (i, j) = w
      K.and.i(H.Code.is_framed(x, h, cs), H.Code.is_framed(y, h, cs), code.of(~limits, x, cs, h, ds, nm, i), code.of(~limits, y, cs, h, ds, nm, j))
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      (i, (l, j)) = w
      K.and.i(H.Code.is_framed(x, h, cs), Bool.and(H.Code.is_framed(o, h, cs), H.Code.is_framed(y, h, cs)), code.of(~limits, x, cs, h, ds, nm, i), K.and.i(H.Code.is_framed(o, h, cs), H.Code.is_framed(y, h, cs), code.of(~limits, o, cs, h, ds, nm, l), code.of(~limits, y, cs, h, ds, nm, j)))
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.jump{_, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def blocks.of(~limits: Cfg.Limits, bs: Bls(), +cs: Bls(), +h: Nt.Home, +ds: List<&2, Bk.Def>, +nm: T(Fs.Blocks.are_of(cs, h, 0n)), w: A.Blocks.land(~limits, bs, cs, ds)) -> T(H.Blocks.are_framed(bs, h, cs)):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{+f, +k, +n, +c}, +rest}:
      (i, j) = w
      K.and.i(H.Code.is_framed(c, h, cs), H.Blocks.are_framed(rest, h, cs), code.of(~limits, c, cs, h, ds, nm, i), blocks.of(~limits, rest, cs, h, ds, nm, j))

def home.of(~limits: Cfg.Limits, +h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> Be.Home(Ph.Home.blocks(~limits, h, n, ds), h):
  +cs = Ph.Home.blocks(~limits, h, n, ds)
  blocks.of(~limits, cs, cs, h, ds, Ph.home.named(~limits, h, n, ds), K.p2.snd(T(Fs.Blocks.are_of(cs, h, 0n)), A.Blocks.land(~limits, cs, cs, ds), Ph.home.good(~limits, h, n, ds)))

# Programs
# --------

def part.of(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +ps: List<&2, Fs.Part>, a: Be.Home(Ph.Side.blocks(~limits, m, s, kn), Nt.Home.def{s, k}), b: T(H.Parts.are_framed(ps))) -> T(H.Parts.are_framed(Bp.Part.con(~limits, m, Nt.Home.def{s, k}, s, kn, ps))):
  match m:
    case Some{+d}:
      +bs = Bp.Def.blocks(~limits, kn, s, d)
      K.and.i(H.Blocks.are_framed(bs, Nt.Home.def{s, k}, bs), H.Parts.are_framed(ps), a, b)
    case None{}:
      b

def parts.of(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> T(H.Parts.are_framed(Ph.Parts.of(~limits, hs, n, ds))):
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.rt{}, +rest}:
      parts.of(~limits, rest, n, ds)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      part.of(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, Bd.Known.of(~limits, n, ds), Ph.Parts.of(~limits, rest, n, ds), home.of(~limits, Nt.Home.def{s, k}, n, ds), parts.of(~limits, rest, n, ds))

def start.of(g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>) -> Be.Home(Ph.Start.of(g, ns), Nt.Home.rt{}):
  match g:
    case None{}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case Some{Nv.Sig.fun{+m}}:
      {==}

def raw(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> T(H.Prog.is_framed(Bp.Book.prog(~limits, n, ds, hs))):
  +st = Ph.Start.of(Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), Nv.Sigs.of(ds)), Ph.Start.infos(~limits, ds))
  K.and.i(H.Blocks.are_framed(st, Nt.Home.rt{}, st), H.Parts.are_framed(Ph.Parts.of(~limits, hs, n, ds)), start.of(Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), Nv.Sigs.of(ds)), Ph.Start.infos(~limits, ds)), parts.of(~limits, hs, n, ds))

def framed(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> T(H.Prog.is_framed(J.Prog.join(~limits, Bp.Book.prog(~limits, n, ds, hs)))):
  Be.prog(~limits, Bp.Book.prog(~limits, n, ds, hs), raw(~limits, n, ds, hs))

# LAW: each program of a book: its frames are of their own homes and get the values that their blocks take
def books(~limits: Cfg.Limits) -> Sp.Books.are_framed(~limits):
  +n => +ds => +hs => framed(~limits, n, ds, hs)

# LAW: a turn of the program of a book with both versions of its blocks, with any choice in each step, does what the program does
def follow(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +few: T(Hb.Prog.is_small(J.Prog.join(~limits, Bp.Book.prog(~limits, n, ds, hs)))),
  +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +gos: List<&2, Bool>) ->
  Hb.Follows(J.Prog.join(~limits, Bp.Book.prog(~limits, n, ds, hs)), 0n, List.length(&2, Bool, gos), Fs.Turn.start(k, i), Hb.Run(gos, J.Prog.join(~limits, Bp.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, i)})):
  +p = J.Prog.join(~limits, Bp.Book.prog(~limits, n, ds, hs))
  Hr.turns()(p, Bt.ok(~limits, Bp.Book.prog(~limits, n, ds, hs), Ph.law.of(~limits, n, ds, small, hs, ok)), framed(~limits, n, ds, hs), few, k, i, gos)
