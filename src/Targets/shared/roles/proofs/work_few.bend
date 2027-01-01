# roles: how much a call of the program has and asks for
# ======================================================
#
# The law of a function that asks for room (work_room.bend) wants few words. A call that does not go wrong has at most 40: a block takes at most 39
# values from a jump (Fl.Way.fits, which Fs.Prog.is_ok asks for), and one word is for the frames. What it asks for is in Fs.Room.most.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_words.bend as Sw
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../worker.bend as Wo

def Few(+c: Ss.Call) -> Data:
  Gc.Lt(Gc.Tree.count(Ss.Call.trees(c)), Wo.Words.most())

# Flow goes wrong at c, or c has few words
def Fits(+bs: List<&2, Fl.Block>, +c: Ss.Call) -> Data:
  Gc.Alt({Ss.Call.step(bs, c) == Fl.Step.wrong{} : Fl.Step}, Few(c))

def append.count(xs: Gc.Tree, +z: Gc.Tree) -> {Gc.Tree.count(Re.Trees.append(xs, Gc.Tree.con{z, Gc.Tree.nil{}})) == 1n+Gc.Tree.count(xs) : Nat}:
  match xs:
    case Gc.Tree.con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{z, Gc.Tree.nil{}})), 1n+Gc.Tree.count(rest), append.count(rest, z))
    case Gc.Tree.nil{}:
      {==}
    case Gc.Tree.leaf{_}:
      {==}
    case Gc.Tree.cell{_, _, _}:
      {==}

# from a jump
def Run.is(w: Fl.Way) -> Bool:
  match w:
    case Fl.Way.fun{_}:
      False{}
    case _:
      True{}

def few.len(+n: Nat, +k: Nat, +e: {k == 1n+n : Nat}, +h: Gc.Le(n, 39n)) -> Gc.Lt(k, 41n):
  %Equal.sym(Nat, k, 1n+n, e) : Gc.Lt(_, 41n)
  K.le.lt(1n+n, 41n, h)

def fits.way(+f: Nt.Fn, +n: Nat, +c: Fl.Code, +m: U32, h: Ss.T(Fl.Block.fits(Fl.Block{f, Fl.Way.run{}, n, c}, m))) -> Gc.Le(n, 39n):
  K.and.l(Fl.Way.fits(Fl.Way.run{}, n), Fl.Code.fits(c, U32.to_nat(m)), h)

def found.fits(-b: Fl.Block, -f: Nt.Fn, -m: U32, h: Fd.Found(b, f, m)) -> Ss.T(Fl.Block.fits(b, m)):
  (a, _) = h
  a

def run.few(+bs: List<&2, Fl.Block>, +m: U32, +fit: Ss.T(Fd.Fit(bs, m)), +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), h: Fd.View(Fl.Way.run{}, Fl.Block.find(bs, f), vs, fs)) -> Fits(bs, Ss.Call.block{f, Fl.Way.run{}, vs, fs}):
  match h:
    case Inl{+e}:
      Inl{e}
    case Inr{Inl{Tuple{+d, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}}}}:
      K.ft(Fits(bs, Ss.Call.block{f, Fl.Way.run{}, vs, fs}), Equal.cong(Fl.Way, Bool, w => Run.is(w), Fl.Way.run{}, Fl.Way.fun{d}, e))
    case Inr{Inr{Tuple{+f0, Tuple{+c, Tuple{+e, _}}}}}:
      +n = Fl.Val.length(vs)
      +xs = Re.Val.tree(vs, True{})
      Inr{few.len(n, Gc.Tree.count(Re.Trees.append(xs, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}})),
        Equal.trans(Nat, Gc.Tree.count(Re.Trees.append(xs, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}})), 1n+Gc.Tree.count(xs), 1n+n, append.count(xs, Re.Frames.tree(fs)), Equal.cong(Nat, Nat, x => 1n+x, Gc.Tree.count(xs), n, Sw.count(vs, Re.Place.held{}, good, {==}))),
        fits.way(f0, n, c, m, found.fits(Fl.Block{f0, Fl.Way.run{}, n, c}, f, m, Fd.found(bs, f, Fl.Block{f0, Fl.Way.run{}, n, c}, m, fit, e))))}

# in any way
def block.few(+bs: List<&2, Fl.Block>, +m: U32, +fit: Ss.T(Fd.Fit(bs, m)), +f: Nt.Fn, w: Fl.Way, vs: Fl.Val, +fs: List<&2, Fl.Frame>, good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> Fits(bs, Ss.Call.block{f, w, vs, fs}):
  match w vs good:
    case Fl.Way.run{} +vs +good:
      run.few(bs, m, fit, f, vs, fs, good, Fd.view(Fl.Way.run{}, Fl.Block.find(bs, f), vs, fs))
    case Fl.Way.fun{True{}} Fl.Val.lab{_} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.rfl{} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.opq{} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.tup{_, _, _} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.ctor{_, _} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.nat{_} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.u32{_} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.word{_, _} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.odd{_} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.fun{_, _} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.exp{_, _} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.nil{} _:
      Inr{{==}}
    case Fl.Way.fun{True{}} Fl.Val.con{_, _} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.lab{_} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.rfl{} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.opq{} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.tup{_, _, _} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.ctor{_, _} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.nat{_} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.u32{_} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.word{_, _} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.odd{_} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.fun{_, _} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.exp{_, _} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.nil{} _:
      Inr{{==}}
    case Fl.Way.fun{False{}} Fl.Val.con{_, _} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.lab{_} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.rfl{} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.opq{} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.tup{_, _, _} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.ctor{_, _} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.nat{_} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.u32{_} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.word{_, _} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.odd{_} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.fun{_, _} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.exp{_, _} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.nil{} _:
      Inr{{==}}
    case Fl.Way.frame{} Fl.Val.con{_, _} _:
      Inr{{==}}
    case Fl.Way.exp{} _ _:
      Inr{{==}}

def held.good(+w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, h: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs))) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  K.and.r(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), h))

def call.few(+bs: List<&2, Fl.Block>, +m: U32, +fit: Ss.T(Fd.Fit(bs, m)), c: Ss.Call, good: Ss.T(Ss.Call.is_good(c))) -> Fits(bs, c):
  match c good:
    case Ss.Call.done{_} _:
      Inr{{==}}
    case Ss.Call.block{+f, +w, +vs, +fs} good:
      block.few(bs, m, fit, f, w, vs, fs, held.good(w, vs, fs, good))
    case Ss.Call.eval{_, _} _:
      Inr{{==}}
    case Ss.Call.apply{_, _, _, _} _:
      Inr{{==}}
    case Ss.Call.call{_, _, _, _, _} _:
      Inr{{==}}

# LEMMA: a call of the program goes wrong, or it has as few words as a helper can keep
def few(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c))) -> Fits(Ss.Fix.bs(x), c):
  match x fine:
    case Ss.Fix{+y, +q, +max, +st, +ps} +fine:
      call.few(Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Room.most(), Bk.fine.fit(y, q, max, st, ps, fine), c, good)

# What it asks for
# ----------------

def find.asks(+bs: List<&2, Fl.Block>, +m: U32, +fit: Ss.T(Fd.Fit(bs, m)), +f: Nt.Fn, b: Maybe<&2, Fl.Block>, e: {Fl.Block.find(bs, f) == b : Maybe<&2, Fl.Block>}) -> Gc.Le(Ss.Find.room(b), U32.to_nat(m)):
  match b e:
    case None{} _:
      K.le.of_zero(U32.to_nat(m))
    case Some{+d} +e:
      Fs.a_block_asks_for_what_it_fits_in(d, m, found.fits(d, f, m, Fd.found(bs, f, d, m, fit, e)))

def call.asks(+bs: List<&2, Fl.Block>, +m: U32, +fit: Ss.T(Fd.Fit(bs, m)), +low: Gc.Le(35n, U32.to_nat(m)), c: Ss.Call) -> Gc.Le(Ss.Call.room(bs, c), U32.to_nat(m)):
  match c:
    case Ss.Call.done{_}:
      K.le.of_zero(U32.to_nat(m))
    case Ss.Call.block{+f, _, _, _}:
      find.asks(bs, m, fit, f, Fl.Block.find(bs, f), {==})
    case Ss.Call.eval{_, _}:
      low
    case Ss.Call.apply{_, _, _, _}:
      K.le.trans(3n, 35n, U32.to_nat(m), {==}, low)
    case Ss.Call.call{_, _, _, _, _}:
      K.le.trans(3n, 35n, U32.to_nat(m), {==}, low)

# LEMMA: a call asks for at most Fs.Room.most
def asks(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Call) -> Gc.Le(Ss.Call.room(Ss.Fix.bs(x), c), U32.to_nat(Fs.Room.most())):
  match x fine:
    case Ss.Fix{+y, +q, +max, +st, +ps} +fine:
      call.asks(Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Room.most(), Bk.fine.fit(y, q, max, st, ps, fine), {==}, c)
