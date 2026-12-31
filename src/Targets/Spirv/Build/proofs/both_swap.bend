# frames in time: at the start of a block with a new one, both are right
# ======================================================================
#
# The code of a new block names no frame that has a new block (does.no). So a code that does is one of p as it is.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_table.bend as Ta
import ./hoist_stay.bend as Sy
import ./hoist_enter.bend as E
import ./both_find.bend as F
import ./both_enter.bend as Eb
import ./both_step.bend as S
import ./both_act.bend as A
import ./both_spec.bend as B
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ./both_push.bend as Pu
import ../../../../Shared/ctrl.bend as Ct

def Tr(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

def Hm() -> Data:
  Maybe<&2, Gb.Hoist>

def Frs() -> Data:
  List<&2, Fl.Frame>

def Vm() -> Data:
  Maybe<&2, Fl.Val>

def O(+st: Bls(), +ps: Pts()) -> Bls():
  S.O(st, ps)

def N(+st: Bls(), +ps: Pts()) -> Bls():
  S.N(st, ps)

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

def Go(ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), c: Fl.Code) -> Data:
  S.Go(ps, h, all, t, c)

def At(ps: Pts(), +f: Nt.Fn) -> Hm():
  H.Parts.at(ps, f)

def Atoms() -> Data:
  List<&2, Fl.Atom>

def Does(c: Fl.Code, +t: Gb.Hoists()) -> Bool:
  Gb.Code.does(c, t)

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def or.no(a: Bool, b: Bool, +x: No(a), +y: No(b)) -> No(Ct.Or.then(a, u => b)):
  %Equal.sym(Bool, a, False{}, x) : No(Ct.Or.then(_, u => b))
  y

# Names
# -----

# a frame that does nothing in p does nothing in the table of a home
def none.if(m: Hm(), +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +n: {At(ps, f) == None{} : Hm()}, +q: {E.Get(H.Home.hoists(all), f) == m : Hm()}) -> No(Maybe.is_some(&2, Gb.Hoist, m)):
  match m:
    case None{}:
      {==}
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      K.none.some(Gb.Hoist, No(True{}), Gb.Hoist{f0, g, bs}, (%n : {_ == Some{Gb.Hoist{f0, g, bs}} : Hm()}; Pu.at.table(st, ps, h, all, f, f0, g, bs, Eb.named(st, ps, good), i, q)))

def none(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +n: {At(ps, f) == None{} : Hm()}) -> No(Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(H.Home.hoists(all), f))):
  none.if(E.Get(H.Home.hoists(all), f), st, ps, good, h, all, i, f, n, {==})

def block.there(+st: Bls(), +ps: Pts(), +w: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +n: {Fl.Block.find(Eb.O(st, ps), w) == None{} : May()}, r: Eb.Early(st, ps, w, g, bs)) -> Empty:
  match r:
    case Tuple{+m, Tuple{+c, Tuple{+h, Tuple{+all, Tuple{_, Tuple{_, Tuple{+eo, _}}}}}}}:
      K.none.some(Fl.Block, Empty, Fl.Block{w, Fl.Way.frame{}, m, Fl.Code.push{g, bs, c}}, (%n : {_ == Some{Fl.Block{w, Fl.Way.frame{}, m, Fl.Code.push{g, bs, c}}} : May()}; eo))

def past.if(m: Hm(), +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +w: Nt.Fn, +n: {Fl.Block.find(Eb.O(st, ps), w) == None{} : May()}, +q: {At(ps, w) == m : Hm()}) -> {m == None{} : Hm()}:
  match m:
    case None{}:
      {==}
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      Empty.absurd({Some{Gb.Hoist{f0, g, bs}} == None{} : Hm()}, block.there(st, ps, w, g, bs, n, Eb.early(st, ps, good, w, f0, g, bs, q)))

# what f' and g are, for a frame f of the table of a home
def Two(+ps: Pts(), +f: Nt.Fn, +g: Nt.Fn) -> Data:
  K.P2({At(ps, g) == None{} : Hm()}, {At(ps, Gb.Fn.early(f)) == None{} : Hm()})

def two.g(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), r: Eb.Early(st, ps, f, g, bs)) -> {At(ps, g) == None{} : Hm()}:
  match r:
    case Tuple{+m, Tuple{+c, Tuple{+h, Tuple{+all, Tuple{_, Tuple{Tuple{_, Tuple{_, n}}, _}}}}}}:
      n

def two(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +q: {E.Get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}) -> Two(ps, f, g):
  +n = Eb.named(st, ps, good)
  +k = Jb.among.of(ps, h, all, i, n)
  +o = K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
  +r = K.p2.snd(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
  +fo = Pu.at.of(all, h, f, f0, g, bs, o, r, Ta.entry(all, h, o, f, Gb.Hoist{f0, g, bs}, q))
  (two.g(st, ps, f, g, bs, Eb.early(st, ps, good, f, f0, g, bs, Pu.at.table(st, ps, h, all, f, f0, g, bs, n, i, q))), past.if(At(ps, Gb.Fn.early(f)), st, ps, good, Gb.Fn.early(f), Eb.old.none(st, ps, good, h, all, i, f, fo), {==}))

# a jump of p goes to no frame
def run.not(x: May(), +n: Nat, +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +m: Nat, +c: Fl.Code, +e: {x == Some{Fl.Block{f, Fl.Way.frame{}, m, Fl.Code.push{g, as, c}}} : May()}, t: Tr(Fs.Block.takes(x, n))) -> Empty:
  K.ff(Empty, (%e : Tr(Fs.Block.takes(_, n)); t))

def jump.not(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +n: Nat, t: Tr(Fs.Block.takes(Fl.Block.find(Eb.O(st, ps), f), n)), r: Eb.Early(st, ps, f, g, as)) -> Empty:
  match r:
    case Tuple{+m, Tuple{+c, Tuple{+h, Tuple{+all, Tuple{_, Tuple{_, Tuple{+eo, _}}}}}}}:
      run.not(Fl.Block.find(Eb.O(st, ps), f), n, f, g, as, m, c, eo, t)

def jump.if(m: Hm(), +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +f: Nt.Fn, +n: Nat, +t: Tr(Fs.Block.takes(Fl.Block.find(Eb.O(st, ps), f), n)), +q: {At(ps, f) == m : Hm()}) -> {m == None{} : Hm()}:
  match m:
    case None{}:
      {==}
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      Empty.absurd({Some{Gb.Hoist{f0, g, bs}} == None{} : Hm()}, jump.not(st, ps, f, g, bs, n, t, Eb.early(st, ps, good, f, f0, g, bs, q)))

# Codes of new blocks
# -------------------

def push.no(m: Hm(), +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +n: {At(ps, f) == E.Get(H.Home.hoists(all), f) : Hm()}, +q: {E.Get(H.Home.hoists(all), f) == m : Hm()}, +r: No(Does(d, H.Home.hoists(bl)))) -> No(Does(Gb.Hoist.push(m, f, as, d), H.Home.hoists(bl))):
  match m:
    case None{}:
      or.no(Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(H.Home.hoists(bl), f)), Does(d, H.Home.hoists(bl)), none(st, ps, good, k, bl, j, f, Equal.trans(Hm(), At(ps, f), E.Get(H.Home.hoists(all), f), None{}, n, q)), r)
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      +w = two(st, ps, good, h, all, i, f, f0, g, bs, q)
      or.no(Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(H.Home.hoists(bl), g)), Ct.Or.then(Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(H.Home.hoists(bl), Gb.Fn.early(f))), u => Does(d, H.Home.hoists(bl))), none(st, ps, good, k, bl, j, g, K.p2.fst({At(ps, g) == None{} : Hm()}, {At(ps, Gb.Fn.early(f)) == None{} : Hm()}, w)),
        or.no(Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(H.Home.hoists(bl), Gb.Fn.early(f))), Does(d, H.Home.hoists(bl)), none(st, ps, good, k, bl, j, Gb.Fn.early(f), K.p2.snd({At(ps, g) == None{} : Hm()}, {At(ps, Gb.Fn.early(f)) == None{} : Hm()}, w)), r))

def jump.no(m: Hm(), +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +f: Nt.Fn, +as: Atoms(), +q: {E.Get(H.Home.hoists(all), f) == m : Hm()}, +t: Tr(Fs.Code.jumps(Gb.Hoist.jump(m, f, as), Eb.O(st, ps)))) -> No(Does(Gb.Hoist.jump(m, f, as), H.Home.hoists(bl))):
  match m:
    case None{}:
      none(st, ps, good, k, bl, j, f, jump.if(At(ps, f), st, ps, good, f, List.length(&2, Fl.Atom, as), t, {==}))
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      +w = two(st, ps, good, h, all, i, f, f0, g, bs, q)
      or.no(Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(H.Home.hoists(bl), g)), Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(H.Home.hoists(bl), Gb.Fn.early(f))), none(st, ps, good, k, bl, j, g, K.p2.fst({At(ps, g) == None{} : Hm()}, {At(ps, Gb.Fn.early(f)) == None{} : Hm()}, w)), none(st, ps, good, k, bl, j, Gb.Fn.early(f), K.p2.snd({At(ps, g) == None{} : Hm()}, {At(ps, Gb.Fn.early(f)) == None{} : Hm()}, w)))

def push.jumps(m: Hm(), +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +B: Bls(), t: Tr(Fs.Code.jumps(Gb.Hoist.push(m, f, as, d), B))) -> Tr(Fs.Code.jumps(d, B)):
  match m:
    case None{}:
      t
    case Some{Gb.Hoist{_, _, _}}:
      t

# LAW: the code of a new block names no frame that has a new block
def does.no(c: Fl.Code, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +o: Tr(H.Code.is_framed(c, h, all)), +t: Tr(Fs.Code.jumps(C(c, H.Home.hoists(all)), Eb.O(st, ps)))) -> No(Does(C(c, H.Home.hoists(all)), H.Home.hoists(bl))):
  match c:
    case Fl.Code.op{+oo, +d}:
      does.no(d, st, ps, good, h, all, i, k, bl, j, o, t)
    case Fl.Code.open{+a, +d}:
      does.no(d, st, ps, good, h, all, i, k, bl, j, o, t)
    case Fl.Code.split{+q, +a, +d}:
      does.no(d, st, ps, good, h, all, i, k, bl, j, o, t)
    case Fl.Code.unpair{+a, +d}:
      does.no(d, st, ps, good, h, all, i, k, bl, j, o, t)
    case Fl.Code.pair{+q, +a, +d}:
      does.no(d, st, ps, good, h, all, i, k, bl, j, o, t)
    case Fl.Code.data{+a, +d}:
      does.no(d, st, ps, good, h, all, i, k, bl, j, o, t)
    case Fl.Code.rfl{+a, +d}:
      does.no(d, st, ps, good, h, all, i, k, bl, j, o, t)
    case Fl.Code.norm{+a, +d}:
      does.no(d, st, ps, good, h, all, i, k, bl, j, o, t)
    case Fl.Code.mat{+a, +l, +x, +y}:
      or.no(Does(C(x, H.Home.hoists(all)), H.Home.hoists(bl)), Does(C(y, H.Home.hoists(all)), H.Home.hoists(bl)), does.no(x, st, ps, good, h, all, i, k, bl, j, K.and.l(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.l(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)), does.no(y, st, ps, good, h, all, i, k, bl, j, K.and.r(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.r(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)))
    case Fl.Code.more{+a, +x, +y}:
      or.no(Does(C(x, H.Home.hoists(all)), H.Home.hoists(bl)), Does(C(y, H.Home.hoists(all)), H.Home.hoists(bl)), does.no(x, st, ps, good, h, all, i, k, bl, j, K.and.l(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.l(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)), does.no(y, st, ps, good, h, all, i, k, bl, j, K.and.r(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.r(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)))
    case Fl.Code.num{+ty, +a, +x, +y}:
      or.no(Does(C(x, H.Home.hoists(all)), H.Home.hoists(bl)), Does(C(y, H.Home.hoists(all)), H.Home.hoists(bl)), does.no(x, st, ps, good, h, all, i, k, bl, j, K.and.l(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.l(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)), does.no(y, st, ps, good, h, all, i, k, bl, j, K.and.r(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.r(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)))
    case Fl.Code.test{+r, +a, +b, +x, +y}:
      or.no(Does(C(x, H.Home.hoists(all)), H.Home.hoists(bl)), Does(C(y, H.Home.hoists(all)), H.Home.hoists(bl)), does.no(x, st, ps, good, h, all, i, k, bl, j, K.and.l(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.l(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)), does.no(y, st, ps, good, h, all, i, k, bl, j, K.and.r(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.r(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)))
    case Fl.Code.len{+a, +x, +y}:
      or.no(Does(C(x, H.Home.hoists(all)), H.Home.hoists(bl)), Does(C(y, H.Home.hoists(all)), H.Home.hoists(bl)), does.no(x, st, ps, good, h, all, i, k, bl, j, K.and.l(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.l(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)), does.no(y, st, ps, good, h, all, i, k, bl, j, K.and.r(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.r(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)))
    case Fl.Code.at{+a, +n, +v, +x, +y}:
      or.no(Does(C(x, H.Home.hoists(all)), H.Home.hoists(bl)), Does(C(y, H.Home.hoists(all)), H.Home.hoists(bl)), does.no(x, st, ps, good, h, all, i, k, bl, j, K.and.l(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.l(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)), does.no(y, st, ps, good, h, all, i, k, bl, j, K.and.r(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.r(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)))
    case Fl.Code.put{+a, +n, +v, +b, +x, +y}:
      or.no(Does(C(x, H.Home.hoists(all)), H.Home.hoists(bl)), Does(C(y, H.Home.hoists(all)), H.Home.hoists(bl)), does.no(x, st, ps, good, h, all, i, k, bl, j, K.and.l(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.l(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)), does.no(y, st, ps, good, h, all, i, k, bl, j, K.and.r(H.Code.is_framed(x, h, all), H.Code.is_framed(y, h, all), o), K.and.r(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t)))
    case Fl.Code.arm{+a, +l, +n, +x, +z, +y}:
      or.no(Does(C(x, H.Home.hoists(all)), H.Home.hoists(bl)), Ct.Or.then(Does(C(z, H.Home.hoists(all)), H.Home.hoists(bl)), u => Does(C(y, H.Home.hoists(all)), H.Home.hoists(bl))), does.no(x, st, ps, good, h, all, i, k, bl, j, K.and.l(H.Code.is_framed(x, h, all), Bool.and(H.Code.is_framed(z, h, all), H.Code.is_framed(y, h, all)), o), K.and.l(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(z, H.Home.hoists(all)), Eb.O(st, ps)), K.and.l(Bool.and(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(z, H.Home.hoists(all)), Eb.O(st, ps))), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t))), or.no(Does(C(z, H.Home.hoists(all)), H.Home.hoists(bl)), Does(C(y, H.Home.hoists(all)), H.Home.hoists(bl)), does.no(z, st, ps, good, h, all, i, k, bl, j, K.and.l(H.Code.is_framed(z, h, all), H.Code.is_framed(y, h, all), K.and.r(H.Code.is_framed(x, h, all), Bool.and(H.Code.is_framed(z, h, all), H.Code.is_framed(y, h, all)), o)), K.and.r(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(z, H.Home.hoists(all)), Eb.O(st, ps)), K.and.l(Bool.and(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(z, H.Home.hoists(all)), Eb.O(st, ps))), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t))), does.no(y, st, ps, good, h, all, i, k, bl, j, K.and.r(H.Code.is_framed(z, h, all), H.Code.is_framed(y, h, all), K.and.r(H.Code.is_framed(x, h, all), Bool.and(H.Code.is_framed(z, h, all), H.Code.is_framed(y, h, all)), o)), K.and.r(Bool.and(Fs.Code.jumps(C(x, H.Home.hoists(all)), Eb.O(st, ps)), Fs.Code.jumps(C(z, H.Home.hoists(all)), Eb.O(st, ps))), Fs.Code.jumps(C(y, H.Home.hoists(all)), Eb.O(st, ps)), t))))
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
    case Fl.Code.push{+f, +as, +d}:
      +n = List.length(&2, Fl.Atom, as)
      push.no(E.Get(H.Home.hoists(all), f), st, ps, good, h, all, i, k, bl, j, f, as, C(d, H.Home.hoists(all)), E.push.at(ps, f, n, h, all, H.Home.hoists(all), Inr{(i, {==})}, Eb.named(st, ps, good), K.and.l(H.Push.is_framed(f, n, h, all), H.Code.is_framed(d, h, all), o)), {==}, does.no(d, st, ps, good, h, all, i, k, bl, j, K.and.r(H.Push.is_framed(f, n, h, all), H.Code.is_framed(d, h, all), o), push.jumps(E.Get(H.Home.hoists(all), f), f, as, C(d, H.Home.hoists(all)), Eb.O(st, ps), t)))
    case Fl.Code.jump{+f, +as}:
      jump.no(E.Get(H.Home.hoists(all), f), st, ps, good, h, all, i, k, bl, j, f, as, {==}, t)

# The blocks of p
# ---------------

def ok.if(z: Bool, +c: Fl.Block, +rest: Bls(), +B: Bls(), +f: Nt.Fn, +x: Fl.Block, +o: Tr(Fs.Blocks.are_ok(Con{c, rest}, B)), e: {Fl.Block.find.if(z, c, u => Fl.Block.find(rest, f)) == Some{x} : May()}, ih: @e: {Fl.Block.find(rest, f) == Some{x} : May()} -> Tr(Fs.Block.jumps(x, B))) -> Tr(Fs.Block.jumps(x, B)):
  match z:
    case False{}:
      ih(e)
    case True{}:
      %K.some.inj(Fl.Block, c, x, e) : Tr(Fs.Block.jumps(_, B))
      K.and.r(Fl.Block.fits(c, Fs.Room.most()), Fs.Block.jumps(c, B), K.and.l(Fs.Block.is_ok(c, B), Fs.Blocks.are_ok(rest, B), o))

def ok.find(cs: Bls(), +B: Bls(), +f: Nt.Fn, +x: Fl.Block, +o: Tr(Fs.Blocks.are_ok(cs, B)), +e: {Fl.Block.find(cs, f) == Some{x} : May()}) -> Tr(Fs.Block.jumps(x, B)):
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, Tr(Fs.Block.jumps(x, B)), x, e)
    case Con{+c, +rest}:
      ok.if(Fl.Block.is_at(c, f), c, rest, B, f, x, o, e, e2 => ok.find(rest, B, f, x, K.and.r(Fs.Block.is_ok(c, B), Fs.Blocks.are_ok(rest, B), o), e2))

# the jumps of a block of a home go to blocks of p
def block.jumps(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +b: Fl.Block, +e: {Fl.Block.find(all, f) == Some{b} : May()}) -> Tr(Fs.Block.jumps(b, Eb.O(st, ps))):
  +n = Eb.named(st, ps, good)
  +k = Jb.among.of(ps, h, all, i, n)
  +o = K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
  +r = K.p2.snd(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
  +u = Sl.Fn.num(f)
  +m = Eb.is.fn(f, h, E.found.of(all, h, 0n, f, b, o, r, e))
  ok.find(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Eb.O(st, ps), Nt.Home.fn(h, u), b, Jb.ok.all(st, ps, Eb.O(st, ps), Eb.good.ok(st, ps, good)),
    K.trans3(May(), Fl.Block.find(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Nt.Home.fn(h, u)), Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)), Fl.Block.find(all, Nt.Home.fn(h, u)), Some{b},
      Eb.rts.skip(st, Fs.Parts.blocks(ps), h, u, r, Eb.start.rts(st, ps, good)), Jb.among.find(ps, h, all, u, i, n), (%Equal.sym(Nt.Fn, Nt.Home.fn(h, u), f, m) : {Fl.Block.find(all, _) == Some{b} : May()}; e)))

# The swap
# --------

def Is.nothing(e: Gb.Early) -> Bool:
  match e:
    case Gb.Early.none{}:
      True{}
    case Gb.Early.frame{}:
      False{}
    case Gb.Early.block{}:
      False{}

def Is.free(e: Gb.Early) -> Bool:
  match e:
    case Gb.Early.none{}:
      False{}
    case Gb.Early.frame{}:
      False{}
    case Gb.Early.block{}:
      True{}

def Is.block(+f: Nt.Fn, +c: Fl.Code, +t: Gb.Hoists()) -> Data:
  K.P2({E.Get(t, f) == None{} : Hm()}, Tr(Does(c, t)))

def is.pick(z: Bool, e: {Bool.pick(Gb.Early, z, Gb.Early.block{}, Gb.Early.none{}) == Gb.Early.block{} : Gb.Early}) -> Tr(z):
  match z:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Gb.Early, Bool, x => Bool.not(Is.nothing(x)), Gb.Early.none{}, Gb.Early.block{}, e)

def is.block(m: Hm(), +f: Nt.Fn, +c: Fl.Code, +t: Gb.Hoists(), +q: {E.Get(t, f) == m : Hm()}, e: {Bool.pick(Unit -> Gb.Early, Maybe.is_some(&2, Gb.Hoist, m), u => Gb.Early.frame{}, u => Bool.pick(Gb.Early, Does(c, t), Gb.Early.block{}, Gb.Early.none{}))(Unit{}) == Gb.Early.block{} : Gb.Early}) -> Is.block(f, c, t):
  match m:
    case None{}:
      (q, is.pick(Does(c, t), e))
    case Some{+x}:
      K.ff(Is.block(f, c, t), Equal.cong(Gb.Early, Bool, z => Is.free(z), Gb.Early.frame{}, Gb.Early.block{}, e))

def plain.if(+st: Bls(), +ps: Pts(), +e: Fl.Val, +fs: Frs(), +zs: Frs(), +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +f1: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +o: Tr(H.Code.is_framed(c, k, bl)), i: Is.block(f1, c, H.Home.hoists(bl)), +s: B.Stacks(Fs.Prog{st, ps}, fs, zs)) ->
  S.Same(st, ps, Fl.State{c, e, fs}, Fl.State{B.Block.code(Gb.Block.hoist(Fl.Block{f1, w, n, c}, H.Home.hoists(bl))), e, zs}):
  (q, _) = i
  (k, (bl, (H.Home.hoists(bl), ((Inr{(j, Inr{{==}})}, o), ((Equal.cong(Fl.Block, Fl.Code, z => B.Block.code(z), Fl.Block{Gb.Fn.early(f1), w, n, C(c, H.Home.hoists(bl))}, Gb.Block.hoist(Fl.Block{f1, w, n, c}, H.Home.hoists(bl)),
    Equal.sym(Fl.Block, Gb.Block.hoist(Fl.Block{f1, w, n, c}, H.Home.hoists(bl)), Fl.Block{Gb.Fn.early(f1), w, n, C(c, H.Home.hoists(bl))}, Sy.block.none(f1, w, n, c, H.Home.hoists(bl), q))), {==}), s)))))

def plain.at(b: Fl.Block, +st: Bls(), +ps: Pts(), +e: Fl.Val, +fs: Frs(), +zs: Frs(), +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +o: Tr(H.Block.is_framed(b, k, bl)), +early: {Gb.Block.early(b, H.Home.hoists(bl)) == Gb.Early.block{} : Gb.Early}, +s: B.Stacks(Fs.Prog{st, ps}, fs, zs)) ->
  S.Same(st, ps, Fl.State{B.Block.code(b), e, fs}, Fl.State{B.Block.code(Gb.Block.hoist(b, H.Home.hoists(bl))), e, zs}):
  match b:
    case Fl.Block{+f1, +w, +n, +c}:
      plain.if(st, ps, e, fs, zs, k, bl, j, f1, w, n, c, o, is.block(E.Get(H.Home.hoists(bl), f1), f1, c, H.Home.hoists(bl), {==}, early), s)

def does.not(+c: Fl.Code, +t: Gb.Hoists(), +n: No(Does(c, t)), y: Tr(Does(c, t))) -> Empty:
  K.ff(Empty, Equal.trans(Bool, False{}, Does(c, t), True{}, Equal.sym(Bool, Does(c, t), False{}, n), y))

def not.at(b: Fl.Block, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +c: Fl.Code, +o: Tr(H.Code.is_framed(c, h, all)), +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +early: {Gb.Block.early(b, H.Home.hoists(bl)) == Gb.Early.block{} : Gb.Early}, +cb: {C(c, H.Home.hoists(all)) == B.Block.code(b) : Fl.Code}, +t: Tr(Fs.Block.jumps(b, Eb.O(st, ps)))) -> Empty:
  match b:
    case Fl.Block{+f1, +w, +n, +x}:
      +e = Equal.sym(Fl.Code, C(c, H.Home.hoists(all)), x, cb)
      does.not(C(c, H.Home.hoists(all)), H.Home.hoists(bl), does.no(c, st, ps, good, h, all, i, k, bl, j, o, (%e : Tr(Fs.Code.jumps(_, Eb.O(st, ps))); t)),
        (%e : Tr(Does(_, H.Home.hoists(bl))); K.p2.snd({E.Get(H.Home.hoists(bl), f1) == None{} : Hm()}, Tr(Does(x, H.Home.hoists(bl))), is.block(E.Get(H.Home.hoists(bl), f1), f1, x, H.Home.hoists(bl), {==}, early))))

def mid.at(b: Fl.Block, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +o: Tr(H.Code.is_framed(d, h, all)), +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +q: {E.Get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}, +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +early: {Gb.Block.early(b, H.Home.hoists(bl)) == Gb.Early.block{} : Gb.Early},
  +cb: {Fl.Code.push{Gb.Fn.early(f), as, C(d, H.Home.hoists(all))} == B.Block.code(b) : Fl.Code}, +t: Tr(Fs.Block.jumps(b, Eb.O(st, ps)))) -> Empty:
  match b:
    case Fl.Block{+f1, +w, +n, +x}:
      +c = {Fl.Code.push{Gb.Fn.early(f), as, C(d, H.Home.hoists(all))} : Fl.Code}
      +e = Equal.sym(Fl.Code, c, x, cb)
      +t1 = {(%e : Tr(Fs.Code.jumps(_, Eb.O(st, ps))); t) : Tr(Fs.Code.jumps(C(d, H.Home.hoists(all)), Eb.O(st, ps)))}
      does.not(c, H.Home.hoists(bl), or.no(Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(H.Home.hoists(bl), Gb.Fn.early(f))), Does(C(d, H.Home.hoists(all)), H.Home.hoists(bl)),
        none(st, ps, good, k, bl, j, Gb.Fn.early(f), K.p2.snd({At(ps, g) == None{} : Hm()}, {At(ps, Gb.Fn.early(f)) == None{} : Hm()}, two(st, ps, good, h, all, i, f, f0, g, bs, q))), does.no(d, st, ps, good, h, all, i, k, bl, j, o, t1)),
        (%e : Tr(Does(_, H.Home.hoists(bl))); K.p2.snd({E.Get(H.Home.hoists(bl), f1) == None{} : Hm()}, Tr(Does(x, H.Home.hoists(bl))), is.block(E.Get(H.Home.hoists(bl), f1), f1, x, H.Home.hoists(bl), {==}, early))))

def same.code(+c: Fl.Code, +t: Gb.Hoists(), +d: Fl.Code, +x: Fl.Code, a: {t == Sy.E() : Gb.Hoists()}, q: {C(c, t) == d : Fl.Code}, cb: {d == x : Fl.Code}) -> {c == x : Fl.Code}:
  K.trans3(Fl.Code, c, C(c, Sy.E()), d, x, Equal.sym(Fl.Code, C(c, Sy.E()), c, Sy.code.empty(c)), (%a : {C(c, _) == d : Fl.Code}; q), cb)

# the state u of the other program after a choice, when its code before it is one of p as it is
def plain(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +e: Fl.Val, +fs: Frs(), +zs: Frs(), +c: Fl.Code, +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +f: Nt.Fn, +b: Fl.Block, +fd: {Fl.Block.find(bl, f) == Some{b} : May()}, +early: {Gb.Block.early(b, H.Home.hoists(bl)) == Gb.Early.block{} : Gb.Early}, +cb: {c == B.Block.code(b) : Fl.Code}, +s: B.Stacks(Fs.Prog{st, ps}, fs, zs)) ->
  S.Same(st, ps, Fl.State{c, e, fs}, Fl.State{B.Block.code(Gb.Block.hoist(b, H.Home.hoists(bl))), e, zs}):
  %Equal.sym(Fl.Code, c, B.Block.code(b), cb) : S.Same(st, ps, Fl.State{_, e, fs}, Fl.State{B.Block.code(Gb.Block.hoist(b, H.Home.hoists(bl))), e, zs})
  plain.at(b, st, ps, e, fs, zs, k, bl, j, F.find.framed(bl, k, bl, f, b, E.among.framed(ps, k, bl, j, Eb.framed(st, ps, good)), fd), early, s)

# no code of a new block is one that has a new one
def not.new(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +c: Fl.Code, +o: Tr(H.Code.is_framed(c, h, all)), +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +f: Nt.Fn, +b: Fl.Block, +fd: {Fl.Block.find(bl, f) == Some{b} : May()}, +early: {Gb.Block.early(b, H.Home.hoists(bl)) == Gb.Early.block{} : Gb.Early}, +cb: {C(c, H.Home.hoists(all)) == B.Block.code(b) : Fl.Code}) -> Empty:
  not.at(b, st, ps, good, h, all, i, c, o, k, bl, j, early, cb, block.jumps(st, ps, good, k, bl, j, f, b, fd))

# the code between the pushes of g and f' is none either
def not.mid(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +c: Fl.Code, m: Pu.Between(ps, c), +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +f: Nt.Fn, +b: Fl.Block, +fd: {Fl.Block.find(bl, f) == Some{b} : May()}, +early: {Gb.Block.early(b, H.Home.hoists(bl)) == Gb.Early.block{} : Gb.Early}, +cb: {c == B.Block.code(b) : Fl.Code}) -> Empty:
  match m:
    case Tuple{+h, Tuple{+all, Tuple{+f1, Tuple{+as, Tuple{+d, Tuple{Gb.Hoist{+f0, +g, +bs}, Tuple{Tuple{+i, +o}, Tuple{+q, +e}}}}}}}}:
      mid.at(b, st, ps, good, h, all, i, f1, as, d, o, f0, g, bs, q, k, bl, j, early, Equal.trans(Fl.Code, Fl.Code.push{Gb.Fn.early(f1), as, C(d, H.Home.hoists(all))}, c, B.Block.code(b), Equal.sym(Fl.Code, c, Fl.Code.push{Gb.Fn.early(f1), as, C(d, H.Home.hoists(all))}, e), cb), block.jumps(st, ps, good, k, bl, j, f, b, fd))

# LAW: S.Same stays with a choice
def swap.at(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +c: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), w: Eb.Where(ps, h, all, t), +o: Tr(H.Code.is_framed(c, h, all)), +q: {C(c, t) == d : Fl.Code}, +s: B.Stacks(Fs.Prog{st, ps}, fs, zs), +k: Nt.Home, +bl: Bls(), +j: J.Among(ps, k, bl), +f: Nt.Fn, +b: Fl.Block, +fd: {Fl.Block.find(bl, f) == Some{b} : May()}, +early: {Gb.Block.early(b, H.Home.hoists(bl)) == Gb.Early.block{} : Gb.Early}, +cb: {d == B.Block.code(b) : Fl.Code}) ->
  S.Same(st, ps, Fl.State{c, e, fs}, Fl.State{B.Block.code(Gb.Block.hoist(b, H.Home.hoists(bl))), e, zs}):
  match w:
    case Inl{Tuple{_, a}}:
      plain(st, ps, good, e, fs, zs, c, k, bl, j, f, b, fd, early, same.code(c, t, d, B.Block.code(b), a, q, cb), s)
    case Inr{Tuple{+i, Inl{a}}}:
      plain(st, ps, good, e, fs, zs, c, k, bl, j, f, b, fd, early, same.code(c, t, d, B.Block.code(b), a, q, cb), s)
    case Inr{Tuple{+i, Inr{a}}}:
      Empty.absurd(S.Same(st, ps, Fl.State{c, e, fs}, Fl.State{B.Block.code(Gb.Block.hoist(b, H.Home.hoists(bl))), e, zs}), not.new(st, ps, good, h, all, i, c, o, k, bl, j, f, b, fd, early,
        Equal.trans(Fl.Code, C(c, H.Home.hoists(all)), d, B.Block.code(b), (%a : {C(c, _) == d : Fl.Code}; q), cb)))

def swap(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), s: Fl.State, t: Fl.State, +u: Fl.State, a: S.Same(st, ps, s, t), o: B.Other(Fs.Prog{st, ps}, t, u)) -> S.Same(st, ps, s, u):
  match s t a o:
    case Fl.State{+c, +e, +fs} Fl.State{+d, +e2, +zs} Tuple{+h, Tuple{+all, Tuple{+t1, Tuple{Tuple{w, +o1}, Tuple{Tuple{+q, +ee}, +k1}}}}} Tuple{+k, Tuple{+bl, Tuple{+f, Tuple{+b, Tuple{Tuple{+j, +fd}, Tuple{+early, Tuple{+cb, +eu}}}}}}}:
      %Equal.sym(Fl.State, u, Fl.State{B.Block.code(Gb.Block.hoist(b, H.Home.hoists(bl))), e2, zs}, eu) : S.Same(st, ps, Fl.State{c, e, fs}, _)
      %ee : S.Same(st, ps, Fl.State{c, e, fs}, Fl.State{B.Block.code(Gb.Block.hoist(b, H.Home.hoists(bl))), _, zs})
      swap.at(st, ps, good, c, d, e, fs, zs, h, all, t1, w, o1, q, k1, k, bl, j, f, b, fd, early, cb)
