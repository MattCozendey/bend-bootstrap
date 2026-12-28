# selection: the blocks of a walk
# ===============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./join_spec.bend as Js
import ./join_blocks.bend as Jb
import ./walk_wrong.bend as Wr
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./join_got.bend as G
import ./join_run.bend as Rn
import ./join_end.bend as En
import ./walk_flow.bend as Wf
import ./walks.bend as Wa
import ../../Flat/proofs/names.bend as Na
import ../../Native/proofs/same.bend as Sam

def Bl() -> Type:
  Maybe<&2, Fl.Block>

def Found(+p: Fs.Prog, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code) -> Data:
  {Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{f, w, n, c}} : Bl()}

# the blocks that the walk t at f has
def Facts(t: Sl.Walk, +p: Fs.Prog, +h: Nt.Home, +f: Nt.Fn) -> Data:
  match t:
    case Sl.Walk.size{+u, +k}:
      K.P2(Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)))
    case Sl.Walk.get{+u, +v}:
      K.P2(Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v))), K.P2(Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Found(p, Nt.Home.fn(h, v), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))))
    case Sl.Walk.set{+u, +v}:
      K.P2(Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v))), K.P2(Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Found(p, Nt.Home.fn(h, v), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))))
    case Sl.Walk.new{_, _}:
      Unit
    case Sl.Walk.none{}:
      Unit

def num.fn(h: Nt.Home, +u: Nat) -> {Sl.Fn.num(Nt.Home.fn(h, u)) == u : Nat}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def at.fn(+all: Rn.Bs(), +h: Nt.Home, +u: Nat) -> {Sl.Block.at(all, Nt.Home.fn(h, u), h) == List.get(&2, Fl.Block, all, u) : Bl()}:
  %Equal.sym(Nat, Sl.Fn.num(Nt.Home.fn(h, u)), u, num.fn(h, u)) : {Sl.Block.at.if(Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, _)), List.get(&2, Fl.Block, all, _)) == List.get(&2, Fl.Block, all, u) : Bl()}
  %Equal.sym(Bool, Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, u)), True{}, Na.fn.refl(h, u)) : {Sl.Block.at.if(_, List.get(&2, Fl.Block, all, u)) == List.get(&2, Fl.Block, all, u) : Bl()}
  {==}

# a frame that the walk has
def has.found(+p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +u: Nat, +w: Fl.Way, +n: Nat, +c: Fl.Code, +e: {Sl.Blocks.has(all, u, Nt.Home.fn(h, u), w, n, c) == True{} : Bool}) -> Found(p, Nt.Home.fn(h, u), w, n, c):
  Js.a_block_of_a_home_is_there(p, ok, h, all, home, Nt.Home.fn(h, u), Fl.Block{Nt.Home.fn(h, u), w, n, c},
    Equal.trans(Bl(), Sl.Block.at(all, Nt.Home.fn(h, u), h), List.get(&2, Fl.Block, all, u), Some{Fl.Block{Nt.Home.fn(h, u), w, n, c}}, at.fn(all, h, u), Wa.has.eq(List.get(&2, Fl.Block, all, u), Nt.Home.fn(h, u), w, n, c, e)))

# the first block
def first(+p: Fs.Prog, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +w2: Fl.Way, +n2: Nat, +c2: Fl.Code, +r: Found(p, f, w, n, c), +e: {Sl.Block.same(Fl.Block{f, w, n, c}, f, w2, n2, c2) == True{} : Bool}) -> Found(p, f, w2, n2, c2):
  %Wa.block.eq(Fl.Block{f, w, n, c}, f, w2, n2, c2, e) : {Fl.Block.find(Js.Raw(p), f) == Some{_} : Bl()}
  r

def is.facts(t: Sl.Walk, +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +r: Found(p, f, w, n, c), +e: {Sl.Walk.is(t, h, all, Fl.Block{f, w, n, c}) == True{} : Bool}) -> Facts(t, p, h, f):
  match t:
    case Sl.Walk.size{+u, +k}:
      +a = Sl.Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u)))
      +b1 = Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k))
      (first(p, f, w, n, c, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u)), r, K.and.l(a, b1, e)), has.found(p, ok, h, all, home, u, Fl.Way.frame{}, 3n, Sl.Code.sized(k), K.and.r(a, b1, e)))
    case Sl.Walk.get{+u, +v}:
      +a = Sl.Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v)))
      +b1 = Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{}))
      +b2 = Sl.Blocks.has(all, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))
      +e2 = {K.and.r(a, b1 && b2, e) : {(b1 && b2) == True{} : Bool}}
      (first(p, f, w, n, c, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v)), r, K.and.l(a, b1 && b2, e)), (has.found(p, ok, h, all, home, u, Fl.Way.frame{}, 3n, Sl.Code.back(True{}), K.and.l(b1, b2, e2)), has.found(p, ok, h, all, home, v, Fl.Way.frame{}, 3n, Sl.Code.back(False{}), K.and.r(b1, b2, e2))))
    case Sl.Walk.set{+u, +v}:
      +a = Sl.Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v)))
      +b1 = Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{}))
      +b2 = Sl.Blocks.has(all, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))
      +e2 = {K.and.r(a, b1 && b2, e) : {(b1 && b2) == True{} : Bool}}
      (first(p, f, w, n, c, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v)), r, K.and.l(a, b1 && b2, e)), (has.found(p, ok, h, all, home, u, Fl.Way.frame{}, 3n, Sl.Code.back(True{}), K.and.l(b1, b2, e2)), has.found(p, ok, h, all, home, v, Fl.Way.frame{}, 3n, Sl.Code.back(False{}), K.and.r(b1, b2, e2))))
    case Sl.Walk.new{_, _}:
      Unit{}
    case Sl.Walk.none{}:
      Unit{}

def if.facts(z: Bool, +t: Sl.Walk, +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +r: Found(p, f, w, n, c), +e: {Sl.Walk.is(t, h, all, Fl.Block{f, w, n, c}) == z : Bool}) -> Facts(Sl.Walk.if(z, t), p, h, f):
  match z:
    case True{}:
      is.facts(t, p, ok, h, all, home, f, w, n, c, r, e)
    case False{}:
      Unit{}

def at.facts(m: Bl(), +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +f: Nt.Fn, +q: {Sl.Block.at(all, f, h) == m : Bl()}) -> Facts(Sl.Walk.at(m, h, all), p, h, f):
  match m:
    case Some{Fl.Block{+g, +w, +n, +c}}:
      +r = {Js.a_block_of_a_home_is_there(p, ok, h, all, home, f, Fl.Block{g, w, n, c}, q) : {Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{g, w, n, c}} : Bl()}}
      +t = Sl.Walk.guess(n, Sl.Code.frames(Sl.Walk.depth(), c, Nil{}), all)
      %Sam.fn.eq(g, f, En.name.of(Js.Raw(p), f, Fl.Block{g, w, n, c}, r)) : Facts(Sl.Walk.if(Sl.Walk.is(t, h, all, Fl.Block{g, w, n, c}), t), p, h, _)
      if.facts(Sl.Walk.is(t, h, all, Fl.Block{g, w, n, c}), t, p, ok, h, all, home, g, w, n, c, En.its.name(Js.Raw(p), f, g, w, n, c, r), {==})
    case None{}:
      Unit{}

# LAW: the walk at f has its blocks
def facts(+p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +f: Nt.Fn) -> Facts(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), p, h, f):
  at.facts(Sl.Block.at(all, f, h), p, ok, h, all, home, f, {==})
