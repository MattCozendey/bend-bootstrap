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
import ./terms.bend as Te

def Bl() -> Type:
  Maybe<&2, Fl.Block>

def Found(+p: Fs.Prog, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code) -> Data:
  {Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{f, w, n, c}} : Bl()}

def Found.frame(p: Fs.Prog, h: Nt.Home, u: Nat) -> Data:
  Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{}))


def Found.fn(p: Fs.Prog, h: Nt.Home, u2: Nat) -> Data:
  Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))


def p2.Found(-p: Fs.Prog, -h: Nt.Home, -u: Nat, -v: Nat) -> Data:
  K.P2(Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Found(p, Nt.Home.fn(h, v), Fl.Way.frame{}, 3n, Sl.Code.back(False{})))


# the blocks that the walk t at f has
def Facts(t: Sl.Walk, +p: Fs.Prog, +h: Nt.Home, +f: Nt.Fn) -> Data:
  match t:
    case Sl.Walk.size{+u, +k}:
      K.P2(Found(p, f, Fl.Way.run{}, 2n, Te.size.fn(f, h, u)), Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)))
    case Sl.Walk.get{+u, +v}:
      K.P2(Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v))), p2.Found(p, h, u, v))
    case Sl.Walk.set{+u, +v}:
      K.P2(Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v))), p2.Found(p, h, u, v))
    case Sl.Walk.new{_, _}:
      Unit
    case Sl.Walk.none{}:
      Unit

# a frame that the walk has
def has.found(+p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +u: Nat, +w: Fl.Way, +n: Nat, +c: Fl.Code, +e: K.Yes(Sl.Blocks.has(all, u, Nt.Home.fn(h, u), w, n, c))) -> Found(p, Nt.Home.fn(h, u), w, n, c):
  +t1 = Nt.Home.fn(h, u)
  Js.a_block_of_a_home_is_there(p, ok, h, all, home, t1, Fl.Block{t1, w, n, c},
    (%Wa.has.eq(List.get(&2, Fl.Block, all, u), t1, w, n, c, e) : {Sl.Block.at(all, t1, h) == _ : Bl()}; (%Equal.sym(Nat, Sl.Fn.num(t1), u, {\{Nt.Home.def: _ => _ => {==}; \{Nt.Home.rt: {==}; \{}}} : @h2: Nt.Home -> {Sl.Fn.num(Nt.Home.fn(h2, u)) == u : Nat}}(h)) : {Sl.Block.at.if(Nt.Fn.is_eq(t1, Nt.Home.fn(h, _)), List.get(&2, Fl.Block, all, _)) == List.get(&2, Fl.Block, all, u) : Bl()}; %Equal.sym(Bool, Nt.Fn.is_eq(t1, t1), True{}, Na.fn.refl(h, u)) : {Sl.Block.at.if(_, List.get(&2, Fl.Block, all, u)) == List.get(&2, Fl.Block, all, u) : Bl()}; {==})))

# the first block
def first(+p: Fs.Prog, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +w2: Fl.Way, +n2: Nat, +c2: Fl.Code, +r: Found(p, f, w, n, c), +e: K.Yes(Sl.Block.same(Fl.Block{f, w, n, c}, f, w2, n2, c2))) -> Found(p, f, w2, n2, c2):
  %Wa.block.eq(Fl.Block{f, w, n, c}, f, w2, n2, c2, e) : {Fl.Block.find(Js.Raw(p), f) == Some{_} : Bl()}
  r

def if.facts(z: Bool, +t: Sl.Walk, +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +r: Found(p, f, w, n, c), +e: {Sl.Walk.is(t, h, all, Fl.Block{f, w, n, c}) == z : Bool}) -> Facts(Sl.Walk.if(z, t), p, h, f):
  match z:
    case True{}:
      match t:
        case Sl.Walk.size{+u, +k}:
          +a = Sl.Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 2n, Te.size.fn(f, h, u))
          +b1 = Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k))
          (first(p, f, w, n, c, Fl.Way.run{}, 2n, Te.size.fn(f, h, u), r, K.and.l(a, b1, e)), has.found(p, ok, h, all, home, u, Fl.Way.frame{}, 3n, Sl.Code.sized(k), K.and.r(a, b1, e)))
        case Sl.Walk.get{+u, +v}:
          +t1 = Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v))
          +a = Sl.Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 5n, t1)
          +b1 = Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{}))
          +b2 = Sl.Blocks.has(all, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))
          +e2 = {K.and.r(a, b1 && b2, e) : K.Yes((b1 && b2))}
          (first(p, f, w, n, c, Fl.Way.run{}, 5n, t1, r, K.and.l(a, b1 && b2, e)), (has.found(p, ok, h, all, home, u, Fl.Way.frame{}, 3n, Sl.Code.back(True{}), K.and.l(b1, b2, e2)), has.found(p, ok, h, all, home, v, Fl.Way.frame{}, 3n, Sl.Code.back(False{}), K.and.r(b1, b2, e2))))
        case Sl.Walk.set{+u, +v}:
          +t2 = Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v))
          +a = Sl.Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 6n, t2)
          +b1 = Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{}))
          +b2 = Sl.Blocks.has(all, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))
          +e2 = {K.and.r(a, b1 && b2, e) : K.Yes((b1 && b2))}
          (first(p, f, w, n, c, Fl.Way.run{}, 6n, t2, r, K.and.l(a, b1 && b2, e)), (has.found(p, ok, h, all, home, u, Fl.Way.frame{}, 3n, Sl.Code.back(True{}), K.and.l(b1, b2, e2)), has.found(p, ok, h, all, home, v, Fl.Way.frame{}, 3n, Sl.Code.back(False{}), K.and.r(b1, b2, e2))))
        case Sl.Walk.new{_, _}:
          Unit{}
        case Sl.Walk.none{}:
          Unit{}
    case False{}:
      Unit{}
