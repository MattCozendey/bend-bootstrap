# selection: from one point of a block to the next
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_env.bend as Se
import ../../../Shared/proofs/split.bend as By
import ./good_list.bend as Gl
import ./sim_row.bend as Ssim_ro
import ../../Spirv/Link/proofs/terms.bend as Te

# Trees
# -----

def some.Yes(-v: Fl.Val, at: {None{} == Some{v} : Maybe<&2, (Fl.Val)>}) ->  K.Yes(Re.is_good.value(v)):
  K.none.some(Fl.Val, K.Yes(Re.is_good.value(v)), v, at)

def ff.Yes(-v: Fl.Val, flat: {False{} == True{} : Bool}) -> K.Yes(Re.is_good.value(v)):
  K.ff(K.Yes(Re.is_good.value(v)), flat)

def is_good.snoc(e: Fl.Val, v: Fl.Val) -> Bool:
  Re.Val.is_good(Fl.Val.snoc(e, v), Re.Place.held{})

def ff.holds(-h: Ss.Here, -v: Fl.Val, flat: {False{} == True{} : Bool}) -> Ss.Here.holds(h, Re.Tree.of(v), Sl.Wd.of(v)):
  K.ff(Ss.Here.holds(h, Re.Tree.of(v), Sl.Wd.of(v)), flat)

def held.value(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, h: K.Yes(Gc.Wd.is_plain(w))) -> K.Yes(Sh.Is.value(Re.Held.tree(n, w, t, f, xs))):
  match n:
    case 0n:
      h
    case 1n+_:
      {==}

# each value has a tree that one word holds
def tree.value(v: Fl.Val) -> K.Yes(Sh.Is.value(Re.Tree.of(v))):
  match v:
    case Fl.Val.con{+a, +b}:
      match b:
        case Fl.Val.nil{}:
          tree.value(a)
        case Fl.Val.con{_, _}:
          {==}
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{_, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{_}:
          {==}
        case Fl.Val.u32{_}:
          {==}
        case Fl.Val.word{_, _}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => K.Yes(Sh.Is.value(Re.tree.is_data(n, k, v, vs))), {==}, _ => {==})
    case Fl.Val.fun{+f, +vs}:
      held.value(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.exp{+f, +vs}:
      held.value(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}

def frames.value(fs: List<&2, Fl.Frame>) -> K.Yes(Sh.Is.value(Re.Frames.tree(fs))):
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

# Constants
# ---------

# a value with no cell is held by its word
def flat.holds(v: Fl.Val, +h: Ss.Here, flat: K.Yes(Fl.Val.is_flat(v))) -> Ss.Here.holds(h, Re.Tree.of(v), Sl.Wd.of(v)):
  match v:
    case Fl.Val.nil{}:
      Ssim_ro.leaf.holds(h, Sl.Wd.of(v), {==})
    case Fl.Val.lab{+k1}:
      Ssim_ro.leaf.holds(h, Sl.Wd.of(v), {==})
    case Fl.Val.rfl{}:
      Ssim_ro.leaf.holds(h, Sl.Wd.of(v), {==})
    case Fl.Val.opq{}:
      Ssim_ro.leaf.holds(h, Sl.Wd.of(v), {==})
    case Fl.Val.tup{_, _, _}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{+k1, Fl.Val.nil{}}:
      Ssim_ro.leaf.holds(h, Nt.Wd.ctor{k1}, {==})
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.nat{+n1}:
      Ssim_ro.leaf.holds(h, Sl.Wd.of(v), {==})
    case Fl.Val.u32{U32{+w1}}:
      Ssim_ro.leaf.holds(h, Nt.Wd.u32{w1}, {==})
    case Fl.Val.word{+n1, +w1}:
      Ssim_ro.leaf.holds(h, Sl.Wd.of(v), {==})
    case Fl.Val.odd{+k1}:
      Ssim_ro.leaf.holds(h, Sl.Wd.of(v), {==})
    case Fl.Val.fun{+f1, Fl.Val.nil{}}:
      Ssim_ro.leaf.holds(h, Nt.Wd.fun{f1}, {==})
    case Fl.Val.fun{_, Fl.Val.con{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.lab{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.rfl{}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.opq{}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.tup{_, _, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.ctor{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.nat{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.u32{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.word{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.odd{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.fun{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.fun{_, Fl.Val.exp{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{+f1, Fl.Val.nil{}}:
      Ssim_ro.leaf.holds(h, Nt.Wd.exp{f1}, {==})
    case Fl.Val.exp{_, Fl.Val.con{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.lab{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.rfl{}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.opq{}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.tup{_, _, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.ctor{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.nat{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.u32{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.word{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.odd{_}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.fun{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.exp{_, Fl.Val.exp{_, _}}:
      ff.holds(h, v, flat)
    case Fl.Val.con{_, _}:
      ff.holds(h, v, flat)

def flat.good(v: Fl.Val, flat: K.Yes(Fl.Val.is_flat(v))) -> K.Yes(Re.is_good.value(v)):
  match v:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.nil{}}:
      {==}
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.nat{_}:
      flat
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      flat
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, Fl.Val.nil{}}:
      {==}
    case Fl.Val.fun{_, Fl.Val.con{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.lab{_}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.rfl{}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.opq{}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.tup{_, _, _}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.ctor{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.nat{_}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.u32{_}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.word{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.odd{_}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.fun{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.fun{_, Fl.Val.exp{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.nil{}}:
      {==}
    case Fl.Val.exp{_, Fl.Val.con{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.lab{_}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.rfl{}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.opq{}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.tup{_, _, _}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.ctor{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.nat{_}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.u32{_}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.word{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.odd{_}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.fun{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.exp{_, Fl.Val.exp{_, _}}:
      ff.Yes(v, flat)
    case Fl.Val.con{_, _}:
      ff.Yes(v, flat)

# Points
# ------

# a point in the code of a block: Select's environment env, the frame k and the number n of
# locals; the locals ls and the heap h; the values e and the frames fs of Flow
type Pt is Data:
  Pt{env: Sl.Env, k: Nt.Exp, n: Nat, ls: List<&2, Nt.Wd>, h: Ss.Here, e: Fl.Val, fs: List<&2, Fl.Frame>}

# the locals and the heap at p are those of Flow's values, and there is room for a words
def At(+x: Ss.Fix, p: Pt, +a: Nat) -> Data:
  match p:
    case Pt{+env, k, +n, +ls, +h, +e, +fs}:
      Gc.And(Ss.Here.live(x, h), Gc.And(Ss.Here.room(h, a), Gc.And({List.length(&2, Nt.Wd, ls) == n : Nat}, Gc.And(Se.Env.rel(e, env, 0n, ls, h),
        Gc.And(Se.Exp.holds(k, Re.Frames.tree(fs), ls, h), Gc.And(K.Yes(Re.is_good.held(e)), K.Yes(Re.Frames.are_good(fs))))))))

# one more local, and the heap i
def Pt.local(p: Pt, w: Nt.Wd, i: Ss.Here) -> Pt:
  match p:
    case Pt{env, k, n, ls, _, e, fs}:
      Pt{env, k, 1n+n, Nt.Wds.snoc(ls, w), i, e, fs}

# one more value v, which the expression x gives
def Pt.value(p: Pt, x: Nt.Exp, v: Fl.Val) -> Pt:
  match p:
    case Pt{env, k, n, ls, h, e, fs}:
      Pt{Sl.Env.snoc(env, x), k, n, ls, h, Fl.Val.snoc(e, v), fs}

# one more frame f, which the expression x gives
def Pt.frame(p: Pt, x: Nt.Exp, f: Fl.Frame) -> Pt:
  match p:
    case Pt{env, _, n, ls, h, e, fs}:
      Pt{env, x, n, ls, h, e, Con{f, fs}}

def Pt.env(p: Pt) -> Sl.Env:
  match p:
    case Pt{env, _, _, _, _, _, _}:
      env

def Pt.k(p: Pt) -> Nt.Exp:
  match p:
    case Pt{_, k, _, _, _, _, _}:
      k

def Pt.n(p: Pt) -> Nat:
  match p:
    case Pt{_, _, n, _, _, _, _}:
      n

def Pt.ls(p: Pt) -> List<&2, Nt.Wd>:
  match p:
    case Pt{_, _, _, ls, _, _, _}:
      ls

def Pt.h(p: Pt) -> Ss.Here:
  match p:
    case Pt{_, _, _, _, h, _, _}:
      h

def Pt.e(p: Pt) -> Fl.Val:
  match p:
    case Pt{_, _, _, _, _, e, _}:
      e

def Pt.fs(p: Pt) -> List<&2, Fl.Frame>:
  match p:
    case Pt{_, _, _, _, _, _, fs}:
      fs

def good.snoc(e: Fl.Val, +v: Fl.Val, +good: K.Yes(Re.is_good.held(e)), +g: K.Yes(Re.is_good.value(v))) -> K.Yes(is_good.snoc(e, v)):
  match e:
    case Fl.Val.nil{}:
      K.and.i(Re.is_good.value(v), True{}, g, {==})
    case Fl.Val.con{+a, +b}:
      K.and.i(Re.is_good.value(a), is_good.snoc(b, v), Gl.held.good(a, b, good), good.snoc(b, v, Gl.held.rest(a, b, good), g))
    case Fl.Val.lab{_}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.rfl{}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.opq{}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.tup{_, _, _}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.ctor{_, _}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.nat{_}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.u32{_}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.word{_, _}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.odd{_}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.fun{_, _}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)
    case Fl.Val.exp{_, _}:
      K.ff({is_good.snoc(e, v) == True{} : Bool}, good)


def good.at(e: Fl.Val, i: Nat, +v: Fl.Val, +h: K.Yes(Re.is_good.held(e)), at: {Fl.Val.at(e, i) == Some{v} : Maybe<&2, Fl.Val>}) -> K.Yes(Re.is_good.value(v)):
  match e i:
    case Fl.Val.con{+a, +b} 0n:
      %K.some.inj(Fl.Val, a, v, at) : K.Yes(Re.Val.is_good(_, Re.Place.value{}))
      Gl.held.good(a, b, h)
    case Fl.Val.con{+a, +b} 1n+j:
      good.at(b, j, v, Gl.held.rest(a, b, h), at)
    case Fl.Val.nil{} _:
      some.Yes(v, at)
    case Fl.Val.lab{_} _:
      some.Yes(v, at)
    case Fl.Val.rfl{} _:
      some.Yes(v, at)
    case Fl.Val.opq{} _:
      some.Yes(v, at)
    case Fl.Val.tup{_, _, _} _:
      some.Yes(v, at)
    case Fl.Val.ctor{_, _} _:
      some.Yes(v, at)
    case Fl.Val.nat{_} _:
      some.Yes(v, at)
    case Fl.Val.u32{_} _:
      some.Yes(v, at)
    case Fl.Val.word{_, _} _:
      some.Yes(v, at)
    case Fl.Val.odd{_} _:
      some.Yes(v, at)
    case Fl.Val.fun{_, _} _:
      some.Yes(v, at)
    case Fl.Val.exp{_, _} _:
      some.Yes(v, at)

def at.local(+x: Ss.Fix, +a: Nat, +b: Nat, p: Pt, at: At(x, p, Nat.add(a, b)), +w: Nt.Wd, +i: Ss.Here, live: Ss.Here.live(x, i), +after: Ss.Here.after(a, Pt.h(p), i)) -> At(x, Pt.local(p, w, i), b):
  match p at:
    case Pt{+env, +k, _, +ls, +h, +e, +fs} Tuple{_, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, gf}}}}}}:
      (live, (Sh.room.after(a, h, i, after, b, room), ((%len : {Te.length.of3(ls, w) == 1n+_ : Nat}; Se.length.snoc(ls, w)),
        (Se.rel.next(e, env, 0n, ls, h, i, a, after, w, rel), (Se.exp.next(k, Re.Frames.tree(fs), ls, h, i, a, after, w, top), (ge, gf))))))

def at.value(+x: Ss.Fix, +a: Nat, p: Pt, at: At(x, p, a), +z: Nt.Exp, +v: Fl.Val, holds: Se.Exp.holds(z, Re.Tree.of(v), Pt.ls(p), Pt.h(p)), good: K.Yes(Re.is_good.value(v))) -> At(x, Pt.value(p, z, v), a):
  match p at:
    case Pt{+env, _, _, +ls, +h, +e, _} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, gf}}}}}}:
      (live, (room, (len, (Se.rel.more(e, env, z, v, 0n, ls, h, rel, holds), (top, (good.snoc(e, v, ge, good), gf))))))

def at.frame(+x: Ss.Fix, +a: Nat, p: Pt, at: At(x, p, a), +z: Nt.Exp, +f: Nt.Fn, +vs: Fl.Val, holds: Se.Exp.holds(z, Re.Frames.tree(Con{Fl.Frame{f, vs}, Pt.fs(p)}), Pt.ls(p), Pt.h(p)),
  good: K.Yes(Re.is_good.held(vs))) -> At(x, Pt.frame(p, z, Fl.Frame{f, vs}), a):
  match p at:
    case Pt{_, _, _, _, _, _, +fs} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{_, Tuple{ge, gf}}}}}}:
      (live, (room, (len, (rel, (holds, (ge, K.and.i(Re.is_good.held(vs), Re.Frames.are_good(fs), good, gf)))))))

# the word in the newest local
def at.last(+x: Ss.Fix, +a: Nat, p: Pt, at: At(x, p, a), +w: Nt.Wd, +i: Ss.Here, +z: Gc.Tree, holds: Ss.Here.holds(i, z, w)) -> Se.Exp.holds(Nt.Exp.loc{Pt.n(p)}, z, Pt.ls(Pt.local(p, w, i)), i):
  match p at:
    case Pt{_, _, _, +ls, _, _, _} Tuple{_, Tuple{_, Tuple{len, _}}}:
      (w, ((%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)), holds))
