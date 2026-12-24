# flat: the load of some blocks is a sum
# ======================================
#
# The WASM-measure load of blocks is Sum(bs), and the x86-64 object load of those blocks
# is at most 128 * Sum(bs).

import Base
import ../../shared/wasm/kit.bend as Kt
import ../../Naive/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Link/proofs/out.bend as Ou
import ../../Build/proofs/status_code.bend as Sc
import ./plain.bend as Pl
import ./weight_spec.bend as Ws
import ./wasm_size.bend as Wz

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Fun.load(f: Nt.Fun) -> Nat:
  Wz.Fun.load(f)

def Sum(bs: List<&2, Fl.Block>) -> Nat:
  Wz.Sum(bs)

def load(+bs: List<&2, Fl.Block>) -> {Ws.Blocks.load(bs) == Sum(bs) : Nat}:
  {==}

def with.load(o: Ob.Out, +t: U32, +n: Nat, +z: Nat, +bs: List<&2, Ob.Body>) -> {Pl.Obj.load(Ob.Obj.with(o, t, n, z, bs)) == Nat.add(52n+Ou.size(o), Pl.Bodies.load(bs)) : Nat}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def add.load(b: Em.Body, o: Ob.Obj) -> Le(Pl.Obj.load(Ob.Obj.add(b, o)), Nat.add(Nat.mul(128n, 7n+Wz.Fun.size(b)), Pl.Obj.load(o))):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +z, +bs, +tb}:
      +f = {Em.Body{t, ls, xs} : Em.Body}
      +o0 = Sc.Fun.out(f, tb)
      +to = Ob.If.u32(U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648), u => t, u => 4294967295)
      %Equal.sym(Nat, Pl.Obj.load(Ob.Obj.with(o0, to, n, z, bs)), Nat.add(52n+Ou.size(o0), Pl.Bodies.load(bs)), with.load(o0, to, n, z, bs)) : Le(_, Nat.add(Nat.mul(128n, 7n+Wz.Fun.size(f)), Pl.Bodies.load(bs)))
      Li.lin([Ou.size(o0), Sc.Fun.size(f), Wz.Fun.size(f), Pl.Bodies.load(bs)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{52n}, Li.Ex.v{1n}}, Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{2n}}}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.v{0n}}, Li.Ex.v{3n}},
        Li.Ex.add{Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}},
        {==}, (Sc.fun.size(f, tb), (Wz.x86.le.wasm(f), {==})))

def funs.load(bs: List<&2, Fl.Block>, +o: Ob.Obj) -> Le(Pl.Obj.load(Ob.Obj.funs(Sl.Blocks.each(bs), o)), Nat.add(Nat.mul(128n, Sum(bs)), Pl.Obj.load(o))):
  match bs:
    case Nil{}:
      Kt.le.refl(Pl.Obj.load(o))
    case Con{+b, +rest}:
      +f = Em.Fun.put(Sl.Block.fun(b))
      +x = Fun.load(Sl.Block.fun(b))
      +r = Sum(rest)
      +o2 = Ob.Obj.add(f, o)
      Li.lin([Pl.Obj.load(Ob.Obj.funs(Sl.Blocks.each(rest), o2)), Pl.Obj.load(o2), Pl.Obj.load(o), x, r],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{128n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{128n, Li.Ex.v{3n}}, Li.Ex.v{2n}}}],
        Li.Ex.v{0n},
        Li.Ex.add{Li.Ex.mul{128n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{2n}},
        {==}, (funs.load(rest, o2), (add.load(f, o), {==})))

# FACT: the x86-64 load of blocks is at most 128 * their WASM load sum
def x86.load(+bs: List<&2, Fl.Block>) -> Le(Pl.Obj.load(Ob.Obj.of(Sl.Blocks.each(bs))), Nat.mul(128n, Sum(bs))):
  %Kt.add.zero(Nat.mul(128n, Sum(bs))) : Le(Pl.Obj.load(Ob.Obj.of(Sl.Blocks.each(bs))), _)
  funs.load(bs, Ob.Obj.empty())
