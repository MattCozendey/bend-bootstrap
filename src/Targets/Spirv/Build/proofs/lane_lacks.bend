import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/low_seen.bend as Lo
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_rooted.bend as Lr
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_block.bend as Bl
import ./lane_here.bend as He
import ./lane_roots.bend as Ro
import ./lane_new.bend as Nw

# No watched word points to a new frame
# =====================================

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def no.less(a: Nat, h: Gc.Le(1n+a, a)) -> Empty:
  match a h:
    case 0n e:
      K.ff(Empty, e)
    case 1n+(+p) e:
      no.less(p, e)

# two addresses, one of them outside of a cell that has the other one
def not.eq(b: Bool, +a: Nat, +c: Nat, +n: Nat, +some: Gc.Le(1n, n), +e: {Nat.is_eq(a, c) == b : Bool}, h: Gc.Alt(Gc.Le(1n+a, c), Gc.Le(Nat.add(n, c), a))) -> {b == False{} : Bool}:
  match b h:
    case False{} _:
      {==}
    case True{} Inl{l}:
      Empty.absurd({True{} == False{} : Bool}, no.less(a, (%Equal.sym(Nat, a, c, K.eq.nat(a, c, e)) : Gc.Le(1n+a, _); l)))
    case True{} Inr{l}:
      Empty.absurd({True{} == False{} : Bool}, no.less(c, K.le.trans(1n+c, Nat.add(n, c), c, Nw.one.more(n, c, some), (%K.eq.nat(a, c, e) : Gc.Le(Nat.add(n, c), _); l))))

def off(+ps: Spots(), +a: Nat, +c: Nat, +n: Nat, +some: Gc.Le(1n, n), h: Hp.Spots.apart(ps, a, 1n), g: Gc.Spots.has(ps, c, n)) -> {Nat.is_eq(a, c) == False{} : Bool}:
  not.eq(Nat.is_eq(a, c), a, c, n, some, {==}, Lo.apart.one(a, 1n, ps, c, n, h, g))

def of.out(+new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +c: Nat, +n: Nat, +some: Gc.Le(1n, n), +f: Nw.Out(new, old, ks, a), -A: Data, -B: Data, -C: Data, -D: Data, -E: Data,
  h: Gc.Alt(Gc.And(Gc.Spots.has(new, c, n), A), Gc.Alt(Gc.And(Gc.Spots.has(old, c, n), B), Gc.Alt(Gc.And(Gc.Spots.has(ks, c, n), C), Gc.And(D, Gc.And({c == Rt.Bottom.frame() : Nat}, E)))))) -> {Nat.is_eq(a, c) == False{} : Bool}:
  match f h:
    case Tuple{_, Tuple{f1, _}} Inl{Tuple{g, _}}:
      off(new, a, c, n, some, f1, g)
    case Tuple{_, Tuple{_, Tuple{f2, _}}} Inr{Inl{Tuple{g, _}}}:
      off(old, a, c, n, some, f2, g)
    case Tuple{_, Tuple{_, Tuple{_, f3}}} Inr{Inr{Inl{Tuple{g, _}}}}:
      off(ks, a, c, n, some, f3, g)
    case Tuple{+l, _} Inr{Inr{Inr{Tuple{_, Tuple{e, _}}}}}:
      %Equal.sym(Nat, c, 2n, e) : {Nat.is_eq(a, _) == False{} : Bool}
      not.eq(Nat.is_eq(a, 2n), a, 2n, 2n, {==}, {==}, Inr{l})

def one(z: Gc.Tree, v: Nt.Wd, x: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +f: Nw.Out(new, old, ks, Ck.Adr(v, 0n)), h: Sh.Sees.at(z, m, new, old, ks, Gc.At.word{x})) -> Bl.Apart(v, x):
  match z v x f h:
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{+u, _, +c, _} +f0 Tuple{_, Tuple{_, Tuple{_, Tuple{+some, g}}}}:
      of.out(new, old, ks, a, c, Gc.Tree.count(xs), some, f0, Sh.Sees.at(xs, m, new, old, ks, Gc.At.list{c}), Sh.Sees.at(xs, m, Nil{}, Gc.Spots.gen(old, c), ks, Gc.At.list{c}), Gc.And(Sh.Yes(Sh.Tree.is_bare(xs)), Sh.Sees.at(xs, m, Nil{}, Nil{}, ks, Gc.At.list{c})), {u == Nt.Cell.frame{} : Nt.Cell}, Gc.And({Gc.Tree.count(xs) == 2n : Nat}, Gc.Holds.leaves(xs, m, c)), g)
    case Gc.Tree.leaf{_} Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{_, _, +c, _} _ Tuple{_, e}:
      K.ff({Nat.is_eq(a, c) == False{} : Bool}, e)
    case Gc.Tree.nil{} Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{_, _, +c, _} _ e:
      Empty.absurd({Nat.is_eq(a, c) == False{} : Bool}, e)
    case Gc.Tree.con{_, _} Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{_, _, +c, _} _ e:
      Empty.absurd({Nat.is_eq(a, c) == False{} : Bool}, e)
    case _ Nt.Wd.ctor{_} _ _ _:
      Unit{}
    case _ Nt.Wd.odd{_} _ _ _:
      Unit{}
    case _ Nt.Wd.lab{_} _ _ _:
      Unit{}
    case _ Nt.Wd.rfl{} _ _ _:
      Unit{}
    case _ Nt.Wd.opq{} _ _ _:
      Unit{}
    case _ Nt.Wd.nil{} _ _ _:
      Unit{}
    case _ Nt.Wd.nat{_} _ _ _:
      Unit{}
    case _ Nt.Wd.word{_, _} _ _ _:
      Unit{}
    case _ Nt.Wd.u32{_} _ _ _:
      Unit{}
    case _ Nt.Wd.fun{_} _ _ _:
      Unit{}
    case _ Nt.Wd.exp{_} _ _ _:
      Unit{}
    case _ Nt.Wd.none{} _ _ _:
      Unit{}
    case _ Nt.Wd.hdr{_, _} _ _ _:
      Unit{}
    case _ Nt.Wd.fwd{_} _ _ _:
      Unit{}
    case _ Nt.Wd.adr{_} _ _ _:
      Unit{}
    case _ Nt.Wd.num{_} _ _ _:
      Unit{}
    case _ Nt.Wd.arr{_, _, _, _} _ _ _:
      Unit{}
    case _ Nt.Wd.flat{_, _} _ _ _:
      Unit{}
    case _ Nt.Wd.slot{_, _} _ _ _:
      Unit{}
    case _ Nt.Wd.raw{_} _ _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.ctor{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.odd{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.lab{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.rfl{} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.opq{} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.nil{} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.nat{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.word{_, _} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.u32{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.fun{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.exp{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.none{} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.hdr{_, _} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.fwd{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.adr{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.num{_} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.slot{_, _} _ _:
      Unit{}
    case _ Nt.Wd.ptr{_, _, _, _} Nt.Wd.raw{_} _ _:
      Unit{}

def all(zs: Gc.Tree, +v: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +f: Nw.Out(new, old, ks, Ck.Adr(v, 0n)), h: Sh.Sees.at(zs, m, new, old, ks, Gc.At.list{a})) -> Bl.Lacks(Hp.Mem.words(Gc.Tree.count(zs), m, a), v):
  match zs h:
    case Gc.Tree.nil{} _:
      Unit{}
    case Gc.Tree.con{+z, +rest} Tuple{g, gs}:
      (one(z, v, Nt.Mem.get(m, a), m, new, old, ks, f, g), all(rest, v, m, new, old, ks, 1n+a, f, gs))
    case Gc.Tree.leaf{_} e:
      Empty.absurd(Bl.Lacks(Hp.Mem.words(Gc.Tree.count(Gc.Tree.leaf{Nt.Wd.nil{}}), m, a), v), e)
    case Gc.Tree.cell{_, _, _} e:
      Empty.absurd(Bl.Lacks(Hp.Mem.words(Gc.Tree.count(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.nil{}}), m, a), v), e)

def seen(+ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +y: Gc.Tree, +i: Nat, +v: Nt.Wd, +ct: {Gc.Tree.count(y) == i : Nat}, +f: Nw.Out(new, old, ks, Ck.Adr(v, 0n)), h: He.Seen(ks, w, x, m, new, old, y)) -> Bl.Lacks(Hp.Mem.words(i, m, 1n+w), v):
  (_, (_, g)) = h
  %ct : Bl.Lacks(Hp.Mem.words(_, m, 1n+w), v)
  all(y, v, m, new, old, ks, 1n+w, f, g)

def stand(+ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +zs: Gc.Tree, +i: Nat, +v: Nt.Wd, +ct: {Gc.Tree.count(zs) == i : Nat}, +f: Nw.Out(new, old, ks, Ck.Adr(v, 0n)), h: Ah.Stand(z => He.Seen(ks, w, x, m, new, old, z), m, zs)) -> Bl.Lacks(Hp.Mem.words(i, m, 1n+w), v):
  match h:
    case Inl{g}:
      seen(ks, w, x, m, new, old, zs, i, v, ct, f, g)
    case Inr{Tuple{+ds, Tuple{_, Tuple{+y, Tuple{rep, g}}}}}:
      seen(ks, w, x, m, new, old, y, i, v, Equal.trans(Nat, Gc.Tree.count(y), Gc.Tree.count(zs), i, Equal.sym(Nat, Gc.Tree.count(zs), Gc.Tree.count(y), Ro.rep.count(ds, zs, y, rep)), ct), f, g)

# LEMMA: the run that starts with the watched frames zs in the memory m, and ends at the call d in the memory n with the same watched words
def news(+w: Nat, +i: Nat, +c: Ss.Call, +d: Ss.Call, +v: Nt.Wd, +n: Words(), +ks: Spots(), +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +zs: Gc.Tree, +le: Gc.Le(i, Gc.Tree.count(zs)), +same: {Hp.Mem.words(i, n, 1n+w) == Hp.Mem.words(i, m, 1n+w) : Words()}, h: Ah.Stand(z => He.Seen(ks, w, x, m, new, old, z), m, Lc.take(i, zs)),
  f: Gc.Alt(Gc.Le(Bl.Len(S.Call.frames(d)), Bl.Len(Bl.Call.below(c))), Nw.Out(new, old, ks, Ck.Adr(v, 0n)))) -> Bl.Frames.new(w, i, c, d, v, n):
  match f:
    case Inl{l}:
      Inl{l}
    case Inr{+g}:
      Inr{(%Equal.sym(Words(), Hp.Mem.words(i, n, 1n+w), Hp.Mem.words(i, m, 1n+w), same) : Bl.Lacks(_, v); stand(ks, w, x, m, new, old, Lc.take(i, zs), i, v, Lr.take.count(i, zs, le), g, h))}

def news.at(-A: Data, -B: Data, +w: Nat, +i: Nat, +c: Ss.Call, +d: Ss.Call, +v: Nt.Wd, +n: Words(), +ks: Spots(), +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +zs: Gc.Tree, +le: Gc.Le(i, Gc.Tree.count(zs)), sw: Gc.And(A, Gc.And(B, {Hp.Mem.words(i, n, 1n+w) == Hp.Mem.words(i, m, 1n+w) : Words()})), h: Ah.Stand(z => He.Seen(ks, w, x, m, new, old, z), m, Lc.take(i, zs)),
  f: Gc.Alt(Gc.Le(Bl.Len(S.Call.frames(d)), Bl.Len(Bl.Call.below(c))), Nw.Out(new, old, ks, Ck.Adr(v, 0n)))) -> Bl.Frames.new(w, i, c, d, v, n):
  (_, (_, +same)) = sw
  news(w, i, c, d, v, n, ks, x, m, new, old, zs, le, same, h, f)
