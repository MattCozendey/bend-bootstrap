# roles: what the writer of a block does with an entry of one word
# ================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../codec.bend as Cd
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_items.bend as I
import ./block_put.bend as Pu
import ./block_step.bend as St

def Mem() -> Data:
  List<&2, Nt.Wd>

def Bits(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

# The writer at its next entry
# ----------------------------

# the run of Fun.next: k words are in the row, the stack ends at t, and n words more may come
def Run(+fs: List<&2, Nt.Fun>, +b: Nat, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +z: Nat, +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.next(b)}, St.Args(a, k, t, z, n), Hp.State.of(m, r, g), fs)

def Then(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.let{_, d}:
      d
    case Nt.Ins.if{_, _, _, _, d}:
      d
    case d:
      d

# the code of Fun.next when it has the two words of the entry
def Entry(+b: Nat) -> Nt.Ins:
  Then(Then(Then(Then(Do.Fun.body(Bl.Fun.next(b))))))

def Locs(+a: Nat, +k: Nat, +t: Nat, +z: Nat, +n: Nat, +w: Nt.Wd, +f: Nt.Wd) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{a}, Nt.Wd.num{Pu.At(k, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{z}, Nt.Wd.num{n}, Nt.Wd.adr{t}, w, f]

def sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def minus.two(+t: Nat, fit: {Nt.Nat.fits(t) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+t}, Nt.Wd.num{2n}) == Some{Nt.Wd.adr{t}} : Maybe<&2, Nt.Wd>}:
  %sub.zero(t) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+t}, Nt.Wd.num{2n}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
  O.minus(2n+t, 2n, K.le.of_zero(t), (%Equal.sym(Nat, Nat.sub(t, 0n), t, sub.zero(t)) : {Nt.Nat.fits(_) == True{} : Bool}; fit))

def load.is(+m: Mem(), +pages: Nat, +end: Nat, +t: Nat, +i: Nat, +w: Nt.Wd, ge: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, h: Gc.Le(1n+Nat.add(i, t), end), e: {Nt.Mem.get(m, Nat.add(i, t)) == w : Nt.Wd}) ->
  {Nt.Mem.load(m, pages, Nt.Wd.adr{t}, i) == Some{w} : Maybe<&2, Nt.Wd>}:
  %e : {Nt.Mem.load(m, pages, Nt.Wd.adr{t}, i) == Some{_} : Maybe<&2, Nt.Wd>}
  O.load(m, pages, end, t, i, ge, h)

def entry(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +w: Nt.Wd, +f: Nt.Wd, +ew: {Nt.Mem.get(m, t) == w : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == f : Nt.Wd}, +res: Nt.Res, h: Do.Does(Entry(b), q, Locs(a, k, t, z, n, w, f), Hp.State.of(m, r, g), fs, res)) ->
  {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == res : Nt.Res}:
  Do.fun.run(Bl.Fun.next(b), q, St.Args(a, k, 2n+t, z, n), Hp.State.of(m, r, g), fs, res, here, {==},
    Inr{(O.some(Bool, Nat.is_eq(2n+t, z), False{}, I.more.ne(2n+t, z, K.le.trans(z, t, 1n+t, zt, L.le.up(1n, t)))),
      (Nt.Wd.adr{t}, (minus.two(t, Ft.below(t, end, cap, K.le.trans(t, 2n+t, end, L.le.up(2n, t), te))),
        (w, (load.is(m, Hp.Eng.pages(g), end, t, 0n, w, ge, K.le.trans(1n+t, 2n+t, end, L.le.up(1n, 1n+t), te), ew),
          (f, (load.is(m, Hp.Eng.pages(g), end, t, 1n, f, ge, te, ef), h)))))))})

# a number in all the memories
def each.is(ms: List<&2, Mem()>, +x: U32, +ls: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w: Word(32n), +e: {U32{w} == x : U32}) -> Pu.Each(Cd.Exp.u32(x), ls, ms, r, g, Nt.Wd.u32{w}):
  %e : Pu.Each(Cd.Exp.u32(_), ls, ms, r, g, Nt.Wd.u32{w})
  St.num(ms, ls, r, g, w)

# Values of one word
# ------------------

def nil(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +ew: {Nt.Mem.get(m, t) == Nt.Wd.nil{} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(12)))) : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.nil{}, Nt.Wd.num{0n}, ew, ef, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(12)))),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, St.leaf(b, Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.nil()), q, Locs(a, k, t, z, n, Nt.Wd.nil{}, Nt.Wd.num{0n}), fs, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(12)))), r, g, end, ge, cap, m, a, k, t, z, n, Bits(0), Bits(12), two, lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(12))), St.Mems(m, Nat.add(k, a), Bits(0), Bits(12))}, 1n, Locs(a, k, t, z, n, Nt.Wd.nil{}, Nt.Wd.num{0n}), r, g, Nt.Wd.num{Pu.At(k, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})})})})})})

def rfl(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +ew: {Nt.Mem.get(m, t) == Nt.Wd.rfl{} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(1)))) : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.rfl{}, Nt.Wd.num{0n}, ew, ef, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(1)))),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, St.leaf(b, Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.rfl()), q, Locs(a, k, t, z, n, Nt.Wd.rfl{}, Nt.Wd.num{0n}), fs, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(1)))), r, g, end, ge, cap, m, a, k, t, z, n, Bits(0), Bits(1), two, lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(1))), St.Mems(m, Nat.add(k, a), Bits(0), Bits(1))}, 1n, Locs(a, k, t, z, n, Nt.Wd.rfl{}, Nt.Wd.num{0n}), r, g, Nt.Wd.num{Pu.At(k, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})})})})})})})})})})})})

def opq(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +ew: {Nt.Mem.get(m, t) == Nt.Wd.opq{} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(2)))) : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.opq{}, Nt.Wd.num{0n}, ew, ef, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(2)))),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, St.leaf(b, Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.opq()), q, Locs(a, k, t, z, n, Nt.Wd.opq{}, Nt.Wd.num{0n}), fs, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(2)))), r, g, end, ge, cap, m, a, k, t, z, n, Bits(0), Bits(2), two, lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(2))), St.Mems(m, Nat.add(k, a), Bits(0), Bits(2))}, 1n, Locs(a, k, t, z, n, Nt.Wd.opq{}, Nt.Wd.num{0n}), r, g, Nt.Wd.num{Pu.At(k, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})})})})})})})})})})})})})})

def hole(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +ew: {Nt.Mem.get(m, t) == Nt.Wd.none{} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(18)))) : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.none{}, Nt.Wd.num{0n}, ew, ef, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(18)))),
    Inr{({==}, Inl{({==}, Inl{({==}, St.leaf(b, Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.hole()), q, Locs(a, k, t, z, n, Nt.Wd.none{}, Nt.Wd.num{0n}), fs, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(18)))), r, g, end, ge, cap, m, a, k, t, z, n, Bits(0), Bits(18), two, lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(k, a), St.Raw(Bits(0), Bits(18))), St.Mems(m, Nat.add(k, a), Bits(0), Bits(18))}, 1n, Locs(a, k, t, z, n, Nt.Wd.none{}, Nt.Wd.num{0n}), r, g, Nt.Wd.num{Pu.At(k, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})})

def u32(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +x: Word(32n), +ew: {Nt.Mem.get(m, t) == Nt.Wd.u32{x} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(x, Bits(8)))) : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.u32{x}, Nt.Wd.num{0n}, ew, ef, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(x, Bits(8)))),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inl{({==}, St.leaf(b, Rt.L(1n), Rt.L(6n), Cd.Exp.u32(Bl.Tag.u32()), q, Locs(a, k, t, z, n, Nt.Wd.u32{x}, Nt.Wd.num{0n}), fs, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(x, Bits(8)))), r, g, end, ge, cap, m, a, k, t, z, n, x, Bits(8), two, lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(k, a), St.Raw(x, Bits(8))), St.Mems(m, Nat.add(k, a), x, Bits(8))}, 1n, Locs(a, k, t, z, n, Nt.Wd.u32{x}, Nt.Wd.num{0n}), r, g, Nt.Wd.num{Pu.At(k, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})})})})

def nat.fit(+i: Nat, +x: Word(32n), e: {U32{x} == U32.from_nat(i) : U32}) -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Nt.Wd.nat{i}, Nt.Wd.none{}) == Some{Nt.Wd.u32{x}} : Maybe<&2, Nt.Wd>}:
  %e : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Some{Nt.Number.wd(Nt.Number.u32{_})}, w => Nt.Wd.fit(w)) == Some{Nt.Wd.u32{x}} : Maybe<&2, Nt.Wd>}
  {==}

def nat(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +i: Nat, +x: Word(32n), +e: {U32{x} == U32.from_nat(i) : U32}, +ew: {Nt.Mem.get(m, t) == Nt.Wd.nat{i} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(x, Bits(7)))) : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.nat{i}, Nt.Wd.num{0n}, ew, ef, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(x, Bits(7)))),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, St.leaf(b, Rt.L(1n), Bl.Low(Nt.Prim.u32_from_nat{}, Rt.L(6n)), Cd.Exp.u32(Bl.Tag.nat()), q, Locs(a, k, t, z, n, Nt.Wd.nat{i}, Nt.Wd.num{0n}), fs, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(x, Bits(7)))), r, g, end, ge, cap, m, a, k, t, z, n, x, Bits(7), two, lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(k, a), St.Raw(x, Bits(7))), St.Mems(m, Nat.add(k, a), x, Bits(7))}, 1n, Locs(a, k, t, z, n, Nt.Wd.nat{i}, Nt.Wd.num{0n}), r, g, Nt.Wd.num{Pu.At(k, 0n)}, {==}), (nat.fit(i, x, e), (nat.fit(i, x, e), (nat.fit(i, x, e), (nat.fit(i, x, e), Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})})})})})

def lab(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +j: Nm.Name(), +v: Word(32n), +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.label(b)}, [Nt.Wd.lab{j}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.u32{v}, Hp.State.of(m, r, g)} : Nt.Res}, +ew: {Nt.Mem.get(m, t) == Nt.Wd.lab{j} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(v, Bits(0)))) : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.lab{j}, Nt.Wd.num{0n}, ew, ef, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(v, Bits(0)))),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, ([Nt.Wd.lab{j}], (Nt.Wd.u32{v}, (Hp.State.of(m, r, g), ({==}, (found, Inr{({==}, St.leaf(b, Rt.L(1n), Rt.L(8n), Cd.Exp.u32(Bl.Tag.lab()), q, [Nt.Wd.adr{a}, Nt.Wd.num{Pu.At(k, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{z}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.lab{j}, Nt.Wd.num{0n}, Nt.Wd.u32{v}], fs, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(v, Bits(0)))), r, g, end, ge, cap, m, a, k, t, z, n, v, Bits(0), two, lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(k, a), St.Raw(v, Bits(0))), St.Mems(m, Nat.add(k, a), v, Bits(0))}, 1n, [Nt.Wd.adr{a}, Nt.Wd.num{Pu.At(k, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{z}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.lab{j}, Nt.Wd.num{0n}, Nt.Wd.u32{v}], r, g, Nt.Wd.num{Pu.At(k, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))}))))))})})})})})})})})

def lab.no(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +j: Nm.Name(), +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.label(b)}, [Nt.Wd.lab{j}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}, +ew: {Nt.Mem.get(m, t) == Nt.Wd.lab{j} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.lab{j}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)},
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, ([Nt.Wd.lab{j}], (Nt.Wd.none{}, (Hp.State.of(m, r, g), ({==}, (found, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))})})})})})})})})

def ctor(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +j: Nm.Name(), +v: Word(32n), +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.label(b)}, [Nt.Wd.lab{j}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.u32{v}, Hp.State.of(m, r, g)} : Nt.Res}, +ew: {Nt.Mem.get(m, t) == Nt.Wd.ctor{j} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(v, Bits(6)))) : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.ctor{j}, Nt.Wd.num{0n}, ew, ef, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(v, Bits(6)))),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, Inl{({==}, ([Nt.Wd.lab{j}], (Nt.Wd.u32{v}, (Hp.State.of(m, r, g), ({==}, (found, Inr{({==}, St.leaf(b, Rt.L(1n), Rt.L(8n), Cd.Exp.u32(Bl.Tag.ctor()), q, [Nt.Wd.adr{a}, Nt.Wd.num{Pu.At(k, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{z}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ctor{j}, Nt.Wd.num{0n}, Nt.Wd.u32{v}], fs, Run(fs, b, r, g, a, z, q, 1n+k, t, n, Nt.Wds.set(m, Nat.add(k, a), St.Raw(v, Bits(6)))), r, g, end, ge, cap, m, a, k, t, z, n, v, Bits(6), two, lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(k, a), St.Raw(v, Bits(6))), St.Mems(m, Nat.add(k, a), v, Bits(6))}, 1n, [Nt.Wd.adr{a}, Nt.Wd.num{Pu.At(k, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{z}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ctor{j}, Nt.Wd.num{0n}, Nt.Wd.u32{v}], r, g, Nt.Wd.num{Pu.At(k, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))}))))))})})})})})})})})})})})})})

def ctor.no(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +j: Nm.Name(), +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.label(b)}, [Nt.Wd.lab{j}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}, +ew: {Nt.Mem.get(m, t) == Nt.Wd.ctor{j} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.ctor{j}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)},
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, Inl{({==}, ([Nt.Wd.lab{j}], (Nt.Wd.none{}, (Hp.State.of(m, r, g), ({==}, (found, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))})})})})})})})})})})})})})

# Values that do not go over
# --------------------------

def fun.no(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +f: Nt.Fn, +ew: {Nt.Mem.get(m, t) == Nt.Wd.fun{f} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.fun{f}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)},
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})})})})})})})})})})})})})})

def exp.no(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +f: Nt.Fn, +ew: {Nt.Mem.get(m, t) == Nt.Wd.exp{f} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.exp{f}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)},
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})})})})})})})})})})})})})})})

def odd.no(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +j: Nm.Name(), +ew: {Nt.Mem.get(m, t) == Nt.Wd.odd{j} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.odd{j}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)},
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, Inr{({==}, (Nt.Wd.none{}, ({==}, {==})))})})})})})})})})})})})})})

def arr.no(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +x: Nat, +s: Nat, +l: Nat, +o: Bool, +ew: {Nt.Mem.get(m, t) == Nt.Wd.arr{x, s, l, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.arr{x, s, l, o}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)},
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})})})})})})})})})})})

def fun.cell.no(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +d: Bool, +x: Nat, +o: Bool, +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.fun{}, d, x, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.ptr{Nt.Cell.fun{}, d, x, o}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)},
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})})})})})

def exp.cell.no(+fs: List<&2, Nt.Fun>, +b: Nat, +here: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +z: Nat, +two: Gc.Le(2n, a), +q: Nat, +k: Nat, +t: Nat, +n: Nat, +m: Mem(), +lt: Gc.Le(1n+Nat.add(k, a), end), +zt: Gc.Le(z, t), +te: Gc.Le(2n+t, end), +d: Bool, +x: Nat, +o: Bool, +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.exp{}, d, x, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(fs, b, r, g, a, z, 1n+q, k, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}:
  entry(fs, b, here, r, g, end, ge, cap, a, z, two, q, k, t, n, m, lt, zt, te, Nt.Wd.ptr{Nt.Cell.exp{}, d, x, o}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)},
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})})})})})})
