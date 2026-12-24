# arrays: Rt.array.new
# =====================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_push.bend as Au
import ./arr_dir.bend as Ad
import ./arr_num.bend as An
import ./arr_state.bend as As
import ./arr_fill.bend as Af

import ./gc_num.bend as Gn
import ../../shared/wasm/half.bend as H
import ./arr_tree.bend as At
import ./arr_room.bend as Ar
import ./arr_seal.bend as Ase

import ./arr_made.bend as Ad2

import ./arr_copy.bend as Ac

# The number of elements
# ----------------------

def Shls(n: Nat) -> Data:
  match n:
    case 0n:
      {U32.shln(1, 0n) == An.Pow(0n) : U32}
    case 1n+(+p):
      Sp.And({U32.shln(1, 1n+p) == An.Pow(1n+p) : U32}, Shls(p))

def shls.at(n: Nat, +k: Nat, h: Shls(n), le: Sp.Alt(Sp.Le(n, k), Sp.Le(1n+k, n)), +top: Sp.Le(k, n)) -> {U32.shln(1, k) == An.Pow(k) : U32}:
  match n h le:
    case 0n h0 _:
      %Equal.sym(Nat, k, 0n, K.le.zero(k, top)) : {U32.shln(1, _) == An.Pow(_) : U32}
      h0
    case 1n+(+p) Tuple{e, _} Inl{l}:
      %L.le.anti(1n+p, k, l, top) : {U32.shln(1, _) == An.Pow(_) : U32}
      e
    case 1n+(+p) Tuple{_, more} Inr{+l}:
      shls.at(p, k, more, M.le.or(p, k), l)

def shls() -> Shls(22n):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))))))))))))))))

def shl(+k: Nat, +deep: Sp.Le(k, Nt.Flat.depth())) -> {U32.to_nat(U32.shln(1, k)) == Nt.Flat.size(k) : Nat}:
  %Equal.sym(U32, U32.shln(1, k), An.Pow(k), shls.at(22n, k, shls(), M.le.or(22n, k), deep)) : {U32.to_nat(_) == Nt.Flat.size(k) : Nat}
  An.pow.nat(k, deep)

def New.count() -> Nt.Exp:
  Rt.Op1(Nt.Op.num{}, Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, Sl.Exp.u32(1), Rt.L(0n)})

def wd.u32(x: U32) -> {Maybe.bind(&2, Nt.Wd, Nt.Wd, Some{Nt.Number.wd(Nt.Number.u32{x})}, w => Nt.Wd.fit(w)) == Some{Nt.Number.wd(Nt.Number.u32{x})} : Maybe<&2, Nt.Wd>}:
  match x:
    case U32{_}:
      {==}

def count.at(s: Nt.State, +k: Nat, +v: Nt.Wd, +deep: Sp.Le(k, Nt.Flat.depth())) -> {Nt.State.exp(s, New.count(), [Nt.Wd.nat{k}, v]) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count.of(U32.shln(1, k), Nt.Flat.size(k), Nt.Wd.none{}, shl(k, deep), An.size.fits(k, deep))

# Whether v is a cell
# -------------------

def ptr.no(v: Nt.Wd, h: {A.Wd.is_scalar(v) == True{} : Bool}) -> {Nt.Exp.test.run(Nt.Test.ptr{}, Some{v}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}:
  match v:
    case Nt.Wd.ptr{+t, +d, +a}:
      K.ff({Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.ptr{t, d, a}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, K.and.l(False{}, True{}, K.and.r(d, False{}, h)))
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{_, _, _}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.raw{+b}:
      K.ff({Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.raw{b}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, h)
    case Nt.Wd.none{}:
      K.ff({Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.none{}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, h)
    case Nt.Wd.hdr{+n, +f}:
      K.ff({Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.hdr{n, f}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, h)
    case Nt.Wd.fwd{+a}:
      K.ff({Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.fwd{a}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, h)
    case Nt.Wd.adr{+a}:
      K.ff({Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, h)
    case Nt.Wd.num{+n}:
      K.ff({Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.num{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, h)
    case Nt.Wd.flat{+a, +b}:
      K.ff({Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.flat{a, b}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, h)
    case Nt.Wd.slot{+a, +b}:
      K.ff({Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.slot{a, b}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, h)

def ptr.yes(+t: Nt.Cell, +d: Bool, +a: Nat) -> {Nt.Exp.test.run(Nt.Test.ptr{}, Some{Nt.Wd.ptr{t, d, a}}, Some{Nt.Wd.none{}}) == Some{True{}} : Maybe<&2, Bool>}:
  {==}

# The run
# -------

def New.run(+k: Nat, +j: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.array.new()}, [Nt.Wd.nat{j}, v], s, fs)

def New.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.new()}) == Some{Rt.Fun.array.new()} : Maybe<&2, Nt.Fun>}, Sp.And(Ar.Room.found(fs), Sp.And(Af.Fill.found(fs), Ase.Seal.found(fs))))

def new.fun(+fs: List<&2, Nt.Fun>, h: New.found(fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.new()}) == Some{Rt.Fun.array.new()} : Maybe<&2, Nt.Fun>}:
  (a, _) = h
  a

def new.room(+fs: List<&2, Nt.Fun>, h: New.found(fs)) -> Ar.Room.found(fs):
  (_, (a, _)) = h
  a

def new.fill(+fs: List<&2, Nt.Fun>, h: New.found(fs)) -> Af.Fill.found(fs):
  (_, (_, (a, _))) = h
  a

def new.seal(+fs: List<&2, Nt.Fun>, h: New.found(fs)) -> Ase.Seal.found(fs):
  (_, (_, (_, a))) = h
  a

def At0() -> Nt.Exp:
  Rt.Block.at(Rt.L(3n), Rt.N(0n))

def Atn() -> Nt.Exp:
  Rt.Block.at(Rt.L(3n), Rt.L(2n))

# the code after Rt.array.room
def New.rest() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.array.fill(), [Rt.L(1n), At0(), Atn(), Rt.Num(Atn())], Rt.Go(Rt.Rt.array.seal(), [Rt.L(3n), Rt.L(2n)])}

def New.if() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(3n), Rt.Ret(Nt.Wd.none{}), New.rest())

def new.head(+q: Nat, +j: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: New.found(fs), h: D.Does(D.Fun.body(Rt.Fun.array.new()), q, [Nt.Wd.nat{j}, v], s, fs, r)) -> {New.run(1n+q, j, v, s, fs) == r : Nt.Res}:
  D.fun.run(Rt.Fun.array.new(), q, [Nt.Wd.nat{j}, v], s, fs, r, new.fun(fs, found), {==}, h)

def ptr.test(s: Nt.State, +j: Nat, +v: Nt.Wd, +b: Bool, h: {Nt.Exp.test.run(Nt.Test.ptr{}, Some{v}, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(s, Nt.Test.ptr{}, Rt.L(1n), Sl.Exp.any(), [Nt.Wd.nat{j}, v]) == Some{b} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def new.ptr.body(+q: Nat, +j: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: {Nt.State.test(s, Nt.Test.ptr{}, Rt.L(1n), Sl.Exp.any(), [Nt.Wd.nat{j}, v]) == Some{True{}} : Maybe<&2, Bool>}) ->
  D.Does(D.Fun.body(Rt.Fun.array.new()), q, [Nt.Wd.nat{j}, v], s, fs, Nt.Res.ret{Nt.Wd.none{}, s}):
  Inl{(h, Ar.ret.does(s, q, Nt.Wd.none{}, [Nt.Wd.nat{j}, v], fs))}

# LAW: an array of cells is no flat array
def new.ptr(q: Nat, +j: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: New.found(fs), some: Sp.Le(1n, q)) -> {New.run(q, j, Nt.Wd.ptr{t, d, a}, s, fs) == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}:
  match q:
    case 0n:
      K.ff({New.run(0n, j, Nt.Wd.ptr{t, d, a}, s, fs) == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}, some)
    case 1n+(+p):
      new.head(p, j, Nt.Wd.ptr{t, d, a}, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, new.ptr.body(p, j, Nt.Wd.ptr{t, d, a}, s, fs, ptr.test(s, j, Nt.Wd.ptr{t, d, a}, True{}, ptr.yes(t, d, a))))

def new.body(+q: Nat, +j: Nat, +v: Nt.Wd, +n: Nat, +z: Nat, +s: Nt.State, +x: Nt.Wd, +t: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, p: {Nt.State.test(s, Nt.Test.ptr{}, Rt.L(1n), Sl.Exp.any(), [Nt.Wd.nat{j}, v]) == Some{False{}} : Maybe<&2, Bool>},
  a: {Nt.State.exp(s, New.count(), [Nt.Wd.nat{j}, v]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, b: {Nt.State.exps(s, [Rt.Block.size(Rt.L(2n))], [Nt.Wd.nat{j}, v, Nt.Wd.num{n}]) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>},
  room: {Ar.Room.run(q, z, s, fs) == Nt.Res.ret{x, t} : Nt.Res}, g: D.Does(New.if(), q, [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, x], t, fs, r)) -> D.Does(D.Fun.body(Rt.Fun.array.new()), q, [Nt.Wd.nat{j}, v], s, fs, r):
  Inr{(p, (Nt.Wd.num{n}, (a, ([Nt.Wd.num{z}], (x, (t, (b, (room, g))))))))}

def size.at(s: Nt.State, +j: Nat, +v: Nt.Wd, +n: Nat, +fits: {Nt.Nat.fits(A.Block.size(n)) == True{} : Bool}) -> {Nt.State.exps(s, [Rt.Block.size(Rt.L(2n))], [Nt.Wd.nat{j}, v, Nt.Wd.num{n}]) == Some{[Nt.Wd.num{A.Block.size(n)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{n}, Nt.Wd.num{5n}), Some{Nt.Wd.num{5n}}), Nt.Wd.num{A.Block.size(n)}, Some{Nil{}}, Nil{}, Ase.size.exp(n, Ad2.fits.less(Nat.mul(5n, n), A.Block.size(n), L.le.up(5n, Nat.mul(5n, n)), fits), fits), {==})

def new.no(+q: Nat, +j: Nat, +v: Nt.Wd, +n: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>) -> D.Does(New.if(), q, [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, Nt.Wd.none{}], t, fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  Inl{(Ar.none.test(t, 3n, Nt.Wd.none{}, True{}, [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, Nt.Wd.none{}], {==}, {==}), Ar.ret.does(t, q, Nt.Wd.none{}, [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, Nt.Wd.none{}], fs))}

def new.yes(+q: Nat, +j: Nat, +v: Nt.Wd, +n: Nat, +b: Nat, +a: Nat, +e: Nat, +t: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res,
  es: {Nt.State.exps(t, [Rt.L(1n), At0(), Atn(), Rt.Num(Atn())], [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, Nt.Wd.num{b}]) == Some{[v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{e}]} : Maybe<&2, List<&2, Nt.Wd>>},
  fill: {Af.Fill.run(q, v, a, e, e, t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, e2: {Nt.State.exps(u, [Rt.L(3n), Rt.L(2n)], [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}]) == Some{[Nt.Wd.num{b}, Nt.Wd.num{n}]} : Maybe<&2, List<&2, Nt.Wd>>},
  h: {Ase.Seal.run(q, b, n, u, fs) == r : Nt.Res}) -> D.Does(New.if(), q, [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, Nt.Wd.num{b}], t, fs, r):
  Inr{(Ar.none.test(t, 3n, Nt.Wd.num{b}, False{}, [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, Nt.Wd.num{b}], {==}, {==}), ([v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{e}], (Nt.Wd.num{0n}, (u, (es, (fill, ([Nt.Wd.num{b}, Nt.Wd.num{n}], (e2, h))))))))}

def seal.args(u: Nt.State, +j: Nat, +v: Nt.Wd, +n: Nat, +b: Nat) -> {Nt.State.exps(u, [Rt.L(3n), Rt.L(2n)], [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}]) == Some{[Nt.Wd.num{b}, Nt.Wd.num{n}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def fill.args(t: Nt.State, +j: Nat, +v: Nt.Wd, +n: Nat, +b: Nat, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(A.Block.size(n), b), A.Flat.end(f))) ->
  {Nt.State.exps(t, [Rt.L(1n), At0(), Atn(), Rt.Num(Atn())], [Nt.Wd.nat{j}, v, Nt.Wd.num{n}, Nt.Wd.num{b}]) == Some{[v, Nt.Wd.adr{2n+b}, Nt.Wd.adr{A.Block.first(n, b)}, Nt.Wd.num{A.Block.first(n, b)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      +p = A.Block.first(n, b)
      +end = A.Flat.end(f)
      +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
      +x1 = {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{0n}, Nt.Wd.num{2n})) : Maybe<&2, Nt.Wd>}
      +x2 = {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{n}, Nt.Wd.num{2n})) : Maybe<&2, Nt.Wd>}
      +e2 = {Ac.at.exp(b, n, p, Ase.first.eq(n, b), f, c, L.lin([n, b, end], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==})) : {x2 == Some{Nt.Wd.adr{p}} : Maybe<&2, Nt.Wd>}}
      +x3 = {Nt.Exp.op.run(Nt.Op.span{}, x2, Some{Nt.Wd.adr{0n}}) : Maybe<&2, Nt.Wd>}
      +m3 = {Nt.Wds.cons(x3, Some{Nil{}}) : Maybe<&2, List<&2, Nt.Wd>>}
      +m2 = {Nt.Wds.cons(x2, m3) : Maybe<&2, List<&2, Nt.Wd>>}
      Ao.cons(Some{v}, v, Nt.Wds.cons(x1, m2), [Nt.Wd.adr{2n+b}, Nt.Wd.adr{p}, Nt.Wd.num{p}], {==},
        Ao.cons(x1, Nt.Wd.adr{2n+b}, m2, [Nt.Wd.adr{p}, Nt.Wd.num{p}], Ac.at.exp(b, 0n, 2n+b, {==}, f, c, L.lin([b, end, n], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})),
          Ao.cons(x2, Nt.Wd.adr{p}, m3, [Nt.Wd.num{p}], e2,
            Ao.cons(x3, Nt.Wd.num{p}, Some{Nil{}}, Nil{}, Ao.op.at(Nt.Op.span{}, x2, Some{Nt.Wd.adr{0n}}, Nt.Wd.adr{p}, Nt.Wd.adr{0n}, Some{Nt.Wd.num{p}}, e2, {==}, Ao.num.adr(p, Ft.below(p, end, c, L.lin([n, b, end], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==})))), {==}))))

# The whole run
# -------------

def new.last(+q: Nat, +j: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +r: Nt.Res, +ra: Nt.Res, +deep: Sp.Le(j, Nt.Flat.depth()), +sc: {A.Wd.is_scalar(v) == True{} : Bool}, +flat: A.Flat.is(Nt.State.flat(t), ds, max),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(t))), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(j)), A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))),
  h: Af.Ended(t, Nt.State.flat(t), At.Els.all(Nt.Flat.size(j), v, A.Block.first(Nt.Flat.size(j), A.Dir.end(ds))), 2n+A.Dir.end(ds), ra),
  g: @+u: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> {Ase.Seal.run(1n+q, A.Dir.end(ds), Nt.Flat.size(j), u, fs) == x : Nt.Res} -> {r == x : Nt.Res}) -> Ad2.Gives(ds, max, t, r, j, At.Tree.all(j, v)):
  (+u, (+e, fd)) = h
  +n = Nt.Flat.size(j)
  +b = A.Dir.end(ds)
  +p = A.Block.first(n, b)
  +es = At.Els.all(n, v, p)
  +f = Nt.State.flat(t)
  +lp = {Ac.loop.of(ds, max, t, u, f, es, flat, fd) : Sp.And(As.Moves(t, u), Ac.Loop(ds, max, f, Nt.State.flat(u), es))}
  Ac.gives.up(ds, max, t, u, Ase.Seal.run(1n+q, b, n, u, fs), r, j, At.Tree.all(j, v), L.fst(As.Moves(t, u), Ac.Loop(ds, max, f, Nt.State.flat(u), es), lp),
    Ac.loop.seal(q, j, es, At.Tree.all(j, v), ds, max, u, f, Nt.State.flat(u), fs, new.seal(fs, found), {==}, c, (deep, (At.all.len(n, v, p), (Ad2.all.marked(n, v, p), Ad2.all.fine(n, v, p, sc)))), hi,
      Equal.sym(Sp.Tree, A.Els.tree(j, 0n, es), At.Tree.all(j, v), At.tree.all(j, n, v, p, 0n, L.le.eq(Nat.add(n, 0n), n, K.add.zero(n)))), L.snd(As.Moves(t, u), Ac.Loop(ds, max, f, Nt.State.flat(u), es), lp)),
    +x => i => g(u, x, e, i))

def new.some(+q: Nat, +j: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(j, Nt.Flat.depth()), +sc: {A.Wd.is_scalar(v) == True{} : Bool},
  +flat: A.Flat.is(Nt.State.flat(t), ds, max), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(j)), A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))), +steps: Sp.Le(Ac.Steps(max), 2n+q),
  +room: {Ar.Room.run(1n+q, A.Block.size(Nt.Flat.size(j)), s, fs) == Nt.Res.ret{Nt.Wd.num{A.Dir.end(ds)}, t} : Nt.Res}, mv: As.Moves(s, t)) -> Ad2.Gives(ds, max, s, New.run(2n+q, j, v, s, fs), j, At.Tree.all(j, v)):
  +n = Nt.Flat.size(j)
  +b = A.Dir.end(ds)
  +f = Nt.State.flat(t)
  +end = A.Flat.end(f)
  +p = A.Block.first(n, b)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(end, Ad2.Most(max))}
  Ac.gives.up(ds, max, s, t, New.run(2n+q, j, v, s, fs), New.run(2n+q, j, v, s, fs), j, At.Tree.all(j, v), mv,
    new.last(q, j, v, ds, max, t, fs, found, New.run(2n+q, j, v, s, fs), Af.Fill.run(1n+q, v, 2n+b, p, p, t, fs), deep, sc, flat, c, hi,
      Af.fill.run(1n+q, n, v, 2n+b, p, p, t, f, fs, new.fill(fs, found), {==}, c, Ase.first.eq(n, b), L.lin([n, b, end], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==}),
        L.lin([n, q, Ad2.Most(max), end, b], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.V{2n}, L.P{L.V{2n}, L.C{8n}}}, L.P{L.C{2n}, L.V{1n}}}, L.F{L.V{3n}, L.V{2n}}, L.F{L.V{3n}, L.V{2n}}, L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{4n}}, L.V{3n}}, L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{4n}}, L.V{3n}}], (steps, (mo, (mo, (hz, (hz, Unit{}))))), {==})),
      +u => +x => ra => h => new.head(1n+q, j, v, s, fs, x, found, new.body(1n+q, j, v, n, A.Block.size(n), s, Nt.Wd.num{b}, t, fs, x, ptr.test(s, j, v, False{}, ptr.no(v, sc)), count.at(s, j, v, deep),
        size.at(s, j, v, n, Ft.below(A.Block.size(n), end, c, K.le.trans(A.Block.size(n), Nat.add(A.Block.size(n), b), end, K.le.add(A.Block.size(n), b), hi))), room,
        new.yes(1n+q, j, v, n, b, 2n+b, p, t, u, fs, x, fill.args(t, j, v, n, b, f, c, hi), ra, seal.args(u, j, v, n, b), h)))),
    +x => h => h)

def new.end(+q: Nat, +j: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(j, Nt.Flat.depth()), +sc: {A.Wd.is_scalar(v) == True{} : Bool},
  +steps: Sp.Le(Ac.Steps(max), 2n+q), +fits: {Nt.Nat.fits(A.Block.size(Nt.Flat.size(j))) == True{} : Bool}, h: Ar.Roomed(ds, max, A.Block.size(Nt.Flat.size(j)), s, Ar.Room.run(1n+q, A.Block.size(Nt.Flat.size(j)), s, fs))) ->
  Ad2.Tries(ds, max, s, New.run(2n+q, j, v, s, fs), j, At.Tree.all(j, v)):
  match h:
    case Tuple{+x, Tuple{+t, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e}}}}}}:
      +n = Nt.Flat.size(j)
      +z = A.Block.size(n)
      +r1 = {(%e : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}}
      Inl{(t, (new.head(1n+q, j, v, s, fs, Nt.Res.ret{Nt.Wd.none{}, t}, found, new.body(1n+q, j, v, n, z, s, Nt.Wd.none{}, t, fs, Nt.Res.ret{Nt.Wd.none{}, t}, ptr.test(s, j, v, False{}, ptr.no(v, sc)), count.at(s, j, v, deep),
        size.at(s, j, v, n, fits), r1, new.no(1n+q, j, v, n, t, fs))), (mv, is0)))}
    case Tuple{+x, Tuple{+t, Tuple{ra, Tuple{mv, Tuple{is0, Inr{Tuple{e, le}}}}}}}:
      +n = Nt.Flat.size(j)
      +z = A.Block.size(n)
      +r1 = {(%e : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{A.Dir.end(ds)}, t} : Nt.Res}}
      Inr{new.some(q, j, v, ds, max, s, t, fs, found, hm, deep, sc, is0, le, steps, r1, mv)}

# LAW: 2^j elements that are v, or there is no memory for them
def new.run(q: Nat, +j: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: New.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(j, Nt.Flat.depth()), +sc: {A.Wd.is_scalar(v) == True{} : Bool}, +steps: Sp.Le(Ac.Steps(max), q)) ->
  Ad2.Tries(ds, max, s, New.run(q, j, v, s, fs), j, At.Tree.all(j, v)):
  match q:
    case 0n:
      K.ff(Ad2.Tries(ds, max, s, New.run(0n, j, v, s, fs), j, At.Tree.all(j, v)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{0n}}], (steps, Unit{}), {==}))
    case 1n:
      K.ff(Ad2.Tries(ds, max, s, New.run(1n, j, v, s, fs), j, At.Tree.all(j, v)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{1n}}], (steps, Unit{}), {==}))
    case 2n+(+p):
      +z = A.Block.size(Nt.Flat.size(j))
      +ask = Ad2.ask(j, deep)
      new.end(p, j, v, ds, max, s, fs, found, hm, deep, sc, steps, Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask),
        Ar.room.run(1n+p, z, ds, max, fs, new.room(fs, found), hm, ask, s, f, hf, hx, flat,
          L.lin([max, p, Nt.Flat.pages(f), Ad2.Most(max)], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{2n}, L.V{1n}}}, L.F{L.V{0n}, L.V{3n}}], (steps, (Ac.max.most(max), Unit{})), {==})))
