# selection: a jump, when z is not over
# =====================================

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./join_spec.bend as Js
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./join_got.bend as G
import ./join_run.bend as Rn
import ./join_last.bend as La
import ./join_end.bend as En
import ./join_base.bend as Ba
import ./walk_val.bend as W
import ./join_ins.bend as In
import ./join_walk.bend as Wk
import ./join_facts.bend as Fa
import ./join_after.bend as Af
import ./join_next.bend as Ne
import ../../../Shared/proofs/sums.bend as U

def same(+a: Fl.Val, +b: Fl.Val, +m: E.Mv(), +p: {m == Some{a} : E.Mv()}, +q: {m == Some{b} : E.Mv()}) -> {a == b : Fl.Val}:
  K.some.inj(Fl.Val, a, b, (%p : {_ == Some{b} : E.Mv()}; q))

def two.vals(+m: E.Mv(), +v0: Fl.Val, +v1: Fl.Val, +w1: Fl.Val, +w2: Fl.Val, +w3: Fl.Val, +vs: Fl.Val, +q0: {m == Some{vs} : E.Mv()}, +e0: {Fl.Val.con{v0, w1} == vs : Fl.Val}, +e1: {Fl.Val.con{v1, w2} == w1 : Fl.Val}, +e2: {w3 == w2 : Fl.Val}) -> {m == Some{Fl.Val.con{v0, Fl.Val.con{v1, w3}}} : E.Mv()}:
  %Equal.sym(Fl.Val, w3, w2, e2) : {m == Some{Fl.Val.con{v0, Fl.Val.con{v1, _}}} : E.Mv()}
  %Equal.sym(Fl.Val, Fl.Val.con{v1, w2}, w1, e1) : {m == Some{Fl.Val.con{v0, _}} : E.Mv()}
  %Equal.sym(Fl.Val, Fl.Val.con{v0, w1}, vs, e0) : {m == Some{_} : E.Mv()}
  q0

def tail.get(+g: Fl.Val, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +X: U32, +X2: U32, +fx: {Fl.Atom.val(g, b2) == Some{Fl.Val.u32{X}} : E.Mv()}, +fy: {Fl.Atom.val(g, b3) == Some{Fl.Val.u32{X2}} : E.Mv()}, +fz: {Fl.Atom.val(g, b4) == Some{Fl.Val.bool(U32.is_lt(X2, U32.shr(X)))} : E.Mv()}) -> {Fl.Atom.vals(g, [b2, b3, b4]) == Some{Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))), Fl.Val.nil{}}}}} : E.Mv()}:
  %Equal.sym(U32, U32.from_nat(U32.to_nat(X)), X, Na.from.to(X)) : {Fl.Atom.vals(g, [b2, b3, b4]) == Some{Fl.Val.con{Fl.Val.u32{_}, Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{Fl.Val.bool(U32.is_lt(U.U(U32.to_nat(X2)), U32.shr(_))), Fl.Val.nil{}}}}} : E.Mv()}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(X2)), X2, Na.from.to(X2)) : {Fl.Atom.vals(g, [b2, b3, b4]) == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{_}, Fl.Val.con{Fl.Val.bool(U32.is_lt(_, U32.shr(X))), Fl.Val.nil{}}}}} : E.Mv()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{Fl.Val.u32{X}}, fx) : {Fl.Atom.vals.con(_, Fl.Atom.vals.con(Fl.Atom.val(g, b3), Fl.Atom.vals.con(Fl.Atom.val(g, b4), Some{Fl.Val.nil{}}))) == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{X2}, Fl.Val.con{Fl.Val.bool(U32.is_lt(X2, U32.shr(X))), Fl.Val.nil{}}}}} : E.Mv()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b3), Some{Fl.Val.u32{X2}}, fy) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(_, Fl.Atom.vals.con(Fl.Atom.val(g, b4), Some{Fl.Val.nil{}}))) == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{X2}, Fl.Val.con{Fl.Val.bool(U32.is_lt(X2, U32.shr(X))), Fl.Val.nil{}}}}} : E.Mv()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b4), Some{Fl.Val.bool(U32.is_lt(X2, U32.shr(X)))}, fz) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(Some{Fl.Val.u32{X2}}, Fl.Atom.vals.con(_, Some{Fl.Val.nil{}}))) == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{X2}, Fl.Val.con{Fl.Val.bool(U32.is_lt(X2, U32.shr(X))), Fl.Val.nil{}}}}} : E.Mv()}
  {==}

def tail.set(+g: Fl.Val, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +b5: Fl.Atom, +X: U32, +X2: U32, +v4: Fl.Val, +p4: {Fl.Atom.val(g, b4) == Some{v4} : E.Mv()}, +fx: {Fl.Atom.val(g, b2) == Some{Fl.Val.u32{X}} : E.Mv()}, +fy: {Fl.Atom.val(g, b3) == Some{Fl.Val.u32{X2}} : E.Mv()}, +fz: {Fl.Atom.val(g, b5) == Some{Fl.Val.bool(U32.is_lt(X2, U32.shr(X)))} : E.Mv()}) -> {Fl.Atom.vals(g, [b2, b3, b4, b5]) == Some{Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))), Fl.Val.nil{}}}}}} : E.Mv()}:
  %Equal.sym(U32, U32.from_nat(U32.to_nat(X)), X, Na.from.to(X)) : {Fl.Atom.vals(g, [b2, b3, b4, b5]) == Some{Fl.Val.con{Fl.Val.u32{_}, Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(U32.is_lt(U.U(U32.to_nat(X2)), U32.shr(_))), Fl.Val.nil{}}}}}} : E.Mv()}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(X2)), X2, Na.from.to(X2)) : {Fl.Atom.vals(g, [b2, b3, b4, b5]) == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{_}, Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(U32.is_lt(_, U32.shr(X))), Fl.Val.nil{}}}}}} : E.Mv()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{Fl.Val.u32{X}}, fx) : {Fl.Atom.vals.con(_, Fl.Atom.vals.con(Fl.Atom.val(g, b3), Fl.Atom.vals.con(Fl.Atom.val(g, b4), Fl.Atom.vals.con(Fl.Atom.val(g, b5), Some{Fl.Val.nil{}})))) == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{X2}, Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(U32.is_lt(X2, U32.shr(X))), Fl.Val.nil{}}}}}} : E.Mv()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b3), Some{Fl.Val.u32{X2}}, fy) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(_, Fl.Atom.vals.con(Fl.Atom.val(g, b4), Fl.Atom.vals.con(Fl.Atom.val(g, b5), Some{Fl.Val.nil{}})))) == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{X2}, Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(U32.is_lt(X2, U32.shr(X))), Fl.Val.nil{}}}}}} : E.Mv()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b4), Some{v4}, p4) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(Some{Fl.Val.u32{X2}}, Fl.Atom.vals.con(_, Fl.Atom.vals.con(Fl.Atom.val(g, b5), Some{Fl.Val.nil{}})))) == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{X2}, Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(U32.is_lt(X2, U32.shr(X))), Fl.Val.nil{}}}}}} : E.Mv()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b5), Some{Fl.Val.bool(U32.is_lt(X2, U32.shr(X)))}, fz) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(Some{Fl.Val.u32{X2}}, Fl.Atom.vals.con(Some{v4}, Fl.Atom.vals.con(_, Some{Fl.Val.nil{}})))) == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{X2}, Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(U32.is_lt(X2, U32.shr(X))), Fl.Val.nil{}}}}}} : E.Mv()}
  {==}

def size(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +k: Nt.Fn, +b0: Fl.Atom, +b1: Fl.Atom, +v: E.Vals(l, e, [b0, b1], g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.len{b1, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 1n+n, [Sl.Sym.pair(b1, Sl.Loc(n))], Con{Sl.Known.u32{n}, ks}, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1]})}, g, G)):
  Af.has(~limits, p, f, l, e, F, Ba.At(Fl.Code.len{b1, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 1n+n, [Sl.Sym.pair(b1, Sl.Loc(n))], Con{Sl.Known.u32{n}, ks}, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1]})}, g, G), +vs => +q0 => Af.vals.con(Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.len{b1, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 1n+n, [Sl.Sym.pair(b1, Sl.Loc(n))], Con{Sl.Known.u32{n}, ks}, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1]})}, g, G)), g, b0, Con{b1, Nil{}}, vs, E.vals.hold(l, e, [b0, b1], g, vs, v, q0),
    +v0 => +w1 => +p0 => +r1 => +e0 => Af.vals.con(Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.len{b1, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 1n+n, [Sl.Sym.pair(b1, Sl.Loc(n))], Con{Sl.Known.u32{n}, ks}, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1]})}, g, G)), g, b1, Nil{}, w1, r1,
      +v1 => +w2 => +p1 => +r2 => +e1 => Ne.size.at(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, k, b0, b1, v, v0, v1, two.vals(Fl.Atom.vals(e, l), v0, v1, w1, w2, Fl.Val.nil{}, vs, q0, e0, e1, Af.vals.nil(g, w2, r2)), p1, fd1, fd2, ih))))

def get.go(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +b0: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +v: E.Vals(l, e, [b0, b1, b2, b3, b4], g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fd3: Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +X: U32, +X2: U32, +fx: {Fl.Atom.val(g, b2) == Some{Fl.Val.u32{X}} : E.Mv()}, +fy: {Fl.Atom.val(g, b3) == Some{Fl.Val.u32{X2}} : E.Mv()}, +fz: {Fl.Atom.val(g, b4) == Some{Fl.Val.bool(U32.is_lt(X2, U32.shr(X)))} : E.Mv()}, ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 1n+n, [Sl.Sym.pair(b1, Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4]})}, g, G)):
  Af.has(~limits, p, f, l, e, F, Ba.At(Fl.Code.at{b1, b2, b3, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 1n+n, [Sl.Sym.pair(b1, Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4]})}, g, G), +vs => +q0 => Af.vals.con(Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 1n+n, [Sl.Sym.pair(b1, Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4]})}, g, G)), g, b0, Con{b1, [b2, b3, b4]}, vs, E.vals.hold(l, e, [b0, b1, b2, b3, b4], g, vs, v, q0),
    +v0 => +w1 => +p0 => +r1 => +e0 => Af.vals.con(Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 1n+n, [Sl.Sym.pair(b1, Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4]})}, g, G)), g, b1, [b2, b3, b4], w1, r1,
      +v1 => +w2 => +p1 => +r2 => +e1 => Ne.get.at(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, b0, b1, b2, b3, b4, v, v0, v1, X, X2, fx, fy, two.vals(Fl.Atom.vals(e, l), v0, v1, w1, w2, Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))), Fl.Val.nil{}}}}, vs, q0, e0, e1, same(Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))), Fl.Val.nil{}}}}, w2, Fl.Atom.vals(g, [b2, b3, b4]), tail.get(g, b2, b3, b4, X, X2, fx, fy, fz), r2)), p1, fd1, fd2, fd3, ih))))

def get(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +b0: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +v: E.Vals(l, e, [b0, b1, b2, b3, b4], g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fd3: Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), fi: G.Fine(b2, b3, b4, g), ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 1n+n, [Sl.Sym.pair(b1, Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4]})}, g, G)):
  match fi:
    case Tuple{+X, Tuple{+X2, Tuple{fx, Tuple{fy, fz}}}}:
      get.go(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, b0, b1, b2, b3, b4, v, fd1, fd2, fd3, X, X2, fx, fy, fz, ih)

def set.go(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +b0: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +b5: Fl.Atom, +v: E.Vals(l, e, [b0, b1, b2, b3, b4, b5], g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fd3: Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +X: U32, +X2: U32, +fx: {Fl.Atom.val(g, b2) == Some{Fl.Val.u32{X}} : E.Mv()}, +fy: {Fl.Atom.val(g, b3) == Some{Fl.Val.u32{X2}} : E.Mv()}, +fz: {Fl.Atom.val(g, b5) == Some{Fl.Val.bool(U32.is_lt(X2, U32.shr(X)))} : E.Mv()}, ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Fl.Code.put{b1, b2, b3, b4, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 2n+n, [Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, g, G)):
  Af.has(~limits, p, f, l, e, F, Ba.At(Fl.Code.at{b1, b2, b3, Fl.Code.put{b1, b2, b3, b4, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 2n+n, [Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, g, G), +vs => +q0 => Af.vals.con(Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Fl.Code.put{b1, b2, b3, b4, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 2n+n, [Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, g, G)), g, b0, Con{b1, [b2, b3, b4, b5]}, vs, E.vals.hold(l, e, [b0, b1, b2, b3, b4, b5], g, vs, v, q0),
    +v0 => +w1 => +p0 => +r1 => +e0 => Af.vals.con(Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Fl.Code.put{b1, b2, b3, b4, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 2n+n, [Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, g, G)), g, b1, [b2, b3, b4, b5], w1, r1,
      +v1 => +w2 => +p1 => +r2 => +e1 => Af.vals.con(Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Fl.Code.put{b1, b2, b3, b4, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 2n+n, [Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, g, G)), g, b2, [b3, b4, b5], w2, r2, +v2 => +w3 => +p2 => +r3 => +e2 => Af.vals.con(Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Fl.Code.put{b1, b2, b3, b4, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 2n+n, [Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, g, G)), g, b3, [b4, b5], w3, r3, +v3 => +w4 => +p3 => +r4 => +e3 => Af.vals.con(Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Fl.Code.put{b1, b2, b3, b4, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 2n+n, [Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, g, G)), g, b4, [b5], w4, r4,
        +v4 => +w5 => +p4 => +r5 => +e4 => Ne.set.at(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, b0, b1, b2, b3, b4, b5, v, v0, v1, v4, X, X2, fx, fy, two.vals(Fl.Atom.vals(e, l), v0, v1, w1, w2, Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))), Fl.Val.nil{}}}}}, vs, q0, e0, e1, same(Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))), Fl.Val.nil{}}}}}, w2, Fl.Atom.vals(g, [b2, b3, b4, b5]), tail.set(g, b2, b3, b4, b5, X, X2, v4, p4, fx, fy, fz), r2)), p1, fd1, fd2, fd3, p4, ih)))))))

def set(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +b0: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +b5: Fl.Atom, +v: E.Vals(l, e, [b0, b1, b2, b3, b4, b5], g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fd3: Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), fi: G.Fine(b2, b3, b5, g), ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Fl.Code.put{b1, b2, b3, b4, Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, 2n+n, [Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n))], ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}, g, G)):
  match fi:
    case Tuple{+X, Tuple{+X2, Tuple{fx, Tuple{fy, fz}}}}:
      set.go(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, b0, b1, b2, b3, b4, b5, v, fd1, fd2, fd3, X, X2, fx, fy, fz, ih)

def get.if(~limits: Cfg.Limits, b: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +b0: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +v: E.Vals(l, e, [b0, b1, b2, b3, b4], g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fd3: Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +hz: {Sl.Args.are_fine(b2, b3, b4, ks) == b : Bool}, ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Sl.Next.code(Sl.Next.if(b, Sl.Next.get{b1, b2, b3}), n, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4]}), js => s => +i0 => Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, i0, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), g, G)):
  match b:
    case False{}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, [b0, b1, b2, b3, b4], v)
    case True{}:
      get(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, b0, b1, b2, b3, b4, v, fd1, fd2, fd3, G.fine(b2, b3, b4, g, ks, La.inv.ks(n, env, ks, ws, e, g, F, G, i), hz), ih)

def set.if(~limits: Cfg.Limits, b: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +b0: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +b5: Fl.Atom, +v: E.Vals(l, e, [b0, b1, b2, b3, b4, b5], g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fd3: Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +hz: {Sl.Args.are_fine(b2, b3, b5, ks) == b : Bool}, ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Sl.Next.code(Sl.Next.if(b, Sl.Next.set{b1, b2, b3, b4}), n, Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]}), js => s => +i0 => Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, i0, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), g, G)):
  match b:
    case False{}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, [b0, b1, b2, b3, b4, b5], v)
    case True{}:
      set(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, b0, b1, b2, b3, b4, b5, v, fd1, fd2, fd3, G.fine(b2, b3, b5, g, ks, La.inv.ks(n, env, ks, ws, e, g, F, G, i), hz), ih)

def is.size(~limits: Cfg.Limits, bs: Y.Atms(), +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +k: Nt.Fn, +v: E.Vals(l, e, bs, g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Sl.Next.code(Sl.Next.of(Sl.Walk.size{u, k}, bs, ks), n, Sl.Helds.code(ws, Fl.Code.jump{f, bs}), js => s => +i0 => Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, i0, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), g, G)):
  match bs:
    case Nil{}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Nil{}, v)
    case Con{+b0, Nil{}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Nil{}}, v)
    case Con{+b0, Con{+b1, Nil{}}}:
      size(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, k, b0, b1, v, fd1, fd2, ih)
    case Con{+b0, Con{+b1, Con{+c, +rest}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Con{c, rest}}}, v)

def is.get(~limits: Cfg.Limits, bs: Y.Atms(), +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +v: E.Vals(l, e, bs, g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fd3: Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Sl.Next.code(Sl.Next.of(Sl.Walk.get{u, u2}, bs, ks), n, Sl.Helds.code(ws, Fl.Code.jump{f, bs}), js => s => +i0 => Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, i0, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), g, G)):
  match bs:
    case Nil{}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Nil{}, v)
    case Con{+b0, Nil{}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Nil{}}, v)
    case Con{+b0, Con{+b1, Nil{}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Nil{}}}, v)
    case Con{+b0, Con{+b1, Con{+b2, Nil{}}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Con{b2, Nil{}}}}, v)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Nil{}}}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Con{b2, Con{b3, Nil{}}}}}, v)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Con{+b4, Nil{}}}}}}:
      get.if(~limits, Sl.Args.are_fine(b2, b3, b4, ks), p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, b0, b1, b2, b3, b4, v, fd1, fd2, fd3, {==}, ih)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Con{+b4, Con{+c, +rest}}}}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{c, rest}}}}}}, v)

def is.set(~limits: Cfg.Limits, bs: Y.Atms(), +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +v: E.Vals(l, e, bs, g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fd3: Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Sl.Next.code(Sl.Next.of(Sl.Walk.set{u, u2}, bs, ks), n, Sl.Helds.code(ws, Fl.Code.jump{f, bs}), js => s => +i0 => Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, i0, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), g, G)):
  match bs:
    case Nil{}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Nil{}, v)
    case Con{+b0, Nil{}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Nil{}}, v)
    case Con{+b0, Con{+b1, Nil{}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Nil{}}}, v)
    case Con{+b0, Con{+b1, Con{+b2, Nil{}}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Con{b2, Nil{}}}}, v)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Nil{}}}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Con{b2, Con{b3, Nil{}}}}}, v)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Con{+b4, Nil{}}}}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Nil{}}}}}}, v)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Con{+b4, Con{+b5, Nil{}}}}}}}:
      set.if(~limits, Sl.Args.are_fine(b2, b3, b5, ks), p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, b0, b1, b2, b3, b4, b5, v, fd1, fd2, fd3, {==}, ih)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Con{+b4, Con{+b5, Con{+c, +rest}}}}}}}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{c, rest}}}}}}}, v)

def walk(~limits: Cfg.Limits, x: Sl.Walk, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +fa: Fa.Facts(x, p, h, f), +bs: Y.Atms(), +v: E.Vals(l, e, bs, g), ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Sl.Next.code(Sl.Next.of(x, bs, ks), n, Sl.Helds.code(ws, Fl.Code.jump{f, bs}), js => s => +i0 => Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, i0, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), g, G)):
  match x:
    case Sl.Walk.size{+u, +k}:
      is.size(~limits, bs, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, k, v, K.p2.fst(Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), fa), K.p2.snd(Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), fa), ih)
    case Sl.Walk.get{+u, +u2}:
      is.get(~limits, bs, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, v, K.p2.fst(Fa.Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), K.P2(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), fa), K.p2.fst(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), K.p2.snd(Fa.Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), K.P2(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), fa)), K.p2.snd(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), K.p2.snd(Fa.Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), K.P2(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), fa)), ih)
    case Sl.Walk.set{+u, +u2}:
      is.set(~limits, bs, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, v, K.p2.fst(Fa.Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), K.P2(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), fa), K.p2.fst(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), K.p2.snd(Fa.Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), K.P2(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), fa)), K.p2.snd(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), K.p2.snd(Fa.Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), K.P2(Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Fa.Found(p, Nt.Home.fn(h, u2), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), fa)), ih)
    case Sl.Walk.new{_, _}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, bs, v)
    case Sl.Walk.none{}:
      Ne.old(~limits, p, G, n, env, ks, ws, e, g, F, i, ok, f, l, bs, v)

# LAW: a jump
def jump(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +home: Js.In(p, h, all), ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Sl.Got.code(Sl.Gots.of(l, env, n), +bs => +m => Sl.Next.code(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), bs, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, bs}), js => s => +i0 => Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, i0, [s], List.append(&2, Sl.Known, js, ks), ws, h, all))), g, G)):
  Ba.gotten(~limits, p, G, n, env, ks, ws, e, g, F, i, l, Fl.Step.next{Af.Jump(f, l, e, F)}, +bs => +m => Sl.Next.code(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), bs, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, bs}), js => s => +i0 => Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, i0, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)),
    m => g1 => bs => j => v => walk(~limits, Sl.Walk.at(Sl.Block.at(all, f, h), h, all), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, ok, f, l, Fa.facts(p, ok, h, all, home, f), bs, v, ih))
