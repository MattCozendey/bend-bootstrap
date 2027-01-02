# selection: a jump, when z is not over
# =====================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/u32.bend as U3
import ../../../Shared/proofs/double.bend as Dou
import ./join_term.bend as Joi
import ./walk_wrong.bend as Wal
import ./join_putno.bend as Joi2
import ./terms.bend as Te

def same(+a: Fl.Val, +b: Fl.Val, +m: E.Mv(), +p: {m == Some{a} : E.Mv()}, +q: {m == Some{b} : E.Mv()}) -> {a == b : Fl.Val}:
  K.some.inj(Fl.Val, a, b, (%p : {_ == Some{b} : E.Mv()}; q))

def two.vals(+m: E.Mv(), +v0: Fl.Val, +v1: Fl.Val, +w1: Fl.Val, +w2: Fl.Val, +w3: Fl.Val, +vs: Fl.Val, +q0: {m == Some{vs} : E.Mv()}, +e0: {Fl.Val.con{v0, w1} == vs : Fl.Val}, +e1: {Fl.Val.con{v1, w2} == w1 : Fl.Val}, +e2: {w3 == w2 : Fl.Val}) -> {m == Some{Te.con.con2(v0, v1, w3)} : E.Mv()}:
  %Equal.sym(Fl.Val, w3, w2, e2) : {m == Some{Fl.Val.con{v0, Fl.Val.con{v1, _}}} : E.Mv()}
  %Equal.sym(Fl.Val, Fl.Val.con{v1, w2}, w1, e1) : {m == Some{Fl.Val.con{v0, _}} : E.Mv()}
  %Equal.sym(Fl.Val, Fl.Val.con{v0, w1}, vs, e0) : {m == Some{_} : E.Mv()}
  q0

def get(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +b0: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +v: E.Vals(l, e, [b0, b1, b2, b3, b4], g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 5n, Sl.Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found.frame(p, h, u), +fd3: Fa.Found.fn(p, h, u2), fi: G.Fine(b2, b3, b4, g), ih: Ba.Ih(p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Fl.Code.at{b1, b2, b3, Te.join.ret(z, n, b1, ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4]})}, g, G)):
  match fi:
    case Tuple{+X, Tuple{+X2, Tuple{+fx, Tuple{+fy, fz}}}}:
      -t5 = Fl.Atom.vals.con(Fl.Atom.val(g, b4), Some{Fl.Val.nil{}})
      +t4 = Fl.Atom.vals(g, [b2, b3, b4])
      +t3: Fl.Val = Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))), Fl.Val.nil{}}}}
      -t2: Fl.Val = Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{X2}, Fl.Val.con{Fl.Val.bool(U32.is_lt(X2, U32.shr(X))), Fl.Val.nil{}}}}
      +t1 = Ba.At(Fl.Code.at{b1, b2, b3, Te.join.ret(z, n, b1, ks, ws, h, all), Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4]})}, g, G)
      -t6 = Rn.Seg(p, Fl.Step.next{Af.Jump(f, l, e, F)}, t1)
      Af.has(p, f, l, e, F, t1, +vs => +q0 => Af.vals.con(t6, g, b0, Con{b1, [b2, b3, b4]}, vs, E.vals.hold(l, e, [b0, b1, b2, b3, b4], g, vs, v, q0), +v0 => +w1 => p0 => r1 => e0 => Af.vals.con(t6, g, b1, [b2, b3, b4], w1, r1, +v1 => +w2 => p1 => r2 => e1 => (+t13 = La.inv.len(n, env, ks, ws, e, g, F, G, i); +t12 = Nt.Home.fn(h, u); +t11 = Fl.Val.look(v1, U32.to_nat(X), U32.to_nat(X2)); +t9 = Nt.Home.fn(h, u2); +t8 = Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))); +t6: Fl.Step = Fl.Step.next{Af.Jump(f, l, e, F)}; +t52 = Wk.gt.st(f, t12, t9, v1, U32.to_nat(X), U32.to_nat(X2), v0, F); +t42 = Af.jumps(p, f, l, e, F, Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{t8, Fl.Val.nil{}}}}}}, 5n, Sl.Code.get(f, t12, t9), two.vals(Fl.Atom.vals(e, l), v0, v1, w1, w2, t3, vs, q0, e0, e1, same(t3, w2, t4, (%Equal.sym(U32, U32.from_nat(U32.to_nat(X)), X, U3.back(X)) : {t4 == Some{Fl.Val.con{Fl.Val.u32{_}, Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{Fl.Val.bool(U32.is_lt(U.U(U32.to_nat(X2)), U32.shr(_))), Fl.Val.nil{}}}}} : E.Mv()}; %Equal.sym(U32, U32.from_nat(U32.to_nat(X2)), X2, U3.back(X2)) : {t4 == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{_}, Fl.Val.con{Fl.Val.bool(U32.is_lt(_, U32.shr(X))), Fl.Val.nil{}}}}} : E.Mv()}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{Fl.Val.u32{X}}, fx) : {Fl.Atom.vals.con(_, Fl.Atom.vals.con(Fl.Atom.val(g, b3), t5)) == Some{t2} : E.Mv()}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b3), Some{Fl.Val.u32{X2}}, fy) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(_, t5)) == Some{t2} : E.Mv()}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b4), Some{Fl.Val.bool(U32.is_lt(X2, U32.shr(X)))}, fz) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(Some{Fl.Val.u32{X2}}, Fl.Atom.vals.con(_, Some{Fl.Val.nil{}}))) == Some{t2} : E.Mv()}; {==}), r2)), fd1, {==}); +t32 = Te.join.ret(z, n, b1, ks, ws, h, all); +t22 = Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4]}); +t10: Fl.Code = Fl.Code.at{b1, b2, b3, t32, t22}; Wk.term.or(v1, Rn.Seg(p, t6, Ba.At(t10, g, G)), t1 => Rn.new.do(p, t6, Fl.State{t10, g, G}, {==}, E.term.put(g, b1, v1, p1, t1), (%Equal.sym(E.Mv(), Fl.Atom.val(g, b1), Some{v1}, p1) : Rn.Seg(p, t6, Fl.Step.with(_, w => Fl.Step.with2(Fl.Atom.val(g, b2), Fl.Atom.val(g, b3), y0 => y1 => Fl.Step.array(Te.index.is_nil(b2, w, y0, y1), t32, t22, g, G)))); %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{Fl.Val.u32{X}}, fx) : Rn.Seg(p, t6, Fl.Step.with2(_, Fl.Atom.val(g, b3), y0 => y1 => Fl.Step.array(Te.index.is_nil(b2, v1, y0, y1), t32, t22, g, G))); %Equal.sym(E.Mv(), Fl.Atom.val(g, b3), Some{Fl.Val.u32{X2}}, fy) : Rn.Seg(p, t6, Fl.Step.with2(Some{Fl.Val.u32{X}}, _, y0 => y1 => Fl.Step.array(Te.index.is_nil(b2, v1, y0, y1), t32, t22, g, G))); %Equal.sym(Bool, Fl.Atom.is_nil(b2), False{}, E.num.not.nil(g, b2, X, fx)) : Rn.Seg(p, t6, Fl.Step.with2(Some{Fl.Val.u32{X}}, Some{Fl.Val.u32{X2}}, y0 => y1 => Fl.Step.array(Fl.Val.index(_, v1, y0, y1, n0 => i0 => Fl.Val.look(v1, n0, i0)), t32, t22, g, G))); {\{None: qs2 => Ne.old(p, G, n, env, ks, ws, e, g, F, i, ok, f, l, [b0, b1, b2, b3, b4], v); \{Some: +x => +qs2 => (+t7 = Fl.Val.snoc(g, x); (+j = {Ne.inv.more(G, n, env, ks, ws, e, g, F, i, x) : La.Inv(1n+n, env, ks, ws, e, t7, F, G)}; Af.jump.seg(p, Af.Jump(f, l, e, F), t52, Ba.At(t32, t7, G), t42, Af.after(p, z, h, all, G, 1n+n, ks, ws, t7, F, b1, Sl.Loc(n), v1, x, t52, Wk.gt(v1, Js.Raw(p), f, t12, t9, U32.to_nat(X), U32.to_nat(X2), v0, F, x, fd1, fd2, fd3, Dou.fits.u32(X), Dou.fits.u32(X2), qs2), Af.pair.inv(G, 1n+n, ks, ws, t7, F, b1, Sl.Loc(n), v1, x, E.ext.val(g, t7, b1, v1, E.ext.snoc(g, x), p1), G.at.level(g, x, n, t13), t1, Joi.look(v1, U32.to_nat(X), U32.to_nat(X2), x, qs2), G.len.level(g, x, n, t13), La.inv.ks(1n+n, env, ks, ws, e, t7, F, G, j), La.inv.ws(1n+n, env, ks, ws, e, t7, F, G, j)), ih)))); \{}}} : @m2: E.Mv() -> @+qs2: {t11 == m2 : E.Mv()} -> Rn.Seg(p, t6, Fl.Step.found(m2, t32, t22, g, G))}(t11, {==}))), no => Af.jump.wrong(p, Af.Jump(f, l, e, F), t52, Ba.At(t10, g, G), t42, Wal.get.array(v1, Js.Raw(p), f, t12, t9, v0, W.Num(U32.to_nat(X)), W.Num(U32.to_nat(X2)), t8, F, no)))))))

def set(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +b0: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +b5: Fl.Atom, +v: E.Vals(l, e, [b0, b1, b2, b3, b4, b5], g), +fd1: Fa.Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found.frame(p, h, u), +fd3: Fa.Found.fn(p, h, u2), fi: G.Fine(b2, b3, b5, g), ih: Ba.Ih(p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Te.at.join(b1, b2, b3, b4, z, n, ks, ws, h, all, f, b0, b5), g, G)):
  match fi:
    case Tuple{+X, Tuple{+X2, Tuple{+fx, Tuple{+fy, fz}}}}:
      +t6 = Fl.Atom.vals(g, [b2, b3, b4, b5])
      +t5 = Ba.At(Te.at.join(b1, b2, b3, b4, z, n, ks, ws, h, all, f, b0, b5), g, G)
      -t4 = Fl.Atom.vals.con(Fl.Atom.val(g, b5), Some{Fl.Val.nil{}})
      -t7 = Fl.Atom.vals.con(Fl.Atom.val(g, b4), t4)
      -t1 = Rn.Seg(p, Fl.Step.next{Af.Jump(f, l, e, F)}, t5)
      Af.has(p, f, l, e, F, t5, +vs => +q0 => Af.vals.con(t1, g, b0, Con{b1, [b2, b3, b4, b5]}, vs, E.vals.hold(l, e, [b0, b1, b2, b3, b4, b5], g, vs, v, q0), +v0 => +w1 => p0 => r1 => e0 => Af.vals.con(t1, g, b1, [b2, b3, b4, b5], w1, r1, +v1 => +w2 => p1 => +r2 => e1 => Af.vals.con(t1, g, b2, [b3, b4, b5], w2, r2, v2 => w3 => p2 => r3 => e2 => Af.vals.con(t1, g, b3, [b4, b5], w3, r3, v3 => w4 => p3 => r4 => e3 => Af.vals.con(t1, g, b4, [b5], w4, r4, +v4 => w5 => +p4 => r5 => e4 => (+t3: Fl.Val = Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))), Fl.Val.nil{}}}}}; (-t2: Fl.Val = Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{X2}, Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(U32.is_lt(X2, U32.shr(X))), Fl.Val.nil{}}}}}; Ne.set.at(p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, u, u2, b0, b1, b2, b3, b4, b5, v, v0, v1, v4, X, X2, fx, fy, two.vals(Fl.Atom.vals(e, l), v0, v1, w1, w2, t3, vs, q0, e0, e1, same(t3, w2, t6, (%Equal.sym(U32, U32.from_nat(U32.to_nat(X)), X, U3.back(X)) : {t6 == Some{Fl.Val.con{Fl.Val.u32{_}, Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(U32.is_lt(U.U(U32.to_nat(X2)), U32.shr(_))), Fl.Val.nil{}}}}}} : E.Mv()}; %Equal.sym(U32, U32.from_nat(U32.to_nat(X2)), X2, U3.back(X2)) : {t6 == Some{Fl.Val.con{Fl.Val.u32{X}, Fl.Val.con{Fl.Val.u32{_}, Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(U32.is_lt(_, U32.shr(X))), Fl.Val.nil{}}}}}} : E.Mv()}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{Fl.Val.u32{X}}, fx) : {Fl.Atom.vals.con(_, Fl.Atom.vals.con(Fl.Atom.val(g, b3), t7)) == Some{t2} : E.Mv()}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b3), Some{Fl.Val.u32{X2}}, fy) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(_, t7)) == Some{t2} : E.Mv()}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b4), Some{v4}, p4) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(Some{Fl.Val.u32{X2}}, Fl.Atom.vals.con(_, t4))) == Some{t2} : E.Mv()}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b5), Some{Fl.Val.bool(U32.is_lt(X2, U32.shr(X)))}, fz) : {Fl.Atom.vals.con(Some{Fl.Val.u32{X}}, Fl.Atom.vals.con(Some{Fl.Val.u32{X2}}, Fl.Atom.vals.con(Some{v4}, Fl.Atom.vals.con(_, Some{Fl.Val.nil{}})))) == Some{t2} : E.Mv()}; {==}), r2)), p1, fd1, fd2, fd3, p4, ih)))))))))
