# selection: a jump to a walk
# ===========================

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
import ./walk_wrong.bend as Wr
import ./walk_flow.bend as Wf
import ./join_walk.bend as Wk
import ./join_putno.bend as Pn
import ./join_term.bend as Tm
import ./join_facts.bend as Fa
import ./join_after.bend as Af
import ../../../Shared/proofs/sums.bend as U
import ../../../Shared/proofs/double.bend as Dou
import ./terms.bend as Te


def old(+p: Fs.Prog, +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +bs: Y.Atms(), +v: E.Vals(l, e, bs, g)) -> Rn.Seg(p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Sl.Helds.code(ws, Fl.Code.jump{f, bs}), g, G)):
  La.helds(ws, p, Fl.Step.next{Af.Jump(f, l, e, F)}, Fl.Code.jump{f, bs}, g, G, F, La.inv.ws(n, env, ks, ws, e, g, F, G, i), La.jump(p, ok, f, e, g, F, l, bs, v))

# one more level in the new code
def inv.more(+G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +x: Fl.Val) -> La.Inv(1n+n, env, ks, ws, e, Fl.Val.snoc(g, x), F, G):
  La.inv.ext(n, env, ks, ws, e, g, F, G, i, 1n+n, Fl.Val.snoc(g, x), E.ext.snoc(g, x), G.len.level(g, x, n, La.inv.len(n, env, ks, ws, e, g, F, G, i)))

def is.u32(+x: Fl.Val, h: G.Is.u32(x)) -> K.Yes(Fl.Val.is_term(x)):
  match h:
    case Tuple{+y, q}:
      %Equal.sym(Fl.Val, x, Fl.Val.u32{y}, q) : K.Yes(Fl.Val.is_term(_))
      {==}

def size.go(-v: Fl.Val, +x: Fl.Val, o: Hp.Ex(Nat, +d => K.P2({Fl.Val.depth(v) == Some{d} : Wk.Dm()}, {W.Num(W.Size(d)) == x : Fl.Val}))) -> G.Is.u32(x):
  match o:
    case Tuple{+d, Tuple{_, +q}}:
      (U.U(W.Size(d)), Equal.sym(Fl.Val, W.Num(W.Size(d)), x, q))
def join.ret(z: Nat, +n: Nat, ks: List<&2, Sl.Known>, ws: List<&2, Sl.Held>, h: Nt.Home, all: List<&2, Fl.Block>) -> Fl.Code:
  Sl.Code.join(z, Fl.Code.ret{Sl.Loc(0n)}, 2n+n, [Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n))], ks, ws, h, all)

def set.at(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +f: Nt.Fn, +l: Y.Atms(), +u: Nat, +u2: Nat, +b0: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b3: Fl.Atom, +b4: Fl.Atom, +b5: Fl.Atom, +v: E.Vals(l, e, [b0, b1, b2, b3, b4, b5], g), +v0: Fl.Val, +v1: Fl.Val, +v4: Fl.Val, +X: U32, +X2: U32, +fx: {Fl.Atom.val(g, b2) == Some{Fl.Val.u32{X}} : E.Mv()}, +fy: {Fl.Atom.val(g, b3) == Some{Fl.Val.u32{X2}} : E.Mv()}, +qv: {Fl.Atom.vals(e, l) == Some{Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{v4, Fl.Val.con{Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2))), Fl.Val.nil{}}}}}}}} : E.Mv()}, +p1: {Fl.Atom.val(g, b1) == Some{v1} : E.Mv()}, +fd1: Fa.Found(p, f, Fl.Way.run{}, 6n, Sl.Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, u2))), +fd2: Fa.Found.frame(p, h, u), +fd3: Fa.Found.fn(p, h, u2), +p4: {Fl.Atom.val(g, b4) == Some{v4} : E.Mv()}, ih: Ba.Ih(p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) -> Rn.Seg(p, Fl.Step.next{Af.Jump(f, l, e, F)}, Ba.At(Te.at.join(b1, b2, b3, b4, z, n, ks, ws, h, all, f, b0, b5), g, G)):
  +t21 = La.inv.len(n, env, ks, ws, e, g, F, G, i)
  +t19 = Fl.Val.look(v1, U32.to_nat(X), U32.to_nat(X2))
  +t18 = Fl.Val.bool(Wk.Low(U32.to_nat(X), U32.to_nat(X2)))
  +t17 = Fl.Val.write(v1, U32.to_nat(X), U32.to_nat(X2), v4)
  +t15 = Af.Jump(f, l, e, F)
  +t14 = Nt.Home.fn(h, u)
  +t13 = Nt.Home.fn(h, u2)
  -t12 = Fl.Atom.is_nil(b2)
  +t10 = Te.at.join(b1, b2, b3, b4, z, n, ks, ws, h, all, f, b0, b5)
  +t9 = join.ret(z, n, ks, ws, h, all)
  +t8 = Wk.pt.st(f, t14, t13, v1, U32.to_nat(X), U32.to_nat(X2), v4, v0, F)
  +t7 = Te.put.join(b1, b2, b3, b4, z, n, ks, ws, h, all, f, b0, b5)
  +t6: Fl.Step = Fl.Step.next{t15}
  +t3 = Af.jumps(p, f, l, e, F, Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{W.Num(U32.to_nat(X)), Fl.Val.con{W.Num(U32.to_nat(X2)), Fl.Val.con{v4, Fl.Val.con{t18, Fl.Val.nil{}}}}}}}, 6n, Sl.Code.set(f, t14, t13), qv, fd1, {==})
  -t2 = Sl.Helds.code(ws, Fl.Code.jump{f, [b0, b1, b2, b3, b4, b5]})
  Wk.term.or(v1, Rn.Seg(p, t6, Ba.At(t10, g, G)),
    t1 => Rn.new.do(p, t6, Fl.State{t10, g, G}, {==}, E.term.put(g, b1, v1, p1, t1),
      (%Equal.sym(E.Mv(), Fl.Atom.val(g, b1), Some{v1}, p1) : Rn.Seg(p, t6, Fl.Step.with(_, w => Fl.Step.with2(Fl.Atom.val(g, b2), Fl.Atom.val(g, b3), y0 => y1 => Fl.Step.array(Te.index.is_nil(b2, w, y0, y1), t7, t2, g, G))));
        %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{Fl.Val.u32{X}}, fx) : Rn.Seg(p, t6, Fl.Step.with2(_, Fl.Atom.val(g, b3), y0 => y1 => Fl.Step.array(Te.index.is_nil(b2, v1, y0, y1), t7, t2, g, G)));
        %Equal.sym(E.Mv(), Fl.Atom.val(g, b3), Some{Fl.Val.u32{X2}}, fy) : Rn.Seg(p, t6, Fl.Step.with2(Some{Fl.Val.u32{X}}, _, y0 => y1 => Fl.Step.array(Te.index.is_nil(b2, v1, y0, y1), t7, t2, g, G)));
        %Equal.sym(Bool, t12, False{}, E.num.not.nil(g, b2, X, fx)) : Rn.Seg(p, t6, Fl.Step.with2(Some{Fl.Val.u32{X}}, Some{Fl.Val.u32{X2}}, y0 => y1 => Fl.Step.array(Fl.Val.index(_, v1, y0, y1, n0 => i0 => Fl.Val.look(v1, n0, i0)), t7, t2, g, G)));
        {\{None: qs3 => old(p, G, n, env, ks, ws, e, g, F, i, ok, f, l, [b0, b1, b2, b3, b4, b5], v); \{Some: +x => +qs3 => (+t20 = inv.more(G, n, env, ks, ws, e, g, F, i, x); (+t5 = Fl.Val.snoc(g, x); -t16 = Fl.Atom.val(t5, b3); (+xt = {E.ext.snoc(g, x) : E.Ext(g, t5)}; +h1 = {E.ext.val(g, t5, b1, v1, xt, p1) : {Fl.Atom.val(t5, b1) == Some{v1} : E.Mv()}}; +h4 = {E.ext.val(g, t5, b4, v4, xt, p4) : {Fl.Atom.val(t5, b4) == Some{v4} : E.Mv()}}; Wk.term.or(v4, Rn.Seg(p, t6, Ba.At(t7, t5, G)), t4 => Rn.new.do(p, t6, Fl.State{t7, t5, G}, {==}, E.fine.put(t5, b1, b2, b3, b4, E.term.put(t5, b1, v1, h1, t1), E.term.put(t5, b4, v4, h4, t4)), (%Equal.sym(E.Mv(), Fl.Atom.val(t5, b1), Some{v1}, h1) : Rn.Seg(p, t6, Fl.Step.with2(_, Fl.Atom.val(t5, b4), w2 => w1 => Fl.Step.with2(Fl.Atom.val(t5, b2), t16, y02 => y12 => Fl.Step.array(Fl.Val.index(t12, w2, y02, y12, n02 => i02 => Fl.Val.write(w2, n02, i02, w1)), t9, t2, t5, G)))); %Equal.sym(E.Mv(), Fl.Atom.val(t5, b4), Some{v4}, h4) : Rn.Seg(p, t6, Fl.Step.with2(Some{v1}, _, w2 => w1 => Fl.Step.with2(Fl.Atom.val(t5, b2), t16, y02 => y12 => Fl.Step.array(Fl.Val.index(t12, w2, y02, y12, n02 => i02 => Fl.Val.write(w2, n02, i02, w1)), t9, t2, t5, G)))); %Equal.sym(E.Mv(), Fl.Atom.val(t5, b2), Some{Fl.Val.u32{X}}, E.ext.val(g, t5, b2, Fl.Val.u32{X}, xt, fx)) : Rn.Seg(p, t6, Fl.Step.with2(_, t16, y02 => y12 => Fl.Step.array(Fl.Val.index(t12, v1, y02, y12, n02 => i02 => Fl.Val.write(v1, n02, i02, v4)), t9, t2, t5, G))); %Equal.sym(E.Mv(), t16, Some{Fl.Val.u32{X2}}, E.ext.val(g, t5, b3, Fl.Val.u32{X2}, xt, fy)) : Rn.Seg(p, t6, Fl.Step.with2(Some{Fl.Val.u32{X}}, _, y02 => y12 => Fl.Step.array(Fl.Val.index(t12, v1, y02, y12, n02 => i02 => Fl.Val.write(v1, n02, i02, v4)), t9, t2, t5, G))); %Equal.sym(Bool, t12, False{}, E.num.not.nil(g, b2, X, fx)) : Rn.Seg(p, t6, Fl.Step.with2(Some{Fl.Val.u32{X}}, Some{Fl.Val.u32{X2}}, y02 => y12 => Fl.Step.array(Fl.Val.index(_, v1, y02, y12, n02 => i02 => Fl.Val.write(v1, n02, i02, v4)), t9, t2, t5, G))); {\{None: qs2 => old(p, G, 1n+n, env, ks, ws, e, t5, F, t20, ok, f, l, [b0, b1, b2, b3, b4, b5], E.vals.ext(l, e, [b0, b1, b2, b3, b4, b5], g, t5, E.ext.snoc(g, x), v)); \{Some: +y => +qs2 => (+t11 = Te.snoc.snoc(g, x, y); (+j2 = {inv.more(G, 1n+n, env, ks, ws, e, t5, F, t20, y) : La.Inv(2n+n, env, ks, ws, e, t11, F, G)}; +l1 = {G.len.level(g, x, n, t21) : {Fl.Val.length(t5) == 1n+n : Nat}}; Af.jump.seg(p, t15, t8, Ba.At(t9, t11, G), t3, Af.after(p, z, h, all, G, 2n+n, ks, ws, t11, F, Sl.Loc(1n+n), Sl.Loc(n), y, x, t8, Wk.pt(v1, Js.Raw(p), f, t14, t13, U32.to_nat(X), U32.to_nat(X2), v4, v0, F, x, y, fd1, fd2, fd3, Dou.fits.u32(X), Dou.fits.u32(X2), qs3, qs2), Af.pair.inv(G, 2n+n, ks, ws, t11, F, Sl.Loc(1n+n), Sl.Loc(n), y, x, G.at.level(t5, y, 1n+n, l1), E.ext.val(t5, t11, Sl.Loc(n), x, E.ext.snoc(t5, y), G.at.level(g, x, n, t21)), Tm.write(v1, U32.to_nat(X), U32.to_nat(X2), v4, y, qs2), Tm.look(v1, U32.to_nat(X), U32.to_nat(X2), x, qs3), G.len.level(t5, y, 1n+n, l1), La.inv.ks(2n+n, env, ks, ws, e, t11, F, G, j2), La.inv.ws(2n+n, env, ks, ws, e, t11, F, G, j2)), ih)))); \{}}} : @m2: E.Mv() -> @+qs2: {t17 == m2 : E.Mv()} -> Rn.Seg(p, t6, Fl.Step.found(m2, t9, t2, t5, G))}(t17, {==}))), no2 => Af.jump.wrong(p, t15, t8, Ba.At(t7, t5, G), t3, Pn.put.no(v1, Js.Raw(p), f, t14, t13, U32.to_nat(X), U32.to_nat(X2), v4, v0, F, x, fd1, Dou.fits.u32(X), Dou.fits.u32(X2), no2, qs3)))))); \{}}} : @m3: E.Mv() -> @+qs3: {t19 == m3 : E.Mv()} -> Rn.Seg(p, t6, Fl.Step.found(m3, t7, t2, g, G))}(t19, {==}))),
    no => Af.jump.wrong(p, t15, t8, Ba.At(t10, g, G), t3, Wr.set.array(v1, Js.Raw(p), f, t14, t13, v0, W.Num(U32.to_nat(X)), W.Num(U32.to_nat(X2)), v4, t18, F, no)))
