# selection: each instruction of both codes
# =========================================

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
import ./join_base.bend as Ba
import ./join_step.bend as St
import ../../../Shared/proofs/lin.bend as L
import ./terms.bend as Te


def op.words(o: Fl.Op, +c: Fl.Code, +c2: Fl.Code, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +G: Y.Frs(), +bs: Y.Atms(), +x: Fl.Val, r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}, r2: {Fl.Op.run(Sl.Op.on(o, bs), g) == Some{x} : E.Mv()}) ->
  {Fs.State.words(Fl.State{Fl.Code.op{Sl.Op.on(o, bs), c2}, g, G}) == Fs.State.words(Fl.State{Fl.Code.op{o, c}, e, F}) : Nat}:
  match o:
    case Fl.Op.prim{+q, +a, +b}:
      %Equal.sym(E.Mv(), Fl.Op.run(o, e), Some{x}, r) : {Fs.Maybe.words(Fl.Op.run(Sl.Op.on(o, bs), g), False{}) == Fs.Maybe.words(_, False{}) : Nat}
      %Equal.sym(E.Mv(), Fl.Op.run(Sl.Op.on(o, bs), g), Some{x}, r2) : {Fs.Maybe.words(_, False{}) == Te.words.of2(x) : Nat}
      {==}
    case Fl.Op.tup{_, _, _}:
      {==}
    case Fl.Op.con{_, _}:
      {==}
    case Fl.Op.whole{_}:
      {==}
    case Fl.Op.ctor{_, _}:
      {==}
    case Fl.Op.fun{_, _}:
      {==}
    case Fl.Op.exp{_, _}:
      {==}
    case Fl.Op.pick{_, _, _, _, _}:
      {==}

def i.op(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +o: Fl.Op, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.op{o, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of(Sl.Op.atoms(o), env, n), +as => m => Fl.Code.op{Sl.Op.on(o, as), Te.join.op(z, c, m, env, o, as, ks, ws, h, all)}), g, G)):
  +t3: Fl.State = Fl.State{Fl.Code.op{o, c}, e, F}
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, Sl.Op.atoms(o), Ba.At(Fl.Code.op{o, c}, e, F), +as => +m => Fl.Code.op{Sl.Op.on(o, as), Te.join.op(z, c, m, env, o, as, ks, ws, h, all)},
    +m => +g1 => +bs => +j => +v => (+t4 = Sl.Op.on(o, bs); (+t1 = Te.join.op(z, c, m, env, o, bs, ks, ws, h, all); +t2: Fl.State = Fl.State{Fl.Code.op{t4, t1}, g1, G}; E.opt(Fl.Val, Fl.Op.run(o, e), Rn.Seg(p, Fl.Step.next{t3}, Fl.Step.next{t2}),
      q => La.none(p, t3, Fl.Step.next{t2}, (%Equal.sym(E.Mv(), Fl.Op.run(o, e), None{}, q) : {Fl.Step.with(_, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}) == Fl.Step.wrong{} : Fl.Step}; {==})),
      +x => +r => (+t6 = Y.op.hold(o, e, bs, g1, x, v, r); (+t5 = Fl.Val.snoc(g1, x); Rn.both.do(p, t3, t2, L.eq.le(Fs.State.words(t2), Fs.State.words(t3), op.words(o, c, t1, e, g1, F, G, bs, x, r, t6)), t => Y.op.fine(o, e, bs, g1, v, t), t => (%Equal.sym(E.Mv(), Fl.Op.run(o, e), Some{x}, r) : Rn.Seg(p, Fl.Step.with(_, w2 => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w2), F}}), Fl.Step.with(Fl.Op.run(t4, g1), w2 => Fl.Step.next{Fl.State{t1, Fl.Val.snoc(g1, w2), G}})); %Equal.sym(E.Mv(), Fl.Op.run(t4, g1), Some{x}, t6) : Rn.Seg(p, Fl.Step.with(Some{x}, w2 => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w2), F}}), Fl.Step.with(_, w2 => Fl.Step.next{Fl.State{t1, Fl.Val.snoc(g1, w2), G}})); ihc(1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, t4}, ks}, ws, Fl.Val.snoc(e, x), t5, F, (+y = {E.ext.snoc(g1, x) : E.Ext(g1, t5)}; Ba.inv.knows(Con{Sl.Known.op{m, t4}, ks}, G, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, Fl.Val.snoc(e, x), t5, F, Ba.inv.one(p, G, x, m, env, ks, ws, e, g1, F, j), ((x, (G.at.level(g1, x, m, La.inv.len(m, env, ks, ws, e, g1, F, G, j)), Y.op.ext(t4, g1, t5, x, y, t6))), Y.knowns.ext(ks, g1, t5, y, La.inv.ks(m, env, ks, ws, e, g1, F, G, j))))))))))))))

def i.push(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +f: Nt.Fn, +l: Y.Atms(), +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.push{f, l, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of(l, env, n), as => m => Sl.Code.join(z, c, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all)), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, l, Ba.At(Fl.Code.push{f, l, c}, e, F), as => +m => Sl.Code.join(z, c, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all),
    +m => +g1 => bs => +j => v => Rn.old.do(p, Fl.State{Fl.Code.push{f, l, c}, e, F}, Ba.At(Sl.Code.join(z, c, m, env, ks, Con{Sl.Held{f, bs}, ws}, h, all), g1, G), t =>
      Rn.with.old(p, Fl.Atom.vals(e, l), Fl.Atom.vals(e, l), {==}, w => Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{f, w}, F}}}, Ba.At(Sl.Code.join(z, c, m, env, ks, Con{Sl.Held{f, bs}, ws}, h, all), g1, G), w => q =>
        ihc(m, env, ks, Con{Sl.Held{f, bs}, ws}, e, g1, Con{Fl.Frame{f, w}, F}, (La.inv.len(m, env, ks, ws, e, g1, F, G, j), (La.inv.env(m, env, ks, ws, e, g1, F, G, j), (La.inv.ks(m, env, ks, ws, e, g1, F, G, j), (w, (F, (E.vals.hold(l, e, bs, g1, w, v, q), ({==}, La.inv.ws(m, env, ks, ws, e, g1, F, G, j))))))))))))

def i.ret(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: K.Yes(Fs.Prog.is_ok(p)), +a: Fl.Atom) -> Rn.Seg(p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Te.code.of(a, env, n, ws), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.ret{a}, e, F), as => +m => Sl.Helds.code(ws, Te.ret.nth(as)),
    m => g1 => bs => j => v => La.helds(ws, p, Ba.At(Fl.Code.ret{a}, e, F), Te.ret.nth(bs), g1, G, F, La.inv.ws(m, env, ks, ws, e, g1, F, G, j), La.ret(p, ok, e, g1, F, a, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v))))

def i.stuck(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G)) -> Rn.Seg(p, Ba.At(Fl.Code.stuck{}, e, F), Ba.At(Sl.Helds.code(ws, Fl.Code.stuck{}), g, G)):
  La.helds(ws, p, Ba.At(Fl.Code.stuck{}, e, F), Fl.Code.stuck{}, g, G, F, La.inv.ws(n, env, ks, ws, e, g, F, G, i), La.ends(p, Fl.State{Fl.Code.stuck{}, e, F}, Fl.State{Fl.Code.stuck{}, g, F}, {==}, t => t, Inl{{==}}))
