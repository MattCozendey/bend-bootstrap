# selection: instructions that joining takes away
# ===============================================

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

import ../../../Shared/proofs/numop.bend as No
import ./join_base.bend as Ba
import ./join_step.bend as St
import ./join_ins.bend as In

# what a constructor without a cell is
def pair.is(+k: List<&2, Word(8n)>, +as: Y.Atms(), +g: Fl.Val, +w: Fl.Val, -Goal: Type, s: Y.Is(Sl.Sym.ctor{k, as}, g, w),
  go: @+k1: {k == Sl.Name.tuple() : List<&2, Word(8n)>} -> @+vs: Fl.Val -> @+q: {Fl.Atom.vals(g, as) == Some{vs} : E.Mv()} -> @+r: {w == Y.Tupled(vs) : Fl.Val} -> @+t: E.T(Fl.Atoms.are_terms(g, as)) -> Goal) -> Goal:
  match s:
    case Tuple{k1, Tuple{+vs, Tuple{q, Tuple{r, t}}}}:
      go(k1, vs, q, r, t)

def norm.of(s: Sl.Sym, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), +l: Y.May(Fl.Atom.val(e, a), s, g)) -> Rn.Seg(p, Ba.At(Fl.Code.norm{a, c}, e, F), Ba.At(Sl.Sym.code(s, k => as => Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)})), g, G)):
  match s:
    case Sl.Sym.ctor{+k, +as}:
      Rn.old.do(p, Fl.State{Fl.Code.norm{a, c}, e, F}, Ba.At(Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, [s]), ks, ws, h, all), g, G), t =>
        Rn.with.old(p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, w => Fl.Step.bind(Fl.Val.norm(w), c, e, F), Ba.At(Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, [s]), ks, ws, h, all), g, G), +w => q =>
          pair.is(k, as, g, w, Rn.Seg(p, Fl.Step.bind(Fl.Val.norm(w), c, e, F), Ba.At(Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), g, G)), (%q : Y.May(_, s, g); l), k1 => vs => q2 => r => t2 => (%Equal.sym(Fl.Val, w, Y.Tupled(vs), r) : Rn.Seg(p, Fl.Step.bind(Fl.Val.norm(_), c, e, F), Ba.At(Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), g, G)); %E.snoc.app(e, Y.Tupled(vs)) : Rn.Seg(p, Ba.At(c, _, F), Ba.At(Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), g, G)); ihc(n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, Fl.Val.append(e, Ba.One(Y.Tupled(vs))), g, F, Ba.inv.more([Sl.Sym.ctor{k, as}], Ba.One(Y.Tupled(vs)), G, n, env, ks, ws, e, g, F, i, ((k1, (vs, (q2, ({==}, t2)))), Unit{})))))))
    case Sl.Sym.atom{_}:
      Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.norm{a, c}, e, F), +as2 => +m2 => Fl.Code.norm{Sl.Atoms.nth(as2, 0n), Sl.Code.join(z, c, 1n+m2, Sl.Syms.more(env, 1n, m2), ks, ws, h, all)}, m2 => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.norm{a, c}, e, F}, Fl.State{Fl.Code.norm{Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, 1n+m2, Sl.Syms.more(env, 1n, m2), ks, ws, h, all)}, g1, G}, {==}, t3 => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t3), f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w2 => Fl.Step.bind(Fl.Val.norm(w2), c, e, F), w2 => Fl.Step.bind(Fl.Val.norm(w2), Sl.Code.join(z, c, 1n+m2, Sl.Syms.more(env, 1n, m2), ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v), w2 => St.bind(Fl.Val.norm(w2), p, z, h, all, G, m2, env, ks, ws, e, g1, F, j, c, ihc))))

def arm.of(s: Sl.Sym, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +k: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), iho: Ba.Ih(p, z, o, h, all, G), ihd: Ba.Ih(p, z, d, h, all, G), +l: Y.May(Fl.Atom.val(e, a), s, g)) -> Rn.Seg(p, Ba.At(Fl.Code.arm{a, k, r, c, o, d}, e, F), Ba.At(Sl.Sym.code(s, j => as => Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(z, o, n, env, ks, ws, h, all), u => Sl.Code.join(z, d, n, env, ks, ws, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(z, c, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(z, o, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)})), g, G)):
  match s:
    case Sl.Sym.ctor{+j, +as}:
      Rn.old.do(p, Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F}, Ba.At(Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(z, o, n, env, ks, ws, h, all), u => Sl.Code.join(z, d, n, env, ks, ws, h, all)), g, G), t =>
        Rn.with.old(p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, w => Fl.Step.arm(w, k, r, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(z, o, n, env, ks, ws, h, all), u => Sl.Code.join(z, d, n, env, ks, ws, h, all)), g, G), +w => q =>
          pair.is(j, as, g, w, Rn.Seg(p, Fl.Step.arm(w, k, r, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs2 => Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, bs2), ks, ws, h, all), u2 => Sl.Code.join(z, o, n, env, ks, ws, h, all), u2 => Sl.Code.join(z, d, n, env, ks, ws, h, all)), g, G)), (%q : Y.May(_, s, g); l), k1 => +vs => q2 => r1 => t2 => (%Equal.sym(Fl.Val, w, Y.Tupled(vs), r1) : Rn.Seg(p, Fl.Step.arm(_, k, r, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs2 => Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, bs2), ks, ws, h, all), u2 => Sl.Code.join(z, o, n, env, ks, ws, h, all), u2 => Sl.Code.join(z, d, n, env, ks, ws, h, all)), g, G)); %k1 : Rn.Seg(p, Fl.Step.arm.if(Sd.Name.is_eq(_, k), r, vs, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs2 => Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, bs2), ks, ws, h, all), u2 => Sl.Code.join(z, o, n, env, ks, ws, h, all), u2 => Sl.Code.join(z, d, n, env, ks, ws, h, all)), g, G)); %Np.same.is(j, k) : Rn.Seg(p, Fl.Step.arm.if(_, r, vs, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs2 => Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, bs2), ks, ws, h, all), u2 => Sl.Code.join(z, o, n, env, ks, ws, h, all), u2 => Sl.Code.join(z, d, n, env, ks, ws, h, all)), g, G)); {\{True: \{True: e22 => (%Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(vs)), True{}, e22) : Rn.Seg(p, Fl.Step.arm.hit(_, vs, c, o, e, F), Ba.At(Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all), g, G)); ihc(n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, Fl.Val.append(e, vs), g, F, Ba.inv.more(Sl.Syms.atoms(as), vs, G, n, env, ks, ws, e, g, F, i, Y.envs.atoms(as, g, vs, q2)))); \{False: e22 => (%Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(vs)), False{}, e22) : Rn.Seg(p, Fl.Step.arm.hit(_, vs, c, o, e, F), Ba.At(Sl.Code.join(z, o, n, env, ks, ws, h, all), g, G)); iho(n, env, ks, ws, e, g, F, i)); \{}}}; \{False: +b3 => e22 => ihd(n, env, ks, ws, e, g, F, i); \{}}} : @b12: Bool -> @b22: Bool -> @e22: {Nat.is_eq(r, Fl.Val.length(vs)) == b22 : Bool} -> Rn.Seg(p, Fl.Step.arm.if(b12, r, vs, c, o, d, e, F), Ba.At(Sl.Arm.pick(b12, b22, u3 => Sl.Code.join(z, c, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all), u3 => Sl.Code.join(z, o, n, env, ks, ws, h, all), u3 => Sl.Code.join(z, d, n, env, ks, ws, h, all)), g, G))}(Nm.Name.same(j, k), Nat.is_eq(List.length(&2, Fl.Atom, as), r), (%Y.atoms.len(as, g, vs, q2) : {Nat.is_eq(r, _) == Nat.is_eq(List.length(&2, Fl.Atom, as), r) : Bool}; No.neq.sym(r, List.length(&2, Fl.Atom, as))))))))
    case Sl.Sym.atom{_}:
      Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.arm{a, k, r, c, o, d}, e, F), +as2 => +m2 => Fl.Code.arm{Sl.Atoms.nth(as2, 0n), k, r, Sl.Code.join(z, c, Nat.add(r, m2), Sl.Syms.more(env, r, m2), ks, ws, h, all), Sl.Code.join(z, o, m2, env, ks, ws, h, all), Sl.Code.join(z, d, m2, env, ks, ws, h, all)}, m2 => g1 => bs3 => j2 => v => Rn.both.do(p, Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F}, Fl.State{Fl.Code.arm{Sl.Atoms.nth(bs3, 0n), k, r, Sl.Code.join(z, c, Nat.add(r, m2), Sl.Syms.more(env, r, m2), ks, ws, h, all), Sl.Code.join(z, o, m2, env, ks, ws, h, all), Sl.Code.join(z, d, m2, env, ks, ws, h, all)}, g1, G}, {==}, t3 => {==}, f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs3, 0n), w2 => Fl.Step.arm(w2, k, r, c, o, d, e, F), w2 => Fl.Step.arm(w2, k, r, Sl.Code.join(z, c, Nat.add(r, m2), Sl.Syms.more(env, r, m2), ks, ws, h, all), Sl.Code.join(z, o, m2, env, ks, ws, h, all), Sl.Code.join(z, d, m2, env, ks, ws, h, all), g1, G), Y.nth([a], e, bs3, g1, 0n, v), w2 => St.arm(w2, p, z, h, all, G, m2, env, ks, ws, e, g1, F, j2, k, r, c, o, d, ihc, iho, ihd))))

def u32.is(+a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +g: Fl.Val, +w: Fl.Val, +q: {Fl.Atom.val(e, a) == Some{w} : E.Mv()}, +hd: E.Hold(Fl.Atom.val(e, a), g, b), u: G.Num.at(b, g)) -> G.Is.u32(w):
  match u:
    case Tuple{+x, r}:
      (x, K.some.inj(Fl.Val, w, Fl.Val.u32{x}, Equal.trans(E.Mv(), Some{w}, Fl.Atom.val(g, b), Some{Fl.Val.u32{x}}, Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{w}, E.hold.of(Fl.Atom.val(e, a), g, b, w, hd, q)), r)))

def data.u32(+w: Fl.Val, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), u: G.Is.u32(w)) -> Rn.Seg(p, Fl.Step.if(Fl.Val.is_data(w), Fl.State{c, e, F}), Ba.At(Sl.Code.join(z, c, n, env, ks, ws, h, all), g, G)):
  match u:
    case Tuple{+x, r}:
      %Equal.sym(Fl.Val, w, Fl.Val.u32{x}, r) : Rn.Seg(p, Fl.Step.if(Fl.Val.is_data(_), Fl.State{c, e, F}), Ba.At(Sl.Code.join(z, c, n, env, ks, ws, h, all), g, G))
      ihc(n, env, ks, ws, e, g, F, i)

def i.data(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.data{a, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(z, c, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all)})), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.data{a, c}, e, F), +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(z, c, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all)}),
    +m => +g1 => +bs => +j => +v => {\{True: +t12 => Rn.old.do(p, Fl.State{Fl.Code.data{a, c}, e, F}, Ba.At(Sl.Code.join(z, c, m, env, ks, ws, h, all), g1, G), t => Rn.with.old(p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, w => Fl.Step.if(Fl.Val.is_data(w), Fl.State{c, e, F}), Ba.At(Sl.Code.join(z, c, m, env, ks, ws, h, all), g1, G), w => q => data.u32(w, p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, ihc, u32.is(a, Sl.Atoms.nth(bs, 0n), e, g1, w, q, Y.nth([a], e, bs, g1, 0n, v), G.is.u32(ks, Sl.Atoms.nth(bs, 0n), g1, La.inv.ks(m, env, ks, ws, e, g1, F, G, j), t12))))); \{False: +t12 => Rn.both.do(p, Fl.State{Fl.Code.data{a, c}, e, F}, Fl.State{Fl.Code.data{Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all)}, g1, G}, {==}, t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t), f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.if(Fl.Val.is_data(w), Fl.State{c, e, F}), w => Fl.Step.if(Fl.Val.is_data(w), Fl.State{Sl.Code.join(z, c, m, env, ks, ws, h, all), g1, G}), Y.nth([a], e, bs, g1, 0n, v), w => St.if(Fl.Val.is_data(w), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, ihc))); \{}}} : @z12: Bool -> @+t12: {Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n)) == z12 : Bool} -> Rn.Seg(p, Ba.At(Fl.Code.data{a, c}, e, F), Ba.At(Sl.Bool.code(z12, u3 => Sl.Code.join(z, c, m, env, ks, ws, h, all), u3 => Fl.Code.data{Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all)}), g1, G))}(Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n)), {==}))

def num.val(w: Fl.Val, h: E.T(Fl.Val.is_num(Nt.Num.u32{}, w))) -> G.Is.u32(w):
  match w:
    case Fl.Val.u32{+x}:
      (x, {==})
    case Fl.Val.nat{_}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.word{_, _}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.lab{_}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.rfl{}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.opq{}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.tup{_, _, _}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.ctor{_, _}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.odd{_}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.fun{_, _}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.exp{_, _}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.nil{}:
      K.ff(G.Is.u32(w), h)
    case Fl.Val.con{_, _}:
      K.ff(G.Is.u32(w), h)

def num.knows(t: Nt.Num, b: Fl.Atom, +w: Fl.Val, +ks: La.Ks(), +g: Fl.Val, q: {Fl.Atom.val(g, b) == Some{w} : E.Mv()}, l: Y.Knowns(ks, g), h: E.T(Fl.Val.is_num(t, w))) -> Y.Knowns(Sl.Known.num(ks, t, b), g):
  match t b:
    case Nt.Num.u32{} Fl.Atom.loc{+k}:
      {\{Tuple: +x => r => ((x, (%r : {Fl.Val.at(g, k) == Some{_} : E.Mv()}; q)), l); \{}} : @u2: G.Is.u32(w) -> Y.Knowns(Con{Sl.Known.u32{k}, ks}, g)}(num.val(w, h))
    case Nt.Num.u32{} Fl.Atom.imm{_}:
      l
    case Nt.Num.nat{} _:
      l
    case Nt.Num.word{_} _:
      l

def num.u32(+w: Fl.Val, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), et: {t == Nt.Num.u32{} : Nt.Num}, u: G.Is.u32(w)) -> Rn.Seg(p, Fl.Step.pick(Fl.Val.is_num(t, w), c, d, e, F), Ba.At(Sl.Code.join(z, c, n, env, ks, ws, h, all), g, G)):
  match u:
    case Tuple{+x, r}:
      %Equal.sym(Fl.Val, w, Fl.Val.u32{x}, r) : Rn.Seg(p, Fl.Step.pick(Fl.Val.is_num(t, _), c, d, e, F), Ba.At(Sl.Code.join(z, c, n, env, ks, ws, h, all), g, G))
      %Equal.sym(Nt.Num, t, Nt.Num.u32{}, et) : Rn.Seg(p, Fl.Step.pick(Fl.Val.is_num(_, Fl.Val.u32{x}), c, d, e, F), Ba.At(Sl.Code.join(z, c, n, env, ks, ws, h, all), g, G))
      ihc(n, env, ks, ws, e, g, F, i)

def hold.both(+p: Fs.Prog, m: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, -f: Fl.Val -> Fl.Step, f2: Fl.Val -> Fl.Step, +h: E.Hold(m, g, b), k: @+v: Fl.Val -> @+q: {Fl.Atom.val(g, b) == Some{v} : E.Mv()} -> Rn.Seg(p, f(v), f2(v))) -> Rn.Seg(p, Fl.Step.with(m, f), Fl.Step.with(Fl.Atom.val(g, b), f2)):
  match m:
    case Some{+v}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b), m, h) : Rn.Seg(p, f(v), Fl.Step.with(_, f2))
      k(v, h)
    case None{}:
      Rn.seg.wrong(p, Fl.Step.with(Fl.Atom.val(g, b), f2))

def i.num(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +t: Nt.Num, +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), ihd: Ba.Ih(p, z, d, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.num{t, a, c, d}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Bool.code(Nat.is_lt(z, Sl.Join.limit()) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(z, c, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)})), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.num{t, a, c, d}, e, F), +as => +m => Sl.Bool.code(Nat.is_lt(z, Sl.Join.limit()) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(z, c, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}),
    +m => +g1 => +bs => +j => +v => {\{True: +t12 => (+t2 = {K.and.r(Nat.is_lt(z, Sl.Join.limit()), Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n)), t12) : E.T(Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n)))}; Rn.old.do(p, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, Ba.At(Sl.Code.join(z, c, m, env, ks, ws, h, all), g1, G), t0 => Rn.with.old(p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, w => Fl.Step.pick(Fl.Val.is_num(t, w), c, d, e, F), Ba.At(Sl.Code.join(z, c, m, env, ks, ws, h, all), g1, G), w => q => num.u32(w, p, z, h, all, G, m, env, ks, ws, e, g1, F, j, t, c, d, ihc, G.num.u32(t, K.and.l(Sl.Num.is_u32(t), Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n)), t2)), u32.is(a, Sl.Atoms.nth(bs, 0n), e, g1, w, q, Y.nth([a], e, bs, g1, 0n, v), G.is.u32(ks, Sl.Atoms.nth(bs, 0n), g1, La.inv.ks(m, env, ks, ws, e, g1, F, G, j), K.and.r(Sl.Num.is_u32(t), Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n)), t2))))))); \{False: +t12 => Rn.both.do(p, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, Fl.State{Fl.Code.num{t, Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(bs, 0n)), ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}, g1, G}, {==}, t0 => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t0), f => hold.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.pick(Fl.Val.is_num(t, w), c, d, e, F), w => Fl.Step.pick(Fl.Val.is_num(t, w), Sl.Code.join(z, c, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(bs, 0n)), ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v), w => q => St.pick(Fl.Val.is_num(t, w), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, d, Sl.Known.num(ks, t, Sl.Atoms.nth(bs, 0n)), t0 => num.knows(t, Sl.Atoms.nth(bs, 0n), w, ks, g1, q, La.inv.ks(m, env, ks, ws, e, g1, F, G, j), t0), ihc, ihd))); \{}}} : @z12: Bool -> @+t12: {(Nat.is_lt(z, Sl.Join.limit()) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n)))) == z12 : Bool} -> Rn.Seg(p, Ba.At(Fl.Code.num{t, a, c, d}, e, F), Ba.At(Sl.Bool.code(z12, u3 => Sl.Code.join(z, c, m, env, ks, ws, h, all), u3 => Fl.Code.num{t, Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(bs, 0n)), ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}), g1, G))}(Nat.is_lt(z, Sl.Join.limit()) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n))), {==}))

