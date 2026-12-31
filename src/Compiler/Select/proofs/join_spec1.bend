# selection: instructions that joining takes away
# ===============================================

import Base
import ../../Names/proof.bend as Np
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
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
import ../../Flow/proofs/view.bend as Fv

# what a constructor without a cell is
def pair.is(+k: List<&2, Word(8n)>, +as: Y.Atms(), +g: Fl.Val, +w: Fl.Val, -Goal: Type, s: Y.Is(Sl.Sym.ctor{k, as}, g, w),
  go: @+k1: {k == Sl.Name.tuple() : List<&2, Word(8n)>} -> @+vs: Fl.Val -> @+q: {Fl.Atom.vals(g, as) == Some{vs} : E.Mv()} -> @+r: {w == Y.Tupled(vs) : Fl.Val} -> @+t: E.T(Fl.Atoms.are_terms(g, as)) -> Goal) -> Goal:
  match s:
    case Tuple{k1, Tuple{+vs, Tuple{q, Tuple{r, t}}}}:
      go(k1, vs, q, r, t)

def norm.ctor(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +k: List<&2, Word(8n)>, +as: Y.Atms(), +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), +w: Fl.Val, s: Y.Is(Sl.Sym.ctor{k, as}, g, w)) -> Rn.Seg(~limits, p, Fl.Step.bind(Fl.Val.norm(w), c, e, F), Ba.At(Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), g, G)):
  pair.is(k, as, g, w, Rn.Seg(~limits, p, Fl.Step.bind(Fl.Val.norm(w), c, e, F), Ba.At(Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), g, G)), s, k1 => vs => q => r => t =>
    (%Equal.sym(Fl.Val, w, Y.Tupled(vs), r) : Rn.Seg(~limits, p, Fl.Step.bind(Fl.Val.norm(_), c, e, F), Ba.At(Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), g, G)); %E.snoc.app(e, Y.Tupled(vs)) : Rn.Seg(~limits, p, Ba.At(c, _, F), Ba.At(Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), g, G)); ihc(n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, Fl.Val.append(e, Ba.One(Y.Tupled(vs))), g, F, Ba.inv.more([Sl.Sym.ctor{k, as}], Ba.One(Y.Tupled(vs)), G, n, env, ks, ws, e, g, F, i, ((k1, (vs, (q, ({==}, t)))), Unit{})))))

def norm.atom(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G)) -> Rn.Seg(~limits, p, Ba.At(Fl.Code.norm{a, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}), g, G)):
  Ba.gotten(~limits, p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.norm{a, c}, e, F), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(~limits, p, Fl.State{Fl.Code.norm{a, c}, e, F}, Fl.State{Fl.Code.norm{Sl.Atoms.nth(bs, 0n), Sl.Code.join(~limits, z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}, g1, G}, {==}, {==}, t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t),
      f => Rn.with.both(~limits, p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.bind(Fl.Val.norm(w), c, e, F), w => Fl.Step.bind(Fl.Val.norm(w), Sl.Code.join(~limits, z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v),
        w => St.bind(~limits, Fl.Val.norm(w), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, ihc))))

def norm.of(~limits: Cfg.Limits, s: Sl.Sym, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), +l: Y.May(Fl.Atom.val(e, a), s, g)) -> Rn.Seg(~limits, p, Ba.At(Fl.Code.norm{a, c}, e, F), Ba.At(Sl.Sym.code(s, k => as => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)})), g, G)):
  match s:
    case Sl.Sym.ctor{+k, +as}:
      Rn.old.do(~limits, p, Fl.State{Fl.Code.norm{a, c}, e, F}, Ba.At(Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), g, G), t =>
        Rn.with.old(~limits, p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, w => Fl.Step.bind(Fl.Val.norm(w), c, e, F), Ba.At(Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), g, G), w => q =>
          norm.ctor(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, k, as, c, ihc, w, (%q : Y.May(_, Sl.Sym.ctor{k, as}, g); l))))
    case Sl.Sym.atom{+b}:
      norm.atom(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, a, c, ihc)

def arm.go(~limits: Cfg.Limits, b1: Bool, b2: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +as: Y.Atms(), +r: Nat, +vs: Fl.Val, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), iho: Ba.Ih(~limits, p, z, o, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G), +q: {Fl.Atom.vals(g, as) == Some{vs} : E.Mv()}, e2: {Nat.is_eq(r, Fl.Val.length(vs)) == b2 : Bool}) ->
  Rn.Seg(~limits, p, Fl.Step.arm.if(b1, r, vs, c, o, d, e, F), Ba.At(Sl.Arm.pick(b1, b2, u => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all), u => Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)), g, G)):
  match b1 b2:
    case True{} True{}:
      %Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(vs)), True{}, e2) : Rn.Seg(~limits, p, Fl.Step.arm.hit(_, vs, c, o, e, F), Ba.At(Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all), g, G))
      ihc(n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, Fl.Val.append(e, vs), g, F, Ba.inv.more(Sl.Syms.atoms(as), vs, G, n, env, ks, ws, e, g, F, i, Y.envs.atoms(as, g, vs, q)))
    case True{} False{}:
      %Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(vs)), False{}, e2) : Rn.Seg(~limits, p, Fl.Step.arm.hit(_, vs, c, o, e, F), Ba.At(Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), g, G))
      iho(n, env, ks, ws, e, g, F, i)
    case False{} +b3:
      ihd(n, env, ks, ws, e, g, F, i)

def arm.len(+as: Y.Atms(), +r: Nat, +g: Fl.Val, +vs: Fl.Val, q: {Fl.Atom.vals(g, as) == Some{vs} : E.Mv()}) -> {Nat.is_eq(r, Fl.Val.length(vs)) == Nat.is_eq(List.length(&2, Fl.Atom, as), r) : Bool}:
  %Y.atoms.len(as, g, vs, q) : {Nat.is_eq(r, _) == Nat.is_eq(List.length(&2, Fl.Atom, as), r) : Bool}
  No.neq.sym(r, List.length(&2, Fl.Atom, as))

def arm.ctor(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +j: List<&2, Word(8n)>, +as: Y.Atms(), +k: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), iho: Ba.Ih(~limits, p, z, o, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G), +w: Fl.Val, s: Y.Is(Sl.Sym.ctor{j, as}, g, w)) -> Rn.Seg(~limits, p, Fl.Step.arm(w, k, r, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)), g, G)):
  pair.is(j, as, g, w, Rn.Seg(~limits, p, Fl.Step.arm(w, k, r, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)), g, G)), s, k1 => vs => q => r1 => t =>
    (%Equal.sym(Fl.Val, w, Y.Tupled(vs), r1) : Rn.Seg(~limits, p, Fl.Step.arm(_, k, r, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)), g, G)); %k1 : Rn.Seg(~limits, p, Fl.Step.arm.if(Sd.Name.is_eq(_, k), r, vs, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)), g, G)); %Np.name.and(j, True{}, k) : Rn.Seg(~limits, p, Fl.Step.arm.if(_, r, vs, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)), g, G)); arm.go(~limits, Sd.Name.same(j, k), Nat.is_eq(List.length(&2, Fl.Atom, as), r), p, z, h, all, G, n, env, ks, ws, e, g, F, i, as, r, vs, c, o, d, ihc, iho, ihd, q, arm.len(as, r, g, vs, q))))

def arm.atom(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +k: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), iho: Ba.Ih(~limits, p, z, o, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Ba.At(Fl.Code.arm{a, k, r, c, o, d}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(~limits, z, c, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, m, env, ks, ws, h, all)}), g, G)):
  Ba.gotten(~limits, p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.arm{a, k, r, c, o, d}, e, F), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(~limits, z, c, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, m, env, ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(~limits, p, Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F}, Fl.State{Fl.Code.arm{Sl.Atoms.nth(bs, 0n), k, r, Sl.Code.join(~limits, z, c, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, m, env, ks, ws, h, all)}, g1, G}, {==}, {==}, t => {==},
      f => Rn.with.both(~limits, p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.arm(w, k, r, c, o, d, e, F), w => Fl.Step.arm(w, k, r, Sl.Code.join(~limits, z, c, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, m, env, ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v),
        w => St.arm(~limits, w, p, z, h, all, G, m, env, ks, ws, e, g1, F, j, k, r, c, o, d, ihc, iho, ihd))))

def arm.of(~limits: Cfg.Limits, s: Sl.Sym, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +k: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), iho: Ba.Ih(~limits, p, z, o, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G), +l: Y.May(Fl.Atom.val(e, a), s, g)) -> Rn.Seg(~limits, p, Ba.At(Fl.Code.arm{a, k, r, c, o, d}, e, F), Ba.At(Sl.Sym.code(s, j => as => Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(~limits, z, c, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, m, env, ks, ws, h, all)})), g, G)):
  match s:
    case Sl.Sym.ctor{+j, +as}:
      Rn.old.do(~limits, p, Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F}, Ba.At(Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)), g, G), t =>
        Rn.with.old(~limits, p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, w => Fl.Step.arm(w, k, r, c, o, d, e, F), Ba.At(Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z, c, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)), g, G), w => q =>
          arm.ctor(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, j, as, k, r, c, o, d, ihc, iho, ihd, w, (%q : Y.May(_, Sl.Sym.ctor{j, as}, g); l))))
    case Sl.Sym.atom{+b}:
      arm.atom(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, a, k, r, c, o, d, ihc, iho, ihd)

def u32.is(+a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +g: Fl.Val, +w: Fl.Val, +q: {Fl.Atom.val(e, a) == Some{w} : E.Mv()}, +hd: E.Hold(Fl.Atom.val(e, a), g, b), u: G.Num.at(b, g)) -> G.Is.u32(w):
  match u:
    case Tuple{+x, r}:
      (x, K.some.inj(Fl.Val, w, Fl.Val.u32{x}, Equal.trans(E.Mv(), Some{w}, Fl.Atom.val(g, b), Some{Fl.Val.u32{x}}, Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{w}, E.hold.of(Fl.Atom.val(e, a), g, b, w, hd, q)), r)))

def data.u32(~limits: Cfg.Limits, +w: Fl.Val, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), u: G.Is.u32(w)) -> Rn.Seg(~limits, p, Fl.Step.if(Fl.Val.is_data(w), Fl.State{c, e, F}), Ba.At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G)):
  match u:
    case Tuple{+x, r}:
      %Equal.sym(Fl.Val, w, Fl.Val.u32{x}, r) : Rn.Seg(~limits, p, Fl.Step.if(Fl.Val.is_data(_), Fl.State{c, e, F}), Ba.At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G))
      ihc(n, env, ks, ws, e, g, F, i)

def data.if(~limits: Cfg.Limits, z1: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +b: Fl.Atom, +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), +hd: E.Hold(Fl.Atom.val(e, a), g, b), +t1: {Sl.Atom.is_u32(ks, b) == z1 : Bool}) -> Rn.Seg(~limits, p, Ba.At(Fl.Code.data{a, c}, e, F), Ba.At(Sl.Bool.code(z1, u => Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), u => Fl.Code.data{b, Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all)}), g, G)):
  match z1:
    case True{}:
      Rn.old.do(~limits, p, Fl.State{Fl.Code.data{a, c}, e, F}, Ba.At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G), t =>
        Rn.with.old(~limits, p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, w => Fl.Step.if(Fl.Val.is_data(w), Fl.State{c, e, F}), Ba.At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G), w => q =>
          data.u32(~limits, w, p, z, h, all, G, n, env, ks, ws, e, g, F, i, c, ihc, u32.is(a, b, e, g, w, q, hd, G.is.u32(ks, b, g, La.inv.ks(n, env, ks, ws, e, g, F, G, i), t1)))))
    case False{}:
      Rn.both.do(~limits, p, Fl.State{Fl.Code.data{a, c}, e, F}, Fl.State{Fl.Code.data{b, Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all)}, g, G}, {==}, {==}, t => E.term.hold(e, a, g, b, hd, t), f => Rn.with.both(~limits, p, Fl.Atom.val(e, a), g, b, w => Fl.Step.if(Fl.Val.is_data(w), Fl.State{c, e, F}), w => Fl.Step.if(Fl.Val.is_data(w), Fl.State{Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G}), hd, w => St.if(~limits, Fl.Val.is_data(w), p, z, h, all, G, n, env, ks, ws, e, g, F, i, c, ihc)))

def i.data(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G)) -> Rn.Seg(~limits, p, Ba.At(Fl.Code.data{a, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(~limits, z, c, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z, c, m, env, ks, ws, h, all)})), g, G)):
  Ba.gotten(~limits, p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.data{a, c}, e, F), +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(~limits, z, c, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z, c, m, env, ks, ws, h, all)}),
    m => g1 => bs => j => v => data.if(~limits, Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n)), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, a, Sl.Atoms.nth(bs, 0n), c, ihc, Y.nth([a], e, bs, g1, 0n, v), {==}))

def num.val(w: Fl.Val, h: E.T(Fl.Val.is_num(Nt.Num.u32{}, w))) -> G.Is.u32(w):
  Fv.val.at.f(6n, Data, w,
    it => E.T(Fl.Val.is_num(Nt.Num.u32{}, it)),
    _ => {False{} == True{} : Bool},
    it => result => @h: result -> G.Is.u32(it),
    +it => h => K.ff(G.Is.u32(it), h), {==},
    +x => h => (x, {==}))(h)

def num.has(w: Fl.Val, +k: Nat, +ks: La.Ks(), +g: Fl.Val, q: {Fl.Val.at(g, k) == Some{w} : E.Mv()}, u: G.Is.u32(w), l: Y.Knowns(ks, g)) -> Y.Knowns(Con{Sl.Known.u32{k}, ks}, g):
  match u:
    case Tuple{+x, r}:
      ((x, (%r : {Fl.Val.at(g, k) == Some{_} : E.Mv()}; q)), l)

def num.knows(t: Nt.Num, b: Fl.Atom, +w: Fl.Val, +ks: La.Ks(), +g: Fl.Val, q: {Fl.Atom.val(g, b) == Some{w} : E.Mv()}, l: Y.Knowns(ks, g), h: E.T(Fl.Val.is_num(t, w))) -> Y.Knowns(Sl.Known.num(ks, t, b), g):
  match t b:
    case Nt.Num.u32{} Fl.Atom.loc{+k}:
      num.has(w, k, ks, g, q, num.val(w, h), l)
    case Nt.Num.u32{} Fl.Atom.imm{_}:
      l
    case Nt.Num.nat{} _:
      l
    case Nt.Num.word{_} _:
      l

def num.u32(~limits: Cfg.Limits, +w: Fl.Val, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), et: {t == Nt.Num.u32{} : Nt.Num}, u: G.Is.u32(w)) -> Rn.Seg(~limits, p, Fl.Step.pick(Fl.Val.is_num(t, w), c, d, e, F), Ba.At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G)):
  match u:
    case Tuple{+x, r}:
      %Equal.sym(Fl.Val, w, Fl.Val.u32{x}, r) : Rn.Seg(~limits, p, Fl.Step.pick(Fl.Val.is_num(t, _), c, d, e, F), Ba.At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G))
      %Equal.sym(Nt.Num, t, Nt.Num.u32{}, et) : Rn.Seg(~limits, p, Fl.Step.pick(Fl.Val.is_num(_, Fl.Val.u32{x}), c, d, e, F), Ba.At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G))
      ihc(n, env, ks, ws, e, g, F, i)

def hold.both(~limits: Cfg.Limits, +p: Fs.Prog, m: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, -f: Fl.Val -> Fl.Step, f2: Fl.Val -> Fl.Step, +h: E.Hold(m, g, b), k: @+v: Fl.Val -> @+q: {Fl.Atom.val(g, b) == Some{v} : E.Mv()} -> Rn.Seg(~limits, p, f(v), f2(v))) -> Rn.Seg(~limits, p, Fl.Step.with(m, f), Fl.Step.with(Fl.Atom.val(g, b), f2)):
  match m:
    case Some{+v}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, h) : Rn.Seg(~limits, p, f(v), Fl.Step.with(_, f2))
      k(v, h)
    case None{}:
      Rn.seg.wrong(~limits, p, Fl.Step.with(Fl.Atom.val(g, b), f2))

def num.if(~limits: Cfg.Limits, z1: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +z2: Bool, +t: Nt.Num, +a: Fl.Atom, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G), +hd: E.Hold(Fl.Atom.val(e, a), g, b), +t1: {(z2 && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, b))) == z1 : Bool}) ->
  Rn.Seg(~limits, p, Ba.At(Fl.Code.num{t, a, c, d}, e, F), Ba.At(Sl.Bool.code(z1, u => Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), u => Fl.Code.num{t, b, Sl.Code.join(~limits, z, c, n, env, Sl.Known.num(ks, t, b), ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)}), g, G)):
  match z1:
    case True{}:
      +t2 = {K.and.r(z2, Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, b), t1) : E.T(Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, b))}
      Rn.old.do(~limits, p, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, Ba.At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G), t0 =>
        Rn.with.old(~limits, p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, w => Fl.Step.pick(Fl.Val.is_num(t, w), c, d, e, F), Ba.At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G), w => q =>
          num.u32(~limits, w, p, z, h, all, G, n, env, ks, ws, e, g, F, i, t, c, d, ihc, G.num.u32(t, K.and.l(Sl.Num.is_u32(t), Sl.Atom.is_u32(ks, b), t2)), u32.is(a, b, e, g, w, q, hd, G.is.u32(ks, b, g, La.inv.ks(n, env, ks, ws, e, g, F, G, i), K.and.r(Sl.Num.is_u32(t), Sl.Atom.is_u32(ks, b), t2))))))
    case False{}:
      Rn.both.do(~limits, p, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, Fl.State{Fl.Code.num{t, b, Sl.Code.join(~limits, z, c, n, env, Sl.Known.num(ks, t, b), ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all)}, g, G}, {==}, {==}, t0 => E.term.hold(e, a, g, b, hd, t0), f =>
        hold.both(~limits, p, Fl.Atom.val(e, a), g, b, w => Fl.Step.pick(Fl.Val.is_num(t, w), c, d, e, F), w => Fl.Step.pick(Fl.Val.is_num(t, w), Sl.Code.join(~limits, z, c, n, env, Sl.Known.num(ks, t, b), ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G), hd, w => q =>
          St.pick(~limits, Fl.Val.is_num(t, w), p, z, h, all, G, n, env, ks, ws, e, g, F, i, c, d, Sl.Known.num(ks, t, b), t0 => num.knows(t, b, w, ks, g, q, La.inv.ks(n, env, ks, ws, e, g, F, G, i), t0), ihc, ihd)))

def i.num(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +t: Nt.Num, +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Ba.At(Fl.Code.num{t, a, c, d}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Bool.code(Nat.is_lt(z, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(~limits, z, c, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z, c, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(~limits, z, d, m, env, ks, ws, h, all)})), g, G)):
  Ba.gotten(~limits, p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.num{t, a, c, d}, e, F), +as => +m => Sl.Bool.code(Nat.is_lt(z, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(~limits, z, c, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z, c, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(~limits, z, d, m, env, ks, ws, h, all)}),
    m => g1 => bs => j => v => num.if(~limits, Nat.is_lt(z, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(bs, 0n))), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, Nat.is_lt(z, Cfg.limit(~Sl.Join.limit(limits))), t, a, Sl.Atoms.nth(bs, 0n), c, d, ihc, ihd, Y.nth([a], e, bs, g1, 0n, v), {==}))

