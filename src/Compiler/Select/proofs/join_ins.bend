# selection: each instruction of both codes
# =========================================

import Base
import ../../shared/wasm/kit.bend as K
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

def i.open(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.open{a, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.open{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.open{a, c}, e, F), +as => +m => Fl.Code.open{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.open{a, c}, e, F}, Fl.State{Fl.Code.open{Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, g1, G}, {==}, t => {==},
      f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.open(w, c, e, F), w => Fl.Step.open(w, Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v),
        w => St.open(w, p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, ihc))))

def i.split(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +q: Bool, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.split{q, a, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.split{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.split{q, a, c}, e, F), +as => +m => Fl.Code.split{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.split{q, a, c}, e, F}, Fl.State{Fl.Code.split{q, Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, g1, G}, {==}, t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t),
      f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.split(q, Fl.Val.two(w), c, e, F), w => Fl.Step.split(q, Fl.Val.two(w), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v),
        w => St.split(Fl.Val.two(w), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, q, c, ihc))))

def i.pair(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +q: Bool, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.pair{q, a, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.pair{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.pair{q, a, c}, e, F), +as => +m => Fl.Code.pair{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.pair{q, a, c}, e, F}, Fl.State{Fl.Code.pair{q, Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, g1, G}, {==}, t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t),
      f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.split(q, Fl.Val.pair(w), c, e, F), w => Fl.Step.split(q, Fl.Val.pair(w), Sl.Code.join(z, c, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v),
        w => St.split(Fl.Val.pair(w), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, q, c, ihc))))

def i.unpair(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.unpair{a, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.unpair{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.unpair{a, c}, e, F), +as => +m => Fl.Code.unpair{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.unpair{a, c}, e, F}, Fl.State{Fl.Code.unpair{Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)}, g1, G}, {==}, t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t),
      f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.unpair(Fl.Val.two(w), c, e, F), w => Fl.Step.unpair(Fl.Val.two(w), Sl.Code.join(z, c, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v),
        w => St.unpair(Fl.Val.two(w), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, ihc))))

def i.rfl(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.rfl{a, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.rfl{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.rfl{a, c}, e, F), +as => +m => Fl.Code.rfl{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.rfl{a, c}, e, F}, Fl.State{Fl.Code.rfl{Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all)}, g1, G}, {==}, t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t),
      f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.rfl(w, Fl.State{c, e, F}), w => Fl.Step.rfl(w, Fl.State{Sl.Code.join(z, c, m, env, ks, ws, h, all), g1, G}), Y.nth([a], e, bs, g1, 0n, v),
        w => St.rfl(w, p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, ihc))))

def i.mat(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +k: List<&2, Word(8n)>, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), ihd: Ba.Ih(p, z, d, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.mat{a, k, c, d}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.mat{Sl.Atoms.nth(as, 0n), k, Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.mat{a, k, c, d}, e, F), +as => +m => Fl.Code.mat{Sl.Atoms.nth(as, 0n), k, Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.mat{a, k, c, d}, e, F}, Fl.State{Fl.Code.mat{Sl.Atoms.nth(bs, 0n), k, Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}, g1, G}, {==}, t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t),
      f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.mat(w, k, c, d, e, F), w => Fl.Step.mat(w, k, Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v),
        w => St.mat(w, p, z, h, all, G, m, env, ks, ws, e, g1, F, j, k, c, d, ihc, ihd))))

def i.more(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), ihd: Ba.Ih(p, z, d, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.more{a, c, d}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.more{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.more{a, c, d}, e, F), +as => +m => Fl.Code.more{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.more{a, c, d}, e, F}, Fl.State{Fl.Code.more{Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}, g1, G}, {==}, t => {==},
      f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.more(w, c, d, e, F), w => Fl.Step.more(w, Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v),
        w => St.more(w, p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, d, ihc, ihd))))

def i.len(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), ihd: Ba.Ih(p, z, d, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.len{a, c, d}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.len{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.len{a, c, d}, e, F), +as => +m => Fl.Code.len{Sl.Atoms.nth(as, 0n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.len{a, c, d}, e, F}, Fl.State{Fl.Code.len{Sl.Atoms.nth(bs, 0n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}, g1, G}, {==}, t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v), t),
      f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), w => Fl.Step.found(Fl.Val.size(w), c, d, e, F), w => Fl.Step.found(Fl.Val.size(w), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all), g1, G), Y.nth([a], e, bs, g1, 0n, v),
        w => St.found(Fl.Val.size(w), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, d, ihc, ihd))))

def i.test(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), ihd: Ba.Ih(p, z, d, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.test{r, a, b, c, d}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a, b], env, n), +as => +m => Fl.Code.test{r, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a, b], Ba.At(Fl.Code.test{r, a, b, c, d}, e, F), +as => +m => Fl.Code.test{r, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.test{r, a, b, c, d}, e, F}, Fl.State{Fl.Code.test{r, Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n), Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}, g1, G}, {==}, t => Y.second.hold(Nt.Rel.is_two(r), e, b, g1, Sl.Atoms.nth(bs, 1n), Y.nth([a, b], e, bs, g1, 1n, v), t),
      f => Rn.with2.both(p, Fl.Atom.val(e, a), Fl.Atom.val(e, b), g1, Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n), x => y => Fl.Step.test(Fl.Rel.run(r, x, y), c, d, e, F), x => y => Fl.Step.test(Fl.Rel.run(r, x, y), Sl.Code.join(z, c, m, env, ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all), g1, G), Y.nth([a, b], e, bs, g1, 0n, v), Y.nth([a, b], e, bs, g1, 1n, v),
        x => y => St.test(Fl.Rel.run(r, x, y), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, d, ihc, ihd))))

def i.at(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), ihd: Ba.Ih(p, z, d, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.at{a, b, b2, c, d}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a, b, b2], env, n), +as => +m => Fl.Code.at{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a, b, b2], Ba.At(Fl.Code.at{a, b, b2, c, d}, e, F), +as => +m => Fl.Code.at{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.at{a, b, b2, c, d}, e, F}, Fl.State{Fl.Code.at{Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n), Sl.Atoms.nth(bs, 2n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}, g1, G}, {==}, t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a, b, b2], e, bs, g1, 0n, v), t),
      f => Rn.with.both(p, Fl.Atom.val(e, a), g1, Sl.Atoms.nth(bs, 0n), x => Fl.Step.with2(Fl.Atom.val(e, b), Fl.Atom.val(e, b2), y => y2 => Fl.Step.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.look(x, n0, i0)), c, d, e, F)), x => Fl.Step.with2(Fl.Atom.val(g1, Sl.Atoms.nth(bs, 1n)), Fl.Atom.val(g1, Sl.Atoms.nth(bs, 2n)), y => y2 => Fl.Step.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.look(x, n0, i0)), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all), g1, G)), Y.nth([a, b, b2], e, bs, g1, 0n, v),
        x => Rn.with2.both(p, Fl.Atom.val(e, b), Fl.Atom.val(e, b2), g1, Sl.Atoms.nth(bs, 1n), Sl.Atoms.nth(bs, 2n), y => y2 => Fl.Step.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.look(x, n0, i0)), c, d, e, F), y => y2 => Fl.Step.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.look(x, n0, i0)), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all), g1, G), Y.nth([a, b, b2], e, bs, g1, 1n, v), Y.nth([a, b, b2], e, bs, g1, 2n, v),
        y => y2 => St.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.look(x, n0, i0)), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, d, ihc, ihd)))))

def i.put(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +x0: Fl.Atom, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), ihd: Ba.Ih(p, z, d, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.put{a, b, b2, x0, c, d}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a, b, b2, x0], env, n), +as => +m => Fl.Code.put{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Atoms.nth(as, 3n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a, b, b2, x0], Ba.At(Fl.Code.put{a, b, b2, x0, c, d}, e, F), +as => +m => Fl.Code.put{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Atoms.nth(as, 3n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)},
    m => g1 => bs => j => v => Rn.both.do(p, Fl.State{Fl.Code.put{a, b, b2, x0, c, d}, e, F}, Fl.State{Fl.Code.put{Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n), Sl.Atoms.nth(bs, 2n), Sl.Atoms.nth(bs, 3n), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all)}, g1, G}, {==}, t0 => La.and.both(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, x0), Fl.Atom.is_term(g1, Sl.Atoms.nth(bs, 0n)), Fl.Atom.is_term(g1, Sl.Atoms.nth(bs, 3n)), t => E.term.hold(e, a, g1, Sl.Atoms.nth(bs, 0n), Y.nth([a, b, b2, x0], e, bs, g1, 0n, v), t), t => E.term.hold(e, x0, g1, Sl.Atoms.nth(bs, 3n), Y.nth([a, b, b2, x0], e, bs, g1, 3n, v), t), t0),
      f => Rn.with2.both(p, Fl.Atom.val(e, a), Fl.Atom.val(e, x0), g1, Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 3n), x => w => Fl.Step.with2(Fl.Atom.val(e, b), Fl.Atom.val(e, b2), y => y2 => Fl.Step.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.write(x, n0, i0, w)), c, d, e, F)), x => w => Fl.Step.with2(Fl.Atom.val(g1, Sl.Atoms.nth(bs, 1n)), Fl.Atom.val(g1, Sl.Atoms.nth(bs, 2n)), y => y2 => Fl.Step.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.write(x, n0, i0, w)), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all), g1, G)), Y.nth([a, b, b2, x0], e, bs, g1, 0n, v), Y.nth([a, b, b2, x0], e, bs, g1, 3n, v),
        x => w => Rn.with2.both(p, Fl.Atom.val(e, b), Fl.Atom.val(e, b2), g1, Sl.Atoms.nth(bs, 1n), Sl.Atoms.nth(bs, 2n), y => y2 => Fl.Step.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.write(x, n0, i0, w)), c, d, e, F), y => y2 => Fl.Step.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.write(x, n0, i0, w)), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z, d, m, env, ks, ws, h, all), g1, G), Y.nth([a, b, b2, x0], e, bs, g1, 1n, v), Y.nth([a, b, b2, x0], e, bs, g1, 2n, v),
        y => y2 => St.array(Fl.Val.two_u32(y, y2, n0 => i0 => Fl.Val.write(x, n0, i0, w)), p, z, h, all, G, m, env, ks, ws, e, g1, F, j, c, d, ihc, ihd)))))

def op.words(o: Fl.Op, +c: Fl.Code, +c2: Fl.Code, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +G: Y.Frs(), +bs: Y.Atms(), +x: Fl.Val, r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}, r2: {Fl.Op.run(Sl.Op.on(o, bs), g) == Some{x} : E.Mv()}) ->
  {Fs.State.words(Fl.State{Fl.Code.op{Sl.Op.on(o, bs), c2}, g, G}) == Fs.State.words(Fl.State{Fl.Code.op{o, c}, e, F}) : Nat}:
  match o:
    case Fl.Op.prim{+q, +a, +b}:
      %Equal.sym(E.Mv(), Fl.Op.run(Fl.Op.prim{q, a, b}, e), Some{x}, r) : {Fs.Maybe.words(Fl.Op.run(Sl.Op.on(Fl.Op.prim{q, a, b}, bs), g), False{}) == Fs.Maybe.words(_, False{}) : Nat}
      %Equal.sym(E.Mv(), Fl.Op.run(Sl.Op.on(Fl.Op.prim{q, a, b}, bs), g), Some{x}, r2) : {Fs.Maybe.words(_, False{}) == Fs.Maybe.words(Some{x}, False{}) : Nat}
      {==}
    case Fl.Op.tup{_, _, _}:
      {==}
    case Fl.Op.con{_, _}:
      {==}
    case Fl.Op.ctor{_, _}:
      {==}
    case Fl.Op.fun{_, _}:
      {==}
    case Fl.Op.exp{_, _}:
      {==}
    case Fl.Op.pick{_, _, _, _, _}:
      {==}

def op.knows(+p: Fs.Prog, +o: Fl.Op, +G: Y.Frs(), +x: Fl.Val, +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +r2: {Fl.Op.run(o, g) == Some{x} : E.Mv()}) -> La.Inv(1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, o}, ks}, ws, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), F, G):
  +y = {E.ext.snoc(g, x) : E.Ext(g, Fl.Val.snoc(g, x))}
  Ba.inv.knows(Con{Sl.Known.op{n, o}, ks}, G, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), F, Ba.inv.one(p, G, x, n, env, ks, ws, e, g, F, i),
    ((x, (G.at.level(g, x, n, La.inv.len(n, env, ks, ws, e, g, F, G, i)), Y.op.ext(o, g, Fl.Val.snoc(g, x), x, y, r2))), Y.knowns.ext(ks, g, Fl.Val.snoc(g, x), y, La.inv.ks(n, env, ks, ws, e, g, F, G, i))))

def op.go(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +o: Fl.Op, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G), +bs: Y.Atms(), +v: E.Vals(Sl.Op.atoms(o), e, bs, g), +x: Fl.Val, +r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}, +r2: {Fl.Op.run(Sl.Op.on(o, bs), g) == Some{x} : E.Mv()}) ->
  Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.op{o, c}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.op{Sl.Op.on(o, bs), Sl.Code.join(z, c, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, bs)}, ks}, ws, h, all)}, g, G}}):
  Rn.both.do(p, Fl.State{Fl.Code.op{o, c}, e, F}, Fl.State{Fl.Code.op{Sl.Op.on(o, bs), Sl.Code.join(z, c, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, bs)}, ks}, ws, h, all)}, g, G}, La.le.eq(Fs.State.words(Fl.State{Fl.Code.op{Sl.Op.on(o, bs), Sl.Code.join(z, c, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, bs)}, ks}, ws, h, all)}, g, G}), Fs.State.words(Fl.State{Fl.Code.op{o, c}, e, F}), op.words(o, c, Sl.Code.join(z, c, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, bs)}, ks}, ws, h, all), e, g, F, G, bs, x, r, r2)), t => Y.op.fine(o, e, bs, g, v, t),
    t => (%Equal.sym(E.Mv(), Fl.Op.run(o, e), Some{x}, r) : Rn.Seg(p, Fl.Step.with(_, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}), Fl.Step.with(Fl.Op.run(Sl.Op.on(o, bs), g), w => Fl.Step.next{Fl.State{Sl.Code.join(z, c, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, bs)}, ks}, ws, h, all), Fl.Val.snoc(g, w), G}}));
      %Equal.sym(E.Mv(), Fl.Op.run(Sl.Op.on(o, bs), g), Some{x}, r2) : Rn.Seg(p, Fl.Step.with(Some{x}, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}), Fl.Step.with(_, w => Fl.Step.next{Fl.State{Sl.Code.join(z, c, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, bs)}, ks}, ws, h, all), Fl.Val.snoc(g, w), G}}));
      ihc(1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, bs)}, ks}, ws, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), F, op.knows(p, Sl.Op.on(o, bs), G, x, n, env, ks, ws, e, g, F, i, r2))))

def i.op(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +o: Fl.Op, +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.op{o, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of(Sl.Op.atoms(o), env, n), +as => +m => Fl.Code.op{Sl.Op.on(o, as), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all)}), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, Sl.Op.atoms(o), Ba.At(Fl.Code.op{o, c}, e, F), +as => +m => Fl.Code.op{Sl.Op.on(o, as), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all)},
    m => g1 => bs => j => v => E.opt(Fl.Val, Fl.Op.run(o, e), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.op{o, c}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.op{Sl.Op.on(o, bs), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, bs)}, ks}, ws, h, all)}, g1, G}}),
      q => La.none(p, Fl.State{Fl.Code.op{o, c}, e, F}, Fl.Step.next{Fl.State{Fl.Code.op{Sl.Op.on(o, bs), Sl.Code.join(z, c, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, bs)}, ks}, ws, h, all)}, g1, G}}, (%Equal.sym(E.Mv(), Fl.Op.run(o, e), None{}, q) : {Fl.Step.with(_, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}) == Fl.Step.wrong{} : Fl.Step}; {==})),
      x => r => op.go(p, z, h, all, G, m, env, ks, ws, e, g1, F, j, o, c, ihc, bs, v, x, r, Y.op.hold(o, e, bs, g1, x, v, r))))

def push.inv(+G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +f: Nt.Fn, +bs: Y.Atms(), +w: Fl.Val, +q: {Fl.Atom.vals(g, bs) == Some{w} : E.Mv()}) -> La.Inv(n, env, ks, Con{Sl.Held{f, bs}, ws}, e, g, Con{Fl.Frame{f, w}, F}, G):
  (La.inv.len(n, env, ks, ws, e, g, F, G, i), (La.inv.env(n, env, ks, ws, e, g, F, G, i), (La.inv.ks(n, env, ks, ws, e, g, F, G, i), (w, (F, (q, ({==}, La.inv.ws(n, env, ks, ws, e, g, F, G, i))))))))

def i.push(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +f: Nt.Fn, +l: Y.Atms(), +c: Fl.Code, ihc: Ba.Ih(p, z, c, h, all, G)) -> Rn.Seg(p, Ba.At(Fl.Code.push{f, l, c}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of(l, env, n), +as => +m => Sl.Code.join(z, c, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all)), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, l, Ba.At(Fl.Code.push{f, l, c}, e, F), +as => +m => Sl.Code.join(z, c, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all),
    m => g1 => bs => j => v => Rn.old.do(p, Fl.State{Fl.Code.push{f, l, c}, e, F}, Ba.At(Sl.Code.join(z, c, m, env, ks, Con{Sl.Held{f, bs}, ws}, h, all), g1, G), t =>
      Rn.with.old(p, Fl.Atom.vals(e, l), Fl.Atom.vals(e, l), {==}, w => Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{f, w}, F}}}, Ba.At(Sl.Code.join(z, c, m, env, ks, Con{Sl.Held{f, bs}, ws}, h, all), g1, G), w => q =>
        ihc(m, env, ks, Con{Sl.Held{f, bs}, ws}, e, g1, Con{Fl.Frame{f, w}, F}, push.inv(G, m, env, ks, ws, e, g1, F, j, f, bs, w, E.vals.hold(l, e, bs, g1, w, v, q))))))

def i.ret(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +a: Fl.Atom) -> Rn.Seg(p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.ret{a}, e, F), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}),
    m => g1 => bs => j => v => La.helds(ws, p, Ba.At(Fl.Code.ret{a}, e, F), Fl.Code.ret{Sl.Atoms.nth(bs, 0n)}, g1, G, F, La.inv.ws(m, env, ks, ws, e, g1, F, G, j), La.ret(p, ok, e, g1, F, a, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v))))

def i.eval(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +a: Fl.Atom) -> Rn.Seg(p, Ba.At(Fl.Code.eval{a}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)})), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a], Ba.At(Fl.Code.eval{a}, e, F), +as => +m => Sl.Helds.code(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}),
    m => g1 => bs => j => v => La.helds(ws, p, Ba.At(Fl.Code.eval{a}, e, F), Fl.Code.eval{Sl.Atoms.nth(bs, 0n)}, g1, G, F, La.inv.ws(m, env, ks, ws, e, g1, F, G, j), La.eval(p, ok, e, g1, F, a, Sl.Atoms.nth(bs, 0n), Y.nth([a], e, bs, g1, 0n, v))))

def i.app(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +t: Bool, +a: Fl.Atom, +b: Fl.Atom) -> Rn.Seg(p, Ba.At(Fl.Code.app{t, a, b}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a, b], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.app{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)})), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a, b], Ba.At(Fl.Code.app{t, a, b}, e, F), +as => +m => Sl.Helds.code(ws, Fl.Code.app{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}),
    m => g1 => bs => j => v => La.helds(ws, p, Ba.At(Fl.Code.app{t, a, b}, e, F), Fl.Code.app{t, Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n)}, g1, G, F, La.inv.ws(m, env, ks, ws, e, g1, F, G, j), La.app(p, ok, t, e, g1, F, a, Sl.Atoms.nth(bs, 0n), b, Sl.Atoms.nth(bs, 1n), Y.nth([a, b], e, bs, g1, 0n, v), Y.nth([a, b], e, bs, g1, 1n, v))))

def i.apply(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +t: Bool, +a: Fl.Atom, +b: Fl.Atom) -> Rn.Seg(p, Ba.At(Fl.Code.apply{t, a, b}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a, b], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)})), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a, b], Ba.At(Fl.Code.apply{t, a, b}, e, F), +as => +m => Sl.Helds.code(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}),
    m => g1 => bs => j => v => La.helds(ws, p, Ba.At(Fl.Code.apply{t, a, b}, e, F), Fl.Code.apply{t, Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n)}, g1, G, F, La.inv.ws(m, env, ks, ws, e, g1, F, G, j), La.apply(p, ok, t, e, g1, F, a, Sl.Atoms.nth(bs, 0n), b, Sl.Atoms.nth(bs, 1n), Y.nth([a, b], e, bs, g1, 0n, v), Y.nth([a, b], e, bs, g1, 1n, v))))

def i.min(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +a: Fl.Atom, +b: Fl.Atom) -> Rn.Seg(p, Ba.At(Fl.Code.min{a, b}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of([a, b], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)})), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, [a, b], Ba.At(Fl.Code.min{a, b}, e, F), +as => +m => Sl.Helds.code(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}),
    m => g1 => bs => j => v => La.helds(ws, p, Ba.At(Fl.Code.min{a, b}, e, F), Fl.Code.min{Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n)}, g1, G, F, La.inv.ws(m, env, ks, ws, e, g1, F, G, j), La.min(p, ok, e, g1, F, a, Sl.Atoms.nth(bs, 0n), b, Sl.Atoms.nth(bs, 1n), Y.nth([a, b], e, bs, g1, 0n, v), Y.nth([a, b], e, bs, g1, 1n, v))))

def i.jump(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +f: Nt.Fn, +l: Y.Atms()) -> Rn.Seg(p, Ba.At(Fl.Code.jump{f, l}, e, F), Ba.At(Sl.Got.code(Sl.Gots.of(l, env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.jump{f, as})), g, G)):
  Ba.gotten(p, G, n, env, ks, ws, e, g, F, i, l, Ba.At(Fl.Code.jump{f, l}, e, F), +as => +m => Sl.Helds.code(ws, Fl.Code.jump{f, as}),
    m => g1 => bs => j => v => La.helds(ws, p, Ba.At(Fl.Code.jump{f, l}, e, F), Fl.Code.jump{f, bs}, g1, G, F, La.inv.ws(m, env, ks, ws, e, g1, F, G, j), La.jump(p, ok, f, e, g1, F, l, bs, v)))

def i.stuck(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G)) -> Rn.Seg(p, Ba.At(Fl.Code.stuck{}, e, F), Ba.At(Sl.Helds.code(ws, Fl.Code.stuck{}), g, G)):
  La.helds(ws, p, Ba.At(Fl.Code.stuck{}, e, F), Fl.Code.stuck{}, g, G, F, La.inv.ws(n, env, ks, ws, e, g, F, G, i), La.stuck(p, e, g, F))
