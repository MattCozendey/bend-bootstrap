# leg_arm.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./leg_test.bend as LtQ0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_seen.bend as SkQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Me9
import ../../../../../Compiler/Names/proof.bend as Np
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Compiler/Select/proofs/sim_seen.bend as Sk
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Shared/proofs/nums.bend as Nu

def arm.pass(+own9: Ow.Own, only: Bool, b: Bool, +i: List<&2, Word(8n)>, +r: Nat, +ea: Nt.Exp, +z1: Nt.Ins, +z2: Nt.Ins, +z3: Nt.Ins, +z: Nt.Ins, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t1: {Nt.Test.run(Nt.Test.ctor{i}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}, t2: Ss.T(b) -> {Nt.Test.run(Nt.Test.count{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t3: {Nt.Test.run(Nt.Test.exact{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  e2: Ss.T(b) -> {Gv9.Leg.run(own9, n, z2, ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, e3: {Gv9.Leg.run(own9, n, z3, ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}) ->
  {Gv9.Leg.run(own9, n, Sl.Arm.ins(only, i, r, ea, z1, z2, z3), ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  match only b:
    case True{} _:
      Equal.trans(Nt.Res, Gv9.Leg.run(own9, n, Nt.Ins.if{Nt.Test.exact{i, r}, ea, Sl.Exp.any(), z1, z3}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, z3, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs), LtQ0.run.one(own9, n, False{}, Nt.Test.exact{i, r}, ea, z1, z3, ls, h, fs, w, g, t3), e3)
    case False{} True{}:
      Equal.trans(Nt.Res, Gv9.Leg.run(own9, n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs),
        LtQ0.run.one(own9, n, True{}, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1),
        Equal.trans(Nt.Res, Gv9.Leg.run(own9, n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, z2, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs), LtQ0.run.one(own9, n, False{}, Nt.Test.count{i, r}, ea, z1, z2, ls, h, fs, w, g, t2({==})), e2({==})))
    case False{} False{}:
      Equal.trans(Nt.Res, Gv9.Leg.run(own9, n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, z3, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs),
        LtQ0.run.one(own9, n, False{}, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1), e3)

def arm.apart(+own9: Ow.Own, same: Bool, +only: Bool, +i: List<&2, Word(8n)>, +q: Nat, +r: Nat, +o: Fl.Code, +ea: Nt.Exp, +z1: Nt.Ins, +z3: Nt.Ins, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +ij: {i1 == j : List<&2, Word(8n)>}, +named: Me9.Named(w, i1, r), +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +es: {Nat.is_eq(q, r) == same : Bool}, +t: Ss.T(Sl.Arm.is_apart(same, o, i, j)), e3: {Gv9.Leg.run(own9, n, z3, ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}) ->
  {Gv9.Leg.run(own9, n, Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3), ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  match same:
    case True{}:
      %Equal.sym(Nat, q, r, K.eq.nat(q, r, es)) : {Gv9.Leg.run(own9, n, Sl.Arm.ins(only, i, _, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3), ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}
      arm.pass(own9, only, Sd.Name.is_eq(i1, i), i, r, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3, Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), SkQ0.seen.exp(own9, Sl.Tree.named(i), h, ea, ls, w, g, Me9.named.known(w, i1, r, named)), Me9.named.ctor(w, i1, r, i, named), l => Me9.named.count(w, i1, r, i, named, l), Me9.named.exact.r(w, i1, r, i, named),
        _ => (%Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sl.Ins.stuck(), Me9.stuck.code(o, env, k, m, t)) : {Gv9.Leg.run(own9, n, _, ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}; {==}), e3)
    case False{}:
      +ne = {(%Equal.sym(List<&2, Word(8n)>, i1, j, ij) : {Sd.Name.is_eq(_, i) == False{} : Bool}; Np.name.sym(i, j, (%Np.name.and(i, True{}, j) : {_ == False{} : Bool}; Me9.not.false(Sd.Name.same(i, j), t) : {Sd.Name.is_eq(i, j) == False{} : Bool}))) : {Sd.Name.is_eq(i1, i) == False{} : Bool}}
      arm.pass(own9, only, False{}, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3, Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), SkQ0.seen.exp(own9, Sl.Tree.named(i), h, ea, ls, w, g, Me9.named.known(w, i1, r, named)), (%ne : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Me9.named.ctor(w, i1, r, i, named)), l => K.ff({Nt.Test.run(Nt.Test.count{i, q}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, l), Me9.named.exact(w, i1, r, i, q, ne, named),
        l => K.ff({Gv9.Leg.run(own9, n, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, l), e3)

def without.run(+own9: Ow.Own, l: Nat, c: Fl.Code, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +ij: {i1 == j : List<&2, Word(8n)>}, +named: Me9.Named(w, i1, r),
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Atom.exp(env, a), ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_without(l, c, a, j, r))) ->
  {Gv9.Leg.run(own9, n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  match l:
    case 0n:
      Fv.code.at(Nu.n23(), c, z => Sl.Code.is_without(0n, z, a, j, r), z => {Gv9.Leg.run(own9, n, Sn.Gen.code(Sl.Code.gen(z, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, t, {==}, _ => {==})
    case 1n+(+p):
      Fv.code.at2(10n, Nu.n23(), c, z => Sl.Code.is_without(1n+p, z, a, j, r), z => {Gv9.Leg.run(own9, n, Sn.Gen.code(Sl.Code.gen(z, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, t, {==},
        b => i => q => c1 => o1 => d1 => t0 =>
          (+x2 = Sl.Arm.is_apart(Nat.is_eq(q, r), o1, i, j); +x3 = Sl.Code.is_without(p, d1, a, j, r); +t2 = K.and.r(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t0);
          +gb = {(%Me9.atom.same(a, b, K.and.l(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t0)) : {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Atom.exp(env, _), ls) == Some{w} : Maybe<&2, Nt.Wd>}; g) : {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Atom.exp(env, b), ls) == Some{w} : Maybe<&2, Nt.Wd>}};
          +ea = Sl.Atom.exp(env, b); +g1 = Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(i)), Sl.Tree.of(i, q), q, i, ea, m, env, env2 => n2 => Sl.Code.gen(c1, env2, k, n2));
          +g2 = Sl.Code.gen(o1, env, k, m); +g3 = Sl.Code.gen(d1, env, k, m); +only = Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(i)), o1, d1, b, i, q);
          %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))), Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), Sn.Gen.code(g1), Sn.Gen.code(g2), Sn.Gen.code(g3)), Sn.code.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))) : {Gv9.Leg.run(own9, n, _, ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res};
          arm.apart(own9, Nat.is_eq(q, r), only, i, q, r, o1, ea, Sn.Gen.code(g1), Sn.Gen.code(g3), env, k, m, n, ls, h, fs, w, i1, j, ij, named, gb, {==}, K.and.l(x2, x3, t2),
            without.run(own9, p, d1, a, j, r, env, k, m, n, ls, h, fs, w, i1, ij, named, g, K.and.r(x2, x3, t2)))),
        _ => {==})

def out.same(+own9: Ow.Own, +l: Nat, +o: Fl.Code, +d: Fl.Code, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +named: Me9.Named(w, i1, r), +ea: Nt.Exp, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp},
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_stuck(o) && Sl.Code.is_without(l, d, b, j, r)), +q: Ss.T(Sd.Name.is_eq(i1, j))) -> {Gv9.Leg.run(own9, n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sl.Ins.stuck(), Me9.stuck.code(o, env, k, m, K.and.l(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))) : {Gv9.Leg.run(own9, n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, _, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}
  without.run(own9, l, d, b, j, r, env, k, m, n, ls, h, fs, w, i1, Np.name.eq(i1, j, q), named,
    (%Equal.sym(Nt.Exp, Sl.Atom.exp(env, b), ea, eb) : {Gv9.State.exp(own9, SsQ.Here.state(own9, h), _, ls) == Some{w} : Maybe<&2, Nt.Wd>}; g), K.and.r(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))
