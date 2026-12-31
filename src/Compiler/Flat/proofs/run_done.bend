# flat: the block of a code of K is right
# =======================================
#
# Each block that has a code of K does what K does (run_code.bend: code.right), from each
# right start (run_here.bend).

import Base
import ../../shared.bend as Cfg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/prog_homes.bend as H
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_spec.bend as Pr
import ./run_code.bend as C
import ./run_shapes.bend as Sh
import ./run_here.bend as He
# the law code.right is filled in this file
import ./run_step.bend as Rs

# what is known of a code c with its levels ls, for the program p: it fits them, E has the
# templates of its sites, from the number u on, and p has the homes that the plain code names
def Known(+c: Cd.Code, +E: D.Env, -p: Fs.Prog, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, -g: Bool) -> Data:
  R.P3(Sh.Fit(c, D.Env.defs(E), ls, g), Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, ls, n), h, u), E), R.True(H.Code.in(C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p))))

# LEMMA: from there the plain code comes to an end that is right
def code.done(~limits: Cfg.Limits, +c: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, k: Known(c, E, p, h, ns, ls, n, u, g),
  +x: R.Cx, +e: {R.Cx.env(x) == E : D.Env}, real: N.Real(x), +n0: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, here: C.Here(c, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}):
  ((_, kd), (own, within)) = k
  +i = {Equal.sym(D.Env, R.Cx.env(x), E, e) : {E == R.Cx.env(x) : D.Env}}
  C.code.right(~limits, c, p, x, real, h, ns, (%i : Pr.Infos.are_true(~limits, ns, _); infos), (%i : S.Entries(_); calls), (%i : Pr.Trees(p, _); trees), ls, n, u, g, (%i : K.Kd(c, D.Env.defs(_), Re.Lvs.shs(ls), g); kd),
    (%i : Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, ls, n), h, u), _); own), (%i : R.True(H.Code.in(C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), S.Env.names(_), S.Prog.parts(p))); within), n0, q, env, fs, here)

# what E says of the block of a site
def Said(-E: D.Env, -g: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -e: Bool) -> Data:
  He.Said(E, g, t, l, e)

def said.at(-E: D.Env, -x: R.Cx, -g: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -b: Bool, e: {R.Cx.env(x) == E : D.Env}, s: Said(E, g, t, l, b)) -> Said(R.Cx.env(x), g, t, l, b):
  %Equal.sym(D.Env, R.Cx.env(x), E, e) : Said(_, g, t, l, b)
  s

def frame.run(~limits: Cfg.Limits, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, +hc: Sh.Caught(xs, 1n),
  +s: Said(E, g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), +k: Known(f, E, p, h, ns, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), u, e), +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +i: {R.Cx.env(x) == E : D.Env},
  b: N.Begins(g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), x, n, env, fs, kf), r: N.Real(x)) -> N.Runs(p, x, n, N.Rank.of(g, Ps.Way.tpl(Fl.Way.frame{}, f, xs)), Fl.State{C.Code.plain(f, Fa.Place{h, ns}, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), u), env, fs}):
  code.done(~limits, f, p, E, h, ns, infos, calls, trees, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), u, e, k, x, i, r, n, N.Rank.of(g, Ps.Way.tpl(Fl.Way.frame{}, f, xs)), env, fs,
    He.frame.here(l, f, xs, e, x, n, env, fs, kf, hc, g, said.at(E, x, g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e, i, s), b))

# LEMMA: the block of a frame, with the code f. l: it waits for a list
def frame.right(~limits: Cfg.Limits, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, +hc: Sh.Caught(xs, 1n),
  +s: Said(E, g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), +k: Known(f, E, p, h, ns, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), u, e)) ->
  N.Block.right(p, E, g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), C.Code.plain(f, Fa.Place{h, ns}, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), u)):
  x => n => env => fs => kf => i => b => r => frame.run(~limits, f, xs, l, e, g, p, E, h, ns, infos, calls, trees, u, hc, s, k, x, n, env, fs, kf, i, b, r)

def fun.run(~limits: Cfg.Limits, +q: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, +hc: Sh.Caught(xs, 1n),
  +s: Said(E, g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), +k: Known(f, E, p, h, ns, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs), u, e), +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +i: {R.Cx.env(x) == E : D.Env},
  b: N.Begins(g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), x, n, env, fs, kf), r: N.Real(x)) -> N.Runs(p, x, n, N.Rank.of(g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs)), Fl.State{C.Code.plain(f, Fa.Place{h, ns}, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs), u), env, fs}):
  code.done(~limits, f, p, E, h, ns, infos, calls, trees, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs), u, e, k, x, i, r, n, N.Rank.of(g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs)), env, fs,
    He.fun.here(q, l, f, xs, e, x, n, env, fs, kf, hc, g, said.at(E, x, g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e, i, s), b))

# LEMMA: the block of a function
def fun.right(~limits: Cfg.Limits, +q: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, +hc: Sh.Caught(xs, 1n),
  +s: Said(E, g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), +k: Known(f, E, p, h, ns, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs), u, e)) ->
  N.Block.right(p, E, g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), C.Code.plain(f, Fa.Place{h, ns}, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs), u)):
  x => n => env => fs => kf => i => b => r => fun.run(~limits, q, f, xs, l, e, g, p, E, h, ns, infos, calls, trees, u, hc, s, k, x, n, env, fs, kf, i, b, r)

def exp.run(~limits: Cfg.Limits, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, +hc: Sh.Caught(xs, 0n),
  +s: Said(E, g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), +k: Known(f, E, p, h, ns, xs, Ps.Held.count(xs), u, e), +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +i: {R.Cx.env(x) == E : D.Env},
  b: N.Begins(g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), x, n, env, fs, kf), r: N.Real(x)) -> N.Runs(p, x, n, N.Rank.of(g, Ps.Way.tpl(Fl.Way.exp{}, f, xs)), Fl.State{C.Code.plain(f, Fa.Place{h, ns}, xs, Ps.Held.count(xs), u), env, fs}):
  code.done(~limits, f, p, E, h, ns, infos, calls, trees, xs, Ps.Held.count(xs), u, e, k, x, i, r, n, N.Rank.of(g, Ps.Way.tpl(Fl.Way.exp{}, f, xs)), env, fs,
    He.exp.here(l, f, xs, e, x, n, env, fs, kf, hc, g, said.at(E, x, g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e, i, s), b))

# LEMMA: the block of a thunk
def exp.right(~limits: Cfg.Limits, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, +hc: Sh.Caught(xs, 0n),
  +s: Said(E, g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), +k: Known(f, E, p, h, ns, xs, Ps.Held.count(xs), u, e)) ->
  N.Block.right(p, E, g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), C.Code.plain(f, Fa.Place{h, ns}, xs, Ps.Held.count(xs), u)):
  x => n => env => fs => kf => i => b => r => exp.run(~limits, f, xs, l, e, g, p, E, h, ns, infos, calls, trees, u, hc, s, k, x, n, env, fs, kf, i, b, r)

def run.run(~limits: Cfg.Limits, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, +hc: Sh.Caught(xs, 0n),
  +s: Said(E, g, Ps.Way.tpl(Fl.Way.run{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), +k: Known(f, E, p, h, ns, xs, Ps.Held.count(xs), u, e), +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +i: {R.Cx.env(x) == E : D.Env},
  b: N.Begins(g, Ps.Way.tpl(Fl.Way.run{}, f, xs), x, n, env, fs, kf), r: N.Real(x)) -> N.Runs(p, x, n, N.Rank.of(g, Ps.Way.tpl(Fl.Way.run{}, f, xs)), Fl.State{C.Code.plain(f, Fa.Place{h, ns}, xs, Ps.Held.count(xs), u), env, fs}):
  code.done(~limits, f, p, E, h, ns, infos, calls, trees, xs, Ps.Held.count(xs), u, e, k, x, i, r, n, N.Rank.of(g, Ps.Way.tpl(Fl.Way.run{}, f, xs)), env, fs,
    He.run.here(l, f, xs, e, x, n, env, fs, kf, hc, g, said.at(E, x, g, Ps.Way.tpl(Fl.Way.run{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e, i, s), b))

# LEMMA: the first block of the tree of a function, or of a program
def run.right(~limits: Cfg.Limits, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, +hc: Sh.Caught(xs, 0n),
  +s: Said(E, g, Ps.Way.tpl(Fl.Way.run{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), +k: Known(f, E, p, h, ns, xs, Ps.Held.count(xs), u, e)) ->
  N.Block.right(p, E, g, Ps.Way.tpl(Fl.Way.run{}, f, xs), C.Code.plain(f, Fa.Place{h, ns}, xs, Ps.Held.count(xs), u)):
  x => n => env => fs => kf => i => b => r => run.run(~limits, f, xs, l, e, g, p, E, h, ns, infos, calls, trees, u, hc, s, k, x, n, env, fs, kf, i, b, r)

def none.run(~limits: Cfg.Limits, +f: Cd.Code, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat,
  +s: Said(E, g, Dr.Def.entry(Nil{}, f), D.Fit.terms{}, e), +k: Known(f, E, p, h, ns, He.none.levels(), 0n, u, e), +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +i: {R.Cx.env(x) == E : D.Env},
  b: N.Begins(g, Dr.Def.entry(Nil{}, f), x, n, env, fs, kf), r: N.Real(x)) -> N.Runs(p, x, n, N.Rank.of(g, Dr.Def.entry(Nil{}, f)), Fl.State{C.Code.plain(f, Fa.Place{h, ns}, He.none.levels(), 0n, u), env, fs}):
  code.done(~limits, f, p, E, h, ns, infos, calls, trees, He.none.levels(), 0n, u, e, k, x, i, r, n, N.Rank.of(g, Dr.Def.entry(Nil{}, f)), env, fs,
    He.none.here(f, e, x, n, env, fs, kf, g, said.at(E, x, g, Dr.Def.entry(Nil{}, f), D.Fit.terms{}, e, i, s), b))

# LEMMA: the first block for the calls of a def that is no function
def none.right(~limits: Cfg.Limits, +f: Cd.Code, +e: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat,
  +s: Said(E, g, Dr.Def.entry(Nil{}, f), D.Fit.terms{}, e), +k: Known(f, E, p, h, ns, He.none.levels(), 0n, u, e)) ->
  N.Block.right(p, E, g, Dr.Def.entry(Nil{}, f), C.Code.plain(f, Fa.Place{h, ns}, He.none.levels(), 0n, u)):
  x => n => env => fs => kf => i => b => r => none.run(~limits, f, e, g, p, E, h, ns, infos, calls, trees, u, s, k, x, n, env, fs, kf, i, b, r)
