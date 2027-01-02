# flat: what is known of the codes after an instruction
# =====================================================
#
# The premises of code.right (run_code.bend) that say nothing of a run: the code fits its
# levels, E has the templates of its sites, and the program has the homes that Flat's code
# names. Each lemma takes them from an instruction to a code after it.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/prog_homes.bend as H
import ../../Drive/proofs/tab_kit.bend as Tk
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_spec.bend as Pr
import ./run_shapes.bend as F
import ./run_flat.bend as Ff
import ./run_places.bend as Pl
import ./run_step_apart.bend as Ap
import ./run_step_tests.bend as Te
import ./run_step_ways.bend as Wy
import ./run_step_lists.bend as Ls
import ./run_step_sites.bend as Si

def In(-c: Fl.Code, -p: Fs.Prog, -E: D.Env) -> Data:
  R.True(H.Code.in(c, S.Env.names(E), S.Prog.parts(p)))

# what is known of the code c, whose sites have the numbers from u on
def Part(-c: Cd.Code, -p: Fs.Prog, -E: D.Env, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -ls: List<&2, Ps.Lv>, -n: Nat, -u: Nat, -g: Bool) -> Data:
  R.P3(F.Fit(c, D.Env.defs(E), ls, g), Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, ls, n), h, u), E), In(C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), p, E))

def part.fit(-c: Cd.Code, -p: Fs.Prog, -E: D.Env, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -ls: List<&2, Ps.Lv>, -n: Nat, -u: Nat, -g: Bool, x: Part(c, p, E, h, ns, ls, n, u, g)) -> F.Fit(c, D.Env.defs(E), ls, g):
  match x:
    case Tuple{a, _}:
      a

def part.kd(-c: Cd.Code, -p: Fs.Prog, -E: D.Env, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -ls: List<&2, Ps.Lv>, -n: Nat, -u: Nat, -g: Bool, x: Part(c, p, E, h, ns, ls, n, u, g)) -> K.Kd(c, D.Env.defs(E), Re.Lvs.shs(ls), g):
  match x:
    case Tuple{Tuple{_, k}, _}:
      k

def part.has(-c: Cd.Code, -p: Fs.Prog, -E: D.Env, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -ls: List<&2, Ps.Lv>, -n: Nat, -u: Nat, -g: Bool, x: Part(c, p, E, h, ns, ls, n, u, g)) -> Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, ls, n), h, u), E):
  match x:
    case Tuple{_, Tuple{o, _}}:
      o

def part.in(-c: Cd.Code, -p: Fs.Prog, -E: D.Env, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -ls: List<&2, Ps.Lv>, -n: Nat, -u: Nat, -g: Bool, x: Part(c, p, E, h, ns, ls, n, u, g)) -> In(C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), p, E):
  match x:
    case Tuple{_, Tuple{_, w}}:
      w

# The homes that a code names
# ---------------------------

# Flat leaves out an instruction f before a code that is stuck
def with.in(c: Fl.Code, -f: Fl.Code -> Fl.Code, -p: Fs.Prog, -E: D.Env, h: In(Fa.Code.with(c, f), p, E), k: @h: In(f(c), p, E) -> In(c, p, E)) -> In(c, p, E):
  match c:
    case Fl.Code.stuck{}:
      {==}
    case Fl.Code.op{_, _}:
      k(h)
    case Fl.Code.push{_, _, _}:
      k(h)
    case Fl.Code.open{_, _}:
      k(h)
    case Fl.Code.split{_, _, _}:
      k(h)
    case Fl.Code.unpair{_, _}:
      k(h)
    case Fl.Code.pair{_, _, _}:
      k(h)
    case Fl.Code.data{_, _}:
      k(h)
    case Fl.Code.rfl{_, _}:
      k(h)
    case Fl.Code.mat{_, _, _, _}:
      k(h)
    case Fl.Code.norm{_, _}:
      k(h)
    case Fl.Code.arm{_, _, _, _, _, _}:
      k(h)
    case Fl.Code.more{_, _, _}:
      k(h)
    case Fl.Code.num{_, _, _, _}:
      k(h)
    case Fl.Code.test{_, _, _, _, _}:
      k(h)
    case Fl.Code.len{_, _, _}:
      k(h)
    case Fl.Code.at{_, _, _, _, _}:
      k(h)
    case Fl.Code.put{_, _, _, _, _, _}:
      k(h)
    case Fl.Code.ret{_}:
      k(h)
    case Fl.Code.eval{_}:
      k(h)
    case Fl.Code.app{_, _, _}:
      k(h)
    case Fl.Code.apply{_, _, _}:
      k(h)
    case Fl.Code.jump{_, _}:
      k(h)
    case Fl.Code.min{_, _}:
      k(h)

def or.first(c: Fl.Code, d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, -p: Fs.Prog, -E: D.Env, h: In(Fa.Code.or(c, d, f), p, E), k: @h: In(f(c, d), p, E) -> In(c, p, E)) -> In(c, p, E):
  match c d:
    case Fl.Code.stuck{} _:
      {==}
    case Fl.Code.op{_, _} _:
      k(h)
    case Fl.Code.push{_, _, _} _:
      k(h)
    case Fl.Code.open{_, _} _:
      k(h)
    case Fl.Code.split{_, _, _} _:
      k(h)
    case Fl.Code.unpair{_, _} _:
      k(h)
    case Fl.Code.pair{_, _, _} _:
      k(h)
    case Fl.Code.data{_, _} _:
      k(h)
    case Fl.Code.rfl{_, _} _:
      k(h)
    case Fl.Code.mat{_, _, _, _} _:
      k(h)
    case Fl.Code.norm{_, _} _:
      k(h)
    case Fl.Code.arm{_, _, _, _, _, _} _:
      k(h)
    case Fl.Code.more{_, _, _} _:
      k(h)
    case Fl.Code.num{_, _, _, _} _:
      k(h)
    case Fl.Code.test{_, _, _, _, _} _:
      k(h)
    case Fl.Code.len{_, _, _} _:
      k(h)
    case Fl.Code.at{_, _, _, _, _} _:
      k(h)
    case Fl.Code.put{_, _, _, _, _, _} _:
      k(h)
    case Fl.Code.ret{_} _:
      k(h)
    case Fl.Code.eval{_} _:
      k(h)
    case Fl.Code.app{_, _, _} _:
      k(h)
    case Fl.Code.apply{_, _, _} _:
      k(h)
    case Fl.Code.jump{_, _} _:
      k(h)
    case Fl.Code.min{_, _} _:
      k(h)

def or.second(c: Fl.Code, d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, -p: Fs.Prog, -E: D.Env, h: In(Fa.Code.or(c, d, f), p, E), k: @h: In(f(c, d), p, E) -> In(d, p, E)) -> In(d, p, E):
  match c d:
    case Fl.Code.stuck{} Fl.Code.stuck{}:
      {==}
    case Fl.Code.stuck{} Fl.Code.op{_, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.push{_, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.open{_, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.split{_, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.unpair{_, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.pair{_, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.data{_, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.rfl{_, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.mat{_, _, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.norm{_, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.arm{_, _, _, _, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.more{_, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.num{_, _, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.test{_, _, _, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.len{_, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.at{_, _, _, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.put{_, _, _, _, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.ret{_}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.eval{_}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.app{_, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.apply{_, _, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.jump{_, _}:
      k(h)
    case Fl.Code.stuck{} Fl.Code.min{_, _}:
      k(h)
    case Fl.Code.op{_, _} _:
      k(h)
    case Fl.Code.push{_, _, _} _:
      k(h)
    case Fl.Code.open{_, _} _:
      k(h)
    case Fl.Code.split{_, _, _} _:
      k(h)
    case Fl.Code.unpair{_, _} _:
      k(h)
    case Fl.Code.pair{_, _, _} _:
      k(h)
    case Fl.Code.data{_, _} _:
      k(h)
    case Fl.Code.rfl{_, _} _:
      k(h)
    case Fl.Code.mat{_, _, _, _} _:
      k(h)
    case Fl.Code.norm{_, _} _:
      k(h)
    case Fl.Code.arm{_, _, _, _, _, _} _:
      k(h)
    case Fl.Code.more{_, _, _} _:
      k(h)
    case Fl.Code.num{_, _, _, _} _:
      k(h)
    case Fl.Code.test{_, _, _, _, _} _:
      k(h)
    case Fl.Code.len{_, _, _} _:
      k(h)
    case Fl.Code.at{_, _, _, _, _} _:
      k(h)
    case Fl.Code.put{_, _, _, _, _, _} _:
      k(h)
    case Fl.Code.ret{_} _:
      k(h)
    case Fl.Code.eval{_} _:
      k(h)
    case Fl.Code.app{_, _, _} _:
      k(h)
    case Fl.Code.apply{_, _, _} _:
      k(h)
    case Fl.Code.jump{_, _} _:
      k(h)
    case Fl.Code.min{_, _} _:
      k(h)

# One code after the instruction
# ------------------------------

def tup.part(+q0: Bk.Quan, +a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, x: Part(Cd.Code.tup{q0, a, b, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      (F.tup.fit(q0, a, b, d, D.Env.defs(E), ls, n, g, k), (o, with.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}, p, E, w, r => Tk.and.r(H.Op.in(Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), S.Env.names(E), S.Prog.parts(p)), r))))

def con.part(+a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, x: Part(Cd.Code.con{a, b, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      (F.con.fit(a, b, d, D.Env.defs(E), ls, n, g, k), (o, with.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, u), c => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}, p, E, w, r => Tk.and.r(H.Op.in(Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, u), S.Env.names(E), S.Prog.parts(p)), r))))

def cut.part(+as: List<&2, Cd.Atom>, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, x: Part(Cd.Code.cut{as, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, Ps.Atoms.lvs(ls, as), n, u, g):
  match x:
    case Tuple{k, r}:
      (F.cut.fit(as, d, D.Env.defs(E), ls, g, k), r)

# The value a is taken apart, or tested
# -------------------------------------

def split.in(b: Bool, +q0: Bool, +a: Fl.Atom, +c: Fl.Code, +p: Fs.Prog, +E: D.Env, w: In(Fa.Split.code.if(b, q0, a, c), p, E)) -> In(c, p, E):
  match b:
    case True{}:
      Tk.and.r(H.Atom.in(a, S.Env.names(E), S.Prog.parts(p)), H.Code.in(c, S.Env.names(E), S.Prog.parts(p)), w)
    case False{}:
      Tk.and.r(H.Atom.in(a, S.Env.names(E), S.Prog.parts(p)), H.Code.in(c, S.Env.names(E), S.Prog.parts(p)), w)

def split.part(+q0: Bool, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ap.Loc(C.Atom.at(ls, a)), x: Part(Cd.Code.split{q0, a, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      {\{Fl.Atom.loc: +j => e2 => lo2 => o2 => w2 => (F.split.fit(q0, a, d, D.Env.defs(E), ls, n, j, g, e2, k), (o2, with.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), c => Fa.Split.code(q0, Fl.Atom.loc{j}, n, c), p, E, w2, r => split.in(Fa.Code.needs_pair(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), n, 8n), q0, Fl.Atom.loc{j}, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), p, E, r)))); \{Fl.Atom.imm: _ => e2 => lo2 => o2 => w2 => Empty.absurd(Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u, g), lo2); \{}}} : @at2: Fl.Atom -> @e2: {C.Atom.at(ls, a) == at2 : Fl.Atom} -> @lo2: Ap.Loc(at2) -> @o2: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(at2, z => Ps.Code.sites(d, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n)), h, u), E) -> @w2: In(C.Apart.code(at2, z => Fa.Code.with(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), c2 => Fa.Split.code(q0, at2, n, c2))), p, E) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u, g)}(C.Atom.at(ls, a), {==}, lo, o, w)

def unpair.part(+a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ap.Loc(C.Atom.at(ls, a)), x: Part(Cd.Code.unpair{a, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      {\{Fl.Atom.loc: +j => e2 => lo2 => o2 => w2 => (F.unpair.fit(a, d, D.Env.defs(E), ls, n, j, g, e2, k), (o2, with.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u), c => Fl.Code.unpair{Fl.Atom.loc{j}, c}, p, E, w2, r => Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u), S.Env.names(E), S.Prog.parts(p)), r)))); \{Fl.Atom.imm: _ => e2 => lo2 => o2 => w2 => Empty.absurd(Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, g), lo2); \{}}} : @at2: Fl.Atom -> @e2: {C.Atom.at(ls, a) == at2 : Fl.Atom} -> @lo2: Ap.Loc(at2) -> @o2: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(at2, z => Ps.Code.sites(d, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n)), h, u), E) -> @w2: In(C.Apart.code(at2, z => Fa.Code.with(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u), c2 => Fl.Code.unpair{at2, c2})), p, E) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, g)}(C.Atom.at(ls, a), {==}, lo, o, w)

def data.part(+a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +lo: Te.Passes(C.Atom.at(ls, a), v => Fl.Val.is_data(v)), x: Part(Cd.Code.data{a, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, ls, n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      {\{Fl.Atom.loc: +j => e2 => +lo2 => o2 => w2 => (F.data.loc(a, d, D.Env.defs(E), ls, j, g, e2, k), (o2, with.in(C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), c => Fl.Code.data{Fl.Atom.loc{j}, c}, p, E, w2, r => Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), r)))); \{Fl.Atom.imm: +v2 => e2 => +lo2 => o2 => w2 => (F.data.imm(a, d, D.Env.defs(E), ls, v2, g, e2, lo2, k), ((%lo2 : Pr.Has(Ps.Sites.specs(Ps.Sites.if(_, z2 => Ps.Code.sites(d, ls, n), z2 => Nil{}), h, u), E); o2), (%lo2 : In(C.Code.if(_, z2 => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), z2 => Fl.Code.stuck{}), p, E); w2))); \{}}} : @at2: Fl.Atom -> @e2: {C.Atom.at(ls, a) == at2 : Fl.Atom} -> @+lo2: Te.Passes(at2, v3 => Fl.Val.is_data(v3)) -> @o2: Pr.Has(Ps.Sites.specs(Ps.Test.sites(at2, v3 => Fl.Val.is_data(v3), z => Ps.Code.sites(d, ls, n)), h, u), E) -> @w2: In(C.Test.code(at2, v3 => Fl.Val.is_data(v3), z => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), c2 => Fl.Code.data{at2, c2}), p, E) -> Part(d, p, E, h, ns, ls, n, u, g)}(C.Atom.at(ls, a), {==}, lo, o, w)

def rfl.part(+a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +lo: Te.Passes(C.Atom.at(ls, a), v => Fa.Val.is_rfl(v)), x: Part(Cd.Code.rfl{a, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, ls, n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      {\{Fl.Atom.loc: +j => e2 => +lo2 => o2 => w2 => (F.rfl.loc(a, d, D.Env.defs(E), ls, j, g, e2, k), (o2, with.in(C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), c => Fl.Code.rfl{Fl.Atom.loc{j}, c}, p, E, w2, r => Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), r)))); \{Fl.Atom.imm: +v3 => e2 => +lo2 => o2 => w2 => (F.rfl.imm(a, d, D.Env.defs(E), ls, v3, g, e2, lo2, k), ((%Equal.trans(Bool, Ps.Val.is_rfl(v3), Fa.Val.is_rfl(v3), True{}, {\{Fl.Val.lab: _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.tup: _ => _ => _ => {==}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.nat: _ => {==}; \{Fl.Val.u32: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @v2: Fl.Val -> {Ps.Val.is_rfl(v2) == Fa.Val.is_rfl(v2) : Bool}}(v3), lo2) : Pr.Has(Ps.Sites.specs(Ps.Sites.if(_, z2 => Ps.Code.sites(d, ls, n), z2 => Nil{}), h, u), E); o2), (%lo2 : In(C.Code.if(_, z2 => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), z2 => Fl.Code.stuck{}), p, E); w2))); \{}}} : @at2: Fl.Atom -> @e2: {C.Atom.at(ls, a) == at2 : Fl.Atom} -> @+lo2: Te.Passes(at2, v4 => Fa.Val.is_rfl(v4)) -> @o2: Pr.Has(Ps.Sites.specs(Ps.Test.sites(at2, v4 => Ps.Val.is_rfl(v4), z => Ps.Code.sites(d, ls, n)), h, u), E) -> @w2: In(C.Test.code(at2, v4 => Fa.Val.is_rfl(v4), z => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), c2 => Fl.Code.rfl{at2, c2}), p, E) -> Part(d, p, E, h, ns, ls, n, u, g)}(C.Atom.at(ls, a), {==}, lo, o, w)

def open.at(l: Ps.Lv, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Opens(l), k: F.Fit(d, D.Env.defs(E), Ps.Lvs.append(ls, F.Open.levels(l, n)), g), o: Pr.Has(Ps.Sites.specs(Ps.Open.sites(l, n, es => m => Ps.Code.sites(d, Ps.Lvs.append(ls, es), m)), h, u), E),
  w: In(C.Open.code(l, n, es => m => C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, es), m, u)), p, E)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, F.Open.levels(l, n)), Ff.Open.count(l, n), u, g):
  match l:
    case Ps.Lv.con{_, _, _}:
      (k, (o, w))
    case Ps.Lv.list{Fl.Atom.loc{+j}, +r}:
      (k, (o, with.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, F.Open.levels(l, n)), 2n+n, u), c => Fl.Code.open{Fl.Atom.loc{j}, c}, p, E, w, r2 => Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, F.Open.levels(l, n)), 2n+n, u), S.Env.names(E), S.Prog.parts(p)), r2))))
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      Empty.absurd(Part(d, p, E, h, ns, Ps.Lvs.append(ls, F.Open.levels(l, n)), Ff.Open.count(l, n), u, g), lo)
    case Ps.Lv.term{_}:
      Empty.absurd(Part(d, p, E, h, ns, Ps.Lvs.append(ls, F.Open.levels(l, n)), Ff.Open.count(l, n), u, g), lo)

def open.part(+a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Opens(Ps.Atom.lv(ls, a)), x: Part(Cd.Code.open{a, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, F.Open.levels(Ps.Atom.lv(ls, a), n)), Ff.Open.count(Ps.Atom.lv(ls, a), n), u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      open.at(Ps.Atom.lv(ls, a), d, p, E, h, ns, ls, n, u, g, lo, F.open.fit(a, d, D.Env.defs(E), ls, n, g, k), o, w)

# Two ways
# --------
#
# first: the code of the way that is taken when the test holds; second: the other one.

def fst(-A: Data, -B: Data, x: K.P2(A, B)) -> A:
  match x:
    case Tuple{a, _}:
      a

def snd(-A: Data, -B: Data, x: K.P2(A, B)) -> B:
  match x:
    case Tuple{_, b}:
      b

def mat.first(+a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +lo: Wy.Way(C.Atom.at(ls, a), k, True{}), x: Part(Cd.Code.mat{a, k, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(h1, p, E, h, ns, ls, n, u, g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      {\{Fl.Atom.loc: +j => e2 => +lo2 => o2 => w2 => (fst(F.Fit(h1, D.Env.defs(E), ls, g), F.Fit(m1, D.Env.defs(E), ls, g), F.mat.loc(a, k, h1, m1, D.Env.defs(E), ls, j, g, e2, f)), (fst(Pl.Owns(Ps.Code.sites(h1, ls, n), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, n), h, Nat.add(C.Sites.count(h1, ls, n), u), E), Pl.owns.app(Ps.Code.sites(h1, ls, n), Ps.Code.sites(m1, ls, n), h, u, E, o2)), or.first(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), c => d => Fl.Code.mat{Fl.Atom.loc{j}, k, c, d}, p, E, w2, r => Tk.and.l(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), S.Env.names(E), S.Prog.parts(p)), Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), S.Env.names(E), S.Prog.parts(p))), r))))); \{Fl.Atom.imm: \{Fl.Val.lab: +q => e2 => +lo2 => o2 => w2 => ((%lo2 : K.Data.if(_, F.Fit(h1, D.Env.defs(E), ls, g), F.Fit(m1, D.Env.defs(E), ls, g)); F.mat.lab(a, k, h1, m1, D.Env.defs(E), ls, q, g, e2, f)), ((%lo2 : Pr.Has(Ps.Sites.specs(Ps.Sites.if(_, z2 => Ps.Code.sites(h1, ls, n), z2 => Ps.Code.sites(m1, ls, n)), h, u), E); o2), (%lo2 : In(C.Code.if(_, z2 => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z2 => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, u)), p, E); w2))); \{Fl.Val.rfl: e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.opq: e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.tup: _ => _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.ctor: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.nat: _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.u32: _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.word: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.odd: _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.fun: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.exp: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.nil: e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.con: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo2); \{}}}}}}}}}}}}}}; \{}}} : @at2: Fl.Atom -> @e2: {C.Atom.at(ls, a) == at2 : Fl.Atom} -> @+lo2: Wy.Way(at2, k, True{}) -> @o2: Pr.Has(Ps.Sites.specs(Ps.Mat.sites(at2, k, z => Ps.Code.sites(h1, ls, n), z => Ps.Code.sites(m1, ls, n)), h, u), E) -> @w2: In(C.Mat.code(at2, k, z => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(at2, C.Sites.count(h1, ls, n), u))), p, E) -> Part(h1, p, E, h, ns, ls, n, u, g)}(C.Atom.at(ls, a), {==}, lo, o, w)

def mat.second(+a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +lo: Wy.Way(C.Atom.at(ls, a), k, False{}), x: Part(Cd.Code.mat{a, k, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(m1, p, E, h, ns, ls, n, C.Mat.next(C.Atom.at(ls, a), C.Sites.count(h1, ls, n), u), g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      {\{Fl.Atom.loc: +j => e2 => +lo2 => o2 => w2 => (snd(F.Fit(h1, D.Env.defs(E), ls, g), F.Fit(m1, D.Env.defs(E), ls, g), F.mat.loc(a, k, h1, m1, D.Env.defs(E), ls, j, g, e2, f)), (snd(Pl.Owns(Ps.Code.sites(h1, ls, n), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, n), h, Nat.add(C.Sites.count(h1, ls, n), u), E), Pl.owns.app(Ps.Code.sites(h1, ls, n), Ps.Code.sites(m1, ls, n), h, u, E, o2)), or.second(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), c => d => Fl.Code.mat{Fl.Atom.loc{j}, k, c, d}, p, E, w2, r => Tk.and.r(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), S.Env.names(E), S.Prog.parts(p)), Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), S.Env.names(E), S.Prog.parts(p))), r))))); \{Fl.Atom.imm: \{Fl.Val.lab: +q => e2 => +lo2 => o2 => w2 => ((%lo2 : K.Data.if(_, F.Fit(h1, D.Env.defs(E), ls, g), F.Fit(m1, D.Env.defs(E), ls, g)); F.mat.lab(a, k, h1, m1, D.Env.defs(E), ls, q, g, e2, f)), ((%lo2 : Pr.Has(Ps.Sites.specs(Ps.Sites.if(_, z2 => Ps.Code.sites(h1, ls, n), z2 => Ps.Code.sites(m1, ls, n)), h, u), E); o2), (%lo2 : In(C.Code.if(_, z2 => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z2 => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, u)), p, E); w2))); \{Fl.Val.rfl: e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.opq: e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.tup: _ => _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.ctor: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.nat: _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.u32: _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.word: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.odd: _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.fun: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.exp: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.nil: e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{Fl.Val.con: _ => _ => e2 => +lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo2); \{}}}}}}}}}}}}}}; \{}}} : @at2: Fl.Atom -> @e2: {C.Atom.at(ls, a) == at2 : Fl.Atom} -> @+lo2: Wy.Way(at2, k, False{}) -> @o2: Pr.Has(Ps.Sites.specs(Ps.Mat.sites(at2, k, z => Ps.Code.sites(h1, ls, n), z => Ps.Code.sites(m1, ls, n)), h, u), E) -> @w2: In(C.Mat.code(at2, k, z => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(at2, C.Sites.count(h1, ls, n), u))), p, E) -> Part(m1, p, E, h, ns, ls, n, C.Mat.next(at2, C.Sites.count(h1, ls, n), u), g)}(C.Atom.at(ls, a), {==}, lo, o, w)

def more.first.at(l: Ps.Lv, +h1: Cd.Code, +m1: Cd.Code, +hs: List<&2, Ps.Lv>, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Way(l, True{}), f: F.More.of(l, F.Fit(h1, D.Env.defs(E), hs, g), F.Fit(m1, D.Env.defs(E), ls, g)), o: Pr.Has(Ps.Sites.specs(Ps.More.sites(l, z => Ps.Code.sites(h1, hs, n), z => Ps.Code.sites(m1, ls, n)), h, u), E),
  w: In(C.More.code(l, z => C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u))), p, E)) -> Part(h1, p, E, h, ns, hs, n, u, g):
  match l:
    case Ps.Lv.con{_, _, _}:
      (f, (o, w))
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      Empty.absurd(Part(h1, p, E, h, ns, hs, n, u, g), lo)
    case Ps.Lv.list{Fl.Atom.loc{+j}, +r0}:
      (fst(F.Fit(h1, D.Env.defs(E), hs, g), F.Fit(m1, D.Env.defs(E), ls, g), f), (fst(Pl.Owns(Ps.Code.sites(h1, hs, n), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, n), h, Nat.add(C.Sites.count(h1, hs, n), u), E), Pl.owns.app(Ps.Code.sites(h1, hs, n), Ps.Code.sites(m1, ls, n), h, u, E, o)),
        or.first(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u)), c => d => Fl.Code.more{Fl.Atom.loc{j}, c, d}, p, E, w, r => Tk.and.l(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u)), S.Env.names(E), S.Prog.parts(p)), Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u)), S.Env.names(E), S.Prog.parts(p))), r)))))
    case Ps.Lv.term{_}:
      Empty.absurd(Part(h1, p, E, h, ns, hs, n, u, g), lo)

def more.first(+a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Way(Ps.Atom.lv(ls, a), True{}), x: Part(Cd.Code.more{a, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(h1, p, E, h, ns, Ps.Atom.fill(ls, a), n, u, g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      more.first.at(Ps.Atom.lv(ls, a), h1, m1, Ps.Atom.fill(ls, a), p, E, h, ns, ls, n, u, g, lo, F.test.fit(a, h1, m1, D.Env.defs(E), ls, g, f), o, w)

def more.second.at(l: Ps.Lv, +h1: Cd.Code, +m1: Cd.Code, +hs: List<&2, Ps.Lv>, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Way(l, False{}), f: F.More.of(l, F.Fit(h1, D.Env.defs(E), hs, g), F.Fit(m1, D.Env.defs(E), ls, g)), o: Pr.Has(Ps.Sites.specs(Ps.More.sites(l, z => Ps.Code.sites(h1, hs, n), z => Ps.Code.sites(m1, ls, n)), h, u), E),
  w: In(C.More.code(l, z => C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u))), p, E)) -> Part(m1, p, E, h, ns, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u), g):
  match l:
    case Ps.Lv.con{_, _, _}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u), g), lo)
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      (f, (o, w))
    case Ps.Lv.list{Fl.Atom.loc{+j}, +r0}:
      (snd(F.Fit(h1, D.Env.defs(E), hs, g), F.Fit(m1, D.Env.defs(E), ls, g), f), (snd(Pl.Owns(Ps.Code.sites(h1, hs, n), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, n), h, Nat.add(C.Sites.count(h1, hs, n), u), E), Pl.owns.app(Ps.Code.sites(h1, hs, n), Ps.Code.sites(m1, ls, n), h, u, E, o)),
        or.second(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u)), c => d => Fl.Code.more{Fl.Atom.loc{j}, c, d}, p, E, w, r => Tk.and.r(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u)), S.Env.names(E), S.Prog.parts(p)), Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u)), S.Env.names(E), S.Prog.parts(p))), r)))))
    case Ps.Lv.term{_}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u), g), lo)

def more.second(+a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Way(Ps.Atom.lv(ls, a), False{}), x: Part(Cd.Code.more{a, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(m1, p, E, h, ns, ls, n, C.More.next(Ps.Atom.lv(ls, a), C.Sites.count(h1, Ps.Atom.fill(ls, a), n), u), g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      more.second.at(Ps.Atom.lv(ls, a), h1, m1, Ps.Atom.fill(ls, a), p, E, h, ns, ls, n, u, g, lo, F.test.fit(a, h1, m1, D.Env.defs(E), ls, g, f), o, w)

def arm.in(+c: Fl.Code, +d: Fl.Code, +j: Nat, +n: Nat, +k: List<&2, Word(8n)>, +r0: Nat, +p: Fs.Prog, +E: D.Env, h: In(Fl.Code.norm{Fl.Atom.loc{j}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c, Fl.Code.stuck{}, d}}, p, E)) -> R.True(Bool.and(H.Code.in(c, S.Env.names(E), S.Prog.parts(p)), H.Code.in(d, S.Env.names(E), S.Prog.parts(p)))):
  h

def case.first(+a: Cd.Atom, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ap.Loc(C.Atom.at(ls, a)), x: Part(Cd.Code.case{a, k, r0, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(h1, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u, g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      {\{Fl.Atom.loc: +j => e2 => lo2 => o2 => w2 => (fst(F.Fit(h1, D.Env.defs(E), Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), g), F.Fit(m1, D.Env.defs(E), ls, g), F.case.fit(a, k, r0, h1, m1, D.Env.defs(E), ls, 1n+n, j, g, e2, f)), (fst(Pl.Owns(Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, 1n+n), h, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), E), Pl.owns.app(Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), Ps.Code.sites(m1, ls, 1n+n), h, u, E, o2)), or.first(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), c => d => Fl.Code.norm{Fl.Atom.loc{j}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c, Fl.Code.stuck{}, d}}, p, E, w2, r => Tk.and.l(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), S.Env.names(E), S.Prog.parts(p)), arm.in(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), j, n, k, r0, p, E, r))))); \{Fl.Atom.imm: _ => e2 => lo2 => o2 => w2 => Empty.absurd(Part(h1, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u, g), lo2); \{}}} : @at2: Fl.Atom -> @e2: {C.Atom.at(ls, a) == at2 : Fl.Atom} -> @lo2: Ap.Loc(at2) -> @o2: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(at2, z => List.append(&2, Ps.Site, Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), Ps.Code.sites(m1, ls, 1n+n))), h, u), E) -> @w2: In(C.Apart.code(at2, z => Fa.Code.or(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), c2 => d2 => Fl.Code.norm{at2, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c2, Fl.Code.stuck{}, d2}})), p, E) -> Part(h1, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u, g)}(C.Atom.at(ls, a), {==}, lo, o, w)

def case.second(+a: Cd.Atom, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ap.Loc(C.Atom.at(ls, a)), x: Part(Cd.Code.case{a, k, r0, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(m1, p, E, h, ns, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      {\{Fl.Atom.loc: +j => e2 => lo2 => o2 => w2 => (snd(F.Fit(h1, D.Env.defs(E), Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), g), F.Fit(m1, D.Env.defs(E), ls, g), F.case.fit(a, k, r0, h1, m1, D.Env.defs(E), ls, 1n+n, j, g, e2, f)), (snd(Pl.Owns(Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, 1n+n), h, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), E), Pl.owns.app(Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), Ps.Code.sites(m1, ls, 1n+n), h, u, E, o2)), or.second(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), c => d => Fl.Code.norm{Fl.Atom.loc{j}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c, Fl.Code.stuck{}, d}}, p, E, w2, r => Tk.and.r(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), S.Env.names(E), S.Prog.parts(p)), arm.in(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), j, n, k, r0, p, E, r))))); \{Fl.Atom.imm: _ => e2 => lo2 => o2 => w2 => Empty.absurd(Part(m1, p, E, h, ns, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), g), lo2); \{}}} : @at2: Fl.Atom -> @e2: {C.Atom.at(ls, a) == at2 : Fl.Atom} -> @lo2: Ap.Loc(at2) -> @o2: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(at2, z => List.append(&2, Ps.Site, Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), Ps.Code.sites(m1, ls, 1n+n))), h, u), E) -> @w2: In(C.Apart.code(at2, z => Fa.Code.or(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), c2 => d2 => Fl.Code.norm{at2, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c2, Fl.Code.stuck{}, d2}})), p, E) -> Part(m1, p, E, h, ns, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), g)}(C.Atom.at(ls, a), {==}, lo, o, w)

# Sites
# -----

# what the law knows at a site f of the code, whose block is site
def Push(-f: Cd.Code, -as: List<&2, Cd.Atom>, -c2: Cd.Code, -site: Nt.Fn, -v: Nat, -p: Fs.Prog, -E: D.Env, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -ls: List<&2, Ps.Lv>, -n: Nat, -u: Nat, -g: Bool) -> Data:
  R.P4(Sigma<&2, &2, List<&2, K.Sh>, vs => {K.Atoms.held(as, D.Env.defs(E), Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>}>, {Ps.Code.gives(f) == g : Bool},
    Si.Owned(E, site, Fl.Way.frame{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), Ps.Code.gives(c2), Ps.Code.gives(f)), Part(c2, p, E, h, ns, ls, n, 1n+v, Ps.Code.gives(c2)))

def held.of(m: Maybe<&2, List<&2, K.Sh>>, -Q: List<&2, K.Sh> -> Data, h: K.With(m, Q)) -> Sigma<&2, &2, List<&2, K.Sh>, vs => {m == Some{vs} : Maybe<&2, List<&2, K.Sh>>}>:
  match m:
    case Some{+vs}:
      (vs, {==})
    case None{}:
      Empty.absurd(Sigma<&2, &2, List<&2, K.Sh>, vs => {m == Some{vs} : Maybe<&2, List<&2, K.Sh>>}>, h)

def push.of(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +v: Nat, a: Sigma<&2, &2, List<&2, K.Sh>, vs => {K.Atoms.held(as, D.Env.defs(E), Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>}>,
  k: K.P3({Ps.Code.gives(f) == g : Bool}, F.Fit(f, D.Env.defs(E), Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), g), F.Fit(c2, D.Env.defs(E), ls, Ps.Code.gives(c2))), o: Pr.Has(Ps.Sites.specs(Con{Ps.Site{Fl.Way.frame{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), Ps.Code.gives(c2), Ps.Code.gives(f)}, Ps.Code.sites(c2, ls, n)}, h, v), E),
  w: In(Fa.Code.with(C.Code.plain(c2, Fa.Place{h, ns}, ls, n, 1n+v), c => Fl.Code.push{Nt.Home.fn(h, v), C.Held.atoms(Ps.Atoms.lvs(ls, as)), c}), p, E)) -> Push(f, as, c2, Nt.Home.fn(h, v), v, p, E, h, ns, ls, n, u, g):
  match k o:
    case Tuple{e, Tuple{_, k2}} Tuple{o1, o2}:
      (a, (e, (o1, (k2, (o2, with.in(C.Code.plain(c2, Fa.Place{h, ns}, ls, n, 1n+v), c => Fl.Code.push{Nt.Home.fn(h, v), C.Held.atoms(Ps.Atoms.lvs(ls, as)), c}, p, E, w, r =>
        Tk.and.r(H.Atoms.in(C.Held.atoms(Ps.Atoms.lvs(ls, as)), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(c2, Fa.Place{h, ns}, ls, n, 1n+v), S.Env.names(E), S.Prog.parts(p)), Tk.and.r(H.Fn.in(Nt.Home.fn(h, v), S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Atoms.in(C.Held.atoms(Ps.Atoms.lvs(ls, as)), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(c2, Fa.Place{h, ns}, ls, n, 1n+v), S.Env.names(E), S.Prog.parts(p))), r))))))))

def push.part(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +x: Part(Cd.Code.push{f, as, c2}, p, E, h, ns, ls, n, u, g)) -> Push(f, as, c2, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u), p, E, h, ns, ls, n, u, g):
  +w = {part.in(Cd.Code.push{f, as, c2}, p, E, h, ns, ls, n, u, g, x) : In(C.Code.plain(Cd.Code.push{f, as, c2}, Fa.Place{h, ns}, ls, n, u), p, E)}
  push.of(f, as, c2, p, E, h, ns, ls, n, u, g, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u), held.of(K.Atoms.held(as, D.Env.defs(E), Re.Lvs.shs(ls)), vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, D.Env.defs(E), Re.Lvs.shs(ls), Ps.Code.gives(c2)), K.Kd(f, D.Env.defs(E), K.Shs.append(vs, [K.Sh.first(Ps.Code.gives(c2))]), g)), part.kd(Cd.Code.push{f, as, c2}, p, E, h, ns, ls, n, u, g, x)),
    F.push.fit(f, as, c2, D.Env.defs(E), ls, g, part.fit(Cd.Code.push{f, as, c2}, p, E, h, ns, ls, n, u, g, x)), snd(Pl.Owns(Ps.Code.sites(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), h, u, E), Pl.Owns(Con{Ps.Site{Fl.Way.frame{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), Ps.Code.gives(c2), Ps.Code.gives(f)}, Ps.Code.sites(c2, ls, n)}, h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u), E), Pl.owns.app(Ps.Code.sites(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), Con{Ps.Site{Fl.Way.frame{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), Ps.Code.gives(c2), Ps.Code.gives(f)}, Ps.Code.sites(c2, ls, n)}, h, u, E, part.has(Cd.Code.push{f, as, c2}, p, E, h, ns, ls, n, u, g, x))), w)

def clo.site(+q0: Bool, +f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, x: Part(Cd.Code.clo{q0, f, as, c2}, p, E, h, ns, ls, n, u, g)) -> Si.Owned(E, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), Fl.Way.fun{q0}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), False{}, False{}):
  fst(Si.Owned(E, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), Fl.Way.fun{q0}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), False{}, False{}), Unit, snd(Pl.Owns(Ps.Code.sites(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), h, u, E), Pl.Owns([Ps.Site{Fl.Way.fun{q0}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), False{}, False{}}], h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u), E), Pl.owns.app(Ps.Code.sites(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), [Ps.Site{Fl.Way.fun{q0}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), False{}, False{}}], h, u, E, part.has(Cd.Code.clo{q0, f, as, c2}, p, E, h, ns, ls, n, u, g, x))))

def exp.site(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, x: Part(Cd.Code.exp{f, as, c2}, p, E, h, ns, ls, n, u, g)) -> Si.Owned(E, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n))), u)), Fl.Way.exp{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), False{}, False{}):
  fst(Si.Owned(E, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n))), u)), Fl.Way.exp{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), False{}, False{}), Unit, snd(Pl.Owns(Ps.Code.sites(f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n))), h, u, E), Pl.Owns([Ps.Site{Fl.Way.exp{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), False{}, False{}}], h, Nat.add(C.Sites.count(f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n))), u), E), Pl.owns.app(Ps.Code.sites(f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n))), [Ps.Site{Fl.Way.exp{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), False{}, False{}}], h, u, E, part.has(Cd.Code.exp{f, as, c2}, p, E, h, ns, ls, n, u, g, x))))
