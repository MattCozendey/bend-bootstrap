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

def split.at(at: Fl.Atom, +q0: Bool, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == at : Fl.Atom}, lo: Ap.Loc(at), k: F.Fit(Cd.Code.split{q0, a, d}, D.Env.defs(E), ls, g), o: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(at, z => Ps.Code.sites(d, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n)), h, u), E),
  w: In(C.Apart.code(at, z => Fa.Code.with(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), c => Fa.Split.code(q0, at, n, c))), p, E)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u, g):
  match at:
    case Fl.Atom.loc{+j}:
      (F.split.fit(q0, a, d, D.Env.defs(E), ls, n, j, g, e, k), (o, with.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), c => Fa.Split.code(q0, Fl.Atom.loc{j}, n, c), p, E, w, r => split.in(Fa.Code.needs_pair(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), n, 8n), q0, Fl.Atom.loc{j}, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), p, E, r))))
    case Fl.Atom.imm{_}:
      Empty.absurd(Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u, g), lo)

def split.part(+q0: Bool, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ap.Loc(C.Atom.at(ls, a)), x: Part(Cd.Code.split{q0, a, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      split.at(C.Atom.at(ls, a), q0, a, d, p, E, h, ns, ls, n, u, g, {==}, lo, k, o, w)

def unpair.at(at: Fl.Atom, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == at : Fl.Atom}, lo: Ap.Loc(at), k: F.Fit(Cd.Code.unpair{a, d}, D.Env.defs(E), ls, g), o: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(at, z => Ps.Code.sites(d, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n)), h, u), E),
  w: In(C.Apart.code(at, z => Fa.Code.with(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u), c => Fl.Code.unpair{at, c})), p, E)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, g):
  match at:
    case Fl.Atom.loc{+j}:
      (F.unpair.fit(a, d, D.Env.defs(E), ls, n, j, g, e, k), (o, with.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u), c => Fl.Code.unpair{Fl.Atom.loc{j}, c}, p, E, w, r => Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u), S.Env.names(E), S.Prog.parts(p)), r))))
    case Fl.Atom.imm{_}:
      Empty.absurd(Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, g), lo)

def unpair.part(+a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ap.Loc(C.Atom.at(ls, a)), x: Part(Cd.Code.unpair{a, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      unpair.at(C.Atom.at(ls, a), a, d, p, E, h, ns, ls, n, u, g, {==}, lo, k, o, w)

def data.imm(+v: Fl.Val, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == Fl.Atom.imm{v} : Fl.Atom}, +lo: {Fl.Val.is_data(v) == True{} : Bool}, k: F.Fit(Cd.Code.data{a, d}, D.Env.defs(E), ls, g), o: Pr.Has(Ps.Sites.specs(Ps.Sites.if(Fl.Val.is_data(v), z => Ps.Code.sites(d, ls, n), z => Nil{}), h, u), E),
  w: In(C.Code.if(Fl.Val.is_data(v), z => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), z => Fl.Code.stuck{}), p, E)) -> Part(d, p, E, h, ns, ls, n, u, g):
  (F.data.imm(a, d, D.Env.defs(E), ls, v, g, e, lo, k), ((%lo : Pr.Has(Ps.Sites.specs(Ps.Sites.if(_, z => Ps.Code.sites(d, ls, n), z => Nil{}), h, u), E); o), (%lo : In(C.Code.if(_, z => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), z => Fl.Code.stuck{}), p, E); w)))

def data.at(at: Fl.Atom, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == at : Fl.Atom}, lo: Te.Passes(at, v => Fl.Val.is_data(v)), k: F.Fit(Cd.Code.data{a, d}, D.Env.defs(E), ls, g), o: Pr.Has(Ps.Sites.specs(Ps.Test.sites(at, v => Fl.Val.is_data(v), z => Ps.Code.sites(d, ls, n)), h, u), E),
  w: In(C.Test.code(at, v => Fl.Val.is_data(v), z => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), c => Fl.Code.data{at, c}), p, E)) -> Part(d, p, E, h, ns, ls, n, u, g):
  match at:
    case Fl.Atom.loc{+j}:
      (F.data.loc(a, d, D.Env.defs(E), ls, j, g, e, k), (o, with.in(C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), c => Fl.Code.data{Fl.Atom.loc{j}, c}, p, E, w, r => Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), r))))
    case Fl.Atom.imm{+v}:
      data.imm(v, a, d, p, E, h, ns, ls, n, u, g, e, lo, k, o, w)

def data.part(+a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Te.Passes(C.Atom.at(ls, a), v => Fl.Val.is_data(v)), x: Part(Cd.Code.data{a, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, ls, n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      data.at(C.Atom.at(ls, a), a, d, p, E, h, ns, ls, n, u, g, {==}, lo, k, o, w)

def rfl.same(v: Fl.Val) -> {Ps.Val.is_rfl(v) == Fa.Val.is_rfl(v) : Bool}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def rfl.imm(+v: Fl.Val, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == Fl.Atom.imm{v} : Fl.Atom}, +lo: {Fa.Val.is_rfl(v) == True{} : Bool}, k: F.Fit(Cd.Code.rfl{a, d}, D.Env.defs(E), ls, g), o: Pr.Has(Ps.Sites.specs(Ps.Sites.if(Ps.Val.is_rfl(v), z => Ps.Code.sites(d, ls, n), z => Nil{}), h, u), E),
  w: In(C.Code.if(Fa.Val.is_rfl(v), z => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), z => Fl.Code.stuck{}), p, E)) -> Part(d, p, E, h, ns, ls, n, u, g):
  (F.rfl.imm(a, d, D.Env.defs(E), ls, v, g, e, lo, k), ((%Equal.trans(Bool, Ps.Val.is_rfl(v), Fa.Val.is_rfl(v), True{}, rfl.same(v), lo) : Pr.Has(Ps.Sites.specs(Ps.Sites.if(_, z => Ps.Code.sites(d, ls, n), z => Nil{}), h, u), E); o), (%lo : In(C.Code.if(_, z => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), z => Fl.Code.stuck{}), p, E); w)))

def rfl.at(at: Fl.Atom, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == at : Fl.Atom}, lo: Te.Passes(at, v => Fa.Val.is_rfl(v)), k: F.Fit(Cd.Code.rfl{a, d}, D.Env.defs(E), ls, g), o: Pr.Has(Ps.Sites.specs(Ps.Test.sites(at, v => Ps.Val.is_rfl(v), z => Ps.Code.sites(d, ls, n)), h, u), E),
  w: In(C.Test.code(at, v => Fa.Val.is_rfl(v), z => C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), c => Fl.Code.rfl{at, c}), p, E)) -> Part(d, p, E, h, ns, ls, n, u, g):
  match at:
    case Fl.Atom.loc{+j}:
      (F.rfl.loc(a, d, D.Env.defs(E), ls, j, g, e, k), (o, with.in(C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), c => Fl.Code.rfl{Fl.Atom.loc{j}, c}, p, E, w, r => Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), r))))
    case Fl.Atom.imm{+v}:
      rfl.imm(v, a, d, p, E, h, ns, ls, n, u, g, e, lo, k, o, w)

def rfl.part(+a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Te.Passes(C.Atom.at(ls, a), v => Fa.Val.is_rfl(v)), x: Part(Cd.Code.rfl{a, d}, p, E, h, ns, ls, n, u, g)) -> Part(d, p, E, h, ns, ls, n, u, g):
  match x:
    case Tuple{k, Tuple{o, w}}:
      rfl.at(C.Atom.at(ls, a), a, d, p, E, h, ns, ls, n, u, g, {==}, lo, k, o, w)

def open.at(l: Ps.Lv, +d: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Opens(l), k: F.Fit(d, D.Env.defs(E), Ps.Lvs.append(ls, F.Open.levels(l, n)), g), o: Pr.Has(Ps.Sites.specs(Ps.Open.sites(l, n, es => m => Ps.Code.sites(d, Ps.Lvs.append(ls, es), m)), h, u), E),
  w: In(C.Open.code(l, n, es => m => C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, es), m, u)), p, E)) -> Part(d, p, E, h, ns, Ps.Lvs.append(ls, F.Open.levels(l, n)), Ff.Open.count(l, n), u, g):
  match l:
    case Ps.Lv.con{_, _, _}:
      (k, (o, w))
    case Ps.Lv.list{Fl.Atom.loc{+j}, +r}:
      (k, (o, with.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, F.Open.levels(Ps.Lv.list{Fl.Atom.loc{j}, r}, n)), 2n+n, u), c => Fl.Code.open{Fl.Atom.loc{j}, c}, p, E, w, r2 => Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, F.Open.levels(Ps.Lv.list{Fl.Atom.loc{j}, r}, n)), 2n+n, u), S.Env.names(E), S.Prog.parts(p)), r2))))
    case Ps.Lv.list{Fl.Atom.imm{+v}, +r}:
      Empty.absurd(Part(d, p, E, h, ns, Ps.Lvs.append(ls, F.Open.levels(Ps.Lv.list{Fl.Atom.imm{v}, r}, n)), Ff.Open.count(Ps.Lv.list{Fl.Atom.imm{v}, r}, n), u, g), lo)
    case Ps.Lv.term{+b}:
      Empty.absurd(Part(d, p, E, h, ns, Ps.Lvs.append(ls, F.Open.levels(Ps.Lv.term{b}, n)), Ff.Open.count(Ps.Lv.term{b}, n), u, g), lo)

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

def mat.first.lab(+q: List<&2, Word(8n)>, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == Fl.Atom.imm{Fl.Val.lab{q}} : Fl.Atom}, +lo: {Sd.Name.is_eq(q, k) == True{} : Bool}, f: F.Fit(Cd.Code.mat{a, k, h1, m1}, D.Env.defs(E), ls, g),
  o: Pr.Has(Ps.Sites.specs(Ps.Sites.if(Sd.Name.is_eq(q, k), z => Ps.Code.sites(h1, ls, n), z => Ps.Code.sites(m1, ls, n)), h, u), E), w: In(C.Code.if(Sd.Name.is_eq(q, k), z => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, u)), p, E)) -> Part(h1, p, E, h, ns, ls, n, u, g):
  ((%lo : K.Data.if(_, F.Fit(h1, D.Env.defs(E), ls, g), F.Fit(m1, D.Env.defs(E), ls, g)); F.mat.lab(a, k, h1, m1, D.Env.defs(E), ls, q, g, e, f)), ((%lo : Pr.Has(Ps.Sites.specs(Ps.Sites.if(_, z => Ps.Code.sites(h1, ls, n), z => Ps.Code.sites(m1, ls, n)), h, u), E); o), (%lo : In(C.Code.if(_, z => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, u)), p, E); w)))

def mat.first.at(at: Fl.Atom, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == at : Fl.Atom}, lo: Wy.Way(at, k, True{}), f: F.Fit(Cd.Code.mat{a, k, h1, m1}, D.Env.defs(E), ls, g), o: Pr.Has(Ps.Sites.specs(Ps.Mat.sites(at, k, z => Ps.Code.sites(h1, ls, n), z => Ps.Code.sites(m1, ls, n)), h, u), E), w: In(C.Mat.code(at, k, z => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(at, C.Sites.count(h1, ls, n), u))), p, E)) -> Part(h1, p, E, h, ns, ls, n, u, g):
  match at:
    case Fl.Atom.loc{+j}:
      (fst(F.Fit(h1, D.Env.defs(E), ls, g), F.Fit(m1, D.Env.defs(E), ls, g), F.mat.loc(a, k, h1, m1, D.Env.defs(E), ls, j, g, e, f)), (fst(Pl.Owns(Ps.Code.sites(h1, ls, n), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, n), h, Nat.add(C.Sites.count(h1, ls, n), u), E), Pl.owns.app(Ps.Code.sites(h1, ls, n), Ps.Code.sites(m1, ls, n), h, u, E, o)),
        or.first(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), c => d => Fl.Code.mat{Fl.Atom.loc{j}, k, c, d}, p, E, w, r => Tk.and.l(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), S.Env.names(E), S.Prog.parts(p)), Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), S.Env.names(E), S.Prog.parts(p))), r)))))
    case Fl.Atom.imm{Fl.Val.lab{+q}}:
      mat.first.lab(q, a, k, h1, m1, p, E, h, ns, ls, n, u, g, e, lo, f, o, w)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.opq{}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.nil{}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      Empty.absurd(Part(h1, p, E, h, ns, ls, n, u, g), lo)

def mat.first(+a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Wy.Way(C.Atom.at(ls, a), k, True{}), x: Part(Cd.Code.mat{a, k, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(h1, p, E, h, ns, ls, n, u, g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      mat.first.at(C.Atom.at(ls, a), a, k, h1, m1, p, E, h, ns, ls, n, u, g, {==}, lo, f, o, w)

def mat.second.lab(+q: List<&2, Word(8n)>, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == Fl.Atom.imm{Fl.Val.lab{q}} : Fl.Atom}, +lo: {Sd.Name.is_eq(q, k) == False{} : Bool}, f: F.Fit(Cd.Code.mat{a, k, h1, m1}, D.Env.defs(E), ls, g),
  o: Pr.Has(Ps.Sites.specs(Ps.Sites.if(Sd.Name.is_eq(q, k), z => Ps.Code.sites(h1, ls, n), z => Ps.Code.sites(m1, ls, n)), h, u), E), w: In(C.Code.if(Sd.Name.is_eq(q, k), z => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, u)), p, E)) -> Part(m1, p, E, h, ns, ls, n, u, g):
  ((%lo : K.Data.if(_, F.Fit(h1, D.Env.defs(E), ls, g), F.Fit(m1, D.Env.defs(E), ls, g)); F.mat.lab(a, k, h1, m1, D.Env.defs(E), ls, q, g, e, f)), ((%lo : Pr.Has(Ps.Sites.specs(Ps.Sites.if(_, z => Ps.Code.sites(h1, ls, n), z => Ps.Code.sites(m1, ls, n)), h, u), E); o), (%lo : In(C.Code.if(_, z => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, u)), p, E); w)))

def mat.second.at(at: Fl.Atom, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == at : Fl.Atom}, lo: Wy.Way(at, k, False{}), f: F.Fit(Cd.Code.mat{a, k, h1, m1}, D.Env.defs(E), ls, g), o: Pr.Has(Ps.Sites.specs(Ps.Mat.sites(at, k, z => Ps.Code.sites(h1, ls, n), z => Ps.Code.sites(m1, ls, n)), h, u), E), w: In(C.Mat.code(at, k, z => C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(at, C.Sites.count(h1, ls, n), u))), p, E)) -> Part(m1, p, E, h, ns, ls, n, C.Mat.next(at, C.Sites.count(h1, ls, n), u), g):
  match at:
    case Fl.Atom.loc{+j}:
      (snd(F.Fit(h1, D.Env.defs(E), ls, g), F.Fit(m1, D.Env.defs(E), ls, g), F.mat.loc(a, k, h1, m1, D.Env.defs(E), ls, j, g, e, f)), (snd(Pl.Owns(Ps.Code.sites(h1, ls, n), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, n), h, Nat.add(C.Sites.count(h1, ls, n), u), E), Pl.owns.app(Ps.Code.sites(h1, ls, n), Ps.Code.sites(m1, ls, n), h, u, E, o)),
        or.second(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), c => d => Fl.Code.mat{Fl.Atom.loc{j}, k, c, d}, p, E, w, r => Tk.and.r(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), S.Env.names(E), S.Prog.parts(p)), Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(Fl.Atom.loc{j}, C.Sites.count(h1, ls, n), u)), S.Env.names(E), S.Prog.parts(p))), r)))))
    case Fl.Atom.imm{Fl.Val.lab{+q}}:
      mat.second.lab(q, a, k, h1, m1, p, E, h, ns, ls, n, u, g, e, lo, f, o, w)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.opq{}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.nil{}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, u, g), lo)

def mat.second(+a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Wy.Way(C.Atom.at(ls, a), k, False{}), x: Part(Cd.Code.mat{a, k, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(m1, p, E, h, ns, ls, n, C.Mat.next(C.Atom.at(ls, a), C.Sites.count(h1, ls, n), u), g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      mat.second.at(C.Atom.at(ls, a), a, k, h1, m1, p, E, h, ns, ls, n, u, g, {==}, lo, f, o, w)

def more.first.at(l: Ps.Lv, +h1: Cd.Code, +m1: Cd.Code, +hs: List<&2, Ps.Lv>, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Way(l, True{}), f: F.More.of(l, F.Fit(h1, D.Env.defs(E), hs, g), F.Fit(m1, D.Env.defs(E), ls, g)), o: Pr.Has(Ps.Sites.specs(Ps.More.sites(l, z => Ps.Code.sites(h1, hs, n), z => Ps.Code.sites(m1, ls, n)), h, u), E),
  w: In(C.More.code(l, z => C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u))), p, E)) -> Part(h1, p, E, h, ns, hs, n, u, g):
  match l:
    case Ps.Lv.con{+i0, +la, +lb}:
      (f, (o, w))
    case Ps.Lv.list{Fl.Atom.imm{+v}, +r0}:
      Empty.absurd(Part(h1, p, E, h, ns, hs, n, u, g), lo)
    case Ps.Lv.list{Fl.Atom.loc{+j}, +r0}:
      (fst(F.Fit(h1, D.Env.defs(E), hs, g), F.Fit(m1, D.Env.defs(E), ls, g), f), (fst(Pl.Owns(Ps.Code.sites(h1, hs, n), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, n), h, Nat.add(C.Sites.count(h1, hs, n), u), E), Pl.owns.app(Ps.Code.sites(h1, hs, n), Ps.Code.sites(m1, ls, n), h, u, E, o)),
        or.first(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(Ps.Lv.list{Fl.Atom.loc{j}, r0}, C.Sites.count(h1, hs, n), u)), c => d => Fl.Code.more{Fl.Atom.loc{j}, c, d}, p, E, w, r => Tk.and.l(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(Ps.Lv.list{Fl.Atom.loc{j}, r0}, C.Sites.count(h1, hs, n), u)), S.Env.names(E), S.Prog.parts(p)), Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(Ps.Lv.list{Fl.Atom.loc{j}, r0}, C.Sites.count(h1, hs, n), u)), S.Env.names(E), S.Prog.parts(p))), r)))))
    case Ps.Lv.term{+b0}:
      Empty.absurd(Part(h1, p, E, h, ns, hs, n, u, g), lo)

def more.first(+a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Way(Ps.Atom.lv(ls, a), True{}), x: Part(Cd.Code.more{a, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(h1, p, E, h, ns, Ps.Atom.fill(ls, a), n, u, g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      more.first.at(Ps.Atom.lv(ls, a), h1, m1, Ps.Atom.fill(ls, a), p, E, h, ns, ls, n, u, g, lo, F.test.fit(a, h1, m1, D.Env.defs(E), ls, g, f), o, w)

def more.second.at(l: Ps.Lv, +h1: Cd.Code, +m1: Cd.Code, +hs: List<&2, Ps.Lv>, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Way(l, False{}), f: F.More.of(l, F.Fit(h1, D.Env.defs(E), hs, g), F.Fit(m1, D.Env.defs(E), ls, g)), o: Pr.Has(Ps.Sites.specs(Ps.More.sites(l, z => Ps.Code.sites(h1, hs, n), z => Ps.Code.sites(m1, ls, n)), h, u), E),
  w: In(C.More.code(l, z => C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), z => C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u))), p, E)) -> Part(m1, p, E, h, ns, ls, n, C.More.next(l, C.Sites.count(h1, hs, n), u), g):
  match l:
    case Ps.Lv.con{+i0, +la, +lb}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, C.More.next(Ps.Lv.con{i0, la, lb}, C.Sites.count(h1, hs, n), u), g), lo)
    case Ps.Lv.list{Fl.Atom.imm{+v}, +r0}:
      (f, (o, w))
    case Ps.Lv.list{Fl.Atom.loc{+j}, +r0}:
      (snd(F.Fit(h1, D.Env.defs(E), hs, g), F.Fit(m1, D.Env.defs(E), ls, g), f), (snd(Pl.Owns(Ps.Code.sites(h1, hs, n), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, n), h, Nat.add(C.Sites.count(h1, hs, n), u), E), Pl.owns.app(Ps.Code.sites(h1, hs, n), Ps.Code.sites(m1, ls, n), h, u, E, o)),
        or.second(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(Ps.Lv.list{Fl.Atom.loc{j}, r0}, C.Sites.count(h1, hs, n), u)), c => d => Fl.Code.more{Fl.Atom.loc{j}, c, d}, p, E, w, r => Tk.and.r(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(Ps.Lv.list{Fl.Atom.loc{j}, r0}, C.Sites.count(h1, hs, n), u)), S.Env.names(E), S.Prog.parts(p)), Tk.and.r(H.Atom.in(Fl.Atom.loc{j}, S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, hs, n, u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(Ps.Lv.list{Fl.Atom.loc{j}, r0}, C.Sites.count(h1, hs, n), u)), S.Env.names(E), S.Prog.parts(p))), r)))))
    case Ps.Lv.term{+b0}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, n, C.More.next(Ps.Lv.term{b0}, C.Sites.count(h1, hs, n), u), g), lo)

def more.second(+a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ls.Way(Ps.Atom.lv(ls, a), False{}), x: Part(Cd.Code.more{a, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(m1, p, E, h, ns, ls, n, C.More.next(Ps.Atom.lv(ls, a), C.Sites.count(h1, Ps.Atom.fill(ls, a), n), u), g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      more.second.at(Ps.Atom.lv(ls, a), h1, m1, Ps.Atom.fill(ls, a), p, E, h, ns, ls, n, u, g, lo, F.test.fit(a, h1, m1, D.Env.defs(E), ls, g, f), o, w)

def arm.in(+c: Fl.Code, +d: Fl.Code, +j: Nat, +n: Nat, +k: List<&2, Word(8n)>, +r0: Nat, +p: Fs.Prog, +E: D.Env, h: In(Fl.Code.norm{Fl.Atom.loc{j}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c, Fl.Code.stuck{}, d}}, p, E)) -> R.True(Bool.and(H.Code.in(c, S.Env.names(E), S.Prog.parts(p)), H.Code.in(d, S.Env.names(E), S.Prog.parts(p)))):
  h

def case.first.at(at: Fl.Atom, +a: Cd.Atom, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == at : Fl.Atom}, lo: Ap.Loc(at), f: F.Fit(Cd.Code.case{a, k, r0, h1, m1}, D.Env.defs(E), ls, g),
  o: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(at, z => List.append(&2, Ps.Site, Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), Ps.Code.sites(m1, ls, 1n+n))), h, u), E), w: In(C.Apart.code(at, z => Fa.Code.or(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), c => d => Fl.Code.norm{at, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c, Fl.Code.stuck{}, d}})), p, E)) -> Part(h1, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u, g):
  match at:
    case Fl.Atom.loc{+j}:
      (fst(F.Fit(h1, D.Env.defs(E), Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), g), F.Fit(m1, D.Env.defs(E), ls, g), F.case.fit(a, k, r0, h1, m1, D.Env.defs(E), ls, 1n+n, j, g, e, f)), (fst(Pl.Owns(Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, 1n+n), h, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), E), Pl.owns.app(Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), Ps.Code.sites(m1, ls, 1n+n), h, u, E, o)),
        or.first(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), c => d => Fl.Code.norm{Fl.Atom.loc{j}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c, Fl.Code.stuck{}, d}}, p, E, w, r => Tk.and.l(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), S.Env.names(E), S.Prog.parts(p)), arm.in(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), j, n, k, r0, p, E, r)))))
    case Fl.Atom.imm{_}:
      Empty.absurd(Part(h1, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u, g), lo)

def case.first(+a: Cd.Atom, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ap.Loc(C.Atom.at(ls, a)), x: Part(Cd.Code.case{a, k, r0, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(h1, p, E, h, ns, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u, g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      case.first.at(C.Atom.at(ls, a), a, k, r0, h1, m1, p, E, h, ns, ls, n, u, g, {==}, lo, f, o, w)

def case.second.at(at: Fl.Atom, +a: Cd.Atom, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, e: {C.Atom.at(ls, a) == at : Fl.Atom}, lo: Ap.Loc(at), f: F.Fit(Cd.Code.case{a, k, r0, h1, m1}, D.Env.defs(E), ls, g),
  o: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(at, z => List.append(&2, Ps.Site, Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), Ps.Code.sites(m1, ls, 1n+n))), h, u), E), w: In(C.Apart.code(at, z => Fa.Code.or(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), c => d => Fl.Code.norm{at, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c, Fl.Code.stuck{}, d}})), p, E)) -> Part(m1, p, E, h, ns, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), g):
  match at:
    case Fl.Atom.loc{+j}:
      (snd(F.Fit(h1, D.Env.defs(E), Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), g), F.Fit(m1, D.Env.defs(E), ls, g), F.case.fit(a, k, r0, h1, m1, D.Env.defs(E), ls, 1n+n, j, g, e, f)), (snd(Pl.Owns(Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), h, u, E), Pl.Owns(Ps.Code.sites(m1, ls, 1n+n), h, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), E), Pl.owns.app(Ps.Code.sites(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), Ps.Code.sites(m1, ls, 1n+n), h, u, E, o)),
        or.second(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), c => d => Fl.Code.norm{Fl.Atom.loc{j}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, c, Fl.Code.stuck{}, d}}, p, E, w, r => Tk.and.r(H.Code.in(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), S.Env.names(E), S.Prog.parts(p)), H.Code.in(C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), S.Env.names(E), S.Prog.parts(p)), arm.in(C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), j, n, k, r0, p, E, r)))))
    case Fl.Atom.imm{_}:
      Empty.absurd(Part(m1, p, E, h, ns, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), g), lo)

def case.second(+a: Cd.Atom, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, lo: Ap.Loc(C.Atom.at(ls, a)), x: Part(Cd.Code.case{a, k, r0, h1, m1}, p, E, h, ns, ls, n, u, g)) -> Part(m1, p, E, h, ns, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), g):
  match x:
    case Tuple{f, Tuple{o, w}}:
      case.second.at(C.Atom.at(ls, a), a, k, r0, h1, m1, p, E, h, ns, ls, n, u, g, {==}, lo, f, o, w)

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
      Empty.absurd(Sigma<&2, &2, List<&2, K.Sh>, vs => {None{} == Some{vs} : Maybe<&2, List<&2, K.Sh>>}>, h)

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
