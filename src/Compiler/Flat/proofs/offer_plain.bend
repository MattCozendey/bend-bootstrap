# flat: the first frame of a plain block
# ======================================
#
# Where a plain code pushes its first frame, this frame waits for a term, or the code pushes two more frames after it
# (first_push.bend). Off says this of the code of a block, by what E says of the frames. FACT side.off, start.off: it is so
# in each frame of a def, and of the start.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/tab_kit.bend as B
import ../impl.bend as Fa
import ./kit.bend as Fk
import ./specs.bend as Ps
import ./run_spec.bend as Pr
import ./run_code.bend as C
import ./run_places.bend as Pa
import ./plain.bend as Pl
import ./run_kind.bend as K
import ./run_shapes.bend as Sh
import ./run_sites.bend as St
import ./run_special.bend as Sp
import ./run_flat.bend as Ff
import ./first_push.bend as Fp

def No(-b: Bool) -> Data:
  {b == False{} : Bool}

def Yes(-b: Bool) -> Data:
  {b == True{} : Bool}

def Unless(b: Bool, A: Data) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      A

def unless.if(b: Bool, -A: Data, a: A) -> Unless(b, A):
  match b:
    case True{}:
      Unit{}
    case False{}:
      a

def unless.yes(b: Bool, -A: Data, h: Yes(b)) -> Unless(b, A):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Kt.ff(A, h)

# The tests
# ---------

# the code comes to a push, over instructions that the naive code of a call has
def Lead(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.push{_, _, _}:
      True{}
    case Fl.Code.op{_, d}:
      Lead(d)
    case Fl.Code.open{_, d}:
      Lead(d)
    case Fl.Code.unpair{_, d}:
      Lead(d)
    case _:
      False{}

# and to a second one
def Dbl(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.push{_, _, d}:
      Lead(d)
    case Fl.Code.op{_, d}:
      Dbl(d)
    case Fl.Code.open{_, d}:
      Dbl(d)
    case Fl.Code.unpair{_, d}:
      Dbl(d)
    case _:
      False{}

# the frame of the runtime that waits for a list of arguments
def Three(g: Nt.Fn) -> Bool:
  match g:
    case Nt.Fn.def{Nt.Side.tree{}, _, 3n}:
      True{}
    case _:
      False{}

# the frame g waits for a term
def Fine(-E: D.Env, -g: Nt.Fn) -> Data:
  R.P2(No(N.Fn.waits(E, g)), No(Three(g)))

# the first frame that c pushes with no branch before it is Fine, or c pushes two more
def Off(-E: D.Env, c: Fl.Code) -> Data:
  match c:
    case Fl.Code.push{g, _, d}:
      Unless(Dbl(d), Fine(E, g))
    case Fl.Code.op{_, d}:
      Off(E, d)
    case Fl.Code.open{_, d}:
      Off(E, d)
    case Fl.Code.split{_, _, d}:
      Off(E, d)
    case Fl.Code.unpair{_, d}:
      Off(E, d)
    case Fl.Code.pair{_, _, d}:
      Off(E, d)
    case Fl.Code.data{_, d}:
      Off(E, d)
    case Fl.Code.rfl{_, d}:
      Off(E, d)
    case Fl.Code.norm{_, d}:
      Off(E, d)
    case _:
      Unit

def Block.off(-E: D.Env, b: Fl.Block) -> Data:
  match b:
    case Fl.Block{_, Fl.Way.frame{}, _, c}:
      Off(E, c)
    case _:
      Unit

# in the trees, E knows that the frame 3 waits for a list
def Lists(-E: D.Env, h: Nt.Home) -> Data:
  match h:
    case Nt.Home.def{Nt.Side.tree{}, k}:
      Yes(N.Fn.waits(E, Nt.Fn.def{Nt.Side.tree{}, k, 3n}))
    case _:
      Unit

def three.no(-E: D.Env, h: Nt.Home, v: Nat, t: Lists(E, h), q: No(N.Fn.waits(E, Nt.Home.fn(h, v)))) -> No(Three(Nt.Home.fn(h, v))):
  match h v:
    case Nt.Home.rt{} _:
      {==}
    case Nt.Home.def{Nt.Side.call{}, _} _:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _} _:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _} 0n:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _} 1n:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _} 2n:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _} 3n:
      Equal.trans(Bool, True{}, N.Fn.waits(E, Nt.Home.fn(h, 3n)), False{}, Equal.sym(Bool, N.Fn.waits(E, Nt.Home.fn(h, 3n)), True{}, t), q)
    case Nt.Home.def{Nt.Side.tree{}, _} 4n+_:
      {==}

def fine.of(-E: D.Env, +h: Nt.Home, +v: Nat, t: Lists(E, h), +q: No(N.Fn.waits(E, Nt.Home.fn(h, v)))) -> Fine(E, Nt.Home.fn(h, v)):
  (q, three.no(E, h, v, t, q))

# A code that Flat writes is stuck, or it passes the test
# -------------------------------------------------------

def Is(-P: Fl.Code -> Bool, -c: Fl.Code) -> Data:
  N.Alt({c == Fl.Code.stuck{} : Fl.Code}, Yes(P(c)))

def with.is(-P: Fl.Code -> Bool, -Q: Fl.Code -> Bool, +c: Fl.Code, -f: Fl.Code -> Fl.Code, h: Is(P, c), e: Yes(P(c)) -> Yes(Q(f(c)))) -> Is(Q, Fa.Code.with(c, f)):
  match h:
    case (True{}, q):
      %Equal.sym(Fl.Code, c, Fl.Code.stuck{}, q) : Is(Q, Fa.Code.with(_, f))
      (True{}, {==})
    case (False{}, y):
      Fk.with.any(x => Is(Q, x), c, f, (True{}, {==}), (False{}, e(y)))

# the code that opens a list
def open.is(-P: Fl.Code -> Bool, l: Ps.Lv, +n: Nat, body: List<&2, Ps.Lv> -> Nat -> Fl.Code, f: @-a: Fl.Atom -> @-x: Fl.Code -> Yes(P(x)) -> Yes(P(Fl.Code.open{a, x})), ih: @+es: List<&2, Ps.Lv> -> @+m: Nat -> Is(P, body(es, m))) -> Is(P, C.Open.code(l, n, body)):
  match l:
    case Ps.Lv.con{_, +a, +b}:
      ih([a, b], n)
    case Ps.Lv.list{+a, +m}:
      with.is(P, P, body([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(m)}], 2n+n), d => Fl.Code.open{a, d}, ih([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(m)}], 2n+n),
        f(a, body([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(m)}], 2n+n)))
    case Ps.Lv.term{+a}:
      with.is(P, P, body([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, 0n}], 2n+n), d => Fl.Code.open{a, d}, ih([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, 0n}], 2n+n),
        f(a, body([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, 0n}], 2n+n)))

def apart.is(-P: Fl.Code -> Bool, x: Fl.Atom, -c: Fl.Code, h: Is(P, c)) -> Is(P, C.Apart.code(x, z => c)):
  match x:
    case Fl.Atom.loc{_}:
      h
    case Fl.Atom.imm{_}:
      (True{}, {==})

def lead.is(c: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +h: Yes(Fp.Lead(c))) -> Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)):
  match c:
    case Cd.Code.push{+f, +as, +c2}:
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +v = Nat.add(C.Sites.count(f, Ps.Lvs.append(xs, [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(xs)), u)
      Fk.with.any(x => Is(y => Lead(y), x), C.Code.plain(c2, o, ls, n, 1n+v), d => Fl.Code.push{Fa.Place.fn(o, v), C.Held.atoms(Ps.Atoms.lvs(ls, as)), d}, (True{}, {==}), (False{}, {==}))
    case Cd.Code.con{+a, +b, +d}:
      with.is(y => Lead(y), y => Lead(y), C.Code.plain(d, o, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, u), e => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, e},
        lead.is(d, o, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, u, h), z => z)
    case Cd.Code.open{+a, +d}:
      open.is(y => Lead(y), Ps.Atom.lv(ls, a), n, es => m => C.Code.plain(d, o, Ps.Lvs.append(ls, es), m, u), _ => _ => z => z, +es => +m => lead.is(d, o, Ps.Lvs.append(ls, es), m, u, h))
    case Cd.Code.unpair{+a, +d}:
      +x = C.Atom.at(ls, a)
      +e = C.Code.plain(d, o, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u)
      apart.is(y => Lead(y), x, Fa.Code.with(e, e => Fl.Code.unpair{x, e}), with.is(y => Lead(y), y => Lead(y), e, e => Fl.Code.unpair{x, e}, lead.is(d, o, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, h), z => z))
    case Cd.Code.cut{+as, +d}:
      lead.is(d, o, Ps.Atoms.lvs(ls, as), n, u, h)
    case Cd.Code.ret{_}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.lit{_}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.eval{_}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.app{_, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.apply{_, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.call{_, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.jump{_}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.clo{_, _, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.exp{_, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.tup{_, _, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.pap{_, _, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.more{_, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.split{_, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.data{_, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.mat{_, _, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.case{_, _, _, _, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.rfl{_, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.min{_, _}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.stuck{}:
      Kt.ff(Is(y => Lead(y), C.Code.plain(c, o, ls, n, u)), h)

def dbl.is(c: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +h: Yes(Fp.Dbl(c))) -> Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)):
  match c:
    case Cd.Code.push{+f, +as, +c2}:
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +v = Nat.add(C.Sites.count(f, Ps.Lvs.append(xs, [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(xs)), u)
      with.is(y => Lead(y), y => Dbl(y), C.Code.plain(c2, o, ls, n, 1n+v), d => Fl.Code.push{Fa.Place.fn(o, v), C.Held.atoms(Ps.Atoms.lvs(ls, as)), d}, lead.is(c2, o, ls, n, 1n+v, h), z => z)
    case Cd.Code.con{+a, +b, +d}:
      with.is(y => Dbl(y), y => Dbl(y), C.Code.plain(d, o, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, u), e => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, e},
        dbl.is(d, o, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, u, h), z => z)
    case Cd.Code.open{+a, +d}:
      open.is(y => Dbl(y), Ps.Atom.lv(ls, a), n, es => m => C.Code.plain(d, o, Ps.Lvs.append(ls, es), m, u), _ => _ => z => z, +es => +m => dbl.is(d, o, Ps.Lvs.append(ls, es), m, u, h))
    case Cd.Code.unpair{+a, +d}:
      +x = C.Atom.at(ls, a)
      +e = C.Code.plain(d, o, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u)
      apart.is(y => Dbl(y), x, Fa.Code.with(e, e => Fl.Code.unpair{x, e}), with.is(y => Dbl(y), y => Dbl(y), e, e => Fl.Code.unpair{x, e}, dbl.is(d, o, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, h), z => z))
    case Cd.Code.cut{+as, +d}:
      dbl.is(d, o, Ps.Atoms.lvs(ls, as), n, u, h)
    case Cd.Code.ret{_}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.lit{_}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.eval{_}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.app{_, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.apply{_, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.call{_, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.jump{_}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.clo{_, _, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.exp{_, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.tup{_, _, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.pap{_, _, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.more{_, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.split{_, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.data{_, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.mat{_, _, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.case{_, _, _, _, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.rfl{_, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.min{_, _}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)
    case Cd.Code.stuck{}:
      Kt.ff(Is(y => Dbl(y), C.Code.plain(c, o, ls, n, u)), h)

# The code of a block
# -------------------

def Has(ss: List<&2, Ps.Site>, +h: Nt.Home, +u: Nat, -E: D.Env) -> Data:
  Pr.Has(Ps.Sites.specs(ss, h, u), E)

def with.off(-E: D.Env, c: Fl.Code, -f: Fl.Code -> Fl.Code, y: Off(E, f(c))) -> Off(E, Fa.Code.with(c, f)):
  Fk.with.any(x => Off(E, x), c, f, Unit{}, y)

# E has a spec that says what the frame g waits for
def waits.of(-E: D.Env, -g: Nt.Fn, -l: Bool, -ns: List<&2, Nat>, e: {D.Fn.gets(E, g) == D.Fit.of{l, ns} : D.Fit}) -> {N.Fn.waits(E, g) == l : Bool}:
  Equal.cong(D.Fit, Bool, x => D.Fit.waits(x), D.Fn.gets(E, g), D.Fit.of{l, ns}, e)

# two more pushes come
def push.two(-E: D.Env, -h: Nt.Home, -v: Nat, -as: List<&2, Fl.Atom>, +d: Fl.Code, i: Is(y => Dbl(y), d)) -> Off(E, Fa.Code.with(d, x => Fl.Code.push{Nt.Home.fn(h, v), as, x})):
  match i:
    case (True{}, q):
      %Equal.sym(Fl.Code, d, Fl.Code.stuck{}, q) : Off(E, Fa.Code.with(_, x => Fl.Code.push{Nt.Home.fn(h, v), as, x}))
      Unit{}
    case (False{}, y):
      with.off(E, d, x => Fl.Code.push{Nt.Home.fn(h, v), as, x}, unless.yes(Dbl(d), Fine(E, Nt.Home.fn(h, v)), y))

# l: the frame waits for a list
def push.if(l: Bool, -E: D.Env, +h: Nt.Home, +v: Nat, -as: List<&2, Fl.Atom>, +d: Fl.Code, -b: Bool, t: Lists(E, h), w: {N.Fn.waits(E, Nt.Home.fn(h, v)) == l : Bool}, f: Fp.If(l, Yes(b)), i: Yes(b) -> Is(y => Dbl(y), d)) -> Off(E, Fa.Code.with(d, x => Fl.Code.push{Nt.Home.fn(h, v), as, x})):
  match l:
    case False{}:
      with.off(E, d, x => Fl.Code.push{Nt.Home.fn(h, v), as, x}, unless.if(Dbl(d), Fine(E, Nt.Home.fn(h, v)), fine.of(E, h, v, t, w)))
    case True{}:
      push.two(E, h, v, as, d, i(f))

def push.gets(-E: D.Env, -g: Nt.Fn, -t: Data, -l: D.Fit, -z: Data, -rest: Data, o: R.P2(R.P3(t, {D.Fn.gets(E, g) == l : D.Fit}, z), rest)) -> {D.Fn.gets(E, g) == l : D.Fit}:
  ((_, (e, _)), _) = o
  e

def snd(-A: Data, -B: Data, p: Kt.P2(A, B)) -> B:
  (_, b) = p
  b

def fst(-A: Data, -B: Data, p: Kt.P2(A, B)) -> A:
  (a, _) = p
  a

def open.off(l: Ps.Lv, +n: Nat, +c2: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, -E: D.Env, +ls: List<&2, Ps.Lv>, +u: Nat, o: Has(Ps.Open.sites(l, n, es => m => Ps.Code.sites(c2, Ps.Lvs.append(ls, es), m)), h, u, E),
  ih: @+es: List<&2, Ps.Lv> -> @+m: Nat -> @o: Has(Ps.Code.sites(c2, Ps.Lvs.append(ls, es), m), h, u, E) -> Off(E, C.Code.plain(c2, Fa.Place{h, ns}, Ps.Lvs.append(ls, es), m, u))) -> Off(E, C.Open.code(l, n, es => m => C.Code.plain(c2, Fa.Place{h, ns}, Ps.Lvs.append(ls, es), m, u))):
  match l:
    case Ps.Lv.con{_, +a, +b}:
      ih([a, b], n, o)
    case Ps.Lv.list{+a, +m}:
      +es = {[Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(m)}] : List<&2, Ps.Lv>}
      with.off(E, C.Code.plain(c2, Fa.Place{h, ns}, Ps.Lvs.append(ls, es), 2n+n, u), d => Fl.Code.open{a, d}, ih(es, 2n+n, o))
    case Ps.Lv.term{+a}:
      +es = {[Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, 0n}] : List<&2, Ps.Lv>}
      with.off(E, C.Code.plain(c2, Fa.Place{h, ns}, Ps.Lvs.append(ls, es), 2n+n, u), d => Fl.Code.open{a, d}, ih(es, 2n+n, o))

def apart.off(x: Fl.Atom, -c: Fl.Code, -ss: List<&2, Ps.Site>, -h: Nt.Home, -u: Nat, -E: D.Env, o: Has(Ps.Apart.sites(x, z => ss), h, u, E), k: Has(ss, h, u, E) -> Off(E, c)) -> Off(E, C.Apart.code(x, z => c)):
  match x:
    case Fl.Atom.loc{_}:
      k(o)
    case Fl.Atom.imm{_}:
      Unit{}

def if.off(b: Bool, -b2: Bool, +e: {b2 == b : Bool}, -c: Fl.Code, -c2: Fl.Code, -ss: List<&2, Ps.Site>, -ss2: List<&2, Ps.Site>, -h: Nt.Home, -u: Nat, -E: D.Env, o: Has(Ps.Sites.if(b2, z => ss, z => ss2), h, u, E), k: Has(ss, h, u, E) -> Off(E, c), k2: Has(ss2, h, u, E) -> Off(E, c2)) -> Off(E, C.Code.if(b, z => c, z => c2)):
  match b:
    case True{}:
      k((%e : Has(Ps.Sites.if(_, z => ss, z => ss2), h, u, E); o))
    case False{}:
      k2((%e : Has(Ps.Sites.if(_, z => ss, z => ss2), h, u, E); o))

def test.off(x: Fl.Atom, ok: Fl.Val -> Bool, -ok2: Fl.Val -> Bool, g: @+v: Fl.Val -> {ok2(v) == ok(v) : Bool}, +c: Fl.Code, -f: Fl.Code -> Fl.Code, -ss: List<&2, Ps.Site>, -h: Nt.Home, -u: Nat, -E: D.Env, o: Has(Ps.Test.sites(x, ok2, z => ss), h, u, E),
  k: Has(ss, h, u, E) -> Off(E, c), q: Off(E, c) -> Off(E, f(c))) -> Off(E, C.Test.code(x, ok, z => c, f)):
  match x:
    case Fl.Atom.loc{_}:
      with.off(E, c, f, q(k(o)))
    case Fl.Atom.imm{+v}:
      if.off(ok(v), ok2(v), g(v), c, Fl.Code.stuck{}, ss, Nil{}, h, u, E, o, k, _ => Unit{})

def split.off(b: Bool, -q: Bool, -a: Fl.Atom, -d: Fl.Code, -E: D.Env, h: Off(E, d)) -> Off(E, Fa.Split.code.if(b, q, a, d)):
  match b:
    case True{}:
      h
    case False{}:
      h

def more.off(l: Ps.Lv, +c1: Cd.Code, +c2: Cd.Code, +o1: Fa.Place, +hs: List<&2, Ps.Lv>, +ls: List<&2, Ps.Lv>, +n: Nat, +h: Nt.Home, +u: Nat, -E: D.Env, o: Has(Ps.More.sites(l, z => Ps.Code.sites(c1, hs, n), z => Ps.Code.sites(c2, ls, n)), h, u, E),
  k: Has(Ps.Code.sites(c1, hs, n), h, u, E) -> Off(E, C.Code.plain(c1, o1, hs, n, u)), k2: Has(Ps.Code.sites(c2, ls, n), h, u, E) -> Off(E, C.Code.plain(c2, o1, ls, n, u))) ->
  Off(E, C.More.code(l, z => C.Code.plain(c1, o1, hs, n, u), z => C.Code.plain(c2, o1, ls, n, C.More.next(l, C.Sites.count(c1, hs, n), u)))):
  match l:
    case Ps.Lv.con{_, _, _}:
      k(o)
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      k2(o)
    case Ps.Lv.list{Fl.Atom.loc{+i}, _}:
      Fk.or.any(y => Off(E, y), C.Code.plain(c1, o1, hs, n, u), C.Code.plain(c2, o1, ls, n, Nat.add(C.Sites.count(c1, hs, n), u)), ch => cm => Fl.Code.more{Fl.Atom.loc{i}, ch, cm}, Unit{}, Unit{})
    case Ps.Lv.term{+a}:
      Fk.or.any(y => Off(E, y), C.Code.plain(c1, o1, hs, n, u), C.Code.plain(c2, o1, ls, n, Nat.add(C.Sites.count(c1, hs, n), u)), ch => cm => Fl.Code.more{a, ch, cm}, Unit{}, Unit{})

def mat.of(x: Fl.Atom, +j: List<&2, Word(8n)>, +c1: Cd.Code, +c2: Cd.Code, +o1: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +h: Nt.Home, +u: Nat, -E: D.Env, o: Has(Ps.Mat.sites(x, j, z => Ps.Code.sites(c1, ls, n), z => Ps.Code.sites(c2, ls, n)), h, u, E),
  k: Has(Ps.Code.sites(c1, ls, n), h, u, E) -> Off(E, C.Code.plain(c1, o1, ls, n, u)), k2: Has(Ps.Code.sites(c2, ls, n), h, u, E) -> Off(E, C.Code.plain(c2, o1, ls, n, u))) ->
  Off(E, C.Mat.code(x, j, z => C.Code.plain(c1, o1, ls, n, u), z => C.Code.plain(c2, o1, ls, n, C.Mat.next(x, C.Sites.count(c1, ls, n), u)))):
  match x:
    case Fl.Atom.loc{+i}:
      Fk.or.any(y => Off(E, y), C.Code.plain(c1, o1, ls, n, u), C.Code.plain(c2, o1, ls, n, Nat.add(C.Sites.count(c1, ls, n), u)), ch => cm => Fl.Code.mat{Fl.Atom.loc{i}, j, ch, cm}, Unit{}, Unit{})
    case Fl.Atom.imm{Fl.Val.lab{+q}}:
      if.off(Sd.Name.is_eq(q, j), Sd.Name.is_eq(q, j), {==}, C.Code.plain(c1, o1, ls, n, u), C.Code.plain(c2, o1, ls, n, u), Ps.Code.sites(c1, ls, n), Ps.Code.sites(c2, ls, n), h, u, E, o, k, k2)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.opq{}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.nil{}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      Unit{}

def lit.or(x: Maybe<&2, Fl.Val>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code, -E: D.Env, g: @+a: Fl.Atom -> @+m: Nat -> Off(E, go(a, m)),
  k: @w: (@+a: Fl.Atom -> @+m: Nat -> Off(E, go(a, m))) -> Off(E, rest(go))) -> Off(E, Fa.Lit.or(x, n, go, rest)):
  match x:
    case Some{+v}:
      g(Fl.Atom.imm{v}, n)
    case None{}:
      k(g)

def lit.off(v: Cd.Val, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -E: D.Env, g: @+a: Fl.Atom -> @+m: Nat -> Off(E, go(a, m))) -> Off(E, Fa.Lit.code(v, n, go)):
  match v:
    case Cd.Val.lab{+k}:
      g(Fl.Atom.imm{Fl.Val.lab{k}}, n)
    case Cd.Val.tup{+q, +a, +b}:
      lit.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), n, go,
        go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)})), E, g,
        w => lit.off(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), E,
          +x => +n2 => lit.off(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, E, +y => +n3 => w(Fl.Atom.loc{n3}, 1n+n3))))
    case Cd.Val.rfl{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.opq{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.fun{_, _, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.exp{_, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.pap{_, _, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.nil{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.con{_, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)

def list.off(as: List<&2, Fl.Atom>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -E: D.Env, g: @+a: Fl.Atom -> @+m: Nat -> Off(E, go(a, m))) -> Off(E, Fa.Atoms.list(as, n, go)):
  match as:
    case Nil{}:
      g(Fl.Atom.imm{Fl.Val.nil{}}, n)
    case Con{+a, +rest}:
      list.off(rest, n, p => +m => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{m}, 1n+m)}, E, +p => +m => g(Fl.Atom.loc{m}, 1n+m))

def call.off(m: Maybe<&2, List<&2, Fl.Atom>>, +k: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat, -E: D.Env) -> Off(E, Fa.Call.code(m, k, as, n)):
  match m:
    case Some{+xs}:
      Unit{}
    case None{}:
      list.off(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, E, +p => +m => Unit{})

def hold.off(as: List<&2, Fl.Atom>, -w: Fl.Val, -o: Fl.Op, -n: Nat, -E: D.Env) -> Off(E, C.Hold.code(as, w, o, n)):
  match as:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      Unit{}

# LEMMA: the code of a block with the sites of c
def plain.off(c: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +t: Lists(E, h), +f: Fp.First(c), +o: Has(Ps.Code.sites(c, ls, n), h, u, E)) -> Off(E, C.Code.plain(c, Fa.Place{h, ns}, ls, n, u)):
  match c:
    case Cd.Code.push{+g, +as, +c2}:
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +l = Ps.Code.gives(c2)
      +ys = Ps.Lvs.append(xs, [Ps.Lv.first(l)])
      +m = {1n+Ps.Held.count(xs) : Nat}
      +v = Nat.add(C.Sites.count(g, ys, m), u)
      +rest = {Con{Ps.Site{Fl.Way.frame{}, g, xs, l, Ps.Code.gives(g)}, Ps.Code.sites(c2, ls, n)} : List<&2, Ps.Site>}
      push.if(l, E, h, v, C.Held.atoms(Ps.Atoms.lvs(ls, as)), C.Code.plain(c2, Fa.Place{h, ns}, ls, n, 1n+v), Fp.Dbl(c2), t,
        waits.of(E, Nt.Home.fn(h, v), l, Ps.Held.sizes(xs), push.gets(E, Nt.Home.fn(h, v), {D.Spec.at(E, Nt.Home.fn(h, v)) == Some{Ps.Way.tpl(Fl.Way.frame{}, g, xs)} : Maybe<&2, Dr.Tpl>}, D.Fit.of{l, Ps.Held.sizes(xs)}, {N.Fn.gives(E, Nt.Home.fn(h, v)) == Ps.Code.gives(g) : Bool}, Has(Ps.Code.sites(c2, ls, n), h, 1n+v, E),
          snd(Has(Ps.Code.sites(g, ys, m), h, u, E), Has(rest, h, v, E), Pa.owns.app(Ps.Code.sites(g, ys, m), rest, h, u, E, o)))), f, z => dbl.is(c2, Fa.Place{h, ns}, ls, n, 1n+v, z))
    case Cd.Code.lit{+v}:
      lit.off(v, n, a => m => Fl.Code.ret{a}, E, +a => +m => Unit{})
    case Cd.Code.call{+k, +as}:
      call.off(Fa.Atoms.fit(Fa.Place.args(Fa.Place{h, ns}, k), C.Atoms.at(ls, as)), k, C.Atoms.at(ls, as), n, E)
    case Cd.Code.clo{+d, +g, +as, _}:
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +w = Nt.Home.fn(h, Nat.add(C.Sites.count(g, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs)), u))
      +cs = C.Held.atoms(Ps.Atoms.lvs(ls, as))
      hold.off(cs, Fl.Val.fun{w, Fl.Val.nil{}}, Fl.Op.fun{w, cs}, n, E)
    case Cd.Code.exp{+g, +as, _}:
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n)
      +w = Nt.Home.fn(h, Nat.add(C.Sites.count(g, xs, Ps.Held.count(xs)), u))
      +cs = C.Held.atoms(Ps.Atoms.lvs(ls, as))
      hold.off(cs, Fl.Val.exp{w, Fl.Val.nil{}}, Fl.Op.exp{w, cs}, n, E)
    case Cd.Code.tup{+q, +a, +b, +d}:
      +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))
      with.off(E, C.Code.plain(d, Fa.Place{h, ns}, ys, 1n+n, u), e => Fl.Code.op{Fl.Op.tup{q, C.Atom.at(ls, a), C.Atom.at(ls, b)}, e}, plain.off(d, h, ns, E, ys, 1n+n, u, t, f, o))
    case Cd.Code.con{+a, +b, +d}:
      +ys = Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}])
      with.off(E, C.Code.plain(d, Fa.Place{h, ns}, ys, 1n+n, u), e => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, e}, plain.off(d, h, ns, E, ys, 1n+n, u, t, f, o))
    case Cd.Code.pap{+k, +q, +a, +d}:
      +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))
      with.off(E, C.Code.plain(d, Fa.Place{h, ns}, ys, 1n+n, u), e => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q), [C.Atom.at(ls, a)]}, e}, plain.off(d, h, ns, E, ys, 1n+n, u, t, f, o))
    case Cd.Code.more{+a, +c1, +c2}:
      (+f1, +f2) = f
      +hs = Ps.Atom.fill(ls, a)
      more.off(Ps.Atom.lv(ls, a), c1, c2, Fa.Place{h, ns}, hs, ls, n, h, u, E, o, +p => plain.off(c1, h, ns, E, hs, n, u, t, f1, p), +p => plain.off(c2, h, ns, E, ls, n, u, t, f2, p))
    case Cd.Code.open{+a, +d}:
      open.off(Ps.Atom.lv(ls, a), n, d, h, ns, E, ls, u, o, +es => +m => +p => plain.off(d, h, ns, E, Ps.Lvs.append(ls, es), m, u, t, f, p))
    case Cd.Code.split{+q, +a, +d}:
      +x = C.Atom.at(ls, a)
      +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n))
      +e = C.Code.plain(d, Fa.Place{h, ns}, ys, 2n+n, u)
      apart.off(x, Fa.Code.with(e, e => Fa.Split.code(q, x, n, e)), Ps.Code.sites(d, ys, 2n+n), h, u, E, o, +p => with.off(E, e, e => Fa.Split.code(q, x, n, e), split.off(Fa.Code.needs_pair(e, n, 8n), q, x, e, E, plain.off(d, h, ns, E, ys, 2n+n, u, t, f, p))))
    case Cd.Code.unpair{+a, +d}:
      +x = C.Atom.at(ls, a)
      +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n))
      +e = C.Code.plain(d, Fa.Place{h, ns}, ys, 3n+n, u)
      apart.off(x, Fa.Code.with(e, e => Fl.Code.unpair{x, e}), Ps.Code.sites(d, ys, 3n+n), h, u, E, o, +p => with.off(E, e, e => Fl.Code.unpair{x, e}, plain.off(d, h, ns, E, ys, 3n+n, u, t, f, p)))
    case Cd.Code.data{+a, +d}:
      +x = C.Atom.at(ls, a)
      test.off(x, v => Fl.Val.is_data(v), v => Fl.Val.is_data(v), +v => {==}, C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), e => Fl.Code.data{x, e}, Ps.Code.sites(d, ls, n), h, u, E, o, +p => plain.off(d, h, ns, E, ls, n, u, t, f, p), z => z)
    case Cd.Code.mat{+a, +j, +c1, +c2}:
      (+f1, +f2) = f
      mat.of(C.Atom.at(ls, a), j, c1, c2, Fa.Place{h, ns}, ls, n, h, u, E, o, +p => plain.off(c1, h, ns, E, ls, n, u, t, f1, p), +p => plain.off(c2, h, ns, E, ls, n, u, t, f2, p))
    case Cd.Code.case{+a, +k, +r, +c1, +c2}:
      +x = C.Atom.at(ls, a)
      +hs = Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n))
      +e1 = C.Code.plain(c1, Fa.Place{h, ns}, hs, Nat.add(r, 1n+n), u)
      +e2 = C.Code.plain(c2, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(c1, hs, Nat.add(r, 1n+n)), u))
      apart.off(x, Fa.Code.or(e1, e2, ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}}), List.append(&2, Ps.Site, Ps.Code.sites(c1, hs, Nat.add(r, 1n+n)), Ps.Code.sites(c2, ls, 1n+n)), h, u, E, o,
        +p => Fk.or.any(y => Off(E, y), e1, e2, ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}}, Unit{}, Unit{}))
    case Cd.Code.rfl{+a, +d}:
      +x = C.Atom.at(ls, a)
      test.off(x, v => Fa.Val.is_rfl(v), v => Ps.Val.is_rfl(v), +v => Ff.rfl.same(v), C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), e => Fl.Code.rfl{x, e}, Ps.Code.sites(d, ls, n), h, u, E, o, +p => plain.off(d, h, ns, E, ls, n, u, t, f, p), z => z)
    case Cd.Code.cut{+as, +d}:
      plain.off(d, h, ns, E, Ps.Atoms.lvs(ls, as), n, u, t, f, o)
    case Cd.Code.ret{_}:
      Unit{}
    case Cd.Code.eval{_}:
      Unit{}
    case Cd.Code.app{_, _, _}:
      Unit{}
    case Cd.Code.apply{_, _, _}:
      Unit{}
    case Cd.Code.jump{_}:
      Unit{}
    case Cd.Code.min{_, _}:
      Unit{}
    case Cd.Code.stuck{}:
      Unit{}

# The codes of the sites
# ----------------------

def Site.ok(s: Ps.Site) -> Data:
  match s:
    case Ps.Site{Fl.Way.frame{}, f, _, _, _}:
      Fp.First(f)
    case _:
      Unit

def Firsts(ss: List<&2, Ps.Site>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      Kt.P2(Site.ok(s), Firsts(rest))

def firsts.app(ss: List<&2, Ps.Site>, -ts: List<&2, Ps.Site>, a: Firsts(ss), b: Firsts(ts)) -> Firsts(List.append(&2, Ps.Site, ss, ts)):
  match ss:
    case Nil{}:
      b
    case Con{s, rest}:
      (x, y) = a
      (x, firsts.app(rest, ts, y, b))

def firsts.open(l: Ps.Lv, +n: Nat, -body: List<&2, Ps.Lv> -> Nat -> List<&2, Ps.Site>, ih: @+es: List<&2, Ps.Lv> -> @+m: Nat -> Firsts(body(es, m))) -> Firsts(Ps.Open.sites(l, n, body)):
  match l:
    case Ps.Lv.con{_, +a, +b}:
      ih([a, b], n)
    case Ps.Lv.list{_, +m}:
      ih([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(m)}], 2n+n)
    case Ps.Lv.term{_}:
      ih([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, 0n}], 2n+n)

def firsts.apart(x: Fl.Atom, -ss: List<&2, Ps.Site>, h: Firsts(ss)) -> Firsts(Ps.Apart.sites(x, z => ss)):
  match x:
    case Fl.Atom.loc{_}:
      h
    case Fl.Atom.imm{_}:
      Unit{}

def firsts.if(b: Bool, -ss: List<&2, Ps.Site>, -ts: List<&2, Ps.Site>, h: Firsts(ss), k: Firsts(ts)) -> Firsts(Ps.Sites.if(b, z => ss, z => ts)):
  match b:
    case True{}:
      h
    case False{}:
      k

def firsts.test(x: Fl.Atom, ok: Fl.Val -> Bool, -ss: List<&2, Ps.Site>, h: Firsts(ss)) -> Firsts(Ps.Test.sites(x, ok, z => ss)):
  match x:
    case Fl.Atom.loc{_}:
      h
    case Fl.Atom.imm{+v}:
      firsts.if(ok(v), ss, Nil{}, h, Unit{})

def firsts.mat(x: Fl.Atom, +j: List<&2, Word(8n)>, +ss: List<&2, Ps.Site>, -ts: List<&2, Ps.Site>, h: Firsts(ss), k: Firsts(ts)) -> Firsts(Ps.Mat.sites(x, j, z => ss, z => ts)):
  match x:
    case Fl.Atom.loc{_}:
      firsts.app(ss, ts, h, k)
    case Fl.Atom.imm{Fl.Val.lab{+q}}:
      firsts.if(Sd.Name.is_eq(q, j), ss, ts, h, k)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.opq{}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.nil{}}:
      Unit{}
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      Unit{}

def firsts.more(l: Ps.Lv, +ss: List<&2, Ps.Site>, -ts: List<&2, Ps.Site>, h: Firsts(ss), k: Firsts(ts)) -> Firsts(Ps.More.sites(l, z => ss, z => ts)):
  match l:
    case Ps.Lv.con{_, _, _}:
      h
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      k
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      firsts.app(ss, ts, h, k)
    case Ps.Lv.term{_}:
      firsts.app(ss, ts, h, k)

# LEMMA
def firsts(c: Cd.Code, +ls: List<&2, Ps.Lv>, +n: Nat, h: Fp.Ok(c)) -> Firsts(Ps.Code.sites(c, ls, n)):
  match c:
    case Cd.Code.push{+f, +as, +c2}:
      ((_, a), (b, d)) = h
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +l = Ps.Code.gives(c2)
      +ys = Ps.Lvs.append(xs, [Ps.Lv.first(l)])
      firsts.app(Ps.Code.sites(f, ys, 1n+Ps.Held.count(xs)), Con{Ps.Site{Fl.Way.frame{}, f, xs, l, Ps.Code.gives(f)}, Ps.Code.sites(c2, ls, n)}, firsts(f, ys, 1n+Ps.Held.count(xs), b), (a, firsts(c2, ls, n, d)))
    case Cd.Code.clo{+d, +f, +as, _}:
      (a, _) = h
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +ys = Ps.Lvs.append(xs, [Ps.Lv.first(False{})])
      firsts.app(Ps.Code.sites(f, ys, 1n+Ps.Held.count(xs)), [Ps.Site{Fl.Way.fun{d}, f, xs, False{}, False{}}], firsts(f, ys, 1n+Ps.Held.count(xs), a), (Unit{}, Unit{}))
    case Cd.Code.exp{+f, +as, _}:
      (a, _) = h
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n)
      firsts.app(Ps.Code.sites(f, xs, Ps.Held.count(xs)), [Ps.Site{Fl.Way.exp{}, f, xs, False{}, False{}}], firsts(f, xs, Ps.Held.count(xs), a), (Unit{}, Unit{}))
    case Cd.Code.tup{_, _, _, +d}:
      firsts(d, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, h)
    case Cd.Code.con{+a, +b, +d}:
      firsts(d, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, h)
    case Cd.Code.pap{_, _, _, +d}:
      firsts(d, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, h)
    case Cd.Code.more{+a, +c1, +c2}:
      (h1, h2) = h
      firsts.more(Ps.Atom.lv(ls, a), Ps.Code.sites(c1, Ps.Atom.fill(ls, a), n), Ps.Code.sites(c2, ls, n), firsts(c1, Ps.Atom.fill(ls, a), n, h1), firsts(c2, ls, n, h2))
    case Cd.Code.open{+a, +d}:
      +h0 = {h : Fp.Ok(d)}
      firsts.open(Ps.Atom.lv(ls, a), n, es => m => Ps.Code.sites(d, Ps.Lvs.append(ls, es), m), +es => +m => firsts(d, Ps.Lvs.append(ls, es), m, h0))
    case Cd.Code.split{_, +a, +d}:
      firsts.apart(Ps.Lv.at(Ps.Atom.lv(ls, a)), Ps.Code.sites(d, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n), firsts(d, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, h))
    case Cd.Code.unpair{+a, +d}:
      firsts.apart(Ps.Lv.at(Ps.Atom.lv(ls, a)), Ps.Code.sites(d, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n), firsts(d, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, h))
    case Cd.Code.data{+a, +d}:
      firsts.test(Ps.Lv.at(Ps.Atom.lv(ls, a)), v => Fl.Val.is_data(v), Ps.Code.sites(d, ls, n), firsts(d, ls, n, h))
    case Cd.Code.mat{+a, +j, +c1, +c2}:
      (h1, h2) = h
      firsts.mat(Ps.Lv.at(Ps.Atom.lv(ls, a)), j, Ps.Code.sites(c1, ls, n), Ps.Code.sites(c2, ls, n), firsts(c1, ls, n, h1), firsts(c2, ls, n, h2))
    case Cd.Code.case{+a, _, +r, +c1, +c2}:
      (h1, h2) = h
      +hs = Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n))
      firsts.apart(Ps.Lv.at(Ps.Atom.lv(ls, a)), List.append(&2, Ps.Site, Ps.Code.sites(c1, hs, Nat.add(r, 1n+n)), Ps.Code.sites(c2, ls, 1n+n)), firsts.app(Ps.Code.sites(c1, hs, Nat.add(r, 1n+n)), Ps.Code.sites(c2, ls, 1n+n), firsts(c1, hs, Nat.add(r, 1n+n), h1), firsts(c2, ls, 1n+n, h2)))
    case Cd.Code.rfl{+a, +d}:
      firsts.test(Ps.Lv.at(Ps.Atom.lv(ls, a)), v => Ps.Val.is_rfl(v), Ps.Code.sites(d, ls, n), firsts(d, ls, n, h))
    case Cd.Code.cut{+as, +d}:
      firsts(d, Ps.Atoms.lvs(ls, as), n, h)
    case Cd.Code.ret{_}:
      Unit{}
    case Cd.Code.lit{_}:
      Unit{}
    case Cd.Code.call{_, _}:
      Unit{}
    case Cd.Code.eval{_}:
      Unit{}
    case Cd.Code.app{_, _, _}:
      Unit{}
    case Cd.Code.apply{_, _, _}:
      Unit{}
    case Cd.Code.jump{_}:
      Unit{}
    case Cd.Code.min{_, _}:
      Unit{}
    case Cd.Code.stuck{}:
      Unit{}

# The blocks of a side
# --------------------

def Blocks.off(-E: D.Env, bs: List<&2, Fl.Block>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      R.P2(Block.off(E, b), Blocks.off(E, rest))

def site.off(s: Ps.Site, +b: Fl.Block, +v: Nat, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, -kd: List<&2, Cd.Def>, +t: Lists(E, h), f: Site.ok(s), i: Pa.Site.is(s, b, v, h, ns, E, kd)) -> Block.off(E, b):
  match s:
    case Ps.Site{Fl.Way.frame{}, +c, +xs, +l, _}:
      (+u, (e, (_, (_, (own, _))))) = i
      +ys = Ps.Lvs.append(xs, [Ps.Lv.first(l)])
      +m = {1n+Ps.Held.count(xs) : Nat}
      %Equal.sym(Fl.Block, b, Fl.Block{Nt.Home.fn(h, v), Fl.Way.frame{}, m, C.Code.plain(c, Fa.Place{h, ns}, ys, m, u)}, e) : Block.off(E, _)
      plain.off(c, h, ns, E, ys, m, u, t, f, own)
    case Ps.Site{Fl.Way.fun{+q}, +c, +xs, +l, _}:
      (+u, (e, _)) = i
      %Equal.sym(Fl.Block, b, Fl.Block{Nt.Home.fn(h, v), Fl.Way.fun{q}, 1n+Ps.Held.count(xs), C.Code.plain(c, Fa.Place{h, ns}, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs), u)}, e) : Block.off(E, _)
      Unit{}
    case Ps.Site{Fl.Way.exp{}, +c, +xs, +l, _}:
      (+u, (e, _)) = i
      %Equal.sym(Fl.Block, b, Fl.Block{Nt.Home.fn(h, v), Fl.Way.exp{}, Ps.Held.count(xs), C.Code.plain(c, Fa.Place{h, ns}, xs, Ps.Held.count(xs), u)}, e) : Block.off(E, _)
      Unit{}
    case Ps.Site{Fl.Way.run{}, +c, +xs, +l, _}:
      (+u, (e, _)) = i
      %Equal.sym(Fl.Block, b, Fl.Block{Nt.Home.fn(h, v), Fl.Way.run{}, Ps.Held.count(xs), C.Code.plain(c, Fa.Place{h, ns}, xs, Ps.Held.count(xs), u)}, e) : Block.off(E, _)
      Unit{}

def each.off(ss: List<&2, Ps.Site>, bs: List<&2, Fl.Block>, +u: Nat, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, -kd: List<&2, Cd.Def>, +t: Lists(E, h), f: Firsts(ss), a: Pa.Each(ss, bs, u, h, ns, E, kd)) -> Blocks.off(E, bs):
  match ss bs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+s, +ss2} Con{+b, +bs2}:
      (f1, f2) = f
      (a1, a2) = a
      (site.off(s, b, u, h, ns, E, kd, t, f1, a1), each.off(ss2, bs2, 1n+u, h, ns, E, kd, t, f2, a2))
    case Nil{} Con{+b, +bs2}:
      Empty.absurd(Blocks.off(E, Con{b, bs2}), a)
    case Con{_, _} Nil{}:
      Unit{}

def sites.off(+c: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +t: Lists(E, h), f: Fp.Ok(c), +k: Sh.Fit(c, D.Env.defs(E), ls, False{}), o: Has(Ps.Code.sites(c, ls, n), h, u, E)) -> Blocks.off(E, St.Code.blocks(c, Fa.Place{h, ns}, ls, n, u)):
  each.off(Ps.Code.sites(c, ls, n), St.Code.blocks(c, Fa.Place{h, ns}, ls, n, u), u, h, ns, E, D.Env.defs(E), t, firsts(c, ls, n, f), Pa.each.is(c, h, ns, E, D.Env.defs(E), ls, n, u, False{}, k, o))

def blocks.eq(-E: D.Env, -xs: List<&2, Fl.Block>, -ys: List<&2, Fl.Block>, e: {xs == ys : List<&2, Fl.Block>}, h: Blocks.off(E, ys)) -> Blocks.off(E, xs):
  %Equal.sym(List<&2, Fl.Block>, xs, ys, e) : Blocks.off(E, _)
  h

def vals.off(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, -E: D.Env) -> Blocks.off(E, Fa.Vals.blocks(ds, k, i, all)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (Unit{}, vals.off(rest, k, 1n+i, all, E))

def tree.off(+k: List<&2, Word(8n)>, +x: Bool, +c: Cd.Code, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +df: K.Df(Cd.Def.fun{k, x, c}, D.Env.defs(E)), f: Fp.Ok(c), own: Sp.Fun.tree(E, k, x, c)) -> Blocks.off(E, Fa.Def.tree(ns, Cd.Def.fun{k, x, c})):
  (_, (_, (_, ((_, (g3, _)), rest)))) = own
  +h = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
  +pc = C.Code.plain(c, Fa.Place{h, ns}, Pa.Tree.levels(), 1n, 4n)
  +cs = St.Code.blocks(c, Fa.Place{h, ns}, Pa.Tree.levels(), 1n, 4n)
  blocks.eq(E, Fa.Def.tree(ns, Cd.Def.fun{k, x, c}), Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, pc}, List.append(&2, Fl.Block, Pa.Tree.own(k), cs)}, Pa.tree.all(k, x, c, ns, D.Env.defs(E), df),
        (Unit{}, (Unit{}, (Unit{}, (Unit{}, sites.off(c, h, ns, E, Pa.Tree.levels(), 1n, 4n, waits.of(E, Nt.Fn.def{Nt.Side.tree{}, k, 3n}, True{}, Nil{}, g3), f, Pa.fun.fit(k, x, c, D.Env.defs(E), df), rest))))))

# FACT
def side.off(s: Nt.Side, d: Cd.Def, +as: List<&2, Bool>, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +df: K.Df(d, D.Env.defs(E)), f: Fp.Def(d), own: Pr.Has(Ps.Side.specs(s, ns, as, d), E)) -> Blocks.off(E, Pl.Side.blocks(s, ns, as, d)):
  match s d:
    case Nt.Side.call{} Cd.Def.fun{_, _, _}:
      (Unit{}, Unit{})
    case Nt.Side.call{} Cd.Def.run{+k, +c}:
      +h = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      blocks.eq(E, Fa.Def.call(ns, as, Cd.Def.run{k, c}), Con{Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{h, ns}, Pa.Call.levels(), 0n, 1n)}, St.Code.blocks(c, Fa.Place{h, ns}, Pa.Call.levels(), 0n, 1n)}, Pa.call.all(k, c, ns, as, D.Env.defs(E), df),
        (Unit{}, sites.off(c, h, ns, E, Pa.Call.levels(), 0n, 1n, Unit{}, f, Pa.run.fit(k, c, D.Env.defs(E), df), own)))
    case Nt.Side.value{} Cd.Def.fun{+k, _, _}:
      vals.off(as, k, 0n, as, E)
    case Nt.Side.value{} Cd.Def.run{+k, _}:
      vals.off(as, k, 0n, as, E)
    case Nt.Side.tree{} Cd.Def.fun{+k, +x, +c}:
      tree.off(k, x, c, ns, E, df, f, own)
    case Nt.Side.tree{} Cd.Def.run{_, _}:
      Unit{}

# FACT
def start.off(+c: Cd.Code, +z: Nat, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +r: K.Root(c, D.Env.defs(E), K.Sh.term{}), f: Fp.Ok(c), own: Pr.Has(Ps.Start.specs(z, ns, c), E)) -> Blocks.off(E, Fa.Start.flat(z, ns, c)):
  (_, o) = own
  blocks.eq(E, Fa.Start.flat(z, ns, c), Con{Fl.Block{Nt.Fn.rt{z}, Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, St.Code.blocks(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, Pa.start.all(c, z, ns, D.Env.defs(E), r),
    (Unit{}, sites.off(c, Nt.Home.rt{}, ns, E, Pa.Start.levels(), 1n, 1n+z, Unit{}, f, Pa.start.fit(c, D.Env.defs(E), r), o)))
