# Programs: where a jump may go
# =============================
#
# A jump of an object goes to one of its own blocks, to the calls or to the code of a def
# of the book, or to the block of the runtime that joins two lists. The optimizer
# (prog_run.bend) and the plain code (../../Flat/proofs/spec.bend) each say it in their own
# way; here is one form for both.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Flat/proofs/plain.bend as Pl
import ../../Build/impl.bend as Bd
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run_spec.bend as W
import ./call_defs.bend as Cf
import ./prog_ctx.bend as X
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te
import ../../Naive/proofs/terms.bend as Te2

# The calls of the def k of the book ds give n values
# ---------------------------------------------------

def Calls(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -n: Nat) -> Data:
  K1.Yes(Pl.Info.takes(D.Info.of(ds, k), n))

# the def k of ds is a function
def Is_fun(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>) -> Data:
  K1.Yes(Pl.Sig.is_fun(Te2.get.of(k, ds)))

# what is known of a def is true, so its calls are the ones of the book
def part.takes(i: Maybe<&2, Fc.Info>, -j: Maybe<&2, Fc.Info>, -n: Nat, h: R.Info.part(i, j), t: K1.Yes(Pl.Info.takes(i, n))) -> K1.Yes(Pl.Info.takes(j, n)):
  match i:
    case Some{+i0}:
      %Equal.sym(Maybe<&2, Fc.Info>, j, i, h) : K1.Yes(Pl.Info.takes(_, n))
      t
    case None{}:
      K1.ff(K1.Yes(Pl.Info.takes(j, n)), t)

def run.takes(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: K1.Yes(Pl.Sig.is_run(Te2.get.of(k, ds)))) -> Calls(ds, k, 0n):
  %Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Cf.core.of(Gh.bod(El.Book.get(ds, k)), k), Cf.get(ds, k)) : K1.Yes(Pl.Info.takes(D.Info.made(_, ds), 0n))
  {\{None: h3 => K1.ff(K1.Yes(Pl.Info.takes(D.Info.made(Cf.core.of(None{}, k), ds), 0n)), h3); \{Some: +v => h3 => (-t1 = K1.Yes(Pl.Info.takes(Some{Cf.info(ds, k, v)}, 0n)); By.bool.of(Nv.Term.is_fun(v), b => @h2: K1.Yes(Pl.Sig.is_run(Some{Nv.Sig.of(b, Nv.Term.arity(v))})) -> t1, e => h2 => K1.ft(t1, (%h2 : {_ == False{} : Bool}; {\{None: {==}; \{Some: \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{}}} : @n2: Maybe<&2, Nat> -> K1.No(Pl.Sig.is_run(Some{Nv.Sig.of(True{}, n2)}))}(Nv.Term.arity(v)))), e => h2 => (%Equal.sym(Bool, Nv.Term.is_fun(v), False{}, e) : K1.Yes(Nat.is_eq(List.length(&2, Bool, Fc.Def.args(_, v)), 0n)); {==}))(h3)); \{}}} : @m2: Maybe<Bk.Term> -> @h3: K1.Yes(Pl.Sig.is_run(Sg.sgm(m2))) -> K1.Yes(Pl.Info.takes(D.Info.made(Cf.core.of(m2, k), ds), 0n))}(Gh.bod(El.Book.get(ds, k)), (%Sg.sig.get(ds, k) : K1.Yes(Pl.Sig.is_run(_)); h))

# What the code of an object knows
# --------------------------------

# what is known of the def k itself
type Own is Data:
  Own{k: List<&2, Word(8n)>, i: Fc.Info}

# what is known of the names js, and of more, and of the def itself
def Known.infos(o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Nm.Trie<Fc.Info>:
  match o:
    case Some{Own{k, i}}:
      Nm.Trie.set(Fc.Info, k, Some{i}, Bd.Scope.infos(Bd.Scope.of(js, W.Defs.ifaces(ds))))
    case None{}:
      Bd.Scope.infos(Bd.Scope.of(js, W.Defs.ifaces(ds)))

def Own.is(o: Maybe<&2, Own>, -ds: List<&2, Bk.Def>) -> Data:
  match o:
    case Some{Own{k, i}}:
      {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}
    case None{}:
      Unit

# all of it is true
def infos.ok(o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, h: Own.is(o, ds), +k: List<&2, Word(8n)>) -> R.Info.part(Nm.Trie.get(Fc.Info, k, Known.infos(o, js, ds)), D.Info.of(ds, k)):
  match o:
    case Some{Own{+j, +i}}:
      +t1 = Bd.Scope.infos(Bd.Scope.of(js, W.Defs.ifaces(ds)))
      {X.set.ok(j, i, t1, ds, h, X.scope.ok(js, ds)) : X.True.of(Nm.Trie.set(Fc.Info, j, Some{i}, t1), ds)}(k)
    case None{}:
      {X.scope.ok(js, ds) : X.True.of(Bd.Scope.infos(Bd.Scope.of(js, W.Defs.ifaces(ds))), ds)}(k)

# Jumps
# -----

# a jump to f with n values may stand in an object with the blocks cs
def Lands(-f: Nt.Fn, -n: Nat, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>) -> Data:
  K1.Alt(K1.Yes(Fs.Block.takes(Fl.Block.find(cs, f), n)), K1.Alt(Sigma<&2, &2, List<&2, Word(8n)>, k => K1.P2({f == Nt.Fn.call(k) : Nt.Fn}, Calls(ds, k, n))>, K1.Alt(Sigma<&2, &2, List<&2, Word(8n)>, k => K1.P3({f == Nt.Fn.tree(k) : Nt.Fn}, K1.Yes(Nat.is_eq(n, 1n)), Is_fun(ds, k))>, K1.P2({f == Nt.Fn.rt{67n} : Nt.Fn}, K1.Yes(Nat.is_eq(n, 3n))))))

def Code.land(c: Fl.Code, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>) -> Data:
  match c:
    case Fl.Code.op{_, d}:
      Code.land(d, cs, ds)
    case Fl.Code.push{_, _, d}:
      Code.land(d, cs, ds)
    case Fl.Code.open{_, d}:
      Code.land(d, cs, ds)
    case Fl.Code.split{_, _, d}:
      Code.land(d, cs, ds)
    case Fl.Code.unpair{_, d}:
      Code.land(d, cs, ds)
    case Fl.Code.pair{_, _, d}:
      Code.land(d, cs, ds)
    case Fl.Code.data{_, d}:
      Code.land(d, cs, ds)
    case Fl.Code.rfl{_, d}:
      Code.land(d, cs, ds)
    case Fl.Code.mat{_, _, h, m}:
      K1.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.norm{_, d}:
      Code.land(d, cs, ds)
    case Fl.Code.arm{_, _, _, h, o, m}:
      K1.P3(Code.land(h, cs, ds), Code.land(o, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.more{_, h, m}:
      K1.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.num{_, _, h, m}:
      K1.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.test{_, _, _, h, m}:
      K1.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.len{_, h, m}:
      K1.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.at{_, _, _, h, m}:
      K1.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.put{_, _, _, _, h, m}:
      K1.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.jump{f, as}:
      Lands(f, List.length(&2, Fl.Atom, as), cs, ds)
    case _:
      Unit

def Blocks.land(bs: List<&2, Fl.Block>, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Fl.Block{_, _, _, c}, rest}:
      K1.P2(Code.land(c, cs, ds), Blocks.land(rest, cs, ds))

# a jump of the plain code
def plain.jump(f: Nt.Fn, +n: Nat, +cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(o, ds), +e: K1.Yes(Pl.Jump.is_known(Pl.Jump{f, n}, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds)))) -> Lands(f, n, cs, ds):
  match f:
    case Nt.Fn.def{Nt.Side.call{}, +k, 0n}:
      +t2 = Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.call(k)), n)
      +t1 = Nm.Trie.get(Fc.Info, k, Known.infos(o, js, ds))
      {\{True: _ => ea2 => eb2 => e3 => (True{}, ea2); \{False: \{True: ea2 => eb2 => e3 => (False{}, (True{}, (k, ({==}, part.takes(t1, D.Info.of(ds, k), n, infos.ok(o, js, ds, h, k), eb2))))); \{False: ea2 => eb2 => e3 => (False{}, (True{}, (k, ({==}, By.nat(n, n2 => @e2: K1.Yes(Bool.and(Nat.is_eq(n2, 0n), Pl.Sig.is_run(Te2.get.of(k, ds)))) -> Calls(ds, k, n2), e2 => run.takes(ds, k, e2), p => e2 => K1.ff(Calls(ds, k, 1n+p), e2))(e3))))); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @ea2: {t2 == a2 : Bool} -> @eb2: {Pl.Info.takes(t1, n) == b2 : Bool} -> @e3: K1.Yes(Bool.or(a2, Bool.or(Bool.and(b2, Pl.Sig.is_fun(Te2.get.of(k, ds))), Bool.and(Nat.is_eq(n, 0n), Pl.Sig.is_run(Te2.get.of(k, ds)))))) -> Lands(Nt.Fn.call(k), n, cs, ds)}(t2, Pl.Info.takes(t1, n), {==}, {==}, e)
    case Nt.Fn.def{Nt.Side.call{}, _, 1n+_}:
      (True{}, e)
    case Nt.Fn.def{Nt.Side.tree{}, +k, 0n}:
      (False{}, (False{}, (True{}, (k, ({==}, (K1.and.l(Nat.is_eq(n, 1n), Pl.Sig.is_fun(Te2.get.of(k, ds)), e), K1.and.r(Nat.is_eq(n, 1n), Pl.Sig.is_fun(Te2.get.of(k, ds)), e)))))))
    case Nt.Fn.def{Nt.Side.tree{}, _, 1n+_}:
      (True{}, e)
    case Nt.Fn.def{Nt.Side.value{}, _, 0n}:
      (True{}, e)
    case Nt.Fn.def{Nt.Side.value{}, _, 1n+_}:
      (True{}, e)
    case Nt.Fn.rt{0n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{1n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{2n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{3n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{4n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{5n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{6n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{7n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{8n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{9n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{10n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{11n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{12n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{13n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{14n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{15n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{16n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{17n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{18n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{19n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{20n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{21n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{22n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{23n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{24n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{25n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{26n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{27n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{28n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{29n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{30n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{31n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{32n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{33n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{34n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{35n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{36n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{37n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{38n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{39n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{40n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{41n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{42n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{43n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{44n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{45n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{46n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{47n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{48n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{49n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{50n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{51n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{52n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{53n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{54n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{55n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{56n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{57n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{58n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{59n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{60n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{61n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{62n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{63n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{64n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{65n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{66n}:
      K1.ff(Lands(f, n, cs, ds), e)
    case Nt.Fn.rt{67n}:
      (False{}, (False{}, (False{}, ({==}, e))))
    case Nt.Fn.rt{68n+(+u)}:
      K1.ff(Lands(Nt.Fn.rt{68n+u}, n, cs, ds), e)

# All jumps of the plain code
# ---------------------------

# the jumps js2 are known, in an object with the blocks cs
def Told(-j2: List<&2, Pl.Jump>, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>, -o: Maybe<&2, Own>, -js: List<&2, List<&2, Word(8n)>>) -> Data:
  K1.Yes(Pl.Jumps.are_known(j2, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds)))

def two.of(-A: Data, -B: Data, -C: Data, -T: Data, h: K1.P2(A, T), k: T -> K1.P2(B, C)) -> K1.P2(K1.P2(A, B), C):
  (a, t) = h
  {\{Tuple: b => c => ((a, b), c); \{}} : @p2: K1.P2(B, C) -> K1.P2(K1.P2(A, B), C)}(k(t))

def plain.code(c: Fl.Code, +r: List<&2, Pl.Jump>, +cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(o, ds), +e: Told(Pl.Code.jumps(c, r), cs, ds, o, js)) -> K1.P2(Code.land(c, cs, ds), Told(r, cs, ds, o, js)):
  match c:
    case Fl.Code.op{_, +d}:
      plain.code(d, r, cs, ds, o, js, h, e)
    case Fl.Code.push{_, _, +d}:
      plain.code(d, r, cs, ds, o, js, h, e)
    case Fl.Code.open{_, +d}:
      plain.code(d, r, cs, ds, o, js, h, e)
    case Fl.Code.split{_, _, +d}:
      plain.code(d, r, cs, ds, o, js, h, e)
    case Fl.Code.unpair{_, +d}:
      plain.code(d, r, cs, ds, o, js, h, e)
    case Fl.Code.pair{_, _, +d}:
      plain.code(d, r, cs, ds, o, js, h, e)
    case Fl.Code.data{_, +d}:
      plain.code(d, r, cs, ds, o, js, h, e)
    case Fl.Code.rfl{_, +d}:
      plain.code(d, r, cs, ds, o, js, h, e)
    case Fl.Code.norm{_, +d}:
      plain.code(d, r, cs, ds, o, js, h, e)
    case Fl.Code.mat{_, _, +a, +b}:
      two.of(Code.land(a, cs, ds), Code.land(b, cs, ds), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e), z => plain.code(b, r, cs, ds, o, js, h, z))
    case Fl.Code.more{_, +a, +b}:
      two.of(Code.land(a, cs, ds), Code.land(b, cs, ds), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e), z => plain.code(b, r, cs, ds, o, js, h, z))
    case Fl.Code.num{_, _, +a, +b}:
      two.of(Code.land(a, cs, ds), Code.land(b, cs, ds), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e), z => plain.code(b, r, cs, ds, o, js, h, z))
    case Fl.Code.test{_, _, _, +a, +b}:
      two.of(Code.land(a, cs, ds), Code.land(b, cs, ds), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e), z => plain.code(b, r, cs, ds, o, js, h, z))
    case Fl.Code.len{_, +a, +b}:
      two.of(Code.land(a, cs, ds), Code.land(b, cs, ds), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e), z => plain.code(b, r, cs, ds, o, js, h, z))
    case Fl.Code.at{_, _, _, +a, +b}:
      two.of(Code.land(a, cs, ds), Code.land(b, cs, ds), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e), z => plain.code(b, r, cs, ds, o, js, h, z))
    case Fl.Code.put{_, _, _, _, +a, +b}:
      two.of(Code.land(a, cs, ds), Code.land(b, cs, ds), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e), z => plain.code(b, r, cs, ds, o, js, h, z))
    case Fl.Code.arm{_, _, _, +a, +l, +b}:
      +t1 = Pl.Code.jumps(b, r)
      two.of(Code.land(a, cs, ds), K1.P2(Code.land(l, cs, ds), Code.land(b, cs, ds)), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(l, t1), cs, ds, o, js), plain.code(a, Pl.Code.jumps(l, t1), cs, ds, o, js, h, e),
        y => two.of(Code.land(l, cs, ds), Code.land(b, cs, ds), Told(r, cs, ds, o, js), Told(t1, cs, ds, o, js), plain.code(l, t1, cs, ds, o, js, h, y), z => plain.code(b, r, cs, ds, o, js, h, z)))
    case Fl.Code.jump{+f, +as}:
      -t3 = Pl.Jumps.are_known(r, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds))
      +t2 = Pl.Jump.is_known(Pl.Jump{f, List.length(&2, Fl.Atom, as)}, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds))
      (plain.jump(f, List.length(&2, Fl.Atom, as), cs, ds, o, js, h, K1.and.l(t2, t3, e)),
        K1.and.r(t2, t3, e))
    case Fl.Code.ret{_}:
      (Unit{}, e)
    case Fl.Code.eval{_}:
      (Unit{}, e)
    case Fl.Code.app{_, _, _}:
      (Unit{}, e)
    case Fl.Code.apply{_, _, _}:
      (Unit{}, e)
    case Fl.Code.min{_, _}:
      (Unit{}, e)
    case Fl.Code.stuck{}:
      (Unit{}, e)

def plain.blocks(bs: List<&2, Fl.Block>, +cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(o, ds), e: Told(Pl.Blocks.jumps(bs), cs, ds, o, js)) -> Blocks.land(bs, cs, ds):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      K1.both(Code.land(c, cs, ds), Told(Pl.Blocks.jumps(rest), cs, ds, o, js), Blocks.land(Con{Fl.Block{Nt.Fn.rt{0n}, Fl.Way.run{}, 0n, c}, rest}, cs, ds), plain.code(c, Pl.Blocks.jumps(rest), cs, ds, o, js, h, e), a => z => (a, plain.blocks(rest, cs, ds, o, js, h, z)))
