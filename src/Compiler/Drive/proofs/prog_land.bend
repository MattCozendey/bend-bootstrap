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
import ./run.bend as N
import ./run_spec.bend as W
import ./val_kit.bend as K
import ./call_defs.bend as Cf
import ./code_kit.bend as Ki
import ./prog_ctx.bend as X

# The calls of the def k of the book ds give n values
# ---------------------------------------------------

def Calls(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -n: Nat) -> Data:
  R.True(Pl.Info.takes(D.Info.of(ds, k), n))

# the def k of ds is a function
def Is_fun(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>) -> Data:
  R.True(Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))))

# what is known of a def is true, so its calls are the ones of the book
def part.takes(i: Maybe<&2, Fc.Info>, -j: Maybe<&2, Fc.Info>, -n: Nat, h: R.Info.part(i, j), t: R.True(Pl.Info.takes(i, n))) -> R.True(Pl.Info.takes(j, n)):
  match i:
    case Some{+i0}:
      %Equal.sym(Maybe<&2, Fc.Info>, j, Some{i0}, h) : R.True(Pl.Info.takes(_, n))
      t
    case None{}:
      K.ff(R.True(Pl.Info.takes(j, n)), t)

# the calls of a def that is no function give nothing
def run.none(-v: Bk.Term, -k: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>, e: {Nv.Term.is_fun(v) == False{} : Bool}) -> R.True(Pl.Info.takes(Some{Cf.info(ds, k, v)}, 0n)):
  %Equal.sym(Bool, Nv.Term.is_fun(v), False{}, e) : R.True(Nat.is_eq(List.length(&2, Bool, Fc.Def.args(_, v)), 0n))
  {==}

def fun.sig(n: Maybe<&2, Nat>) -> {Pl.Sig.is_run(Some{Nv.Sig.of(True{}, n)}) == False{} : Bool}:
  match n:
    case None{}:
      {==}
    case Some{0n}:
      {==}
    case Some{1n+_}:
      {==}

def run.body(b: Bool, +n: Maybe<&2, Nat>, -v: Bk.Term, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, e: {Nv.Term.is_fun(v) == b : Bool}, h: R.True(Pl.Sig.is_run(Some{Nv.Sig.of(b, n)}))) -> R.True(Pl.Info.takes(Some{Cf.info(ds, k, v)}, 0n)):
  match b:
    case True{}:
      K.ft(R.True(Pl.Info.takes(Some{Cf.info(ds, k, v)}, 0n)), Equal.trans(Bool, True{}, Pl.Sig.is_run(Some{Nv.Sig.of(True{}, n)}), False{}, Equal.sym(Bool, Pl.Sig.is_run(Some{Nv.Sig.of(True{}, n)}), True{}, h), fun.sig(n)))
    case False{}:
      run.none(v, k, ds, e)

def run.of(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: R.True(Pl.Sig.is_run(Sg.sgm(m)))) -> R.True(Pl.Info.takes(D.Info.made(Cf.core.of(m, k), ds), 0n)):
  match m:
    case None{}:
      K.ff(R.True(Pl.Info.takes(D.Info.made(Cf.core.of(None{}, k), ds), 0n)), h)
    case Some{+v}:
      run.body(Nv.Term.is_fun(v), Nv.Term.arity(v), v, ds, k, {==}, h)

def run.takes(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: R.True(Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))))) -> Calls(ds, k, 0n):
  %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Cf.core.of(Gh.bod(El.Book.get(ds, k)), k), Cf.get(ds, k)) : R.True(Pl.Info.takes(D.Info.made(_, ds), 0n))
  run.of(Gh.bod(El.Book.get(ds, k)), ds, k, (%Sg.sig.get(ds, k) : R.True(Pl.Sig.is_run(_)); h))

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
      {X.set.ok(j, i, Bd.Scope.infos(Bd.Scope.of(js, W.Defs.ifaces(ds))), ds, h, X.scope.ok(js, ds)) : X.True.of(Nm.Trie.set(Fc.Info, j, Some{i}, Bd.Scope.infos(Bd.Scope.of(js, W.Defs.ifaces(ds)))), ds)}(k)
    case None{}:
      {X.scope.ok(js, ds) : X.True.of(Bd.Scope.infos(Bd.Scope.of(js, W.Defs.ifaces(ds))), ds)}(k)

# Jumps
# -----

# a jump to f with n values may stand in an object with the blocks cs
def Lands(-f: Nt.Fn, -n: Nat, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>) -> Data:
  N.Alt(R.True(Fs.Block.takes(Fl.Block.find(cs, f), n)),
    N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, k => R.P2({f == Nt.Fn.call(k) : Nt.Fn}, Calls(ds, k, n))>,
      N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, k => R.P3({f == Nt.Fn.tree(k) : Nt.Fn}, R.True(Nat.is_eq(n, 1n)), Is_fun(ds, k))>,
        R.P2({f == Nt.Fn.rt{67n} : Nt.Fn}, R.True(Nat.is_eq(n, 3n))))))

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
      R.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.norm{_, d}:
      Code.land(d, cs, ds)
    case Fl.Code.arm{_, _, _, h, o, m}:
      R.P3(Code.land(h, cs, ds), Code.land(o, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.more{_, h, m}:
      R.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.num{_, _, h, m}:
      R.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.test{_, _, _, h, m}:
      R.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.len{_, h, m}:
      R.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.at{_, _, _, h, m}:
      R.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.put{_, _, _, _, h, m}:
      R.P2(Code.land(h, cs, ds), Code.land(m, cs, ds))
    case Fl.Code.jump{f, as}:
      Lands(f, List.length(&2, Fl.Atom, as), cs, ds)
    case _:
      Unit

def Blocks.land(bs: List<&2, Fl.Block>, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Fl.Block{_, _, _, c}, rest}:
      R.P2(Code.land(c, cs, ds), Blocks.land(rest, cs, ds))

# The plain code
# --------------

# a def that is no function: its calls give nothing
def zero.takes(n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, e: R.True(Bool.and(Nat.is_eq(n, 0n), Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)))))) -> Calls(ds, k, n):
  match n:
    case 0n:
      run.takes(ds, k, e)
    case 1n+(+p):
      K.ff(Calls(ds, k, 1n+p), e)

def call.of(a: Bool, b: Bool, +n: Nat, +k: List<&2, Word(8n)>, -cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(o, ds), ea: {Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.call(k)), n) == a : Bool},
  eb: {Pl.Info.takes(Nm.Trie.get(Fc.Info, k, Known.infos(o, js, ds)), n) == b : Bool}, e: R.True(Bool.or(a, Bool.or(Bool.and(b, Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)))), Bool.and(Nat.is_eq(n, 0n), Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)))))))) ->
  Lands(Nt.Fn.call(k), n, cs, ds):
  match a b:
    case True{} _:
      (True{}, ea)
    case False{} True{}:
      (False{}, (True{}, (k, ({==}, part.takes(Nm.Trie.get(Fc.Info, k, Known.infos(o, js, ds)), D.Info.of(ds, k), n, infos.ok(o, js, ds, h, k), eb)))))
    case False{} False{}:
      (False{}, (True{}, (k, ({==}, zero.takes(n, ds, k, e)))))

# a jump of the plain code
def plain.jump(f: Nt.Fn, +n: Nat, +cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(o, ds), +e: R.True(Pl.Jump.is_known(Pl.Jump{f, n}, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds)))) -> Lands(f, n, cs, ds):
  match f:
    case Nt.Fn.def{Nt.Side.call{}, +k, 0n}:
      call.of(Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.call(k)), n), Pl.Info.takes(Nm.Trie.get(Fc.Info, k, Known.infos(o, js, ds)), n), n, k, cs, ds, o, js, h, {==}, {==}, e)
    case Nt.Fn.def{Nt.Side.call{}, +k, 1n+_}:
      (True{}, e)
    case Nt.Fn.def{Nt.Side.tree{}, +k, 0n}:
      (False{}, (False{}, (True{}, (k, ({==}, (K.and.l(Nat.is_eq(n, 1n), Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))), e), K.and.r(Nat.is_eq(n, 1n), Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))), e)))))))
    case Nt.Fn.def{Nt.Side.tree{}, +k, 1n+_}:
      (True{}, e)
    case Nt.Fn.def{Nt.Side.value{}, +k, 0n}:
      (True{}, e)
    case Nt.Fn.def{Nt.Side.value{}, +k, 1n+_}:
      (True{}, e)
    case Nt.Fn.rt{0n}:
      K.ff(Lands(Nt.Fn.rt{0n}, n, cs, ds), e)
    case Nt.Fn.rt{1n}:
      K.ff(Lands(Nt.Fn.rt{1n}, n, cs, ds), e)
    case Nt.Fn.rt{2n}:
      K.ff(Lands(Nt.Fn.rt{2n}, n, cs, ds), e)
    case Nt.Fn.rt{3n}:
      K.ff(Lands(Nt.Fn.rt{3n}, n, cs, ds), e)
    case Nt.Fn.rt{4n}:
      K.ff(Lands(Nt.Fn.rt{4n}, n, cs, ds), e)
    case Nt.Fn.rt{5n}:
      K.ff(Lands(Nt.Fn.rt{5n}, n, cs, ds), e)
    case Nt.Fn.rt{6n}:
      K.ff(Lands(Nt.Fn.rt{6n}, n, cs, ds), e)
    case Nt.Fn.rt{7n}:
      K.ff(Lands(Nt.Fn.rt{7n}, n, cs, ds), e)
    case Nt.Fn.rt{8n}:
      K.ff(Lands(Nt.Fn.rt{8n}, n, cs, ds), e)
    case Nt.Fn.rt{9n}:
      K.ff(Lands(Nt.Fn.rt{9n}, n, cs, ds), e)
    case Nt.Fn.rt{10n}:
      K.ff(Lands(Nt.Fn.rt{10n}, n, cs, ds), e)
    case Nt.Fn.rt{11n}:
      K.ff(Lands(Nt.Fn.rt{11n}, n, cs, ds), e)
    case Nt.Fn.rt{12n}:
      K.ff(Lands(Nt.Fn.rt{12n}, n, cs, ds), e)
    case Nt.Fn.rt{13n}:
      K.ff(Lands(Nt.Fn.rt{13n}, n, cs, ds), e)
    case Nt.Fn.rt{14n}:
      K.ff(Lands(Nt.Fn.rt{14n}, n, cs, ds), e)
    case Nt.Fn.rt{15n}:
      K.ff(Lands(Nt.Fn.rt{15n}, n, cs, ds), e)
    case Nt.Fn.rt{16n}:
      K.ff(Lands(Nt.Fn.rt{16n}, n, cs, ds), e)
    case Nt.Fn.rt{17n}:
      K.ff(Lands(Nt.Fn.rt{17n}, n, cs, ds), e)
    case Nt.Fn.rt{18n}:
      K.ff(Lands(Nt.Fn.rt{18n}, n, cs, ds), e)
    case Nt.Fn.rt{19n}:
      K.ff(Lands(Nt.Fn.rt{19n}, n, cs, ds), e)
    case Nt.Fn.rt{20n}:
      K.ff(Lands(Nt.Fn.rt{20n}, n, cs, ds), e)
    case Nt.Fn.rt{21n}:
      K.ff(Lands(Nt.Fn.rt{21n}, n, cs, ds), e)
    case Nt.Fn.rt{22n}:
      K.ff(Lands(Nt.Fn.rt{22n}, n, cs, ds), e)
    case Nt.Fn.rt{23n}:
      K.ff(Lands(Nt.Fn.rt{23n}, n, cs, ds), e)
    case Nt.Fn.rt{24n}:
      K.ff(Lands(Nt.Fn.rt{24n}, n, cs, ds), e)
    case Nt.Fn.rt{25n}:
      K.ff(Lands(Nt.Fn.rt{25n}, n, cs, ds), e)
    case Nt.Fn.rt{26n}:
      K.ff(Lands(Nt.Fn.rt{26n}, n, cs, ds), e)
    case Nt.Fn.rt{27n}:
      K.ff(Lands(Nt.Fn.rt{27n}, n, cs, ds), e)
    case Nt.Fn.rt{28n}:
      K.ff(Lands(Nt.Fn.rt{28n}, n, cs, ds), e)
    case Nt.Fn.rt{29n}:
      K.ff(Lands(Nt.Fn.rt{29n}, n, cs, ds), e)
    case Nt.Fn.rt{30n}:
      K.ff(Lands(Nt.Fn.rt{30n}, n, cs, ds), e)
    case Nt.Fn.rt{31n}:
      K.ff(Lands(Nt.Fn.rt{31n}, n, cs, ds), e)
    case Nt.Fn.rt{32n}:
      K.ff(Lands(Nt.Fn.rt{32n}, n, cs, ds), e)
    case Nt.Fn.rt{33n}:
      K.ff(Lands(Nt.Fn.rt{33n}, n, cs, ds), e)
    case Nt.Fn.rt{34n}:
      K.ff(Lands(Nt.Fn.rt{34n}, n, cs, ds), e)
    case Nt.Fn.rt{35n}:
      K.ff(Lands(Nt.Fn.rt{35n}, n, cs, ds), e)
    case Nt.Fn.rt{36n}:
      K.ff(Lands(Nt.Fn.rt{36n}, n, cs, ds), e)
    case Nt.Fn.rt{37n}:
      K.ff(Lands(Nt.Fn.rt{37n}, n, cs, ds), e)
    case Nt.Fn.rt{38n}:
      K.ff(Lands(Nt.Fn.rt{38n}, n, cs, ds), e)
    case Nt.Fn.rt{39n}:
      K.ff(Lands(Nt.Fn.rt{39n}, n, cs, ds), e)
    case Nt.Fn.rt{40n}:
      K.ff(Lands(Nt.Fn.rt{40n}, n, cs, ds), e)
    case Nt.Fn.rt{41n}:
      K.ff(Lands(Nt.Fn.rt{41n}, n, cs, ds), e)
    case Nt.Fn.rt{42n}:
      K.ff(Lands(Nt.Fn.rt{42n}, n, cs, ds), e)
    case Nt.Fn.rt{43n}:
      K.ff(Lands(Nt.Fn.rt{43n}, n, cs, ds), e)
    case Nt.Fn.rt{44n}:
      K.ff(Lands(Nt.Fn.rt{44n}, n, cs, ds), e)
    case Nt.Fn.rt{45n}:
      K.ff(Lands(Nt.Fn.rt{45n}, n, cs, ds), e)
    case Nt.Fn.rt{46n}:
      K.ff(Lands(Nt.Fn.rt{46n}, n, cs, ds), e)
    case Nt.Fn.rt{47n}:
      K.ff(Lands(Nt.Fn.rt{47n}, n, cs, ds), e)
    case Nt.Fn.rt{48n}:
      K.ff(Lands(Nt.Fn.rt{48n}, n, cs, ds), e)
    case Nt.Fn.rt{49n}:
      K.ff(Lands(Nt.Fn.rt{49n}, n, cs, ds), e)
    case Nt.Fn.rt{50n}:
      K.ff(Lands(Nt.Fn.rt{50n}, n, cs, ds), e)
    case Nt.Fn.rt{51n}:
      K.ff(Lands(Nt.Fn.rt{51n}, n, cs, ds), e)
    case Nt.Fn.rt{52n}:
      K.ff(Lands(Nt.Fn.rt{52n}, n, cs, ds), e)
    case Nt.Fn.rt{53n}:
      K.ff(Lands(Nt.Fn.rt{53n}, n, cs, ds), e)
    case Nt.Fn.rt{54n}:
      K.ff(Lands(Nt.Fn.rt{54n}, n, cs, ds), e)
    case Nt.Fn.rt{55n}:
      K.ff(Lands(Nt.Fn.rt{55n}, n, cs, ds), e)
    case Nt.Fn.rt{56n}:
      K.ff(Lands(Nt.Fn.rt{56n}, n, cs, ds), e)
    case Nt.Fn.rt{57n}:
      K.ff(Lands(Nt.Fn.rt{57n}, n, cs, ds), e)
    case Nt.Fn.rt{58n}:
      K.ff(Lands(Nt.Fn.rt{58n}, n, cs, ds), e)
    case Nt.Fn.rt{59n}:
      K.ff(Lands(Nt.Fn.rt{59n}, n, cs, ds), e)
    case Nt.Fn.rt{60n}:
      K.ff(Lands(Nt.Fn.rt{60n}, n, cs, ds), e)
    case Nt.Fn.rt{61n}:
      K.ff(Lands(Nt.Fn.rt{61n}, n, cs, ds), e)
    case Nt.Fn.rt{62n}:
      K.ff(Lands(Nt.Fn.rt{62n}, n, cs, ds), e)
    case Nt.Fn.rt{63n}:
      K.ff(Lands(Nt.Fn.rt{63n}, n, cs, ds), e)
    case Nt.Fn.rt{64n}:
      K.ff(Lands(Nt.Fn.rt{64n}, n, cs, ds), e)
    case Nt.Fn.rt{65n}:
      K.ff(Lands(Nt.Fn.rt{65n}, n, cs, ds), e)
    case Nt.Fn.rt{66n}:
      K.ff(Lands(Nt.Fn.rt{66n}, n, cs, ds), e)
    case Nt.Fn.rt{67n}:
      (False{}, (False{}, (False{}, ({==}, e))))
    case Nt.Fn.rt{68n+(+u)}:
      K.ff(Lands(Nt.Fn.rt{68n+u}, n, cs, ds), e)

# All jumps of the plain code
# ---------------------------

# the jumps js2 are known, in an object with the blocks cs
def Told(-j2: List<&2, Pl.Jump>, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>, -o: Maybe<&2, Own>, -js: List<&2, List<&2, Word(8n)>>) -> Data:
  R.True(Pl.Jumps.are_known(j2, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds)))

def pair.up(-A: Data, -B: Data, -C: Data, a: A, p: R.P2(B, C)) -> R.P2(R.P2(A, B), C):
  (b, c) = p
  ((a, b), c)

def two.of(-A: Data, -B: Data, -C: Data, -T: Data, h: R.P2(A, T), k: T -> R.P2(B, C)) -> R.P2(R.P2(A, B), C):
  (a, t) = h
  pair.up(A, B, C, a, k(t))

def plain.code(c: Fl.Code, +r: List<&2, Pl.Jump>, +cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(o, ds), +e: Told(Pl.Code.jumps(c, r), cs, ds, o, js)) -> R.P2(Code.land(c, cs, ds), Told(r, cs, ds, o, js)):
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
      two.of(Code.land(a, cs, ds), R.P2(Code.land(l, cs, ds), Code.land(b, cs, ds)), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(l, Pl.Code.jumps(b, r)), cs, ds, o, js), plain.code(a, Pl.Code.jumps(l, Pl.Code.jumps(b, r)), cs, ds, o, js, h, e),
        y => two.of(Code.land(l, cs, ds), Code.land(b, cs, ds), Told(r, cs, ds, o, js), Told(Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(l, Pl.Code.jumps(b, r), cs, ds, o, js, h, y), z => plain.code(b, r, cs, ds, o, js, h, z)))
    case Fl.Code.jump{+f, +as}:
      (plain.jump(f, List.length(&2, Fl.Atom, as), cs, ds, o, js, h, K.and.l(Pl.Jump.is_known(Pl.Jump{f, List.length(&2, Fl.Atom, as)}, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds)), Pl.Jumps.are_known(r, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds)), e)),
        K.and.r(Pl.Jump.is_known(Pl.Jump{f, List.length(&2, Fl.Atom, as)}, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds)), Pl.Jumps.are_known(r, cs, Nv.Sigs.of(ds), Known.infos(o, js, ds)), e))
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
      Ki.p2.use(Code.land(c, cs, ds), Told(Pl.Blocks.jumps(rest), cs, ds, o, js), Blocks.land(Con{Fl.Block{Nt.Fn.rt{0n}, Fl.Way.run{}, 0n, c}, rest}, cs, ds), plain.code(c, Pl.Blocks.jumps(rest), cs, ds, o, js, h, e),
        a => z => (a, plain.blocks(rest, cs, ds, o, js, h, z)))
