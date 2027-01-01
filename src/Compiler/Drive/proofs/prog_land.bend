# Programs: where a jump may go
# =============================
#
# A jump of an object goes to one of its own blocks, to the calls or to the code of a def
# of the book, or to the block of the runtime that joins two lists. The optimizer
# (prog_run.bend) and the plain code (../../Flat/proofs/spec.bend) each say it in their own
# way; here is one form for both.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as Wk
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
import ../../Flat/proofs/frames.bend as Fr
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
import ./prog_find.bend as P
import ./prog_list.bend as L
import ../../Native/proofs/same.bend as Same
import ../../../Shared/proofs/nums.bend as Nu

# The calls of the def k of the book ds give n values
# ---------------------------------------------------

def Calls(~limits: Cfg.Limits, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -n: Nat) -> Data:
  R.True(Pl.Info.takes(D.Info.of(~limits, ds, k), n))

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
def run.none(~limits: Cfg.Limits, -v: Bk.Term, -k: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>, e: {Nv.Term.is_fun(v) == False{} : Bool}) -> R.True(Pl.Info.takes(Some{Cf.info(~limits, ds, k, v)}, 0n)):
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

def run.body(~limits: Cfg.Limits, b: Bool, +n: Maybe<&2, Nat>, -v: Bk.Term, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, e: {Nv.Term.is_fun(v) == b : Bool}, h: R.True(Pl.Sig.is_run(Some{Nv.Sig.of(b, n)}))) -> R.True(Pl.Info.takes(Some{Cf.info(~limits, ds, k, v)}, 0n)):
  match b:
    case True{}:
      K.ft(R.True(Pl.Info.takes(Some{Cf.info(~limits, ds, k, v)}, 0n)), Equal.trans(Bool, True{}, Pl.Sig.is_run(Some{Nv.Sig.of(True{}, n)}), False{}, Equal.sym(Bool, Pl.Sig.is_run(Some{Nv.Sig.of(True{}, n)}), True{}, h), fun.sig(n)))
    case False{}:
      run.none(~limits, v, k, ds, e)

def run.of(~limits: Cfg.Limits, m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: R.True(Pl.Sig.is_run(Sg.sgm(m)))) -> R.True(Pl.Info.takes(D.Info.made(~limits, Cf.core.of(m, k), ds), 0n)):
  match m:
    case None{}:
      K.ff(R.True(Pl.Info.takes(D.Info.made(~limits, Cf.core.of(None{}, k), ds), 0n)), h)
    case Some{+v}:
      run.body(~limits, Nv.Term.is_fun(v), Nv.Term.arity(v), v, ds, k, {==}, h)

def run.takes(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: R.True(Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))))) -> Calls(~limits, ds, k, 0n):
  %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Cf.core.of(Gh.bod(El.Book.get(ds, k)), k), Cf.get(ds, k)) : R.True(Pl.Info.takes(D.Info.made(~limits, _, ds), 0n))
  run.of(~limits, Gh.bod(El.Book.get(ds, k)), ds, k, (%Sg.sig.get(ds, k) : R.True(Pl.Sig.is_run(_)); h))

# What the code of an object knows
# --------------------------------

# what is known of the def k itself
type Own is Data:
  Own{k: List<&2, Word(8n)>, i: Fc.Info}

# what is known of the names js, and of more, and of the def itself
def Known.infos(~limits: Cfg.Limits, o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Nm.Trie<Fc.Info>:
  match o:
    case Some{Own{k, i}}:
      Nm.Trie.set(Fc.Info, k, Some{i}, Bd.Scope.infos(Bd.Scope.of(~limits, js, W.Defs.ifaces(~limits, ds))))
    case None{}:
      Bd.Scope.infos(Bd.Scope.of(~limits, js, W.Defs.ifaces(~limits, ds)))

def Own.is(~limits: Cfg.Limits, o: Maybe<&2, Own>, -ds: List<&2, Bk.Def>) -> Data:
  match o:
    case Some{Own{k, i}}:
      {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}
    case None{}:
      Unit

# all of it is true
def infos.ok(~limits: Cfg.Limits, o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, h: Own.is(~limits, o, ds), +k: List<&2, Word(8n)>) -> R.Info.part(Nm.Trie.get(Fc.Info, k, Known.infos(~limits, o, js, ds)), D.Info.of(~limits, ds, k)):
  match o:
    case Some{Own{+j, +i}}:
      {X.set.ok(~limits, j, i, Bd.Scope.infos(Bd.Scope.of(~limits, js, W.Defs.ifaces(~limits, ds))), ds, h, X.scope.ok(~limits, js, ds)) : X.True.of(~limits, Nm.Trie.set(Fc.Info, j, Some{i}, Bd.Scope.infos(Bd.Scope.of(~limits, js, W.Defs.ifaces(~limits, ds)))), ds)}(k)
    case None{}:
      {X.scope.ok(~limits, js, ds) : X.True.of(~limits, Bd.Scope.infos(Bd.Scope.of(~limits, js, W.Defs.ifaces(~limits, ds))), ds)}(k)

# Jumps
# -----

# a jump to f with n values may stand in an object with the blocks cs
def Lands(~limits: Cfg.Limits, -f: Nt.Fn, -n: Nat, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>) -> Data:
  N.Alt(R.True(Fs.Block.takes(Fl.Block.find(cs, f), n)),
    N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, k => R.P2({f == Nt.Fn.call(k) : Nt.Fn}, Calls(~limits, ds, k, n))>,
      N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, k => R.P3({f == Nt.Fn.tree(k) : Nt.Fn}, R.True(Nat.is_eq(n, 1n)), Is_fun(ds, k))>,
        R.P2({f == Nt.Fn.rt{Nu.n67()} : Nt.Fn}, R.True(Nat.is_eq(n, 3n))))))

# b is a frame that takes n values and the one that it waits for
def Block.waits(b: Maybe<&2, Fl.Block>, n: Nat) -> Bool:
  match b:
    case Some{Fl.Block{_, Fl.Way.frame{}, m, _}}: Nat.is_eq(m, 1n+n)
    case _: False{}

# the jumps and the frames of c may stand in an object with the blocks cs
def Code.land(~limits: Cfg.Limits, c: Fl.Code, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>) -> Data:
  match c:
    case Fl.Code.op{_, d}: Code.land(~limits, d, cs, ds)
    case Fl.Code.push{f, as, d}: R.P2(R.True(Block.waits(Fl.Block.find(cs, f), List.length(&2, Fl.Atom, as))), Code.land(~limits, d, cs, ds))
    case Fl.Code.open{_, d}: Code.land(~limits, d, cs, ds)
    case Fl.Code.split{_, _, d}: Code.land(~limits, d, cs, ds)
    case Fl.Code.unpair{_, d}: Code.land(~limits, d, cs, ds)
    case Fl.Code.pair{_, _, d}: Code.land(~limits, d, cs, ds)
    case Fl.Code.data{_, d}: Code.land(~limits, d, cs, ds)
    case Fl.Code.rfl{_, d}: Code.land(~limits, d, cs, ds)
    case Fl.Code.norm{_, d}: Code.land(~limits, d, cs, ds)
    case Fl.Code.mat{_, _, h, m}: R.P2(Code.land(~limits, h, cs, ds), Code.land(~limits, m, cs, ds))
    case Fl.Code.arm{_, _, _, h, o, m}: R.P3(Code.land(~limits, h, cs, ds), Code.land(~limits, o, cs, ds), Code.land(~limits, m, cs, ds))
    case Fl.Code.more{_, h, m}: R.P2(Code.land(~limits, h, cs, ds), Code.land(~limits, m, cs, ds))
    case Fl.Code.num{_, _, h, m}: R.P2(Code.land(~limits, h, cs, ds), Code.land(~limits, m, cs, ds))
    case Fl.Code.test{_, _, _, h, m}: R.P2(Code.land(~limits, h, cs, ds), Code.land(~limits, m, cs, ds))
    case Fl.Code.len{_, h, m}: R.P2(Code.land(~limits, h, cs, ds), Code.land(~limits, m, cs, ds))
    case Fl.Code.at{_, _, _, h, m}: R.P2(Code.land(~limits, h, cs, ds), Code.land(~limits, m, cs, ds))
    case Fl.Code.put{_, _, _, _, h, m}: R.P2(Code.land(~limits, h, cs, ds), Code.land(~limits, m, cs, ds))
    case Fl.Code.jump{f, as}: Lands(~limits, f, List.length(&2, Fl.Atom, as), cs, ds)
    case _: Unit

def Blocks.land(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Fl.Block{_, _, _, c}, rest}:
      R.P2(Code.land(~limits, c, cs, ds), Blocks.land(~limits, rest, cs, ds))

# Frames of the plain code
# ------------------------

def le.back(i: Nat, j: Nat, h: Ki.Le(1n+i, j)) -> Ki.Le(i, j):
  match i j:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+(+p) 0n: h
    case 1n+(+p) 1n+(+q): le.back(p, q, h)

def name.up(+h: Nt.Home, +i: Nat, +f: Nt.Fn, g: Sigma<&2, &2, Nat, j => R.P2({f == Nt.Home.fn(h, j) : Nt.Fn}, Ki.Le(1n+i, j))>) -> Sigma<&2, &2, Nat, j => R.P2({f == Nt.Home.fn(h, j) : Nt.Fn}, Ki.Le(i, j))>:
  (+j, (e, l)) = g
  (j, (e, le.back(i, j, l)))

# a frame of the blocks cs has a number from i on, when they have the numbers from i on
def has.name(cs: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, +n: Nat, +o: R.True(Fs.Blocks.are_of(cs, h, i)), g: Fr.Has(cs, f, n)) -> Sigma<&2, &2, Nat, j => R.P2({f == Nt.Home.fn(h, j) : Nt.Fn}, Ki.Le(i, j))>:
  match cs g:
    case Nil{} x: Empty.absurd(Sigma<&2, &2, Nat, j => R.P2({f == Nt.Home.fn(h, j) : Nt.Fn}, Ki.Le(i, j))>, x)
    case Con{Fl.Block{+b, Fl.Way.frame{}, +m, +c}, +rest} Inl{x}:
      (e, _) = x
      (i, (Equal.trans(Nt.Fn, f, b, Nt.Home.fn(h, i), e, Same.fn.eq(b, Nt.Home.fn(h, i), K.and.l(Nt.Fn.is_eq(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o))), Ki.le.refl(i)))
    case Con{Fl.Block{+b, Fl.Way.run{}, +m, +c}, +rest} Inl{x}: Empty.absurd(Sigma<&2, &2, Nat, j => R.P2({f == Nt.Home.fn(h, j) : Nt.Fn}, Ki.Le(i, j))>, x)
    case Con{Fl.Block{+b, Fl.Way.exp{}, +m, +c}, +rest} Inl{x}: Empty.absurd(Sigma<&2, &2, Nat, j => R.P2({f == Nt.Home.fn(h, j) : Nt.Fn}, Ki.Le(i, j))>, x)
    case Con{Fl.Block{+b, Fl.Way.fun{+d}, +m, +c}, +rest} Inl{x}: Empty.absurd(Sigma<&2, &2, Nat, j => R.P2({f == Nt.Home.fn(h, j) : Nt.Fn}, Ki.Le(i, j))>, x)
    case Con{+b, +rest} Inr{x}: name.up(h, i, f, has.name(rest, h, 1n+i, f, n, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o), x))

def waits.head(+b: Fl.Block, +rest: List<&2, Fl.Block>, +f: Nt.Fn, +n: Nat, x: Fr.At(b, f, n)) -> R.True(Block.waits(Fl.Block.find(Con{b, rest}, f), n)):
  match b:
    case Fl.Block{+g, Fl.Way.frame{}, +m, +c}:
      (e, k) = x
      %Equal.sym(Nt.Fn, f, g, e) : R.True(Block.waits(Fl.Block.find(Con{Fl.Block{g, Fl.Way.frame{}, m, c}, rest}, _), n))
      %Equal.sym(Bool, Nt.Fn.is_eq(g, g), True{}, Same.fn.refl(g)) : R.True(Block.waits(Fl.Block.find.if(_, Fl.Block{g, Fl.Way.frame{}, m, c}, u => Fl.Block.find(rest, g)), n))
      %Equal.sym(Nat, m, 1n+n, k) : R.True(Nat.is_eq(_, 1n+n))
      Wk.eq.refl(1n+n)
    case Fl.Block{+g, Fl.Way.run{}, +m, +c}: Empty.absurd(R.True(Block.waits(Fl.Block.find(Con{Fl.Block{g, Fl.Way.run{}, m, c}, rest}, f), n)), x)
    case Fl.Block{+g, Fl.Way.exp{}, +m, +c}: Empty.absurd(R.True(Block.waits(Fl.Block.find(Con{Fl.Block{g, Fl.Way.exp{}, m, c}, rest}, f), n)), x)
    case Fl.Block{+g, Fl.Way.fun{+d}, +m, +c}: Empty.absurd(R.True(Block.waits(Fl.Block.find(Con{Fl.Block{g, Fl.Way.fun{d}, m, c}, rest}, f), n)), x)

def waits.next(+b: Fl.Block, +rest: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, +n: Nat, o: R.True(Fl.Block.is_at(b, Nt.Home.fn(h, i))), g: Sigma<&2, &2, Nat, j => R.P2({f == Nt.Home.fn(h, j) : Nt.Fn}, Ki.Le(1n+i, j))>, x: R.True(Block.waits(Fl.Block.find(rest, f), n))) ->
  R.True(Block.waits(Fl.Block.find(Con{b, rest}, f), n)):
  (+j, (e, l)) = g
  %Equal.sym(Bool, Fl.Block.is_at(b, f), False{}, Equal.trans(Bool, Fl.Block.is_at(b, f), Nt.Fn.is_eq(Nt.Home.fn(h, i), f), False{}, P.at.name(b, Nt.Home.fn(h, i), f, o),
    (%Equal.sym(Nt.Fn, f, Nt.Home.fn(h, j), e) : {Nt.Fn.is_eq(Nt.Home.fn(h, i), _) == False{} : Bool}; L.home.other(h, i, j, L.eq.less(i, j, l))))) : R.True(Block.waits(Fl.Block.find.if(_, b, u => Fl.Block.find(rest, f)), n))
  x

# the blocks have different names, so the block of a frame is the one that its name finds
def has.waits(cs: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, +n: Nat, +o: R.True(Fs.Blocks.are_of(cs, h, i)), g: Fr.Has(cs, f, n)) -> R.True(Block.waits(Fl.Block.find(cs, f), n)):
  match cs g:
    case Nil{} x: Empty.absurd(R.True(Block.waits(Fl.Block.find(Nil{}, f), n)), x)
    case Con{+b, +rest} Inl{x}: waits.head(b, rest, f, n, x)
    case Con{+b, +rest} Inr{+x}:
      +q = K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o)
      waits.next(b, rest, h, i, f, n, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o), has.name(rest, h, 1n+i, f, n, q, x), has.waits(rest, h, 1n+i, f, n, q, x))

# The plain code
# --------------

# a def that is no function: its calls give nothing
def zero.takes(~limits: Cfg.Limits, n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, e: R.True(Bool.and(Nat.is_eq(n, 0n), Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)))))) -> Calls(~limits, ds, k, n):
  match n:
    case 0n:
      run.takes(~limits, ds, k, e)
    case 1n+(+p):
      K.ff(Calls(~limits, ds, k, 1n+p), e)

def call.of(~limits: Cfg.Limits, a: Bool, b: Bool, +n: Nat, +k: List<&2, Word(8n)>, -cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(~limits, o, ds), ea: {Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.call(k)), n) == a : Bool},
  eb: {Pl.Info.takes(Nm.Trie.get(Fc.Info, k, Known.infos(~limits, o, js, ds)), n) == b : Bool}, e: R.True(Bool.or(a, Bool.or(Bool.and(b, Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)))), Bool.and(Nat.is_eq(n, 0n), Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)))))))) ->
  Lands(~limits, Nt.Fn.call(k), n, cs, ds):
  match a b:
    case True{} _:
      (True{}, ea)
    case False{} True{}:
      (False{}, (True{}, (k, ({==}, part.takes(Nm.Trie.get(Fc.Info, k, Known.infos(~limits, o, js, ds)), D.Info.of(~limits, ds, k), n, infos.ok(~limits, o, js, ds, h, k), eb)))))
    case False{} False{}:
      (False{}, (True{}, (k, ({==}, zero.takes(~limits, n, ds, k, e)))))

def rt.none(k: Nat, +s: Nat, +n: Nat, +cs: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +inf: Nm.Trie<Fc.Info>) -> Bool:
  match k:
    case 0n: True{}
    case 1n+j: Bool.and(Bool.not(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{s}, n}, cs, sg, inf)), rt.none(j, 1n+s, n, cs, sg, inf))

def rt.only_hit(k: Nat, u: Nat, +s: Nat, +n: Nat, +cs: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +inf: Nm.Trie<Fc.Info>, -G: Nat -> Type,
  h: R.True(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{Nat.add(s, u)}, n}, cs, sg, inf)),
  e_lo: R.True(rt.none(k, s, n, cs, sg, inf)),
  e_hi: @+v: Nat -> {Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{Nat.add(s, Nat.add(1n+k, v))}, n}, cs, sg, inf) == False{} : Bool},
  hit: R.True(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{Nat.add(s, k)}, n}, cs, sg, inf)) -> G(Nat.add(s, k))) -> G(Nat.add(s, u)):
  match k u:
    case 0n 0n: hit(h)
    case 0n 1n+(+v):
      +e1 = e_hi(v)
      K.ff(G(Nat.add(s, 1n+v)), Equal.trans(Bool, False{}, Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{Nat.add(s, 1n+v)}, n}, cs, sg, inf), True{}, Equal.sym(Bool, Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{Nat.add(s, 1n+v)}, n}, cs, sg, inf), False{}, e1), h))
    case 1n+(+j) 0n:
      +h0 = {(%Wk.add.zero(s) : R.True(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{_}, n}, cs, sg, inf)); h) : R.True(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{s}, n}, cs, sg, inf))}
      K.ft(G(Nat.add(s, 0n)), Equal.trans(Bool, True{}, Bool.not(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{s}, n}, cs, sg, inf)), False{},
        Equal.sym(Bool, Bool.not(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{s}, n}, cs, sg, inf)), True{}, K.and.l(Bool.not(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{s}, n}, cs, sg, inf)), rt.none(j, 1n+s, n, cs, sg, inf), e_lo)),
        Equal.cong(Bool, Bool, b => Bool.not(b), Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{s}, n}, cs, sg, inf), True{}, h0)))
    case 1n+(+j) 1n+(+v):
      %Equal.sym(Nat, Nat.add(s, 1n+v), Nat.add(1n+s, v), Wk.add.succ(s, v)) : G(_)
      rt.only_hit(j, v, 1n+s, n, cs, sg, inf, G,
        (%Wk.add.succ(s, v) : R.True(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{_}, n}, cs, sg, inf)); h),
        K.and.r(Bool.not(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{s}, n}, cs, sg, inf)), rt.none(j, 1n+s, n, cs, sg, inf), e_lo),
        w => (%Wk.add.succ(s, Nat.add(1n+j, w)) : {Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{_}, n}, cs, sg, inf) == False{} : Bool}; e_hi(w)),
        hk => (%Wk.add.succ(s, j) : G(_); hit((%Equal.sym(Nat, Nat.add(s, 1n+j), Nat.add(1n+s, j), Wk.add.succ(s, j)) : R.True(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{_}, n}, cs, sg, inf)); hk))))

# a jump of the plain code
def plain.jump(~limits: Cfg.Limits, f: Nt.Fn, +n: Nat, +cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(~limits, o, ds), +e: R.True(Pl.Jump.is_known(Pl.Jump{f, n}, cs, Nv.Sigs.of(ds), Known.infos(~limits, o, js, ds)))) -> Lands(~limits, f, n, cs, ds):
  match f:
    case Nt.Fn.def{Nt.Side.call{}, +k, 0n}:
      call.of(~limits, Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.call(k)), n), Pl.Info.takes(Nm.Trie.get(Fc.Info, k, Known.infos(~limits, o, js, ds)), n), n, k, cs, ds, o, js, h, {==}, {==}, e)
    case Nt.Fn.def{Nt.Side.call{}, +k, 1n+_}: (True{}, e)
    case Nt.Fn.def{Nt.Side.tree{}, +k, 0n}:
      (False{}, (False{}, (True{}, (k, ({==}, (K.and.l(Nat.is_eq(n, 1n), Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))), e), K.and.r(Nat.is_eq(n, 1n), Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))), e)))))))
    case Nt.Fn.def{Nt.Side.tree{}, +k, 1n+_}: (True{}, e)
    case Nt.Fn.def{Nt.Side.value{}, +k, 0n}: (True{}, e)
    case Nt.Fn.def{Nt.Side.value{}, +k, 1n+_}: (True{}, e)
    case Nt.Fn.rt{+u}:
      rt.only_hit(Nu.n67(), u, 0n, n, cs, Nv.Sigs.of(ds), Known.infos(~limits, o, js, ds), x => Lands(~limits, Nt.Fn.rt{x}, n, cs, ds), e, {==}, _ => {==}, e67 => (False{}, (False{}, (False{}, ({==}, e67)))))

# All jumps of the plain code
# ---------------------------

# the jumps js2 are known, in an object with the blocks cs
def Told(~limits: Cfg.Limits, -j2: List<&2, Pl.Jump>, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>, -o: Maybe<&2, Own>, -js: List<&2, List<&2, Word(8n)>>) -> Data:
  R.True(Pl.Jumps.are_known(j2, cs, Nv.Sigs.of(ds), Known.infos(~limits, o, js, ds)))

def pair.up(-A: Data, -B: Data, -C: Data, a: A, p: R.P2(B, C)) -> R.P2(R.P2(A, B), C):
  (b, c) = p
  ((a, b), c)

def two.of(-A: Data, -B: Data, -C: Data, -T: Data, h: R.P2(A, T), k: T -> R.P2(B, C)) -> R.P2(R.P2(A, B), C):
  (a, t) = h
  pair.up(A, B, C, a, k(t))

def plain.code(~limits: Cfg.Limits, c: Fl.Code, +r: List<&2, Pl.Jump>, +cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(~limits, o, ds), +e: Told(~limits, Pl.Code.jumps(c, r), cs, ds, o, js), +g: Nt.Home, +nm: R.True(Fs.Blocks.are_of(cs, g, 0n)), q: Fr.Frs(c, cs)) -> R.P2(Code.land(~limits, c, cs, ds), Told(~limits, r, cs, ds, o, js)):
  match c:
    case Fl.Code.op{_, +d}: plain.code(~limits, d, r, cs, ds, o, js, h, e, g, nm, q)
    case Fl.Code.push{+f, +as, +d}:
      (q1, q2) = q
      pair.up(R.True(Block.waits(Fl.Block.find(cs, f), List.length(&2, Fl.Atom, as))), Code.land(~limits, d, cs, ds), Told(~limits, r, cs, ds, o, js), has.waits(cs, g, 0n, f, List.length(&2, Fl.Atom, as), nm, q1), plain.code(~limits, d, r, cs, ds, o, js, h, e, g, nm, q2))
    case Fl.Code.open{_, +d}: plain.code(~limits, d, r, cs, ds, o, js, h, e, g, nm, q)
    case Fl.Code.split{_, _, +d}: plain.code(~limits, d, r, cs, ds, o, js, h, e, g, nm, q)
    case Fl.Code.unpair{_, +d}: plain.code(~limits, d, r, cs, ds, o, js, h, e, g, nm, q)
    case Fl.Code.pair{_, _, +d}: plain.code(~limits, d, r, cs, ds, o, js, h, e, g, nm, q)
    case Fl.Code.data{_, +d}: plain.code(~limits, d, r, cs, ds, o, js, h, e, g, nm, q)
    case Fl.Code.rfl{_, +d}: plain.code(~limits, d, r, cs, ds, o, js, h, e, g, nm, q)
    case Fl.Code.norm{_, +d}: plain.code(~limits, d, r, cs, ds, o, js, h, e, g, nm, q)
    case Fl.Code.mat{_, _, +a, +b}:
      (q1, q2) = q
      two.of(Code.land(~limits, a, cs, ds), Code.land(~limits, b, cs, ds), Told(~limits, r, cs, ds, o, js), Told(~limits, Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(~limits, a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e, g, nm, q1), z => plain.code(~limits, b, r, cs, ds, o, js, h, z, g, nm, q2))
    case Fl.Code.more{_, +a, +b}:
      (q1, q2) = q
      two.of(Code.land(~limits, a, cs, ds), Code.land(~limits, b, cs, ds), Told(~limits, r, cs, ds, o, js), Told(~limits, Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(~limits, a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e, g, nm, q1), z => plain.code(~limits, b, r, cs, ds, o, js, h, z, g, nm, q2))
    case Fl.Code.num{_, _, +a, +b}:
      (q1, q2) = q
      two.of(Code.land(~limits, a, cs, ds), Code.land(~limits, b, cs, ds), Told(~limits, r, cs, ds, o, js), Told(~limits, Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(~limits, a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e, g, nm, q1), z => plain.code(~limits, b, r, cs, ds, o, js, h, z, g, nm, q2))
    case Fl.Code.test{_, _, _, +a, +b}:
      (q1, q2) = q
      two.of(Code.land(~limits, a, cs, ds), Code.land(~limits, b, cs, ds), Told(~limits, r, cs, ds, o, js), Told(~limits, Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(~limits, a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e, g, nm, q1), z => plain.code(~limits, b, r, cs, ds, o, js, h, z, g, nm, q2))
    case Fl.Code.len{_, +a, +b}:
      (q1, q2) = q
      two.of(Code.land(~limits, a, cs, ds), Code.land(~limits, b, cs, ds), Told(~limits, r, cs, ds, o, js), Told(~limits, Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(~limits, a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e, g, nm, q1), z => plain.code(~limits, b, r, cs, ds, o, js, h, z, g, nm, q2))
    case Fl.Code.at{_, _, _, +a, +b}:
      (q1, q2) = q
      two.of(Code.land(~limits, a, cs, ds), Code.land(~limits, b, cs, ds), Told(~limits, r, cs, ds, o, js), Told(~limits, Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(~limits, a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e, g, nm, q1), z => plain.code(~limits, b, r, cs, ds, o, js, h, z, g, nm, q2))
    case Fl.Code.put{_, _, _, _, +a, +b}:
      (q1, q2) = q
      two.of(Code.land(~limits, a, cs, ds), Code.land(~limits, b, cs, ds), Told(~limits, r, cs, ds, o, js), Told(~limits, Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(~limits, a, Pl.Code.jumps(b, r), cs, ds, o, js, h, e, g, nm, q1), z => plain.code(~limits, b, r, cs, ds, o, js, h, z, g, nm, q2))
    case Fl.Code.arm{_, _, _, +a, +l, +b}:
      (q1, (q2, q3)) = q
      two.of(Code.land(~limits, a, cs, ds), R.P2(Code.land(~limits, l, cs, ds), Code.land(~limits, b, cs, ds)), Told(~limits, r, cs, ds, o, js), Told(~limits, Pl.Code.jumps(l, Pl.Code.jumps(b, r)), cs, ds, o, js), plain.code(~limits, a, Pl.Code.jumps(l, Pl.Code.jumps(b, r)), cs, ds, o, js, h, e, g, nm, q1),
        y => two.of(Code.land(~limits, l, cs, ds), Code.land(~limits, b, cs, ds), Told(~limits, r, cs, ds, o, js), Told(~limits, Pl.Code.jumps(b, r), cs, ds, o, js), plain.code(~limits, l, Pl.Code.jumps(b, r), cs, ds, o, js, h, y, g, nm, q2), z => plain.code(~limits, b, r, cs, ds, o, js, h, z, g, nm, q3)))
    case Fl.Code.jump{+f, +as}:
      (plain.jump(~limits, f, List.length(&2, Fl.Atom, as), cs, ds, o, js, h, K.and.l(Pl.Jump.is_known(Pl.Jump{f, List.length(&2, Fl.Atom, as)}, cs, Nv.Sigs.of(ds), Known.infos(~limits, o, js, ds)), Pl.Jumps.are_known(r, cs, Nv.Sigs.of(ds), Known.infos(~limits, o, js, ds)), e)),
        K.and.r(Pl.Jump.is_known(Pl.Jump{f, List.length(&2, Fl.Atom, as)}, cs, Nv.Sigs.of(ds), Known.infos(~limits, o, js, ds)), Pl.Jumps.are_known(r, cs, Nv.Sigs.of(ds), Known.infos(~limits, o, js, ds)), e))
    case Fl.Code.ret{_}: (Unit{}, e)
    case Fl.Code.eval{_}: (Unit{}, e)
    case Fl.Code.app{_, _, _}: (Unit{}, e)
    case Fl.Code.apply{_, _, _}: (Unit{}, e)
    case Fl.Code.min{_, _}: (Unit{}, e)
    case Fl.Code.stuck{}: (Unit{}, e)

def plain.blocks(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, +cs: List<&2, Fl.Block>, +ds: List<&2, Bk.Def>, +o: Maybe<&2, Own>, +js: List<&2, List<&2, Word(8n)>>, +h: Own.is(~limits, o, ds), e: Told(~limits, Pl.Blocks.jumps(bs), cs, ds, o, js), +g: Nt.Home, +nm: R.True(Fs.Blocks.are_of(cs, g, 0n)), q: Fr.Every(bs, cs)) -> Blocks.land(~limits, bs, cs, ds):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      (q1, q2) = q
      Ki.p2.use(Code.land(~limits, c, cs, ds), Told(~limits, Pl.Blocks.jumps(rest), cs, ds, o, js), Blocks.land(~limits, Con{Fl.Block{Nt.Fn.rt{0n}, Fl.Way.run{}, 0n, c}, rest}, cs, ds), plain.code(~limits, c, Pl.Blocks.jumps(rest), cs, ds, o, js, h, e, g, nm, q1),
        a => z => (a, plain.blocks(~limits, rest, cs, ds, o, js, h, z, g, nm, q2)))
