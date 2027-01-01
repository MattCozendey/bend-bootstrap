# Naive: a term as a raw value
# ============================
#
# The raw code of a term gives the term as it is: no redex of it runs.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./calm.bend as Ca
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./pend.bend as Pd
import ./raw.bend as Rw
import ./const.bend as Co
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz
import ./words.bend as Wd
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./state.bend as S
import ./sigs.bend as Sg
import ./kwb.bend as Kb

def thk.k(+o: Nv.Out, -kd: List<&2, Cd.Def>, +E: Cd.Val, +fs: List<&2, Cd.Frame>, h: Co.RT(o)) -> Ca.Kv(kd, N.St(N.rw(o), P.en1(E), fs), Cd.Val.exp{Nv.Out.code(o), P.en1(E)}, fs):
  %h : Ca.Kv(kd, N.St(_, P.en1(E), fs), Cd.Val.exp{Nv.Out.code(o), P.en1(E)}, fs)
  ((1n, {==}), (1n, ({==}, ({==}, {==}))))

# The raw run
# -----------

# the raw code of u starts
def RS(+ds: List<&2, Bk.Def>, u: Bk.Term, +es: Gh.G, fs: List<&2, Cd.Frame>) -> Cd.Step:
  +o = Pd.OU(Nv.Sigs.of(ds), u, es, None{}, Nil{})
  N.St(N.rw(o), P.en1(P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es))), fs)

def RV(+ds: List<&2, Bk.Def>, u: Bk.Term, +es: Gh.G, fs: List<&2, Cd.Frame>) -> Data:
  Ca.Kv(Nv.Book.code(ds), RS(ds, u, es, fs), Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), fs)

# the words that the term u gives room for, on the frames fs
def RB(+u: Bk.Term, +es: Gh.G, +fs: List<&2, Cd.Frame>) -> Nat:
  Nat.add(Nat.mul(5n, Sz.sz(El.Term.subst(u, Gh.te(es), 0n))), Nat.mul(2n, Bd.Fw(fs)))

def RK(+ds: List<&2, Bk.Def>, +u: Bk.Term, +es: Gh.G, +fs: List<&2, Cd.Frame>) -> Data:
  Pk.KB(Nv.Book.code(ds), RS(ds, u, es, fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), fs), RB(u, es, fs))

def var.go(t: Maybe<&2, Bool>, +ds: List<&2, Bk.Def>, +i: Nat, +es: Gh.G, +fs: List<&2, Cd.Frame>, +e: {List.get(&2, Bool, Gh.tns(es), i) == t : Maybe<&2, Bool>}) ->
  Ca.Kv(Nv.Book.code(ds), N.St(N.rw(Nv.Var.out(i, t)), P.en1(P.pick(N.ms(Nv.Var.out(i, t)), Gh.val(Nv.Sigs.of(ds), es))), fs), Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), fs):
  match t:
    case Some{False{}}:
      %Equal.sym(Cd.Val, P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.con{P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.nil{}}, P.pick.one(i, Gh.val(Nv.Sigs.of(ds), es))) :
        Ca.Kv(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(_), fs), Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), fs)
      %Equal.sym(Cd.Val, Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Gh.ng.val(es, i, Nv.Sigs.of(ds))) :
        Ca.Kv(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(Cd.Val.con{P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.nil{}}), fs), _, fs)
      ((1n, {==}), (1n, ({==}, ({==}, {==}))))
    case Some{True{}}:
      %Equal.sym(Cd.Val, P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.con{P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.nil{}}, P.pick.one(i, Gh.val(Nv.Sigs.of(ds), es))) :
        Ca.Kv(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(_), fs), Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), fs)
      %Equal.sym(Cd.Val, Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Gh.ng.val(es, i, Nv.Sigs.of(ds))) :
        Ca.Kv(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(Cd.Val.con{P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.nil{}}), fs), _, fs)
      ((1n, {==}), (1n, ({==}, ({==}, {==}))))
    case None{}:
      %Kb.argv.bad(es, i, Nv.Sigs.of(ds), Gh.ng.none(es, i, e)) : Ca.Kv(Nv.Book.code(ds), N.St(Cd.Code.ret{Cd.Atom.bad{}}, P.en1(Cd.Val.nil{}), fs), _, fs)
      ((0n, {==}), (0n, ({==}, ({==}, {==}))))

# the value of a function's name
def glo.k(-kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, -E: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +h: {Cd.Val.glo(Cd.Def.find(kd, k)) == Some{v} : Maybe<&2, Cd.Val>}) ->
  Ca.Kv(kd, N.St(Cd.Code.ret{Cd.Atom.glo{k}}, E, fs), v, fs):
  ((0n, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.glo(Cd.Def.find(kd, k)), Some{v}, h) :
      {K.At.add(Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(fs))}, K.At{Cd.Step.with(_, x => Cd.Step.ret(x, fs)), 0n}) == K.At{Cd.Step.ret(v, fs), K.rw(v, fs)} : K.At}; {==})),
    (0n, ({==}, ({==}, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.glo(Cd.Def.find(kd, k)), Some{v}, h) : {Cd.Step.with(_, x => Cd.Step.ret(x, fs)) == Cd.Step.ret(v, fs) : Cd.Step}; {==})))))

def sig.at(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -m: Maybe<Bk.Term>, e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}) -> {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Sg.sgm(m) : Maybe<&2, Nv.Sig>}:
  %e : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Sg.sgm(_) : Maybe<&2, Nv.Sig>}
  Sg.sig.get(ds, k)

def ref.k.f(n: Maybe<&2, Nat>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -es: Gh.G, +fs: List<&2, Cd.Frame>,
  h: {Cd.Val.glo(Cd.Def.find(Nv.Book.code(ds), k)) == Some{Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}) ->
  Ca.Kv(Nv.Book.code(ds), N.St(N.rw(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n)})), P.en1(P.pick(N.ms(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n)})), Gh.val(Nv.Sigs.of(ds), es))), fs), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), fs):
  match n:
    case Some{1n+_}:
      glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), fs, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), h)
    case Some{0n}:
      glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), fs, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), h)
    case None{}:
      glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), fs, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), h)

def ref.k.v(tk: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +es: Gh.G, +fs: List<&2, Cd.Frame>, +e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: {Nv.Term.is_fun(v) == tk : Bool}) -> RV(ds, Bk.Term.Ref{k}, es, fs):
  match tk:
    case False{}:
      +o = Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es, None{}, Nil{})
      %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v}, e) : Ca.Kv(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Gh.val(Nv.Sigs.of(ds), Rw.rawr(_, k, es)), fs)
      %Equal.sym(Bool, Nv.Term.is_fun(v), False{}, ht) : Ca.Kv(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Gh.val(Nv.Sigs.of(ds), Rw.rawf(_, v, k, es)), fs)
      thk.k(o, Nv.Book.code(ds), P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es)), fs,
        (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Some{v}), sig.at(ds, k, Some{v}, e)) : Co.RT(Nv.Ref.out(k, _));
          (%Equal.sym(Bool, Nv.Term.is_fun(v), False{}, ht) : Co.RT(Nv.Ref.out(k, Some{Nv.Sig.of(_, Nv.Term.arity(v))})); {==} : Co.RT(Nv.Ref.out(k, Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))})))
          : Co.RT(o)))
    case True{}:
      %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v}, e) : Ca.Kv(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Gh.val(Nv.Sigs.of(ds), Rw.rawr(_, k, es)), fs)
      %Equal.sym(Bool, Nv.Term.is_fun(v), True{}, ht) : Ca.Kv(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Gh.val(Nv.Sigs.of(ds), Rw.rawf(_, v, k, es)), fs)
      %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Some{v}), sig.at(ds, k, Some{v}, e)) :
        Ca.Kv(Nv.Book.code(ds), N.St(N.rw(Nv.Ref.out(k, _)), P.en1(P.pick(N.ms(Nv.Ref.out(k, _)), Gh.val(Nv.Sigs.of(ds), es))), fs), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), fs)
      %Equal.sym(Bool, Nv.Term.is_fun(v), True{}, ht) :
        Ca.Kv(Nv.Book.code(ds), N.St(N.rw(Nv.Ref.out(k, Some{Nv.Sig.of(_, Nv.Term.arity(v))})), P.en1(P.pick(N.ms(Nv.Ref.out(k, Some{Nv.Sig.of(_, Nv.Term.arity(v))})), Gh.val(Nv.Sigs.of(ds), es))), fs), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), fs)
      ref.k.f(Nv.Term.arity(v), ds, k, v, es, fs, Sg.glo.val(ds, k, v, e, ht))

def ref.k(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}) -> RV(ds, Bk.Term.Ref{k}, es, fs):
  match m:
    case Some{+v}:
      ref.k.v(Nv.Term.is_fun(v), ds, k, v, es, fs, e, {==})
    case None{}:
      +o = Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es, None{}, Nil{})
      %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), None{}, e) : Ca.Kv(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Gh.val(Nv.Sigs.of(ds), Rw.rawr(_, k, es)), fs)
      thk.k(o, Nv.Book.code(ds), P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es)), fs,
        (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), None{}, sig.at(ds, k, None{}, e)) : Co.RT(Nv.Ref.out(k, _)); {==} : Co.RT(o)))

# the raw value of u, at the end of a block
def raw.vb(+u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +hs: Gh.we(es, ds)) -> Wd.Vb(Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), El.Term.subst(u, Gh.te(es), 0n)):
  %Rw.raw.tm(u, ds, es) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), _)
  Wd.val(Rw.RAW(ds, u, es), ds, Nv.Sigs.of(ds), Rw.raw.wf(u, ds, es, hs))

def end.b(+v: Cd.Val, +t: Bk.Term, +fs: List<&2, Cd.Frame>, h: Wd.Vb(v, t)) -> Pk.Hw(K.rw(v, fs), Nat.add(Nat.mul(5n, Sz.sz(t)), Nat.mul(2n, Bd.Fw(fs)))):
  Li.lin([Wd.w(v), Sz.sz(t), Bd.Fw(fs)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, {==}, (h, {==}))

def raw.kv(+u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +hs: Gh.we(es, ds), k: RV(ds, u, es, fs)) -> RK(ds, u, es, fs):
  Pk.kb.kv(Nv.Book.code(ds), RS(ds, u, es, fs), Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), fs, RB(u, es, fs), Ca.kv.path(Nv.Book.code(ds), RS(ds, u, es, fs), Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), fs, k), end.b(Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), El.Term.subst(u, Gh.te(es), 0n), fs, raw.vb(u, ds, es, hs)))

def lit.at(+kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, +x: Cd.Val, -v: Cd.Val, +B: Nat, h: K.P2({v == x : Cd.Val}, Li.Le(Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), B))) -> Pk.KB(kd, N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), fs), Cd.Step.ret(v, fs), B):
  (h1, h2) = h
  %Equal.sym(Cd.Val, v, x, h1) : Pk.KB(kd, N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), fs), Cd.Step.ret(_, fs), B)
  Pk.kb.mono(kd, N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), fs), Cd.Step.ret(x, fs), Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), B, h2, Co.lit.k(x, kd, P.en1(Cd.Val.nil{}), fs))

# a pair: its first component, then its second
def tup.k.of(c: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, -ca: Cd.Code, +ra: Cd.Code, +sb: List<&2, Bool>, -cb: Cd.Code, +rb: Cd.Code, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +va: Cd.Val, +vb: Cd.Val, +B: Nat,
  hc: @+x: Cd.Val -> @e: {c == Some{x} : Maybe<&2, Cd.Val>} -> K.P2({Cd.Val.tup{q, va, vb} == x : Cd.Val}, Li.Le(Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), B)), hz: Pk.Hw(K.rw(Cd.Val.tup{q, va, vb}, fs), B),
  ha: Pk.KB(kd, N.St(ra, P.en1(P.pick(sa, vs)), Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), rb), P.en1(P.pick(sb, vs))}, fs}), Cd.Step.ret(va, Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), rb), P.en1(P.pick(sb, vs))}, fs}), B),
  hb: Pk.KB(kd, N.St(rb, P.en1(P.pick(sb, vs)), Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs}), Cd.Step.ret(vb, Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs}), B)) ->
  Pk.KB(kd, N.St(N.rw(Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb)), P.en1(P.pick(N.ms(Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb)), vs)), fs), Cd.Step.ret(Cd.Val.tup{q, va, vb}, fs), B):
  match c:
    case Some{+x}:
      lit.at(kd, fs, x, Cd.Val.tup{q, va, vb}, B, hc(x, {==}))
    case None{}:
      +f = Nv.Code.then(Cd.Code.pair_b(q), rb)
      +F1 = {Con{Cd.Frame{f, P.en1(P.pick(sb, vs))}, fs} : List<&2, Cd.Frame>}
      +F2 = {Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs} : List<&2, Cd.Frame>}
      +s0 = N.St(Nv.Code.wait(sb, sa, f, ra), P.en1(P.pick(Nv.Mask.or(sa, sb), vs)), fs)
      +s1 = N.St(ra, P.en1(P.pick(sa, vs)), F1)
      +s2 = Cd.Step.ret(va, F1)
      +s3 = N.St(rb, P.en1(P.pick(sb, vs)), F2)
      +s4 = Cd.Step.ret(vb, F2)
      +s5 = Cd.Step.ret(Cd.Val.tup{q, va, vb}, fs)
      Pk.kb.pre(kd, s0, s1, s5, B, K.kr.of1(kd, s0, s1, P.wait.run2(sb, sa, f, ra, kd, vs, fs)), Pk.kb.trans(kd, s1, s2, s5, B, ha, Pk.kb.pre(kd, s2, s3, s5, B, (2n, {==}), Pk.kb.trans(kd, s3, s4, s5, B, hb, (K.rw(Cd.Val.tup{q, va, vb}, fs), (1n, {==}), hz)))))

def tup.k(oa: Nv.Out, ob: Nv.Out, +q: Bk.Quan, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +va: Cd.Val, +vb: Cd.Val, +B: Nat,
  hc: @+x: Cd.Val -> @e: {Nv.Tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))) == Some{x} : Maybe<&2, Cd.Val>} -> K.P2({Cd.Val.tup{q, va, vb} == x : Cd.Val}, Li.Le(Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), B)), hz: Pk.Hw(K.rw(Cd.Val.tup{q, va, vb}, fs), B),
  ha: Pk.KB(kd, N.St(N.rw(oa), P.en1(P.pick(N.ms(oa), vs)), Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(ob)), P.en1(P.pick(N.ms(ob), vs))}, fs}), Cd.Step.ret(va, Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(ob)), P.en1(P.pick(N.ms(ob), vs))}, fs}), B),
  hb: Pk.KB(kd, N.St(N.rw(ob), P.en1(P.pick(N.ms(ob), vs)), Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs}), Cd.Step.ret(vb, Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs}), B)) ->
  Pk.KB(kd, N.St(N.rw(Nv.Tup.out(q, oa, ob)), P.en1(P.pick(N.ms(Nv.Tup.out(q, oa, ob)), vs)), fs), Cd.Step.ret(Cd.Val.tup{q, va, vb}, fs), B):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      tup.k.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, kd, vs, fs, va, vb, B, hc, hz, ha, hb)

# the bounds of a pair
def tup.ba(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +hs: Gh.we(es, ds)) ->
  Li.Le(RB(a, es, Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{}))), P.en1(P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)))}, fs}), RB(Bk.Term.Tup{q, a, b}, es, fs)):
  Li.lin([Wd.ew(S.xe(S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es))), Sz.sz(El.Term.subst(a, Gh.te(es), 0n)), Sz.sz(El.Term.subst(b, Gh.te(es), 0n)), Bd.Fw(fs)], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, {==}, (Bd.xe.b(b, es, Nv.Sigs.of(ds), Wd.env(es, ds, Nv.Sigs.of(ds), hs)), {==}))

def tup.bb(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +hs: Gh.we(es, ds)) ->
  Li.Le(RB(b, es, Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, a, es)))}, fs}), RB(Bk.Term.Tup{q, a, b}, es, fs)):
  +va = Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, a, es))
  Li.lin([Wd.ew(P.en1(va)), Sz.sz(El.Term.subst(a, Gh.te(es), 0n)), Sz.sz(El.Term.subst(b, Gh.te(es), 0n)), Bd.Fw(fs)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{2n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, {==}, (Bd.one.b(va, El.Term.subst(a, Gh.te(es), 0n), raw.vb(a, ds, es, hs)), {==}))

def tup.be(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, -n: Nat, h: Li.Le(n, Sz.sz(Gh.tm(Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)})))) -> Li.Le(n, 1n+Nat.add(Sz.sz(El.Term.subst(a, Gh.te(es), 0n)), Sz.sz(El.Term.subst(b, Gh.te(es), 0n)))):
  %Rw.raw.tm(a, ds, es) : Li.Le(n, 1n+Nat.add(Sz.sz(_), Sz.sz(El.Term.subst(b, Gh.te(es), 0n))))
  %Rw.raw.tm(b, ds, es) : Li.Le(n, 1n+Nat.add(Sz.sz(Gh.tm(Rw.RAW(ds, a, es))), Sz.sz(_)))
  h

def tup.bd(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +n: Nat, h: Li.Le(n, Sz.sz(Gh.tm(Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)})))) -> Li.Le(Nat.add(Nat.mul(5n, n), Nat.mul(2n, Bd.Fw(fs))), RB(Bk.Term.Tup{q, a, b}, es, fs)):
  +sa = Sz.sz(El.Term.subst(a, Gh.te(es), 0n))
  +sb = Sz.sz(El.Term.subst(b, Gh.te(es), 0n))
  Li.lin([n, sa, sb, Bd.Fw(fs)], [Li.Hy{5n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, {==}, (tup.be(q, a, b, ds, es, n, h), {==}))

def tup.bc(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +x: Cd.Val, h: Co.CN(Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}, Nv.Sigs.of(ds), x)) ->
  K.P2({Cd.Val.tup{q, Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, a, es)), Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, b, es))} == x : Cd.Val}, Li.Le(Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), RB(Bk.Term.Tup{q, a, b}, es, fs))):
  (h1, _, h2) = h
  (h1, tup.bd(q, a, b, ds, es, fs, Co.dsz(x), h2))

# the raw code of a node is its code
def vl.lam(q: Bk.Quan, b: Nv.Out) -> {Nv.Out.code(Nv.Lam.out(None{}, Nil{}, q, b)) == N.rw(Nv.Lam.out(None{}, Nil{}, q, b)) : Cd.Code}:
  match b:
    case Nv.Out{_, _, _, _, _}:
      {==}

def vl.prj(b: Nv.Out) -> {Nv.Out.code(Nv.Prj.out(None{}, Nil{}, b)) == N.rw(Nv.Prj.out(None{}, Nil{}, b)) : Cd.Code}:
  match b:
    case Nv.Out{_, _, _, _, _}:
      {==}

def vl.mat(a: Nv.Out, b: Nv.Out, -o: Nv.Mode, -k: List<&2, Word(8n)>) -> {Nv.Out.code(Nv.Mat.out(None{}, Nil{}, o, k, a, b)) == N.rw(Nv.Mat.out(None{}, Nil{}, o, k, a, b)) : Cd.Code}:
  match a b:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def node.k(+u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, ht: {El.Term.takes(u) == True{} : Bool}, e: {Nv.Out.code(Pd.OU(Nv.Sigs.of(ds), u, es, None{}, Nil{})) == N.rw(Pd.OU(Nv.Sigs.of(ds), u, es, None{}, Nil{})) : Cd.Code}) ->
  Ca.Kv(Nv.Book.code(ds), RS(ds, u, es, fs), Gh.val(Nv.Sigs.of(ds), Gh.G.fun{u, es}), fs):
  +o = Pd.OU(Nv.Sigs.of(ds), u, es, None{}, Nil{})
  %e : Ca.Kv(Nv.Book.code(ds), N.St(_, P.en1(P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es))), fs), Gh.val(Nv.Sigs.of(ds), Gh.G.fun{u, es}), fs)
  Rw.clo.run(u, Nv.Sigs.of(ds), es, Nv.Book.code(ds), fs, ht)

def is_tup(u: Bk.Term) -> Bool:
  match u:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

# all terms but a pair: only the last step gives a value to the frames
def raw.l(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, h: {is_tup(u) == False{} : Bool}) -> RV(ds, u, es, fs):
  match u:
    case Bk.Term.Var{+i}:
      var.go(List.get(&2, Bool, Gh.tns(es), i), ds, i, es, fs, {==})
    case Bk.Term.Ref{+k}:
      ref.k(Gh.bod(El.Book.get(ds, k)), ds, k, es, fs, {==})
    case Bk.Term.Tup{+q, +a, +b}:
      K.ft(RV(ds, Bk.Term.Tup{q, a, b}, es, fs), h)
    case Bk.Term.Lam{+q, +b}:
      +a0 = L.arg0()
      node.k(Bk.Term.Lam{q, b}, ds, es, fs, {==}, vl.lam(q, Nv.Term.out(Nv.Sigs.of(ds), b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), a0), Gh.tns(es)}, None{}, None{}, Nv.Lam.rest(a0))))
    case Bk.Term.Prj{+h}:
      node.k(Bk.Term.Prj{h}, ds, es, fs, {==}, vl.prj(Nv.Term.out(Nv.Sigs.of(ds), h, Gh.tns(es), None{}, None{}, Nv.Prj.rest(L.arg0()))))
    case Bk.Term.Mat{+k, +a, +m}:
      +o = Nv.Mat.mode(L.arg0(), Nv.Mat.fields(a))
      node.k(Bk.Term.Mat{k, a, m}, ds, es, fs, {==}, vl.mat(Nv.Term.out(Nv.Sigs.of(ds), a, Gh.tns(es), None{}, None{}, Nv.Mat.hit(o, L.arg0())), Nv.Term.out(Nv.Sigs.of(ds), m, Gh.tns(es), None{}, None{}, Nv.Mat.miss(o, L.arg0())), o, k))
    case Bk.Term.Efq{}:
      node.k(Bk.Term.Efq{}, ds, es, fs, {==}, {==})
    case Bk.Term.App{+q, +f, +x}:
      +c = Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(False{}, Cd.Quan.is_dead(q)), x, Gh.tns(es))
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.App{q, f, x}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.App{q, f, x}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.app(c, Nv.Term.out(Nv.Sigs.of(ds), f, Gh.tns(es), Nv.Call.in_tree(c, None{}), Some{El.Term.takes(El.Term.head(f))}, Nv.Call.args(c, Nil{})), Pd.OU(Nv.Sigs.of(ds), x, es, None{}, Nil{}), Cd.Quan.is_dead(q)))
    case Bk.Term.Ann{+x, +T}:
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ann{x, T}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ann{x, T}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.ann(Pd.OU(Nv.Sigs.of(ds), x, es, None{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f}:
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Let{q, v, f}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Let{q, v, f}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.let(q, Pd.OU(Nv.Sigs.of(ds), v, es, None{}, Nil{}), Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{})))
    case Bk.Term.Min{+a, +b}:
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Min{a, b}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Min{a, b}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.min(Pd.OU(Nv.Sigs.of(ds), a, es, None{}, Nil{}), Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{})))
    case Bk.Term.Rwt{+e, +P0, +f}:
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Rwt{e, P0, f}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Rwt{e, P0, f}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.rwt(Pd.OU(Nv.Sigs.of(ds), e, es, None{}, Nil{}), Pd.OU(Nv.Sigs.of(ds), f, es, None{}, Nil{})))
    case Bk.Term.Lab{+z0}:
      ((0n, {==}), (0n, ({==}, ({==}, {==}))))
    case Bk.Term.Rfl{}:
      ((0n, {==}), (0n, ({==}, ({==}, {==}))))
    case Bk.Term.Typ{+z0}:
      ((0n, {==}), (0n, ({==}, ({==}, {==}))))
    case Bk.Term.All{+z0, +z1, +z2}:
      ((0n, {==}), (0n, ({==}, ({==}, {==}))))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      ((0n, {==}), (0n, ({==}, ({==}, {==}))))
    case Bk.Term.Enu{+z0}:
      ((0n, {==}), (0n, ({==}, ({==}, {==}))))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      ((0n, {==}), (0n, ({==}, ({==}, {==}))))

def raw.k(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +hs: Gh.we(es, ds)) -> RK(ds, u, es, fs):
  match u:
    case Bk.Term.Var{+i}:
      raw.kv(Bk.Term.Var{i}, ds, es, fs, hs, raw.l(Bk.Term.Var{i}, ds, es, fs, {==}))
    case Bk.Term.Ref{+k}:
      raw.kv(Bk.Term.Ref{k}, ds, es, fs, hs, raw.l(Bk.Term.Ref{k}, ds, es, fs, {==}))
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Pd.OU(Nv.Sigs.of(ds), a, es, None{}, Nil{})
      +ob = Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{})
      +vs = Gh.val(Nv.Sigs.of(ds), es)
      +va = Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, a, es))
      +vb = Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, b, es))
      +F1 = {Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(ob)), P.en1(P.pick(N.ms(ob), vs))}, fs} : List<&2, Cd.Frame>}
      +F2 = {Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs} : List<&2, Cd.Frame>}
      +B = RB(Bk.Term.Tup{q, a, b}, es, fs)
      tup.k(oa, ob, q, Nv.Book.code(ds), vs, fs, va, vb, B, x => e => tup.bc(q, a, b, ds, es, fs, x, Co.tup.cn(q, a, b, ds, es, x, e)), end.b(Cd.Val.tup{q, va, vb}, El.Term.subst(Bk.Term.Tup{q, a, b}, Gh.te(es), 0n), fs, raw.vb(Bk.Term.Tup{q, a, b}, ds, es, hs)),
        Pk.kb.mono(Nv.Book.code(ds), RS(ds, a, es, F1), Cd.Step.ret(va, F1), RB(a, es, F1), B, tup.ba(q, a, b, ds, es, fs, hs), raw.k(a, ds, es, F1, hs)), Pk.kb.mono(Nv.Book.code(ds), RS(ds, b, es, F2), Cd.Step.ret(vb, F2), RB(b, es, F2), B, tup.bb(q, a, b, ds, es, fs, hs), raw.k(b, ds, es, F2, hs)))
    case Bk.Term.Lam{+q, +b}:
      raw.kv(Bk.Term.Lam{q, b}, ds, es, fs, hs, raw.l(Bk.Term.Lam{q, b}, ds, es, fs, {==}))
    case Bk.Term.Prj{+h}:
      raw.kv(Bk.Term.Prj{h}, ds, es, fs, hs, raw.l(Bk.Term.Prj{h}, ds, es, fs, {==}))
    case Bk.Term.Mat{+k, +a, +m}:
      raw.kv(Bk.Term.Mat{k, a, m}, ds, es, fs, hs, raw.l(Bk.Term.Mat{k, a, m}, ds, es, fs, {==}))
    case Bk.Term.Efq{}:
      raw.kv(Bk.Term.Efq{}, ds, es, fs, hs, raw.l(Bk.Term.Efq{}, ds, es, fs, {==}))
    case Bk.Term.App{+q, +f, +x}:
      raw.kv(Bk.Term.App{q, f, x}, ds, es, fs, hs, raw.l(Bk.Term.App{q, f, x}, ds, es, fs, {==}))
    case Bk.Term.Ann{+x, +T}:
      raw.kv(Bk.Term.Ann{x, T}, ds, es, fs, hs, raw.l(Bk.Term.Ann{x, T}, ds, es, fs, {==}))
    case Bk.Term.Let{+q, +v, +f}:
      raw.kv(Bk.Term.Let{q, v, f}, ds, es, fs, hs, raw.l(Bk.Term.Let{q, v, f}, ds, es, fs, {==}))
    case Bk.Term.Min{+a, +b}:
      raw.kv(Bk.Term.Min{a, b}, ds, es, fs, hs, raw.l(Bk.Term.Min{a, b}, ds, es, fs, {==}))
    case Bk.Term.Rwt{+e, +P0, +f}:
      raw.kv(Bk.Term.Rwt{e, P0, f}, ds, es, fs, hs, raw.l(Bk.Term.Rwt{e, P0, f}, ds, es, fs, {==}))
    case Bk.Term.Lab{+z0}:
      raw.kv(Bk.Term.Lab{z0}, ds, es, fs, hs, raw.l(Bk.Term.Lab{z0}, ds, es, fs, {==}))
    case Bk.Term.Rfl{}:
      raw.kv(Bk.Term.Rfl{}, ds, es, fs, hs, raw.l(Bk.Term.Rfl{}, ds, es, fs, {==}))
    case Bk.Term.Typ{+z0}:
      raw.kv(Bk.Term.Typ{z0}, ds, es, fs, hs, raw.l(Bk.Term.Typ{z0}, ds, es, fs, {==}))
    case Bk.Term.All{+z0, +z1, +z2}:
      raw.kv(Bk.Term.All{z0, z1, z2}, ds, es, fs, hs, raw.l(Bk.Term.All{z0, z1, z2}, ds, es, fs, {==}))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      raw.kv(Bk.Term.Sig{z0, z1, z2}, ds, es, fs, hs, raw.l(Bk.Term.Sig{z0, z1, z2}, ds, es, fs, {==}))
    case Bk.Term.Enu{+z0}:
      raw.kv(Bk.Term.Enu{z0}, ds, es, fs, hs, raw.l(Bk.Term.Enu{z0}, ds, es, fs, {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      raw.kv(Bk.Term.Eql{z0, z1, z2}, ds, es, fs, hs, raw.l(Bk.Term.Eql{z0, z1, z2}, ds, es, fs, {==}))
