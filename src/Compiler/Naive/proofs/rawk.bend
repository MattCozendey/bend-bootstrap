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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

def thk.k(+o: Nv.Out, -kd: List<&2, Cd.Def>, +E: Cd.Val, +fs: List<&2, Cd.Frame>, h: Co.RT(o)) -> K.KV(kd, N.St(N.rw(o), P.en1(E), fs), Cd.Val.exp{Nv.Out.code(o), P.en1(E)}, fs):
  %h : K.KV(kd, N.St(_, P.en1(E), fs), Cd.Val.exp{Nv.Out.code(o), P.en1(E)}, fs)
  (1n, {==})

# The raw run
# -----------

# the raw code of u starts
def RS(+ds: List<&2, Bk.Def>, u: Bk.Term, +es: Gh.G, fs: List<&2, Cd.Frame>) -> Cd.Step:
  +o = Pd.oU.of(ds, u, es)
  N.St(N.rw(o), P.en1(P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es))), fs)

def RV(+ds: List<&2, Bk.Def>, u: Bk.Term, +es: Gh.G, fs: List<&2, Cd.Frame>) -> Data:
  K.KV(Nv.Book.code(ds), RS(ds, u, es, fs), Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), fs)

# the words that the term u gives room for, on the frames fs
def RB(+u: Bk.Term, +es: Gh.G, +fs: List<&2, Cd.Frame>) -> Nat:
  Nat.add(Nat.mul(5n, Sz.sz(Gh.subst.te(u, es))), Nat.mul(2n, Bd.Fw(fs)))

def RK(+ds: List<&2, Bk.Def>, +u: Bk.Term, +es: Gh.G, +fs: List<&2, Cd.Frame>) -> Data:
  Pk.KB(Nv.Book.code(ds), RS(ds, u, es, fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), fs), RB(u, es, fs))

# the value of a function's name
def glo.k(-kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, -E: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, h: {Cd.Val.glo(Cd.Def.find(kd, k)) == Some{v} : Maybe<&2, Cd.Val>}) ->
  K.KV(kd, N.St(Cd.Code.ret{Cd.Atom.glo{k}}, E, fs), v, fs):
  (0n, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.glo(Cd.Def.find(kd, k)), Some{v}, h) :
      {K.At.add(Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(fs))}, K.At{Cd.Step.with(_, x => Cd.Step.ret(x, fs)), 0n}) == K.At{Cd.Step.ret(v, fs), K.rw(v, fs)} : K.At}; {==}))

def sig.at(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -m: Maybe<Bk.Term>, e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}) -> {Te.get.of(k, ds) == Sg.sgm(m) : Maybe<&2, Nv.Sig>}:
  %e : {Te.get.of(k, ds) == Sg.sgm(_) : Maybe<&2, Nv.Sig>}
  Sg.sig.get(ds, k)

# the raw value of u, at the end of a block
def raw.vb(+u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +hs: Gh.we(es, ds)) -> Wd.Vb(Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), Gh.subst.te(u, es)):
  %Rw.raw.tm(u, ds, es) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), _)
  Wd.val(Rw.RAW(ds, u, es), ds, Nv.Sigs.of(ds), Rw.raw.wf(u, ds, es, hs))

def end.b(+v: Cd.Val, +t: Bk.Term, +fs: List<&2, Cd.Frame>, h: Wd.Vb(v, t)) -> Pk.Hw(K.rw(v, fs), Nat.add(Nat.mul(5n, Sz.sz(t)), Nat.mul(2n, Bd.Fw(fs)))):
  Li.le([Wd.w(v), Sz.sz(t), Bd.Fw(fs)], [Li.f.M2()], Li.M{2n, Li.P{Li.V{0n}, Li.V{2n}}}, Li.P{Li.M{5n, Li.V{1n}}, Li.M{2n, Li.V{2n}}}, (h, {==}))

def raw.kv(+u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +hs: Gh.we(es, ds), k: RV(ds, u, es, fs)) -> RK(ds, u, es, fs):
  +t1 = Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es))
  Pk.kb.kv(Nv.Book.code(ds), RS(ds, u, es, fs), t1, fs, RB(u, es, fs), k, end.b(t1, Gh.subst.te(u, es), fs, raw.vb(u, ds, es, hs)))

def lit.at(+kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, +x: Cd.Val, -v: Cd.Val, +B: Nat, h: K1.P2({v == x : Cd.Val}, Li.Le(Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), B))) -> Pk.KB(kd, N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), fs), Cd.Step.ret(v, fs), B):
  (h1, h2) = h
  -t1 = N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), fs)
  %Equal.sym(Cd.Val, v, x, h1) : Pk.KB(kd, t1, Cd.Step.ret(_, fs), B)
  Pk.kb.mono(kd, t1, Cd.Step.ret(x, fs), Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), B, h2, Co.lit.k(x, kd, P.en1(Cd.Val.nil{}), fs))

def tup.k(oa: Nv.Out, ob: Nv.Out, +q: Bk.Quan, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +va: Cd.Val, +vb: Cd.Val, +B: Nat,
  hc: @+x: Cd.Val -> @e: {Nv.Tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))) == Some{x} : Maybe<&2, Cd.Val>} -> K1.P2({Cd.Val.tup{q, va, vb} == x : Cd.Val}, Li.Le(Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), B)), hz: Pk.Hw(K.rw(Cd.Val.tup{q, va, vb}, fs), B),
  ha: Pk.KB(kd, N.St(N.rw(oa), P.en1(P.pick(N.ms(oa), vs)), Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(ob)), P.en1(P.pick(N.ms(ob), vs))}, fs}), Cd.Step.ret(va, Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(ob)), P.en1(P.pick(N.ms(ob), vs))}, fs}), B),
  hb: Pk.KB(kd, N.St(N.rw(ob), P.en1(P.pick(N.ms(ob), vs)), Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs}), Cd.Step.ret(vb, Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs}), B)) ->
  Pk.KB(kd, N.St(N.rw(Nv.Tup.out(q, oa, ob)), P.en1(P.pick(N.ms(Nv.Tup.out(q, oa, ob)), vs)), fs), Cd.Step.ret(Cd.Val.tup{q, va, vb}, fs), B):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      +t1: Cd.Val = Cd.Val.tup{q, va, vb}
      By.maybe(Cd.Val, Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), c => (-t2 = Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb); @hc2: (@+x2: Cd.Val -> @e: {c == Some{x2} : Maybe<&2, Cd.Val>} -> K1.P2({t1 == x2 : Cd.Val}, Li.Le(Nat.add(Nat.mul(5n, Co.dsz(x2)), Nat.mul(2n, Bd.Fw(fs))), B))) -> Pk.KB(kd, N.St(N.rw(t2), P.en1(P.pick(N.ms(t2), vs)), fs), Cd.Step.ret(t1, fs), B)), hc2 => (+f = Nv.Code.then(Cd.Code.pair_b(q), rb); +F1 = {Con{Cd.Frame{f, P.en1(P.pick(sb, vs))}, fs} : List<&2, Cd.Frame>}; +F2 = {Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs} : List<&2, Cd.Frame>}; +s0 = N.St(Nv.Code.wait(sb, sa, f, ra), P.en1(P.pick(Nv.Mask.or(sa, sb), vs)), fs); +s1 = N.St(ra, P.en1(P.pick(sa, vs)), F1); +s2 = Cd.Step.ret(va, F1); +s3 = N.St(rb, P.en1(P.pick(sb, vs)), F2); +s4 = Cd.Step.ret(vb, F2); +s5 = Cd.Step.ret(t1, fs); Pk.kb.pre(kd, s0, s1, s5, B, K.kr.of1(kd, s0, s1, P.wait.run2(sb, sa, f, ra, kd, vs, fs)), Pk.kb.trans(kd, s1, s2, s5, B, ha, Pk.kb.pre(kd, s2, s3, s5, B, (2n, {==}), Pk.kb.trans(kd, s3, s4, s5, B, hb, (K.rw(t1, fs), (1n, {==}), hz)))))), +x2 => hc2 => lit.at(kd, fs, x2, t1, B, hc2(x2, {==})))(hc)

# the bounds of a pair
def tup.ba(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +hs: Gh.we(es, ds)) ->
  Li.Le(RB(a, es, Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(Pd.oU.of(ds, b, es))), P.en1(P.pick(N.ms(Pd.oU.of(ds, b, es)), Gh.val(Nv.Sigs.of(ds), es)))}, fs}), RB(Bk.Term.Tup{q, a, b}, es, fs)):
  Li.le([Wd.ew(S.xe(S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es))), Sz.sz(Gh.subst.te(a, es)), Sz.sz(Gh.subst.te(b, es)), Bd.Fw(fs)], [Li.F{Li.M{2n, Li.V{0n}}, Li.M{5n, Li.V{2n}}}], Li.P{Li.M{5n, Li.V{1n}}, Li.M{2n, Li.P{Li.P{Li.C{2n}, Li.V{0n}}, Li.V{3n}}}}, Li.P{Li.M{5n, Li.p.C11()}, Li.M{2n, Li.V{3n}}}, (Bd.xe.b(b, es, Nv.Sigs.of(ds), Wd.env(es, ds, Nv.Sigs.of(ds), hs)), {==}))

def tup.bc(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +x: Cd.Val, h: Co.CN(Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}, Nv.Sigs.of(ds), x)) ->
  K1.P2({Cd.Val.tup{q, Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, a, es)), Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, b, es))} == x : Cd.Val}, Li.Le(Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), RB(Bk.Term.Tup{q, a, b}, es, fs))):
  (h1, _, h2) = h
  (h1, (+sa = Sz.sz(Gh.subst.te(a, es)); +sb = Sz.sz(Gh.subst.te(b, es)); Li.le([Co.dsz(x), sa, sb, Bd.Fw(fs)], [Li.W{5n, Li.V{0n}, Li.p.C11()}], Li.P{Li.M{5n, Li.V{0n}}, Li.M{2n, Li.V{3n}}}, Li.P{Li.M{5n, Li.p.C11()}, Li.M{2n, Li.V{3n}}}, ((%Rw.raw.tm(a, ds, es) : Li.Le(Co.dsz(x), 1n+Nat.add(Sz.sz(_), Sz.sz(Gh.subst.te(b, es)))); %Rw.raw.tm(b, ds, es) : Li.Le(Co.dsz(x), 1n+Nat.add(Sz.sz(Gh.tm(Rw.RAW(ds, a, es))), Sz.sz(_))); h2), {==}))))

def node.k(+u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, ht: K1.Yes(El.Term.takes(u)), e: {Nv.Out.code(Pd.oU.of(ds, u, es)) == N.rw(Pd.oU.of(ds, u, es)) : Cd.Code}) ->
  K.KV(Nv.Book.code(ds), RS(ds, u, es, fs), Gh.val(Nv.Sigs.of(ds), Gh.G.fun{u, es}), fs):
  +o = Pd.oU.of(ds, u, es)
  %e : K.KV(Nv.Book.code(ds), N.St(_, P.en1(P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es))), fs), Gh.val(Nv.Sigs.of(ds), Gh.G.fun{u, es}), fs)
  Rw.clo.run(u, Nv.Sigs.of(ds), es, Nv.Book.code(ds), fs, ht)

def raw.k(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +hs: Gh.we(es, ds)) -> RK(ds, u, es, fs):
  match u:
    case Bk.Term.Var{+i}:
      +t7 = Nv.Sigs.of(ds)
      -t6 = Nv.Book.code(ds)
      -t4 = Gh.val(t7, Gh.ng(es, i))
      -t3: Cd.Code = Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}
      +t1 = Gh.val(t7, es)
      -t5: Cd.Val = Cd.Val.con{P.nthv(i, t1), Cd.Val.nil{}}
      raw.kv(u, ds, es, fs, hs, {\{Some: \{False: e2 => (%Equal.sym(Cd.Val, P.pick(Nv.Mask.one(i), t1), t5, P.pick.one(i, t1)) : K.KV(t6, N.St(t3, P.en1(_), fs), t4, fs); %Equal.sym(Cd.Val, t4, P.nthv(i, t1), Gh.ng.val(es, i, t7)) : K.KV(t6, N.St(t3, P.en1(t5), fs), _, fs); (1n, {==})); \{True: e2 => (%Equal.sym(Cd.Val, P.pick(Nv.Mask.one(i), t1), t5, P.pick.one(i, t1)) : K.KV(t6, N.St(t3, P.en1(_), fs), t4, fs); %Equal.sym(Cd.Val, t4, P.nthv(i, t1), Gh.ng.val(es, i, t7)) : K.KV(t6, N.St(t3, P.en1(t5), fs), _, fs); (1n, {==})); \{}}}; \{None: e2 => (%Kb.argv.bad(es, i, t7, Gh.ng.none(es, i, e2)) : K.KV(t6, N.St(Cd.Code.ret{Cd.Atom.bad{}}, P.en1(Cd.Val.nil{}), fs), _, fs); (0n, {==})); \{}}} : @t2: Maybe<&2, Bool> -> @+e2: {List.get(&2, Bool, Gh.tns(es), i) == t2 : Maybe<&2, Bool>} -> K.KV(t6, N.St(N.rw(Nv.Var.out(i, t2)), P.en1(P.pick(N.ms(Nv.Var.out(i, t2)), t1)), fs), t4, fs)}(List.get(&2, Bool, Gh.tns(es), i), {==}))
    case Bk.Term.Ref{+k}:
      -t11 = RS(ds, Bk.Term.Ref{k}, es, fs)
      -t10 = Nv.Book.code(ds)
      +t9 = Nv.Sigs.of(ds)
      +t16 = Pd.OU(t9, Bk.Term.Ref{k}, es, None{}, Nil{})
      +t14 = Gh.val(t9, es)
      raw.kv(u, ds, es, fs, hs, {\{Some: +v2 => +e3 => (+t15 = Nv.Term.arity(v2); (+t13 = Nv.Term.is_fun(v2); (+t12 = Gh.val(t9, Gh.G.ref{k, v2}); By.bool.of(t13, tk => RV(ds, Bk.Term.Ref{k}, es, fs), +ht => (+t8 = glo.k(t10, k, P.en1(Cd.Val.nil{}), fs, t12, Sg.glo.val(ds, k, v2, e3, ht)); (%Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v2}, e3) : K.KV(t10, t11, Gh.val(t9, Rw.rawr(_, k, es)), fs); %Equal.sym(Bool, t13, True{}, ht) : K.KV(t10, t11, Gh.val(t9, Rw.rawf(_, v2, k, es)), fs); %Equal.sym(Maybe<&2, Nv.Sig>, Te.get.of(k, ds), Sg.sgm(Some{v2}), sig.at(ds, k, Some{v2}, e3)) : K.KV(t10, N.St(N.rw(Nv.Ref.out(k, _)), P.en1(P.pick(N.ms(Nv.Ref.out(k, _)), t14)), fs), t12, fs); %Equal.sym(Bool, t13, True{}, ht) : K.KV(t10, N.St(N.rw(Nv.Ref.out(k, Some{Nv.Sig.of(_, t15)})), P.en1(P.pick(N.ms(Nv.Ref.out(k, Some{Nv.Sig.of(_, t15)})), t14)), fs), t12, fs); {\{Some: \{Succ: _ => t8; \{Zero: t8; \{}}}; \{None: t8; \{}}} : @n2: Maybe<&2, Nat> -> K.KV(t10, N.St(N.rw(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n2)})), P.en1(P.pick(N.ms(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n2)})), t14)), fs), t12, fs)}(t15))), +ht => (+o2 = t16; %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v2}, e3) : K.KV(t10, t11, Gh.val(t9, Rw.rawr(_, k, es)), fs); %Equal.sym(Bool, t13, False{}, ht) : K.KV(t10, t11, Gh.val(t9, Rw.rawf(_, v2, k, es)), fs); thk.k(o2, t10, P.pick(N.ms(o2), t14), fs, (%Equal.sym(Maybe<&2, Nv.Sig>, Te.get.of(k, ds), Sg.sgm(Some{v2}), sig.at(ds, k, Some{v2}, e3)) : Co.RT(Nv.Ref.out(k, _)); (%Equal.sym(Bool, t13, False{}, ht) : Co.RT(Nv.Ref.out(k, Some{Nv.Sig.of(_, t15)})); {==} : Co.RT(Nv.Ref.out(k, Some{Te.of.is_fun(v2)}))) : Co.RT(o2)))))))); \{None: +e3 => (+o3 = t16; %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), None{}, e3) : K.KV(t10, t11, Gh.val(t9, Rw.rawr(_, k, es)), fs); thk.k(o3, t10, P.pick(N.ms(o3), t14), fs, (%Equal.sym(Maybe<&2, Nv.Sig>, Te.get.of(k, ds), None{}, sig.at(ds, k, None{}, e3)) : Co.RT(Nv.Ref.out(k, _)); {==} : Co.RT(o3)))); \{}}} : @m2: Maybe<Bk.Term> -> @+e3: {Gh.bod(El.Book.get(ds, k)) == m2 : Maybe<Bk.Term>} -> RV(ds, Bk.Term.Ref{k}, es, fs)}(Gh.bod(El.Book.get(ds, k)), {==}))
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Pd.oU.of(ds, a, es)
      +ob = Pd.oU.of(ds, b, es)
      +vs = Gh.val(Nv.Sigs.of(ds), es)
      +va = Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, a, es))
      +vb = Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, b, es))
      +F1 = {Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(ob)), P.en1(P.pick(N.ms(ob), vs))}, fs} : List<&2, Cd.Frame>}
      +F2 = {Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs} : List<&2, Cd.Frame>}
      +B = RB(u, es, fs)
      tup.k(oa, ob, q, Nv.Book.code(ds), vs, fs, va, vb, B, x => e => tup.bc(q, a, b, ds, es, fs, x, Co.tup.cn(q, a, b, ds, es, x, e)), end.b(Cd.Val.tup{q, va, vb}, Gh.subst.te(u, es), fs, raw.vb(u, ds, es, hs)),
        Pk.kb.mono(Nv.Book.code(ds), RS(ds, a, es, F1), Cd.Step.ret(va, F1), RB(a, es, F1), B, tup.ba(q, a, b, ds, es, fs, hs), raw.k(a, ds, es, F1, hs)), Pk.kb.mono(Nv.Book.code(ds), RS(ds, b, es, F2), Cd.Step.ret(vb, F2), RB(b, es, F2), B, (+va2 = Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, a, es)); Li.le([Wd.ew(P.en1(va2)), Sz.sz(Gh.subst.te(a, es)), Sz.sz(Gh.subst.te(b, es)), Bd.Fw(fs)], [Li.F{Li.P{Li.M{2n, Li.V{0n}}, Li.C{3n}}, Li.M{5n, Li.V{1n}}}], Li.P{Li.M{5n, Li.V{2n}}, Li.M{2n, Li.P{Li.P{Li.C{2n}, Li.V{0n}}, Li.V{3n}}}}, Li.P{Li.M{5n, Li.p.C11()}, Li.M{2n, Li.V{3n}}}, (Bd.one.b(va2, Gh.subst.te(a, es), raw.vb(a, ds, es, hs)), {==}))), raw.k(b, ds, es, F2, hs)))
    case Bk.Term.Lam{+q, +b}:
      +a0 = L.arg0()
      raw.kv(u, ds, es, fs, hs, node.k(u, ds, es, fs, {==}, {\{Nv.Out: _ => _ => _ => _ => _ => {==}; \{}} : @b2: Nv.Out -> {Nv.Out.code(Nv.Lam.out(None{}, Nil{}, q, b2)) == N.rw(Nv.Lam.out(None{}, Nil{}, q, b2)) : Cd.Code}}(Nv.Term.out(Nv.Sigs.of(ds), b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), a0), Gh.tns(es)}, None{}, None{}, Nv.Lam.rest(a0)))))
    case Bk.Term.Prj{+h}:
      raw.kv(u, ds, es, fs, hs, node.k(u, ds, es, fs, {==}, {\{Nv.Out: _ => _ => _ => _ => _ => {==}; \{}} : @b3: Nv.Out -> {Nv.Out.code(Nv.Prj.out(None{}, Nil{}, b3)) == N.rw(Nv.Prj.out(None{}, Nil{}, b3)) : Cd.Code}}(Nv.Term.out(Nv.Sigs.of(ds), h, Gh.tns(es), None{}, None{}, Nv.Prj.rest(L.arg0())))))
    case Bk.Term.Mat{+k, +a, +m}:
      +o = Nv.Mat.mode(L.arg0(), Nv.Mat.fields(a))
      raw.kv(u, ds, es, fs, hs, node.k(u, ds, es, fs, {==}, {\{Nv.Out: _ => _ => _ => _ => _ => \{Nv.Out: _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @a2: Nv.Out -> @b4: Nv.Out -> {Nv.Out.code(Nv.Mat.out(None{}, Nil{}, o, k, a2, b4)) == N.rw(Nv.Mat.out(None{}, Nil{}, o, k, a2, b4)) : Cd.Code}}(Nv.Term.out(Nv.Sigs.of(ds), a, Gh.tns(es), None{}, None{}, Nv.Mat.hit(o, L.arg0())), Nv.Term.out(Nv.Sigs.of(ds), m, Gh.tns(es), None{}, None{}, Nv.Mat.miss(o, L.arg0())))))
    case Bk.Term.Efq{}:
      raw.kv(u, ds, es, fs, hs, node.k(u, ds, es, fs, {==}, {==}))
    case Bk.Term.App{+q, +f, +x}:
      +t17 = Pd.OU(Nv.Sigs.of(ds), Bk.Term.App{q, f, x}, es, None{}, Nil{})
      +c = Nv.Call.mode(Te.takes.head(f), Bool.or(False{}, Cd.Quan.is_dead(q)), x, Gh.tns(es))
      raw.kv(Bk.Term.App{q, f, x}, ds, es, fs, hs, thk.k(t17, Nv.Book.code(ds), P.pick(N.ms(t17), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.app(c, Nv.Term.out(Nv.Sigs.of(ds), f, Gh.tns(es), Nv.Call.in_tree(c, None{}), Some{Te.takes.head(f)}, Nv.Call.args(c, Nil{})), Pd.oU.of(ds, x, es), Cd.Quan.is_dead(q))))
    case Bk.Term.Ann{+x, +T}:
      +t18 = Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ann{x, T}, es, None{}, Nil{})
      raw.kv(Bk.Term.Ann{x, T}, ds, es, fs, hs, thk.k(t18, Nv.Book.code(ds), P.pick(N.ms(t18), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.ann(Pd.oU.of(ds, x, es))))
    case Bk.Term.Let{+q, +v, +f}:
      raw.kv(u, ds, es, fs, hs, thk.k(Pd.oU.of(ds, u, es), Nv.Book.code(ds), P.pick(N.ms(Pd.oU.of(ds, u, es)), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.let(q, Pd.oU.of(ds, v, es), Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{}))))
    case Bk.Term.Min{+a, +b}:
      raw.kv(u, ds, es, fs, hs, thk.k(Pd.oU.of(ds, u, es), Nv.Book.code(ds), P.pick(N.ms(Pd.oU.of(ds, u, es)), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.min(Pd.oU.of(ds, a, es), Pd.oU.of(ds, b, es))))
    case Bk.Term.Rwt{+e, +P0, +f}:
      +t19 = Pd.OU(Nv.Sigs.of(ds), Bk.Term.Rwt{e, P0, f}, es, None{}, Nil{})
      raw.kv(Bk.Term.Rwt{e, P0, f}, ds, es, fs, hs, thk.k(t19, Nv.Book.code(ds), P.pick(N.ms(t19), Gh.val(Nv.Sigs.of(ds), es)), fs, Co.rt.rwt(Pd.oU.of(ds, e, es), Pd.oU.of(ds, f, es))))
    case Bk.Term.Lab{+z0}:
      raw.kv(u, ds, es, fs, hs, (0n, {==}))
    case Bk.Term.Rfl{}:
      raw.kv(u, ds, es, fs, hs, (0n, {==}))
    case Bk.Term.Typ{+z0}:
      raw.kv(u, ds, es, fs, hs, (0n, {==}))
    case Bk.Term.All{+z0, +z1, +z2}:
      raw.kv(u, ds, es, fs, hs, (0n, {==}))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      raw.kv(u, ds, es, fs, hs, (0n, {==}))
    case Bk.Term.Enu{+z0}:
      raw.kv(u, ds, es, fs, hs, (0n, {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      raw.kv(u, ds, es, fs, hs, (0n, {==}))
