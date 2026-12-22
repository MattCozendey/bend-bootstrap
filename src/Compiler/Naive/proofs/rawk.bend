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
import ./sigs.bend as Sg
import ./kwb.bend as Kb

# Terms that have to run
# ----------------------

# the raw code of o makes a thunk of its code
def RT(-o: Nv.Out) -> Data:
  {Cd.Code.exp{Nv.Out.code(o), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}} == N.rw(o) : Cd.Code}

def thk.k(+o: Nv.Out, -kd: List<&2, Cd.Def>, +E: Cd.Val, +fs: List<&2, Cd.Frame>, h: RT(o)) -> K.KX(kd, N.St(N.rw(o), P.en1(E), fs), Cd.Step.ret(Cd.Val.exp{Nv.Out.code(o), P.en1(E)}, fs)):
  %h : K.KX(kd, N.St(_, P.en1(E), fs), Cd.Step.ret(Cd.Val.exp{Nv.Out.code(o), P.en1(E)}, fs))
  (K.rw(Cd.Val.exp{Nv.Out.code(o), P.en1(E)}, fs), (1n, {==}))

def rt.ann(x: Nv.Out) -> RT(Nv.Ann.out(x)):
  match x:
    case Nv.Out{_, _, _, _, _}:
      {==}

def rt.dead(has: Bool, -sf: List<&2, Bool>, -cf: Cd.Code, -sv: List<&2, Bool>, -rv: Cd.Code) -> RT(Nv.Let.dead(has, sf, cf, sv, rv)):
  match has:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.let(q: Bk.Quan, v: Nv.Out, f: Nv.Out) -> RT(Nv.Let.out(q, v, f)):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      rt.dead(Nv.Mask.head(sf), sf, cf, sv, rv)
    case Bk.Quan.Q1{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Bk.Quan.Q2{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def rt.min(a: Nv.Out, b: Nv.Out) -> RT(Nv.Min.out(a, b)):
  match a b:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def rt.rwt(a: Nv.Out, b: Nv.Out) -> RT(Nv.Rwt.out(a, b)):
  match a b:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def rt.app(o: Nv.Call, f: Nv.Out, x: Nv.Out, -dead: Bool) -> RT(Nv.App.out(None{}, o, dead, Nil{}, f, x)):
  match o f x:
    case Nv.Call.arg{_, _} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Nv.Call.run{} Nv.Out{_, _, _, _, Nv.Spine.none{}} Nv.Out{_, _, _, _, _}:
      {==}
    case Nv.Call.run{} Nv.Out{_, _, _, _, Nv.Spine.of{_, _, 0n}} Nv.Out{_, _, _, _, _}:
      {==}
    case Nv.Call.run{} Nv.Out{_, _, _, _, Nv.Spine.of{_, _, 1n+_}} Nv.Out{_, _, _, _, _}:
      {==}

# The raw run
# -----------

# the raw code of u starts
def RS(+ds: List<&2, Bk.Def>, u: Bk.Term, +es: Gh.G, fs: List<&2, Cd.Frame>) -> Cd.Step:
  +o = Pd.OU(Nv.Sigs.of(ds), u, es, None{}, Nil{})
  N.St(N.rw(o), P.en1(P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es))), fs)

def RK(+ds: List<&2, Bk.Def>, u: Bk.Term, +es: Gh.G, fs: List<&2, Cd.Frame>) -> Data:
  K.KX(Nv.Book.code(ds), RS(ds, u, es, fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, u, es)), fs))

def var.go(t: Maybe<&2, Bool>, +ds: List<&2, Bk.Def>, +i: Nat, +es: Gh.G, +fs: List<&2, Cd.Frame>, +e: {List.get(&2, Bool, Gh.tns(es), i) == t : Maybe<&2, Bool>}) ->
  K.KX(Nv.Book.code(ds), N.St(N.rw(Nv.Var.out(i, t)), P.en1(P.pick(N.ms(Nv.Var.out(i, t)), Gh.val(Nv.Sigs.of(ds), es))), fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), fs)):
  match t:
    case Some{False{}}:
      %Equal.sym(Cd.Val, P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.con{P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.nil{}}, P.pick.one(i, Gh.val(Nv.Sigs.of(ds), es))) :
        K.KX(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(_), fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), fs))
      %Equal.sym(Cd.Val, Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Gh.ng.val(es, i, Nv.Sigs.of(ds))) :
        K.KX(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(Cd.Val.con{P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.nil{}}), fs), Cd.Step.ret(_, fs))
      (K.rw(P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), fs), (1n, {==}))
    case Some{True{}}:
      %Equal.sym(Cd.Val, P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.con{P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.nil{}}, P.pick.one(i, Gh.val(Nv.Sigs.of(ds), es))) :
        K.KX(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(_), fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), fs))
      %Equal.sym(Cd.Val, Gh.val(Nv.Sigs.of(ds), Gh.ng(es, i)), P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Gh.ng.val(es, i, Nv.Sigs.of(ds))) :
        K.KX(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(Cd.Val.con{P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.nil{}}), fs), Cd.Step.ret(_, fs))
      (K.rw(P.nthv(i, Gh.val(Nv.Sigs.of(ds), es)), fs), (1n, {==}))
    case None{}:
      %Kb.argv.bad(es, i, Nv.Sigs.of(ds), Gh.ng.none(es, i, e)) : K.KX(Nv.Book.code(ds), N.St(Cd.Code.ret{Cd.Atom.bad{}}, P.en1(Cd.Val.nil{}), fs), Cd.Step.ret(_, fs))
      (K.rw(Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, fs), (0n, {==}))

# the value of a function's name
def glo.k(-kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, -E: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, h: {Cd.Val.glo(Cd.Def.find(kd, k)) == Some{v} : Maybe<&2, Cd.Val>}) ->
  K.KX(kd, N.St(Cd.Code.ret{Cd.Atom.glo{k}}, E, fs), Cd.Step.ret(v, fs)):
  (K.rw(v, fs), (0n, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.glo(Cd.Def.find(kd, k)), Some{v}, h) :
      {K.At.add(Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(fs))}, K.At{Cd.Step.with(_, x => Cd.Step.ret(x, fs)), 0n}) == K.At{Cd.Step.ret(v, fs), K.rw(v, fs)} : K.At}; {==})))

# the code of a name
def ref.fun(n: Maybe<&2, Nat>, -k: List<&2, Word(8n)>) -> Sigma<&2, &2, Nat, m => {Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n)}) == Nv.Out{Nil{}, Cd.Code.ret{Cd.Atom.glo{k}}, Cd.Code.ret{Cd.Atom.glo{k}}, Cd.Code.ret{Cd.Atom.nil{}}, Nv.Spine.of{k, Nil{}, 1n+m}} : Nv.Out}>:
  match n:
    case Some{1n+ +m}:
      (Nat.min(m, 15n), {==})
    case Some{0n}:
      (0n, {==})
    case None{}:
      (0n, {==})

def sig.at(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -m: Maybe<Bk.Term>, e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}) -> {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Sg.sgm(m) : Maybe<&2, Nv.Sig>}:
  %e : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Sg.sgm(_) : Maybe<&2, Nv.Sig>}
  Sg.sig.get(ds, k)

def ref.k.f(n: Maybe<&2, Nat>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -es: Gh.G, +fs: List<&2, Cd.Frame>,
  h: {Cd.Val.glo(Cd.Def.find(Nv.Book.code(ds), k)) == Some{Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}) ->
  K.KX(Nv.Book.code(ds), N.St(N.rw(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n)})), P.en1(P.pick(N.ms(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n)})), Gh.val(Nv.Sigs.of(ds), es))), fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), fs)):
  match n:
    case Some{1n+_}:
      glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), fs, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), h)
    case Some{0n}:
      glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), fs, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), h)
    case None{}:
      glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), fs, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), h)

def ref.k.v(tk: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +es: Gh.G, +fs: List<&2, Cd.Frame>, +e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: {El.Term.takes(v) == tk : Bool}) -> RK(ds, Bk.Term.Ref{k}, es, fs):
  match tk:
    case False{}:
      +o = Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es, None{}, Nil{})
      %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v}, e) : K.KX(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Rw.rawr(_, k, es)), fs))
      %Equal.sym(Bool, El.Term.takes(v), False{}, ht) : K.KX(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Rw.rawf(_, v, k, es)), fs))
      thk.k(o, Nv.Book.code(ds), P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es)), fs,
        (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Some{v}), sig.at(ds, k, Some{v}, e)) : RT(Nv.Ref.out(k, _));
          (%Equal.sym(Bool, El.Term.takes(v), False{}, ht) : RT(Nv.Ref.out(k, Some{Nv.Sig.of(_, Nv.Term.arity(v))})); {==} : RT(Nv.Ref.out(k, Some{Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v))})))
          : RT(o)))
    case True{}:
      %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v}, e) : K.KX(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Rw.rawr(_, k, es)), fs))
      %Equal.sym(Bool, El.Term.takes(v), True{}, ht) : K.KX(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Rw.rawf(_, v, k, es)), fs))
      %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Some{v}), sig.at(ds, k, Some{v}, e)) :
        K.KX(Nv.Book.code(ds), N.St(N.rw(Nv.Ref.out(k, _)), P.en1(P.pick(N.ms(Nv.Ref.out(k, _)), Gh.val(Nv.Sigs.of(ds), es))), fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), fs))
      %Equal.sym(Bool, El.Term.takes(v), True{}, ht) :
        K.KX(Nv.Book.code(ds), N.St(N.rw(Nv.Ref.out(k, Some{Nv.Sig.of(_, Nv.Term.arity(v))})), P.en1(P.pick(N.ms(Nv.Ref.out(k, Some{Nv.Sig.of(_, Nv.Term.arity(v))})), Gh.val(Nv.Sigs.of(ds), es))), fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), fs))
      ref.k.f(Nv.Term.arity(v), ds, k, v, es, fs, Sg.glo.val(ds, k, v, e, ht))

def ref.k(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +es: Gh.G, +fs: List<&2, Cd.Frame>, +e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}) -> RK(ds, Bk.Term.Ref{k}, es, fs):
  match m:
    case Some{+v}:
      ref.k.v(El.Term.takes(v), ds, k, v, es, fs, e, {==})
    case None{}:
      +o = Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es, None{}, Nil{})
      %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), None{}, e) : K.KX(Nv.Book.code(ds), RS(ds, Bk.Term.Ref{k}, es, fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Rw.rawr(_, k, es)), fs))
      thk.k(o, Nv.Book.code(ds), P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es)), fs,
        (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), None{}, sig.at(ds, k, None{}, e)) : RT(Nv.Ref.out(k, _)); {==} : RT(o)))

# a pair: its first component, then its second
def tup.k(oa: Nv.Out, ob: Nv.Out, +q: Bk.Quan, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +va: Cd.Val, +vb: Cd.Val,
  ha: K.KX(kd, N.St(N.rw(oa), P.en1(P.pick(N.ms(oa), vs)), Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(ob)), P.en1(P.pick(N.ms(ob), vs))}, fs}), Cd.Step.ret(va, Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(ob)), P.en1(P.pick(N.ms(ob), vs))}, fs})),
  hb: K.KX(kd, N.St(N.rw(ob), P.en1(P.pick(N.ms(ob), vs)), Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs}), Cd.Step.ret(vb, Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs}))) ->
  K.KX(kd, N.St(N.rw(Nv.Tup.out(q, oa, ob)), P.en1(P.pick(N.ms(Nv.Tup.out(q, oa, ob)), vs)), fs), Cd.Step.ret(Cd.Val.tup{q, va, vb}, fs)):
  match oa ob:
    case Nv.Out{+sa, _, +ra, _, _} Nv.Out{+sb, _, +rb, _, _}:
      +f = Nv.Code.then(Cd.Code.pair_b(q), rb)
      +F1 = {Con{Cd.Frame{f, P.en1(P.pick(sb, vs))}, fs} : List<&2, Cd.Frame>}
      +F2 = {Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs} : List<&2, Cd.Frame>}
      +s0 = N.St(Nv.Code.wait(sb, sa, f, ra), P.en1(P.pick(Nv.Mask.or(sa, sb), vs)), fs)
      +s1 = N.St(ra, P.en1(P.pick(sa, vs)), F1)
      +s2 = Cd.Step.ret(va, F1)
      +s3 = N.St(rb, P.en1(P.pick(sb, vs)), F2)
      +s4 = Cd.Step.ret(vb, F2)
      +s5 = Cd.Step.ret(Cd.Val.tup{q, va, vb}, fs)
      K.kx.pre(kd, s0, s1, s5, K.kr.of1(kd, s0, s1, P.wait.run2(sb, sa, f, ra, kd, vs, fs)), K.kx.trans(kd, s1, s2, s5, ha, K.kx.pre(kd, s2, s3, s5, (2n, {==}), K.kx.trans(kd, s3, s4, s5, hb, (K.rw(Cd.Val.tup{q, va, vb}, fs), (1n, {==}))))))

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
  K.KX(Nv.Book.code(ds), RS(ds, u, es, fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Gh.G.fun{u, es}), fs)):
  +o = Pd.OU(Nv.Sigs.of(ds), u, es, None{}, Nil{})
  %e : K.KX(Nv.Book.code(ds), N.St(_, P.en1(P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es))), fs), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Gh.G.fun{u, es}), fs))
  (K.rw(Pd.clo(Nv.Sigs.of(ds), u, es), fs), Rw.clo.run(u, Nv.Sigs.of(ds), es, Nv.Book.code(ds), fs, ht))

def raw.k(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +fs: List<&2, Cd.Frame>) -> RK(ds, u, es, fs):
  match u:
    case Bk.Term.Var{+i}:
      var.go(List.get(&2, Bool, Gh.tns(es), i), ds, i, es, fs, {==})
    case Bk.Term.Ref{+k}:
      ref.k(Gh.bod(El.Book.get(ds, k)), ds, k, es, fs, {==})
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Pd.OU(Nv.Sigs.of(ds), a, es, None{}, Nil{})
      +ob = Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{})
      +vs = Gh.val(Nv.Sigs.of(ds), es)
      +va = Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, a, es))
      tup.k(oa, ob, q, Nv.Book.code(ds), vs, fs, va, Gh.val(Nv.Sigs.of(ds), Rw.RAW(ds, b, es)), raw.k(a, ds, es, Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), N.rw(ob)), P.en1(P.pick(N.ms(ob), vs))}, fs}), raw.k(b, ds, es, Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(va)}, fs}))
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
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.App{q, f, x}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.App{q, f, x}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, rt.app(c, Nv.Term.out(Nv.Sigs.of(ds), f, Gh.tns(es), Nv.Call.in_tree(c, None{}), Some{El.Term.takes(El.Term.head(f))}, Nv.Call.args(c, Nil{})), Pd.OU(Nv.Sigs.of(ds), x, es, None{}, Nil{}), Cd.Quan.is_dead(q)))
    case Bk.Term.Ann{+x, +T}:
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ann{x, T}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ann{x, T}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, rt.ann(Pd.OU(Nv.Sigs.of(ds), x, es, None{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f}:
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Let{q, v, f}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Let{q, v, f}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, rt.let(q, Pd.OU(Nv.Sigs.of(ds), v, es, None{}, Nil{}), Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{})))
    case Bk.Term.Min{+a, +b}:
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Min{a, b}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Min{a, b}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, rt.min(Pd.OU(Nv.Sigs.of(ds), a, es, None{}, Nil{}), Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{})))
    case Bk.Term.Rwt{+e, +P0, +f}:
      thk.k(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Rwt{e, P0, f}, es, None{}, Nil{}), Nv.Book.code(ds), P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Rwt{e, P0, f}, es, None{}, Nil{})), Gh.val(Nv.Sigs.of(ds), es)), fs, rt.rwt(Pd.OU(Nv.Sigs.of(ds), e, es, None{}, Nil{}), Pd.OU(Nv.Sigs.of(ds), f, es, None{}, Nil{})))
    case Bk.Term.Lab{_}:
      (Nat.add(0n, Sp.Frames.words(fs)), (0n, {==}))
    case Bk.Term.Rfl{}:
      (Nat.add(0n, Sp.Frames.words(fs)), (0n, {==}))
    case Bk.Term.Typ{_}:
      (Nat.add(0n, Sp.Frames.words(fs)), (0n, {==}))
    case Bk.Term.All{_, _, _}:
      (Nat.add(0n, Sp.Frames.words(fs)), (0n, {==}))
    case Bk.Term.Sig{_, _, _}:
      (Nat.add(0n, Sp.Frames.words(fs)), (0n, {==}))
    case Bk.Term.Enu{_}:
      (Nat.add(0n, Sp.Frames.words(fs)), (0n, {==}))
    case Bk.Term.Eql{_, _, _}:
      (Nat.add(0n, Sp.Frames.words(fs)), (0n, {==}))
