# Naive: a term runs
# ==================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./calm.bend as Ca
import ./walk.bend as W
import ./kind.bend as Kd
import ./arity.bend as Ar
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./mask.bend as Mk
import ./kwb.bend as Kb
import ./rawk.bend as Rk
import ./sigs.bend as Sg
import ./state.bend as S
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./words.bend as Wd
import ./state3.bend as S3
import ./simk.bend as Sk

# A state that has the machine of the next one
# --------------------------------------------

def rv.trans(b: Bool, c: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, -v: Bk.Term, +y: Nat, p: S.Rv(b, b, ds, t, w, u, x), q: S.Rv(b, c, ds, u, x, v, y)) -> S.Rv(b, c, ds, t, w, v, y):
  match b c:
    case True{} True{}:
      Cx.pg.trans(ds, t, w, u, x, v, y, p, q)
    case True{} False{}:
      Kt.stk.pg(ds, t, w, u, x, p, q)
    case False{} True{}:
      q
    case False{} False{}:
      {==}

def st.trans(b: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, p: S.Rv(b, b, ds, t, w, u, x), q: Gh.Imp(b, Ev.Stk(ds, u))) -> Gh.Imp(b, Ev.Stk(ds, t)):
  match b:
    case True{}:
      Kt.stk.pg(ds, t, w, u, x, p, q)
    case False{}:
      {==}

# s has the machine of s2, and Eval gets from s to s2
def res.pre(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +s2: S.Cf, nf: {S.isfin(s) == False{} : Bool}, nf2: {S.isfin(s2) == False{} : Bool}, +ek: {S.kst(ds, s2, kf) == S.kst(ds, s, kf) : Cd.Step}, +ea: {S.als(s2) == S.als(s) : Bool},
  +p: S.Rv(S.als(s2), S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)), r: S.Res<ds, kf, s2>) -> S.Res<ds, kf, s>:
  match r:
    case S.Res.go{+s3, _, ok, +w, b, k, r1, l, m}:
      S.Res.go{s3, nf, ok, w, (%ea : Gh.Imp(_ && S.als(s3), S.Rm(w, ds, S.tms(s), kf)); Bd.pre(S.als(s2), S.als(s3), w, ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), kf, p, b) : Gh.Imp(S.als(s) && S.als(s3), S.Rm(w, ds, S.tms(s), kf))), (%ek : K.KE(Nv.Book.code(ds), _, S.kst(ds, s3, kf), w); k : K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s3, kf), w)),
        (%ea : S.Rv(_, S.als(s3), ds, S.tms(s), S.mw(s), S.tms(s3), S.mw(s3)); rv.trans(S.als(s2), S.als(s3), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), S.tms(s3), S.mw(s3), p, r1) : S.Rv(S.als(s), S.als(s3), ds, S.tms(s), S.mw(s), S.tms(s3), S.mw(s3))), (%ek : S.Lands(s3, ds, kf, _); l : S.Lands(s3, ds, kf, S.kst(ds, s, kf))), (%ek : S.Mid<ds, kf, _, S.kst(ds, s3, kf)>; m)}
    case S.Res.stuck{+w, k, r1, h, m}:
      S.Res.stuck{w, (%ek : K.KP(Nv.Book.code(ds), _, Cd.Step.stuck{}, w); k : K.KP(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.stuck{}, w)),
        (%ea : Gh.Imp(_, Ev.Stk(ds, S.tms(s))); st.trans(S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), p, r1) : Gh.Imp(S.als(s), Ev.Stk(ds, S.tms(s)))), (%ek : S.Halts<ds, kf, _>; h : S.Halts<ds, kf, S.kst(ds, s, kf)>), (%ek : S.Mid<ds, kf, _, Cd.Step.stuck{}>; m)}
    case S.Res.fin{+g, _, _, e}:
      K.ff(S.Res<ds, kf, s>, Equal.trans(Bool, False{}, S.isfin(s2), True{}, Equal.sym(Bool, S.isfin(s2), False{}, nf2), Equal.cong(S.Cf, Bool, z => S.isfin(z), s2, S.Cf.ret{g, Nil{}}, e)))

# Variables
# ---------

def var.eq(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +i: Nat, +es: Gh.G, +fs: List<&2, S.Fr>, -t: Maybe<&2, Bool>, e: {List.get(&2, Bool, Gh.tns(es), i) == t : Maybe<&2, Bool>}) ->
  {N.St(Nv.Out.code(Nv.Var.out(i, t)), P.en1(P.pick(N.ms(Nv.Var.out(i, t)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Var{i}, es, fs}, kf) : Cd.Step}:
  %e : {N.St(Nv.Out.code(Nv.Var.out(i, _)), P.en1(P.pick(N.ms(Nv.Var.out(i, _)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Var{i}, es, fs}, kf) : Cd.Step}
  {==}

# the variable's value goes to the code c
def var.open(+i: Nat, +es: Gh.G, +sg: Nm.Trie<Nv.Sig>, +c: Cd.Code, -kd: List<&2, Cd.Def>, -fs: List<&2, Cd.Frame>) -> K.KR(kd, N.St(Cd.Code.open{Nv.Atom.e(), c}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(sg, es))), fs), N.St(c, Cd.Val.con{Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.nil{}}, Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, fs)):
  %Equal.sym(Cd.Val, P.pick(Nv.Mask.one(i), Gh.val(sg, es)), Cd.Val.con{P.nthv(i, Gh.val(sg, es)), Cd.Val.nil{}}, P.pick.one(i, Gh.val(sg, es))) :
    K.KR(kd, N.St(Cd.Code.open{Nv.Atom.e(), c}, P.en1(_), fs), N.St(c, Cd.Val.con{Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.nil{}}, Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, fs))
  %Equal.sym(Cd.Val, Gh.val(sg, Gh.ng(es, i)), P.nthv(i, Gh.val(sg, es)), Gh.ng.val(es, i, sg)) :
    K.KR(kd, N.St(Cd.Code.open{Nv.Atom.e(), c}, P.en1(Cd.Val.con{P.nthv(i, Gh.val(sg, es)), Cd.Val.nil{}}), fs), N.St(c, Cd.Val.con{Cd.Val.con{_, Cd.Val.nil{}}, Cd.Val.con{_, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, fs))
  (1n, {==})

def var.w(+es: Gh.G, +i: Nat, +F: Nat) -> {1n+Nat.add(Wt.nw(Wt.gws(es), i), F) == 1n+Nat.add(Wt.gw(Gh.ng(es, i)), F) : Nat}:
  Equal.cong(Nat, Nat, n => 1n+Nat.add(n, F), Wt.nw(Wt.gws(es), i), Wt.gw(Gh.ng(es, i)), Equal.sym(Nat, Wt.gw(Gh.ng(es, i)), Wt.nw(Wt.gws(es), i), Wt.ng.w(es, i)))

def var.no(+ds: List<&2, Bk.Def>, +i: Nat, +es: Gh.G, h: Sigma<&2, &2, Nat, j => {Gh.ng(es, i) == Gh.G.bad{j} : Gh.G}>) -> E.No(ds, El.Env.sub(Gh.te(es), i)):
  (+j, e) = h
  %Gh.ng.tm(es, i) : E.No(ds, _)
  %Equal.sym(Gh.G, Gh.ng(es, i), Gh.G.bad{j}, e) : E.No(ds, Gh.tm(_))
  ({==}, {==})

def ev.var(t: Maybe<&2, Bool>, +i: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +e: {List.get(&2, Bool, Gh.tns(es), i) == t : Maybe<&2, Bool>}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Var{i}, es, fs}>:
  match t:
    case Some{False{}}:
      +g = Gh.ng(es, i)
      +s = {S.Cf.ev{Bk.Term.Var{i}, es, fs} : S.Cf}
      S.Res.go{S.Cf.ret{g, fs}, {==}, (Gh.ng.full(es, i, ds, hs, e), Gh.ng.wf(es, i, ds, hs), hf),
        K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)),
        Bd.bl(K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), ds, s, S.Cf.ret{g, fs}, kf, Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), El.Env.sub(Gh.te(es), i), hf, (%Gh.ng.tm(es, i) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), _); Wd.val(g, ds, Nv.Sigs.of(ds), Gh.ng.wf(es, i, ds, hs)) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), El.Env.sub(Gh.te(es), i))))),
        (%var.eq(ds, kf, i, es, fs, Some{False{}}, e) : K.KE(Nv.Book.code(ds), _, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)));
          K.ke.pre(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)), N.St(Cd.Code.ret{Cd.Atom.loc{1n}}, Cd.Val.con{Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)),
            var.open(i, es, Nv.Sigs.of(ds), Cd.Code.ret{Cd.Atom.loc{1n}}, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), (0n, {==})) : K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)))),
        S3.rv.lift(ds, fs, hf, El.Env.sub(Gh.te(es), i), S.mw(s), Gh.tm(g), S.fw(fs), Cx.Pg.same{Equal.sym(Bk.Term, Gh.tm(g), El.Env.sub(Gh.te(es), i), Gh.ng.tm(es, i)), Wt.nw(Wt.gws(es), i), {==}}), {==},
        S.mid.fr(ds, kf, S.kst(ds, s, kf), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), fs, hf, (%var.eq(ds, kf, i, es, fs, Some{False{}}, e) : Ca.Last(Nv.Book.code(ds), _, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs, kf));
          Ca.last.trans(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)), N.St(Cd.Code.ret{Cd.Atom.loc{1n}}, Cd.Val.con{Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs, kf), Ca.stays.kr(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)), N.St(Cd.Code.ret{Cd.Atom.loc{1n}}, Cd.Val.con{Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, S.kfs(Nv.Sigs.of(ds), fs, kf)), var.open(i, es, Nv.Sigs.of(ds), Cd.Code.ret{Cd.Atom.loc{1n}}, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf))), (0n, ({==}, ({==}, {==}))))))}
    case Some{True{}}:
      +g = Gh.ng(es, i)
      +s = {S.Cf.ev{Bk.Term.Var{i}, es, fs} : S.Cf}
      S3.go.raw(ds, kf, s, g, fs, {==}, Gh.ng.wf(es, i, ds, hs), hf,
        K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)),
        Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), El.Env.sub(Gh.te(es), i), hf, (%Gh.ng.tm(es, i) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), _); Wd.val(g, ds, Nv.Sigs.of(ds), Gh.ng.wf(es, i, ds, hs)) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), El.Env.sub(Gh.te(es), i)))),
        (%var.eq(ds, kf, i, es, fs, Some{True{}}, e) : K.KE(Nv.Book.code(ds), _, Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)));
          K.ke.pre(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.eval{Cd.Atom.loc{1n}}}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)), N.St(Cd.Code.eval{Cd.Atom.loc{1n}}, Cd.Val.con{Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)),
            var.open(i, es, Nv.Sigs.of(ds), Cd.Code.eval{Cd.Atom.loc{1n}}, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), (0n, {==})) : K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)))),
        S3.rv.lift(ds, fs, hf, El.Env.sub(Gh.te(es), i), S.mw(s), Gh.tm(g), Nat.add(Wt.gw(g), S.fw(fs)), Cx.Pg.same{Equal.sym(Bk.Term, Gh.tm(g), El.Env.sub(Gh.te(es), i), Gh.ng.tm(es, i)), 0n, var.w(es, i, S.fw(fs))}), S.mid.fr(ds, kf, S.kst(ds, s, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), fs, hf, (%var.eq(ds, kf, i, es, fs, Some{True{}}, e) : Ca.Last(Nv.Book.code(ds), _, Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs, kf));
          Ca.last.trans(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.eval{Cd.Atom.loc{1n}}}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)), N.St(Cd.Code.eval{Cd.Atom.loc{1n}}, Cd.Val.con{Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs, kf), Ca.stays.kr(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.eval{Cd.Atom.loc{1n}}}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)), N.St(Cd.Code.eval{Cd.Atom.loc{1n}}, Cd.Val.con{Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, S.kfs(Nv.Sigs.of(ds), fs, kf)), var.open(i, es, Nv.Sigs.of(ds), Cd.Code.eval{Cd.Atom.loc{1n}}, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf))), (0n, ({==}, ({==}, {==})))))))
    case None{}:
      +s = {S.Cf.ev{Bk.Term.Var{i}, es, fs} : S.Cf}
      S.res.stuck(ds, kf, s, fs, hf, (%var.eq(ds, kf, i, es, fs, None{}, e) : K.KH(Nv.Book.code(ds), _, S.kfs(Nv.Sigs.of(ds), fs, kf)); (1n, ({==}, {==})) : K.KH(Nv.Book.code(ds), S.kst(ds, s, kf), S.kfs(Nv.Sigs.of(ds), fs, kf))),
        S3.st.lift(ds, fs, hf, El.Env.sub(Gh.te(es), i), S3.no.stk(ds, El.Env.sub(Gh.te(es), i), var.no(ds, i, es, Gh.ng.none(es, i, e)))))

# Names
# -----

def ref.eq(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +es: Gh.G, +fs: List<&2, S.Fr>, -t: Maybe<&2, Nv.Sig>, e: {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == t : Maybe<&2, Nv.Sig>}) ->
  {N.St(Nv.Out.code(Nv.Ref.out(k, t)), P.en1(P.pick(N.ms(Nv.Ref.out(k, t)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Ref{k}, es, fs}, kf) : Cd.Step}:
  %e : {N.St(Nv.Out.code(Nv.Ref.out(k, _)), P.en1(P.pick(N.ms(Nv.Ref.out(k, _)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Ref{k}, es, fs}, kf) : Cd.Step}
  {==}

def ref.no.go(m: Maybe<Bk.Def>, -ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, e: {El.Book.get(ds, k) == m : Maybe<Bk.Def>}, h: {Gh.bod(m) == None{} : Maybe<Bk.Term>}) -> {El.Eval.callWalk(ds, Bk.Term.Ref{k}) == None{} : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, k), None{}, e) : {El.Eval.callWalk.def(_, Nil{}) == None{} : Maybe<Maybe<Bk.Term>>}
      {==}
    case Some{Bk.Def{_, _, v, _}}:
      Cx.tm.no({El.Eval.callWalk(ds, Bk.Term.Ref{k}) == None{} : Maybe<Maybe<Bk.Term>>}, v, Equal.sym(Maybe<Bk.Term>, Some{v}, None{}, h))

def ref.no(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {Gh.bod(El.Book.get(ds, k)) == None{} : Maybe<Bk.Term>}) -> E.No(ds, Bk.Term.Ref{k}):
  +w = {ref.no.go(El.Book.get(ds, k), ds, k, {==}, h) : {El.Eval.callWalk(ds, Bk.Term.Ref{k}) == None{} : Maybe<Maybe<Bk.Term>>}}
  ((%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), None{}, w) : {El.Eval.call.if(True{}, _) == None{} : Maybe<Bk.Term>}; {==} : {El.Eval.step(ds, Bk.Term.Ref{k}) == None{} : Maybe<Bk.Term>}),
    (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), None{}, w) : {El.Eval.waits(_) == False{} : Bool}; {==} : {El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == False{} : Bool}))

# the code of a def that is no function starts
def ref.run.k(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +fs: List<&2, Cd.Frame>, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {Nv.Term.is_fun(v) == False{} : Bool}) ->
  K.KE(Nv.Book.code(ds), N.St(Cd.Code.jump{k}, P.en1(Cd.Val.nil{}), fs), Pd.stP(Nv.Sigs.of(ds), v, Gh.G.nil{}, Some{k}, Cd.Val.nil{}, Nil{}, Pd.Pn.args{Nil{}}, fs), Sp.Frames.words(fs)):
  +o = Pd.OU(Nv.Sigs.of(ds), v, Gh.G.nil{}, Some{k}, Nil{})
  +E = {Cd.Val.con{Cd.Val.nil{}, Cd.Val.con{Cd.Val.nil{}, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}} : Cd.Val}
  %Equal.sym(Cd.Val, P.pick(N.ms(o), Cd.Val.nil{}), Cd.Val.nil{}, Mk.le.pick(N.ms(o), Mk.ms.le(v, Nv.Sigs.of(ds), Nil{}, Some{k}, None{}, Nil{}))) :
    K.KE(Nv.Book.code(ds), N.St(Cd.Code.jump{k}, P.en1(Cd.Val.nil{}), fs), N.St(Nv.Out.code(o), P.env2(Nil{}, Some{k}, Cd.Val.nil{}, _, Cd.Val.nil{}), fs), Sp.Frames.words(fs))
  (1n, (%Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.run{k, Sg.rcode(Nv.Sigs.of(ds), k, v)}}, Sg.find.run(ds, k, v, hb, ht)) :
      {K.At.add(Some{Sp.Frames.words(fs)}, K.path(1n, Nv.Book.code(ds), Cd.Step.jump(_, fs))) == K.At{N.St(Nv.Out.code(o), E, fs), Sp.Frames.words(fs)} : K.At}; {==}
    : {K.path(2n, Nv.Book.code(ds), N.St(Cd.Code.jump{k}, P.en1(Cd.Val.nil{}), fs)) == K.At{N.St(Nv.Out.code(o), E, fs), Sp.Frames.words(fs)} : K.At}))

def ref.run.g(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +fs: List<&2, Cd.Frame>, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {Nv.Term.is_fun(v) == False{} : Bool}) ->
  Ca.Goes(Nv.Book.code(ds), N.St(Cd.Code.jump{k}, P.en1(Cd.Val.nil{}), fs), Pd.stP(Nv.Sigs.of(ds), v, Gh.G.nil{}, Some{k}, Cd.Val.nil{}, Nil{}, Pd.Pn.args{Nil{}}, fs)):
  +o = Pd.OU(Nv.Sigs.of(ds), v, Gh.G.nil{}, Some{k}, Nil{})
  +E = {Cd.Val.con{Cd.Val.nil{}, Cd.Val.con{Cd.Val.nil{}, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}} : Cd.Val}
  %Equal.sym(Cd.Val, P.pick(N.ms(o), Cd.Val.nil{}), Cd.Val.nil{}, Mk.le.pick(N.ms(o), Mk.ms.le(v, Nv.Sigs.of(ds), Nil{}, Some{k}, None{}, Nil{}))) :
    Ca.Goes(Nv.Book.code(ds), N.St(Cd.Code.jump{k}, P.en1(Cd.Val.nil{}), fs), N.St(Nv.Out.code(o), P.env2(Nil{}, Some{k}, Cd.Val.nil{}, _, Cd.Val.nil{}), fs))
  (1n, (%Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.run{k, Sg.rcode(Nv.Sigs.of(ds), k, v)}}, Sg.find.run(ds, k, v, hb, ht)) :
      K.P2({Ca.calm(1n, Nv.Book.code(ds), Cd.Step.jump(_, fs)) == True{} : Bool}, {Cd.State.run(1n, Nv.Book.code(ds), Cd.Step.jump(_, fs)) == N.St(Nv.Out.code(o), E, fs) : Cd.Step}); ({==}, {==})))

# the value of a function's name
def ref.fn(n: Maybe<&2, Nat>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -es: Gh.G, +fs: List<&2, Cd.Frame>, h: {Cd.Val.glo(Cd.Def.find(Nv.Book.code(ds), k)) == Some{Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}) ->
  Ca.Kv(Nv.Book.code(ds), N.St(Nv.Out.code(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n)})), P.en1(P.pick(N.ms(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n)})), Gh.val(Nv.Sigs.of(ds), es))), fs), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), fs):
  match n:
    case Some{1n+_}:
      Rk.glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), fs, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), h)
    case Some{0n}:
      Rk.glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), fs, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), h)
    case None{}:
      Rk.glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), fs, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), h)

# the walk of a def that is no function, which is one step of Eval
def run.t(+s0: Cd.Step, -t0: Bk.Term, -w0: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +k: List<&2, Word(8n)>, +v: Bk.Term, +fs: List<&2, S.Fr>, +nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds),
  +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {Nv.Term.is_fun(v) == False{} : Bool}, +w: Nat, b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), +k0: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w),
  +ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), Bk.Term.Ref{k}) == S.tms(s) : Bk.Term},
  r: Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), Some{k}, Cd.Val.nil{}, s0, t0, w0, W.WP(v, Nil{}, Nil{}), S.kfs(Nv.Sigs.of(ds), fs, kf), S.fw(fs)>, +g0: Ca.Goes(Nv.Book.code(ds), S.kst(ds, s, kf), s0)) -> S.Res<ds, kf, s>:
  match r:
    case Kt.KW.leaf{+u, +es, +xs, hs, hx, +k1, e}:
      Sk.to.leaf(xs, ds, kf, s, fs, nf, hf, u, es, True{}, hs, hx, w, b0, K.ke.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), w, 0n, k0, k1),
        Sk.rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Bk.Term.Ref{k}), S.mw(s), Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n))), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))), S.al(fs), ea, et,
          S3.rv.lift(ds, fs, hf, Bk.Term.Ref{k}, S.mw(s), El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n)), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))),
            Cx.Pg.steps{0n, Sk.leaf.ref(ds, k, v, hb, u, Gh.te(es), Pd.agx(xs), e)})), S.Mid.goes{Ca.goes.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), g0, Ca.stays.kr(Nv.Book.code(ds), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), k1))})
    case Kt.KW.wait{+u, +es, _, _, _, e}:
      K.ff(S.Res<ds, kf, s>, Equal.trans(Bool, False{}, Ar.is_wait(W.WP(v, Nil{}, Nil{})), True{}, Equal.sym(Bool, Ar.is_wait(W.WP(v, Nil{}, Nil{})), False{}, Kd.run.waits(v, ht)), Equal.cong(W.WR, Bool, z => Ar.is_wait(z), W.WP(v, Nil{}, Nil{}), W.WR.waits{u, Gh.te(es)}, e)))
    case Kt.KW.none{+k1, e}:
      S.Res.stuck{w, K.kp.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.stuck{}, w, 0n, K.ke.kp(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w, k0), K.kh.kr(Nv.Book.code(ds), s0, S.kfs(Nv.Sigs.of(ds), fs, kf), k1)),
        Sk.st.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Bk.Term.Ref{k}), ea, et, S3.st.lift(ds, fs, hf, Bk.Term.Ref{k}, S3.no.stk(ds, Bk.Term.Ref{k}, Sk.none.ref(ds, k, v, hb, e)))), S.Halts.on{fs, hf, K.kg.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, S.kfs(Nv.Sigs.of(ds), fs, kf), w, K.ke.kp(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w, k0), K.kh.kg(Nv.Book.code(ds), s0, S.kfs(Nv.Sigs.of(ds), fs, kf), k1))}, S.mid.fr(ds, kf, S.kst(ds, s, kf), Cd.Step.stuck{}, fs, hf, Ca.last.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.stuck{}, S.kfs(Nv.Sigs.of(ds), fs, kf), Ca.goes.stays(Nv.Book.code(ds), S.kst(ds, s, kf), s0, g0), Ca.last.kh(Nv.Book.code(ds), s0, S.kfs(Nv.Sigs.of(ds), fs, kf), k1)))}

def ev.ref.v(tk: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: {Nv.Term.is_fun(v) == tk : Bool}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Ref{k}, es, fs}>:
  match tk:
    case True{}:
      +s = {S.Cf.ev{Bk.Term.Ref{k}, es, fs} : S.Cf}
      +g = {Gh.G.ref{k, v} : Gh.G}
      +kv = {(%ref.eq(ds, kf, k, es, fs, Some{Nv.Sig.of(True{}, Nv.Term.arity(v))}, (%ht : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Some{Nv.Sig.of(_, Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>}; Rk.sig.at(ds, k, Some{v}, hb) : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Some{Nv.Sig.of(True{}, Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>})) : Ca.Kv(Nv.Book.code(ds), _, Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf));
          ref.fn(Nv.Term.arity(v), ds, k, v, es, S.kfs(Nv.Sigs.of(ds), fs, kf), Sg.glo.val(ds, k, v, hb, ht)) : Ca.Kv(Nv.Book.code(ds), S.kst(ds, s, kf), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf))) : Ca.Kv(Nv.Book.code(ds), S.kst(ds, s, kf), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf))}
      S3.go.x(ds, kf, s, S.Cf.ret{g, fs}, {==}, ({==}, (hb, ht), hf),
        Pk.kb.kv(Nv.Book.code(ds), S.kst(ds, s, kf), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf), S.Bo(S.tms(s), kf), Ca.kv.path(Nv.Book.code(ds), S.kst(ds, s, kf), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf), kv), Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), Bk.Term.Ref{k}, hf, {==})),
        S3.rv.lift(ds, fs, hf, Bk.Term.Ref{k}, S.mw(s), Bk.Term.Ref{k}, S.fw(fs), Cx.Pg.same{{==}, 0n, {==}}), {==}, S.mid.fr(ds, kf, S.kst(ds, s, kf), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), fs, hf, Ca.kv.last(Nv.Book.code(ds), S.kst(ds, s, kf), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf), kv)))
    case False{}:
      +s = {S.Cf.ev{Bk.Term.Ref{k}, es, fs} : S.Cf}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +p = {Pd.Pn.args{Nil{}} : Pd.Pn}
      +w0 = Kt.uwP(v, Gh.G.nil{}, p, Nil{}, S.fw(fs))
      +s0 = Pd.stP(Nv.Sigs.of(ds), v, Gh.G.nil{}, Some{k}, Cd.Val.nil{}, Nil{}, p, kf2)
      run.t(s0, El.Term.subst(v, Nil{}, 0n), w0, ds, kf, s, k, v, fs, {==}, hf, hb, ht, Sp.Frames.words(kf2), Bd.only(fs, ds, kf, Bk.Term.Ref{k}, hf),
        (%ref.eq(ds, kf, k, es, fs, Some{Nv.Sig.run{}}, (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Rk.sig.at(ds, k, Some{v}, hb)) : {_ == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>};
              (%Equal.sym(Bool, Nv.Term.is_fun(v), False{}, ht) : {Some{Nv.Sig.of(_, Nv.Term.arity(v))} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}; {==} : {Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}) : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>})) : K.KE(Nv.Book.code(ds), _, s0, Sp.Frames.words(kf2));
          ref.run.k(ds, k, v, kf2, hb, ht) : K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Sp.Frames.words(kf2))),
        {==}, {==}, Kb.kw(v, ds, Nv.Sigs.of(ds), Nv.Book.code(ds), Some{k}, Cd.Val.nil{}, Nil{}, kf2, S.fw(fs), w0, Gh.G.nil{}, p, {==}, {==}, {==}, Kb.mw.is(v, Gh.G.nil{}, p, Nil{}, S.fw(fs)), {==}, {==}),
        (%ref.eq(ds, kf, k, es, fs, Some{Nv.Sig.run{}}, (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Rk.sig.at(ds, k, Some{v}, hb)) : {_ == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>};
              (%Equal.sym(Bool, Nv.Term.is_fun(v), False{}, ht) : {Some{Nv.Sig.of(_, Nv.Term.arity(v))} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}; {==} : {Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}) : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>})) : Ca.Goes(Nv.Book.code(ds), _, s0);
          ref.run.g(ds, k, v, kf2, hb, ht) : Ca.Goes(Nv.Book.code(ds), S.kst(ds, s, kf), s0)))

def ev.ref(m: Maybe<Bk.Term>, +k: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Ref{k}, es, fs}>:
  match m:
    case Some{+v}:
      ev.ref.v(Nv.Term.is_fun(v), k, v, ds, kf, es, fs, hs, hf, e, {==})
    case None{}:
      +s = {S.Cf.ev{Bk.Term.Ref{k}, es, fs} : S.Cf}
      S.res.stuck(ds, kf, s, fs, hf, (%ref.eq(ds, kf, k, es, fs, None{}, Rk.sig.at(ds, k, None{}, e)) : K.KH(Nv.Book.code(ds), _, S.kfs(Nv.Sigs.of(ds), fs, kf)); (1n, ({==}, {==})) : K.KH(Nv.Book.code(ds), S.kst(ds, s, kf), S.kfs(Nv.Sigs.of(ds), fs, kf))),
        S3.st.lift(ds, fs, hf, Bk.Term.Ref{k}, S3.no.stk(ds, Bk.Term.Ref{k}, ref.no(ds, k, e))))
