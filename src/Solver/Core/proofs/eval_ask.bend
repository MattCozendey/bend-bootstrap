import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../store.bend as S
import ../eval.bend as E
import ./array.bend as Ar
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./eval_num.bend as Nu
import ./eval_store.bend as Es

# The bodies that a rule rests on
# ================================
#
# A rule asks for the bodies of the defs that it rests on at each use: a good state is still there, and with
# each body that it got, the def is the one that the rule rests on.

type Asked<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -P: Data> is Data:
  Asked{m2: St.M, b: Bool, e: {r == (St.st(m2), b) : S.St & Bool}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, q: St.If<b, P>}

def Got.open(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case Some{Bk.Def{_, _, _, o}}:
      o
    case None{}:
      False{}

# the body of a def that has the flag, where no check opens it
def flagged(-c: St.Ctx, -w: Mg.Rows, -k: U32, -x: S.Def, -o: Bool, -n: Mg.Name, -T: Bk.Term, -u: Bk.Term, sh: {St.Shut(St.Ctx.N(c)) == True{} : Bool}, so: {Bool.and(St.Shut(St.Ctx.N(c)), o) == False{} : Bool},
  g: {Ev.Book.get(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), k)) == Some{Bk.Def{n, T, u, True{}}} : Maybe<Bk.Def>}, d: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, x>) -> {Es.Part(True{}, o, x) == 0 : U32}:
  match d:
    case St.DefOk.none{e}:
      %Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, e) : {Es.Part(True{}, o, _) == 0 : U32}
      %Equal.sym(Bool, o, False{}, Es.shut_world(St.Ctx.N(c), o, sh, so)) : {Es.Part(True{}, _, S.Def{0, 0, 0, 0}) == 0 : U32}
      {==}
    case St.DefOk.out{kc, _, no}:
      Kt.ff({Es.Part(True{}, o, x) == 0 : U32}, Equal.cong(Maybe<Bk.Def>, Bool, m => Got.open(m), None{}, Some{Bk.Def{n, T, u, True{}}},
        Equal.trans(Maybe<Bk.Def>, None{}, Ev.Book.get(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), k)), Some{Bk.Def{n, T, u, True{}}}, Equal.sym(Maybe<Bk.Def>, Ev.Book.get(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), k)), None{}, no), g)))
    case St.DefOk.shut{sh2, i, t, b, f, e, j, T2, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      %Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : {Es.Part(True{}, o, _) == 0 : U32}
      Es.part_shut(St.Ctx.N(c), o, i, t, b, f, sh, so, op)
    case St.DefOk.some{i, t, b, f, e, j, T2, v, o2, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      %Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : {Es.Part(True{}, o, _) == 0 : U32}
      Es.part_shut(St.Ctx.N(c), o, i, t, b, f, sh, so, Equal.trans(Bool, U32.is_eq(U32.and(f, 1), 1), o2, True{}, op,
        (%gb : {Got.open(_) == True{} : Bool}; %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), k)), Some{Bk.Def{n, T, u, True{}}}, g) : {Got.open(_) == True{} : Bool}; {==})))

# with its body, the def is the one that the rule rests on
def dep_has(-c: St.Ctx, -w: Mg.Rows, -k: U32, -x: S.Def, -o: Bool, -nm: Mg.Name, en: {Mg.Names.get(St.Ctx.N(c), k) == nm : Mg.Name}, -B: Bk.Term, h: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), nm, B>,
  so: {Bool.and(St.Shut(St.Ctx.N(c)), o) == False{} : Bool}, d: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, x>) -> St.If<Bool.not(U32.is_zero(Es.Part(True{}, o, x))), Nu.Has<St.Ctx.ds(c), nm, B>>:
  match h:
    case St.Dep.is{n, T, o1, e}:
      St.If.yes{Nu.Has{n, T, o1, e}}
    case St.Dep.shut{sh, n, T, u, e}:
      St.If.no{(%Equal.sym(U32, Es.Part(True{}, o, x), 0, flagged(c, w, k, x, o, n, T, u, sh, so,
        (%Equal.sym(Mg.Name, Mg.Names.get(St.Ctx.N(c), k), nm, en) : {Ev.Book.get(St.Ctx.ds(c), _) == Some{Bk.Def{n, T, u, True{}}} : Maybe<Bk.Def>}; e), d)) : {Bool.not(U32.is_zero(_)) == False{} : Bool}; {==})}

def if_both(b: Bool, -d: Bool, -P: Data, -Q: Data, p: St.If<b, P>, q: St.If<d, Q>) -> St.If<Bool.and(b, d), Ar.Both<P, Q>>:
  match b p q:
    case False{} _ _:
      St.If.no{{==}}
    case True{} St.If.no{e} _:
      St.If.no{Kt.ft({d == False{} : Bool}, e)}
    case True{} _ St.If.no{e}:
      St.If.no{e}
    case True{} St.If.yes{p} St.If.yes{q}:
      St.If.yes{Ar.Both{p, q}}

def asked_got(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: U32, -r: E.Got, b: Bool, -P: Data, p: St.If<b, P>, -nm: Mg.Name, en: {Mg.Names.get(St.Ctx.N(c), k) == nm : Mg.Name}, -B: Bk.Term, h: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), nm, B>, v: Es.Viewed<c, w, m, k, True{}, r>)
  -> Asked<c, w, m, E.Asked.of(r, b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>:
  match v:
    case Es.Viewed{+x, d, m2, +o, e, so, ok, la}:
      +m2 = m2
      +b = b
      %Equal.sym(E.Got, r, E.Got{St.st(m2), Es.Part(True{}, o, x), Es.Rule(x)}, e) : Asked<c, w, m, E.Asked.of(_, b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>
      Asked{m2, Bool.and(b, Bool.not(U32.is_zero(Es.Part(True{}, o, x)))), {==}, ok, la, if_both(b, Bool.not(U32.is_zero(Es.Part(True{}, o, x))), P, Nu.Has<St.Ctx.ds(c), nm, B>, p, dep_has(c, w, k, x, o, nm, en, B, h, so, d))}

def asked(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, b: Bool, -P: Data, p: St.If<b, P>, -nm: Mg.Name, en: {Mg.Names.get(St.Ctx.N(c), k) == nm : Mg.Name}, -B: Bk.Term, h: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), nm, B>, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool})
  -> Asked<c, w, m, E.Asked.of(E.Def.body(St.st(m), k), b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>:
  +b = b
  %Es.ask_body(St.st(m), k) : Asked<c, w, m, E.Asked.of(_, b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>
  asked_got(c, w, m, k, Es.Def.ask(St.st(m), k, 1, True{}), b, P, p, nm, en, B, h, Es.viewed(c, w, m, ok, k, 1, True{}, hk))

def asked_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -m1: St.M, -r: S.St & Bool, -P: Data, la: St.Later<w, m, w, m1>, a: Asked<c, w, m1, r, P>) -> Asked<c, w, m, r, P>:
  match a:
    case Asked{m2, b, e, ok, la2, q}:
      Asked{m2, b, e, ok, Sl.later_trans(w, m, w, m1, w, m2, la, la2), q}

def asked_next(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +k: U32, -P: Data, -nm: Mg.Name, en: {Mg.Names.get(St.Ctx.N(c), k) == nm : Mg.Name}, -B: Bk.Term, h: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), nm, B>, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, -r: S.St & Bool, a: Asked<c, w, m, r, P>)
  -> Asked<c, w, m, E.Asked.next(r, k), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>:
  match a:
    case Asked{+m2, +b, e, ok, la, q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : Asked<c, w, m, E.Asked.next(_, k), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>
      asked_later(c, w, m, m2, E.Asked.of(E.Def.body(St.st(m2), k), b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>, la, asked(c, w, m2, ok, k, b, P, q, nm, en, B, h, hk))
