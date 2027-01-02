# Link: what Emit knows of the Data flag
# ======================================
#
# yes.all, no.all: when the constants among the words of a cell say whether it is Data, they
# are right.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ./state.bend as Sa
import ./ins_exps.bend as Ie
import ../../../../Shared/proofs/split.bend as By

# What Emit knows of the flag
# ---------------------------

def is_yes(k: Em.Known) -> Bool:
  match k:
    case Em.Known.yes{}:
      True{}
    case _:
      False{}

def is_no(k: Em.Known) -> Bool:
  match k:
    case Em.Known.no{}:
      True{}
    case _:
      False{}

def no.and(a: Em.Known, b: Em.Known) -> {is_no(Em.Known.and(a, b)) == Bool.or(is_no(a), is_no(b)) : Bool}:
  match a b:
    case Em.Known.no{} Em.Known.no{}:
      {==}
    case _ Em.Known.yes{}:
      {==}
    case _ Em.Known.part{}:
      {==}
    case Em.Known.yes{} Em.Known.no{}:
      {==}
    case Em.Known.part{} Em.Known.no{}:
      {==}
def not.no.if(b: Bool, h: K.No(is_no(Em.Known.if(b)))) -> K.Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, True{}, b, h)

# all of them are Data
def yes.all(es: List<&2, Nt.Exp>, +us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: K.Yes(is_yes(Em.Exps.known(es)))) -> K.Yes(Nt.Wd.all_data(us)):
  match es:
    case Nil{}:
      %K.some.inj(Sa.Wds(), es, us, eu) : K.Yes(Nt.Wd.all_data(_))
      {==}
    case Con{+e, +rest}:
      +t3 = is_yes(Em.Exp.known(e))
      -t2 = is_yes(Em.Exps.known(rest))
      {\{Tuple: +w2 => (-t1 = K.Yes(Nt.Wd.is_data(w2)); \{Tuple: +vs2 => \{Tuple: a3 => \{Tuple: b3 => c => (+hh = {(%{\{Em.Known.no: \{Em.Known.no: {==}; \{Em.Known.yes: {==}; \{Em.Known.part: {==}; \{}}}}; \{Em.Known.yes: \{Em.Known.no: {==}; \{Em.Known.yes: {==}; \{Em.Known.part: {==}; \{}}}}; \{Em.Known.part: \{Em.Known.no: {==}; \{Em.Known.yes: {==}; \{Em.Known.part: {==}; \{}}}}; \{}}}} : @a22: Em.Known -> @b22: Em.Known -> {is_yes(Em.Known.and(a22, b22)) == Bool.and(is_yes(a22), is_yes(b22)) : Bool}}(Em.Exp.known(e), Em.Exps.known(rest)) : K.Yes(_); h : K.Yes(Bool.and(t3, t2))) : K.Yes(Bool.and(t3, t2))}; %c : K.Yes(Nt.Wd.all_data(_)); K.and.i(Nt.Wd.is_data(w2), Nt.Wd.all_data(vs2), {\{Nt.Exp.imm: +x => a2 => h3 => (%K.some.inj(Nt.Wd, x, w2, a2) : K.Yes(Nt.Wd.is_data(_)); By.bool(Nt.Wd.is_data(x), b2 => @h2: K.Yes(is_yes(Em.Known.if(b2))) -> K.Yes(b2), h2 => {==}, h2 => h2)(h3)); \{Nt.Exp.loc: _ => a2 => h3 => K.ff(t1, h3); \{Nt.Exp.reg: _ => a2 => h3 => K.ff(t1, h3); \{Nt.Exp.load: _ => _ => a2 => h3 => K.ff(t1, h3); \{Nt.Exp.field: _ => _ => _ => a2 => h3 => K.ff(t1, h3); \{Nt.Exp.byte: _ => _ => a2 => h3 => K.ff(t1, h3); \{Nt.Exp.op: _ => _ => _ => a2 => h3 => K.ff(t1, h3); \{Nt.Exp.if: _ => _ => _ => _ => _ => a2 => h3 => K.ff(t1, h3); \{}}}}}}}}} : @e2: Nt.Exp -> @a2: {Nt.Exp.run(e2, ws, m, gs, pages) == Some{w2} : Maybe<&2, Nt.Wd>} -> @h3: K.Yes(is_yes(Em.Exp.known(e2))) -> t1}(e, a3, K.and.l(t3, t2, hh)), yes.all(rest, vs2, ws, m, gs, pages, b3, K.and.r(t3, t2, hh)))); \{}}; \{}}; \{}}); \{}} : @q4: Sigma<&2, &2, Nt.Wd, w3 => Sigma<&2, &2, Sa.Wds(), vs3 => K.P2({Nt.Exp.run(e, ws, m, gs, pages) == Some{w3} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.runs(rest, ws, m, gs, pages) == Some{vs3} : Maybe<&2, Sa.Wds()>}, {Con{w3, vs3} == us : Sa.Wds()}))>> -> K.Yes(Nt.Wd.all_data(us))}(Ie.cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu))

# one of them is not
def no.all(es: List<&2, Nt.Exp>, +us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: K.Yes(is_no(Em.Exps.known(es)))) -> K.No(Nt.Wd.all_data(us)):
  match es:
    case Nil{}:
      K.ff(K.No(Nt.Wd.all_data(us)), h)
    case Con{+e, +rest}:
      {\{Tuple: +w2 => (+t1 = Nt.Wd.is_data(w2); \{Tuple: +vs2 => (-t2 = Nt.Wd.all_data(vs2); \{Tuple: a3 => \{Tuple: b5 => c => (%c : K.No(Nt.Wd.all_data(_)); By.bool(is_no(Em.Exp.known(e)), b22 => @h22: K.Yes(Bool.or(b22, is_no(Em.Exps.known(rest)))) -> @f2: (K.Yes(b22) -> K.No(Bool.and(t1, t2))) -> K.No(Bool.and(t1, t2)), h22 => f2 => f2({==}), h22 => f2 => By.bool(t1, b3 => K.No(Bool.and(b3, t2)), no.all(rest, vs2, ws, m, gs, pages, b5, h22), {==}))((%no.and(Em.Exp.known(e), Em.Exps.known(rest)) : K.Yes(_); h : K.Yes(Bool.or(is_no(Em.Exp.known(e)), is_no(Em.Exps.known(rest))))))(k2 => By.bool(t1, b4 => @h32: K.No(b4) -> K.No(Bool.and(b4, t2)), h32 => K.ft(K.No(t2), h32), h32 => {==})({\{Nt.Exp.imm: +x => a2 => h3 => (%K.some.inj(Nt.Wd, x, w2, a2) : K.No(Nt.Wd.is_data(_)); By.bool(Nt.Wd.is_data(x), b2 => @h2: K.Yes(is_no(Em.Known.if(b2))) -> K.No(b2), h2 => Equal.sym(Bool, False{}, True{}, h2), h2 => {==})(h3)); \{Nt.Exp.loc: _ => a2 => h3 => K.ff(K.No(t1), h3); \{Nt.Exp.reg: _ => a2 => h3 => K.ff(K.No(t1), h3); \{Nt.Exp.load: _ => _ => a2 => h3 => K.ff(K.No(t1), h3); \{Nt.Exp.field: _ => _ => _ => a2 => h3 => K.ff(K.No(t1), h3); \{Nt.Exp.byte: _ => _ => a2 => h3 => K.ff(K.No(t1), h3); \{Nt.Exp.op: _ => _ => _ => a2 => h3 => K.ff(K.No(t1), h3); \{Nt.Exp.if: _ => _ => _ => _ => _ => a2 => h3 => K.ff(K.No(t1), h3); \{}}}}}}}}} : @e2: Nt.Exp -> @a2: {Nt.Exp.run(e2, ws, m, gs, pages) == Some{w2} : Maybe<&2, Nt.Wd>} -> @h3: K.Yes(is_no(Em.Exp.known(e2))) -> K.No(t1)}(e, a3, k2)))); \{}}; \{}}); \{}}); \{}} : @q4: Sigma<&2, &2, Nt.Wd, w3 => Sigma<&2, &2, Sa.Wds(), vs3 => K.P2({Nt.Exp.run(e, ws, m, gs, pages) == Some{w3} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.runs(rest, ws, m, gs, pages) == Some{vs3} : Maybe<&2, Sa.Wds()>}, {Con{w3, vs3} == us : Sa.Wds()}))>> -> K.No(Nt.Wd.all_data(us))}(Ie.cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu))
