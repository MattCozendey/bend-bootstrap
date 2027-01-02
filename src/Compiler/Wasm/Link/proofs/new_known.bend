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
    case Em.Known.no{} Em.Known.yes{}:
      {==}
    case Em.Known.no{} Em.Known.part{}:
      {==}
    case Em.Known.yes{} Em.Known.no{}:
      {==}
    case Em.Known.yes{} Em.Known.yes{}:
      {==}
    case Em.Known.yes{} Em.Known.part{}:
      {==}
    case Em.Known.part{} Em.Known.no{}:
      {==}
    case Em.Known.part{} Em.Known.yes{}:
      {==}
    case Em.Known.part{} Em.Known.part{}:
      {==}

def not.no.if(b: Bool, h: {is_no(Em.Known.if(b)) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, True{}, b, h)

# all of them are Data
def yes.all(es: List<&2, Nt.Exp>, +us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: {is_yes(Em.Exps.known(es)) == True{} : Bool}) -> {Nt.Wd.all_data(us) == True{} : Bool}:
  match es:
    case Nil{}:
      %K.some.inj(Sa.Wds(), es, us, eu) : {Nt.Wd.all_data(_) == True{} : Bool}
      {==}
    case Con{+e, +rest}:
      {\{Tuple: +w2 => \{Tuple: +vs2 => \{Tuple: a3 => \{Tuple: b3 => c => (+hh = {(%{\{Em.Known.no: \{Em.Known.no: {==}; \{Em.Known.yes: {==}; \{Em.Known.part: {==}; \{}}}}; \{Em.Known.yes: \{Em.Known.no: {==}; \{Em.Known.yes: {==}; \{Em.Known.part: {==}; \{}}}}; \{Em.Known.part: \{Em.Known.no: {==}; \{Em.Known.yes: {==}; \{Em.Known.part: {==}; \{}}}}; \{}}}} : @a22: Em.Known -> @b22: Em.Known -> {is_yes(Em.Known.and(a22, b22)) == Bool.and(is_yes(a22), is_yes(b22)) : Bool}}(Em.Exp.known(e), Em.Exps.known(rest)) : {_ == True{} : Bool}; h : {Bool.and(is_yes(Em.Exp.known(e)), is_yes(Em.Exps.known(rest))) == True{} : Bool}) : {Bool.and(is_yes(Em.Exp.known(e)), is_yes(Em.Exps.known(rest))) == True{} : Bool}}; %c : {Nt.Wd.all_data(_) == True{} : Bool}; K.and.i(Nt.Wd.is_data(w2), Nt.Wd.all_data(vs2), {\{Nt.Exp.imm: +x => a2 => h3 => (%K.some.inj(Nt.Wd, x, w2, a2) : {Nt.Wd.is_data(_) == True{} : Bool}; By.bool(Nt.Wd.is_data(x), b2 => @h2: {is_yes(Em.Known.if(b2)) == True{} : Bool} -> {b2 == True{} : Bool}, h2 => {==}, h2 => h2)(h3)); \{Nt.Exp.loc: _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == True{} : Bool}, h3); \{Nt.Exp.reg: _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == True{} : Bool}, h3); \{Nt.Exp.load: _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == True{} : Bool}, h3); \{Nt.Exp.field: _ => _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == True{} : Bool}, h3); \{Nt.Exp.byte: _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == True{} : Bool}, h3); \{Nt.Exp.op: _ => _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == True{} : Bool}, h3); \{Nt.Exp.if: _ => _ => _ => _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == True{} : Bool}, h3); \{}}}}}}}}} : @e2: Nt.Exp -> @a2: {Nt.Exp.run(e2, ws, m, gs, pages) == Some{w2} : Maybe<&2, Nt.Wd>} -> @h3: {is_yes(Em.Exp.known(e2)) == True{} : Bool} -> {Nt.Wd.is_data(w2) == True{} : Bool}}(e, a3, K.and.l(is_yes(Em.Exp.known(e)), is_yes(Em.Exps.known(rest)), hh)), yes.all(rest, vs2, ws, m, gs, pages, b3, K.and.r(is_yes(Em.Exp.known(e)), is_yes(Em.Exps.known(rest)), hh)))); \{}}; \{}}; \{}}; \{}} : @q4: Sigma<&2, &2, Nt.Wd, w3 => Sigma<&2, &2, Sa.Wds(), vs3 => K.P2({Nt.Exp.run(e, ws, m, gs, pages) == Some{w3} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.runs(rest, ws, m, gs, pages) == Some{vs3} : Maybe<&2, Sa.Wds()>}, {Con{w3, vs3} == us : Sa.Wds()}))>> -> {Nt.Wd.all_data(us) == True{} : Bool}}(Ie.cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu))

# one of them is not
def no.all(es: List<&2, Nt.Exp>, +us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: {is_no(Em.Exps.known(es)) == True{} : Bool}) -> {Nt.Wd.all_data(us) == False{} : Bool}:
  match es:
    case Nil{}:
      K.ff({Nt.Wd.all_data(us) == False{} : Bool}, h)
    case Con{+e, +rest}:
      {\{Tuple: +w2 => \{Tuple: +vs2 => \{Tuple: +a3 => \{Tuple: +b5 => c => (%c : {Nt.Wd.all_data(_) == False{} : Bool}; By.bool(is_no(Em.Exp.known(e)), b22 => @h22: {Bool.or(b22, is_no(Em.Exps.known(rest))) == True{} : Bool} -> @f2: ({b22 == True{} : Bool} -> {Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(vs2)) == False{} : Bool}) -> {Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(vs2)) == False{} : Bool}, h22 => f2 => f2({==}), h22 => f2 => By.bool(Nt.Wd.is_data(w2), b3 => {Bool.and(b3, Nt.Wd.all_data(vs2)) == False{} : Bool}, no.all(rest, vs2, ws, m, gs, pages, b5, h22), {==}))((%no.and(Em.Exp.known(e), Em.Exps.known(rest)) : {_ == True{} : Bool}; h : {Bool.or(is_no(Em.Exp.known(e)), is_no(Em.Exps.known(rest))) == True{} : Bool}))(k2 => By.bool(Nt.Wd.is_data(w2), b4 => @h32: {b4 == False{} : Bool} -> {Bool.and(b4, Nt.Wd.all_data(vs2)) == False{} : Bool}, h32 => K.ft({Nt.Wd.all_data(vs2) == False{} : Bool}, h32), h32 => {==})({\{Nt.Exp.imm: +x => a2 => h3 => (%K.some.inj(Nt.Wd, x, w2, a2) : {Nt.Wd.is_data(_) == False{} : Bool}; By.bool(Nt.Wd.is_data(x), b2 => @h2: {is_no(Em.Known.if(b2)) == True{} : Bool} -> {b2 == False{} : Bool}, h2 => Equal.sym(Bool, False{}, True{}, h2), h2 => {==})(h3)); \{Nt.Exp.loc: _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == False{} : Bool}, h3); \{Nt.Exp.reg: _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == False{} : Bool}, h3); \{Nt.Exp.load: _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == False{} : Bool}, h3); \{Nt.Exp.field: _ => _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == False{} : Bool}, h3); \{Nt.Exp.byte: _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == False{} : Bool}, h3); \{Nt.Exp.op: _ => _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == False{} : Bool}, h3); \{Nt.Exp.if: _ => _ => _ => _ => _ => a2 => h3 => K.ff({Nt.Wd.is_data(w2) == False{} : Bool}, h3); \{}}}}}}}}} : @e2: Nt.Exp -> @a2: {Nt.Exp.run(e2, ws, m, gs, pages) == Some{w2} : Maybe<&2, Nt.Wd>} -> @h3: {is_no(Em.Exp.known(e2)) == True{} : Bool} -> {Nt.Wd.is_data(w2) == False{} : Bool}}(e, a3, k2)))); \{}}; \{}}; \{}}; \{}} : @q4: Sigma<&2, &2, Nt.Wd, w3 => Sigma<&2, &2, Sa.Wds(), vs3 => K.P2({Nt.Exp.run(e, ws, m, gs, pages) == Some{w3} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.runs(rest, ws, m, gs, pages) == Some{vs3} : Maybe<&2, Sa.Wds()>}, {Con{w3, vs3} == us : Sa.Wds()}))>> -> {Nt.Wd.all_data(us) == False{} : Bool}}(Ie.cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu))
