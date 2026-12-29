# Link: what Emit knows of the Data flag
# ======================================
#
# yes.all, no.all: when the constants among the words of a cell say whether it is Data, they
# are right.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ./state.bend as Sa
import ./ins_exps.bend as Ie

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

def yes.and(a: Em.Known, b: Em.Known) -> {is_yes(Em.Known.and(a, b)) == Bool.and(is_yes(a), is_yes(b)) : Bool}:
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

def yes.if(b: Bool, h: {is_yes(Em.Known.if(b)) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def no.if(b: Bool, h: {is_no(Em.Known.if(b)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{}:
      {==}

def not.no.if(b: Bool, h: {is_no(Em.Known.if(b)) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, True{}, False{}, h)

# the word of an expression that Emit knows
def yes.one(e: Nt.Exp, +w: Nt.Wd, -ws: Sa.Wds(), -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, a: {Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, h: {is_yes(Em.Exp.known(e)) == True{} : Bool}) -> {Nt.Wd.is_data(w) == True{} : Bool}:
  match e:
    case Nt.Exp.imm{+x}:
      %K.some.inj(Nt.Wd, x, w, a) : {Nt.Wd.is_data(_) == True{} : Bool}
      yes.if(Nt.Wd.is_data(x), h)
    case Nt.Exp.loc{_}:
      K.ff({Nt.Wd.is_data(w) == True{} : Bool}, h)
    case Nt.Exp.reg{_}:
      K.ff({Nt.Wd.is_data(w) == True{} : Bool}, h)
    case Nt.Exp.load{_, _}:
      K.ff({Nt.Wd.is_data(w) == True{} : Bool}, h)
    case Nt.Exp.field{_, _, _}:
      K.ff({Nt.Wd.is_data(w) == True{} : Bool}, h)
    case Nt.Exp.byte{_, _}:
      K.ff({Nt.Wd.is_data(w) == True{} : Bool}, h)
    case Nt.Exp.op{_, _, _}:
      K.ff({Nt.Wd.is_data(w) == True{} : Bool}, h)
    case Nt.Exp.if{_, _, _, _, _}:
      K.ff({Nt.Wd.is_data(w) == True{} : Bool}, h)

def no.one(e: Nt.Exp, +w: Nt.Wd, -ws: Sa.Wds(), -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, a: {Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, h: {is_no(Em.Exp.known(e)) == True{} : Bool}) -> {Nt.Wd.is_data(w) == False{} : Bool}:
  match e:
    case Nt.Exp.imm{+x}:
      %K.some.inj(Nt.Wd, x, w, a) : {Nt.Wd.is_data(_) == False{} : Bool}
      no.if(Nt.Wd.is_data(x), h)
    case Nt.Exp.loc{_}:
      K.ff({Nt.Wd.is_data(w) == False{} : Bool}, h)
    case Nt.Exp.reg{_}:
      K.ff({Nt.Wd.is_data(w) == False{} : Bool}, h)
    case Nt.Exp.load{_, _}:
      K.ff({Nt.Wd.is_data(w) == False{} : Bool}, h)
    case Nt.Exp.field{_, _, _}:
      K.ff({Nt.Wd.is_data(w) == False{} : Bool}, h)
    case Nt.Exp.byte{_, _}:
      K.ff({Nt.Wd.is_data(w) == False{} : Bool}, h)
    case Nt.Exp.op{_, _, _}:
      K.ff({Nt.Wd.is_data(w) == False{} : Bool}, h)
    case Nt.Exp.if{_, _, _, _, _}:
      K.ff({Nt.Wd.is_data(w) == False{} : Bool}, h)

def or.first(b: Bool, -c: Bool, -X: Data, h: {Bool.or(b, c) == True{} : Bool}, f: {b == True{} : Bool} -> X, g: {c == True{} : Bool} -> X) -> X:
  match b:
    case True{}:
      f({==})
    case False{}:
      g(h)

def yes.con(+e: Nt.Exp, +rest: List<&2, Nt.Exp>, -us: Sa.Wds(), -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Sa.Wds()>, q: Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({x0 == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({y0 == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, +h: {is_yes(Em.Known.and(Em.Exp.known(e), Em.Exps.known(rest))) == True{} : Bool},
  f: @+w: Nt.Wd -> {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> {is_yes(Em.Exp.known(e)) == True{} : Bool} -> {Nt.Wd.is_data(w) == True{} : Bool}, g: @+vs: Sa.Wds() -> {y0 == Some{vs} : Maybe<&2, Sa.Wds()>} -> {is_yes(Em.Exps.known(rest)) == True{} : Bool} -> {Nt.Wd.all_data(vs) == True{} : Bool}) -> {Nt.Wd.all_data(us) == True{} : Bool}:
  (+w, q1) = q
  (+vs, q2) = q1
  (a, q3) = q2
  (b, c) = q3
  +hh = {(%yes.and(Em.Exp.known(e), Em.Exps.known(rest)) : {_ == True{} : Bool}; h : {Bool.and(is_yes(Em.Exp.known(e)), is_yes(Em.Exps.known(rest))) == True{} : Bool}) : {Bool.and(is_yes(Em.Exp.known(e)), is_yes(Em.Exps.known(rest))) == True{} : Bool}}
  %c : {Nt.Wd.all_data(_) == True{} : Bool}
  K.and.i(Nt.Wd.is_data(w), Nt.Wd.all_data(vs), f(w, a, K.and.l(is_yes(Em.Exp.known(e)), is_yes(Em.Exps.known(rest)), hh)), g(vs, b, K.and.r(is_yes(Em.Exp.known(e)), is_yes(Em.Exps.known(rest)), hh)))

def and.no(b: Bool, c: Bool, h: {c == False{} : Bool}) -> {Bool.and(b, c) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def and.no.l(b: Bool, -c: Bool, h: {b == False{} : Bool}) -> {Bool.and(b, c) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({c == False{} : Bool}, h)
    case False{}:
      {==}

def no.con(+e: Nt.Exp, +rest: List<&2, Nt.Exp>, -us: Sa.Wds(), -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Sa.Wds()>, q: Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({x0 == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({y0 == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, +h: {is_no(Em.Known.and(Em.Exp.known(e), Em.Exps.known(rest))) == True{} : Bool},
  f: @+w: Nt.Wd -> {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> {is_no(Em.Exp.known(e)) == True{} : Bool} -> {Nt.Wd.is_data(w) == False{} : Bool}, g: @+vs: Sa.Wds() -> {y0 == Some{vs} : Maybe<&2, Sa.Wds()>} -> {is_no(Em.Exps.known(rest)) == True{} : Bool} -> {Nt.Wd.all_data(vs) == False{} : Bool}) -> {Nt.Wd.all_data(us) == False{} : Bool}:
  (+w, q1) = q
  (+vs, q2) = q1
  (+a, q3) = q2
  (+b, c) = q3
  %c : {Nt.Wd.all_data(_) == False{} : Bool}
  or.first(is_no(Em.Exp.known(e)), is_no(Em.Exps.known(rest)), {Bool.and(Nt.Wd.is_data(w), Nt.Wd.all_data(vs)) == False{} : Bool}, (%no.and(Em.Exp.known(e), Em.Exps.known(rest)) : {_ == True{} : Bool}; h : {Bool.or(is_no(Em.Exp.known(e)), is_no(Em.Exps.known(rest))) == True{} : Bool}),
    k => and.no.l(Nt.Wd.is_data(w), Nt.Wd.all_data(vs), f(w, a, k)), k => and.no(Nt.Wd.is_data(w), Nt.Wd.all_data(vs), g(vs, b, k)))

# all of them are Data
def yes.all(es: List<&2, Nt.Exp>, +us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: {is_yes(Em.Exps.known(es)) == True{} : Bool}) -> {Nt.Wd.all_data(us) == True{} : Bool}:
  match es:
    case Nil{}:
      %K.some.inj(Sa.Wds(), Nil{}, us, eu) : {Nt.Wd.all_data(_) == True{} : Bool}
      {==}
    case Con{+e, +rest}:
      yes.con(e, rest, us, Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), Ie.cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu), h, w => a => k => yes.one(e, w, ws, m, gs, pages, a, k), vs => b => k => yes.all(rest, vs, ws, m, gs, pages, b, k))

# one of them is not
def no.all(es: List<&2, Nt.Exp>, +us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: {is_no(Em.Exps.known(es)) == True{} : Bool}) -> {Nt.Wd.all_data(us) == False{} : Bool}:
  match es:
    case Nil{}:
      K.ff({Nt.Wd.all_data(us) == False{} : Bool}, h)
    case Con{+e, +rest}:
      no.con(e, rest, us, Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), Ie.cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu), h, w => a => k => no.one(e, w, ws, m, gs, pages, a, k), vs => b => k => no.all(rest, vs, ws, m, gs, pages, b, k))
