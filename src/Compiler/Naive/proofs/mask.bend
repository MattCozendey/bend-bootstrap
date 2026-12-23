# Naive: how an application runs, and the variables that a code needs
# ===================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./eval.bend as E

# How App q f x runs
# ------------------

def or.t(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def mb.is(m: Maybe<&2, Bool>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def mb.no(-X: Type, -b: Bool, e: {None{} == Some{b} : Maybe<&2, Bool>}) -> X:
  Empty.absurd(X, (%Equal.sym(Maybe<&2, Bool>, None{}, Some{b}, e) : mb.is(_); Unit{} : Empty))

def is_var(x: Bk.Term) -> Bool:
  match x:
    case Bk.Term.Var{_}:
      True{}
    case _:
      False{}

def cva(v: Nat, t: Maybe<&2, Bool>) -> Nv.Call:
  match t:
    case Some{b}:
      Nv.Call.arg{Some{v}, b}
    case None{}:
      Nv.Call.arg{None{}, True{}}

# t is of a variable that is not tainted
def is_sf(t: Maybe<&2, Bool>) -> Bool:
  match t:
    case Some{b}:
      Bool.not(b)
    case None{}:
      False{}

type CV<-tk: Bool, -raw: Bool, -x: Bk.Term, -tn: List<&2, Bool>> is Data:
  CV.run{e: {Nv.Call.mode(tk, raw, x, tn) == Nv.Call.run{} : Nv.Call}, n: {Bool.and(raw, Bool.and(tk, is_var(x))) == False{} : Bool}}
  CV.arg{v: Nat, t: Maybe<&2, Bool>, ex: {Bk.Term.Var{v} == x : Bk.Term}, ek: {tk == True{} : Bool}, eg: {List.get(&2, Bool, tn, v) == t : Maybe<&2, Bool>},
    er: {Bool.or(raw, is_sf(t)) == True{} : Bool}, e: {Nv.Call.mode(tk, raw, x, tn) == cva(v, t) : Nv.Call}}

def cv.var(raw: Bool, +v: Nat, -tn: List<&2, Bool>, t: Maybe<&2, Bool>, +e: {List.get(&2, Bool, tn, v) == t : Maybe<&2, Bool>}) -> CV<True{}, raw, Bk.Term.Var{v}, tn>:
  match raw t:
    case +r Some{False{}}:
      CV.arg{v, Some{False{}}, {==}, {==}, e, or.t(r),
        (%Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, tn, v), Some{False{}}, e) : {Nv.Call.mode.var(r, v, _) == cva(v, Some{False{}}) : Nv.Call}; {==})}
    case True{} Some{True{}}:
      CV.arg{v, Some{True{}}, {==}, {==}, e, {==},
        (%Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, tn, v), Some{True{}}, e) : {Nv.Call.mode.var(True{}, v, _) == cva(v, Some{True{}}) : Nv.Call}; {==})}
    case True{} None{}:
      CV.arg{v, None{}, {==}, {==}, e, {==},
        (%Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, tn, v), None{}, e) : {Nv.Call.mode.var(True{}, v, _) == cva(v, None{}) : Nv.Call}; {==})}
    case False{} Some{True{}}:
      CV.run{(%Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, tn, v), Some{True{}}, e) : {Nv.Call.mode.var(False{}, v, _) == Nv.Call.run{} : Nv.Call}; {==}), {==}}
    case False{} None{}:
      CV.run{(%Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, tn, v), None{}, e) : {Nv.Call.mode.var(False{}, v, _) == Nv.Call.run{} : Nv.Call}; {==}), {==}}

def cm.f(x: Bk.Term, -raw: Bool, -tn: List<&2, Bool>) -> {Nv.Call.mode(False{}, raw, x, tn) == Nv.Call.run{} : Nv.Call}:
  match x:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def cv(tk: Bool, +raw: Bool, x: Bk.Term, +tn: List<&2, Bool>) -> CV<tk, raw, x, tn>:
  match tk x:
    case False{} +y:
      CV.run{cm.f(y, raw, tn), E.and.f(raw)}
    case True{} Bk.Term.Var{+v}:
      cv.var(raw, v, tn, List.get(&2, Bool, tn, v), {==})
    case True{} Bk.Term.Ref{_}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Ann{_, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Let{_, _, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Typ{_}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Min{_, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.All{_, _, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Lam{_, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.App{_, _, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Sig{_, _, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Tup{_, _, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Prj{_}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Enu{_}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Lab{_}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Mat{_, _, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Efq{}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Eql{_, _, _}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Rfl{}:
      CV.run{{==}, E.and.f(raw)}
    case True{} Bk.Term.Rwt{_, _, _}:
      CV.run{{==}, E.and.f(raw)}

# Masks
# -----

# s has no variable from the length of tn on
def le(s: List<&2, Bool>, tn: List<&2, Bool>) -> Bool:
  match s tn:
    case Nil{} _:
      True{}
    case Con{_, s2} Con{_, t2}:
      le(s2, t2)
    case Con{_, _} Nil{}:
      False{}

def le.or(a: List<&2, Bool>, b: List<&2, Bool>, tn: List<&2, Bool>, ha: {le(a, tn) == True{} : Bool}, hb: {le(b, tn) == True{} : Bool}) -> {le(Nv.Mask.or(a, b), tn) == True{} : Bool}:
  match a b tn:
    case Nil{} b0 _:
      hb
    case Con{_, _} Nil{} _:
      ha
    case Con{_, a2} Con{_, b2} Con{_, t2}:
      le.or(a2, b2, t2, ha, hb)
    case Con{+x, +a2} Con{+y, +b2} Nil{}:
      K.ff({le(Nv.Mask.or(Con{x, a2}, Con{y, b2}), Nil{}) == True{} : Bool}, ha)

def le.tail(s: List<&2, Bool>, -t: Bool, -tn: List<&2, Bool>, h: {le(s, Con{t, tn}) == True{} : Bool}) -> {le(Nv.Mask.tail(s), tn) == True{} : Bool}:
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      h

def le.one(i: Nat, tn: List<&2, Bool>, -b: Bool, e: {List.get(&2, Bool, tn, i) == Some{b} : Maybe<&2, Bool>}) -> {le(Nv.Mask.one(i), tn) == True{} : Bool}:
  match i tn:
    case +j Nil{}:
      mb.no({le(Nv.Mask.one(j), Nil{}) == True{} : Bool}, b, e)
    case 0n Con{_, _}:
      {==}
    case 1n+p Con{_, r}:
      le.one(p, r, b, e)

def le.pick(s: List<&2, Bool>, h: {le(s, Nil{}) == True{} : Bool}) -> {P.pick(s, Cd.Val.nil{}) == Cd.Val.nil{} : Cd.Val}:
  match s:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      K.ff({P.pick(Con{b, r}, Cd.Val.nil{}) == Cd.Val.nil{} : Cd.Val}, h)

def ms.leaf(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Out) -> {N.ms(o) == N.ms(Nv.Out.leaf(ds, me, o)) : List<&2, Bool>}:
  match ds me o:
    case Nil{} None{} _:
      {==}
    case Nil{} Some{_} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{_, _} _ Nv.Out{_, _, _, _, _}:
      {==}

def le.leaf(+ds: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, +o: Nv.Out, -tn: List<&2, Bool>, h: {le(N.ms(o), tn) == True{} : Bool}) -> {le(N.ms(Nv.Out.leaf(ds, me, o)), tn) == True{} : Bool}:
  %ms.leaf(ds, me, o) : {le(_, tn) == True{} : Bool}
  h

def le.fun(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -dead: Bool, -s: List<&2, Bool>, -c: Cd.Code, -tn: List<&2, Bool>, h: {le(s, tn) == True{} : Bool}) -> {le(N.ms(Nv.Fun.out(ds, me, dead, s, c)), tn) == True{} : Bool}:
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{_, _} _:
      h

def le.var(i: Nat, tn: List<&2, Bool>, t: Maybe<&2, Bool>, e: {List.get(&2, Bool, tn, i) == t : Maybe<&2, Bool>}) -> {le(N.ms(Nv.Var.out(i, t)), tn) == True{} : Bool}:
  match t:
    case Some{False{}}:
      le.one(i, tn, False{}, e)
    case Some{True{}}:
      le.one(i, tn, True{}, e)
    case None{}:
      {==}

def le.ref(-k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>, -tn: List<&2, Bool>) -> {le(N.ms(Nv.Ref.out(k, g)), tn) == True{} : Bool}:
  match g:
    case Some{Nv.Sig.fun{_}}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case None{}:
      {==}

def le.ann(x: Nv.Out, -tn: List<&2, Bool>, h: {le(N.ms(x), tn) == True{} : Bool}) -> {le(N.ms(Nv.Ann.out(x)), tn) == True{} : Bool}:
  match x:
    case Nv.Out{_, _, _, _, _}:
      h

def le.let.d(has: Bool, +sf: List<&2, Bool>, -cf: Cd.Code, sv: List<&2, Bool>, -rv: Cd.Code, -t: Bool, +tn: List<&2, Bool>, hv: {le(sv, tn) == True{} : Bool}, hf: {le(sf, Con{t, tn}) == True{} : Bool}) ->
  {le(N.ms(Nv.Let.dead(has, sf, cf, sv, rv)), tn) == True{} : Bool}:
  match has:
    case True{}:
      le.or(Nv.Mask.tail(sf), sv, tn, le.tail(sf, t, tn, hf), hv)
    case False{}:
      le.tail(sf, t, tn, hf)

def le.let(q: Bk.Quan, v: Nv.Out, f: Nv.Out, -t: Bool, tn: List<&2, Bool>, hv: {le(N.ms(v), tn) == True{} : Bool}, hf: {le(N.ms(f), Con{t, tn}) == True{} : Bool}) ->
  {le(N.ms(Nv.Let.out(q, v, f)), tn) == True{} : Bool}:
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, rv, _, _} Nv.Out{+sf, cf, _, _, _}:
      le.let.d(Nv.Mask.head(sf), sf, cf, sv, rv, t, tn, hv, hf)
    case Bk.Quan.Q1{} Nv.Out{+sv, _, _, _, _} Nv.Out{+sf, _, _, _, _}:
      le.or(Nv.Mask.tail(sf), sv, tn, le.tail(sf, t, tn, hf), hv)
    case Bk.Quan.Q2{} Nv.Out{+sv, _, _, _, _} Nv.Out{+sf, _, _, _, _}:
      le.or(Nv.Mask.tail(sf), sv, tn, le.tail(sf, t, tn, hf), hv)

def le.min(a: Nv.Out, b: Nv.Out, tn: List<&2, Bool>, ha: {le(N.ms(a), tn) == True{} : Bool}, hb: {le(N.ms(b), tn) == True{} : Bool}) -> {le(N.ms(Nv.Min.out(a, b)), tn) == True{} : Bool}:
  match a b:
    case Nv.Out{+sa, _, _, _, _} Nv.Out{+sb, _, _, _, _}:
      le.or(sa, sb, tn, ha, hb)

def le.rwt(a: Nv.Out, b: Nv.Out, tn: List<&2, Bool>, ha: {le(N.ms(a), tn) == True{} : Bool}, hb: {le(N.ms(b), tn) == True{} : Bool}) -> {le(N.ms(Nv.Rwt.out(a, b)), tn) == True{} : Bool}:
  match a b:
    case Nv.Out{+sa, _, _, _, _} Nv.Out{+sb, _, _, _, _}:
      le.or(sa, sb, tn, ha, hb)

def le.tup.of(c: Maybe<&2, Cd.Val>, -q: Bk.Quan, +sa: List<&2, Bool>, -ca: Cd.Code, -ra: Cd.Code, +sb: List<&2, Bool>, -cb: Cd.Code, -rb: Cd.Code, tn: List<&2, Bool>, ha: {le(sa, tn) == True{} : Bool}, hb: {le(sb, tn) == True{} : Bool}) ->
  {le(N.ms(Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb)), tn) == True{} : Bool}:
  match c:
    case Some{_}:
      {==}
    case None{}:
      le.or(sa, sb, tn, ha, hb)

def le.tup(+q: Bk.Quan, a: Nv.Out, b: Nv.Out, tn: List<&2, Bool>, ha: {le(N.ms(a), tn) == True{} : Bool}, hb: {le(N.ms(b), tn) == True{} : Bool}) -> {le(N.ms(Nv.Tup.out(q, a, b)), tn) == True{} : Bool}:
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      le.tup.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, tn, ha, hb)

def le.lam(+me: Maybe<&2, List<&2, Word(8n)>>, ds: List<&2, Nv.Pend>, -q: Bk.Quan, b: Nv.Out, -t: Bool, tn: List<&2, Bool>, h: {le(N.ms(b), Con{t, tn}) == True{} : Bool}) -> {le(N.ms(Nv.Lam.out(me, ds, q, b)), tn) == True{} : Bool}:
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      le.fun(ds, me, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ds), s, c), tn, le.tail(s, t, tn, h))

def le.prj(+me: Maybe<&2, List<&2, Word(8n)>>, ds: List<&2, Nv.Pend>, b: Nv.Out, tn: List<&2, Bool>, h: {le(N.ms(b), tn) == True{} : Bool}) -> {le(N.ms(Nv.Prj.out(me, ds, b)), tn) == True{} : Bool}:
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      le.fun(ds, me, False{}, s, Nv.Prj.code(Nv.Pend.some(ds), c), tn, h)

def le.needs(o: Nv.Mode, +sh: List<&2, Bool>, +sm: List<&2, Bool>, tn: List<&2, Bool>, ha: {le(sh, tn) == True{} : Bool}, hb: {le(sm, tn) == True{} : Bool}) -> {le(Nv.Mat.needs(o, sh, sm), tn) == True{} : Bool}:
  match o:
    case Nv.Mode.one{}:
      le.or(sh, sm, tn, ha, hb)
    case Nv.Mode.two{}:
      le.or(sh, sm, tn, ha, hb)
    case Nv.Mode.case{_}:
      le.or(sh, sm, tn, ha, hb)
    case Nv.Mode.unit{}:
      ha
    case Nv.Mode.none{}:
      {==}

def le.mat(+me: Maybe<&2, List<&2, Word(8n)>>, ds: List<&2, Nv.Pend>, +o: Nv.Mode, -k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, tn: List<&2, Bool>, ha: {le(N.ms(a), tn) == True{} : Bool}, hb: {le(N.ms(b), tn) == True{} : Bool}) -> {le(N.ms(Nv.Mat.out(me, ds, o, k, a, b)), tn) == True{} : Bool}:
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      le.fun(ds, me, False{}, Nv.Mat.needs(o, sa, sb), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sa, ca, sb, cb), tn, le.needs(o, sa, sb, tn, ha, hb))

def le.run.p(p: Nv.Spine, -dead: Bool, +sf: List<&2, Bool>, -cf: Cd.Code, -af: Cd.Code, +sx: List<&2, Bool>, -x: Cd.Code, tn: List<&2, Bool>, hf: {le(sf, tn) == True{} : Bool}, hx: {le(sx, tn) == True{} : Bool}) ->
  {le(N.ms(Nv.Call.run.out(dead, p, sf, cf, af, sx, x)), tn) == True{} : Bool}:
  match p:
    case Nv.Spine.of{_, _, 1n+_}:
      le.or(sf, sx, tn, hf, hx)
    case Nv.Spine.of{_, _, 0n}:
      le.or(sf, sx, tn, hf, hx)
    case Nv.Spine.none{}:
      le.or(sf, sx, tn, hf, hx)

def le.run(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, +dead: Bool, f: Nv.Out, x: Nv.Out, tn: List<&2, Bool>, hf: {le(N.ms(f), tn) == True{} : Bool}, hx: {le(N.ms(x), tn) == True{} : Bool}) ->
  {le(N.ms(Nv.App.out(me, Nv.Call.run{}, dead, ds, f, x)), tn) == True{} : Bool}:
  match f x:
    case Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      le.leaf(ds, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), tn, le.run.p(p, dead, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), tn, hf, hx))

def ms.arg(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -s: List<&2, Bool>, -c: Cd.Code) -> {s == N.ms(Nv.Call.arg.out(ds, me, s, c)) : List<&2, Bool>}:
  match ds me:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      {==}
    case Con{_, _} _:
      {==}

def le.arg(+me: Maybe<&2, List<&2, Word(8n)>>, t: Maybe<&2, Bool>, +v: Nat, +ds: List<&2, Nv.Pend>, +dead: Bool, f: Nv.Out, x: Nv.Out, +tn: List<&2, Bool>, hf: {le(N.ms(f), tn) == True{} : Bool}, eg: {List.get(&2, Bool, tn, v) == t : Maybe<&2, Bool>}) ->
  {le(N.ms(Nv.App.out(me, cva(v, t), dead, ds, f, x)), tn) == True{} : Bool}:
  match t f:
    case Some{+b} Nv.Out{+s, +c, _, _, _}:
      %ms.arg(ds, me, Nv.Mask.or(s, Nv.Mask.one(v)), Nv.Call.arg.code(me, Some{v}, dead, s, b, ds, c)) : {le(_, tn) == True{} : Bool}
      le.or(s, Nv.Mask.one(v), tn, hf, le.one(v, tn, b, eg))
    case None{} Nv.Out{+s, +c, _, _, _}:
      %ms.arg(ds, me, s, Nv.Call.arg.code(me, None{}, dead, s, True{}, ds, c)) : {le(_, tn) == True{} : Bool}
      hf

def le.app(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, +dead: Bool, +f: Nv.Out, +x: Nv.Out, +tn: List<&2, Bool>, -tk: Bool, -raw: Bool, -y: Bk.Term, c: CV<tk, raw, y, tn>, hf: {le(N.ms(f), tn) == True{} : Bool}, hx: {le(N.ms(x), tn) == True{} : Bool}) ->
  {le(N.ms(Nv.App.out(me, Nv.Call.mode(tk, raw, y, tn), dead, ds, f, x)), tn) == True{} : Bool}:
  match c:
    case CV.run{e, _}:
      %Equal.sym(Nv.Call, Nv.Call.mode(tk, raw, y, tn), Nv.Call.run{}, e) : {le(N.ms(Nv.App.out(me, _, dead, ds, f, x)), tn) == True{} : Bool}
      le.run(me, ds, dead, f, x, tn, hf, hx)
    case CV.arg{+v, +t, _, _, eg, _, e}:
      %Equal.sym(Nv.Call, Nv.Call.mode(tk, raw, y, tn), cva(v, t), e) : {le(N.ms(Nv.App.out(me, _, dead, ds, f, x)), tn) == True{} : Bool}
      le.arg(me, t, v, ds, dead, f, x, tn, hf, eg)

# a code needs only variables that have a binder
def ms.le(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>) -> {le(N.ms(Nv.Term.out(sg, u, tn, me, hd, ds)), tn) == True{} : Bool}:
  match u:
    case Bk.Term.Var{+i}:
      le.leaf(ds, me, Nv.Var.out(i, List.get(&2, Bool, tn, i)), tn, le.var(i, tn, List.get(&2, Bool, tn, i), {==}))
    case Bk.Term.Ref{+k}:
      le.leaf(ds, me, Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, sg)), tn, le.ref(k, Nm.Trie.get(Nv.Sig, k, sg), tn))
    case Bk.Term.Ann{+x, _}:
      +o = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      le.leaf(ds, me, Nv.Ann.out(o), tn, le.ann(o, tn, ms.le(x, sg, tn, None{}, None{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f}:
      +ov = Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})
      +of = Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})
      le.leaf(ds, me, Nv.Let.out(q, ov, of), tn, le.let(q, ov, of, Cd.Quan.is_dead(q), tn, ms.le(v, sg, tn, None{}, None{}, Nil{}), ms.le(f, sg, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})))
    case Bk.Term.Min{+a, +b}:
      +oa = Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})
      le.leaf(ds, me, Nv.Min.out(oa, ob), tn, le.min(oa, ob, tn, ms.le(a, sg, tn, None{}, None{}, Nil{}), ms.le(b, sg, tn, None{}, None{}, Nil{})))
    case Bk.Term.Rwt{+a, _, +b}:
      +oa = Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})
      le.leaf(ds, me, Nv.Rwt.out(oa, ob), tn, le.rwt(oa, ob, tn, ms.le(a, sg, tn, None{}, None{}, Nil{}), ms.le(b, sg, tn, None{}, None{}, Nil{})))
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})
      le.leaf(ds, me, Nv.Tup.out(q, oa, ob), tn, le.tup(q, oa, ob, tn, ms.le(a, sg, tn, None{}, None{}, Nil{}), ms.le(b, sg, tn, None{}, None{}, Nil{})))
    case Bk.Term.Lam{+q, +b}:
      +d1 = Nv.Pend.some(ds)
      +t = Nv.Lam.is_raw(Cd.Quan.is_dead(q), d1)
      le.lam(me, ds, q, Nv.Term.out(sg, b, Con{t, tn}, me, None{}, Nv.Lam.rest(d1)), t, tn, ms.le(b, sg, Con{t, tn}, me, None{}, Nv.Lam.rest(d1)))
    case Bk.Term.Prj{+h}:
      +d1 = Nv.Prj.rest(Nv.Pend.some(ds))
      le.prj(me, ds, Nv.Term.out(sg, h, tn, me, None{}, d1), tn, ms.le(h, sg, tn, me, None{}, d1))
    case Bk.Term.Mat{+k, +h, +m}:
      +d1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(d1, Nv.Mat.fields(h))
      le.mat(me, ds, o, k, Nv.Term.out(sg, h, tn, me, None{}, Nv.Mat.hit(o, d1)), Nv.Term.out(sg, m, tn, me, None{}, Nv.Mat.miss(o, d1)), tn,
        ms.le(h, sg, tn, me, None{}, Nv.Mat.hit(o, d1)), ms.le(m, sg, tn, me, None{}, Nv.Mat.miss(o, d1)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      le.app(me, ds, dead, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), tn, tk, Bool.or(Nv.Me.tree(me), dead), x,
        cv(tk, Bool.or(Nv.Me.tree(me), dead), x, tn), ms.le(f, sg, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), ms.le(x, sg, tn, None{}, None{}, Nil{}))
    case Bk.Term.Efq{}:
      le.fun(ds, me, False{}, Nil{}, Cd.Code.stuck{}, tn, {==})
    case Bk.Term.Lab{+k}:
      le.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}), tn, {==})
    case Bk.Term.Rfl{}:
      le.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), tn, {==})
    case Bk.Term.Typ{_}:
      le.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), tn, {==})
    case Bk.Term.All{_, _, _}:
      le.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), tn, {==})
    case Bk.Term.Sig{_, _, _}:
      le.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), tn, {==})
    case Bk.Term.Enu{_}:
      le.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), tn, {==})
    case Bk.Term.Eql{_, _, _}:
      le.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), tn, {==})
