import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../../Compiler/Prims/proofs/kit.bend as Np
import ../ends.bend as En
import ./typed_data.bend as TD
import ./run_type_gen.bend as RG
import ./run_live.bend as RL
import ./run_ends_value.bend as Ve
import ./swap_subst.bend as SS
import ./swap_keeps.bend as SK
import ./swap_rule.bend as SR
import ./swap_moves.bend as SM
import ./swap_walk.bend as SW

# A term comes to a value where the swapped one is a value
# ========================================================

# Bodies
# ------

# the bodies of the def k in both books
type Body<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Data:
  Body{
    n: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>},
    n2: List<&2, Word(8n)>, T2: Bk.Term, v2: Bk.Term, o2: Bool, eh: {Ev.Book.get(es, k) == Some{Bk.Def{n2, T2, v2, o2}} : Maybe<Bk.Def>},
    w: Sw.Tree<rs, v, v2>, g: {RL.Term.good(v, ds) == True{} : Bool}
  }

type Found<-rest: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Data:
  Found{n: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, o: Bool, eg: {Ev.Book.get(rest, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}}

def is_next(m: Maybe<&2, Nat>, h: {K.Maybe.is(Nat, Lv.Book.index.if(False{}, m)) == True{} : Bool}) -> {K.Maybe.is(Nat, m) == True{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

def found.next(-rest: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, eb: {Sd.Name.is_eq(n, k) == False{} : Bool}, x: Found<rest, k>) -> Found<Con{Bk.Def{n, T, v, o}, rest}, k>:
  match x:
    case Found{+n1, +T1, +v1, +o1, eg}:
      Found{n1, T1, v1, o1, (%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, eb) : {Ev.Book.get.if(_, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Some{Bk.Def{n1, T1, v1, o1}} : Maybe<Bk.Def>}; eg)}

def found.if(b: Bool, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, eb: {Sd.Name.is_eq(n, k) == b : Bool}, h: {K.Maybe.is(Nat, Lv.Book.index.if(b, Lv.Book.index(rest, k))) == True{} : Bool}, r: @h: {K.Maybe.is(Nat, Lv.Book.index(rest, k)) == True{} : Bool} -> Found<rest, k>) -> Found<Con{Bk.Def{n, T, v, o}, rest}, k>:
  match b:
    case True{}:
      Found{n, T, v, o, (%Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, eb) : {Ev.Book.get.if(_, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}; {==})}
    case False{}:
      found.next(rest, k, n, T, v, o, eb, r(is_next(Lv.Book.index(rest, k), h)))

def found(rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {A.Book.has(rest, k) == True{} : Bool}) -> Found<rest, k>:
  match rest:
    case Nil{}:
      K.ff(Found<Nil{}, k>, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +tail}:
      found.if(Sd.Name.is_eq(n, k), tail, k, n, T, v, o, {==}, h, (g => found(tail, k, g)))

type There<-rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term> is Data:
  There{n2: List<&2, Word(8n)>, T2: Bk.Term, v2: Bk.Term, o2: Bool, eh: {Ev.Book.get(es, k) == Some{Bk.Def{n2, T2, v2, o2}} : Maybe<Bk.Def>}, w: Sw.Tree<rs, v, v2>}

def def_body(m: Maybe<Bk.Def>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      v
    case None{}:
      d

def Def.found(m: Maybe<Bk.Def>) -> Type:
  match m:
    case Some{_}:
      Empty
    case None{}:
      Unit

def there.if(b: Bool, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +k1: List<&2, Word(8n)>, -T1: Bk.Term, +v1: Bk.Term, -o1: Bool, -m: Maybe<Bk.Def>, -n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, eb: {Sd.Name.is_eq(k1, k) == b : Bool}, x: There<rs, es, k1, v1>, e: {Ev.Book.get.if(b, Bk.Def{k1, T1, v1, o1}, m) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, r: @e: {m == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> There<rs, es, k, v>) -> There<rs, es, k, v>:
  match b:
    case True{}:
      %Np.name.eq(k1, k, eb) : There<rs, es, _, v>
      %{(%e : {v1 == def_body(_, v1) : Bk.Term}; {==}) : {v1 == v : Bk.Term}} : There<rs, es, k1, _>
      x
    case False{}:
      r(e)

def there(-rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, h: Sw.Defs.Swapped(rs, es, rest), +k: List<&2, Word(8n)>, -n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, e: {Ev.Book.get(rest, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> There<rs, es, k, v>:
  match rest:
    case Nil{}:
      Empty.absurd(There<rs, es, k, v>, (%e : Def.found(_); Unit{}))
    case Con{Bk.Def{+k1, +T1, +v1, +o1}, +tail}:
      (x, r) = h
      (+n2, x1) = x
      (+T2, x2) = x1
      (+v2, x3) = x2
      (+o2, x4) = x3
      (eh, w) = x4
      there.if(Sd.Name.is_eq(k1, k), rs, es, k, k1, T1, v1, o1, Ev.Book.get(tail, k), n, T, v, o, {==}, There{n2, T2, v2, o2, eh, w}, e, (g => there(rs, es, tail, r, k, n, T, v, o, g)))

def body.with(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, x: There<rs, es, k, v>) -> Body<ds, rs, es, k>:
  match x:
    case There{+n2, +T2, +v2, +o2, eh, w}:
      Body{n, T, v, o, eg, n2, T2, v2, o2, eh, w, RL.defs.good(ds, 0n, ds, k, n, T, v, o, live, eg)}

def body.of(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, defs: Sw.Defs.Swapped(rs, es, ds), +k: List<&2, Word(8n)>, x: Found<ds, k>) -> Body<ds, rs, es, k>:
  match x:
    case Found{+n, +T, +v, +o, +eg}:
      body.with(ds, live, rs, es, k, n, T, v, o, eg, there(rs, es, ds, defs, k, n, T, v, o, eg))

def body(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, defs: Sw.Defs.Swapped(rs, es, ds), +k: List<&2, Word(8n)>, h: {A.Book.has(ds, k) == True{} : Bool}) -> Body<ds, rs, es, k>:
  body.of(ds, live, rs, es, defs, k, found(ds, k, h))

# Calls
# -----

def head_spine(xs: List<&2, Ev.Arg>, -f: Bk.Term) -> {Ev.Term.head(Ev.Term.spine(xs, f)) == Ev.Term.head(f) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{q, x}, rest}:
      head_spine(rest, Bk.Term.App{q, f, x})

def call_walk(+ds: List<&2, Bk.Def>, +ys: List<&2, Ev.Arg>, +k: List<&2, Word(8n)>, -n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> {Ev.Eval.callWalk(ds, Ev.Term.spine(ys, Bk.Term.Ref{k})) == Ev.Eval.walk(v, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(Bk.Term, Ev.Term.head(Ev.Term.spine(ys, Bk.Term.Ref{k})), Bk.Term.Ref{k}, head_spine(ys, Bk.Term.Ref{k})) : {Ev.Eval.callWalk.head(ds, _, Ev.Term.args(Ev.Term.spine(ys, Bk.Term.Ref{k}), Nil{})) == Ev.Eval.walk(v, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}
  %Equal.sym(List<&2, Ev.Arg>, Ev.Term.args(Ev.Term.spine(ys, Bk.Term.Ref{k}), Nil{}), ys, SR.args_spine(ys, Bk.Term.Ref{k})) : {Ev.Eval.callWalk.head(ds, Bk.Term.Ref{k}, _) == Ev.Eval.walk(v, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}
  %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{Bk.Def{n, T, v, o}}, e) : {Ev.Eval.callWalk.def(_, ys) == Ev.Eval.walk(v, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}
  {==}

# the walk of a call is that of the swapped call
def call_same(+ds: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +ys: List<&2, Ev.Arg>, +ys2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, x: Body<ds, rs, es, k>, ar: SW.Passes(rs, ys, ys2), h: {Ev.Eval.callWalk(es, Ev.Term.spine(ys2, Bk.Term.Ref{k})) == Some{r2} : Maybe<Maybe<Bk.Term>>}) -> SW.Walked<rs, Ev.Eval.callWalk(ds, Ev.Term.spine(ys, Bk.Term.Ref{k})), r2>:
  match x:
    case Body{+n, +T, +v, +o, +eg, +n2, +T2, +v2, +o2, +eh, w, +g}:
      %Equal.sym(Maybe<Maybe<Bk.Term>>, Ev.Eval.callWalk(ds, Ev.Term.spine(ys, Bk.Term.Ref{k})), Ev.Eval.walk(v, Nil{}, ys), call_walk(ds, ys, k, n, T, v, o, eg)) : SW.Walked<rs, _, r2>
      SW.walk_same(rs, rc, ds, v, v2, w, v, {==}, v2, {==}, Nil{}, Nil{}, ys, ys2, Nil{}, r2, Unit{}, ar, RL.good.c(v, ds, g), RL.good.a(v, ds, g), (%call_walk(es, ys2, k, n2, T2, v2, o2, eh) : {_ == Some{r2} : Maybe<Maybe<Bk.Term>>}; h))

def waits_is(m: Maybe<Maybe<Bk.Term>>, h: {Ev.Eval.waits(m) == True{} : Bool}) -> {m == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match m:
    case Some{None{}}:
      {==}
    case Some{Some{u}}:
      K.ff({Some{Some{u}} == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case None{}:
      K.ff({None{} == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)

def Is.some(m: Maybe<Bk.Term>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def walked_waits(-rs: List<&2, Sw.Rule>, -m: Maybe<Maybe<Bk.Term>>, x: SW.Walked<rs, m, None{}>) -> {Ev.Eval.waits(m) == True{} : Bool}:
  match x:
    case SW.Walked.more{e, _}:
      %Equal.sym(Maybe<Maybe<Bk.Term>>, m, Some{None{}}, e) : {Ev.Eval.waits(_) == True{} : Bool}
      {==}
    case SW.Walked.leaf{+u, +u2, _, er, _}:
      Empty.absurd({Ev.Eval.waits(m) == True{} : Bool}, (%Equal.sym(Maybe<Bk.Term>, None{}, Some{u2}, er) : Is.some(_); Unit{}))

# s and t are calls of one def on related arguments
type Called<-rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term> is Data:
  Called{k: List<&2, Word(8n)>, ys: List<&2, Ev.Arg>, ys2: List<&2, Ev.Arg>, es: {s == Ev.Term.spine(ys, Bk.Term.Ref{k}) : Bk.Term}, et: {t == Ev.Term.spine(ys2, Bk.Term.Ref{k}) : Bk.Term}, ar: SW.Passes(rs, ys, ys2)}

def alive_head(ys: List<&2, Ev.Arg>, +f: Bk.Term, +ds: List<&2, Bk.Def>, h: {A.Term.alive(Ev.Term.spine(ys, f), ds, Nil{}) == True{} : Bool}) -> {A.Term.alive(f, ds, Nil{}) == True{} : Bool}:
  match ys:
    case Nil{}:
      h
    case Con{Ev.Arg{+q, +x}, rest}:
      K.and.l(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), alive_head(rest, Bk.Term.App{q, f, x}, ds, h))

def called_waits(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, +es: List<&2, Bk.Def>, defs: Sw.Defs.Swapped(rs, es, ds), +s: Bk.Term, +t: Bk.Term, x: Called<rs, s, t>, +g: {RL.Term.good(s, ds) == True{} : Bool}, h: {Ev.Eval.waits(Ev.Eval.callWalk(es, t)) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.callWalk(ds, s)) == True{} : Bool}:
  match x:
    case Called{+k, +ys, +ys2, +e1, +e2, ar}:
      %Equal.sym(Bk.Term, s, Ev.Term.spine(ys, Bk.Term.Ref{k}), e1) : {Ev.Eval.waits(Ev.Eval.callWalk(ds, _)) == True{} : Bool}
      walked_waits(rs, Ev.Eval.callWalk(ds, Ev.Term.spine(ys, Bk.Term.Ref{k})), call_same(ds, rs, rc, es, k, ys, ys2, None{}, body(ds, live, rs, es, defs, k, alive_head(ys, Bk.Term.Ref{k}, ds, (%e1 : {A.Term.alive(_, ds, Nil{}) == True{} : Bool}; RL.good.a(s, ds, g)))), ar,
        waits_is(Ev.Eval.callWalk(es, Ev.Term.spine(ys2, Bk.Term.Ref{k})), (%e2 : {Ev.Eval.waits(Ev.Eval.callWalk(es, _)) == True{} : Bool}; h))))

def spine_end(ys: List<&2, Ev.Arg>, -f: Bk.Term, +q: Bk.Quan, +x: Bk.Term) -> {Ev.Term.spine(List.append(&2, Ev.Arg, ys, Con{Ev.Arg{q, x}, Nil{}}), f) == Bk.Term.App{q, Ev.Term.spine(ys, f), x} : Bk.Term}:
  match ys:
    case Nil{}:
      {==}
    case Con{Ev.Arg{p, y}, rest}:
      spine_end(rest, Bk.Term.App{p, f, y}, q, x)

def passes_end(-rs: List<&2, Sw.Rule>, ys: List<&2, Ev.Arg>, ys2: List<&2, Ev.Arg>, +q: Bk.Quan, +x: Bk.Term, +x2: Bk.Term, r: SW.Passes(rs, ys, ys2), px: SW.Pass(rs, q, x, x2)) -> SW.Passes(rs, List.append(&2, Ev.Arg, ys, Con{Ev.Arg{q, x}, Nil{}}), List.append(&2, Ev.Arg, ys2, Con{Ev.Arg{q, x2}, Nil{}})):
  match ys ys2:
    case Nil{} Nil{}:
      ({==}, (px, Unit{}))
    case Nil{} Con{Ev.Arg{+p, +y}, +more}:
      Empty.absurd(SW.Passes(rs, Con{Ev.Arg{q, x}, Nil{}}, List.append(&2, Ev.Arg, Con{Ev.Arg{p, y}, more}, Con{Ev.Arg{q, x2}, Nil{}})), r)
    case Con{Ev.Arg{+p, +y}, +more} Nil{}:
      Empty.absurd(SW.Passes(rs, List.append(&2, Ev.Arg, Con{Ev.Arg{p, y}, more}, Con{Ev.Arg{q, x}, Nil{}}), Con{Ev.Arg{q, x2}, Nil{}}), r)
    case Con{Ev.Arg{+p, +y}, rest} Con{Ev.Arg{+p2, +y2}, rest2}:
      (e, r1) = r
      (py, r2) = r1
      (e, (py, passes_end(rs, rest, rest2, q, x, x2, r2, px)))

def called_app(-rs: List<&2, Sw.Rule>, -f: Bk.Term, -f2: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +x2: Bk.Term, r: Called<rs, f, f2>, px: SW.Pass(rs, q, x, x2)) -> Called<rs, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x2}>:
  match r:
    case Called{+k, +ys, +ys2, e1, e2, ar}:
      Called{k, List.append(&2, Ev.Arg, ys, Con{Ev.Arg{q, x}, Nil{}}), List.append(&2, Ev.Arg, ys2, Con{Ev.Arg{q, x2}, Nil{}}),
        (%Equal.sym(Bk.Term, f, Ev.Term.spine(ys, Bk.Term.Ref{k}), e1) : {Bk.Term.App{q, _, x} == Ev.Term.spine(List.append(&2, Ev.Arg, ys, Con{Ev.Arg{q, x}, Nil{}}), Bk.Term.Ref{k}) : Bk.Term}; Equal.sym(Bk.Term, Ev.Term.spine(List.append(&2, Ev.Arg, ys, Con{Ev.Arg{q, x}, Nil{}}), Bk.Term.Ref{k}), Bk.Term.App{q, Ev.Term.spine(ys, Bk.Term.Ref{k}), x}, spine_end(ys, Bk.Term.Ref{k}, q, x))),
        (%Equal.sym(Bk.Term, f2, Ev.Term.spine(ys2, Bk.Term.Ref{k}), e2) : {Bk.Term.App{q, _, x2} == Ev.Term.spine(List.append(&2, Ev.Arg, ys2, Con{Ev.Arg{q, x2}, Nil{}}), Bk.Term.Ref{k}) : Bk.Term}; Equal.sym(Bk.Term, Ev.Term.spine(List.append(&2, Ev.Arg, ys2, Con{Ev.Arg{q, x2}, Nil{}}), Bk.Term.Ref{k}), Bk.Term.App{q, Ev.Term.spine(ys2, Bk.Term.Ref{k}), x2}, spine_end(ys2, Bk.Term.Ref{k}, q, x2))),
        passes_end(rs, ys, ys2, q, x, x2, ar, px)}

# Settled terms
# -------------

def Shape(b: Bool, -rs: List<&2, Sw.Rule>, -s: Bk.Term, t: Bk.Term) -> Data:
  match b:
    case True{}:
      Called<rs, s, t>
    case False{}:
      SW.Seen(rs, t, s)

# s moves to the value s2, which goes to t
type Settled<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term, -b: Bool> is Data:
  Settled{s2: Bk.Term, m: SM.Moves<ds, s, s2>, g: {RL.Term.good(s2, ds) == True{} : Bool}, w: Sw.Swap<rs, s2, t>, v: {Ev.Eval.vals(ds, s2, b) == True{} : Bool}, r: Shape(b, rs, s2, t)}

# as a part of the quantity q, which stays as it is when it is dead
type Kept<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -q: Bk.Quan, -x: Bk.Term, -x2: Bk.Term> is Data:
  Kept{y: Bk.Term, m: SM.Moves<ds, x, y>, c: {Th.Term.is_closed(y, 0n) == True{} : Bool}, a: {A.Quan.when(q, A.Term.alive(y, ds, Nil{})) == True{} : Bool}, w: Sw.Swap<rs, y, x2>, v: {A.Quan.when(q, Ev.Eval.vals(ds, y, False{})) == True{} : Bool}, r: SW.When(q, SW.Seen(rs, x2, y))}

def when_or(q: Bk.Quan, -b: Bool, h: {A.Quan.when(q, b) == True{} : Bool}) -> {Bool.or(Bool.not(Ev.Quan.live(q)), b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def or_when(q: Bk.Quan, -b: Bool, h: {Bool.or(Bool.not(Ev.Quan.live(q)), b) == True{} : Bool}) -> {A.Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def when_in(q: Bk.Quan, -b: Bool, h: {b == True{} : Bool}) -> {A.Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def kept(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +q: Bk.Quan, -x: Bk.Term, -x2: Bk.Term, y: Settled<ds, rs, x, x2, False{}>) -> Kept<ds, rs, q, x, x2>:
  match y:
    case Settled{+s2, m, +g, w, v, r}:
      Kept{s2, m, RL.good.c(s2, ds, g), when_in(q, A.Term.alive(s2, ds, Nil{}), RL.good.a(s2, ds, g)), w, when_in(q, Ev.Eval.vals(ds, s2, False{}), v), SW.when_in(q, SW.Seen(rs, x2, s2), r)}

def part(q: Bk.Quan, +ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, +x: Bk.Term, -x2: Bk.Term, +A: Bk.Term, +px: TD.TypedD<ds, Nil{}, x, A>, +c: {Th.Term.is_closed(x, 0n) == True{} : Bool}, +a: {A.Quan.when(q, A.Term.alive(x, ds, Nil{})) == True{} : Bool}, w: Sw.Swap<rs, x, x2>, v: {A.Quan.when(q, Ev.Eval.vals(es, x2, False{})) == True{} : Bool}, rx: @+px: TD.TypedD<ds, Nil{}, x, A> -> @+gx: {RL.Term.good(x, ds) == True{} : Bool} -> @vx: {Ev.Eval.vals(es, x2, False{}) == True{} : Bool} -> Settled<ds, rs, x, x2, False{}>) -> Kept<ds, rs, q, x, x2>:
  match q:
    case Bk.Quan.Q0{}:
      Kept{x, SM.Moves.done{{==}}, c, {==}, w, {==}, Unit{}}
    case Bk.Quan.Q1{}:
      kept(ds, rs, Bk.Quan.Q1{}, x, x2, rx(px, RL.good.of(x, ds, c, a), v))
    case Bk.Quan.Q2{}:
      kept(ds, rs, Bk.Quan.Q2{}, x, x2, rx(px, RL.good.of(x, ds, c, a), v))

def app_ok(b: Bool, +ok: Bool, -r: Maybe<Maybe<Bk.Term>>, h: {Ev.Eval.vals.app(b, ok, r) == True{} : Bool}) -> {ok == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.and.l(ok, Ev.Eval.waits(r), h)

def app_end(b: Bool, -S0: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +g: {RL.Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}, +r: Called<rs, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x2}>, +vf: {Bool.and(Ev.Eval.vals(ds, f, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))) == True{} : Bool}, h: {Ev.Eval.vals(es, Bk.Term.App{q, f2, x2}, b) == True{} : Bool}, m: SM.Moves<ds, S0, Bk.Term.App{q, f, x}>, w: Sw.Swap<rs, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x2}>) -> Settled<ds, rs, S0, Bk.Term.App{q, f2, x2}, b>:
  match b:
    case True{}:
      Settled{Bk.Term.App{q, f, x}, m, g, w, vf, r}
    case False{}:
      Settled{Bk.Term.App{q, f, x}, m, g, w, K.and.i(Bool.and(Ev.Eval.vals(ds, f, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, f, x})), vf, called_waits(ds, live, rs, rc, es, defs, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x2}, r, g, K.and.r(Bool.and(Ev.Eval.vals(es, f2, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, x2, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(es, Bk.Term.App{q, f2, x2})), h))), Unit{}}

def app_with(+b: Bool, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, +cx2: {Th.Term.is_closed(x2, 0n) == True{} : Bool}, +h: {Ev.Eval.vals(es, Bk.Term.App{q, f2, x2}, b) == True{} : Bool}, a: Settled<ds, rs, f, f2, True{}>, k: Kept<ds, rs, q, x, x2>) -> Settled<ds, rs, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x2}, b>:
  match a k:
    case Settled{+g, +m, +gg, +w, +v, +r} Kept{+y, +m1, +c, +al, +w1, +v1, +r1}:
      app_end(b, Bk.Term.App{q, f, x}, ds, live, rs, rc, es, defs, q, g, f2, y, x2, RL.good.app(q, g, y, ds, gg, c, al), called_app(rs, g, f2, q, y, x2, r, (w1, (c, (cx2, r1)))), K.and.i(Ev.Eval.vals(ds, g, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, y, False{})), v, when_or(q, Ev.Eval.vals(ds, y, False{}), v1)), h,
        SM.then(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, g, x}, Bk.Term.App{q, g, y}, SM.moves_fun(ds, q, x, f, g, m, cx), SM.moves_arg(ds, q, g, x, y, m1, RL.good.c(g, ds, gg))), Sw.Swap.app{q, g, f2, y, x2, w, w1, {==}, {==}})

def settle_app(+b: Bool, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, -T: Bk.Term, sx: Sw.Swap<rs, x, x2>, +g: {RL.Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}, +ct: {Th.Term.is_closed(Bk.Term.App{q, f2, x2}, 0n) == True{} : Bool}, +h: {Ev.Eval.vals(es, Bk.Term.App{q, f2, x2}, b) == True{} : Bool}, y: RG.Typed<ds, Nil{}, Bk.Term.App{q, f, x}, T>,
    rf: @+D: Bk.Term -> @+pf: TD.TypedD<ds, Nil{}, f, D> -> @+gf: {RL.Term.good(f, ds) == True{} : Bool} -> @vf: {Ev.Eval.vals(es, f2, True{}) == True{} : Bool} -> Settled<ds, rs, f, f2, True{}>,
    rx: @+D: Bk.Term -> @+px: TD.TypedD<ds, Nil{}, x, D> -> @+gx: {RL.Term.good(x, ds) == True{} : Bool} -> @vx: {Ev.Eval.vals(es, x2, False{}) == True{} : Bool} -> Settled<ds, rs, x, x2, False{}>) -> Settled<ds, rs, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x2}, b>:
  match y:
    case RG.Typed{+U, RG.GenApp{+D, +C, pf, +px, _}, _}:
      +ok = {app_ok(b, Bool.and(Ev.Eval.vals(es, f2, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, x2, False{}))), Ev.Eval.callWalk(es, Bk.Term.App{q, f2, x2}), h) : {Bool.and(Ev.Eval.vals(es, f2, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, x2, False{}))) == True{} : Bool}}
      +cg = {RL.good.c(Bk.Term.App{q, f, x}, ds, g) : {Bool.and(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n)) == True{} : Bool}}
      +ag = {RL.good.a(Bk.Term.App{q, f, x}, ds, g) : {Bool.and(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))) == True{} : Bool}}
      +cx = {K.and.r(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), cg) : {Th.Term.is_closed(x, 0n) == True{} : Bool}}
      app_with(b, ds, live, rs, rc, es, defs, q, f, f2, x, x2, cx, K.and.r(Th.Term.is_closed(f2, 0n), Th.Term.is_closed(x2, 0n), ct), h,
        rf(Bk.Term.All{q, D, C}, pf, RL.good.of(f, ds, K.and.l(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), cg), K.and.l(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), ag)), K.and.l(Ev.Eval.vals(es, f2, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, x2, False{})), ok)),
        part(q, ds, rs, es, x, x2, D, px, cx, K.and.r(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), ag), sx, or_when(q, Ev.Eval.vals(es, x2, False{}), K.and.r(Ev.Eval.vals(es, f2, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, x2, False{})), ok)), rx(D)))

def tup_with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +q: Bk.Quan, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +cb: {Th.Term.is_closed(b, 0n) == True{} : Bool}, k: Kept<ds, rs, q, a, a2>, y: Settled<ds, rs, b, b2, False{}>) -> Settled<ds, rs, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b2}, False{}>:
  match k y:
    case Kept{+a1, +m1, +c, +al, +w1, +v1, +r1} Settled{+b1, +m, +gg, +w, +v, +r}:
      Settled{Bk.Term.Tup{q, a1, b1}, SM.then(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a1, b}, Bk.Term.Tup{q, a1, b1}, SM.moves_fst(ds, q, b, a, a1, m1, cb), SM.moves_snd(ds, q, a1, b, b1, m, c)),
        RL.good.of(Bk.Term.Tup{q, a1, b1}, ds, K.and.i(Th.Term.is_closed(a1, 0n), Th.Term.is_closed(b1, 0n), c, RL.good.c(b1, ds, gg)), K.and.i(A.Quan.when(q, A.Term.alive(a1, ds, Nil{})), A.Term.alive(b1, ds, Nil{}), al, RL.good.a(b1, ds, gg))),
        Sw.Swap.tup{q, a1, a2, b1, b2, w1, w, {==}, {==}}, K.and.i(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, a1, False{})), Ev.Eval.vals(ds, b1, False{}), when_or(q, Ev.Eval.vals(ds, a1, False{}), v1), v),
        (a1, (b1, ({==}, (w1, (r1, (w, r))))))}

def settle_tup(b: Bool, +ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +q: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term, +b1: Bk.Term, +b2: Bk.Term, -T: Bk.Term, sa: Sw.Swap<rs, a1, a2>, +g: {RL.Term.good(Bk.Term.Tup{q, a1, b1}, ds) == True{} : Bool}, +h: {Ev.Eval.vals(es, Bk.Term.Tup{q, a2, b2}, b) == True{} : Bool}, y: RG.Typed<ds, Nil{}, Bk.Term.Tup{q, a1, b1}, T>,
    ra: @+D: Bk.Term -> @+px: TD.TypedD<ds, Nil{}, a1, D> -> @+gx: {RL.Term.good(a1, ds) == True{} : Bool} -> @vx: {Ev.Eval.vals(es, a2, False{}) == True{} : Bool} -> Settled<ds, rs, a1, a2, False{}>,
    rb: @+D: Bk.Term -> @+px: TD.TypedD<ds, Nil{}, b1, D> -> @+gx: {RL.Term.good(b1, ds) == True{} : Bool} -> @vx: {Ev.Eval.vals(es, b2, False{}) == True{} : Bool} -> Settled<ds, rs, b1, b2, False{}>) -> Settled<ds, rs, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{q, a2, b2}, b>:
  match b:
    case True{}:
      K.ff(Settled<ds, rs, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{q, a2, b2}, True{}>, h)
    case False{}:
      match y:
        case RG.Typed{+U, RG.GenTup{+D, +C, +pa, +pb, _}, _}:
          +cg = {RL.good.c(Bk.Term.Tup{q, a1, b1}, ds, g) : {Bool.and(Th.Term.is_closed(a1, 0n), Th.Term.is_closed(b1, 0n)) == True{} : Bool}}
          +ag = {RL.good.a(Bk.Term.Tup{q, a1, b1}, ds, g) : {Bool.and(A.Quan.when(q, A.Term.alive(a1, ds, Nil{})), A.Term.alive(b1, ds, Nil{})) == True{} : Bool}}
          +cb = {K.and.r(Th.Term.is_closed(a1, 0n), Th.Term.is_closed(b1, 0n), cg) : {Th.Term.is_closed(b1, 0n) == True{} : Bool}}
          tup_with(ds, rs, q, a1, a2, b1, b2, cb,
            part(q, ds, rs, es, a1, a2, D, pa, K.and.l(Th.Term.is_closed(a1, 0n), Th.Term.is_closed(b1, 0n), cg), K.and.l(A.Quan.when(q, A.Term.alive(a1, ds, Nil{})), A.Term.alive(b1, ds, Nil{}), ag), sa, or_when(q, Ev.Eval.vals(es, a2, False{}), K.and.l(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, a2, False{})), Ev.Eval.vals(es, b2, False{}), h)), ra(D)),
            rb(Ev.Term.inst(C, a1), pb, RL.good.of(b1, ds, cb, K.and.r(A.Quan.when(q, A.Term.alive(a1, ds, Nil{})), A.Term.alive(b1, ds, Nil{}), ag)), K.and.r(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, a2, False{})), Ev.Eval.vals(es, b2, False{}), h)))

def no_value(-G: Type, b: Bool, h: {Ev.Eval.vals.other(b, False{}) == True{} : Bool}) -> G:
  match b:
    case True{}:
      K.ff(G, h)
    case False{}:
      K.ff(G, h)

# a term that is a value by its form
def settle_form(b: Bool, -ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +s: Bk.Term, -t: Bk.Term, h: {Ev.Eval.vals.other(b, True{}) == True{} : Bool}, g: {RL.Term.good(s, ds) == True{} : Bool}, w: Sw.Swap<rs, s, t>, v: {Ev.Eval.vals(ds, s, False{}) == True{} : Bool}, r: SW.Seen(rs, t, s)) -> Settled<ds, rs, s, t, b>:
  match b:
    case True{}:
      K.ff(Settled<ds, rs, s, t, True{}>, h)
    case False{}:
      Settled{s, SM.Moves.done{{==}}, g, w, v, r}

def settle_ref(b: Bool, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +k: List<&2, Word(8n)>, +g: {RL.Term.good(Bk.Term.Ref{k}, ds) == True{} : Bool}, h: {Ev.Eval.vals(es, Bk.Term.Ref{k}, b) == True{} : Bool}) -> Settled<ds, rs, Bk.Term.Ref{k}, Bk.Term.Ref{k}, b>:
  match b:
    case True{}:
      Settled{Bk.Term.Ref{k}, SM.Moves.done{{==}}, g, Sw.Swap.ref{k, {==}, {==}}, {==}, Called{k, Nil{}, Nil{}, {==}, {==}, Unit{}}}
    case False{}:
      Settled{Bk.Term.Ref{k}, SM.Moves.done{{==}}, g, Sw.Swap.ref{k, {==}, {==}}, called_waits(ds, live, rs, rc, es, defs, Bk.Term.Ref{k}, Bk.Term.Ref{k}, Called{k, Nil{}, Nil{}, {==}, {==}, Unit{}}, g, h), Unit{}}

def type_vals(t: Bk.Term, +ds: List<&2, Bk.Def>, b: Bool, h: {Sw.Term.is_type(t) == True{} : Bool}) -> {Ev.Eval.vals(ds, t, b) == Ev.Eval.vals.other(b, True{}) : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Var{z0}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Ref{z0}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Ann{z0, z1}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Let{z0, z1, z2}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Min{z0, z1}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Lam{z0, z1}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Tup{z0, z1, z2}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Prj{+z0}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Prj{z0}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Lab{z0}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Mat{z0, z1, z2}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Efq{}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Rfl{}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Rwt{z0, z1, z2}, b) == Ev.Eval.vals.other(b, True{}) : Bool}, h)

def type_seen(-rs: List<&2, Sw.Rule>, t: Bk.Term, -s: Bk.Term, h: {Sw.Term.is_type(t) == True{} : Bool}) -> SW.Seen(rs, t, s):
  match t:
    case Bk.Term.Var{+z0}:
      K.ff(SW.Seen(rs, Bk.Term.Var{z0}, s), h)
    case Bk.Term.Ref{+z0}:
      K.ff(SW.Seen(rs, Bk.Term.Ref{z0}, s), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(SW.Seen(rs, Bk.Term.Ann{z0, z1}, s), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(SW.Seen(rs, Bk.Term.Let{z0, z1, z2}, s), h)
    case Bk.Term.Typ{+z0}:
      Unit{}
    case Bk.Term.Min{+z0, +z1}:
      K.ff(SW.Seen(rs, Bk.Term.Min{z0, z1}, s), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(SW.Seen(rs, Bk.Term.Lam{z0, z1}, s), h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(SW.Seen(rs, Bk.Term.App{z0, z1, z2}, s), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(SW.Seen(rs, Bk.Term.Tup{z0, z1, z2}, s), h)
    case Bk.Term.Prj{+z0}:
      K.ff(SW.Seen(rs, Bk.Term.Prj{z0}, s), h)
    case Bk.Term.Enu{+z0}:
      Unit{}
    case Bk.Term.Lab{+z0}:
      K.ff(SW.Seen(rs, Bk.Term.Lab{z0}, s), h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(SW.Seen(rs, Bk.Term.Mat{z0, z1, z2}, s), h)
    case Bk.Term.Efq{}:
      K.ff(SW.Seen(rs, Bk.Term.Efq{}, s), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Rfl{}:
      K.ff(SW.Seen(rs, Bk.Term.Rfl{}, s), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(SW.Seen(rs, Bk.Term.Rwt{z0, z1, z2}, s), h)

def settled.then(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +s: Bk.Term, +c: Bk.Term, +P: Bk.Term, w: SK.Flip<ds, s, c, P>, -t: Bk.Term, -b: Bool, x: Settled<ds, rs, c, t, b>) -> Settled<ds, rs, s, t, b>:
  match x:
    case Settled{+s2, m, g, w1, v, r}:
      Settled{s2, SM.flipped(ds, s, c, P, w, s2, m), g, w1, v, r}

def settle.rule(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), -b: Bool, -t: Bk.Term, +s: Bk.Term, +c: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, s, T>, x: SR.Turn<ds, s, c>, f: @+p: TD.TypedD<ds, Nil{}, c, T> -> @+g: {RL.Term.good(c, ds) == True{} : Bool} -> Settled<ds, rs, c, t, b>) -> Settled<ds, rs, s, t, b>:
  match x:
    case SR.Turn{+P, +w, +g}:
      settled.then(ds, rs, s, c, P, w, t, b, f(SK.flip.type(ds, Nil{}, s, c, P, w, T, p), g))

# (the values of the swapped term are values here)
def settle(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s0: Bk.Term, -t0: Bk.Term, w: Sw.Swap<rs, s0, t0>, +s: Bk.Term, +e0: {s == s0 : Bk.Term}, +t: Bk.Term, +e1: {t == t0 : Bk.Term}, +b: Bool, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, +g: {RL.Term.good(s, ds) == True{} : Bool}, +ct: {Th.Term.is_closed(t, 0n) == True{} : Bool}, +v: {Ev.Eval.vals(es, t, b) == True{} : Bool}) -> Settled<ds, rs, s, t, b>:
  match w:
    case Sw.Swap.rule{+i, +o, +k, +n, +bs, +c, +A1, +R, +xs, +at, +full, +et, +sb}:
      settle.rule(ds, book, live, short, rs, hold, es, defs, b, t, s, Ev.Term.subst(c, Sw.Args.env(xs, Nil{}), 0n), T, p, SM.turned(ds, book, live, short, rs, hold, i, o, k, n, bs, c, A1, R, xs, at, full, s, Equal.trans(Bk.Term, s, s0, Ev.Term.spine(xs, Bk.Term.Ref{k}), e0, et), T, p, g),
        (p1 => g1 => settle(ds, book, live, short, rs, hold, es, defs, rc, Ev.Term.subst(c, Sw.Args.env(xs, Nil{}), 0n), t0, sb, Ev.Term.subst(c, Sw.Args.env(xs, Nil{}), 0n), {==}, t, e1, b, T, p1, g1, ct, v)))
    case Sw.Swap.type{+a, +c, +ha, +hb, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, a, e0, et) : {s == a : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, c, e1, eu) : {t == c : Bk.Term}}
      +hs = {(%Equal.sym(Bk.Term, s, a, es1) : {Sw.Term.is_type(_) == True{} : Bool}; ha) : {Sw.Term.is_type(s) == True{} : Bool}}
      +hh = {(%Equal.sym(Bk.Term, t, c, et1) : {Sw.Term.is_type(_) == True{} : Bool}; hb) : {Sw.Term.is_type(t) == True{} : Bool}}
      settle_form(b, ds, rs, s, t, (%type_vals(t, es, b, hh) : {_ == True{} : Bool}; v), g, Sw.Swap.type{s, t, hs, hh, {==}, {==}}, (%Equal.sym(Bool, Ev.Eval.vals(ds, s, False{}), True{}, type_vals(s, ds, False{}, hs)) : {_ == True{} : Bool}; {==}), type_seen(rs, t, s, hh))
    case Sw.Swap.var{+i, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Var{i}, e0, et) : {s == Bk.Term.Var{i} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Var{i}, e1, eu) : {t == Bk.Term.Var{i} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Var{i}, b) == True{} : Bool}}
      no_value(Settled<ds, rs, s, t, b>, b, v1)
    case Sw.Swap.ref{+k, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Ref{k}, e0, et) : {s == Bk.Term.Ref{k} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Ref{k}, e1, eu) : {t == Bk.Term.Ref{k} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Ref{k}, b) == True{} : Bool}}
      %Equal.sym(Bk.Term, s, Bk.Term.Ref{k}, es1) : Settled<ds, rs, _, t, b>
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et1) : Settled<ds, rs, Bk.Term.Ref{k}, _, b>
      +g1 = {(%es1 : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Ref{k}, ds) == True{} : Bool}}
      settle_ref(b, ds, live, rs, rc, es, defs, k, g1, v1)
    case Sw.Swap.lab{+k, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Lab{k}, e0, et) : {s == Bk.Term.Lab{k} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Lab{k}, e1, eu) : {t == Bk.Term.Lab{k} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Lab{k}, b) == True{} : Bool}}
      %Equal.sym(Bk.Term, s, Bk.Term.Lab{k}, es1) : Settled<ds, rs, _, t, b>
      %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et1) : Settled<ds, rs, Bk.Term.Lab{k}, _, b>
      +g1 = {(%es1 : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Lab{k}, ds) == True{} : Bool}}
      settle_form(b, ds, rs, Bk.Term.Lab{k}, Bk.Term.Lab{k}, v1, g1, Sw.Swap.lab{k, {==}, {==}}, {==}, {==})
    case Sw.Swap.rfl{+et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Rfl{}, e0, et) : {s == Bk.Term.Rfl{} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Rfl{}, e1, eu) : {t == Bk.Term.Rfl{} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Rfl{}, b) == True{} : Bool}}
      %Equal.sym(Bk.Term, s, Bk.Term.Rfl{}, es1) : Settled<ds, rs, _, t, b>
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et1) : Settled<ds, rs, Bk.Term.Rfl{}, _, b>
      +g1 = {(%es1 : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Rfl{}, ds) == True{} : Bool}}
      settle_form(b, ds, rs, Bk.Term.Rfl{}, Bk.Term.Rfl{}, v1, g1, Sw.Swap.rfl{{==}, {==}}, {==}, {==})
    case Sw.Swap.efq{+et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Efq{}, e0, et) : {s == Bk.Term.Efq{} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Efq{}, e1, eu) : {t == Bk.Term.Efq{} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Efq{}, b) == True{} : Bool}}
      %Equal.sym(Bk.Term, s, Bk.Term.Efq{}, es1) : Settled<ds, rs, _, t, b>
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et1) : Settled<ds, rs, Bk.Term.Efq{}, _, b>
      +g1 = {(%es1 : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Efq{}, ds) == True{} : Bool}}
      settle_form(b, ds, rs, Bk.Term.Efq{}, Bk.Term.Efq{}, v1, g1, Sw.Swap.efq{{==}, {==}}, {==}, Unit{})
    case Sw.Swap.ann{+x, +x2, +T1, +T2, +sx, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Ann{x, T1}, e0, et) : {s == Bk.Term.Ann{x, T1} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Ann{x2, T2}, e1, eu) : {t == Bk.Term.Ann{x2, T2} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Ann{x2, T2}, b) == True{} : Bool}}
      no_value(Settled<ds, rs, s, t, b>, b, v1)
    case Sw.Swap.lett{+q, +u1, +u2, +f, +f2, +sv, +sf, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Let{q, u1, f}, e0, et) : {s == Bk.Term.Let{q, u1, f} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Let{q, u2, f2}, e1, eu) : {t == Bk.Term.Let{q, u2, f2} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Let{q, u2, f2}, b) == True{} : Bool}}
      no_value(Settled<ds, rs, s, t, b>, b, v1)
    case Sw.Swap.min{+a1, +a2, +b1, +b2, +sa, +sb, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Min{a1, b1}, e0, et) : {s == Bk.Term.Min{a1, b1} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Min{a2, b2}, e1, eu) : {t == Bk.Term.Min{a2, b2} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Min{a2, b2}, b) == True{} : Bool}}
      no_value(Settled<ds, rs, s, t, b>, b, v1)
    case Sw.Swap.lam{+q, +f, +f2, +sf, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Lam{q, f}, e0, et) : {s == Bk.Term.Lam{q, f} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Lam{q, f2}, e1, eu) : {t == Bk.Term.Lam{q, f2} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Lam{q, f2}, b) == True{} : Bool}}
      %Equal.sym(Bk.Term, s, Bk.Term.Lam{q, f}, es1) : Settled<ds, rs, _, t, b>
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f2}, et1) : Settled<ds, rs, Bk.Term.Lam{q, f}, _, b>
      +g1 = {(%es1 : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Lam{q, f}, ds) == True{} : Bool}}
      settle_form(b, ds, rs, Bk.Term.Lam{q, f}, Bk.Term.Lam{q, f2}, v1, g1, Sw.Swap.lam{q, f, f2, sf, {==}, {==}}, {==}, Unit{})
    case Sw.Swap.app{+q, +f, +f2, +x, +x2, +sf, +sx, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.App{q, f, x}, e0, et) : {s == Bk.Term.App{q, f, x} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f2, x2}, e1, eu) : {t == Bk.Term.App{q, f2, x2} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.App{q, f2, x2}, b) == True{} : Bool}}
      %Equal.sym(Bk.Term, s, Bk.Term.App{q, f, x}, es1) : Settled<ds, rs, _, t, b>
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f2, x2}, et1) : Settled<ds, rs, Bk.Term.App{q, f, x}, _, b>
      +g1 = {(%es1 : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}}
      +c1 = {(%et1 : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.App{q, f2, x2}, 0n) == True{} : Bool}}
      +p1 = {(%es1 : TD.TypedD<ds, Nil{}, _, T>; p) : TD.TypedD<ds, Nil{}, Bk.Term.App{q, f, x}, T>}
      settle_app(b, ds, live, rs, rc, es, defs, q, f, f2, x, x2, T, sx, g1, c1, v1, RG.gen(ds, Nil{}, Bk.Term.App{q, f, x}, T, p1, T, {==}),
        (D => px => gx => vx => settle(ds, book, live, short, rs, hold, es, defs, rc, f, f2, sf, f, {==}, f2, {==}, True{}, D, px, gx, K.and.l(Th.Term.is_closed(f2, 0n), Th.Term.is_closed(x2, 0n), c1), vx)),
        (D => px => gx => vx => settle(ds, book, live, short, rs, hold, es, defs, rc, x, x2, sx, x, {==}, x2, {==}, False{}, D, px, gx, K.and.r(Th.Term.is_closed(f2, 0n), Th.Term.is_closed(x2, 0n), c1), vx)))
    case Sw.Swap.tup{+q, +a1, +a2, +b1, +b2, +sa, +sb, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Tup{q, a1, b1}, e0, et) : {s == Bk.Term.Tup{q, a1, b1} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Tup{q, a2, b2}, e1, eu) : {t == Bk.Term.Tup{q, a2, b2} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Tup{q, a2, b2}, b) == True{} : Bool}}
      %Equal.sym(Bk.Term, s, Bk.Term.Tup{q, a1, b1}, es1) : Settled<ds, rs, _, t, b>
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a2, b2}, et1) : Settled<ds, rs, Bk.Term.Tup{q, a1, b1}, _, b>
      +g1 = {(%es1 : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Tup{q, a1, b1}, ds) == True{} : Bool}}
      +c1 = {(%et1 : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Tup{q, a2, b2}, 0n) == True{} : Bool}}
      +p1 = {(%es1 : TD.TypedD<ds, Nil{}, _, T>; p) : TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, a1, b1}, T>}
      settle_tup(b, ds, rs, es, q, a1, a2, b1, b2, T, sa, g1, v1, RG.gen(ds, Nil{}, Bk.Term.Tup{q, a1, b1}, T, p1, T, {==}),
        (D => px => gx => vx => settle(ds, book, live, short, rs, hold, es, defs, rc, a1, a2, sa, a1, {==}, a2, {==}, False{}, D, px, gx, K.and.l(Th.Term.is_closed(a2, 0n), Th.Term.is_closed(b2, 0n), c1), vx)),
        (D => px => gx => vx => settle(ds, book, live, short, rs, hold, es, defs, rc, b1, b2, sb, b1, {==}, b2, {==}, False{}, D, px, gx, K.and.r(Th.Term.is_closed(a2, 0n), Th.Term.is_closed(b2, 0n), c1), vx)))
    case Sw.Swap.prj{+h, +h2, +sh, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Prj{h}, e0, et) : {s == Bk.Term.Prj{h} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Prj{h2}, e1, eu) : {t == Bk.Term.Prj{h2} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Prj{h2}, b) == True{} : Bool}}
      %Equal.sym(Bk.Term, s, Bk.Term.Prj{h}, es1) : Settled<ds, rs, _, t, b>
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h2}, et1) : Settled<ds, rs, Bk.Term.Prj{h}, _, b>
      +g1 = {(%es1 : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Prj{h}, ds) == True{} : Bool}}
      settle_form(b, ds, rs, Bk.Term.Prj{h}, Bk.Term.Prj{h2}, v1, g1, Sw.Swap.prj{h, h2, sh, {==}, {==}}, {==}, Unit{})
    case Sw.Swap.mat{+k, +h, +h2, +m, +m2, +sh, +sm, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Mat{k, h, m}, e0, et) : {s == Bk.Term.Mat{k, h, m} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Mat{k, h2, m2}, e1, eu) : {t == Bk.Term.Mat{k, h2, m2} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Mat{k, h2, m2}, b) == True{} : Bool}}
      %Equal.sym(Bk.Term, s, Bk.Term.Mat{k, h, m}, es1) : Settled<ds, rs, _, t, b>
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h2, m2}, et1) : Settled<ds, rs, Bk.Term.Mat{k, h, m}, _, b>
      +g1 = {(%es1 : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Mat{k, h, m}, ds) == True{} : Bool}}
      settle_form(b, ds, rs, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, h2, m2}, v1, g1, Sw.Swap.mat{k, h, h2, m, m2, sh, sm, {==}, {==}}, {==}, Unit{})
    case Sw.Swap.rwt{+y0, +y2, +Q, +Q2, +f, +f2, +se, +sf, +et, +eu}:
      +es1 = {Equal.trans(Bk.Term, s, s0, Bk.Term.Rwt{y0, Q, f}, e0, et) : {s == Bk.Term.Rwt{y0, Q, f} : Bk.Term}}
      +et1 = {Equal.trans(Bk.Term, t, t0, Bk.Term.Rwt{y2, Q2, f2}, e1, eu) : {t == Bk.Term.Rwt{y2, Q2, f2} : Bk.Term}}
      +v1 = {(%et1 : {Ev.Eval.vals(es, _, b) == True{} : Bool}; v) : {Ev.Eval.vals(es, Bk.Term.Rwt{y2, Q2, f2}, b) == True{} : Bool}}
      no_value(Settled<ds, rs, s, t, b>, b, v1)
