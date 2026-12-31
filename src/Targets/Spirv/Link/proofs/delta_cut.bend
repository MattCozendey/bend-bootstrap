# The old and the new pieces of a row
# ===================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/place.bend as Pl
import ../edit.bend as Ed
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cells_row.bend as R
import ./delta_olds.bend as Do
import ./first_slots.bend as S
import ./fit_lack.bend as Fk
import ./mark_list.bend as Ml
import ./marks.bend as Mk
import ./pieces.bend as P
import ./row_parts.bend as Rp
import ./sites.bend as Si
import ./trail.bend as Tr

def Fs() -> Data:
  P.Fs()

def Cat(a: Fs(), b: Fs()) -> Fs():
  K.app(Rl.Fragment, a, b)

# zs are pieces at the places ps, and then pieces at qs
type Cut<-zs: Fs(), -ps: Rp.Ps(), -qs: Rp.Ps()> is Data:
  Cut{xs: Fs(), ys: Fs(), e: {Cat(xs, ys) == zs : Fs()}, a: {S.Parts(xs) == ps : Rp.Ps()}, b: {S.Parts(ys) == qs : Rp.Ps()}}

def cons.parts(x: Rl.Fragment, +xs: Fs(), +p: Pl.Part, -ps: Rp.Ps(), ex: {S.Parts([x]) == [p] : Rp.Ps()}, a: {S.Parts(xs) == ps : Rp.Ps()}) -> {S.Parts(Con{x, xs}) == Con{p, ps} : Rp.Ps()}:
  match x:
    case Rl.Fragment{+j, +w, +k, +ws}:
      %a : {S.Parts(Con{Rl.Fragment{j, w, k, ws}, xs}) == Con{p, _} : Rp.Ps()}
      Equal.cong(Rp.Ps(), Rp.Ps(), l => Rp.Cat(l, S.Parts(xs)), S.Parts([Rl.Fragment{j, w, k, ws}]), [p], ex)

def First(l: Rp.Ps()) -> Rp.Ps():
  match l:
    case Nil{}:
      Nil{}
    case Con{p, _}:
      [p]

def one.eq(+v: Pl.Part, +p: Pl.Part, +us: Rp.Ps(), +vs: Rp.Ps(), e: {Con{v, us} == Con{p, vs} : Rp.Ps()}) -> {[v] == [p] : Rp.Ps()}:
  Equal.cong(Rp.Ps(), Rp.Ps(), l => First(l), Con{v, us}, Con{p, vs}, e)

def cut.next(+x: Rl.Fragment, -zs: Fs(), +p: Pl.Part, -ps: Rp.Ps(), -qs: Rp.Ps(), +ex: {S.Parts([x]) == [p] : Rp.Ps()}, h: Cut<zs, ps, qs>) -> Cut<Con{x, zs}, Con{p, ps}, qs>:
  match h:
    case Cut{+xs, +ys, e, a, b}:
      Cut{Con{x, xs}, ys, Equal.cong(Fs(), Fs(), l => Con{x, l}, Cat(xs, ys), zs, e), cons.parts(x, xs, p, ps, ex, a), b}

def cut(ps: Rp.Ps(), zs: Fs(), +qs: Rp.Ps(), +e: {S.Parts(zs) == Rp.Cat(ps, qs) : Rp.Ps()}) -> Cut<zs, ps, qs>:
  match ps zs:
    case Nil{} +us:
      Cut{Nil{}, us, {==}, {==}, e}
    case Con{+p, +rest} Nil{}:
      K.ft(Cut<Nil{}, Con{p, rest}, qs>, Equal.cong(Rp.Ps(), Bool, l => List.is_empty(&2, Pl.Part, l), Nil{}, Con{p, Rp.Cat(rest, qs)}, e))
    case Con{+p, +rest} Con{Rl.Fragment{+j, +w, +k, +ws}, +us}:
      +x : Rl.Fragment = Rl.Fragment{j, w, k, ws}
      +v : Pl.Part = Pl.Part{S.Key(j), U32.from_nat(w)}
      cut.next(x, us, p, rest, qs, one.eq(v, p, S.Parts(us), Rp.Cat(rest, qs), e), cut(rest, us, qs, Equal.cong(Rp.Ps(), Rp.Ps(), l => List.tail(&2, Pl.Part, l), Con{v, S.Parts(us)}, Con{p, Rp.Cat(rest, qs)}, e)))

def parts.len(xs: Fs()) -> {List.length(&2, Pl.Part, S.Parts(xs)) == R.Len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Rl.Fragment{_, _, _, _}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Pl.Part, S.Parts(rest)), R.Len(rest), parts.len(rest))

# Both parts of a list
# --------------------

def numbered.l(xs: Fs(), +i: Nat, +ys: Fs(), h: P.Numbered(Cat(xs, ys), i)) -> P.Numbered(xs, i):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Rl.Fragment{_, _, _, _}, +rest} Tuple{e, more}:
      (e, numbered.l(rest, 1n+i, ys, more))

def numbered.r(xs: Fs(), +i: Nat, +ys: Fs(), h: P.Numbered(Cat(xs, ys), i)) -> P.Numbered(ys, Nat.add(R.Len(xs), i)):
  match xs h:
    case Nil{} g:
      g
    case Con{Rl.Fragment{_, _, _, _}, +rest} Tuple{_, more}:
      %K.add.succ(R.Len(rest), i) : P.Numbered(ys, _)
      numbered.r(rest, 1n+i, ys, more)

def finds.l(xs: Fs(), +ys: Fs(), +all: Fs(), h: Ml.Finds(Cat(xs, ys), all)) -> Ml.Finds(xs, all):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{e, more}:
      (e, finds.l(rest, ys, all, more))

# The old places
# --------------

def slot.at(xs: Fs(), d: Nat, +i: Nat, +ps: Pl.Places, +n: Nat, +small: P.Small(n), f: P.Fit(xs, i, n), +idx: Tr.Indexed(ps), +ec: {Ed.Places.count(ps) == i : Nat}, +lt: {Nat.is_lt(d, R.Len(xs)) == True{} : Bool}) ->
  {Pl.Places.slot(Pl.Places.adds(S.Parts(xs), ps), S.Key(Nat.add(d, i))) == Some{Nat.add(d, i)} : Maybe<&2, Nat>}:
  match xs d f:
    case Nil{} +e _:
      K.lt.zero({Pl.Places.slot(ps, S.Key(Nat.add(e, i))) == Some{Nat.add(e, i)} : Maybe<&2, Nat>}, e, lt)
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} 0n Tuple{+q, +more}:
      +v = U32.from_nat(w)
      +ps1 = Pl.Places.add(ps, S.Key(i), v)
      %Equal.sym(Nat, j, i, q) : {Pl.Places.slot(Pl.Places.adds(S.Parts(rest), Pl.Places.add(ps, S.Key(_), v)), S.Key(i)) == Some{i} : Maybe<&2, Nat>}
      K.trans3(Maybe<&2, Nat>, Pl.Places.slot(Pl.Places.adds(S.Parts(rest), ps1), S.Key(i)), Pl.Places.slot(ps1, S.Key(i)), Some{Ed.Places.count(ps)}, Some{i},
        Fk.slot.keep(rest, 1n+i, i, ps1, n, small, more, K.lt.next(i)), Fk.slot.new(ps, S.Key(i), v), Equal.cong(Nat, Maybe<&2, Nat>, x => Some{x}, Ed.Places.count(ps), i, ec))
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} 1n++e Tuple{+q, +more}:
      +v = U32.from_nat(w)
      +ps1 = Pl.Places.add(ps, S.Key(i), v)
      %Equal.sym(Nat, j, i, q) : {Pl.Places.slot(Pl.Places.adds(S.Parts(rest), Pl.Places.add(ps, S.Key(_), v)), S.Key(1n+Nat.add(e, i))) == Some{1n+Nat.add(e, i)} : Maybe<&2, Nat>}
      %K.add.succ(e, i) : {Pl.Places.slot(Pl.Places.adds(S.Parts(rest), ps1), S.Key(_)) == Some{_} : Maybe<&2, Nat>}
      slot.at(rest, e, 1n+i, ps1, n, small, more, Tr.indexed.add(ps, S.Key(i), v, idx),
        Equal.trans(Nat, Ed.Places.count(ps1), 1n+Ed.Places.count(ps), 1n+i, Tr.count.add(ps, S.Key(i), v, idx), Equal.cong(Nat, Nat, x => 1n+x, Ed.Places.count(ps), i, ec)), lt)

def Row.places(+xs: Fs()) -> Pl.Places:
  Pl.Places.adds(S.Parts(xs), Pl.Places.none())

# the old pieces have their slots
def olds.placed(olds: Fs(), +xs: Fs(), +ys: Fs(), +n: Nat, +small: P.Small(n), +f: P.Fit(xs, 0n, n), +en: {R.Len(xs) == n : Nat}, h: Ml.Fine(olds, ys, n)) -> Do.Placed(olds, Row.places(xs), n):
  match olds h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{_, +lt}, more}:
      ((%K.add.zero(Mk.Idx(x)) : {Pl.Places.slot(Row.places(xs), S.Key(_)) == Some{_} : Maybe<&2, Nat>};
        slot.at(xs, Mk.Idx(x), 0n, Pl.Places.none(), n, small, f, Tr.indexed.none(), {==}, (%Equal.sym(Nat, R.Len(xs), n, en) : {Nat.is_lt(Mk.Idx(x), _) == True{} : Bool}; lt)), lt),
        olds.placed(rest, xs, ys, n, small, f, en, more))

# no slot above the pieces xs
def slot.above(xs: Fs(), +i: Nat, +k: Nat, +ps: Pl.Places, +n: Nat, +small: P.Small(n), f: P.Fit(xs, i, n), +le: {Nat.is_le(Nat.add(R.Len(xs), i), k) == True{} : Bool}, +kn: {Nat.is_le(k, n) == True{} : Bool}) ->
  {Pl.Places.slot(Pl.Places.adds(S.Parts(xs), ps), S.Key(k)) == Pl.Places.slot(ps, S.Key(k)) : Maybe<&2, Nat>}:
  match xs f:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{+q, +more}:
      +v = U32.from_nat(w)
      +ps1 = Pl.Places.add(ps, S.Key(i), v)
      +next : {Nat.is_le(Nat.add(R.Len(rest), 1n+i), k) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(R.Len(rest), 1n+i), 1n+Nat.add(R.Len(rest), i), K.add.succ(R.Len(rest), i)) : {Nat.is_le(_, k) == True{} : Bool}; le)
      +ik = K.le.lt(i, k, K.le.trans(1n+i, Nat.add(R.Len(rest), 1n+i), k, K.le.right(R.Len(rest), 1n+i), next))
      %Equal.sym(Nat, j, i, q) : {Pl.Places.slot(Pl.Places.adds(S.Parts(rest), Pl.Places.add(ps, S.Key(_), v)), S.Key(k)) == Pl.Places.slot(ps, S.Key(k)) : Maybe<&2, Nat>}
      Equal.trans(Maybe<&2, Nat>, Pl.Places.slot(Pl.Places.adds(S.Parts(rest), ps1), S.Key(k)), Pl.Places.slot(ps1, S.Key(k)), Pl.Places.slot(ps, S.Key(k)),
        slot.above(rest, 1n+i, k, ps1, n, small, more, next, kn), S.slot.other(ps, S.Key(k), S.Key(i), v, S.key.ne(i, k, n, small, ik, kn)))

def absent.above(zs: Fs(), +k: Nat, +xs: Fs(), +n: Nat, +small: P.Small(n), +f: P.Fit(xs, 0n, n), g: P.Fit(zs, k, n), +le: {Nat.is_le(R.Len(xs), k) == True{} : Bool}) -> S.Absent(zs, k, Row.places(xs)):
  match zs g:
    case Nil{} _:
      Unit{}
    case Con{Rl.Fragment{_, _, _, _}, +rest} Tuple{_, +more}:
      (slot.above(xs, 0n, k, Pl.Places.none(), n, small, f, (%Equal.sym(Nat, Nat.add(R.Len(xs), 0n), R.Len(xs), K.add.zero(R.Len(xs))) : {Nat.is_le(_, k) == True{} : Bool}; le), K.lt.weak(k, n, K.le.lt(k, n, P.fit.le(rest, 1n+k, n, more)))),
        absent.above(rest, 1n+k, xs, n, small, f, more, K.le.succ(R.Len(xs), k, le)))

def adds.app(ps: Rp.Ps(), +qs: Rp.Ps(), +p: Pl.Places) -> {Pl.Places.adds(Rp.Cat(ps, qs), p) == Pl.Places.adds(qs, Pl.Places.adds(ps, p)) : Pl.Places}:
  match ps:
    case Nil{}:
      {==}
    case Con{Pl.Part{+k, +w}, +rest}:
      adds.app(rest, qs, Pl.Places.add(p, k, w))

# The new pieces are marked
# -------------------------

def find.above(xs: Fs(), +i: Nat, +k: Nat, m: P.Numbered(xs, i), +le: {Nat.is_le(Nat.add(R.Len(xs), i), k) == True{} : Bool}) -> {Mk.Find(xs, k) == None{} : Si.Piece()}:
  match xs m:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{+q, more}:
      +x : Rl.Fragment = Rl.Fragment{j, w, top, ws}
      +next : {Nat.is_le(Nat.add(R.Len(rest), 1n+i), k) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(R.Len(rest), 1n+i), 1n+Nat.add(R.Len(rest), i), K.add.succ(R.Len(rest), i)) : {Nat.is_le(_, k) == True{} : Bool}; le)
      +ik = K.le.lt(i, k, K.le.trans(1n+i, Nat.add(R.Len(rest), 1n+i), k, K.le.right(R.Len(rest), 1n+i), next))
      %Equal.sym(Bool, Nat.is_eq(k, j), False{}, (%Equal.sym(Nat, j, i, q) : {Nat.is_eq(k, _) == False{} : Bool}; Si.ne.gt(k, i, ik))) : {Si.Else(Si.Hits(_, x), Mk.Find(rest, k)) == None{} : Si.Piece()}
      find.above(rest, 1n+i, k, more, next)

def new.if(g: Si.Piece(), +xs: Fs(), +y: Rl.Fragment, +m0: R.Names(), +m: R.Names(), +no: {Mk.Find(xs, Mk.Idx(y)) == None{} : Si.Piece()}, h: Mk.Good(g, xs, m0, m, None{}, y)) -> {g == Some{y} : Si.Piece()}:
  match g h:
    case None{} Tuple{e, _}:
      K.none.some(Rl.Fragment, {None{} == Some{y} : Si.Piece()}, y, Equal.trans(Si.Piece(), None{}, Mk.Find(xs, Mk.Idx(y)), Some{y}, Equal.sym(Si.Piece(), Mk.Find(xs, Mk.Idx(y)), None{}, no), e))
    case Some{+x} e:
      Equal.cong(Rl.Fragment, Si.Piece(), z => Some{z}, x, y, e)

def news.hold(zs: Fs(), +k: Nat, +xs: Fs(), +js: Cl.Tr(), +m0: R.Names(), +m: R.Names(), +nx: P.Numbered(xs, 0n), nz: P.Numbered(zs, k), h: Mk.Marked(zs, js, xs, m0, m, None{}), +le: {Nat.is_le(R.Len(xs), k) == True{} : Bool}) -> P.Holds(js, k, zs):
  match zs nz h:
    case Nil{} _ _:
      Unit{}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{+q, more} Tuple{g, others}:
      +y : Rl.Fragment = Rl.Fragment{j, w, top, ws}
      ((%q : {Cl.Get(js, _) == Some{y} : Si.Piece()}; new.if(Cl.Get(js, j), xs, y, m0, m, find.above(xs, 0n, j, nx,
          (%Equal.sym(Nat, j, k, q) : {Nat.is_le(Nat.add(R.Len(xs), 0n), _) == True{} : Bool}; %Equal.sym(Nat, Nat.add(R.Len(xs), 0n), R.Len(xs), K.add.zero(R.Len(xs))) : {Nat.is_le(_, k) == True{} : Bool}; le)), g)),
        news.hold(rest, 1n+k, xs, js, m0, m, nx, more, others, K.le.succ(R.Len(xs), k, le)))
