import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ./subst.bend as S
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ./run_ends_below.bend as B
import ./run_ends_pat.bend as P

# A call that a case tree makes has a smaller label
# =================================================
#
# Lean: desc_lex and hcl. The label of a call that the live check of a def's body allows is
# below the label of the call that runs the body.

def cmp.absurd(-G: Data, o: Cmp, n: {Cmp.is_lt(o) == False{} : Bool}, h: {o == LT{} : Cmp}) -> G:
  K.ft(G, (%h : {Cmp.is_lt(_) == False{} : Bool}; n))

# Columns
# -------

def Args.drop(xs: List<&2, Ev.Arg>, j: Nat) -> List<&2, Ev.Arg>:
  match xs j:
    case Nil{} _:
      Nil{}
    case Con{x, rest} 0n:
      Con{x, rest}
    case Con{_, rest} 1n+i:
      Args.drop(rest, i)

# the argument of the column j, whose liveness is l
type Column<-ds: List<&2, Bk.Def>, -cols: List<&2, Bool>, -xs: List<&2, Ev.Arg>, -j: Nat, -l: Bool> is Data:
  Column{
    q: Bk.Quan,
    x: Bk.Term,
    ed: {Args.drop(xs, j) == Con{Ev.Arg{q, x}, Args.drop(xs, 1n+j)} : List<&2, Ev.Arg>},
    et: {Z.Args.term(xs, j) == Some{x} : Maybe<&2, Bk.Term>},
    el: {Ev.Quan.live(q) == l : Bool},
    cx: {Th.Term.is_closed(x, 0n) == True{} : Bool},
    vx: {A.Quan.when(q, Ev.Eval.vals(ds, x, False{})) == True{} : Bool},
    lt: {Nat.is_lt(j, List.length(&2, Bool, cols)) == True{} : Bool}
  }

def drop.zero(xs: List<&2, Ev.Arg>) -> {Args.drop(xs, 0n) == xs : List<&2, Ev.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def bool.of(m: Maybe<&2, Bool>, d: Bool) -> Bool:
  K.Maybe.or_else(Bool, m, d)

def column.next(-ds: List<&2, Bk.Def>, -b: Bool, -cols: List<&2, Bool>, -p: Bk.Quan, -w: Bk.Term, -xs: List<&2, Ev.Arg>, -i: Nat, -l: Bool, r: Column<ds, cols, xs, i, l>) -> Column<ds, Con{b, cols}, Con{Ev.Arg{p, w}, xs}, 1n+i, l>:
  match r:
    case Column{+q, +x, ed, et, el, cx, vx, lt}:
      Column{q, x, ed, et, el, cx, vx, lt}

def column(cols: List<&2, Bool>, xs: List<&2, Ev.Arg>, j: Nat, -ds: List<&2, Bk.Def>, +l: Bool, h: {Lv.Cols.at(cols, j) == Some{l} : Maybe<&2, Bool>}, c: Z.Columns(cols, xs, ds)) -> Column<ds, cols, xs, j, l>:
  match cols xs j:
    case Nil{} +xs +j:
      K.none.some(Bool, Column<ds, Nil{}, xs, j, l>, l, h)
    case Con{+b, +cols} Nil{} +j:
      Empty.absurd(Column<ds, Con{b, cols}, Nil{}, j, l>, c)
    case Con{+b, _} Con{Ev.Arg{+q, +x}, +rest} 0n:
      (el, Tuple{cx, Tuple{vx, _}}) = c
      Column{q, x, (%Equal.sym(List<&2, Ev.Arg>, Args.drop(rest, 0n), rest, drop.zero(rest)) : {Con{Ev.Arg{q, x}, rest} == Con{Ev.Arg{q, x}, _} : List<&2, Ev.Arg>}; {==}), {==}, Equal.trans(Bool, Ev.Quan.live(q), b, l, el, K.some.inj(Bool, b, l, h)), cx, vx, {==}}
    case Con{+b, +cols} Con{Ev.Arg{+q, +x}, +rest} 1n+(+i):
      (_, Tuple{_, Tuple{_, more}}) = c
      column.next(ds, b, cols, q, x, rest, i, l, column(cols, rest, i, ds, l, h, more))

# Sizes that a comparison shows
# -----------------------------

def value.if(-b: Bool, -n: Nat, h: {b == True{} : Bool}) -> {Z.Size.if(b, n) == Some{n} : Maybe<&2, Nat>}:
  %Equal.sym(Bool, b, True{}, h) : {Z.Size.if(_, n) == Some{n} : Maybe<&2, Nat>}
  {==}

def size.value(+ds: List<&2, Bk.Def>, q: Bk.Quan, +x: Bk.Term, hq: {Ev.Quan.live(q) == True{} : Bool}, vx: {Ev.Eval.vals(ds, x, False{}) == True{} : Bool}, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}) -> {Z.Arg.size(ds, q, x) == Some{Z.Term.size(x)} : Maybe<&2, Nat>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({Some{0n} == Some{Z.Term.size(x)} : Maybe<&2, Nat>}, hq)
    case Bk.Quan.Q1{}:
      value.if(Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)), Z.Term.size(x), K.and.i(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n), vx, cx))
    case Bk.Quan.Q2{}:
      value.if(Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)), Z.Term.size(x), K.and.i(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n), vx, cx))

def size.dead(-ds: List<&2, Bk.Def>, q: Bk.Quan, -x: Bk.Term, hq: {Ev.Quan.live(q) == False{} : Bool}) -> {Z.Arg.size(ds, q, x) == Some{0n} : Maybe<&2, Nat>}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      K.ft({Z.Arg.size(ds, Bk.Quan.Q1{}, x) == Some{0n} : Maybe<&2, Nat>}, hq)
    case Bk.Quan.Q2{}:
      K.ft({Z.Arg.size(ds, Bk.Quan.Q2{}, x) == Some{0n} : Maybe<&2, Nat>}, hq)

# the sizes m and n, when a comparison gives o
type Sizes<-m: Maybe<&2, Nat>, -n: Maybe<&2, Nat>, -o: Cmp> is Data:
  Sizes{a: Nat, b: Nat, em: {m == Some{a} : Maybe<&2, Nat>}, en: {n == Some{b} : Maybe<&2, Nat>}, le: {Nat.is_le(Nat.add(B.Cmp.gap(o), a), b) == True{} : Bool}}

def Sized(o: Cmp, -m: Maybe<&2, Nat>, -n: Maybe<&2, Nat>) -> Data:
  match o:
    case GT{}:
      Unit
    case LT{}:
      Sizes<m, n, LT{}>
    case EQ{}:
      Sizes<m, n, EQ{}>

def sized.below(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +y: Bk.Term, +qa: Bk.Quan, +x: Bk.Term, -xs: List<&2, Ev.Arg>, -j: Nat, +o: Cmp, hq: {Ev.Quan.live(q) == True{} : Bool}, ha: {Ev.Quan.live(qa) == True{} : Bool}, et: {Z.Args.term(xs, j) == Some{x} : Maybe<&2, Bk.Term>}, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, vx: {Ev.Eval.vals(ds, x, False{}) == True{} : Bool}, b: B.Below<ds, xs, j, Nil{}, y, B.Cmp.gap(o)>) -> Sizes<Z.Arg.size(ds, q, y), Z.Arg.size(ds, qa, x), o>:
  match b:
    case B.Below{+p, at, vy, cy, le}:
      Sizes{Z.Term.size(y), Z.Term.size(x), size.value(ds, q, y, hq, vy, cy), size.value(ds, qa, x, ha, vx, cx),
        (%Equal.sym(Bk.Term, x, p, B.some.inj(x, p, (%et : {_ == Some{p} : Maybe<&2, Bk.Term>}; at))) : {Nat.is_le(Nat.add(B.Cmp.gap(o), Z.Term.size(y)), Z.Term.size(_)) == True{} : Bool}; le)}

def sized.shown(w: Lv.Walked, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +y: Bk.Term, +qa: Bk.Quan, +x: Bk.Term, -xs: List<&2, Ev.Arg>, -j: Nat, hq: {Ev.Quan.live(q) == True{} : Bool}, ha: {Ev.Quan.live(qa) == True{} : Bool}, et: {Z.Args.term(xs, j) == Some{x} : Maybe<&2, Bk.Term>}, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, vx: {Ev.Eval.vals(ds, x, False{}) == True{} : Bool}, b: P.Shown(Lv.Walk.cmp{}, w, ds, xs, j, Nil{}, y)) -> Sized(Lv.Walked.cmp(w), Z.Arg.size(ds, q, y), Z.Arg.size(ds, qa, x)):
  match w:
    case Lv.Walked.cmp{LT{}}:
      sized.below(ds, q, y, qa, x, xs, j, LT{}, hq, ha, et, cx, vx, b)
    case Lv.Walked.cmp{EQ{}}:
      sized.below(ds, q, y, qa, x, xs, j, EQ{}, hq, ha, et, cx, vx, b)
    case Lv.Walked.cmp{GT{}}:
      Unit{}
    case Lv.Walked.bad{_}:
      Unit{}
    case Lv.Walked.bool{_}:
      Unit{}

# an argument against the column of the liveness l
def sized.arg(l: Bool, m: Bool, +w: Lv.Walked, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +y: Bk.Term, +qa: Bk.Quan, +x: Bk.Term, -xs: List<&2, Ev.Arg>, -j: Nat, +hq: {Ev.Quan.live(q) == m : Bool}, +ha: {Ev.Quan.live(qa) == l : Bool}, et: {Z.Args.term(xs, j) == Some{x} : Maybe<&2, Bk.Term>}, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, vx: {A.Quan.when(qa, Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, b: @z: {Ev.Quan.live(q) == True{} : Bool} -> @z2: {Ev.Quan.live(qa) == True{} : Bool} -> P.Shown(Lv.Walk.cmp{}, w, ds, xs, j, Nil{}, y)) -> Sized(Lv.Arg.cmp.of(Some{l}, m, u => Lv.Walked.cmp(w)), Z.Arg.size(ds, q, y), Z.Arg.size(ds, qa, x)):
  match l m:
    case True{} True{}:
      sized.shown(w, ds, q, y, qa, x, xs, j, hq, ha, et, cx, P.when.on(qa, Ev.Eval.vals(ds, x, False{}), ha, vx), b(hq, ha))
    case False{} False{}:
      Sizes{0n, 0n, size.dead(ds, q, y, hq), size.dead(ds, qa, x, ha), {==}}
    case True{} False{}:
      Unit{}
    case False{} True{}:
      Unit{}

# Labels
# ------

def is.lt(o: Cmp, h: {Cmp.is_lt(o) == True{} : Bool}) -> {o == LT{} : Cmp}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      K.ff({EQ{} == LT{} : Cmp}, h)
    case GT{}:
      K.ff({GT{} == LT{} : Cmp}, h)

def then.le(o: Cmp, -r: Cmp, h: {Cmp.is_le(o) == True{} : Bool}, u: {r == LT{} : Cmp}) -> {Z.Label.then(o, r) == LT{} : Cmp}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      u
    case GT{}:
      K.ff({GT{} == LT{} : Cmp}, h)

def pad.less(-m1: Maybe<&2, Nat>, -m2: Maybe<&2, Nat>, -n: Nat, -r1: List<&2, Maybe<&2, Nat>>, -r2: List<&2, Maybe<&2, Nat>>, s: Sizes<m1, m2, LT{}>) -> {Z.Label.cmp(Z.Sizes.pad(1n+n, Con{m1, r1}), Z.Sizes.pad(1n+n, Con{m2, r2})) == LT{} : Cmp}:
  match s:
    case Sizes{+a, +b, em, en, le}:
      %Equal.sym(Maybe<&2, Nat>, m1, Some{a}, em) : {Z.Label.cmp(Z.Sizes.pad(1n+n, Con{_, r1}), Z.Sizes.pad(1n+n, Con{m2, r2})) == LT{} : Cmp}
      %Equal.sym(Maybe<&2, Nat>, m2, Some{b}, en) : {Z.Label.cmp(Z.Sizes.pad(1n+n, Con{Some{a}, r1}), Z.Sizes.pad(1n+n, Con{_, r2})) == LT{} : Cmp}
      %Equal.sym(Cmp, Nat.cmp(a, b), LT{}, is.lt(Nat.cmp(a, b), K.le.lt(a, b, le))) : {Z.Label.then(_, Z.Label.cmp(Z.Sizes.pad(n, r1), Z.Sizes.pad(n, r2))) == LT{} : Cmp}
      {==}

def pad.same(-m1: Maybe<&2, Nat>, -m2: Maybe<&2, Nat>, -n: Nat, -r1: List<&2, Maybe<&2, Nat>>, -r2: List<&2, Maybe<&2, Nat>>, s: Sizes<m1, m2, EQ{}>, r: {Z.Label.cmp(Z.Sizes.pad(n, r1), Z.Sizes.pad(n, r2)) == LT{} : Cmp}) -> {Z.Label.cmp(Z.Sizes.pad(1n+n, Con{m1, r1}), Z.Sizes.pad(1n+n, Con{m2, r2})) == LT{} : Cmp}:
  match s:
    case Sizes{+a, +b, em, en, le}:
      %Equal.sym(Maybe<&2, Nat>, m1, Some{a}, em) : {Z.Label.cmp(Z.Sizes.pad(1n+n, Con{_, r1}), Z.Sizes.pad(1n+n, Con{m2, r2})) == LT{} : Cmp}
      %Equal.sym(Maybe<&2, Nat>, m2, Some{b}, en) : {Z.Label.cmp(Z.Sizes.pad(1n+n, Con{Some{a}, r1}), Z.Sizes.pad(1n+n, Con{_, r2})) == LT{} : Cmp}
      then.le(Nat.cmp(a, b), Z.Label.cmp(Z.Sizes.pad(n, r1), Z.Sizes.pad(n, r2)), le, r)

def pad.step(c: Cmp, -m1: Maybe<&2, Nat>, -m2: Maybe<&2, Nat>, -n: Nat, -r1: List<&2, Maybe<&2, Nat>>, -r2: List<&2, Maybe<&2, Nat>>, -k: Cmp, s: Sized(c, m1, m2), h: {Lv.Arg.descend.pick(c, u => k) == LT{} : Cmp}, r: @z: {k == LT{} : Cmp} -> {Z.Label.cmp(Z.Sizes.pad(n, r1), Z.Sizes.pad(n, r2)) == LT{} : Cmp}) -> {Z.Label.cmp(Z.Sizes.pad(1n+n, Con{m1, r1}), Z.Sizes.pad(1n+n, Con{m2, r2})) == LT{} : Cmp}:
  match c:
    case LT{}:
      pad.less(m1, m2, n, r1, r2, s)
    case EQ{}:
      pad.same(m1, m2, n, r1, r2, s, r(h))
    case GT{}:
      cmp.absurd({Z.Label.cmp(Z.Sizes.pad(1n+n, Con{m1, r1}), Z.Sizes.pad(1n+n, Con{m2, r2})) == LT{} : Cmp}, GT{}, {==}, h)

# Descent
# -------

def room(n: Nat, +j: Nat, +m: Nat, h: {Nat.is_le(m, Nat.add(j, n)) == True{} : Bool}, g: {Nat.is_lt(j, m) == True{} : Bool}) -> {n == 1n+K.pred(n) : Nat}:
  match n:
    case 1n+_:
      {==}
    case 0n:
      K.ff({0n == 1n : Nat}, (%Equal.sym(Bool, False{}, Nat.is_lt(j, j), S.not_lt_self(j)) : {_ == True{} : Bool}; K.lt.le.lt(j, m, j, g, (%K.add.zero(j) : {Nat.is_le(m, _) == True{} : Bool}; h))))

def descends.col(+l: Bool, +ds: List<&2, Bk.Def>, +bs: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +j: Nat, r: Column<ds, cols, xs, j, l>, +s: Z.Seen(ts, e, G, xs), +t: Z.Hits(hits, xs), +c: Z.Columns(cols, xs, ds), +es: List<&2, Maybe<&2, Nat>>, +n: Nat, +q: Bk.Quan, +y: Bk.Term, +ys: List<&2, Ev.Arg>, a: {A.Quan.when(q, A.Term.alive(y, bs, Sb.Flags.under(d, G))) == True{} : Bool}, +le: {Nat.is_le(List.length(&2, Bool, cols), Nat.add(j, n)) == True{} : Bool}, h: {Lv.Arg.descend.pick(Lv.Arg.cmp.of(Some{l}, Ev.Quan.live(q), u => Lv.Walked.cmp(Lv.Pat.walk(Lv.Guard.pat(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j), 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Nil{}, y))), u => Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, 1n+j)) == LT{} : Cmp}, rec: @m: Nat -> @l: {Nat.is_le(List.length(&2, Bool, cols), Nat.add(1n+j, m)) == True{} : Bool} -> @z: {Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, 1n+j) == LT{} : Cmp} -> {Z.Label.cmp(Z.Sizes.pad(m, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Sizes.pad(m, Z.Args.sizes(ds, Args.drop(xs, 1n+j)))) == LT{} : Cmp}) -> {Z.Label.cmp(Z.Sizes.pad(n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(Con{Ev.Arg{q, y}, ys}, e, d)), es)), Z.Sizes.pad(n, Z.Args.sizes(ds, Args.drop(xs, j)))) == LT{} : Cmp}:
  match r:
    case Column{+qa, +x, ed, +et, +el, +cx, +vx, lt}:
      %Equal.sym(List<&2, Ev.Arg>, Args.drop(xs, j), Con{Ev.Arg{qa, x}, Args.drop(xs, 1n+j)}, ed) : {Z.Label.cmp(Z.Sizes.pad(n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(Con{Ev.Arg{q, y}, ys}, e, d)), es)), Z.Sizes.pad(n, Z.Args.sizes(ds, _))) == LT{} : Cmp}
      +en = {room(n, j, List.length(&2, Bool, cols), le, lt) : {n == 1n+K.pred(n) : Nat}}
      %Equal.sym(Nat, n, 1n+K.pred(n), en) : {Z.Label.cmp(Z.Sizes.pad(_, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(Con{Ev.Arg{q, y}, ys}, e, d)), es)), Z.Sizes.pad(_, Z.Args.sizes(ds, Con{Ev.Arg{qa, x}, Args.drop(xs, 1n+j)}))) == LT{} : Cmp}
      pad.step(Lv.Arg.cmp.of(Some{l}, Ev.Quan.live(q), u => Lv.Walked.cmp(Lv.Pat.walk(Lv.Guard.pat(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j), 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Nil{}, y))), Z.Arg.size(ds, q, Ev.Term.subst(y, e, d)), Z.Arg.size(ds, qa, x), K.pred(n), List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es), Z.Args.sizes(ds, Args.drop(xs, 1n+j)), Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, 1n+j),
        sized.arg(l, Ev.Quan.live(q), Lv.Pat.walk(Lv.Guard.pat(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j), 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Nil{}, y), ds, q, Ev.Term.subst(y, e, d), qa, x, xs, j, {==}, el, et, cx, vx,
          z => z2 => P.pat_below(Lv.Guard.pat(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j), 1n, Lv.Walk.cmp{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Nil{}, y, s, t, (%Equal.sym(Maybe<&2, Bk.Term>, Z.Args.term(xs, j), Some{x}, et) : {B.Maybe.vals(_, ds) == True{} : Bool}; P.when.on(qa, Ev.Eval.vals(ds, x, False{}), z2, vx)), P.when.on(q, A.Term.alive(y, bs, Sb.Flags.under(d, G)), z, a))),
        h, z => rec(K.pred(n), (%K.add.succ(j, K.pred(n)) : {Nat.is_le(List.length(&2, Bool, cols), _) == True{} : Bool}; %en : {Nat.is_le(List.length(&2, Bool, cols), Nat.add(j, _)) == True{} : Bool}; le), z))

def descends.at(m: Maybe<&2, Bool>, +ds: List<&2, Bk.Def>, +bs: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +s: Z.Seen(ts, e, G, xs), +t: Z.Hits(hits, xs), +c: Z.Columns(cols, xs, ds), +es: List<&2, Maybe<&2, Nat>>, +j: Nat, +n: Nat, +q: Bk.Quan, +y: Bk.Term, +ys: List<&2, Ev.Arg>, em: {Lv.Cols.at(cols, j) == m : Maybe<&2, Bool>}, a: {A.Quan.when(q, A.Term.alive(y, bs, Sb.Flags.under(d, G))) == True{} : Bool}, +le: {Nat.is_le(List.length(&2, Bool, cols), Nat.add(j, n)) == True{} : Bool}, h: {Lv.Arg.descend.pick(Lv.Arg.cmp.of(m, Ev.Quan.live(q), u => Lv.Walked.cmp(Lv.Pat.walk(Lv.Guard.pat(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j), 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Nil{}, y))), u => Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, 1n+j)) == LT{} : Cmp}, rec: @m: Nat -> @l: {Nat.is_le(List.length(&2, Bool, cols), Nat.add(1n+j, m)) == True{} : Bool} -> @z: {Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, 1n+j) == LT{} : Cmp} -> {Z.Label.cmp(Z.Sizes.pad(m, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Sizes.pad(m, Z.Args.sizes(ds, Args.drop(xs, 1n+j)))) == LT{} : Cmp}) -> {Z.Label.cmp(Z.Sizes.pad(n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(Con{Ev.Arg{q, y}, ys}, e, d)), es)), Z.Sizes.pad(n, Z.Args.sizes(ds, Args.drop(xs, j)))) == LT{} : Cmp}:
  match m:
    case None{}:
      cmp.absurd({Z.Label.cmp(Z.Sizes.pad(n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(Con{Ev.Arg{q, y}, ys}, e, d)), es)), Z.Sizes.pad(n, Z.Args.sizes(ds, Args.drop(xs, j)))) == LT{} : Cmp}, GT{}, {==}, h)
    case Some{+l}:
      descends.col(l, ds, bs, self, cols, hits, ts, e, G, d, xs, j, column(cols, xs, j, ds, l, em, c), s, t, c, es, n, q, y, ys, a, le, h, rec)

# from the column j on: column by column, the sizes of the call are no bigger until one is
# smaller
def descends(ys: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +bs: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +s: Z.Seen(ts, e, G, xs), +t: Z.Hits(hits, xs), +c: Z.Columns(cols, xs, ds), +es: List<&2, Maybe<&2, Nat>>, +j: Nat, +n: Nat, +a: {Z.Args.alive(ys, bs, Sb.Flags.under(d, G)) == True{} : Bool}, +le: {Nat.is_le(List.length(&2, Bool, cols), Nat.add(j, n)) == True{} : Bool}, h: {Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j) == LT{} : Cmp}) -> {Z.Label.cmp(Z.Sizes.pad(n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Sizes.pad(n, Z.Args.sizes(ds, Args.drop(xs, j)))) == LT{} : Cmp}:
  match ys:
    case Nil{}:
      cmp.absurd({Z.Label.cmp(Z.Sizes.pad(n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(Nil{}, e, d)), es)), Z.Sizes.pad(n, Z.Args.sizes(ds, Args.drop(xs, j)))) == LT{} : Cmp}, EQ{}, {==}, h)
    case Con{Ev.Arg{+q, +y}, +ys}:
      +aq = A.Quan.when(q, A.Term.alive(y, bs, Sb.Flags.under(d, G)))
      +ar = Z.Args.alive(ys, bs, Sb.Flags.under(d, G))
      descends.at(Lv.Cols.at(cols, j), ds, bs, self, cols, hits, ts, e, G, d, xs, s, t, c, es, j, n, q, y, ys, {==}, K.and.l(aq, ar, a), le, h,
        m => l => z => descends(ys, ds, bs, self, cols, hits, ts, e, G, d, xs, s, t, c, es, 1n+j, m, K.and.r(aq, ar, a), l, z))

# Calls
# -----

def own(b: Bool, +o: Cmp, h: {Lv.Term.called.own(b, u => o) == True{} : Bool}) -> {o == LT{} : Cmp} & {b == True{} : Bool}:
  match b:
    case True{}:
      (is.lt(o, h), {==})
    case False{}:
      K.ff({o == LT{} : Cmp} & {False{} == True{} : Bool}, h)

def called.self(+i: Nat, +ds: List<&2, Bk.Def>, +bs: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +s: Z.Seen(ts, e, G, xs), +t: Z.Hits(hits, xs), +c: Z.Columns(cols, xs, ds), +ys: List<&2, Ev.Arg>, +es: List<&2, Maybe<&2, Nat>>, a: {Z.Args.alive(ys, bs, Sb.Flags.under(d, G)) == True{} : Bool}, le: {Nat.is_le(List.length(&2, Bool, cols), 8n) == True{} : Bool}, p: {Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, 0n) == LT{} : Cmp} & {Nat.is_eq(i, self) == True{} : Bool}) -> {Z.Label.cmp(Z.Label.of(i, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Label.of(self, Z.Args.sizes(ds, xs))) == LT{} : Cmp}:
  (hd, hi) = p
  %Equal.sym(Nat, i, self, K.eq.nat(i, self, hi)) : {Z.Label.cmp(Z.Label.of(_, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Label.of(self, Z.Args.sizes(ds, xs))) == LT{} : Cmp}
  %Equal.sym(Cmp, Nat.cmp(self, self), EQ{}, K.cmp.refl(self)) : {Z.Label.then(_, Z.Label.cmp(Z.Sizes.pad(8n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Sizes.pad(8n, Z.Args.sizes(ds, xs)))) == LT{} : Cmp}
  %drop.zero(xs) : {Z.Label.cmp(Z.Sizes.pad(8n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Sizes.pad(8n, Z.Args.sizes(ds, _))) == LT{} : Cmp}
  descends(ys, ds, bs, self, cols, hits, ts, e, G, d, xs, s, t, c, es, 0n, 8n, a, le, hd)

def called.if(b: Bool, +i: Nat, +ds: List<&2, Bk.Def>, +bs: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +s: Z.Seen(ts, e, G, xs), +t: Z.Hits(hits, xs), +c: Z.Columns(cols, xs, ds), +ys: List<&2, Ev.Arg>, +es: List<&2, Maybe<&2, Nat>>, a: {Z.Args.alive(ys, bs, Sb.Flags.under(d, G)) == True{} : Bool}, le: {Nat.is_le(List.length(&2, Bool, cols), 8n) == True{} : Bool}, eb: {Nat.is_lt(i, self) == b : Bool}, h: {Lv.Bool.or_else(b, u => Lv.Term.called.own(Nat.is_eq(i, self), v => Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, 0n))) == True{} : Bool}) -> {Z.Label.cmp(Z.Label.of(i, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Label.of(self, Z.Args.sizes(ds, xs))) == LT{} : Cmp}:
  match b:
    case True{}:
      %Equal.sym(Cmp, Nat.cmp(i, self), LT{}, is.lt(Nat.cmp(i, self), eb)) : {Z.Label.then(_, Z.Label.cmp(Z.Sizes.pad(8n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Sizes.pad(8n, Z.Args.sizes(ds, xs)))) == LT{} : Cmp}
      {==}
    case False{}:
      called.self(i, ds, bs, self, cols, hits, ts, e, G, d, xs, s, t, c, ys, es, a, le, own(Nat.is_eq(i, self), Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, 0n), h))

# a call of the def at the index i that the live check allows in the body of the def at the index
# self, on the arguments ys with the environment put in, and more arguments of the sizes es: its
# label is below the label of the call of that def on xs
def called.below(+i: Nat, +ds: List<&2, Bk.Def>, +bs: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +s: Z.Seen(ts, e, G, xs), +t: Z.Hits(hits, xs), +c: Z.Columns(cols, xs, ds), +ys: List<&2, Ev.Arg>, +es: List<&2, Maybe<&2, Nat>>, a: {Z.Args.alive(ys, bs, Sb.Flags.under(d, G)) == True{} : Bool}, le: {Nat.is_le(List.length(&2, Bool, cols), 8n) == True{} : Bool}, h: {Lv.Term.called.at(Some{i}, self, u => Lv.Arg.descend(ys, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, 0n)) == True{} : Bool}) -> {Z.Label.cmp(Z.Label.of(i, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Label.of(self, Z.Args.sizes(ds, xs))) == LT{} : Cmp}:
  called.if(Nat.is_lt(i, self), i, ds, bs, self, cols, hits, ts, e, G, d, xs, s, t, c, ys, es, a, le, {==}, h)
