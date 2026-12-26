import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../ends.bend as En
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_live_steps.bend as St
import ./run_live.bend as Rl
import ./run_ends_size.bend as Z
import ./run_ends_call.bend as Ca
import ./run_ends_order.bend as O
import ./run_ends_labels.bend as L
import ./run_ends_leaf.bend as Le

# The labels of a walk
# ====================
#
# Lean: tp. A walk of a call's case tree ends at a leaf whose labels are below that of the call.

def Args.closed(xs: List<&2, Ev.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Ev.Arg{_, x}, rest}:
      Bool.and(Th.Term.is_closed(x, 0n), Args.closed(rest))

def Args.vals(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Ev.Arg{q, x}, rest}:
      Bool.and(A.Quan.when(q, Ev.Eval.vals(ds, x, False{})), Args.vals(rest, ds))

# the arguments xs that wait: the first are the pieces ps, and the rest are, with zs, the arguments
# of the call from its column n on
def Pend(ps: List<&2, Maybe<&2, Lv.Piece>>, xs: List<&2, Ev.Arg>, +n: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>) -> Data:
  match ps xs:
    case Nil{} +ys:
      K.P2({List.append(&2, Ev.Arg, ys, zs) == Ca.Args.drop(X, n) : List<&2, Ev.Arg>}, {Args.vals(ys, ds) == True{} : Bool})
    case Con{_, _} Nil{}:
      Empty
    case Con{p, ps} Con{Ev.Arg{+q, +x}, rest}:
      K.P2(Z.Seen.one(p, x, Ev.Quan.live(q), X), Pend(ps, rest, n, X, zs, ds))

# what holds at the case tree t, with e bound, on the arguments xs. The call has the arguments X,
# of which the walk may read all but zs, and B is a bound on the labels to come
type Inv<-ds: List<&2, Bk.Def>, -self: Nat, -X: List<&2, Ev.Arg>, -zs: List<&2, Ev.Arg>, -B: List<&2, List<&2, Nat>>, -t: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, Ev.Arg>> is Data:
  Inv{
    G: List<&2, Bool>,
    cols: List<&2, Bool>,
    ts: List<&2, Maybe<&2, Lv.Piece>>,
    hits: List<&2, Lv.Hit>,
    ps: List<&2, Maybe<&2, Lv.Piece>>,
    ce: {Sb.Env.closed(e) == True{} : Bool},
    ct: {Th.Term.is_closed(t, List.length(&2, Bk.Term, e)) == True{} : Bool},
    at: {A.Term.alive(t, ds, G) == True{} : Bool},
    cx: {Args.closed(xs) == True{} : Bool},
    sh: {En.Term.is_short(t, 8n, Lv.Guard{ds, self, cols, ts, hits}, ps) == True{} : Bool},
    sn: Z.Seen(ts, e, G, X),
    hi: Z.Hits(hits, X),
    co: Z.Columns(cols, X, ds),
    pe: Pend(ps, xs, List.length(&2, Bool, cols), X, zs, ds),
    bu: O.Le(List.append(&2, List<&2, Nat>, L.Term.bud(t, ds, e, 0n), L.Args.labels(xs, ds)), B)
  }

# The next argument
# -----------------

type Took<-ds: List<&2, Bk.Def>, -self: Nat, -cols: List<&2, Bool>, -ts: List<&2, Maybe<&2, Lv.Piece>>, -hits: List<&2, Lv.Hit>, -ps: List<&2, Maybe<&2, Lv.Piece>>, -q: Bk.Quan, -x: Bk.Term, -rest: List<&2, Ev.Arg>, -X: List<&2, Ev.Arg>, -zs: List<&2, Ev.Arg>, -l: Bool> is Data:
  Took{
    p: Maybe<&2, Lv.Piece>,
    cols2: List<&2, Bool>,
    ps2: List<&2, Maybe<&2, Lv.Piece>>,
    en: {Lv.Guard.next(Lv.Guard{ds, self, cols, ts, hits}, ps, l) == Lv.Next{p, Lv.Guard{ds, self, cols2, ts, hits}, ps2} : Lv.Next},
    co2: Z.Columns(cols2, X, ds),
    on: Z.Seen.one(p, x, l, X),
    pe2: Pend(ps2, rest, List.length(&2, Bool, cols2), X, zs, ds)
  }
def IsNil(xs: List<&2, Ev.Arg>) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

def drop.none(-T: Data, -q: Bk.Quan, -x: Bk.Term, -rz: List<&2, Ev.Arg>, h: {Con{Ev.Arg{q, x}, rz} == Nil{} : List<&2, Ev.Arg>}) -> T:
  Empty.absurd(T, (%h : IsNil(_); Unit{}))

def column.cons(-b: Bool, -cols: List<&2, Bool>, -q1: Bk.Quan, -x1: Bk.Term, -xs: List<&2, Ev.Arg>, -q: Bk.Quan, -x: Bk.Term, -rz: List<&2, Ev.Arg>, -ds: List<&2, Bk.Def>, c0: {Ev.Quan.live(q1) == b : Bool}, c1: {Th.Term.is_closed(x1, 0n) == True{} : Bool}, c2: {A.Quan.when(q1, Ev.Eval.vals(ds, x1, False{})) == True{} : Bool}, r: K.P2(Z.Columns(Lv.Cols.add(cols, Ev.Quan.live(q)), xs, ds), K.P2({rz == Ca.Args.drop(xs, List.length(&2, Bool, Lv.Cols.add(cols, Ev.Quan.live(q)))) : List<&2, Ev.Arg>}, {Z.Args.term(xs, List.length(&2, Bool, cols)) == Some{x} : Maybe<&2, Bk.Term>}))) -> K.P2(Z.Columns(Lv.Cols.add(Con{b, cols}, Ev.Quan.live(q)), Con{Ev.Arg{q1, x1}, xs}, ds), K.P2({rz == Ca.Args.drop(Con{Ev.Arg{q1, x1}, xs}, List.length(&2, Bool, Lv.Cols.add(Con{b, cols}, Ev.Quan.live(q)))) : List<&2, Ev.Arg>}, {Z.Args.term(Con{Ev.Arg{q1, x1}, xs}, List.length(&2, Bool, Con{b, cols})) == Some{x} : Maybe<&2, Bk.Term>})):
  (co, more) = r
  ((c0, (c1, (c2, co))), more)

# a column more: the argument (q, x) is the next one of the call
def column.add(cols: List<&2, Bool>, X: List<&2, Ev.Arg>, +q: Bk.Quan, +x: Bk.Term, +rz: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, c: Z.Columns(cols, X, ds), e: {Con{Ev.Arg{q, x}, rz} == Ca.Args.drop(X, List.length(&2, Bool, cols)) : List<&2, Ev.Arg>}, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, vx: {A.Quan.when(q, Ev.Eval.vals(ds, x, False{})) == True{} : Bool}) -> K.P2(Z.Columns(Lv.Cols.add(cols, Ev.Quan.live(q)), X, ds), K.P2({rz == Ca.Args.drop(X, List.length(&2, Bool, Lv.Cols.add(cols, Ev.Quan.live(q)))) : List<&2, Ev.Arg>}, {Z.Args.term(X, List.length(&2, Bool, cols)) == Some{x} : Maybe<&2, Bk.Term>})):
  match cols X:
    case Nil{} Nil{}:
      drop.none(K.P2(Z.Columns(Lv.Cols.add(Nil{}, Ev.Quan.live(q)), Nil{}, ds), K.P2({rz == Ca.Args.drop(Nil{}, List.length(&2, Bool, Lv.Cols.add(Nil{}, Ev.Quan.live(q)))) : List<&2, Ev.Arg>}, {Z.Args.term(Nil{}, List.length(&2, Bool, Nil{})) == Some{x} : Maybe<&2, Bk.Term>})), q, x, rz, e)
    case Nil{} Con{+a, +xs}:
      %e : K.P2(Z.Columns(Lv.Cols.add(Nil{}, Ev.Quan.live(q)), _, ds), K.P2({rz == Ca.Args.drop(_, List.length(&2, Bool, Lv.Cols.add(Nil{}, Ev.Quan.live(q)))) : List<&2, Ev.Arg>}, {Z.Args.term(_, List.length(&2, Bool, Nil{})) == Some{x} : Maybe<&2, Bk.Term>}))
      (({==}, (cx, (vx, Unit{}))), (Equal.sym(List<&2, Ev.Arg>, Ca.Args.drop(rz, 0n), rz, Ca.drop.zero(rz)), {==}))
    case Con{+b, +cols} Nil{}:
      Empty.absurd(K.P2(Z.Columns(Lv.Cols.add(Con{b, cols}, Ev.Quan.live(q)), Nil{}, ds), K.P2({rz == Ca.Args.drop(Nil{}, List.length(&2, Bool, Lv.Cols.add(Con{b, cols}, Ev.Quan.live(q)))) : List<&2, Ev.Arg>}, {Z.Args.term(Nil{}, List.length(&2, Bool, Con{b, cols})) == Some{x} : Maybe<&2, Bk.Term>})), c)
    case Con{+b, +cols} Con{Ev.Arg{+q1, +x1}, +xs}:
      (c0, Tuple{c1, Tuple{c2, more}}) = c
      column.cons(b, cols, q1, x1, xs, q, x, rz, ds, c0, c1, c2, column.add(cols, xs, q, x, rz, ds, more, e, cx, vx))

def one.col(b: Bool, -x: Bk.Term, -X: List<&2, Ev.Arg>, -n: Nat, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, e: {Z.Args.term(X, n) == Some{x} : Maybe<&2, Bk.Term>}) -> Z.Seen.one(Some{Lv.Piece{n, Nil{}}}, x, b, X):
  match b:
    case True{}:
      (cx, e)
    case False{}:
      (cx, Unit{})

def take.col(+ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +q: Bk.Quan, +x: Bk.Term, -rest: List<&2, Ev.Arg>, -X: List<&2, Ev.Arg>, -zs: List<&2, Ev.Arg>, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, vr: {Args.vals(rest, ds) == True{} : Bool}, r: K.P2(Z.Columns(Lv.Cols.add(cols, Ev.Quan.live(q)), X, ds), K.P2({List.append(&2, Ev.Arg, rest, zs) == Ca.Args.drop(X, List.length(&2, Bool, Lv.Cols.add(cols, Ev.Quan.live(q)))) : List<&2, Ev.Arg>}, {Z.Args.term(X, List.length(&2, Bool, cols)) == Some{x} : Maybe<&2, Bk.Term>}))) -> Took<ds, self, cols, ts, hits, Nil{}, q, x, rest, X, zs, Ev.Quan.live(q)>:
  (co, Tuple{ed, et}) = r
  Took{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Lv.Cols.add(cols, Ev.Quan.live(q)), Nil{}, {==}, co, one.col(Ev.Quan.live(q), x, X, List.length(&2, Bool, cols), cx, et), (ed, vr)}

def take.more(+ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +q: Bk.Quan, +x: Bk.Term, +rest: List<&2, Ev.Arg>, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, co: Z.Columns(cols, X, ds), e: {Con{Ev.Arg{q, x}, List.append(&2, Ev.Arg, rest, zs)} == Ca.Args.drop(X, List.length(&2, Bool, cols)) : List<&2, Ev.Arg>}, +vs: {Bool.and(A.Quan.when(q, Ev.Eval.vals(ds, x, False{})), Args.vals(rest, ds)) == True{} : Bool}) -> Took<ds, self, cols, ts, hits, Nil{}, q, x, rest, X, zs, Ev.Quan.live(q)>:
  take.col(ds, self, cols, ts, hits, q, x, rest, X, zs, cx, K.and.r(A.Quan.when(q, Ev.Eval.vals(ds, x, False{})), Args.vals(rest, ds), vs), column.add(cols, X, q, x, List.append(&2, Ev.Arg, rest, zs), ds, co, e, cx, K.and.l(A.Quan.when(q, Ev.Eval.vals(ds, x, False{})), Args.vals(rest, ds), vs)))

def take.next(ps: List<&2, Maybe<&2, Lv.Piece>>, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +q: Bk.Quan, +x: Bk.Term, +rest: List<&2, Ev.Arg>, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, co: Z.Columns(cols, X, ds), pe: Pend(ps, Con{Ev.Arg{q, x}, rest}, List.length(&2, Bool, cols), X, zs, ds)) -> Took<ds, self, cols, ts, hits, ps, q, x, rest, X, zs, Ev.Quan.live(q)>:
  match ps:
    case Nil{}:
      (e, vs) = pe
      take.more(ds, self, cols, ts, hits, q, x, rest, X, zs, cx, co, e, vs)
    case Con{+p, +ps}:
      (on, more) = pe
      Took{p, cols, ps, {==}, co, on, more}

# A binder
# --------

# a binder p that takes x allows two uses only of what has no labels
def bind.affine(p: Bk.Quan, n: Nat, +x: Bk.Term, +ds: List<&2, Bk.Def>, h: {Lv.Quan.allows(p, n) == True{} : Bool}, f: {Ev.Quan.fits(p, x) == True{} : Bool}) -> L.Affine(n, L.Term.labels(x, ds, Nil{})):
  match p n:
    case _ 0n:
      Unit{}
    case _ 1n+0n:
      Unit{}
    case Bk.Quan.Q0{} 1n+(1n+_):
      K.ff({L.Term.labels(x, ds, Nil{}) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Quan.Q1{} 1n+(1n+_):
      K.ff({L.Term.labels(x, ds, Nil{}) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Quan.Q2{} 1n+(1n+_):
      L.data.none(x, ds, Nil{}, f)

def once.part(p: Bk.Quan, q: Bk.Quan, n: Nat, +m: List<&2, List<&2, Nat>>, h: {Lv.Quan.allows(p, n) == True{} : Bool}, l: {Ev.Quan.lives_as(p, q) == True{} : Bool}) -> O.Le(L.Uses.once(n, m), L.Quan.part(q, m)):
  match p q n:
    case _ +q 0n:
      O.le.nil(L.Quan.part(q, m))
    case Bk.Quan.Q0{} Bk.Quan.Q0{} 1n+_:
      K.ff(O.Le(m, L.Quan.part(Bk.Quan.Q0{}, m)), h)
    case Bk.Quan.Q0{} Bk.Quan.Q1{} 1n+_:
      K.ff(O.Le(m, L.Quan.part(Bk.Quan.Q1{}, m)), h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{} 1n+_:
      K.ff(O.Le(m, L.Quan.part(Bk.Quan.Q2{}, m)), h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{} 1n+_:
      K.ff(O.Le(m, Nil{}), l)
    case Bk.Quan.Q1{} Bk.Quan.Q1{} 1n+_:
      O.le.refl(m)
    case Bk.Quan.Q1{} Bk.Quan.Q2{} 1n+_:
      O.le.refl(m)
    case Bk.Quan.Q2{} Bk.Quan.Q0{} 1n+_:
      K.ff(O.Le(m, Nil{}), l)
    case Bk.Quan.Q2{} Bk.Quan.Q1{} 1n+_:
      O.le.refl(m)
    case Bk.Quan.Q2{} Bk.Quan.Q2{} 1n+_:
      O.le.refl(m)

# x comes in for the variable of the binder p: its labels come at most once
def bind.le(+p: Bk.Quan, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +h: {Lv.Quan.allows(p, Lv.Term.uses(f, 0n)) == True{} : Bool}, +hb: {Bool.and(Ev.Quan.lives_as(p, q), Ev.Quan.fits(p, x)) == True{} : Bool}) -> O.Le(L.Term.bud(f, ds, Con{x, e}, 0n), List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, e, 1n), L.Quan.part(q, L.Term.labels(x, ds, Nil{})))):
  O.le.trans(L.Term.bud(f, ds, Con{x, e}, 0n), List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, e, 1n), L.Uses.once(Lv.Term.uses(f, 0n), L.Term.labels(x, ds, Nil{}))), List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, e, 1n), L.Quan.part(q, L.Term.labels(x, ds, Nil{}))), L.bud.once(f, ds, e, x, 0n, bind.affine(p, Lv.Term.uses(f, 0n), x, ds, h, K.and.r(Ev.Quan.lives_as(p, q), Ev.Quan.fits(p, x), hb))),
    O.le.left(L.Term.bud(f, ds, e, 1n), L.Uses.once(Lv.Term.uses(f, 0n), L.Term.labels(x, ds, Nil{})), L.Quan.part(q, L.Term.labels(x, ds, Nil{})), once.part(p, q, Lv.Term.uses(f, 0n), L.Term.labels(x, ds, Nil{}), h, K.and.l(Ev.Quan.lives_as(p, q), Ev.Quan.fits(p, x), hb))))

def inv.lam.of(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +e: List<&2, Bk.Term>, +r: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +rest: List<&2, Ev.Arg>, +G: List<&2, Bool>, +cols: List<&2, Bool>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>, tk: Took<ds, self, cols, ts, hits, ps, q, x, rest, X, zs, Ev.Quan.live(r)>, +hb: {Ev.Quan.binds(r, q, x) == True{} : Bool}, +ce: {Sb.Env.closed(e) == True{} : Bool}, +ct: {Th.Term.is_closed(Bk.Term.Lam{r, f}, List.length(&2, Bk.Term, e)) == True{} : Bool}, +at: {A.Term.alive(Bk.Term.Lam{r, f}, ds, G) == True{} : Bool}, +cx: {Args.closed(Con{Ev.Arg{q, x}, rest}) == True{} : Bool}, +sh: {En.Term.is_short(Bk.Term.Lam{r, f}, 8n, Lv.Guard{ds, self, cols, ts, hits}, ps) == True{} : Bool}, +sn: Z.Seen(ts, e, G, X), +hi: Z.Hits(hits, X), +bu: O.Le(List.append(&2, List<&2, Nat>, L.Term.bud(Bk.Term.Lam{r, f}, ds, e, 0n), L.Args.labels(Con{Ev.Arg{q, x}, rest}, ds)), B)) -> Inv<ds, self, X, zs, B, f, Con{x, e}, rest>:
  match tk:
    case Took{+p, +cols2, +ps2, +en, co2, +on, pe2}:
      Inv{Con{Ev.Quan.live(r), G}, cols2, Con{p, ts}, hits, ps2, K.and.i(Th.Term.is_closed(x, 0n), Sb.Env.closed(e), K.and.l(Th.Term.is_closed(x, 0n), Args.closed(rest), cx), ce), ct, Rl.body.alive(r, f, ds, G, K.and.l(Lv.Quan.allows(r, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, G}), at), K.and.r(Lv.Quan.allows(r, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, G}), at)), K.and.r(Th.Term.is_closed(x, 0n), Args.closed(rest), cx),
        K.and.r(Lv.Quan.allows(r, Lv.Term.uses(f, 0n)), En.Term.is_short(f, 8n, Lv.Guard{ds, self, cols2, Con{p, ts}, hits}, ps2), (%en : {Bool.and(Lv.Quan.allows(r, Lv.Term.uses(f, 0n)), En.Term.is_short(f, 8n, Lv.Guard.bind(Lv.Next.guard(_), Lv.Next.tag(_)), Lv.Next.rest(_))) == True{} : Bool}; sh)),
        (on, sn), hi, co2, pe2,
        O.le.trans(List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, Con{x, e}, 0n), L.Args.labels(rest, ds)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, e, 1n), L.Quan.part(q, L.Term.labels(x, ds, Nil{}))), L.Args.labels(rest, ds)), B, O.le.right(L.Term.bud(f, ds, Con{x, e}, 0n), List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, e, 1n), L.Quan.part(q, L.Term.labels(x, ds, Nil{}))), L.Args.labels(rest, ds), bind.le(r, q, f, x, ds, e, K.and.l(Lv.Quan.allows(r, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, G}), at), hb)), O.le.trans(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, e, 1n), L.Quan.part(q, L.Term.labels(x, ds, Nil{}))), L.Args.labels(rest, ds)), List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, e, 1n), List.append(&2, List<&2, Nat>, L.Quan.part(q, L.Term.labels(x, ds, Nil{})), L.Args.labels(rest, ds))), B, L.le.assoc(L.Term.bud(f, ds, e, 1n), L.Quan.part(q, L.Term.labels(x, ds, Nil{})), L.Args.labels(rest, ds)), bu))}

def inv.lam(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +e: List<&2, Bk.Term>, +r: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +rest: List<&2, Ev.Arg>, +hb: {Ev.Quan.binds(r, q, x) == True{} : Bool}, i: Inv<ds, self, X, zs, B, Bk.Term.Lam{r, f}, e, Con{Ev.Arg{q, x}, rest}>) -> Inv<ds, self, X, zs, B, f, Con{x, e}, rest>:
  match i:
    case Inv{+G, +cols, +ts, +hits, +ps, +ce, +ct, +at, +cx, +sh, +sn, +hi, +co, pe, +bu}:
      inv.lam.of(ds, self, X, zs, B, e, r, f, q, x, rest, G, cols, ts, hits, ps, (%Equal.sym(Bool, Ev.Quan.live(r), Ev.Quan.live(q), Rl.binds.live(r, q, x, hb)) : Took<ds, self, cols, ts, hits, ps, q, x, rest, X, zs, _>; take.next(ps, ds, self, cols, ts, hits, q, x, rest, X, zs, K.and.l(Th.Term.is_closed(x, 0n), Args.closed(rest), cx), co, pe)), hb, ce, ct, at, cx, sh, sn, hi, bu)

def take.live(+ps: List<&2, Maybe<&2, Lv.Piece>>, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +q: Bk.Quan, +x: Bk.Term, +rest: List<&2, Ev.Arg>, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, hq: {Ev.Quan.live(q) == True{} : Bool}, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, co: Z.Columns(cols, X, ds), pe: Pend(ps, Con{Ev.Arg{q, x}, rest}, List.length(&2, Bool, cols), X, zs, ds)) -> Took<ds, self, cols, ts, hits, ps, q, x, rest, X, zs, True{}>:
  %hq : Took<ds, self, cols, ts, hits, ps, q, x, rest, X, zs, _>
  take.next(ps, ds, self, cols, ts, hits, q, x, rest, X, zs, cx, co, pe)

# Pieces of a pair
# ----------------

def fld.live(r: Bk.Quan, q: Bk.Quan, hq: {Ev.Quan.live(q) == True{} : Bool}) -> {Ev.Quan.live(Ev.Quan.fld(r, q)) == Ev.Quan.live(r) : Bool}:
  match r:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      hq
    case Bk.Quan.Q2{}:
      {==}

def step.some(-m: Maybe<&2, Bk.Term>, -x: Bk.Term, -b: Bool, -y: Maybe<&2, Bk.Term>, h: {m == Some{x} : Maybe<&2, Bk.Term>}, g: {Z.Piece.step(Some{x}, b) == y : Maybe<&2, Bk.Term>}) -> {Z.Piece.step(m, b) == y : Maybe<&2, Bk.Term>}:
  %Equal.sym(Maybe<&2, Bk.Term>, m, Some{x}, h) : {Z.Piece.step(_, b) == y : Maybe<&2, Bk.Term>}
  g

def field.first(p: Maybe<&2, Lv.Piece>, r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +X: List<&2, Ev.Arg>, ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}, h: Z.Seen.one(p, Bk.Term.Tup{r, a, b}, True{}, X)) -> Z.Seen.one(Lv.Piece.field(p, False{}), a, Ev.Quan.live(r), X):
  match p r:
    case None{} _:
      Unit{}
    case Some{Lv.Piece{+j, +path}} Bk.Quan.Q0{}:
      (ca, Unit{})
    case Some{Lv.Piece{+j, +path}} Bk.Quan.Q1{}:
      (_, e) = h
      (ca, step.some(Z.Args.piece(X, j, path), Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, False{}, Some{a}, e, {==}))
    case Some{Lv.Piece{+j, +path}} Bk.Quan.Q2{}:
      (_, e) = h
      (ca, step.some(Z.Args.piece(X, j, path), Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, False{}, Some{a}, e, {==}))

def field.second(p: Maybe<&2, Lv.Piece>, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +X: List<&2, Ev.Arg>, cb: {Th.Term.is_closed(b, 0n) == True{} : Bool}, h: Z.Seen.one(p, Bk.Term.Tup{r, a, b}, True{}, X)) -> Z.Seen.one(Lv.Piece.field(p, True{}), b, True{}, X):
  match p:
    case None{}:
      Unit{}
    case Some{Lv.Piece{+j, +path}}:
      (_, e) = h
      (cb, step.some(Z.Args.piece(X, j, path), Bk.Term.Tup{r, a, b}, True{}, Some{b}, e, {==}))

def tup.labels(r: Bk.Quan, q: Bk.Quan, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, hq: {Ev.Quan.live(q) == True{} : Bool}) -> O.Le(List.append(&2, List<&2, Nat>, L.Quan.part(Ev.Quan.fld(r, q), a), List.append(&2, List<&2, Nat>, L.Quan.part(q, b), c)), List.append(&2, List<&2, Nat>, L.Quan.part(q, List.append(&2, List<&2, Nat>, L.Quan.part(r, a), b)), c)):
  match r q:
    case +r Bk.Quan.Q0{}:
      K.ff(O.Le(List.append(&2, List<&2, Nat>, L.Quan.part(Ev.Quan.fld(r, Bk.Quan.Q0{}), a), c), c), hq)
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      O.le.refl(List.append(&2, List<&2, Nat>, b, c))
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      O.le.refl(List.append(&2, List<&2, Nat>, b, c))
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      L.le.assoc.back(a, b, c)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      L.le.assoc.back(a, b, c)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      L.le.assoc.back(a, b, c)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      L.le.assoc.back(a, b, c)

def inv.prj.of(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +e: List<&2, Bk.Term>, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, Ev.Arg>, +G: List<&2, Bool>, +cols: List<&2, Bool>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>, tk: Took<ds, self, cols, ts, hits, ps, q, Bk.Term.Tup{r, a, b}, rest, X, zs, True{}>, +hq: {Ev.Quan.live(q) == True{} : Bool}, +ce: {Sb.Env.closed(e) == True{} : Bool}, +ct: {Th.Term.is_closed(Bk.Term.Prj{h}, List.length(&2, Bk.Term, e)) == True{} : Bool}, +at: {A.Term.alive(Bk.Term.Prj{h}, ds, G) == True{} : Bool}, +cx: {Args.closed(Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}) == True{} : Bool}, +sh: {En.Term.is_short(Bk.Term.Prj{h}, 8n, Lv.Guard{ds, self, cols, ts, hits}, ps) == True{} : Bool}, +sn: Z.Seen(ts, e, G, X), +hi: Z.Hits(hits, X), +bu: O.Le(List.append(&2, List<&2, Nat>, L.Term.bud(Bk.Term.Prj{h}, ds, e, 0n), L.Args.labels(Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, ds)), B)) -> Inv<ds, self, X, zs, B, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}>:
  match tk:
    case Took{+p, +cols2, +ps2, +en, co2, +on, pe2}:
      Inv{G, cols2, ts, hits, Con{Lv.Piece.field(p, False{}), Con{Lv.Piece.field(p, True{}), ps2}}, ce, ct, at,
        K.and.i(Th.Term.is_closed(a, 0n), Bool.and(Th.Term.is_closed(b, 0n), Args.closed(rest)), K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), K.and.l(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), Args.closed(rest), cx)), K.and.i(Th.Term.is_closed(b, 0n), Args.closed(rest), K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), K.and.l(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), Args.closed(rest), cx)), K.and.r(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), Args.closed(rest), cx))),
        (%en : {En.Term.is_short(h, 8n, Lv.Next.guard(_), Con{Lv.Piece.field(Lv.Next.tag(_), False{}), Con{Lv.Piece.field(Lv.Next.tag(_), True{}), Lv.Next.rest(_)}}) == True{} : Bool}; sh), sn, hi, co2,
        ((%Equal.sym(Bool, Ev.Quan.live(Ev.Quan.fld(r, q)), Ev.Quan.live(r), fld.live(r, q, hq)) : Z.Seen.one(Lv.Piece.field(p, False{}), a, _, X); field.first(p, r, a, b, X, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), K.and.l(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), Args.closed(rest), cx)), on)),
          ((%Equal.sym(Bool, Ev.Quan.live(q), True{}, hq) : Z.Seen.one(Lv.Piece.field(p, True{}), b, _, X); field.second(p, r, a, b, X, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), K.and.l(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), Args.closed(rest), cx)), on)), pe2)),
        O.le.trans(List.append(&2, List<&2, Nat>, L.Term.bud(h, ds, e, 0n), List.append(&2, List<&2, Nat>, L.Quan.part(Ev.Quan.fld(r, q), L.Term.labels(a, ds, Nil{})), List.append(&2, List<&2, Nat>, L.Quan.part(q, L.Term.labels(b, ds, Nil{})), L.Args.labels(rest, ds)))), List.append(&2, List<&2, Nat>, L.Term.bud(h, ds, e, 0n), List.append(&2, List<&2, Nat>, L.Quan.part(q, List.append(&2, List<&2, Nat>, L.Quan.part(r, L.Term.labels(a, ds, Nil{})), L.Term.labels(b, ds, Nil{}))), L.Args.labels(rest, ds))), B, O.le.left(L.Term.bud(h, ds, e, 0n), List.append(&2, List<&2, Nat>, L.Quan.part(Ev.Quan.fld(r, q), L.Term.labels(a, ds, Nil{})), List.append(&2, List<&2, Nat>, L.Quan.part(q, L.Term.labels(b, ds, Nil{})), L.Args.labels(rest, ds))), List.append(&2, List<&2, Nat>, L.Quan.part(q, List.append(&2, List<&2, Nat>, L.Quan.part(r, L.Term.labels(a, ds, Nil{})), L.Term.labels(b, ds, Nil{}))), L.Args.labels(rest, ds)), tup.labels(r, q, L.Term.labels(a, ds, Nil{}), L.Term.labels(b, ds, Nil{}), L.Args.labels(rest, ds), hq)), bu)}

def inv.prj(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +e: List<&2, Bk.Term>, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, Ev.Arg>, +hq: {Ev.Quan.live(q) == True{} : Bool}, i: Inv<ds, self, X, zs, B, Bk.Term.Prj{h}, e, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}>) -> Inv<ds, self, X, zs, B, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}>:
  match i:
    case Inv{+G, +cols, +ts, +hits, +ps, +ce, +ct, +at, +cx, +sh, +sn, +hi, +co, pe, +bu}:
      inv.prj.of(ds, self, X, zs, B, e, h, q, r, a, b, rest, G, cols, ts, hits, ps, take.live(ps, ds, self, cols, ts, hits, q, Bk.Term.Tup{r, a, b}, rest, X, zs, hq, K.and.l(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), Args.closed(rest), cx), co, pe), hq, ce, ct, at, cx, sh, sn, hi, bu)

# Matches
# -------

def Hits.more(p: Maybe<&2, Lv.Piece>, k: List<&2, Word(8n)>, hits: List<&2, Lv.Hit>) -> List<&2, Lv.Hit>:
  match p:
    case None{}:
      hits
    case Some{Lv.Piece{j, path}}:
      Con{Lv.Hit{j, path, k}, hits}

def hit.guard(p: Maybe<&2, Lv.Piece>, -ds: List<&2, Bk.Def>, -self: Nat, -cols: List<&2, Bool>, -ts: List<&2, Maybe<&2, Lv.Piece>>, -hits: List<&2, Lv.Hit>, +k: List<&2, Word(8n)>, -X: List<&2, Ev.Arg>, on: Z.Seen.one(p, Bk.Term.Lab{k}, True{}, X), hi: Z.Hits(hits, X)) -> K.P2({Lv.Guard.hit(Lv.Guard{ds, self, cols, ts, hits}, p, k) == Lv.Guard{ds, self, cols, ts, Hits.more(p, k, hits)} : Lv.Guard}, Z.Hits(Hits.more(p, k, hits), X)):
  match p:
    case None{}:
      ({==}, hi)
    case Some{Lv.Piece{+j, +path}}:
      (_, e) = on
      ({==}, (e, hi))

def lab.labels(q: Bk.Quan, +m: List<&2, List<&2, Nat>>) -> O.Le(m, List.append(&2, List<&2, Nat>, L.Quan.part(q, Nil{}), m)):
  match q:
    case Bk.Quan.Q0{}:
      O.le.refl(m)
    case Bk.Quan.Q1{}:
      O.le.refl(m)
    case Bk.Quan.Q2{}:
      O.le.refl(m)

def inv.hit.of(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +e: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +rest: List<&2, Ev.Arg>, +G: List<&2, Bool>, +cols: List<&2, Bool>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>, tk: Took<ds, self, cols, ts, hits, ps, q, Bk.Term.Lab{k}, rest, X, zs, True{}>, +hq: {Ev.Quan.live(q) == True{} : Bool}, +ce: {Sb.Env.closed(e) == True{} : Bool}, +ct: {Th.Term.is_closed(Bk.Term.Mat{k, h, m}, List.length(&2, Bk.Term, e)) == True{} : Bool}, +at: {A.Term.alive(Bk.Term.Mat{k, h, m}, ds, G) == True{} : Bool}, +cx: {Args.closed(Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}) == True{} : Bool}, +sh: {En.Term.is_short(Bk.Term.Mat{k, h, m}, 8n, Lv.Guard{ds, self, cols, ts, hits}, ps) == True{} : Bool}, +sn: Z.Seen(ts, e, G, X), +hi: Z.Hits(hits, X), +bu: O.Le(List.append(&2, List<&2, Nat>, L.Term.bud(Bk.Term.Mat{k, h, m}, ds, e, 0n), L.Args.labels(Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, ds)), B)) -> Inv<ds, self, X, zs, B, h, e, rest>:
  match tk:
    case Took{+p, +cols2, +ps2, +en, co2, +on, pe2}:
      Inv{G, cols2, ts, Hits.more(p, k, hits), ps2, ce, K.and.l(Th.Term.is_closed(h, List.length(&2, Bk.Term, e)), Th.Term.is_closed(m, List.length(&2, Bk.Term, e)), ct), K.and.l(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G), at), cx,
        (%K.p2.fst({Lv.Guard.hit(Lv.Guard{ds, self, cols2, ts, hits}, p, k) == Lv.Guard{ds, self, cols2, ts, Hits.more(p, k, hits)} : Lv.Guard}, Z.Hits(Hits.more(p, k, hits), X), hit.guard(p, ds, self, cols2, ts, hits, k, X, on, hi)) : {En.Term.is_short(h, 8n, _, ps2) == True{} : Bool}; K.and.l(En.Term.is_short(h, 8n, Lv.Guard.hit(Lv.Guard{ds, self, cols2, ts, hits}, p, k), ps2), En.Term.is_short(m, 8n, Lv.Guard{ds, self, cols2, ts, hits}, Con{p, ps2}), (%en : {Bool.and(En.Term.is_short(h, 8n, Lv.Guard.hit(Lv.Next.guard(_), Lv.Next.tag(_), k), Lv.Next.rest(_)), En.Term.is_short(m, 8n, Lv.Next.guard(_), Con{Lv.Next.tag(_), Lv.Next.rest(_)})) == True{} : Bool}; sh))), sn, K.p2.snd({Lv.Guard.hit(Lv.Guard{ds, self, cols2, ts, hits}, p, k) == Lv.Guard{ds, self, cols2, ts, Hits.more(p, k, hits)} : Lv.Guard}, Z.Hits(Hits.more(p, k, hits), X), hit.guard(p, ds, self, cols2, ts, hits, k, X, on, hi)), co2, pe2,
        O.le.trans(List.append(&2, List<&2, Nat>, L.Term.bud(h, ds, e, 0n), L.Args.labels(rest, ds)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.bud(h, ds, e, 0n), L.Term.bud(m, ds, e, 0n)), List.append(&2, List<&2, Nat>, L.Quan.part(q, Nil{}), L.Args.labels(rest, ds))), B, O.le.app(L.Term.bud(h, ds, e, 0n), List.append(&2, List<&2, Nat>, L.Term.bud(h, ds, e, 0n), L.Term.bud(m, ds, e, 0n)), L.Args.labels(rest, ds), List.append(&2, List<&2, Nat>, L.Quan.part(q, Nil{}), L.Args.labels(rest, ds)), O.le.more(L.Term.bud(h, ds, e, 0n), L.Term.bud(m, ds, e, 0n)), lab.labels(q, L.Args.labels(rest, ds))), bu)}

def inv.hit(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +e: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +rest: List<&2, Ev.Arg>, +hq: {Ev.Quan.live(q) == True{} : Bool}, i: Inv<ds, self, X, zs, B, Bk.Term.Mat{k, h, m}, e, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}>) -> Inv<ds, self, X, zs, B, h, e, rest>:
  match i:
    case Inv{+G, +cols, +ts, +hits, +ps, +ce, +ct, +at, +cx, +sh, +sn, +hi, +co, pe, +bu}:
      inv.hit.of(ds, self, X, zs, B, e, k, h, m, q, rest, G, cols, ts, hits, ps, take.live(ps, ds, self, cols, ts, hits, q, Bk.Term.Lab{k}, rest, X, zs, hq, {==}, co, pe), hq, ce, ct, at, cx, sh, sn, hi, bu)

def inv.miss.of(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +e: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, +rest: List<&2, Ev.Arg>, +G: List<&2, Bool>, +cols: List<&2, Bool>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>, tk: Took<ds, self, cols, ts, hits, ps, q, Bk.Term.Lab{j}, rest, X, zs, True{}>, +hq: {Ev.Quan.live(q) == True{} : Bool}, +ce: {Sb.Env.closed(e) == True{} : Bool}, +ct: {Th.Term.is_closed(Bk.Term.Mat{k, h, m}, List.length(&2, Bk.Term, e)) == True{} : Bool}, +at: {A.Term.alive(Bk.Term.Mat{k, h, m}, ds, G) == True{} : Bool}, +cx: {Args.closed(Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}) == True{} : Bool}, +sh: {En.Term.is_short(Bk.Term.Mat{k, h, m}, 8n, Lv.Guard{ds, self, cols, ts, hits}, ps) == True{} : Bool}, +sn: Z.Seen(ts, e, G, X), +hi: Z.Hits(hits, X), +bu: O.Le(List.append(&2, List<&2, Nat>, L.Term.bud(Bk.Term.Mat{k, h, m}, ds, e, 0n), L.Args.labels(Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, ds)), B)) -> Inv<ds, self, X, zs, B, m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}>:
  match tk:
    case Took{+p, +cols2, +ps2, +en, co2, +on, pe2}:
      Inv{G, cols2, ts, hits, Con{p, ps2}, ce, K.and.r(Th.Term.is_closed(h, List.length(&2, Bk.Term, e)), Th.Term.is_closed(m, List.length(&2, Bk.Term, e)), ct), K.and.r(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G), at), cx,
        K.and.r(En.Term.is_short(h, 8n, Lv.Guard.hit(Lv.Guard{ds, self, cols2, ts, hits}, p, k), ps2), En.Term.is_short(m, 8n, Lv.Guard{ds, self, cols2, ts, hits}, Con{p, ps2}), (%en : {Bool.and(En.Term.is_short(h, 8n, Lv.Guard.hit(Lv.Next.guard(_), Lv.Next.tag(_), k), Lv.Next.rest(_)), En.Term.is_short(m, 8n, Lv.Next.guard(_), Con{Lv.Next.tag(_), Lv.Next.rest(_)})) == True{} : Bool}; sh)), sn, hi, co2, ((%Equal.sym(Bool, Ev.Quan.live(q), True{}, hq) : Z.Seen.one(p, Bk.Term.Lab{j}, _, X); on), pe2),
        O.le.trans(List.append(&2, List<&2, Nat>, L.Term.bud(m, ds, e, 0n), List.append(&2, List<&2, Nat>, L.Quan.part(q, Nil{}), L.Args.labels(rest, ds))), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.bud(h, ds, e, 0n), L.Term.bud(m, ds, e, 0n)), List.append(&2, List<&2, Nat>, L.Quan.part(q, Nil{}), L.Args.labels(rest, ds))), B, O.le.right(L.Term.bud(m, ds, e, 0n), List.append(&2, List<&2, Nat>, L.Term.bud(h, ds, e, 0n), L.Term.bud(m, ds, e, 0n)), List.append(&2, List<&2, Nat>, L.Quan.part(q, Nil{}), L.Args.labels(rest, ds)), O.le.more.left(L.Term.bud(m, ds, e, 0n), L.Term.bud(h, ds, e, 0n))), bu)}

def inv.miss(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +e: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, +rest: List<&2, Ev.Arg>, +hq: {Ev.Quan.live(q) == True{} : Bool}, i: Inv<ds, self, X, zs, B, Bk.Term.Mat{k, h, m}, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}>) -> Inv<ds, self, X, zs, B, m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}>:
  match i:
    case Inv{+G, +cols, +ts, +hits, +ps, +ce, +ct, +at, +cx, +sh, +sn, +hi, +co, pe, +bu}:
      inv.miss.of(ds, self, X, zs, B, e, k, h, m, q, j, rest, G, cols, ts, hits, ps, take.live(ps, ds, self, cols, ts, hits, q, Bk.Term.Lab{j}, rest, X, zs, hq, {==}, co, pe), hq, ce, ct, at, cx, sh, sn, hi, bu)

# A variable's entry
# ------------------

def one.weak(m: Maybe<&2, Lv.Piece>, a: Bool, b: Bool, -x: Bk.Term, -X: List<&2, Ev.Arg>, h: Z.Seen.one(m, x, a, X), f: @z: {b == True{} : Bool} -> {a == True{} : Bool}) -> Z.Seen.one(m, x, b, X):
  match m a b:
    case None{} _ _:
      Unit{}
    case Some{Lv.Piece{j, path}} True{} True{}:
      h
    case Some{Lv.Piece{j, path}} False{} False{}:
      h
    case Some{Lv.Piece{j, path}} True{} False{}:
      (c, _) = h
      (c, Unit{})
    case Some{Lv.Piece{+j, +path}} False{} True{}:
      K.ff(Z.Seen.one(Some{Lv.Piece{j, path}}, x, True{}, X), f({==}))

def seen.entry(ts: List<&2, Maybe<&2, Lv.Piece>>, e: List<&2, Bk.Term>, G: List<&2, Bool>, v: Nat, -X: List<&2, Ev.Arg>, s: Z.Seen(ts, e, G, X)) -> Z.Seen.one(Lv.Tags.at(ts, v), Ev.Env.sub(e, v), A.Flags.at(G, v), X):
  match ts e G v:
    case Nil{} _ _ _:
      Unit{}
    case Con{+m, +ts} Nil{} +G +v:
      Empty.absurd(Z.Seen.one(Lv.Tags.at(Con{m, ts}, v), Ev.Env.sub(Nil{}, v), A.Flags.at(G, v), X), s)
    case Con{+m, +ts} Con{+x, +e} Nil{} +v:
      Empty.absurd(Z.Seen.one(Lv.Tags.at(Con{m, ts}, v), Ev.Env.sub(Con{x, e}, v), True{}, X), s)
    case Con{_, _} Con{_, _} Con{_, _} 0n:
      (h, _) = s
      h
    case Con{_, ts} Con{_, e} Con{_, G} 1n+w:
      (_, r) = s
      seen.entry(ts, e, G, w, X, r)

def tree.node(b: Bool, -f: Bk.Term, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, -w: Bool, eb: {b == True{} : Bool}, h: {Lv.Term.tree.app(b, u => En.Term.is_short(f, 8n, g, ps), u => w) == True{} : Bool}) -> {En.Term.is_short(f, 8n, g, ps) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.ff({En.Term.is_short(f, 8n, g, ps) == True{} : Bool}, eb)

def inv.app(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +e: List<&2, Bk.Term>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, +xs: List<&2, Ev.Arg>, +hn: {Ev.Term.takes(Ev.Term.head(f)) == True{} : Bool}, i: Inv<ds, self, X, zs, B, Bk.Term.App{q, f, Bk.Term.Var{v}}, e, xs>) -> Inv<ds, self, X, zs, B, f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}>:
  match i:
    case Inv{+G, +cols, +ts, +hits, +ps, +ce, +ct, +at, +cx, +sh, +sn, +hi, +co, pe, +bu}:
      Inv{G, cols, ts, hits, Con{Lv.Tags.at(ts, v), ps}, ce, K.and.l(Th.Term.is_closed(f, List.length(&2, Bk.Term, e)), Nat.is_lt(v, List.length(&2, Bk.Term, e)), ct), K.and.l(A.Term.alive(f, ds, G), A.Quan.when(q, A.Flags.at(G, v)), at), K.and.i(Th.Term.is_closed(Ev.Env.sub(e, v), 0n), Args.closed(xs), Sb.closed.at(e, v, ce, K.and.r(Th.Term.is_closed(f, List.length(&2, Bk.Term, e)), Nat.is_lt(v, List.length(&2, Bk.Term, e)), ct)), cx),
        tree.node(Ev.Term.takes(Ev.Term.head(f)), f, Lv.Guard{ds, self, cols, ts, hits}, Con{Lv.Tags.at(ts, v), ps}, Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{v}}, En.Guard.within(Lv.Guard{ds, self, cols, ts, hits}, 8n), True{}), hn, sh), sn, hi, co,
        (one.weak(Lv.Tags.at(ts, v), A.Flags.at(G, v), Ev.Quan.live(q), Ev.Env.sub(e, v), X, seen.entry(ts, e, G, v, X, sn), z => Le.when.on(q, A.Flags.at(G, v), z, K.and.r(A.Term.alive(f, ds, G), A.Quan.when(q, A.Flags.at(G, v)), at))), pe),
        O.le.trans(List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, e, 0n), List.append(&2, List<&2, Nat>, L.Quan.part(q, L.Term.labels(Ev.Env.sub(e, v), ds, Nil{})), L.Args.labels(xs, ds))), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.bud(f, ds, e, 0n), L.Quan.part(q, L.Term.labels(Ev.Env.sub(e, v), ds, Nil{}))), L.Args.labels(xs, ds)), B, L.le.assoc.back(L.Term.bud(f, ds, e, 0n), L.Quan.part(q, L.Term.labels(Ev.Env.sub(e, v), ds, Nil{})), L.Args.labels(xs, ds)), bu)}

# The leaf
# --------

def short.app(b: Bool, -w: Bool, -l: Bool, eb: {b == False{} : Bool}, h: {Lv.Term.tree.app(b, u => w, u => l) == True{} : Bool}) -> {l == True{} : Bool}:
  match b:
    case True{}:
      K.ft({l == True{} : Bool}, eb)
    case False{}:
      h

def short.leaf(t: Bk.Term, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>, hn: {Lv.Term.node(t) == False{} : Bool}, h: {En.Term.is_short(t, 8n, Lv.Guard{ds, self, cols, ts, hits}, ps) == True{} : Bool}) -> {Lv.Term.live(t, Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}, True{}) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      h
    case Bk.Term.Ref{+z0}:
      h
    case Bk.Term.Ann{+z0, +z1}:
      h
    case Bk.Term.Let{+z0, +z1, +z2}:
      h
    case Bk.Term.Typ{+z0}:
      h
    case Bk.Term.Min{+z0, +z1}:
      h
    case Bk.Term.All{+z0, +z1, +z2}:
      h
    case Bk.Term.Lam{+z0, +z1}:
      K.ft({Lv.Term.live(Bk.Term.Lam{z0, z1}, Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}, True{}) == True{} : Bool}, hn)
    case Bk.Term.App{+z0, +z1, Bk.Term.Var{+y0}}:
      short.app(Ev.Term.takes(Ev.Term.head(z1)), En.Term.is_short(z1, 8n, Lv.Guard{ds, self, cols, ts, hits}, Con{Lv.Tags.at(ts, y0), ps}), Lv.Term.live(Bk.Term.App{z0, z1, Bk.Term.Var{y0}}, Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}, True{}), hn, h)
    case Bk.Term.App{+z0, +z1, Bk.Term.Ref{+y0}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Ann{+y0, +y1}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Let{+y0, +y1, +y2}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Typ{+y0}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Min{+y0, +y1}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.All{+y0, +y1, +y2}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Lam{+y0, +y1}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.App{+y0, +y1, +y2}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Sig{+y0, +y1, +y2}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Tup{+y0, +y1, +y2}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Prj{+y0}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Enu{+y0}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Lab{+y0}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Mat{+y0, +y1, +y2}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Efq{}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Eql{+y0, +y1, +y2}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Rfl{}}:
      h
    case Bk.Term.App{+z0, +z1, Bk.Term.Rwt{+y0, +y1, +y2}}:
      h
    case Bk.Term.Sig{+z0, +z1, +z2}:
      h
    case Bk.Term.Tup{+z0, +z1, +z2}:
      h
    case Bk.Term.Prj{+z0}:
      K.ft({Lv.Term.live(Bk.Term.Prj{z0}, Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}, True{}) == True{} : Bool}, hn)
    case Bk.Term.Enu{+z0}:
      h
    case Bk.Term.Lab{+z0}:
      h
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ft({Lv.Term.live(Bk.Term.Mat{z0, z1, z2}, Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}, True{}) == True{} : Bool}, hn)
    case Bk.Term.Efq{}:
      K.ft({Lv.Term.live(Bk.Term.Efq{}, Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}, True{}) == True{} : Bool}, hn)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      h

def take.columns(n: Nat, cols: List<&2, Bool>, X: List<&2, Ev.Arg>, -ds: List<&2, Bk.Def>, c: Z.Columns(cols, X, ds)) -> Z.Columns(En.Cols.take(n, cols), X, ds):
  match n cols X:
    case 0n _ _:
      Unit{}
    case 1n+_ Nil{} _:
      Unit{}
    case 1n+_ Con{_, _} Nil{}:
      c
    case 1n+m Con{_, cols} Con{Ev.Arg{+q, +x}, xs}:
      (c0, Tuple{c1, Tuple{c2, more}}) = c
      (c0, (c1, (c2, take.columns(m, cols, xs, ds, more))))

def take.len(n: Nat, cols: List<&2, Bool>) -> {Nat.is_le(List.length(&2, Bool, En.Cols.take(n, cols)), n) == True{} : Bool}:
  match n cols:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+m Con{_, cols}:
      take.len(m, cols)

def inv.leaf(+ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, +t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +hn: {Lv.Term.node(t) == False{} : Bool}, i: Inv<ds, self, X, zs, B, t, e, xs>) -> O.Lt(L.Term.labels(Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n)), ds, Z.Args.sizes(ds, zs)), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), B}):
  match i:
    case Inv{+G, +cols, +ts, +hits, +ps, +ce, +ct, +at, +cx, +sh, +sn, +hi, +co, pe, +bu}:
      O.le.lt(L.Term.labels(Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n)), ds, Z.Args.sizes(ds, zs)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), L.Term.bud(t, ds, e, 0n)), L.Args.labels(xs, ds)), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), B},
        O.le.trans(L.Term.labels(Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n)), ds, Z.Args.sizes(ds, zs)), List.append(&2, List<&2, Nat>, L.Term.labels(Ev.Term.subst(t, e, 0n), ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), L.Args.labels(xs, ds)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), L.Term.bud(t, ds, e, 0n)), L.Args.labels(xs, ds)), L.spine.le(xs, Ev.Term.subst(t, e, 0n), ds, Z.Args.sizes(ds, zs)), O.le.right(L.Term.labels(Ev.Term.subst(t, e, 0n), ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), List.append(&2, List<&2, Nat>, L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), L.Term.bud(t, ds, e, 0n)), L.Args.labels(xs, ds), L.subst.le(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs)), ce))),
        O.le.lt(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), L.Term.bud(t, ds, e, 0n)), L.Args.labels(xs, ds)), List.append(&2, List<&2, Nat>, L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), List.append(&2, List<&2, Nat>, L.Term.bud(t, ds, e, 0n), L.Args.labels(xs, ds))), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), B}, L.le.assoc(L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), L.Term.bud(t, ds, e, 0n), L.Args.labels(xs, ds)), O.le.lt(List.append(&2, List<&2, Nat>, L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), List.append(&2, List<&2, Nat>, L.Term.bud(t, ds, e, 0n), L.Args.labels(xs, ds))), List.append(&2, List<&2, Nat>, L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), B), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), B}, O.le.left(L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), List.append(&2, List<&2, Nat>, L.Term.bud(t, ds, e, 0n), L.Args.labels(xs, ds)), B, bu),
          O.lt.right(L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), Nil{}}, B, O.lt.one(L.Term.own(t, ds, e, 0n, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs))), Z.Label.of(self, Z.Args.sizes(ds, X)), Le.own.below(t, ds, self, En.Cols.take(8n, cols), hits, ts, e, G, 0n, X, sn, hi, take.columns(8n, cols, X, ds, co), take.len(8n, cols), Nil{}, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, zs)), at, {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(t), Ev.Term.args(t, Nil{}), Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}) == True{} : Bool}, {Lv.Term.live(t, Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}, False{}) == True{} : Bool}, Le.live.top(t, ds, self, En.Cols.take(8n, cols), ts, hits, short.leaf(t, ds, self, cols, ts, hits, ps, hn, sh))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(t), Ev.Term.args(t, Nil{}), Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}) == True{} : Bool}, {Lv.Term.live(t, Lv.Guard{ds, self, En.Cols.take(8n, cols), ts, hits}, False{}) == True{} : Bool}, Le.live.top(t, ds, self, En.Cols.take(8n, cols), ts, hits, short.leaf(t, ds, self, cols, ts, hits, ps, hn, sh)))))))))

# The walk
# --------

def inv.at(-ds: List<&2, Bk.Def>, -self: Nat, -X: List<&2, Ev.Arg>, -zs: List<&2, Ev.Arg>, -B: List<&2, List<&2, Nat>>, -t: Bk.Term, -t2: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, Ev.Arg>, -xs2: List<&2, Ev.Arg>, et: {t == t2 : Bk.Term}, ex: {xs == xs2 : List<&2, Ev.Arg>}, i: Inv<ds, self, X, zs, B, t, e, xs>) -> Inv<ds, self, X, zs, B, t2, e, xs2>:
  %et : Inv<ds, self, X, zs, B, _, e, xs2>
  %ex : Inv<ds, self, X, zs, B, t, e, _>
  i

# the labels of the leaf of a walk are below that of the call, with the bound on the labels to come
def walk.below(-t: Bk.Term, -e0: List<&2, Bk.Term>, -xs: List<&2, Ev.Arg>, -u: Bk.Term, w: St.Walk<t, e0, xs, u>, +t1: Bk.Term, +e: List<&2, Bk.Term>, +x1: List<&2, Ev.Arg>, +et: {t1 == t : Bk.Term}, +ee: {e == e0 : List<&2, Bk.Term>}, +ex: {x1 == xs : List<&2, Ev.Arg>}, +ds: List<&2, Bk.Def>, +self: Nat, +X: List<&2, Ev.Arg>, +zs: List<&2, Ev.Arg>, +B: List<&2, List<&2, Nat>>, i: Inv<ds, self, X, zs, B, t1, e, x1>) -> O.Lt(L.Term.labels(u, ds, Z.Args.sizes(ds, zs)), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), B}):
  match w:
    case St.Walk.lam{+p, +f, +q, +x, +rest, +hb, w, +et0, +ex0}:
      walk.below(f, Con{x, e0}, rest, u, w, f, Con{x, e}, rest, {==}, (%ee : {Con{x, e} == Con{x, _} : List<&2, Bk.Term>}; {==}), {==}, ds, self, X, zs, B, inv.lam(ds, self, X, zs, B, e, p, f, q, x, rest, hb, inv.at(ds, self, X, zs, B, t1, Bk.Term.Lam{p, f}, e, x1, Con{Ev.Arg{q, x}, rest}, Equal.trans(Bk.Term, t1, t, Bk.Term.Lam{p, f}, et, et0), Equal.trans(List<&2, Ev.Arg>, x1, xs, Con{Ev.Arg{q, x}, rest}, ex, ex0), i)))
    case St.Walk.prj{+h, +q, +r, +a, +b, +rest, +hq, w, +et0, +ex0}:
      walk.below(h, e0, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u, w, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, {==}, ee, {==}, ds, self, X, zs, B, inv.prj(ds, self, X, zs, B, e, h, q, r, a, b, rest, hq, inv.at(ds, self, X, zs, B, t1, Bk.Term.Prj{h}, e, x1, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, Equal.trans(Bk.Term, t1, t, Bk.Term.Prj{h}, et, et0), Equal.trans(List<&2, Ev.Arg>, x1, xs, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, ex, ex0), i)))
    case St.Walk.hit{+k, +h, +m, +q, +rest, +hq, w, +et0, +ex0}:
      walk.below(h, e0, rest, u, w, h, e, rest, {==}, ee, {==}, ds, self, X, zs, B, inv.hit(ds, self, X, zs, B, e, k, h, m, q, rest, hq, inv.at(ds, self, X, zs, B, t1, Bk.Term.Mat{k, h, m}, e, x1, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, Equal.trans(Bk.Term, t1, t, Bk.Term.Mat{k, h, m}, et, et0), Equal.trans(List<&2, Ev.Arg>, x1, xs, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, ex, ex0), i)))
    case St.Walk.miss{+k, +h, +m, +q, +j, +rest, +hj, +hq, w, +et0, +ex0}:
      walk.below(m, e0, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u, w, m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, {==}, ee, {==}, ds, self, X, zs, B, inv.miss(ds, self, X, zs, B, e, k, h, m, q, j, rest, hq, inv.at(ds, self, X, zs, B, t1, Bk.Term.Mat{k, h, m}, e, x1, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, Equal.trans(Bk.Term, t1, t, Bk.Term.Mat{k, h, m}, et, et0), Equal.trans(List<&2, Ev.Arg>, x1, xs, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, ex, ex0), i)))
    case St.Walk.app{+q, +f, +v, +hn, w, +et0}:
      walk.below(f, e0, Con{Ev.Arg{q, Ev.Env.sub(e0, v)}, xs}, u, w, f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, x1}, {==}, ee, (%ee : {Con{Ev.Arg{q, Ev.Env.sub(e, v)}, x1} == Con{Ev.Arg{q, Ev.Env.sub(_, v)}, xs} : List<&2, Ev.Arg>}; %ex : {Con{Ev.Arg{q, Ev.Env.sub(e, v)}, x1} == Con{Ev.Arg{q, Ev.Env.sub(e, v)}, _} : List<&2, Ev.Arg>}; {==}), ds, self, X, zs, B,
        inv.app(ds, self, X, zs, B, e, q, f, v, x1, hn, inv.at(ds, self, X, zs, B, t1, Bk.Term.App{q, f, Bk.Term.Var{v}}, e, x1, x1, Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, f, Bk.Term.Var{v}}, et, et0), {==}, i)))
    case St.Walk.done{+hn, +eu}:
      %Equal.sym(Bk.Term, u, Ev.Term.spine(xs, Ev.Term.subst(t, e0, 0n)), eu) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), B})
      %et : O.Lt(L.Term.labels(Ev.Term.spine(xs, Ev.Term.subst(_, e0, 0n)), ds, Z.Args.sizes(ds, zs)), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), B})
      %ee : O.Lt(L.Term.labels(Ev.Term.spine(xs, Ev.Term.subst(t1, _, 0n)), ds, Z.Args.sizes(ds, zs)), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), B})
      %ex : O.Lt(L.Term.labels(Ev.Term.spine(_, Ev.Term.subst(t1, e, 0n)), ds, Z.Args.sizes(ds, zs)), Con{Z.Label.of(self, Z.Args.sizes(ds, X)), B})
      inv.leaf(ds, self, X, zs, B, t1, e, x1, (%Equal.sym(Bk.Term, t1, t, et) : {Lv.Term.node(_) == False{} : Bool}; hn), i)
