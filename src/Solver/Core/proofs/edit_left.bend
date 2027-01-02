import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./edit_refs.bend as R
import ../../../Shared/proofs/split.bend as By

# What stays of a part
# ====================

def Defs() -> Data:
  List<&2, Bk.Def>

def Gone() -> Data:
  Nm.Trie<Bool>

def Len(ds: Defs()) -> Nat:
  List.length(&2, Bk.Def, ds)

def In(gone: Gone(), k: R.Name()) -> Data:
  {Y.Marks.has(k, gone) == True{} : Bool}

# Numbers
# -------

def le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      le_refl(p)

def le_succ(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      K.ff({Nat.is_le(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      le_succ(p, q, h)

def lt_succ(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      K.ff({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      lt_succ(p, q, h)

def lt_eq(a: Nat, b: Nat, e: {Nat.is_eq(a, b) == True{} : Bool}, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+q:
      e
    case 1n+p 0n:
      e
    case 1n+p 1n+q:
      lt_eq(p, q, e, h)

def le_zero(a: Nat, b: Nat, hm: {Nat.is_le(a, b) == True{} : Bool}, ne: {Nat.is_eq(a, b) == False{} : Bool}, hn: {Nat.is_le(b, 0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match a b:
    case 0n 0n:
      Equal.sym(Bool, True{}, False{}, ne)
    case 0n 1n+q:
      hn
    case 1n+p 0n:
      hm
    case 1n+p 1n+q:
      hn

# below m, which is at most 1n+p
def le_less(l: Nat, m: Nat, p: Nat, hm: {Nat.is_le(l, m) == True{} : Bool}, ne: {Nat.is_eq(l, m) == False{} : Bool}, hn: {Nat.is_le(m, 1n+p) == True{} : Bool}) -> {Nat.is_le(l, p) == True{} : Bool}:
  match l m p:
    case 0n _ p:
      By.nat(p, p2 => {Nat.is_le(0n, p2) == True{} : Bool}, {==}, q => {==})
    case 1n+a 0n p:
      K.ff({Nat.is_le(1n+a, p) == True{} : Bool}, hm)
    case 1n+a 1n+b 0n:
      le_zero(a, b, hm, ne, hn)
    case 1n+a 1n+b 1n+c:
      le_less(a, b, c, hm, ne, hn)

def add_succ(n: Nat, -m: Nat) -> {Nat.add(n, 1n+m) == 1n+Nat.add(n, m) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+m), 1n+Nat.add(p, m), add_succ(p, m))

def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add_zero(p))

# The names that went stay gone
# -----------------------------

def put_is(+n: R.Name(), +gone: Gone(), +k: R.Name()) -> {Y.Marks.has(k, Y.Marks.put(n, gone)) == Bool.or(Sd.Name.is_eq(n, k), Y.Marks.has(k, gone)) : Bool}:
  Ck.marks_put(Sd.Name.is_eq(n, k), n, k, gone, Y.Marks.has(k, gone), {==}, {==})

def in_put(+n: R.Name(), +gone: Gone(), +k: R.Name(), h: In(gone, k)) -> In(Y.Marks.put(n, gone), k):
  %Equal.sym(Bool, Y.Marks.has(k, Y.Marks.put(n, gone)), Bool.or(Sd.Name.is_eq(n, k), Y.Marks.has(k, gone)), put_is(n, gone, k)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Y.Marks.has(k, gone), True{}, h) : {Bool.or(Sd.Name.is_eq(n, k), _) == True{} : Bool}
  K.or.t(Sd.Name.is_eq(n, k))

def in_new(+n: R.Name(), +gone: Gone()) -> In(Y.Marks.put(n, gone), n):
  %Equal.sym(Bool, Y.Marks.has(n, Y.Marks.put(n, gone)), Bool.or(Sd.Name.is_eq(n, n), Y.Marks.has(n, gone)), put_is(n, gone, n)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Y.Marks.has(n, gone)) == True{} : Bool}
  {==}

def go_in(ds: Defs(), +acc: Defs(), +gone: Gone(), +k: R.Name(), +h: In(gone, k)) -> In(E.Left.gone(E.Left.go(ds, E.Left{acc, gone})), k):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool(E.Def.hits(n, T, v, gone), hit => In(E.Left.gone(E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone}))), k), go_in(rest, acc, Y.Marks.put(n, gone), k, in_put(n, gone, k, h)), go_in(rest, Con{Bk.Def{n, T, v, o}, acc}, gone, k, h))

# The defs that stay
# ------------------

def Clean(gone: Gone(), d: Bk.Def) -> Data:
  match d:
    case Bk.Def{+k, T, v, _}:
      {E.Def.hits(k, T, v, gone) == False{} : Bool}

type Stay<-gone: Gone(), -d: Bk.Def, -Q: Data> is Data:
  Stay.out{e: In(gone, L.Def.name(d))}
  Stay.in{q: Q}

def cover_in(-d: Bk.Def, -rest: Defs(), -acc: Defs(), -g: Gone(), -P: Bk.Def -> Data, x: Sp.And<Sp.Every(Bk.Def, rest, d => Stay<g, d, P(d)>), Sp.And<P(d), Sp.Every(Bk.Def, acc, P)>>) ->
  Sp.And<Sp.And<Stay<g, d, P(d)>, Sp.Every(Bk.Def, rest, d => Stay<g, d, P(d)>)>, Sp.Every(Bk.Def, acc, P)>:
  match x:
    case Sp.And{a, Sp.And{p, b}}:
      Sp.And{Sp.And{Stay.in{p}, a}, b}

def go_cover(ds: Defs(), +acc: Defs(), +gone: Gone(), -P: Bk.Def -> Data, e: Sp.Every(Bk.Def, E.Left.ds(E.Left.go(ds, E.Left{acc, gone})), P)) ->
  Sp.And<Sp.Every(Bk.Def, ds, d => Stay<E.Left.gone(E.Left.go(ds, E.Left{acc, gone})), d, P(d)>), Sp.Every(Bk.Def, acc, P)>:
  match ds:
    case Nil{}:
      Sp.And{Unit{}, e}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool(E.Def.hits(n, T, v, gone), hit => @e2: Sp.Every(Bk.Def, E.Left.ds(E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone}))), P) -> Sp.And<Sp.And<Stay<E.Left.gone(E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone}))), Bk.Def{n, T, v, o}, P(Bk.Def{n, T, v, o})>, Sp.Every(Bk.Def, rest, d2 => Stay<E.Left.gone(E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone}))), d2, P(d2)>)>, Sp.Every(Bk.Def, acc, P)>, e2 => {\{Sp.And: a => b => Sp.And{Sp.And{Stay.out{go_in(rest, acc, Y.Marks.put(n, gone), n, in_new(n, gone))}, a}, b}; \{}} : @x2: Sp.And<Sp.Every(Bk.Def, rest, d4 => Stay<E.Left.gone(E.Left.go(rest, E.Left{acc, Y.Marks.put(n, gone)})), d4, P(d4)>), Sp.Every(Bk.Def, acc, P)> -> Sp.And<Sp.And<Stay<E.Left.gone(E.Left.go(rest, E.Left{acc, Y.Marks.put(n, gone)})), Bk.Def{n, T, v, o}, P(Bk.Def{n, T, v, o})>, Sp.Every(Bk.Def, rest, d4 => Stay<E.Left.gone(E.Left.go(rest, E.Left{acc, Y.Marks.put(n, gone)})), d4, P(d4)>)>, Sp.Every(Bk.Def, acc, P)>}(go_cover(rest, acc, Y.Marks.put(n, gone), P, e2)), e2 => cover_in(Bk.Def{n, T, v, o}, rest, acc, E.Left.gone(E.Left.go(rest, E.Left{Con{Bk.Def{n, T, v, o}, acc}, gone})), P, go_cover(rest, Con{Bk.Def{n, T, v, o}, acc}, gone, P, e2)))(e)

def go_le(ds: Defs(), +acc: Defs(), +gone: Gone()) -> {Nat.is_le(Len(E.Left.ds(E.Left.go(ds, E.Left{acc, gone}))), Nat.add(Len(ds), Len(acc))) == True{} : Bool}:
  match ds:
    case Nil{}:
      le_refl(Len(acc))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool(E.Def.hits(n, T, v, gone), hit => {Nat.is_le(Len(E.Left.ds(E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone})))), 1n+Nat.add(Len(rest), Len(acc))) == True{} : Bool}, le_succ(Len(E.Left.ds(E.Left.go(rest, E.Left{acc, Y.Marks.put(n, gone)}))), Nat.add(Len(rest), Len(acc)), go_le(rest, acc, Y.Marks.put(n, gone))), (%add_succ(Len(rest), Len(acc)) : {Nat.is_le(Len(E.Left.ds(E.Left.go(rest, E.Left{Con{Bk.Def{n, T, v, o}, acc}, gone}))), _) == True{} : Bool}; go_le(rest, Con{Bk.Def{n, T, v, o}, acc}, gone)))

# a look at m defs: none went and none has to go, or fewer than m stay
type Look<-y: E.Left, -m: Nat> is Data:
  Look.clean{c: Sp.Every(Bk.Def, E.Left.ds(y), d => Clean(E.Left.gone(y), d))}
  Look.less{lt: {Nat.is_lt(Len(E.Left.ds(y)), m) == True{} : Bool}}

def go_look(ds: Defs(), +acc: Defs(), +gone: Gone(), c: Sp.Every(Bk.Def, acc, d => Clean(gone, d))) -> Look<E.Left.go(ds, E.Left{acc, gone}), Nat.add(Len(ds), Len(acc))>:
  match ds:
    case Nil{}:
      Look.clean{c}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool.of(E.Def.hits(n, T, v, gone), hit => Look<E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone})), 1n+Nat.add(Len(rest), Len(acc))>, eh => Look.less{lt_succ(Len(E.Left.ds(E.Left.go(rest, E.Left{acc, Y.Marks.put(n, gone)}))), Nat.add(Len(rest), Len(acc)), go_le(rest, acc, Y.Marks.put(n, gone)))}, eh => (%add_succ(Len(rest), Len(acc)) : Look<E.Left.go(rest, E.Left{Con{Bk.Def{n, T, v, o}, acc}, gone}), _>; go_look(rest, Con{Bk.Def{n, T, v, o}, acc}, gone, Sp.And{eh, c})))

def look(+ds: Defs(), +gone: Gone()) -> Look<E.Left.go(ds, E.Left{Nil{}, gone}), Len(ds)>:
  %add_zero(Len(ds)) : Look<E.Left.go(ds, E.Left{Nil{}, gone}), _>
  go_look(ds, Nil{}, gone, Unit{})

def fewer(+ds: Defs(), +gone: Gone()) -> {Nat.is_le(Len(E.Left.ds(E.Left.go(ds, E.Left{Nil{}, gone}))), Len(ds)) == True{} : Bool}:
  %add_zero(Len(ds)) : {Nat.is_le(Len(E.Left.ds(E.Left.go(ds, E.Left{Nil{}, gone}))), _) == True{} : Bool}
  go_le(ds, Nil{}, gone)

# All looks
# ---------

def AllClean(y: E.Left) -> Data:
  Sp.Every(Bk.Def, E.Left.ds(y), d => Clean(E.Left.gone(y), d))

def clean_done(-y: E.Left, +m: Nat, x: Look<y, m>, no: {Nat.is_lt(Len(E.Left.ds(y)), m) == True{} : Bool} -> {False{} == True{} : Bool}) -> AllClean(y):
  match x:
    case Look.clean{c}:
      c
    case Look.less{lt}:
      K.ff(AllClean(y), no(lt))

def more_clean(n: Nat, +m: Nat, +x: E.Left, hm: {Nat.is_le(Len(E.Left.ds(x)), m) == True{} : Bool}, hn: {Nat.is_le(m, n) == True{} : Bool}, k: Look<x, m>) -> AllClean(E.Left.more(n, m, x)):
  match n:
    case 0n:
      clean_done(x, m, k, lt => By.nat(m, m2 => @hn2: {Nat.is_le(m2, 0n) == True{} : Bool} -> @h: {Nat.is_lt(Len(E.Left.ds(x)), m2) == True{} : Bool} -> {False{} == True{} : Bool}, hn2 => h => By.nat(Len(E.Left.ds(x)), a => @h2: {Nat.is_lt(a, 0n) == True{} : Bool} -> {False{} == True{} : Bool}, h2 => h2, p2 => h2 => h2)(h), p3 => hn2 => h => hn2)(hn)(lt))
    case 1n++p:
      By.bool.of(Nat.is_eq(Len(E.Left.ds(x)), m), b2 => AllClean(E.Left.then(b2, x, u => E.Left.more(p, Len(E.Left.ds(x)), E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)})))), eb => clean_done(x, m, k, lt2 => lt_eq(Len(E.Left.ds(x)), m, eb, lt2)), eb => more_clean(p, Len(E.Left.ds(x)), E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)}), fewer(E.Left.ds(x), E.Left.gone(x)), le_less(Len(E.Left.ds(x)), m, p, hm, eb, hn), look(E.Left.ds(x), E.Left.gone(x))))

def more_in(n: Nat, +m: Nat, +x: E.Left, +k: R.Name(), +h: In(E.Left.gone(x), k)) -> In(E.Left.gone(E.Left.more(n, m, x)), k):
  match n:
    case 0n:
      h
    case 1n++p:
      By.bool(Nat.is_eq(Len(E.Left.ds(x)), m), b => In(E.Left.gone(E.Left.then(b, x, u => E.Left.more(p, Len(E.Left.ds(x)), E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)})))), k), h, more_in(p, Len(E.Left.ds(x)), E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)}), k, go_in(E.Left.ds(x), Nil{}, E.Left.gone(x), k, h)))

def all_flat(ds: Defs(), +n: Nat, +m: Nat, +x: E.Left, -Q: (Bk.Def -> Data), e: Sp.Every(Bk.Def, ds, d => Stay<E.Left.gone(x), d, Stay<E.Left.gone(E.Left.more(n, m, x)), d, Q(d)>>)) ->
  Sp.Every(Bk.Def, ds, d => Stay<E.Left.gone(E.Left.more(n, m, x)), d, Q(d)>):
  match ds e:
    case Nil{} _:
      Unit{}
    case Con{+d, +rest} Sp.And{a, b}:
      Sp.And{{\{Stay.out: e2 => Stay.out{more_in(n, m, x, L.Def.name(d), e2)}; \{Stay.in: q => q; \{}}} : @x2: Stay<E.Left.gone(x), d, Stay<E.Left.gone(E.Left.more(n, m, x)), d, Q(d)>> -> Stay<E.Left.gone(E.Left.more(n, m, x)), d, Q(d)>}(a), all_flat(rest, n, m, x, Q, b)}

def all_in(ds: Defs(), -g: Gone(), -Q: (Bk.Def -> Data), e: Sp.Every(Bk.Def, ds, Q)) -> Sp.Every(Bk.Def, ds, d => Stay<g, d, Q(d)>):
  match ds e:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Sp.And{a, b}:
      Sp.And{Stay.in{a}, all_in(rest, g, Q, b)}

def left_of(-A: Data, -B: Data, x: Sp.And<A, B>) -> A:
  match x:
    case Sp.And{a, _}:
      a

# what is true of each def that stays in the end is true of each def, or its name went
def settle(n: Nat, +m: Nat, +x: E.Left, -Q: (Bk.Def -> Data), e: Sp.Every(Bk.Def, E.Left.ds(E.Left.more(n, m, x)), Q)) -> Sp.Every(Bk.Def, E.Left.ds(x), d => Stay<E.Left.gone(E.Left.more(n, m, x)), d, Q(d)>):
  match n:
    case 0n:
      all_in(E.Left.ds(x), E.Left.gone(x), Q, e)
    case 1n++p:
      By.bool(Nat.is_eq(Len(E.Left.ds(x)), m), b => @e2: Sp.Every(Bk.Def, E.Left.ds(E.Left.then(b, x, u => E.Left.more(p, Len(E.Left.ds(x)), E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)})))), Q) -> Sp.Every(Bk.Def, E.Left.ds(x), d2 => Stay<E.Left.gone(E.Left.then(b, x, u => E.Left.more(p, Len(E.Left.ds(x)), E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)})))), d2, Q(d2)>), e2 => all_in(E.Left.ds(x), E.Left.gone(x), Q, e2), e2 => (+l = Len(E.Left.ds(x)); +y2 = E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)}); all_flat(E.Left.ds(x), p, l, y2, Q, left_of(Sp.Every(Bk.Def, E.Left.ds(x), d2 => Stay<E.Left.gone(y2), d2, Stay<E.Left.gone(E.Left.more(p, l, y2)), d2, Q(d2)>>), Unit, go_cover(E.Left.ds(x), Nil{}, E.Left.gone(x), d2 => Stay<E.Left.gone(E.Left.more(p, l, y2)), d2, Q(d2)>, settle(p, l, y2, Q, e2))))))(e)

# The end of all looks
# --------------------

def Start(+ds: Defs(), +g: Gone()) -> E.Left:
  E.Left.go(ds, E.Left{Nil{}, g})

# the names that went from ds with the names g
def Out(+ds: Defs(), +g: Gone()) -> Gone():
  E.Left.gone(E.Left.from(ds, g))

def out_has(+ds: Defs(), +g: Gone(), +k: R.Name(), h: In(g, k)) -> In(Out(ds, g), k):
  more_in(Len(ds), Len(ds), Start(ds, g), k, go_in(ds, Nil{}, g, k, h))

# each def of ds went, or it names no def that went
def out_settled(+ds: Defs(), +g: Gone()) -> Sp.Every(Bk.Def, ds, d => Stay<Out(ds, g), d, Clean(Out(ds, g), d)>):
  +l = Len(ds)
  +x = E.Left.go(ds, E.Left{Nil{}, g})
  all_flat(ds, l, l, x, d => Clean(E.Left.gone(E.Left.more(l, l, x)), d),
    left_of(Sp.Every(Bk.Def, ds, d => Stay<E.Left.gone(x), d, Stay<E.Left.gone(E.Left.more(l, l, x)), d, Clean(E.Left.gone(E.Left.more(l, l, x)), d)>>), Unit,
      go_cover(ds, Nil{}, g, d => Stay<E.Left.gone(E.Left.more(l, l, x)), d, Clean(E.Left.gone(E.Left.more(l, l, x)), d)>,
        settle(l, l, x, d => Clean(E.Left.gone(E.Left.more(l, l, x)), d), more_clean(l, l, x, fewer(ds, g), le_refl(l), look(ds, g))))))

# the names that went from ds with n
def Went(+ds: Defs(), +n: R.Name()) -> Gone():
  E.Left.gone(E.Left.of(ds, n))

def went_n(+ds: Defs(), +n: R.Name()) -> In(Went(ds, n), n):
  out_has(ds, Y.Marks.put(n, Nm.Trie.empty{}), n, in_new(n, Nm.Trie.empty{}))

def settled(+ds: Defs(), +n: R.Name()) -> Sp.Every(Bk.Def, ds, d => Stay<Went(ds, n), d, Clean(Went(ds, n), d)>):
  out_settled(ds, Y.Marks.put(n, Nm.Trie.empty{}))

# Names that nothing that went is among
# -------------------------------------

# when the def is one of the names ks, it names only ks
def Safe.if(is_in: Bool, T: Bk.Term, v: Bk.Term, ks: R.Names()) -> Data:
  match is_in:
    case True{}:
      Sp.And<R.Within(T, ks), R.Within(v, ks)>
    case False{}:
      Unit

def Safe(+ks: R.Names(), d: Bk.Def) -> Data:
  match d:
    case Bk.Def{+k, T, v, _}:
      Safe.if(Th.Names.has(ks, k), T, v, ks)

def apart_put(js: R.Names(), +n: R.Name(), +gone: Gone(), a: R.Apart(js, gone), hn: {Th.Names.has(js, n) == False{} : Bool}) -> R.Apart(js, Y.Marks.put(n, gone)):
  match js a:
    case Nil{} _:
      Unit{}
    case Con{+j, +more} Sp.And{ej, b}:
      +hn2 = hn
      Sp.And{
        (%Equal.sym(Bool, Y.Marks.has(j, Y.Marks.put(n, gone)), Bool.or(Sd.Name.is_eq(n, j), Y.Marks.has(j, gone)), put_is(n, gone, j)) : {_ == False{} : Bool}
          R.or_no(Sd.Name.is_eq(n, j), Y.Marks.has(j, gone), Np.name.sym(j, n, R.or_l(Sd.Name.is_eq(j, n), Th.Names.has(more, n), hn2)), ej)),
        apart_put(more, n, gone, b, R.or_r(Sd.Name.is_eq(j, n), Th.Names.has(more, n), hn2))}

type Kept<-ks: R.Names(), -y: E.Left> is Data:
  Kept{a: R.Apart(ks, E.Left.gone(y)), s: Sp.Every(Bk.Def, E.Left.ds(y), d => Safe(ks, d))}

def go_kept(ds: Defs(), +acc: Defs(), +gone: Gone(), +ks: R.Names(), +a: R.Apart(ks, gone), s: Sp.Every(Bk.Def, ds, d => Safe(ks, d)), +sa: Sp.Every(Bk.Def, acc, d => Safe(ks, d))) -> Kept<ks, E.Left.go(ds, E.Left{acc, gone})>:
  match ds s:
    case Nil{} _:
      Kept{a, sa}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} Sp.And{+sd, sr}:
      +sr2 = sr
      By.bool.of(E.Def.hits(n, T, v, gone), hit => Kept<ks, E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone}))>, eh => go_kept(rest, acc, Y.Marks.put(n, gone), ks, apart_put(ks, n, gone, a, {\{True: \{Sp.And: wT => wv => +eb2 => K.ff({True{} == False{} : Bool}, (%eh : {False{} == _ : Bool} Equal.sym(Bool, E.Def.hits(n, T, v, gone), False{}, R.or_no(Y.Marks.has(n, gone), Bool.or(E.Term.hits(T, gone), E.Term.hits(v, gone)), R.every_has(ks, n, j => {Y.Marks.has(j, gone) == False{} : Bool}, a, eb2), R.or_no(E.Term.hits(T, gone), E.Term.hits(v, gone), R.no_hits(T, ks, gone, a, wT), R.no_hits(v, ks, gone, a, wv)))))); \{}}; \{False: _ => +eb2 => {==}; \{}}} : @b2: Bool -> @s2: Safe.if(b2, T, v, ks) -> @+eb2: {Th.Names.has(ks, n) == b2 : Bool} -> {b2 == False{} : Bool}}(Th.Names.has(ks, n), sd, {==})), sr2, sa), eh => go_kept(rest, Con{Bk.Def{n, T, v, o}, acc}, gone, ks, a, sr2, Sp.And{sd, sa}))

def more_kept(n: Nat, +m: Nat, +x: E.Left, +ks: R.Names(), +k: Kept<ks, x>) -> Kept<ks, E.Left.more(n, m, x)>:
  match n:
    case 0n:
      k
    case 1n++p:
      By.bool(Nat.is_eq(Len(E.Left.ds(x)), m), b => Kept<ks, E.Left.then(b, x, u => E.Left.more(p, Len(E.Left.ds(x)), E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)})))>, k, more_kept(p, Len(E.Left.ds(x)), E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)}), ks, {\{Kept: a => s => go_kept(E.Left.ds(x), Nil{}, E.Left.gone(x), ks, a, s, Unit{}); \{}} : @k2: Kept<ks, x> -> Kept<ks, E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)})>}(k)))

def apart_empty(js: R.Names()) -> R.Apart(js, Nm.Trie.empty{}):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +more}:
      Sp.And{Ck.marks_empty(j), apart_empty(more)}

# when ks holds all that its defs name, and no name of g, no name of ks goes with g
def out_apart(+ds: Defs(), +g: Gone(), +ks: R.Names(), a: R.Apart(ks, g), s: Sp.Every(Bk.Def, ds, d => Safe(ks, d))) -> R.Apart(ks, Out(ds, g)):
  {\{Kept: a2 => _ => a2; \{}} : @k2: Kept<ks, E.Left.from(ds, g)> -> R.Apart(ks, E.Left.gone(E.Left.from(ds, g)))}(more_kept(Len(ds), Len(ds), Start(ds, g), ks, go_kept(ds, Nil{}, g, ks, a, s, Unit{})))
