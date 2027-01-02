import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./edit_refs.bend as R
import ../../../Shared/proofs/split.bend as By
import ./solver_every.bend as So
import ../../../Shared/proofs/bools.bend as Bo

# What stays of a part
# ====================

def go.ds(+x: E.Left) -> E.Left:
  E.Left.go(E.Left.ds(x), E.Left{Nil{}, E.Left.gone(x)})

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
def lt_succ(a: Nat, b: Nat, h: K.Yes(Nat.is_le(a, b))) -> K.Yes(Nat.is_lt(a, 1n+b)):
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      K.ff(K.Yes(Nat.is_lt(1n+p, 1n)), h)
    case 1n+p 1n+q:
      lt_succ(p, q, h)

def lt_eq(a: Nat, b: Nat, e: K.Yes(Nat.is_eq(a, b)), h: K.Yes(Nat.is_lt(a, b))) -> K.Yes(False{}):
  match a b:
    case 0n 0n:
      h
    case 0n 1n+q:
      e
    case 1n+p 0n:
      e
    case 1n+p 1n+q:
      lt_eq(p, q, e, h)

def le_zero(a: Nat, b: Nat, hm: K.Yes(Nat.is_le(a, b)), ne: K.No(Nat.is_eq(a, b)), hn: K.Yes(Nat.is_le(b, 0n))) -> K.Yes(False{}):
  match a b:
    case 0n 0n:
      Equal.sym(Bool, True{}, False{}, ne)
    case _ 1n+q:
      hn
    case 1n+p 0n:
      hm
# below m, which is at most 1n+p
def le_less(l: Nat, m: Nat, p: Nat, hm: K.Yes(Nat.is_le(l, m)), ne: K.No(Nat.is_eq(l, m)), hn: K.Yes(Nat.is_le(m, 1n+p))) -> K.Yes(Nat.is_le(l, p)):
  match l m p:
    case 0n _ p:
      By.nat(p, p2 => K.Yes(Nat.is_le(0n, p2)), {==}, q => {==})
    case 1n+a 0n p:
      K.ff(K.Yes(Nat.is_le(1n+a, p)), hm)
    case 1n+a 1n+b 0n:
      le_zero(a, b, hm, ne, hn)
    case 1n+a 1n+b 1n+c:
      le_less(a, b, c, hm, ne, hn)

# The names that went stay gone
# -----------------------------

def put_is(+n: R.Name(), +gone: Gone(), +k: R.Name()) -> {Y.Marks.has(k, Y.Marks.put(n, gone)) == Bool.or(Sd.Name.is_eq(n, k), Y.Marks.has(k, gone)) : Bool}:
  Ck.marks_put(Sd.Name.is_eq(n, k), n, k, gone, Y.Marks.has(k, gone), {==}, {==})

def in_put(+n: R.Name(), +gone: Gone(), +k: R.Name(), h: In(gone, k)) -> In(Y.Marks.put(n, gone), k):
  %Equal.sym(Bool, Y.Marks.has(k, Y.Marks.put(n, gone)), Bool.or(Sd.Name.is_eq(n, k), Y.Marks.has(k, gone)), put_is(n, gone, k)) : K.Yes(_)
  %Equal.sym(Bool, Y.Marks.has(k, gone), True{}, h) : K.Yes(Bool.or(Sd.Name.is_eq(n, k), _))
  K.or.t(Sd.Name.is_eq(n, k))

def in_new(+n: R.Name(), +gone: Gone()) -> In(Y.Marks.put(n, gone), n):
  %Equal.sym(Bool, Y.Marks.has(n, Y.Marks.put(n, gone)), Bool.or(Sd.Name.is_eq(n, n), Y.Marks.has(n, gone)), put_is(n, gone, n)) : K.Yes(_)
  %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : K.Yes(Bool.or(_, Y.Marks.has(n, gone)))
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
      -t5 = Sp.Every(Bk.Def, acc, P)
      +t3: Bk.Def = Bk.Def{n, T, v, o}
      -t2 = E.Left.gone(E.Left.go(rest, E.Left{acc, Y.Marks.put(n, gone)}))
      -t4 = Sp.Every(Bk.Def, rest, d4 => Stay<t2, d4, P(d4)>)
      By.bool(E.Def.hits(n, T, v, gone), hit => (-t1 = E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone})); @e2: Sp.Every(Bk.Def, E.Left.ds(t1), P) -> Sp.And<Sp.And<Stay<E.Left.gone(t1), t3, P(t3)>, Sp.Every(Bk.Def, rest, d2 => Stay<E.Left.gone(t1), d2, P(d2)>)>, t5>), e2 => {\{Sp.And: a => b => Sp.And{Sp.And{Stay.out{go_in(rest, acc, Y.Marks.put(n, gone), n, in_new(n, gone))}, a}, b}; \{}} : @x2: Sp.And<t4, t5> -> Sp.And<Sp.And<Stay<t2, t3, P(t3)>, t4>, t5>}(go_cover(rest, acc, Y.Marks.put(n, gone), P, e2)), e2 => cover_in(t3, rest, acc, E.Left.gone(E.Left.go(rest, E.Left{Con{t3, acc}, gone})), P, go_cover(rest, Con{t3, acc}, gone, P, e2)))(e)

def go_le(ds: Defs(), +acc: Defs(), +gone: Gone()) -> K.Yes(Nat.is_le(Len(E.Left.ds(E.Left.go(ds, E.Left{acc, gone}))), Nat.add(Len(ds), Len(acc)))):
  match ds:
    case Nil{}:
      K.le.refl(Len(acc))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool(E.Def.hits(n, T, v, gone), hit => K.Yes(Nat.is_le(Len(E.Left.ds(E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone})))), 1n+Nat.add(Len(rest), Len(acc)))), K.le.succ(Len(E.Left.ds(E.Left.go(rest, E.Left{acc, Y.Marks.put(n, gone)}))), Nat.add(Len(rest), Len(acc)), go_le(rest, acc, Y.Marks.put(n, gone))), (%K.add.succ(Len(rest), Len(acc)) : K.Yes(Nat.is_le(Len(E.Left.ds(E.Left.go(rest, E.Left{Con{Bk.Def{n, T, v, o}, acc}, gone}))), _)); go_le(rest, Con{Bk.Def{n, T, v, o}, acc}, gone)))

# a look at m defs: none went and none has to go, or fewer than m stay
type Look<-y: E.Left, -m: Nat> is Data:
  Look.clean{c: Sp.Every(Bk.Def, E.Left.ds(y), d => Clean(E.Left.gone(y), d))}
  Look.less{lt: K.Yes(Nat.is_lt(Len(E.Left.ds(y)), m))}

def go_look(ds: Defs(), +acc: Defs(), +gone: Gone(), c: Sp.Every(Bk.Def, acc, d => Clean(gone, d))) -> Look<E.Left.go(ds, E.Left{acc, gone}), Nat.add(Len(ds), Len(acc))>:
  match ds:
    case Nil{}:
      Look.clean{c}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool.of(E.Def.hits(n, T, v, gone), hit => Look<E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone})), 1n+Nat.add(Len(rest), Len(acc))>, eh => Look.less{lt_succ(Len(E.Left.ds(E.Left.go(rest, E.Left{acc, Y.Marks.put(n, gone)}))), Nat.add(Len(rest), Len(acc)), go_le(rest, acc, Y.Marks.put(n, gone)))}, eh => (%K.add.succ(Len(rest), Len(acc)) : Look<E.Left.go(rest, E.Left{Con{Bk.Def{n, T, v, o}, acc}, gone}), _>; go_look(rest, Con{Bk.Def{n, T, v, o}, acc}, gone, Sp.And{eh, c})))

def look(+ds: Defs(), +gone: Gone()) -> Look<E.Left.go(ds, E.Left{Nil{}, gone}), Len(ds)>:
  %K.add.zero(Len(ds)) : Look<E.Left.go(ds, E.Left{Nil{}, gone}), _>
  go_look(ds, Nil{}, gone, Unit{})

def fewer(+ds: Defs(), +gone: Gone()) -> K.Yes(Nat.is_le(Len(E.Left.ds(E.Left.go(ds, E.Left{Nil{}, gone}))), Len(ds))):
  %K.add.zero(Len(ds)) : K.Yes(Nat.is_le(Len(E.Left.ds(E.Left.go(ds, E.Left{Nil{}, gone}))), _))
  go_le(ds, Nil{}, gone)

# All looks
# ---------

def AllClean(y: E.Left) -> Data:
  Sp.Every(Bk.Def, E.Left.ds(y), d => Clean(E.Left.gone(y), d))

def clean_done(-y: E.Left, +m: Nat, x: Look<y, m>, no: K.Yes(Nat.is_lt(Len(E.Left.ds(y)), m)) -> K.Yes(False{})) -> AllClean(y):
  match x:
    case Look.clean{c}:
      c
    case Look.less{lt}:
      K.ff(AllClean(y), no(lt))

def more_clean(n: Nat, +m: Nat, +x: E.Left, hm: K.Yes(Nat.is_le(Len(E.Left.ds(x)), m)), hn: K.Yes(Nat.is_le(m, n)), k: Look<x, m>) -> AllClean(E.Left.more(n, m, x)):
  match n:
    case 0n:
      clean_done(x, m, k, lt => By.nat(m, m2 => @hn2: K.Yes(Nat.is_le(m2, 0n)) -> @h: K.Yes(Nat.is_lt(Len(E.Left.ds(x)), m2)) -> K.Yes(False{}), hn2 => h => By.nat(Len(E.Left.ds(x)), a => @h2: K.Yes(Nat.is_lt(a, 0n)) -> K.Yes(False{}), h2 => h2, p2 => h2 => h2)(h), p3 => hn2 => h => hn2)(hn)(lt))
    case 1n++p:
      By.bool.of(Nat.is_eq(Len(E.Left.ds(x)), m), b2 => AllClean(E.Left.then(b2, x, u => E.Left.more(p, Len(E.Left.ds(x)), go.ds(x)))), eb => clean_done(x, m, k, lt2 => lt_eq(Len(E.Left.ds(x)), m, eb, lt2)), eb => more_clean(p, Len(E.Left.ds(x)), go.ds(x), fewer(E.Left.ds(x), E.Left.gone(x)), le_less(Len(E.Left.ds(x)), m, p, hm, eb, hn), look(E.Left.ds(x), E.Left.gone(x))))

def more_in(n: Nat, +m: Nat, +x: E.Left, +k: R.Name(), +h: In(E.Left.gone(x), k)) -> In(E.Left.gone(E.Left.more(n, m, x)), k):
  match n:
    case 0n:
      h
    case 1n++p:
      By.bool(Nat.is_eq(Len(E.Left.ds(x)), m), b => In(E.Left.gone(E.Left.then(b, x, u => E.Left.more(p, Len(E.Left.ds(x)), go.ds(x)))), k), h, more_in(p, Len(E.Left.ds(x)), go.ds(x), k, go_in(E.Left.ds(x), Nil{}, E.Left.gone(x), k, h)))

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
# what is true of each def that stays in the end is true of each def, or its name went
def settle(n: Nat, +m: Nat, +x: E.Left, -Q: (Bk.Def -> Data), e: Sp.Every(Bk.Def, E.Left.ds(E.Left.more(n, m, x)), Q)) -> Sp.Every(Bk.Def, E.Left.ds(x), d => Stay<E.Left.gone(E.Left.more(n, m, x)), d, Q(d)>):
  match n:
    case 0n:
      all_in(E.Left.ds(x), E.Left.gone(x), Q, e)
    case 1n++p:
      By.bool(Nat.is_eq(Len(E.Left.ds(x)), m), b => (-t1 = E.Left.then(b, x, u => E.Left.more(p, Len(E.Left.ds(x)), go.ds(x))); @e2: Sp.Every(Bk.Def, E.Left.ds(t1), Q) -> Sp.Every(Bk.Def, E.Left.ds(x), d2 => Stay<E.Left.gone(t1), d2, Q(d2)>)), e2 => all_in(E.Left.ds(x), E.Left.gone(x), Q, e2), e2 => (+l = Len(E.Left.ds(x)); +y2 = go.ds(x); all_flat(E.Left.ds(x), p, l, y2, Q, So.And.l(Sp.Every(Bk.Def, E.Left.ds(x), d2 => Stay<E.Left.gone(y2), d2, Stay<E.Left.gone(E.Left.more(p, l, y2)), d2, Q(d2)>>), Unit, go_cover(E.Left.ds(x), Nil{}, E.Left.gone(x), d2 => Stay<E.Left.gone(E.Left.more(p, l, y2)), d2, Q(d2)>, settle(p, l, y2, Q, e2))))))(e)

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
  -t1 = E.Left.gone(E.Left.more(l, l, x))
  all_flat(ds, l, l, x, d => Clean(t1, d),
    So.And.l(Sp.Every(Bk.Def, ds, d => Stay<E.Left.gone(x), d, Stay<t1, d, Clean(t1, d)>>), Unit,
      go_cover(ds, Nil{}, g, d => Stay<t1, d, Clean(t1, d)>,
        settle(l, l, x, d => Clean(t1, d), more_clean(l, l, x, fewer(ds, g), K.le.refl(l), look(ds, g))))))

# the names that went from ds with n
def Went(+ds: Defs(), +n: R.Name()) -> Gone():
  E.Left.gone(E.Left.of(ds, n))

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

def apart_put(js: R.Names(), +n: R.Name(), +gone: Gone(), a: R.Apart(js, gone), hn: K.No(Th.Names.has(js, n))) -> R.Apart(js, Y.Marks.put(n, gone)):
  match js a:
    case Nil{} _:
      Unit{}
    case Con{+j, +more} Sp.And{ej, b}:
      +hn2 = hn
      Sp.And{
        (%Equal.sym(Bool, Y.Marks.has(j, Y.Marks.put(n, gone)), Bool.or(Sd.Name.is_eq(n, j), Y.Marks.has(j, gone)), put_is(n, gone, j)) : K.No(_)
          Bo.or.no(Sd.Name.is_eq(n, j), Y.Marks.has(j, gone), Np.name.sym(j, n, K.or.l(Sd.Name.is_eq(j, n), Th.Names.has(more, n), hn2)), ej)),
        apart_put(more, n, gone, b, K.or.r(Sd.Name.is_eq(j, n), Th.Names.has(more, n), hn2))}

type Kept<-ks: R.Names(), -y: E.Left> is Data:
  Kept{a: R.Apart(ks, E.Left.gone(y)), s: Sp.Every(Bk.Def, E.Left.ds(y), d => Safe(ks, d))}

def not_in(b: Bool, +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +ks: R.Names(), +gone: Gone(), +a: R.Apart(ks, gone), s: Safe.if(b, T, v, ks), +eb: {Th.Names.has(ks, n) == b : Bool},
  eh: {E.Def.hits(n, T, v, gone) == True{} : Bool}) -> {b == False{} : Bool}:
  match b s:
    case True{} Sp.And{wT, wv}:
      K.ff({b == False{} : Bool},
        (%eh : {False{} == _ : Bool}
          Equal.sym(Bool, E.Def.hits(n, T, v, gone), False{},
            R.or_no(Y.Marks.has(n, gone), Bool.or(E.Term.hits(T, gone), E.Term.hits(v, gone)), R.every_has(ks, n, j => {Y.Marks.has(j, gone) == False{} : Bool}, a, eb),
              R.or_no(E.Term.hits(T, gone), E.Term.hits(v, gone), R.no_hits(T, ks, gone, a, wT), R.no_hits(v, ks, gone, a, wv))))))
    case False{} _:
      {==}

def kept_step(hit: Bool, +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -rest: Defs(), +acc: Defs(), +gone: Gone(), +ks: R.Names(), +a: R.Apart(ks, gone), +s: Safe(ks, Bk.Def{n, T, v, o}), +sa: Sp.Every(Bk.Def, acc, d => Safe(ks, d)),
  eh: {E.Def.hits(n, T, v, gone) == hit : Bool}, go: @+g: Gone() -> @+ac: Defs() -> R.Apart(ks, g) -> Sp.Every(Bk.Def, ac, d => Safe(ks, d)) -> Kept<ks, E.Left.go(rest, E.Left{ac, g})>) ->
  Kept<ks, E.Left.go(rest, E.Left.if(hit, n, T, v, o, E.Left{acc, gone}))>:
  match hit:
    case True{}:
      go(Y.Marks.put(n, gone), acc, apart_put(ks, n, gone, a, not_in(Th.Names.has(ks, n), n, T, v, ks, gone, a, s, {==}, eh)), sa)
    case False{}:
      go(gone, Con{Bk.Def{n, T, v, o}, acc}, a, Sp.And{s, sa})

def go_kept(ds: Defs(), +acc: Defs(), +gone: Gone(), +ks: R.Names(), a: R.Apart(ks, gone), s: Sp.Every(Bk.Def, ds, d => Safe(ks, d)), sa: Sp.Every(Bk.Def, acc, d => Safe(ks, d))) -> Kept<ks, E.Left.go(ds, E.Left{acc, gone})>:
  match ds s:
    case Nil{} _:
      Kept{a, sa}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} Sp.And{sd, sr}:
      +sr2 = sr
      kept_step(E.Def.hits(n, T, v, gone), n, T, v, o, rest, acc, gone, ks, a, sd, sa, {==}, g => ac => x => y => go_kept(rest, ac, g, ks, x, sr2, y))

def more_kept(n: Nat, +m: Nat, +x: E.Left, +ks: R.Names(), +k: Kept<ks, x>) -> Kept<ks, E.Left.more(n, m, x)>:
  match n:
    case 0n:
      k
    case 1n++p:
      By.bool(Nat.is_eq(Len(E.Left.ds(x)), m), b => Kept<ks, E.Left.then(b, x, u => E.Left.more(p, Len(E.Left.ds(x)), go.ds(x)))>, k, more_kept(p, Len(E.Left.ds(x)), go.ds(x), ks, {\{Kept: a => s => go_kept(E.Left.ds(x), Nil{}, E.Left.gone(x), ks, a, s, Unit{}); \{}} : @k2: Kept<ks, x> -> Kept<ks, go.ds(x)>}(k)))

def apart_empty(js: R.Names()) -> R.Apart(js, Nm.Trie.empty{}):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +more}:
      Sp.And{Ck.marks_empty(j), apart_empty(more)}
