# The five laws of ./lanes_more_words.bend, and its text
# ======================================================
#
# A word of control is as it was, or the turn stores it (stood). Turn.places says which operation stores a word below 64, and ./lanes_words_turn.bend what the word has then.
#
#   LEMMA firsts, stays, high, count, ends   the five laws
#   LEMMA words                              Text of ./lanes_more_words.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nn
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/left.bend as Lf
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/stores_both.bend as Bo
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as Tp
import ../../Machine/proofs/host/more.bend as Mw
import ../../Machine/proofs/host/more_places.bend as Pl
import ../../Link/proofs/state.bend as Lst
import ../../Link/proofs/slide_word.bend as Sw
import ../../Link/proofs/ops_base.bend as Ob
import ../../../shared/roles/proofs/field_go.bend as Fg
import ../../../../Solver/Core/proofs/store_bits.bend as Sb
import ./lanes_state.bend as S
import ./lanes_done_asks.bend as Da
import ./lanes_follows_given.bend as Fv
import ./lanes_hops_asked.bend as Ha
import ./lanes_boots_act.bend as Boa
import ./lanes_slide_law.bend as Sd
import ./lanes_clean_code.bend as Cc
import ./lanes_rest_cells_told.bend as Rct
import ./lanes_ground.bend as E
import ./lanes_known_on.bend as Ko
import ./lanes_inside_like.bend as Il
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_stay.bend as Isy
import ./lanes_inside_stays.bend as Sy
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_owned.bend as Ow
import ./lanes_behind_sees.bend as Be
import ./lanes_words_turn.bend as Wt
import ./lanes_more_whole.bend as Mo
import ./lanes_more_words.bend as Mww

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Keep(+w: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32) -> Data:
  {Me.Read(u, b, i) == Me.Read(w, b, i) : Mu()}

def Run(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  Wt.Ran(Ma.Turn(), 0, 0, vs, w, ws, u)

def Puts(+b: U32, +i: U32, +ts: T.Touches()) -> Data:
  Tp.In(T.Touch{True{}, b, i}, ts)

# Bool
# ----

def or.of(a: Bool, b: Bool, h: Yes(Bool.or(a, b))) -> Gc.Alt(Yes(a), Yes(b)):
  match a h:
    case True{} _:
      Inl{{==}}
    case False{} g:
      Inr{g}

def then.on(p: Bool, q: Bool, h: Yes(Mw.Then(p, q)), e: Yes(p)) -> Yes(q):
  match p h e:
    case True{} g _:
      g
    case False{} _ z:
      K.ff(Yes(q), z)

def both.no(+a: Bool, +b: Bool, +p: {a == True{} : Bool}, +q: {b == False{} : Bool}, e: {a == b : Bool}) -> Empty:
  K.ft(Empty, K.trans3(Bool, True{}, a, b, False{}, Equal.sym(Bool, a, True{}, p), e, q))

def is.no(+a: Bool, +p: {a == True{} : Bool}, +q: {a == False{} : Bool}) -> Empty:
  both.no(a, a, p, q, {==})

# A word is as it was, or the turn stores it
# ------------------------------------------

def made(cs: St.Stores(), +ts: T.Touches(), h: Il.Made(cs, ts)) -> Bo.Made(cs, ts):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{_, _, _}, rest} Tuple{a, r}:
      (a, made(rest, ts, r))

def stood.of(+ts: T.Touches(), +w: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, h: Il.Wrote(w, ts, u)) -> Gc.Alt(Keep(w, u, b, i), Puts(b, i, ts)):
  (+cs, (+e, (+th, +m))) = h
  Sy.stays.if(St.Not(cs, b, i), cs, ts, w, u, b, i, {==}, e, th, made(cs, ts, m))

# LEMMA
def stood(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +run: Run(vs, w, ws, u), +b: U32, +i: U32) -> Gc.Alt(Keep(w, u, b, i), Puts(b, i, Be.Touched(vs, w))):
  stood.of(Be.Touched(vs, w), w, u, b, i, Il.stores(Ma.Turn(), vs, w, Me.St{ws, u}, run))

def place.at(ts: T.Touches(), +t: T.Touch, +ws: Vs(), g: Tp.In(t, ts), +h: Yes(Pl.Places(ts, ws))) -> Yes(Pl.Place.one(t, ws)):
  match ts g:
    case Nil{} e:
      Empty.absurd(Yes(Pl.Place.one(t, ws)), e)
    case Con{+x, +rest} Inl{e}:
      K.and.l(Pl.Place.one(t, ws), Pl.Places(rest, ws), (%Equal.sym(T.Touch, t, x, e) : Yes(Pl.Place.one(_, ws) && Pl.Places(rest, ws)); h))
    case Con{+x, +rest} Inr{g1}:
      place.at(rest, t, ws, g1, K.and.r(Pl.Place.one(x, ws), Pl.Places(rest, ws), h))

# What set leaves
# ---------------

def Two(+ws: Vs(), +u: Mm.Buffers, +k: U32) -> Data:
  Gc.And({Me.Read(u, 0, k) == Mw.Var(ws, Ma.XL()) : Mu()}, {Me.Read(u, 0, U32.add(k, 1)) == Mw.Var(ws, Ma.XHi()) : Mu()})

def Shifted(+r: U32, +k: U32) -> Data:
  {Me.Bin.eval(Sh.Bin.shl{}, r, 1) == Some{k} : Mu()}

def Apart(+k: U32) -> Data:
  {U32.is_eq(k, U32.add(k, 1)) == False{} : Bool}

def low.two(+ws: Vs(), +u: Mm.Buffers, +k: U32, +x: U32, +n: Apart(k), +e: {Mw.Var(ws, Ma.XL()) == Some{x} : Mu()}, h: Wt.Low(u, 0, k, x)) -> {Me.Read(u, 0, k) == Mw.Var(ws, Ma.XL()) : Mu()}:
  match h:
    case Inl{a}:
      Empty.absurd({Me.Read(u, 0, k) == Mw.Var(ws, Ma.XL()) : Mu()}, is.no(U32.is_eq(k, U32.add(k, 1)), a, n))
    case Inr{a}:
      Equal.trans(Mu(), Me.Read(u, 0, k), Some{x}, Mw.Var(ws, Ma.XL()), a, Equal.sym(Mu(), Mw.Var(ws, Ma.XL()), Some{x}, e))

def two.has(+ws: Vs(), +u: Mm.Buffers, +k: U32, +n: Apart(k), h: Wt.Has(ws, u, 0, k, Ma.XL(), Ma.XHi())) -> Two(ws, u, k):
  (+x1, (+x2, ((+e1, +e2), (+lo, +hi)))) = h
  (low.two(ws, u, k, x1, n, e1, lo), Equal.trans(Mu(), Me.Read(u, 0, U32.add(k, 1)), Some{x2}, Mw.Var(ws, Ma.XHi()), hi, Equal.sym(Mu(), Mw.Var(ws, Ma.XHi()), Some{x2}, e2)))

def At.place(+ws: Vs(), +r: U32) -> Mu():
  Maybe.bind(&2, U32, U32, Mw.Var(ws, r), x => Maybe.bind(&2, U32, U32, Some{1}, y => Me.Bin.eval(Sh.Bin.shl{}, x, y)))

def two.at(+ws: Vs(), +u: Mm.Buffers, +r: U32, +k: U32, +n: Apart(k), +s: Shifted(r, k), +pd: {Mw.Var(ws, Ma.PD()) == Some{r} : Mu()}, h: Wt.Set.gives(ws, u)) -> Two(ws, u, k):
  (+j, (+e, +g)) = h
  +f = {(%pd : {Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Some{1}, y => Me.Bin.eval(Sh.Bin.shl{}, x, y))) == Some{j} : Mu()}; e) : {Me.Bin.eval(Sh.Bin.shl{}, r, 1) == Some{j} : Mu()}}
  +q = {K.some.inj(U32, j, k, Equal.trans(Mu(), Some{j}, Me.Bin.eval(Sh.Bin.shl{}, r, 1), Some{k}, Equal.sym(Mu(), Me.Bin.eval(Sh.Bin.shl{}, r, 1), Some{j}, f), s)) : {j == k : U32}}
  two.has(ws, u, k, n, (%q : Wt.Has(ws, u, 0, _, Ma.XL(), Ma.XHi()); g))

# the turn sets the register r
def Sets.it(+ws: Vs(), +r: U32) -> Bool:
  Mw.Is(Mw.Var(ws, Ma.PD()), r) && Mw.Op.is(ws, Ma.Op.set{})

def named(+ws: Vs(), +r: U32, +h: Yes(Sets.it(ws, r))) -> {Mw.Var(ws, Ma.PD()) == Some{r} : Mu()}:
  Fv.is.at(Mw.Var(ws, Ma.PD()), r, K.and.l(Mw.Is(Mw.Var(ws, Ma.PD()), r), Mw.Op.is(ws, Ma.Op.set{}), h))

def sets(+ws: Vs(), +r: U32, +h: Yes(Sets.it(ws, r))) -> Yes(Mw.Op.is(ws, Ma.Op.set{})):
  K.and.r(Mw.Is(Mw.Var(ws, Ma.PD()), r), Mw.Op.is(ws, Ma.Op.set{}), h)

# LEMMA
def two(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +run: Run(vs, w, ws, u), +r: U32, +k: U32, +n: Apart(k), +s: Shifted(r, k), +h: Yes(Sets.it(ws, r))) -> Two(ws, u, k):
  two.at(ws, u, r, k, n, s, named(ws, r, h), Wt.set(vs, w, ws, u, run, sets(ws, r, h)))

# Site, for a helper and for the first lane
# -----------------------------------------

def Front(+vs: Vs(), +ws: Vs(), +ts: T.Touches()) -> Bool:
  (Mw.Low(ts) && Mw.Host(ws)) && Mw.Marks(vs, ws)

def First.part(+q: Ck.Rule, +s: S.Space, +ws: Vs(), +ts: T.Touches()) -> Bool:
  Mw.Frames(q, ws) && Mw.Counts(Ha.Count(s), ts, ws)

# what a helper has
def Helped(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  Gc.And(Run(vs, w, ws, u), Gc.And(Yes(Ls.Touches.may(Gr.U(two), Be.Touched(vs, w))), Gc.And(Yes(Mw.First(Be.Touched(vs, w))), Gc.And(Yes(Mw.Sets(ws, w)), Yes(Pl.Places(Be.Touched(vs, w), ws))))))

# what the first lane has
def Led(+s: S.Space, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  Gc.And(Run(vs, w, ws, u), Gc.And(Yes(Mw.Counts(Ha.Count(s), Be.Touched(vs, w), ws)), Gc.And(Yes(Mw.Ends(ws, w)), Gc.And(Yes(Pl.Places(Be.Touched(vs, w), ws)), Gc.And(Yes(Pl.Aims(Ha.Count(s), Be.Touched(vs, w), ws)), Yes(Pl.Pages(ws, w)))))))

def helped(+p: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Mww.Site(1n+p, two, q, s, vs, w, ws, u)) -> Helped(two, vs, w, ws, u):
  (+run, (+lo, (_, (+mo, +pl)))) = h
  +ts = {Be.Touched(vs, w) : T.Touches()}
  +FS = {Mw.First(ts) && Mw.Sets(ws, w) : Bool}
  +b = {K.and.l(FS, True{}, K.and.r(First.part(q, s, ws, ts), FS && True{}, K.and.r(Front(vs, ws, ts), First.part(q, s, ws, ts) && (FS && True{}), mo))) : Yes(FS)}
  (run, (lo, (K.and.l(Mw.First(ts), Mw.Sets(ws, w), b), (K.and.r(Mw.First(ts), Mw.Sets(ws, w), b), K.and.l(Pl.Places(ts, ws), True{}, pl)))))

def led(+two: Nat, +q: Ck.Rule, +s: S.Space, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Mww.Site(0n, two, q, s, vs, w, ws, u)) -> Led(s, vs, w, ws, u):
  (+run, (_, (_, (+mo, +pl)))) = h
  +ts = {Be.Touched(vs, w) : T.Touches()}
  +b = {K.and.r(Front(vs, ws, ts), First.part(q, s, ws, ts) && Mw.Ends(ws, w), mo) : Yes(First.part(q, s, ws, ts) && Mw.Ends(ws, w))}
  +A = {Pl.Aims(Ha.Count(s), ts, ws) : Bool}
  +c = {K.and.r(Pl.Places(ts, ws), A && Pl.Pages(ws, w), pl) : Yes(A && Pl.Pages(ws, w))}
  (run, (K.and.r(Mw.Frames(q, ws), Mw.Counts(Ha.Count(s), ts, ws), K.and.l(First.part(q, s, ws, ts), Mw.Ends(ws, w), b)), (K.and.r(First.part(q, s, ws, ts), Mw.Ends(ws, w), b), (K.and.l(Pl.Places(ts, ws), A && Pl.Pages(ws, w), pl), (K.and.l(A, Pl.Pages(ws, w), c), K.and.r(A, Pl.Pages(ws, w), c))))))

def hosted(+l: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Mww.Site(l, two, q, s, vs, w, ws, u)) -> Gc.And(Run(vs, w, ws, u), Gc.And(Yes(Mw.Host(ws)), Yes(Pl.Places(Be.Touched(vs, w), ws)))):
  (+run, (_, (_, (+mo, +pl)))) = h
  +ts = {Be.Touched(vs, w) : T.Touches()}
  +B = {First.part(q, s, ws, ts) && (Mw.Then(Ha.Helper(l), Mw.First(ts) && Mw.Sets(ws, w)) && Mw.Then(Bool.not(Ha.Helper(l)), Mw.Ends(ws, w))) : Bool}
  (run, (K.and.r(Mw.Low(ts), Mw.Host(ws), K.and.l(Mw.Low(ts) && Mw.Host(ws), Mw.Marks(vs, ws), K.and.l(Front(vs, ws, ts), B, mo))), K.and.l(Pl.Places(ts, ws), Mw.Then(Bool.not(Ha.Helper(l)), Pl.Aims(Ha.Count(s), ts, ws) && Pl.Pages(ws, w)), pl)))

# LEMMA firsts
# ------------

def half.up(n: Nat, +i: U32, +e: {U32.to_nat(i) == n : Nat}, +a: {U32.is_eq(i, 0) == False{} : Bool}, +b: {U32.is_eq(i, 1) == False{} : Bool}) -> Gc.Le(1n, Q.half(n)):
  match n:
    case 0n:
      K.ft(Gc.Le(1n, 0n), (%Equal.trans(U32, i, U32.from_nat(U32.to_nat(i)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, Nn.from.to(i)), Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(i), 0n, e)) : {U32.is_eq(_, 0) == False{} : Bool}; a))
    case 1n:
      K.ft(Gc.Le(1n, 0n), (%Equal.trans(U32, i, U32.from_nat(U32.to_nat(i)), 1, Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, Nn.from.to(i)), Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(i), 1n, e)) : {U32.is_eq(_, 1) == False{} : Bool}; b))
    case 2n+m:
      K.le.add(1n, Q.half(m))

def half.one(+i: U32, +a: {U32.is_eq(i, 0) == False{} : Bool}, +b: {U32.is_eq(i, 1) == False{} : Bool}) -> Gc.Le(1n, Mz.Word.of(i)):
  %Equal.sym(Nat, Mz.Word.of(i), Q.half(U32.to_nat(i)), Rct.half.is(i)) : Gc.Le(1n, _)
  half.up(U32.to_nat(i), i, {==}, a, b)

def First.at(+b: U32, +i: U32) -> Data:
  Gc.Alt({U32.is_eq(b, 1) == False{} : Bool}, Gc.Le(1n, Mz.Word.of(i)))

def first.if(c: Bool, +b: U32, +i: U32, +e: {U32.is_eq(b, 1) == c : Bool}, x: {(c && U32.is_eq(i, 0)) == False{} : Bool}, y: {(c && U32.is_eq(i, 1)) == False{} : Bool}) -> First.at(b, i):
  match c x y:
    case False{} _ _:
      Inl{e}
    case True{} +a +d:
      Inr{half.one(i, a, d)}

def or.no(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> Gc.And({a == False{} : Bool}, {b == False{} : Bool}):
  match a h:
    case True{} z:
      K.ft(Gc.And({True{} == False{} : Bool}, {b == False{} : Bool}), z)
    case False{} g:
      ({==}, g)

def first.touch(t: T.Touch, x: {Mw.Stores.one(t, 0) == False{} : Bool}, y: {Mw.Stores.one(t, 1) == False{} : Bool}) -> Ow.First.one(t):
  match t x y:
    case T.Touch{True{}, +b, +i} +a +d:
      first.if(U32.is_eq(b, 1), b, i, {==}, a, d)
    case T.Touch{False{}, _, _} _ _:
      Unit{}

def first.con(+t: T.Touch, +rest: T.Touches(), x: Gc.And({Mw.Stores.one(t, 0) == False{} : Bool}, {Mw.Stores(rest, 0) == False{} : Bool}), y: Gc.And({Mw.Stores.one(t, 1) == False{} : Bool}, {Mw.Stores(rest, 1) == False{} : Bool}), k: {Mw.Stores(rest, 0) == False{} : Bool} -> {Mw.Stores(rest, 1) == False{} : Bool} -> Ow.First.all(rest)) -> Ow.First.all(Con{t, rest}):
  match x y:
    case Tuple{a, b} Tuple{c, d}:
      (first.touch(t, a, c), k(b, d))

def first.all(ts: T.Touches(), x: {Mw.Stores(ts, 0) == False{} : Bool}, y: {Mw.Stores(ts, 1) == False{} : Bool}) -> Ow.First.all(ts):
  match ts x y:
    case Nil{} _ _:
      Unit{}
    case Con{+t, +rest} a b:
      first.con(t, rest, or.no(Mw.Stores.one(t, 0), Mw.Stores(rest, 0), a), or.no(Mw.Stores.one(t, 1), Mw.Stores(rest, 1), b), c => d => first.all(rest, c, d))

def firsts.of(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Helped(two, vs, w, ws, u)) -> Ow.First.all(Be.Touched(vs, w)):
  (_, (_, (+f, _))) = h
  +ts = {Be.Touched(vs, w) : T.Touches()}
  +a = {Bool.not(Mw.Stores(ts, 0)) : Bool}
  +b = {Bool.not(Mw.Stores(ts, 1)) : Bool}
  first.all(ts, K.not.t(Mw.Stores(ts, 0), K.and.l(a, b, f)), K.not.t(Mw.Stores(ts, 1), K.and.r(a, b, f)))

def firsts.at(l: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Mww.Site(l, two, q, s, vs, w, ws, u)) -> Ow.Firsts(l, Be.Touched(vs, w)):
  match l h:
    case 0n _:
      Unit{}
    case 1n+(+p) g:
      firsts.of(two, vs, w, ws, u, helped(p, two, q, s, vs, w, ws, u, g))

# LEMMA
def firsts() -> Mww.Firsts.law():
  +l => +two => +q => +s => +vs => +w => +ws => +u => +h =>
    firsts.at(l, two, q, s, vs, w, ws, u, h)
