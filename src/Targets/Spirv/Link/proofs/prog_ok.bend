import Base
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Do
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../Machine/impl.bend as Ma
import ../../../../Shared/proofs/lin.bend as Li
import ../../Code/impl.bend as Cd
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/place_names.bend as Pn
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./rel.bend as Re
import ./nums.bend as Nu

# Program.code unpacking and Places.distinct <-> DistinctKeys
# ===========================================================
#
# 1. Bidirectional bridge between Lk.Places.distinct and Nu.DistinctKeys.
# 2. Structural bounds on Lk.Bodies.top (top >= 8, top >= each body's locals, and N.fits(24n, top)).
# 3. Unpacking Lk.Bodies.code, Lk.Program.code.with, Lk.Program.code.box, and Lk.Program.code == Some{code}.

# 1. Bidirectional bridge: Lk.Places.distinct <-> Nu.DistinctKeys
# -----------------------------------------------------------------------------

def is_none.unit.t(m: Maybe<&2, Unit>, h: {Maybe.is_none(&2, Unit, m) == True{} : Bool}) -> {m == None{} : Maybe<&2, Unit>}:
  match m h:
    case None{} _:
      {==}
    case Some{u} hf:
      K.ff({Some{u} == None{} : Maybe<&2, Unit>}, hf)

def key.ne.of.some.none(+k: Re.Bs(), +j: Re.Bs(), +t: Nm.Trie<Unit>,
  +hs: {Nm.Trie.get(Unit, k, t) == Some{Unit{}} : Maybe<&2, Unit>},
  +hn: {Nm.Trie.get(Unit, j, t) == None{} : Maybe<&2, Unit>}) -> {Sd.Name.is_eq(k, j) == False{} : Bool}:
  Nmp.name.ne(k, j, eq =>
    K.none.some(Unit, Empty, Unit{},
      Equal.trans(Maybe<&2, Unit>, None{}, Nm.Trie.get(Unit, k, t), Some{Unit{}},
        Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t), None{},
          (%Equal.sym(Re.Bs(), k, j, eq) : {Nm.Trie.get(Unit, _, t) == None{} : Maybe<&2, Unit>}; hn)),
        hs)))

# If k is already in t and Places.distinct(bs, t) == True, then k is absent from bs
def places.distinct.absent(bs: List<&2, Cd.Body>, +t: Nm.Trie<Unit>, +k: Re.Bs(),
  +hs: {Nm.Trie.get(Unit, k, t) == Some{Unit{}} : Maybe<&2, Unit>},
  +hd: {Lk.Places.distinct(bs, t) == True{} : Bool}) -> Nu.KeyAbsent(bs, k):
  match bs hd:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{+f, _, _, _}, +rest} hd0:
      +j = Lk.Fn.key(f)
      +t1 = Nm.Trie.set(Unit, j, Some{Unit{}}, t)
      +hn0 = Boo.and.then.l(Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, j, t)), Lk.Places.distinct(rest, t1), hd0)
      +hd_r = Boo.and.then.r(Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, j, t)), Lk.Places.distinct(rest, t1), hd0)
      +hne = key.ne.of.some.none(k, j, t, hs, is_none.unit.t(Nm.Trie.get(Unit, j, t), hn0))
      +hs1 = Equal.trans(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t1), Nm.Trie.get(Unit, k, t), Some{Unit{}},
        Nmp.get.other(Unit, k, j, Some{Unit{}}, t, hne), hs)
      (hne, places.distinct.absent(rest, t1, k, hs1, hd_r))

def places.distinct.to.keys.go(bs: List<&2, Cd.Body>, +t: Nm.Trie<Unit>,
  +hd: {Lk.Places.distinct(bs, t) == True{} : Bool}) -> Nu.DistinctKeys(bs):
  match bs hd:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{+f, _, _, _}, +rest} hd0:
      +k = Lk.Fn.key(f)
      +t1 = Nm.Trie.set(Unit, k, Some{Unit{}}, t)
      +hd_r = Boo.and.then.r(Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, k, t)), Lk.Places.distinct(rest, t1), hd0)
      +hs1 = Nmp.get.same(Unit, k, Some{Unit{}}, t)
      (places.distinct.absent(rest, t1, k, hs1, hd_r), places.distinct.to.keys.go(rest, t1, hd_r))

# LAW: Places.distinct(bs, empty) == True implies Nu.DistinctKeys(bs)
def places.distinct.to.keys(bs: List<&2, Cd.Body>,
  h: {Lk.Places.distinct(bs, Nm.Trie.empty{}) == True{} : Bool}) -> Nu.DistinctKeys(bs):
  places.distinct.to.keys.go(bs, Nm.Trie.empty{}, h)

# Every body's Fn.key in bs maps to None in t
def AllNone(bs: List<&2, Cd.Body>, +t: Nm.Trie<Unit>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, _, _}, rest}:
      K.P2({Nm.Trie.get(Unit, Lk.Fn.key(f), t) == None{} : Maybe<&2, Unit>}, AllNone(rest, t))

def all_none.empty(bs: List<&2, Cd.Body>) -> AllNone(bs, Nm.Trie.empty{}):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{_, _, _, _}, rest}:
      ({==}, all_none.empty(rest))

def all_none.set(bs: List<&2, Cd.Body>, +t: Nm.Trie<Unit>, +k: Re.Bs(), +v: Maybe<&2, Unit>,
  ha: Nu.KeyAbsent(bs, k), hn: AllNone(bs, t)) -> AllNone(bs, Nm.Trie.set(Unit, k, v, t)):
  match bs ha hn:
    case Nil{} _ _:
      Unit{}
    case Con{Cd.Body{+f, _, _, _}, +rest} Tuple{+hne, ha_r} Tuple{+hn0, hn_r}:
      (Equal.trans(Maybe<&2, Unit>, Nm.Trie.get(Unit, Lk.Fn.key(f), Nm.Trie.set(Unit, k, v, t)),
         Nm.Trie.get(Unit, Lk.Fn.key(f), t), None{},
         Nmp.get.other(Unit, Lk.Fn.key(f), k, v, t, Nmp.name.sym(k, Lk.Fn.key(f), hne)), hn0),
       all_none.set(rest, t, k, v, ha_r, hn_r))

def keys.to.places.distinct.go(bs: List<&2, Cd.Body>, +t: Nm.Trie<Unit>,
  hd: Nu.DistinctKeys(bs), hn: AllNone(bs, t)) -> {Lk.Places.distinct(bs, t) == True{} : Bool}:
  match bs hd hn:
    case Nil{} _ _:
      {==}
    case Con{Cd.Body{+f, _, _, _}, +rest} Tuple{habs, hd_r} Tuple{+hn0, hn_r}:
      +k = Lk.Fn.key(f)
      +t1 = Nm.Trie.set(Unit, k, Some{Unit{}}, t)
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t), None{}, hn0) :
        {Ct.And.then(Maybe.is_none(&2, Unit, _), u => Lk.Places.distinct(rest, t1)) == True{} : Bool}
      keys.to.places.distinct.go(rest, t1, hd_r, all_none.set(rest, t, k, Some{Unit{}}, habs, hn_r))

# LAW: Nu.DistinctKeys(bs) implies Places.distinct(bs, empty) == True
def keys.to.places.distinct(+bs: List<&2, Cd.Body>, h: Nu.DistinctKeys(bs)) ->
  {Lk.Places.distinct(bs, Nm.Trie.empty{}) == True{} : Bool}:
  keys.to.places.distinct.go(bs, Nm.Trie.empty{}, h, all_none.empty(bs))

# 2. Structural bounds on Lk.Bodies.top and 24-bit Cap
# ----------------------------------------------------

def nat.le.max.l(a: Nat, b: Nat) -> Li.Le(a, Nat.max(a, b)):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.le.refl(a)
    case 1n+p 1n+q:
      nat.le.max.l(p, q)

def nat.le.max.r(a: Nat, b: Nat) -> Li.Le(b, Nat.max(a, b)):
  match a b:
    case 0n _:
      K.le.refl(b)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.le.max.r(p, q)

# LAW: Bodies.top(bs, m) >= m
def bodies.top.ge(bs: List<&2, Cd.Body>, +m: Nat) -> Li.Le(m, Lk.Bodies.top(bs, m)):
  match bs:
    case Nil{}:
      K.le.refl(m)
    case Con{Cd.Body{_, +k, _, _}, +rest}:
      K.le.trans(m, Nat.max(k, m), Lk.Bodies.top(rest, Nat.max(k, m)),
        nat.le.max.r(k, m), bodies.top.ge(rest, Nat.max(k, m)))

# Every body in bs has locals <= top
def BodiesLocalsLe(bs: List<&2, Cd.Body>, +top: Nat) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, k, _, _}, rest}:
      K.P2(Li.Le(k, top), BodiesLocalsLe(rest, top))

# LAW: every body in bs has locals <= Bodies.top(bs, m)
def bodies.top.locals(bs: List<&2, Cd.Body>, +m: Nat) -> BodiesLocalsLe(bs, Lk.Bodies.top(bs, m)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{_, +k, _, _}, +rest}:
      (K.le.trans(k, Nat.max(k, m), Lk.Bodies.top(rest, Nat.max(k, m)),
         nat.le.max.l(k, m), bodies.top.ge(rest, Nat.max(k, m))),
       bodies.top.locals(rest, Nat.max(k, m)))

# 24-bit U32 -> N.fits(24n, U32.to_nat(x)) without unary Nat unfolding
def bits.of(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

def Pad24(w: Word(24n)) -> Word(32n):
  W.cat(24n, 8n, w, Word.zero(8n))

def lt.one.fin(b: Bool, c: Cmp, +w: Word(7n), hge: {Cmp.is_ge(c) == True{} : Bool},
  h: {Cmp.is_lt(Word.cmp.fin(b, True{}, c)) == True{} : Bool}) ->
  K.P2({b == False{} : Bool}, {c == EQ{} : Cmp}):
  match b c hge h:
    case _ LT{} hge0 _:
      K.ff(K.P2({b == False{} : Bool}, {LT{} == EQ{} : Cmp}), hge0)
    case _ GT{} _ h0:
      K.ff(K.P2({b == False{} : Bool}, {GT{} == EQ{} : Cmp}), h0)
    case False{} EQ{} _ _:
      ({==}, {==})
    case True{} EQ{} _ h0:
      K.ff(K.P2({True{} == False{} : Bool}, {EQ{} == EQ{} : Cmp}), h0)

def lt.one8.of(+b: Bool, +t: Word(7n), p: K.P2({b == False{} : Bool}, {Word.cmp(7n, t, Word.zero(7n)) == EQ{} : Cmp})) ->
  {WCon{b, t} == Word.zero(8n) : Word(8n)}:
  (eb, ec) = p
  W.con2.eq(7n, b, False{}, t, Word.zero(7n), eb, W.eq.word(7n, t, Word.zero(7n), ec))

def lt.one8(w: Word(8n), h: {Cmp.is_lt(Word.cmp(8n, w, WCon{True{}, Word.zero(7n)})) == True{} : Bool}) ->
  {w == Word.zero(8n) : Word(8n)}:
  match w h:
    case WCon{+b, +t} h0:
      lt.one8.of(b, t, lt.one.fin(b, Word.cmp(7n, t, Word.zero(7n)), t, U321.ge.zero(7n, t), h0))

def seq.lt.hi(c: Cmp, d: Cmp, hd: {Cmp.is_ge(d) == True{} : Bool}, h: {Cmp.is_lt(W.seq(c, d)) == True{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match c d hd h:
    case LT{} _ _ _:
      {==}
    case GT{} _ _ h0:
      K.ff({False{} == True{} : Bool}, h0)
    case EQ{} LT{} hd0 _:
      K.ff({False{} == True{} : Bool}, hd0)
    case EQ{} EQ{} _ h0:
      K.ff({False{} == True{} : Bool}, h0)
    case EQ{} GT{} _ h0:
      K.ff({False{} == True{} : Bool}, h0)

def lt24.pad(x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {x == U32{Pad24(Sd.Word.low(24n, 8n, bits.of(x)))} : U32}:
  match x:
    case U32{+w}:
      +lo = Sd.Word.low(24n, 8n, w)
      +hi = Sd.Word.high(24n, 8n, w)
      +ew = W.cat.eta(24n, 8n, w)
      +h1 : {Cmp.is_lt(Word.cmp(32n, W.cat(24n, 8n, lo, hi), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}))) == True{} : Bool} =
        (%Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, ew) : {Cmp.is_lt(Word.cmp(32n, _, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}))) == True{} : Bool}; h)
      +h2 : {Cmp.is_lt(W.seq(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, lo, Word.zero(24n)))) == True{} : Bool} =
        (%W.cmp.cat(24n, 8n, lo, Word.zero(24n), hi, WCon{True{}, Word.zero(7n)}) : {Cmp.is_lt(_) == True{} : Bool}; h1)
      +ehi = lt.one8(hi, seq.lt.hi(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, lo, Word.zero(24n)), U321.ge.zero(24n, lo), h2))
      Equal.cong(Word(32n), U32, v => U32{v}, w, Pad24(lo),
        Equal.trans(Word(32n), w, W.cat(24n, 8n, lo, hi), W.cat(24n, 8n, lo, Word.zero(8n)),
          Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, ew),
          Equal.cong(Word(8n), Word(32n), v => W.cat(24n, 8n, lo, v), hi, Word.zero(8n), ehi)))

def pad24.fits(+w: Word(24n)) -> {N.fits(24n, U32.to_nat(U32{Pad24(w)})) == True{} : Bool}:
  %W.pad.cat(24n, 8n, w) : {N.fits(24n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(24n, 8n, w)), N.to(24n, w), N.to.pad(24n, 8n, w)) : {N.fits(24n, _) == True{} : Bool}
  Do.fits.to(24n, w)

# LAW: x < 2^24 implies N.fits(24n, U32.to_nat(x)) == True
def lt24.fits(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {N.fits(24n, U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(U32, x, U32{Pad24(Sd.Word.low(24n, 8n, bits.of(x)))}, lt24.pad(x, h)) : {N.fits(24n, U32.to_nat(_)) == True{} : Bool}
  pad24.fits(Sd.Word.low(24n, 8n, bits.of(x)))

def Cap(+most: U32) -> U32:
  Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)

def cap.lt24.if(b: Bool, +most: U32, e: {U32.is_lt(most, 16777216) == b : Bool}) ->
  {U32.is_lt(Bool.pick(U32, b, most, 16777215), 16777216) == True{} : Bool}:
  match b e:
    case True{} ht:
      ht
    case False{} _:
      {==}

# LAW: Cap(most) < 2^24 for every U32 most
def cap.lt24(+most: U32) -> {U32.is_lt(Cap(most), 16777216) == True{} : Bool}:
  cap.lt24.if(U32.is_lt(most, 16777216), most, {==})

def nat.not.lt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> Li.Le(b, a):
  match a b h:
    case _ 0n _:
      {==}
    case 0n 1n+q hf:
      K.ft(Li.Le(1n+q, 0n), hf)
    case 1n+p 1n++q h0:
      nat.not.lt.le(p, q, h0)

def cap.le.most.if(b: Bool, +most: U32, +lo: U32, +hi: U32,
  +hlt: {U32.is_lt(lo, hi) == True{} : Bool},
  e: {U32.is_lt(most, hi) == b : Bool}) ->
  Li.Le(U32.to_nat(Bool.pick(U32, b, most, lo)), U32.to_nat(most)):
  match b e:
    case True{} _:
      K.le.refl(U32.to_nat(most))
    case False{} hf:
      +hnf : {Nat.is_lt(U32.to_nat(most), U32.to_nat(hi)) == False{} : Bool} =
        (%Na.lt.to(most, hi) : {_ == False{} : Bool}; hf)
      +hge : Li.Le(U32.to_nat(hi), U32.to_nat(most)) = nat.not.lt.le(U32.to_nat(most), U32.to_nat(hi), hnf)
      K.le.trans(U32.to_nat(lo), U32.to_nat(hi), U32.to_nat(most),
        K.lt.weak(U32.to_nat(lo), U32.to_nat(hi), Nu.u32.lt.to_nat(lo, hi, hlt)), hge)

def cap.le.most.gen(+most: U32, +lo: U32, +hi: U32, hlt: {U32.is_lt(lo, hi) == True{} : Bool}) ->
  Li.Le(U32.to_nat(Bool.pick(U32, U32.is_lt(most, hi), most, lo)), U32.to_nat(most)):
  cap.le.most.if(U32.is_lt(most, hi), most, lo, hi, hlt, {==})

# LAW: Cap(most) <= most for every U32 most
def cap.le.most(+most: U32) -> Li.Le(U32.to_nat(Cap(most)), U32.to_nat(most)):
  cap.le.most.gen(most, 16777215, 16777216, {==})

# LAW: top <= Cap(most) implies N.fits(24n, top) == True
def top.fits24(+top: Nat, +most: U32, +hle: Li.Le(top, U32.to_nat(Cap(most)))) -> {N.fits(24n, top) == True{} : Bool}:
  N.fits.le(24n, top, U32.to_nat(Cap(most)), hle, lt24.fits(Cap(most), cap.lt24(most)))

# 3. Unpacking Lk.Bodies.code, Lk.Program.code.with, Lk.Program.code.box, Lk.Program.code
# ---------------------------------------------------------------------------------------

def pick.some.none(-A: Data, cond: Bool, +v: A, +y: A,
  h: {Bool.pick(Maybe<&2, A>, cond, Some{v}, None{}) == Some{y} : Maybe<&2, A>}) ->
  K.P2({cond == True{} : Bool}, {y == v : A}):
  match cond h:
    case True{} h0:
      ({==}, Equal.sym(A, v, y, K.some.inj(A, v, y, h0)))
    case False{} hf:
      K.none.some(A, K.P2({False{} == True{} : Bool}, {y == v : A}), y, hf)

def maybe.bind.some(-A: Data, -B: Data, x: Maybe<&2, A>, -f: A -> Maybe<&2, B>, +y: B,
  h: {Maybe.bind(&2, A, B, x, f) == Some{y} : Maybe<&2, B>}) ->
  Sigma<&2, &2, A, a => K.P2({x == Some{a} : Maybe<&2, A>}, {f(a) == Some{y} : Maybe<&2, B>})>:
  match x h:
    case None{} hf:
      K.none.some(B, Sigma<&2, &2, A, a => K.P2({None{} == Some{a} : Maybe<&2, A>}, {f(a) == Some{y} : Maybe<&2, B>})>, y, hf)
    case Some{a} h0:
      (a, ({==}, h0))

# The fused traversal rejects precisely the names rejected by Places.distinct.
def unique.step(fresh: Bool, -ok: Bool, -q: Maybe<&2, Pl.Places>, -ps: Pl.Places,
  h: {q == Bool.pick(Maybe<&2, Pl.Places>, ok, Some{ps}, None{}) : Maybe<&2, Pl.Places>}) ->
  {Ct.If(~Maybe<&2, Pl.Places>, fresh, u => q, u => None{}) ==
   Bool.pick(Maybe<&2, Pl.Places>, Ct.And.then(fresh, u => ok), Some{ps}, None{}) : Maybe<&2, Pl.Places>}:
  match fresh:
    case True{}: h
    case False{}: {==}

def bodies.unique(bs: List<&2, Cd.Body>, +p: Pl.Places, +t: Nm.Trie<Unit>, +h: Pn.Domain<p, t>) ->
  {Lk.Bodies.unique(bs, p) == Bool.pick(Maybe<&2, Pl.Places>, Lk.Places.distinct(bs, t),
    Some{Pl.Places.adds(Lk.Bodies.parts(bs), p)}, None{}) : Maybe<&2, Pl.Places>}:
  match bs:
    case Nil{}: {==}
    case Con{Cd.Body{+f, _, +n, _}, +rest}:
      +k = Lk.Fn.key(f)
      +q = Pl.Places.add(p, k, n)
      +s = Nm.Trie.set(Unit, k, Some{Unit{}}, t)
      +placed = Pl.Places.adds(Lk.Bodies.parts(rest), q)
      %Pn.domain.same(p, t, k, h) :
        {Ct.If(~Maybe<&2, Pl.Places>, Maybe.is_none(&2, Nat, Pl.Places.slot(p, k)), u => Lk.Bodies.unique(rest, q), u => None{}) ==
         Bool.pick(Maybe<&2, Pl.Places>, Ct.And.then(_, u => Lk.Places.distinct(rest, s)), Some{placed}, None{}) : Maybe<&2, Pl.Places>}
      unique.step(Maybe.is_none(&2, Nat, Pl.Places.slot(p, k)), Lk.Places.distinct(rest, s), Lk.Bodies.unique(rest, q), placed,
        bodies.unique(rest, q, s, Pn.Domain.add{p, t, k, n, h, {==}, {==}}))

# Check the same three conditions as the separate passes, with label work last.
def code.order(distinct: Bool, lack: Bool, fit: Bool, -bs: List<&2, Cd.Body>, -ps: Pl.Places, -ls: Lb.Labels, -n: U32) ->
  {Ct.If(~Maybe<&2, List<&2, U32>>, distinct, u =>
    Ct.If(~Maybe<&2, List<&2, U32>>, lack, v => None{}, v => Lk.Bodies.code.if(fit, bs, ps, ls, n)), u => None{}) ==
   Lk.Bodies.code.if(Ct.And.then(Bool.not(lack), u => Ct.And.then(fit, v => distinct)), bs, ps, ls, n) : Maybe<&2, List<&2, U32>>}:
  match distinct lack fit:
    case True{} True{} _: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def code.placed(distinct: Bool, +bs: List<&2, Cd.Body>, +ps: Pl.Places, +n: U32) ->
  {Lk.Bodies.code.placed(Bool.pick(Maybe<&2, Pl.Places>, distinct, Some{ps}, None{}), bs, n) ==
   Lk.Bodies.code.if(Ct.And.then(Bool.not(Lk.Bodies.lack(bs, ps)), u => Ct.And.then(Lk.Labels.fit(Lk.Labels.of(bs, Lb.Labels.none())), v => distinct)),
      bs, ps, Lk.Labels.of(bs, Lb.Labels.none()), n) : Maybe<&2, List<&2, U32>>}:
  match distinct:
    case True{}:
      +ls = Lk.Labels.of(bs, Lb.Labels.none())
      code.order(True{}, Lk.Bodies.lack(bs, ps), Lk.Labels.fit(ls), bs, ps, ls, n)
    case False{}:
      +ls = Lk.Labels.of(bs, Lb.Labels.none())
      code.order(False{}, Lk.Bodies.lack(bs, ps), Lk.Labels.fit(ls), bs, ps, ls, n)

def bodies.code.eq(+bs: List<&2, Cd.Body>, +n: U32) ->
  {Lk.Bodies.code(bs, n) == Lk.Bodies.code.if(Ct.And.then(Bool.not(Lk.Bodies.lack(bs, Lk.Bodies.places(bs))),
    u => Ct.And.then(Lk.Labels.fit(Lk.Labels.of(bs, Lb.Labels.none())), v => Lk.Places.distinct(bs, Nm.Trie.empty{}))),
    bs, Lk.Bodies.places(bs), Lk.Labels.of(bs, Lb.Labels.none()), n) : Maybe<&2, List<&2, U32>>}:
  +ps = Lk.Bodies.places(bs)
  +ls = Lk.Labels.of(bs, Lb.Labels.none())
  +distinct = Lk.Places.distinct(bs, Nm.Trie.empty{})
  +ok = Ct.And.then(Bool.not(Lk.Bodies.lack(bs, ps)), u => Ct.And.then(Lk.Labels.fit(ls), v => distinct))
  %Equal.sym(Maybe<&2, Pl.Places>, Lk.Bodies.unique(bs, Pl.Places.none()),
    Bool.pick(Maybe<&2, Pl.Places>, distinct, Some{ps}, None{}),
    bodies.unique(bs, Pl.Places.none(), Nm.Trie.empty{}, Pn.Domain.none{{==}, {==}})) :
    {Lk.Bodies.code.placed(_, bs, n) == Lk.Bodies.code.if(ok, bs, ps, ls, n) : Maybe<&2, List<&2, U32>>}
  code.placed(distinct, bs, ps, n)

def BodiesCodeOk(+bs: List<&2, Cd.Body>, +n: U32, +code: List<&2, U32>) -> Data:
  +ps = Lk.Bodies.places(bs)
  +ls = Lk.Labels.of(bs, Lb.Labels.none())
  K.P2({Lk.Bodies.lack(bs, ps) == False{} : Bool},
    K.P2({Lk.Labels.fit(ls) == True{} : Bool},
      K.P2(Nu.DistinctKeys(bs),
        {code == Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(bs, ps, ls)}}}}} : List<&2, U32>})))

def bodies.code.ok.if(lack: Bool, fit: Bool, distinct: Bool, +bs: List<&2, Cd.Body>, +n: U32, +code: List<&2, U32>,
  hlack: {Lk.Bodies.lack(bs, Lk.Bodies.places(bs)) == lack : Bool},
  hfit: {Lk.Labels.fit(Lk.Labels.of(bs, Lb.Labels.none())) == fit : Bool},
  hdist: {Lk.Places.distinct(bs, Nm.Trie.empty{}) == distinct : Bool},
  h: {Lk.Bodies.code.if(Ct.And.then(Bool.not(lack), u => Ct.And.then(fit, v => distinct)), bs,
       Lk.Bodies.places(bs), Lk.Labels.of(bs, Lb.Labels.none()), n) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  BodiesCodeOk(bs, n, code):
  match lack fit distinct hlack hfit hdist h:
    case False{} True{} True{} ha hb hc he:
      +ps = Lk.Bodies.places(bs)
      +ls = Lk.Labels.of(bs, Lb.Labels.none())
      +ws : List<&2, U32> = Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(bs, ps, ls)}}}}}
      (ha, (hb, (places.distinct.to.keys(bs, hc), Equal.sym(List<&2, U32>, ws, code, K.some.inj(List<&2, U32>, ws, code, he)))))
    case True{} _ _ _ _ _ hf:
      K.none.some(List<&2, U32>, BodiesCodeOk(bs, n, code), code, hf)
    case False{} False{} _ _ _ _ hf:
      K.none.some(List<&2, U32>, BodiesCodeOk(bs, n, code), code, hf)
    case False{} True{} False{} _ _ _ hf:
      K.none.some(List<&2, U32>, BodiesCodeOk(bs, n, code), code, hf)

# LAW: Bodies.code(bs, n) == Some{code} yields Bodies.lack == False, Labels.fit == True, DistinctKeys, and exact code words
def bodies.code.ok(+bs: List<&2, Cd.Body>, +n: U32, +code: List<&2, U32>,
  h: {Lk.Bodies.code(bs, n) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  BodiesCodeOk(bs, n, code):
  +ps = Lk.Bodies.places(bs)
  +ls = Lk.Labels.of(bs, Lb.Labels.none())
  bodies.code.ok.if(Lk.Bodies.lack(bs, ps), Lk.Labels.fit(ls), Lk.Places.distinct(bs, Nm.Trie.empty{}),
    bs, n, code, {==}, {==}, {==}, (%bodies.code.eq(bs, n) : {_ == Some{code} : Maybe<&2, List<&2, U32>>}; h))

# Full unpacked certificate parameterized by all_bs so Boot/Turn bodies are never unfolded
def ProgOkOf(+bs: List<&2, Cd.Body>, +all_bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>) -> Data:
  +top = Lk.Bodies.top(bs, 8n)
  +ps = Lk.Bodies.places(all_bs)
  +ls = Lk.Labels.of(all_bs, Lb.Labels.none())
  K.P2(Li.Le(8n, top),
    K.P2(BodiesLocalsLe(bs, top),
      K.P2({N.fits(24n, top) == True{} : Bool},
        K.P2(Li.Le(top, U32.to_nat(most)),
          K.P2({Lk.Bodies.lack(all_bs, ps) == False{} : Bool},
            K.P2({Lk.Labels.fit(ls) == True{} : Bool},
              K.P2(Nu.DistinctKeys(all_bs),
                K.P2({code == Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(all_bs, ps, ls)}}}}} : List<&2, U32>},
                  {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}))))))))

# Full unpacked certificate for Program.code.with(regs, bs, most, lim) == Some{code}
def ProgOk(regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>) -> Data:
  +top = Lk.Bodies.top(bs, 8n)
  ProgOkOf(bs, Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, most, lim, code)

def program.code.fit.split(+bs: List<&2, Cd.Body>, +all_bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +ws: List<&2, U32>, +code: List<&2, U32>,
  +hle_cap: Li.Le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))),
  hf: K.P2({Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)) == True{} : Bool}, {code == ws : List<&2, U32>}),
  hbc: BodiesCodeOk(all_bs, U32.from_nat(Lk.Bodies.top(bs, 8n)), ws)) ->
  ProgOkOf(bs, all_bs, most, lim, code):
  (hlen, +ecw) = hf
  (hlack, (hlfit, (hdist, ews))) = hbc
  +top = Lk.Bodies.top(bs, 8n)
  +ps = Lk.Bodies.places(all_bs)
  +ls = Lk.Labels.of(all_bs, Lb.Labels.none())
  +ecode : {code == Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(all_bs, ps, ls)}}}}} : List<&2, U32>} =
    Equal.trans(List<&2, U32>, code, ws, Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(all_bs, ps, ls)}}}}}, ecw, ews)
  +hlen_c : {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, code, ws, ecw) : {Nat.is_le(List.length(&2, U32, _), U32.to_nat(lim)) == True{} : Bool}; hlen)
  (bodies.top.ge(bs, 8n),
    (bodies.top.locals(bs, 8n),
      (top.fits24(top, most, hle_cap),
        (K.le.trans(top, U32.to_nat(Cap(most)), U32.to_nat(most), hle_cap, cap.le.most(most)),
          (hlack, (hlfit, (hdist, (ecode, hlen_c))))))))

def program.code.fit.of(+bs: List<&2, Cd.Body>, +all_bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>,
  +hle_cap: Li.Le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))),
  hb: Sigma<&2, &2, List<&2, U32>, ws =>
    K.P2({Lk.Bodies.code(all_bs, U32.from_nat(Lk.Bodies.top(bs, 8n))) == Some{ws} : Maybe<&2, List<&2, U32>>},
         {Lk.Code.fit.in(ws, lim) == Some{code} : Maybe<&2, List<&2, U32>>})>) ->
  ProgOkOf(bs, all_bs, most, lim, code):
  (+ws, (hbc, hfit)) = hb
  +top = Lk.Bodies.top(bs, 8n)
  program.code.fit.split(bs, all_bs, most, lim, ws, code, hle_cap,
    pick.some.none(List<&2, U32>, Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)), ws, code, hfit),
    bodies.code.ok(all_bs, U32.from_nat(top), ws, hbc))

def program.code.bind.ok(+bs: List<&2, Cd.Body>, +all_bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>,
  +hle_cap: Li.Le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))),
  h: {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code(all_bs, U32.from_nat(Lk.Bodies.top(bs, 8n))), ws => Lk.Code.fit.in(ws, lim)) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  ProgOkOf(bs, all_bs, most, lim, code):
  program.code.fit.of(bs, all_bs, most, lim, code, hle_cap,
    maybe.bind.some(List<&2, U32>, List<&2, U32>,
      Lk.Bodies.code(all_bs, U32.from_nat(Lk.Bodies.top(bs, 8n))),
      ws => Lk.Code.fit.in(ws, lim), code, h))

def program.code.with.if(ok: Bool, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>,
  eok: {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))) == ok : Bool},
  h: {Lk.Program.code.go(ok, regs, bs, U32.from_nat(Lk.Bodies.top(bs, 8n)), lim) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  ProgOk(regs, bs, most, lim, code):
  match ok eok h:
    case False{} _ hf:
      K.none.some(List<&2, U32>, ProgOk(regs, bs, most, lim, code), code, hf)
    case True{} +hle_cap h0:
      program.code.bind.ok(bs,
        Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}},
        most, lim, code, hle_cap, h0)

# LAW: unpack Lk.Program.code.with(regs, bs, most, lim) == Some{code}
def program.code.with.ok(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>,
  h: {Lk.Program.code.with(regs, bs, most, lim) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  ProgOk(regs, bs, most, lim, code):
  program.code.with.if(Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))), regs, bs, most, lim, code, {==}, h)

# Existentially boxed certificate for Lk.Program.code(bs, most) == Some{code} (never unfolds 1073725440 or Start.regs)
def ProgOkClosed(+bs: List<&2, Cd.Body>, +most: U32, +code: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Wd>, regs =>
    Sigma<&2, &2, U32, lim =>
      K.P2({regs == Lk.Box.regs(Lk.Box{}) : List<&2, Nt.Wd>},
        K.P2({lim == 1073725440 : U32},
          ProgOk(regs, bs, most, lim, code)))>>

def program.code.closed.in(b: Lk.Box, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>,
  eregs: {regs == Lk.Box.regs(Lk.Box{}) : List<&2, Nt.Wd>},
  elim: {lim == 1073725440 : U32},
  h: {Lk.Program.code.in(b, regs, bs, most, lim) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  ProgOkClosed(bs, most, code):
  match b h:
    case Lk.Box{} h0:
      (regs, (lim, (eregs, (elim, program.code.with.ok(regs, bs, most, lim, code, h0)))))

def program.code.closed.box(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32, +code: List<&2, U32>,
  eregs: {Lk.Box.regs(b) == Lk.Box.regs(Lk.Box{}) : List<&2, Nt.Wd>},
  elim: {Lk.Box.limit(b) == 1073725440 : U32},
  h: {Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  ProgOkClosed(bs, most, code):
  program.code.closed.in(b, Lk.Box.regs(b), bs, most, Lk.Box.limit(b), code, eregs, elim, h)

# LAW: unpack Lk.Program.code(bs, most) == Some{code} without unfolding 1073725440 or Start.regs
def program.code.ok(+bs: List<&2, Cd.Body>, +most: U32, +code: List<&2, U32>,
  h: {Lk.Program.code(bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  ProgOkClosed(bs, most, code):
  program.code.closed.box(Lk.Box{}, bs, most, code, {==}, {==}, h)

def source.bytes.def(+c: Rup.Source, +most: U32) ->
  {Ls.Source.bytes(c, most) == Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(c), most) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}
