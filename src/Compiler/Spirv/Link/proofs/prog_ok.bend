import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Do
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Nmp
import ../../../Native/impl.bend as Nt
import ../../Machine/impl.bend as Ma
import ../../../../Shared/proofs/lin.bend as L
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./nums.bend as Nu

# Program.code unpacking and Places.distinct <-> DistinctKeys
# ===========================================================
#
# 1. Bidirectional bridge between Lk.Places.distinct and Nu.DistinctKeys (and Pl.BodiesOk).
# 2. Structural bounds on Lk.Bodies.top (top >= 8, top >= each body's locals, and N.fits(24n, top)).
# 3. Unpacking Lk.Bodies.code, Lk.Program.code.with, Lk.Program.code.box, and Lk.Program.code == Some{code}.

# 1. Bidirectional bridge: Lk.Places.distinct <-> Nu.DistinctKeys & Pl.BodiesOk
# -----------------------------------------------------------------------------

def pick.f.r(c: Bool, -x: Bool, h: {Bool.pick(Bool, c, x, False{}) == True{} : Bool}) -> {x == True{} : Bool}:
  match c h:
    case True{} h0:
      h0
    case False{} hf:
      K.ff({x == True{} : Bool}, hf)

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
      +hn0 = {\{True: _ => {==}; \{False: hf => hf; \{}}} : @c2: Bool -> @h2: {Bool.pick(Bool, c2, Lk.Places.distinct(rest, t1), False{}) == True{} : Bool} -> {c2 == True{} : Bool}}(Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, j, t)), hd0)
      +hd_r = pick.f.r(Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, j, t)), Lk.Places.distinct(rest, t1), hd0)
      +hne = Nmp.name.ne(k, j, eq => K.none.some(Unit, Empty, Unit{}, Equal.trans(Maybe<&2, Unit>, None{}, Nm.Trie.get(Unit, k, t), Some{Unit{}}, Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t), None{}, (%Equal.sym(Re.Bs(), k, j, eq) : {Nm.Trie.get(Unit, _, t) == None{} : Maybe<&2, Unit>}; {\{None: _ => {==}; \{Some: +w2300 => hf2 => K.ff({Some{w2300} == None{} : Maybe<&2, Unit>}, hf2); \{}}} : @m2: Maybe<&2, Unit> -> @h3: {Maybe.is_none(&2, Unit, m2) == True{} : Bool} -> {m2 == None{} : Maybe<&2, Unit>}}(Nm.Trie.get(Unit, j, t), hn0))), hs)))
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
      +hd_r = pick.f.r(Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, k, t)), Lk.Places.distinct(rest, t1), hd0)
      +hs1 = Nmp.get.same(Unit, k, Some{Unit{}}, t)
      (places.distinct.absent(rest, t1, k, hs1, hd_r), places.distinct.to.keys.go(rest, t1, hd_r))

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
        {Bool.pick(Bool, Maybe.is_none(&2, Unit, _), Lk.Places.distinct(rest, t1), False{}) == True{} : Bool}
      keys.to.places.distinct.go(rest, t1, hd_r, all_none.set(rest, t, k, Some{Unit{}}, habs, hn_r))

# LAW: Nu.DistinctKeys(bs) implies Places.distinct(bs, empty) == True
def keys.to.places.distinct(+bs: List<&2, Cd.Body>, h: Nu.DistinctKeys(bs)) ->
  {Lk.Places.distinct(bs, Nm.Trie.empty{}) == True{} : Bool}:
  keys.to.places.distinct.go(bs, Nm.Trie.empty{}, h, all_none.empty(bs))

# 2. Structural bounds on Lk.Bodies.top and 24-bit Cap
# ----------------------------------------------------

def nat.le.max.l(a: Nat, b: Nat) -> L.Le(a, Nat.max(a, b)):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.le.refl(a)
    case 1n+p 1n+q:
      nat.le.max.l(p, q)

def nat.le.max.r(a: Nat, b: Nat) -> L.Le(b, Nat.max(a, b)):
  match a b:
    case 0n _:
      K.le.refl(b)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.le.max.r(p, q)

# LAW: Bodies.top(bs, m) >= m
def bodies.top.ge(bs: List<&2, Cd.Body>, +m: Nat) -> L.Le(m, Lk.Bodies.top(bs, m)):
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
      K.P2(L.Le(k, top), BodiesLocalsLe(rest, top))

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
      K.ff(K.P2({b == False{} : Bool}, {c == EQ{} : Cmp}), hge0)
    case _ GT{} _ h0:
      K.ff(K.P2({b == False{} : Bool}, {c == EQ{} : Cmp}), h0)
    case False{} EQ{} _ _:
      ({==}, {==})
    case True{} EQ{} _ h0:
      K.ff(K.P2({b == False{} : Bool}, {c == c : Cmp}), h0)

def pad24.fits(+w: Word(24n)) -> {N.fits(24n, U32.to_nat(U32{Pad24(w)})) == True{} : Bool}:
  %W.pad.cat(24n, 8n, w) : {N.fits(24n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(24n, 8n, w)), N.to(24n, w), N.to.pad(24n, 8n, w)) : {N.fits(24n, _) == True{} : Bool}
  Do.fits.to(24n, w)

# LAW: x < 2^24 implies N.fits(24n, U32.to_nat(x)) == True
def lt24.fits(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {N.fits(24n, U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(U32, x, U32{Pad24(Sd.Word.low(24n, 8n, bits.of(x)))}, {\{U32: +w => h5 => (+lo = Sd.Word.low(24n, 8n, w); +hi = Sd.Word.high(24n, 8n, w); +ew = W.cat.eta(24n, 8n, w); +h1 : {Cmp.is_lt(Word.cmp(32n, W.cat(24n, 8n, lo, hi), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}))) == True{} : Bool} = (%Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, ew) : {Cmp.is_lt(Word.cmp(32n, _, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}))) == True{} : Bool}; h5); +h2 : {Cmp.is_lt(W.seq(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, lo, Word.zero(24n)))) == True{} : Bool} = (%W.cmp.cat(24n, 8n, lo, Word.zero(24n), hi, WCon{True{}, Word.zero(7n)}) : {Cmp.is_lt(_) == True{} : Bool}; h1); +ehi = {\{WCon: +b => +t => h0 => {\{Tuple: eb => ec => W.con2.eq(7n, b, False{}, t, Word.zero(7n), eb, W.eq.word(7n, t, Word.zero(7n), ec)); \{}} : @p2: K.P2({b == False{} : Bool}, {Word.cmp(7n, t, Word.zero(7n)) == EQ{} : Cmp}) -> {WCon{b, t} == Word.zero(8n) : Word(8n)}}(lt.one.fin(b, Word.cmp(7n, t, Word.zero(7n)), t, U321.ge.zero(7n, t), h0)); \{}} : @w2: Word(8n) -> @h3: {Cmp.is_lt(Word.cmp(8n, w2, WCon{True{}, Word.zero(7n)})) == True{} : Bool} -> {w2 == Word.zero(8n) : Word(8n)}}(hi, {\{LT: _ => _ => _ => {==}; \{GT: _ => _ => h02 => K.ff({False{} == True{} : Bool}, h02); \{EQ: \{LT: hd0 => _ => K.ff({False{} == True{} : Bool}, hd0); \{EQ: _ => h02 => K.ff({False{} == True{} : Bool}, h02); \{GT: _ => h02 => K.ff({False{} == True{} : Bool}, h02); \{}}}}; \{}}}} : @c2: Cmp -> @d2: Cmp -> @hd2: {Cmp.is_ge(d2) == True{} : Bool} -> @h4: {Cmp.is_lt(W.seq(c2, d2)) == True{} : Bool} -> {Cmp.is_lt(c2) == True{} : Bool}}(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, lo, Word.zero(24n)), U321.ge.zero(24n, lo), h2)); Equal.cong(Word(32n), U32, v => U32{v}, w, Pad24(lo), Equal.trans(Word(32n), w, W.cat(24n, 8n, lo, hi), W.cat(24n, 8n, lo, Word.zero(8n)), Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, ew), Equal.cong(Word(8n), Word(32n), v => W.cat(24n, 8n, lo, v), hi, Word.zero(8n), ehi)))); \{}} : @x2: U32 -> @h5: {U32.is_lt(x2, 16777216) == True{} : Bool} -> {x2 == U32{Pad24(Sd.Word.low(24n, 8n, bits.of(x2)))} : U32}}(x, h)) : {N.fits(24n, U32.to_nat(_)) == True{} : Bool}
  pad24.fits(Sd.Word.low(24n, 8n, bits.of(x)))

def Cap(+most: U32) -> U32:
  Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)

def nat.not.lt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> L.Le(b, a):
  match a b h:
    case _ 0n _:
      {==}
    case 0n 1n+q hf:
      K.ft(L.Le(1n+q, 0n), hf)
    case 1n+p 1n++q h0:
      nat.not.lt.le(p, q, h0)

def cap.le.most.if(b: Bool, +most: U32, +lo: U32, +hi: U32,
  +hlt: {U32.is_lt(lo, hi) == True{} : Bool},
  e: {U32.is_lt(most, hi) == b : Bool}) ->
  L.Le(U32.to_nat(Bool.pick(U32, b, most, lo)), U32.to_nat(most)):
  match b e:
    case True{} _:
      K.le.refl(U32.to_nat(most))
    case False{} hf:
      +hnf : {Nat.is_lt(U32.to_nat(most), U32.to_nat(hi)) == b : Bool} =
        (%Na.lt.to(most, hi) : {_ == b : Bool}; hf)
      +hge : L.Le(U32.to_nat(hi), U32.to_nat(most)) = nat.not.lt.le(U32.to_nat(most), U32.to_nat(hi), hnf)
      K.le.trans(U32.to_nat(lo), U32.to_nat(hi), U32.to_nat(most),
        K.lt.weak(U32.to_nat(lo), U32.to_nat(hi), Nu.u32.lt.to_nat(lo, hi, hlt)), hge)

# 3. Unpacking Lk.Bodies.code, Lk.Program.code.with, Lk.Program.code.box, Lk.Program.code
# ---------------------------------------------------------------------------------------

def pick.some.none(-A: Data, cond: Bool, +v: A, +y: A,
  h: {Bool.pick(Maybe<&2, A>, cond, Some{v}, None{}) == Some{y} : Maybe<&2, A>}) ->
  K.P2({cond == True{} : Bool}, {y == v : A}):
  match cond h:
    case True{} h0:
      ({==}, Equal.sym(A, v, y, K.some.inj(A, v, y, h0)))
    case False{} hf:
      K.none.some(A, K.P2({cond == True{} : Bool}, {y == v : A}), y, hf)

def maybe.bind.some(-A: Data, -B: Data, x: Maybe<&2, A>, -f: A -> Maybe<&2, B>, +y: B,
  h: {Maybe.bind(&2, A, B, x, f) == Some{y} : Maybe<&2, B>}) ->
  Sigma<&2, &2, A, a => K.P2({x == Some{a} : Maybe<&2, A>}, {f(a) == Some{y} : Maybe<&2, B>})>:
  match x h:
    case None{} hf:
      K.none.some(B, Sigma<&2, &2, A, a => K.P2({x == Some{a} : Maybe<&2, A>}, {f(a) == Some{y} : Maybe<&2, B>})>, y, hf)
    case Some{a} h0:
      (a, ({==}, h0))

def BodiesCodeOk(+bs: List<&2, Cd.Body>, +n: U32, +code: List<&2, U32>) -> Data:
  +ps = Lk.Places.of(bs, 5, Nm.Trie.empty{})
  +ls = Lk.Labels.of(bs, Lk.Labels.new())
  K.P2({Lk.Labels.fit(ls) == True{} : Bool},
    K.P2(Nu.DistinctKeys(bs),
      {code == Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(bs, ps, Lk.Labels.trie(ls))}}}}} : List<&2, U32>}))

# Full unpacked certificate parameterized by all_bs so Boot/Turn bodies are never unfolded
def ProgOkOf(+bs: List<&2, Cd.Body>, +all_bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>) -> Data:
  +top = Lk.Bodies.top(bs, 8n)
  +ps = Lk.Places.of(all_bs, 5, Nm.Trie.empty{})
  +ls = Lk.Labels.of(all_bs, Lk.Labels.new())
  K.P2(L.Le(8n, top),
    K.P2(BodiesLocalsLe(bs, top),
      K.P2({N.fits(24n, top) == True{} : Bool},
        K.P2(L.Le(top, U32.to_nat(most)),
            K.P2({Lk.Labels.fit(ls) == True{} : Bool},
              K.P2(Nu.DistinctKeys(all_bs),
                K.P2({code == Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(all_bs, ps, Lk.Labels.trie(ls))}}}}} : List<&2, U32>},
                  {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool})))))))

# Full unpacked certificate for Program.code.with(regs, bs, most, lim) == Some{code}
def ProgOk(regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>) -> Data:
  +top = Lk.Bodies.top(bs, 8n)
  ProgOkOf(bs, Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, most, lim, code)

def program.code.bind.ok(+bs: List<&2, Cd.Body>, +all_bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>,
  +hle_cap: L.Le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))),
  h: {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code(all_bs, U32.from_nat(Lk.Bodies.top(bs, 8n))), ws => Lk.Code.fit.in(ws, lim)) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  ProgOkOf(bs, all_bs, most, lim, code):
  {\{Tuple: +ws2 => \{Tuple: hbc => hfit => (+top = Lk.Bodies.top(bs, 8n); {\{Tuple: hlen => +ecw => \{Tuple: hlfit => \{Tuple: hdist => ews => (+top2 = Lk.Bodies.top(bs, 8n); +ps2 = Lk.Places.of(all_bs, 5, Nm.Trie.empty{}); +ls3 = Lk.Labels.of(all_bs, Lk.Labels.new()); +ecode2 : {code == Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top2)), Lk.Bodies.link(all_bs, ps2, Lk.Labels.trie(ls3))}}}}} : List<&2, U32>} = Equal.trans(List<&2, U32>, code, ws2, Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top2)), Lk.Bodies.link(all_bs, ps2, Lk.Labels.trie(ls3))}}}}}, ecw, ews); +hlen_c : {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool} = (%Equal.sym(List<&2, U32>, code, ws2, ecw) : {Nat.is_le(List.length(&2, U32, _), U32.to_nat(lim)) == True{} : Bool}; hlen); (bodies.top.ge(bs, 8n), (bodies.top.locals(bs, 8n), (N.fits.le(24n, top2, U32.to_nat(Cap(most)), hle_cap, lt24.fits(Cap(most), {\{True: ht => ht; \{False: _ => {==}; \{}}} : @b2: Bool -> @e2: {U32.is_lt(most, 16777216) == b2 : Bool} -> {U32.is_lt(Bool.pick(U32, b2, most, 16777215), 16777216) == True{} : Bool}}(U32.is_lt(most, 16777216), {==}))), (K.le.trans(top2, U32.to_nat(Cap(most)), U32.to_nat(most), hle_cap, cap.le.most.if(U32.is_lt(most, 16777216), most, 16777215, 16777216, {==}, {==})), (hlfit, (hdist, (ecode2, hlen_c)))))))); \{}}; \{}}; \{}} : @hf2: K.P2({Nat.is_le(List.length(&2, U32, ws2), U32.to_nat(lim)) == True{} : Bool}, {code == ws2 : List<&2, U32>}) -> @hbc2: BodiesCodeOk(all_bs, U32.from_nat(Lk.Bodies.top(bs, 8n)), ws2) -> ProgOkOf(bs, all_bs, most, lim, code)}(pick.some.none(List<&2, U32>, Nat.is_le(List.length(&2, U32, ws2), U32.to_nat(lim)), ws2, code, hfit), (+ps = Lk.Places.of(all_bs, 5, Nm.Trie.empty{}); +ls = Lk.Labels.of(all_bs, Lk.Labels.new()); {\{Tuple: +hcond => ecode => (+ls2 = Lk.Labels.of(all_bs, Lk.Labels.new()); +d = Lk.Places.distinct(all_bs, Nm.Trie.empty{}); (K.and.l(Lk.Labels.fit(ls2), d, hcond), (places.distinct.to.keys.go(all_bs, Nm.Trie.empty{}, K.and.r(Lk.Labels.fit(ls2), d, hcond)), ecode))); \{}} : @r2: K.P2({Lk.Labels.fit(Lk.Labels.of(all_bs, Lk.Labels.new())) && Lk.Places.distinct(all_bs, Nm.Trie.empty{}) == True{} : Bool}, {ws2 == Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(all_bs, Lk.Places.of(all_bs, 5, Nm.Trie.empty{}), Lk.Labels.trie(Lk.Labels.of(all_bs, Lk.Labels.new())))}}}}} : List<&2, U32>}) -> BodiesCodeOk(all_bs, U32.from_nat(top), ws2)}(pick.some.none(List<&2, U32>, Lk.Labels.fit(ls) && Lk.Places.distinct(all_bs, Nm.Trie.empty{}), Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(all_bs, ps, Lk.Labels.trie(ls))}}}}}, ws2, hbc))))); \{}}; \{}} : @hb2: Sigma<&2, &2, List<&2, U32>, ws3 => K.P2({Lk.Bodies.code(all_bs, U32.from_nat(Lk.Bodies.top(bs, 8n))) == Some{ws3} : Maybe<&2, List<&2, U32>>}, {Lk.Code.fit.in(ws3, lim) == Some{code} : Maybe<&2, List<&2, U32>>})> -> ProgOkOf(bs, all_bs, most, lim, code)}(maybe.bind.some(List<&2, U32>, List<&2, U32>, Lk.Bodies.code(all_bs, U32.from_nat(Lk.Bodies.top(bs, 8n))), ws => Lk.Code.fit.in(ws, lim), code, h))

# Existentially boxed certificate for Lk.Program.code(bs, most) == Some{code} (never unfolds 1073725440 or Start.regs)
def ProgOkClosed(+bs: List<&2, Cd.Body>, +most: U32, +code: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Wd>, regs =>
    Sigma<&2, &2, U32, lim =>
      K.P2({regs == Lk.Box.regs(Lk.Box{}) : List<&2, Nt.Wd>},
        K.P2({lim == 1073725440 : U32},
          ProgOk(regs, bs, most, lim, code)))>>

# LAW: unpack Lk.Program.code(bs, most) == Some{code} without unfolding 1073725440 or Start.regs
def program.code.ok(+bs: List<&2, Cd.Body>, +most: U32, +code: List<&2, U32>,
  h: {Lk.Program.code(bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  ProgOkClosed(bs, most, code):
  {\{Lk.Box: h0 => (Lk.Box.regs(Lk.Box{}), (Lk.Box.limit(Lk.Box{}), ({==}, ({==}, {\{False: _ => hf => K.none.some(List<&2, U32>, ProgOk(Lk.Box.regs(Lk.Box{}), bs, most, Lk.Box.limit(Lk.Box{}), code), code, hf); \{True: +hle_cap => h02 => program.code.bind.ok(bs, Con{Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, most, Lk.Box.limit(Lk.Box{}), code, hle_cap, h02); \{}}} : @ok2: Bool -> @eok2: {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))) == ok2 : Bool} -> @h2: {Lk.Program.code.go(ok2, Lk.Box.regs(Lk.Box{}), bs, U32.from_nat(Lk.Bodies.top(bs, 8n)), Lk.Box.limit(Lk.Box{})) == Some{code} : Maybe<&2, List<&2, U32>>} -> ProgOk(Lk.Box.regs(Lk.Box{}), bs, most, Lk.Box.limit(Lk.Box{}), code)}(Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))), {==}, h0))))); \{}} : @b2: Lk.Box -> @h3: {Lk.Program.code.in(b2, Lk.Box.regs(Lk.Box{}), bs, most, Lk.Box.limit(Lk.Box{})) == Some{code} : Maybe<&2, List<&2, U32>>} -> ProgOkClosed(bs, most, code)}(Lk.Box{}, h)
