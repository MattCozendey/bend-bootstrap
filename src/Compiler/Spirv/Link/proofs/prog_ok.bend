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
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/f32.bend as Zf32
import ../../../../Shared/proofs/numop.bend as Q
import ../../Build/proofs/terms.bend as Te
import ./terms.bend as Te2
import ../../../../Demand/terms.bend as Te3

# Program.code unpacking and Places.distinct <-> DistinctKeys
# ===========================================================
#
# 1. Bidirectional bridge between Lk.Places.distinct and Nu.DistinctKeys (and Pl.BodiesOk).
# 2. Structural bounds on Lk.Bodies.top (top >= 8, top >= each body's locals, and N.fits(24n, top)).
# 3. Unpacking Lk.Bodies.code, Lk.Program.code.with, Lk.Program.code.box, and Lk.Program.code == Some{code}.

# 1. Bidirectional bridge: Lk.Places.distinct <-> Nu.DistinctKeys & Pl.BodiesOk
# -----------------------------------------------------------------------------

def pick.f.r(c: Bool, -x: Bool, h: K.Yes(Bool.pick(Bool, c, x, False{}))) -> K.Yes(x):
  match c h:
    case True{} h0:
      h0
    case False{} hf:
      K.ff(K.Yes(x), hf)

# If k is already in t and Places.distinct(bs, t) == True, then k is absent from bs
def places.distinct.absent(bs: List<&2, Cd.Body>, +t: Nm.Trie<Unit>, +k: Re.Bs(),
  +hs: {Nm.Trie.get(Unit, k, t) == Some{Unit{}} : Maybe<&2, Unit>},
  +hd: K.Yes(Lk.Places.distinct(bs, t))) -> Nu.KeyAbsent(bs, k):
  match bs hd:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{+f, _, _, _}, +rest} hd0:
      +j = Lk.Fn.key(f)
      +t1 = Te3.set.of2(j, t)
      +hn0 = {\{True: _ => {==}; \{False: hf => hf; \{}}} : @c2: Bool -> @h2: K.Yes(Bool.pick(Bool, c2, Lk.Places.distinct(rest, t1), False{})) -> K.Yes(c2)}(Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, j, t)), hd0)
      +hd_r = pick.f.r(Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, j, t)), Lk.Places.distinct(rest, t1), hd0)
      +hne = Nmp.name.ne(k, j, eq => K.none.some(Unit, Empty, Unit{}, (%hs : {None{} == _ : Maybe<&2, Unit>}; Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t), None{}, (%Equal.sym(Re.Bs(), k, j, eq) : {Nm.Trie.get(Unit, _, t) == None{} : Maybe<&2, Unit>}; {\{None: _ => {==}; \{Some: w2300 => hf2 => K.ff({Some{w2300} == None{} : Maybe<&2, Unit>}, hf2); \{}}} : @m2: Maybe<&2, Unit> -> @h3: K.Yes(Maybe.is_none(&2, Unit, m2)) -> {m2 == None{} : Maybe<&2, Unit>}}(Nm.Trie.get(Unit, j, t), hn0))))))
      +hs1 = Equal.trans(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t1), Nm.Trie.get(Unit, k, t), Some{Unit{}},
        Nmp.get.other(Unit, k, j, Some{Unit{}}, t, hne), hs)
      (hne, places.distinct.absent(rest, t1, k, hs1, hd_r))

def places.distinct.to.keys.go(bs: List<&2, Cd.Body>, +t: Nm.Trie<Unit>,
  +hd: K.Yes(Lk.Places.distinct(bs, t))) -> Nu.DistinctKeys(bs):
  match bs hd:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{+f, _, _, _}, +rest} hd0:
      +k = Lk.Fn.key(f)
      +t1 = Te3.set.of2(k, t)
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
  hd: Nu.DistinctKeys(bs), hn: AllNone(bs, t)) -> K.Yes(Lk.Places.distinct(bs, t)):
  match bs hd hn:
    case Nil{} _ _:
      {==}
    case Con{Cd.Body{+f, _, _, _}, +rest} Tuple{habs, hd_r} Tuple{+hn0, hn_r}:
      +k = Lk.Fn.key(f)
      +t1 = Te3.set.of2(k, t)
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t), None{}, hn0) :
        K.Yes(Bool.pick(Bool, Maybe.is_none(&2, Unit, _), Lk.Places.distinct(rest, t1), False{}))
      keys.to.places.distinct.go(rest, t1, hd_r, all_none.set(rest, t, k, Some{Unit{}}, habs, hn_r))

# LAW: Nu.DistinctKeys(bs) implies Places.distinct(bs, empty) == True
def keys.to.places.distinct(+bs: List<&2, Cd.Body>, h: Nu.DistinctKeys(bs)) ->
  K.Yes(Lk.Places.distinct(bs, Nm.Trie.empty{})):
  keys.to.places.distinct.go(bs, Nm.Trie.empty{}, h, all_none.empty(bs))

# 2. Structural bounds on Lk.Bodies.top and 24-bit Cap
# ----------------------------------------------------

# LAW: Bodies.top(bs, m) >= m
def bodies.top.ge(bs: List<&2, Cd.Body>, +m: Nat) -> L.Le(m, Lk.Bodies.top(bs, m)):
  match bs:
    case Nil{}:
      K.le.refl(m)
    case Con{Cd.Body{_, +k, _, _}, +rest}:
      K.le.trans(m, Nat.max(k, m), Lk.Bodies.top(rest, Nat.max(k, m)),
        A1.max.r(k, m), bodies.top.ge(rest, Nat.max(k, m)))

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
         A1.max.l(k, m), bodies.top.ge(rest, Nat.max(k, m))),
       bodies.top.locals(rest, Nat.max(k, m)))

def Pad24(w: Word(24n)) -> Word(32n):
  W.cat.of3(w)

# LAW: x < 2^24 implies N.fits(24n, U32.to_nat(x)) == True
def lt24.fits(+x: U32, h: K.Yes(U32.is_lt(x, 16777216))) -> K.Yes(N.fits(24n, U32.to_nat(x))):
  +t2 = Sd.Word.low(24n, 8n, Zf32.Float32.bits(x))
  -t1 = W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})
  %Equal.sym(U32, x, U32{Pad24(t2)}, {\{U32: +w => h5 => (+lo = Sd.Word.low(24n, 8n, w); +hi = Sd.Word.high(24n, 8n, w); -t3 = W.cat(24n, 8n, lo, hi); +ew = W.cat.eta(24n, 8n, w); +h1 : K.Yes(Cmp.is_lt(Word.cmp(32n, t3, t1))) = (%Equal.sym(Word(32n), t3, w, ew) : K.Yes(Cmp.is_lt(Word.cmp(32n, _, t1))); h5); +h2 : K.Yes(Cmp.is_lt(W.seq(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Te2.cmp.of2(lo)))) = (%W.cmp.cat(24n, 8n, lo, Word.zero(24n), hi, WCon{True{}, Word.zero(7n)}) : K.Yes(Cmp.is_lt(_)); h1); +ehi = {\{WCon: +b => +t => h0 => {\{Tuple: eb => ec => W.con2.eq(7n, b, False{}, t, Word.zero(7n), eb, W.eq.word(7n, t, Word.zero(7n), ec)); \{}} : @p2: K.P2(K.No(b), {Word.cmp(7n, t, Word.zero(7n)) == EQ{} : Cmp}) -> {WCon{b, t} == Word.zero(8n) : Word(8n)}}(K.lt.one.fin(b, Word.cmp(7n, t, Word.zero(7n)), t, U321.ge.zero(7n, t), h0)); \{}} : @w2: Word(8n) -> @h3: K.Yes(Cmp.is_lt(Word.cmp(8n, w2, WCon{True{}, Word.zero(7n)}))) -> {w2 == Word.zero(8n) : Word(8n)}}(hi, {\{LT: _ => _ => _ => {==}; \{GT: _ => _ => h02 => K.ff(K.Yes(False{}), h02); \{EQ: \{LT: hd0 => _ => K.ff(K.Yes(False{}), hd0); \{EQ: _ => h02 => K.ff(K.Yes(False{}), h02); \{GT: _ => h02 => K.ff(K.Yes(False{}), h02); \{}}}}; \{}}}} : @c2: Cmp -> @d2: Cmp -> @hd2: K.Yes(Cmp.is_ge(d2)) -> @h4: K.Yes(Cmp.is_lt(W.seq(c2, d2))) -> K.Yes(Cmp.is_lt(c2))}(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Te2.cmp.of2(lo), U321.ge.zero(24n, lo), h2)); (%ehi : {U32{w} == U32{W.cat(24n, 8n, lo, _)} : U32}; %Equal.sym(Word(32n), t3, w, ew) : {U32{w} == U32{_} : U32}; {==})); \{}} : @x2: U32 -> @h5: K.Yes(U32.is_lt(x2, 16777216)) -> {x2 == U32{Pad24(Sd.Word.low(24n, 8n, Zf32.Float32.bits(x2)))} : U32}}(x, h)) : K.Yes(N.fits(24n, U32.to_nat(_)))
  %W.pad.cat(24n, 8n, t2) : K.Yes(N.fits(24n, N.to(32n, _)))
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(24n, 8n, t2)), N.to(24n, t2), N.to.pad(24n, 8n, t2)) : K.Yes(N.fits(24n, _))
  Do.fits.to(24n, t2)

def Cap(+most: U32) -> U32:
  Te.pick.of2(most)

def nat.not.lt.le(a: Nat, b: Nat, h: K.No(Nat.is_lt(a, b))) -> L.Le(b, a):
  match a b h:
    case _ 0n _:
      {==}
    case 0n 1n+q hf:
      K.ft(L.Le(1n+q, 0n), hf)
    case 1n+p 1n++q h0:
      nat.not.lt.le(p, q, h0)

def cap.le.most.if(b: Bool, +most: U32, +lo: U32, +hi: U32,
  +hlt: K.Yes(U32.is_lt(lo, hi)),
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
        K.lt.weak(U32.to_nat(lo), U32.to_nat(hi), Q.lt.nat(lo, hi, hlt)), hge)

# 3. Unpacking Lk.Bodies.code, Lk.Program.code.with, Lk.Program.code.box, Lk.Program.code
# ---------------------------------------------------------------------------------------

def pick.some.none(-A: Data, cond: Bool, +v: A, +y: A,
  h: {Bool.pick(Maybe<&2, A>, cond, Some{v}, None{}) == Some{y} : Maybe<&2, A>}) ->
  K.P2(K.Yes(cond), {y == v : A}):
  match cond h:
    case True{} h0:
      ({==}, Equal.sym(A, v, y, K.some.inj(A, v, y, h0)))
    case False{} hf:
      K.none.some(A, K.P2(K.Yes(cond), {y == v : A}), y, hf)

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
  +ls = Te2.of.new(bs)
  K.P2(K.Yes(Lk.Labels.fit(ls)),
    K.P2(Nu.DistinctKeys(bs),
      {code == Con{Te2.or.go(), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(bs, ps, Lk.Labels.trie(ls))}}}}} : List<&2, U32>}))

# Full unpacked certificate parameterized by all_bs so Boot/Turn bodies are never unfolded
def ProgOkOf(+bs: List<&2, Cd.Body>, +all_bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>) -> Data:
  +top = Lk.Bodies.top(bs, 8n)
  +ps = Lk.Places.of(all_bs, 5, Nm.Trie.empty{})
  +ls = Te2.of.new(all_bs)
  K.P2(L.Le(8n, top),
    K.P2(BodiesLocalsLe(bs, top),
      K.P2(K.Yes(N.fits(24n, top)),
        K.P2(L.Le(top, U32.to_nat(most)),
            K.P2(K.Yes(Lk.Labels.fit(ls)),
              K.P2(Nu.DistinctKeys(all_bs),
                K.P2({code == Con{Te2.or.go(), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(all_bs, ps, Lk.Labels.trie(ls))}}}}} : List<&2, U32>},
                  K.Yes(Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim))))))))))

# Full unpacked certificate for Program.code.with(regs, bs, most, lim) == Some{code}
def ProgOk(regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>) -> Data:
  +top = Lk.Bodies.top(bs, 8n)
  ProgOkOf(bs, Con{Te2.body.of(regs, top), Con{Te.body.out(), bs}}, most, lim, code)

def program.code.bind.ok(+bs: List<&2, Cd.Body>, +all_bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>,
  +hle_cap: L.Le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))),
  h: {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code(all_bs, Te.from_nat.of2(bs)), ws => Lk.Code.fit.in(ws, lim)) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  ProgOkOf(bs, all_bs, most, lim, code):
  +t5 = Lk.Bodies.code(all_bs, Te.from_nat.of2(bs))
  +t3 = Te2.of.new(all_bs)
  +t2 = Lk.Places.of(all_bs, 5, Nm.Trie.empty{})
  +t1 = Lk.Places.distinct(all_bs, Nm.Trie.empty{})
  {\{Tuple: +ws2 => \{Tuple: hbc => hfit => (+top = Lk.Bodies.top(bs, 8n); {\{Tuple: hlen => +ecw => \{Tuple: hlfit => \{Tuple: hdist => ews => (+top2 = Lk.Bodies.top(bs, 8n); +ps2 = t2; +ls3 = t3; -t4 = Lk.Bodies.link(all_bs, ps2, Lk.Labels.trie(ls3)); +ecode2 : {code == Con{Te2.or.go(), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top2)), t4}}}}} : List<&2, U32>} = Equal.trans(List<&2, U32>, code, ws2, Con{Te2.or.go(), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top2)), t4}}}}}, ecw, ews); +hlen_c : K.Yes(Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim))) = (%Equal.sym(List<&2, U32>, code, ws2, ecw) : K.Yes(Nat.is_le(List.length(&2, U32, _), U32.to_nat(lim))); hlen); (bodies.top.ge(bs, 8n), (bodies.top.locals(bs, 8n), (N.fits.le(24n, top2, U32.to_nat(Cap(most)), hle_cap, lt24.fits(Cap(most), {\{True: ht => ht; \{False: _ => {==}; \{}}} : @b2: Bool -> @e2: {U32.is_lt(most, 16777216) == b2 : Bool} -> K.Yes(U32.is_lt(Bool.pick(U32, b2, most, 16777215), 16777216))}(U32.is_lt(most, 16777216), {==}))), (K.le.trans(top2, U32.to_nat(Cap(most)), U32.to_nat(most), hle_cap, cap.le.most.if(U32.is_lt(most, 16777216), most, 16777215, 16777216, {==}, {==})), (hlfit, (hdist, (ecode2, hlen_c)))))))); \{}}; \{}}; \{}} : @hf2: K.P2(K.Yes(Nat.is_le(List.length(&2, U32, ws2), U32.to_nat(lim))), {code == ws2 : List<&2, U32>}) -> @hbc2: BodiesCodeOk(all_bs, Te.from_nat.of2(bs), ws2) -> ProgOkOf(bs, all_bs, most, lim, code)}(pick.some.none(List<&2, U32>, Nat.is_le(List.length(&2, U32, ws2), U32.to_nat(lim)), ws2, code, hfit), (+ps = t2; +ls = t3; {\{Tuple: +hcond => ecode => (+ls2 = t3; +d = t1; (K.and.l(Lk.Labels.fit(ls2), d, hcond), (places.distinct.to.keys.go(all_bs, Nm.Trie.empty{}, K.and.r(Lk.Labels.fit(ls2), d, hcond)), ecode))); \{}} : @r2: K.P2(K.Yes(Lk.Labels.fit(t3) && t1), {ws2 == Con{Te2.or.go(), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(all_bs, t2, Lk.Labels.trie(t3))}}}}} : List<&2, U32>}) -> BodiesCodeOk(all_bs, U32.from_nat(top), ws2)}(pick.some.none(List<&2, U32>, Lk.Labels.fit(ls) && t1, Con{Te2.or.go(), Con{0, Con{0, Con{6, Con{U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(all_bs, ps, Lk.Labels.trie(ls))}}}}}, ws2, hbc))))); \{}}; \{}} : @hb2: Sigma<&2, &2, List<&2, U32>, ws3 => K.P2({t5 == Some{ws3} : Maybe<&2, List<&2, U32>>}, {Lk.Code.fit.in(ws3, lim) == Some{code} : Maybe<&2, List<&2, U32>>})> -> ProgOkOf(bs, all_bs, most, lim, code)}(maybe.bind.some(List<&2, U32>, List<&2, U32>, t5, ws => Lk.Code.fit.in(ws, lim), code, h))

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
  +t2 = Lk.Box.regs(Lk.Box{})
  +t1 = Lk.Box.limit(Lk.Box{})
  {\{Lk.Box: h0 => (t2, (t1, ({==}, ({==}, {\{False: _ => hf => K.none.some(List<&2, U32>, ProgOk(t2, bs, most, t1, code), code, hf); \{True: hle_cap => h02 => program.code.bind.ok(bs, Con{Cd.Out.body(Lk.Boot.out.of(t2, Lk.Frames.pages(Te.from_nat.of2(bs))), Lk.Fn.boot(), 0n), Con{Te.body.out(), bs}}, most, t1, code, hle_cap, h02); \{}}} : @ok2: Bool -> @eok2: {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))) == ok2 : Bool} -> @h2: {Lk.Program.code.go(ok2, t2, bs, Te.from_nat.of2(bs), t1) == Some{code} : Maybe<&2, List<&2, U32>>} -> ProgOk(t2, bs, most, t1, code)}(Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Cap(most))), {==}, h0))))); \{}} : @b2: Lk.Box -> @h3: {Lk.Program.code.in(b2, t2, bs, most, t1) == Some{code} : Maybe<&2, List<&2, U32>>} -> ProgOkClosed(bs, most, code)}(Lk.Box{}, h)
