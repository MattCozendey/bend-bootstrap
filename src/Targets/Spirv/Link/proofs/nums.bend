import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/order.bend as Ord1
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_names.bend as Ln
import ../../../shared/proofs/label_sorted.bend as S
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/label_laws.bend as Ll
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./place_tree.bend as Pt

# Label numbering and function places
# ===================================
#
# Labels are numbered by shared/label.bend (>= 66, < 2^24 when fewer than 2^23 collide), with
# False -> 64 and True -> 65 intercepted in Lk.Label.of. Function places come from shared/place.bend
# (Lk.Bodies.places), bridged to sequential placement via place_tree.bend.

# U32 and Bool helpers
# --------------------

def u32.lt.to_nat(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  %Na.lt.to(a, b) : {_ == True{} : Bool}
  h

def nat.lt.u32(+a: U32, +b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Na.lt.to(a, b)) : {_ == True{} : Bool}
  h

def u32.lt.trans(+a: U32, +b: U32, +c: U32, h1: {U32.is_lt(a, b) == True{} : Bool}, h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  nat.lt.u32(a, c, K.lt.le.lt(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    u32.lt.to_nat(a, b, h1), K.lt.weak(U32.to_nat(b), U32.to_nat(c), u32.lt.to_nat(b, c, h2))))

def or.f.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.f.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

# Labels.fit <-> Ll.Few
# ---------------------

def Pad23(w: Word(23n)) -> Word(32n):
  W.cat(23n, 9n, w, Word.zero(9n))

def bits.of(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

def lt.one.fin(b: Bool, c: Cmp, -t: Word(8n), hge0: {Cmp.is_ge(c) == True{} : Bool},
  h: {Cmp.is_lt(Word.cmp.fin(b, True{}, c)) == True{} : Bool}) ->
  K.P2({b == False{} : Bool}, {c == EQ{} : Cmp}):
  match b c hge0 h:
    case _ LT{} hge0 _:
      K.ff(K.P2({b == False{} : Bool}, {LT{} == EQ{} : Cmp}), hge0)
    case _ GT{} _ h0:
      K.ff(K.P2({b == False{} : Bool}, {GT{} == EQ{} : Cmp}), h0)
    case False{} EQ{} _ _:
      ({==}, {==})
    case True{} EQ{} _ h0:
      K.ff(K.P2({True{} == False{} : Bool}, {EQ{} == EQ{} : Cmp}), h0)

def lt.one9.of(+b: Bool, +t: Word(8n), p: K.P2({b == False{} : Bool}, {Word.cmp(8n, t, Word.zero(8n)) == EQ{} : Cmp})) ->
  {WCon{b, t} == Word.zero(9n) : Word(9n)}:
  (eb, ec) = p
  W.con2.eq(8n, b, False{}, t, Word.zero(8n), eb, W.eq.word(8n, t, Word.zero(8n), ec))

def lt.one9(w: Word(9n), h: {Cmp.is_lt(Word.cmp(9n, w, WCon{True{}, Word.zero(8n)})) == True{} : Bool}) ->
  {w == Word.zero(9n) : Word(9n)}:
  match w h:
    case WCon{+b, +t} h0:
      lt.one9.of(b, t, lt.one.fin(b, Word.cmp(8n, t, Word.zero(8n)), t, U321.ge.zero(8n, t), h0))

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

def lt23.pad(x: U32, h: {U32.is_lt(x, 8388608) == True{} : Bool}) -> {x == U32{Pad23(Sd.Word.low(23n, 9n, bits.of(x)))} : U32}:
  match x:
    case U32{+w}:
      +lo = Sd.Word.low(23n, 9n, w)
      +hi = Sd.Word.high(23n, 9n, w)
      +ew = W.cat.eta(23n, 9n, w)
      +h1 : {Cmp.is_lt(Word.cmp(32n, W.cat(23n, 9n, lo, hi), W.cat(23n, 9n, Word.zero(23n), WCon{True{}, Word.zero(8n)}))) == True{} : Bool} =
        (%Equal.sym(Word(32n), W.cat(23n, 9n, lo, hi), w, ew) : {Cmp.is_lt(Word.cmp(32n, _, W.cat(23n, 9n, Word.zero(23n), WCon{True{}, Word.zero(8n)}))) == True{} : Bool}; h)
      +h2 : {Cmp.is_lt(W.seq(Word.cmp(9n, hi, WCon{True{}, Word.zero(8n)}), Word.cmp(23n, lo, Word.zero(23n)))) == True{} : Bool} =
        (%W.cmp.cat(23n, 9n, lo, Word.zero(23n), hi, WCon{True{}, Word.zero(8n)}) : {Cmp.is_lt(_) == True{} : Bool}; h1)
      +ehi = lt.one9(hi, seq.lt.hi(Word.cmp(9n, hi, WCon{True{}, Word.zero(8n)}), Word.cmp(23n, lo, Word.zero(23n)), U321.ge.zero(23n, lo), h2))
      Equal.cong(Word(32n), U32, v => U32{v}, w, Pad23(lo),
        Equal.trans(Word(32n), w, W.cat(23n, 9n, lo, hi), W.cat(23n, 9n, lo, Word.zero(9n)),
          Equal.sym(Word(32n), W.cat(23n, 9n, lo, hi), w, ew),
          Equal.cong(Word(9n), Word(32n), v => W.cat(23n, 9n, lo, v), hi, Word.zero(9n), ehi)))

def pad23.fits(+w: Word(23n)) -> {N.fits(23n, U32.to_nat(U32{Pad23(w)})) == True{} : Bool}:
  %W.pad.cat(23n, 9n, w) : {N.fits(23n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(23n, 9n, w)), N.to(23n, w), N.to.pad(23n, 9n, w)) : {N.fits(23n, _) == True{} : Bool}
  N.eq.fits(23n, N.to(23n, w), Equal.cong(Word(23n), Nat, v => N.to(23n, v), N.from(23n, N.to(23n, w)), w, Q.inc.to(23n, w)))

def lt23.fits(+x: U32, h: {U32.is_lt(x, 8388608) == True{} : Bool}) -> {N.fits(23n, U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(U32, x, U32{Pad23(Sd.Word.low(23n, 9n, bits.of(x)))}, lt23.pad(x, h)) : {N.fits(23n, U32.to_nat(_)) == True{} : Bool}
  pad23.fits(Sd.Word.low(23n, 9n, bits.of(x)))

def fits23.lt(x: U32, h: {N.fits(23n, U32.to_nat(x)) == True{} : Bool}) -> {U32.is_lt(x, 8388608) == True{} : Bool}:
  match x h:
    case U32{+w} h0:
      +lo = N.from(23n, N.to(32n, w))
      +ew : {w == W.cat(23n, 9n, lo, Word.zero(9n)) : Word(32n)} =
        Equal.trans(Word(32n), w, Sd.Word.pad(23n, 9n, lo), W.cat(23n, 9n, lo, Word.zero(9n)),
          Equal.sym(Word(32n), Sd.Word.pad(23n, 9n, lo), w,
            Equal.trans(Word(32n), Sd.Word.pad(23n, 9n, lo), N.from(32n, N.to(32n, w)), w,
              N.pad(N.to(32n, w), 23n, 9n, h0), Q.inc.to(32n, w))),
          W.pad.cat(23n, 9n, lo))
      %Equal.sym(Word(32n), w, W.cat(23n, 9n, lo, Word.zero(9n)), ew) :
        {Cmp.is_lt(Word.cmp(32n, _, W.cat(23n, 9n, Word.zero(23n), WCon{True{}, Word.zero(8n)}))) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, lo, Word.zero(9n)), W.cat(23n, 9n, Word.zero(23n), WCon{True{}, Word.zero(8n)})),
        W.seq(Word.cmp(9n, Word.zero(9n), WCon{True{}, Word.zero(8n)}), Word.cmp(23n, lo, Word.zero(23n))),
        W.cmp.cat(23n, 9n, lo, Word.zero(23n), Word.zero(9n), WCon{True{}, Word.zero(8n)})) :
        {Cmp.is_lt(_) == True{} : Bool}
      {==}

def fit.go.lt(ks: Lc.Names(), +i: U32, h: {Lk.Labels.fit.go(ks, i) == True{} : Bool}) ->
  {N.fits(23n, Nat.add(U32.to_nat(i), List.length(&2, Re.Bs(), ks))) == True{} : Bool}:
  match ks h:
    case Nil{} h0:
      %Equal.sym(Nat, Nat.add(U32.to_nat(i), 0n), U32.to_nat(i), K.add.zero(U32.to_nat(i))) : {N.fits(23n, _) == True{} : Bool}
      lt23.fits(i, h0)
    case Con{_, +rest} +h0:
      +hi = K.and.l(U32.is_lt(i, 8388608), Lk.Labels.fit.go(rest, U32.inc(i)), h0)
      +hr = fit.go.lt(rest, U32.inc(i), K.and.r(U32.is_lt(i, 8388608), Lk.Labels.fit.go(rest, U32.inc(i)), h0))
      +einc = Na.inc.to(i, 8388608, hi)
      %Equal.sym(Nat, Nat.add(U32.to_nat(i), 1n+List.length(&2, Re.Bs(), rest)), 1n+Nat.add(U32.to_nat(i), List.length(&2, Re.Bs(), rest)), K.add.succ(U32.to_nat(i), List.length(&2, Re.Bs(), rest))) :
        {N.fits(23n, _) == True{} : Bool}
      %einc : {N.fits(23n, Nat.add(_, List.length(&2, Re.Bs(), rest))) == True{} : Bool}
      hr

def fit.go.of(ks: Lc.Names(), +i: U32,
  h: {N.fits(23n, Nat.add(U32.to_nat(i), List.length(&2, Re.Bs(), ks))) == True{} : Bool}) ->
  {Lk.Labels.fit.go(ks, i) == True{} : Bool}:
  match ks h:
    case Nil{} h0:
      fits23.lt(i, (%K.add.zero(U32.to_nat(i)) : {N.fits(23n, _) == True{} : Bool}; h0))
    case Con{_, +rest} +h0:
      +hfi : {N.fits(23n, U32.to_nat(i)) == True{} : Bool} =
        N.fits.add(23n, U32.to_nat(i), 1n+List.length(&2, Re.Bs(), rest), h0)
      +hi = fits23.lt(i, hfi)
      +einc = Na.inc.to(i, 8388608, hi)
      +hr : {N.fits(23n, Nat.add(U32.to_nat(U32.inc(i)), List.length(&2, Re.Bs(), rest))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+U32.to_nat(i), einc) : {N.fits(23n, Nat.add(_, List.length(&2, Re.Bs(), rest))) == True{} : Bool};
         (%K.add.succ(U32.to_nat(i), List.length(&2, Re.Bs(), rest)) : {N.fits(23n, _) == True{} : Bool}; h0))
      K.and.i(U32.is_lt(i, 8388608), Lk.Labels.fit.go(rest, U32.inc(i)), hi, fit.go.of(rest, U32.inc(i), hr))

def labels.fit.few(+ls: Lb.Labels, h: {Lk.Labels.fit(ls) == True{} : Bool}) -> Ll.Few(ls):
  fit.go.lt(Lb.Labels.others(ls), 0, h)

def labels.fit.of(+ls: Lb.Labels, h: Ll.Few(ls)) -> {Lk.Labels.fit(ls) == True{} : Bool}:
  fit.go.of(Lb.Labels.others(ls), 0, h)

# Operations correspondence
# -------------------------

def Words.ops(ws: List<&2, Cd.Word32>, r: Lc.Ops()) -> Lc.Ops():
  match ws:
    case Nil{}:
      r
    case Con{Cd.Word32.label{k}, rest}:
      Words.ops(rest, Con{Lc.Op.more{k}, r})
    case Con{Cd.Word32.high{k, _}, rest}:
      Words.ops(rest, Con{Lc.Op.more{k}, r})
    case Con{_, rest}:
      Words.ops(rest, r)

def Bodies.ops(bs: List<&2, Cd.Body>, r: Lc.Ops()) -> Lc.Ops():
  match bs:
    case Nil{}:
      r
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Bodies.ops(rest, Words.ops(ws, r))

def labels.words.run(ws: List<&2, Cd.Word32>, +r: Lc.Ops()) ->
  {Lk.Labels.words(ws, Lc.Run(r)) == Lc.Run(Words.ops(ws, r)) : Lb.Labels}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.label{+k}, +rest}:
      labels.words.run(rest, Con{Lc.Op.more{k}, r})
    case Con{Cd.Word32.high{+k, _}, +rest}:
      labels.words.run(rest, Con{Lc.Op.more{k}, r})
    case Con{Cd.Word32.k{_}, +rest}:
      labels.words.run(rest, r)
    case Con{Cd.Word32.fn{_}, +rest}:
      labels.words.run(rest, r)

def labels.of.run(bs: List<&2, Cd.Body>, +r: Lc.Ops()) ->
  {Lk.Labels.of(bs, Lc.Run(r)) == Lc.Run(Bodies.ops(bs, r)) : Lb.Labels}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.trans(Lb.Labels,
        Lk.Labels.of(rest, Lk.Labels.words(ws, Lc.Run(r))),
        Lk.Labels.of(rest, Lc.Run(Words.ops(ws, r))),
        Lc.Run(Bodies.ops(rest, Words.ops(ws, r))),
        Equal.cong(Lb.Labels, Lb.Labels, ls => Lk.Labels.of(rest, ls), Lk.Labels.words(ws, Lc.Run(r)), Lc.Run(Words.ops(ws, r)), labels.words.run(ws, r)),
        labels.of.run(rest, Words.ops(ws, r)))

def count.more.keep(c: Cmp, +n: Nat, h: Ll.Pos(n)) -> Ll.Pos(Lc.Pick(c, 1n+n, n)):
  match c:
    case EQ{}:
      {==}
    case LT{}:
      h
    case GT{}:
      h

def ops.more.keep(+j: Re.Bs(), +r: Lc.Ops(), +k: Re.Bs(), h: Ll.Pos(Lc.Count(r, k))) ->
  Ll.Pos(Lc.Count(Con{Lc.Op.more{j}, r}, k)):
  count.more.keep(Lb.Name.cmp(k, j), Lc.Count(r, k), h)

def ops.more.here(+k: Re.Bs(), +r: Lc.Ops()) -> Ll.Pos(Lc.Count(Con{Lc.Op.more{k}, r}, k)):
  %Equal.sym(Cmp, Lb.Name.cmp(k, k), EQ{}, Ln.name.refl(k)) : Ll.Pos(Lc.Pick(_, 1n+Lc.Count(r, k), Lc.Count(r, k)))
  {==}

def words.ops.keep(ws: List<&2, Cd.Word32>, +r: Lc.Ops(), +k: Re.Bs(), h: Ll.Pos(Lc.Count(r, k))) ->
  Ll.Pos(Lc.Count(Words.ops(ws, r), k)):
  match ws:
    case Nil{}:
      h
    case Con{Cd.Word32.label{+j}, +rest}:
      words.ops.keep(rest, Con{Lc.Op.more{j}, r}, k, ops.more.keep(j, r, k, h))
    case Con{Cd.Word32.high{+j, _}, +rest}:
      words.ops.keep(rest, Con{Lc.Op.more{j}, r}, k, ops.more.keep(j, r, k, h))
    case Con{Cd.Word32.k{_}, +rest}:
      words.ops.keep(rest, r, k, h)
    case Con{Cd.Word32.fn{_}, +rest}:
      words.ops.keep(rest, r, k, h)

def bodies.ops.keep(bs: List<&2, Cd.Body>, +r: Lc.Ops(), +k: Re.Bs(), h: Ll.Pos(Lc.Count(r, k))) ->
  Ll.Pos(Lc.Count(Bodies.ops(bs, r), k)):
  match bs:
    case Nil{}:
      h
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      bodies.ops.keep(rest, Words.ops(ws, r), k, words.ops.keep(ws, r, k, h))

# Unused label -> number 0 (so number > 63 implies in use)
# --------------------------------------------------------

def first.look.if(b: Bool, +j: Re.Bs(), +c: Nat, +rest: Lc.Uses(), +k: Re.Bs(),
  eb: {Sd.Name.is_eq(j, k) == b : Bool},
  e0: {Lb.Sorted.find.if(Lb.Use, Lb.Name.cmp(k, j), Lb.Use{j, c}, u => Lc.Look(rest, k)) == None{} : Maybe<&2, Lb.Use>}) ->
  {b == False{} : Bool}:
  match b eb:
    case True{} ht:
      K.none.some(Lb.Use, {True{} == False{} : Bool}, Lb.Use{j, c},
        Equal.sym(Maybe<&2, Lb.Use>, Some{Lb.Use{j, c}}, None{},
          (%Ll.cmp.same(j, k, ht) : {Lb.Sorted.find.if(Lb.Use, _, Lb.Use{j, c}, u => Lc.Look(rest, k)) == None{} : Maybe<&2, Lb.Use>}; e0)))
    case False{} _:
      {==}

def first.look(us: Lc.Uses(), +k: Re.Bs(), e: {Lc.Look(us, k) == None{} : Maybe<&2, Lb.Use>}) ->
  {Lb.Uses.is_first(us, k) == False{} : Bool}:
  match us e:
    case Nil{} _:
      {==}
    case Con{Lb.Use{+j, +c}, +rest} e0:
      first.look.if(Sd.Name.is_eq(j, k), j, c, rest, k, {==}, e0)

def low.mem.names(ks: Lc.Names(), +k: Re.Bs(), h: S.All(Re.Bs(), ks, y => {Lb.Name.cmp(k, y) == LT{} : Cmp})) ->
  {Lc.Mem(ks, k) == False{} : Bool}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} Tuple{h1, hr}:
      %Equal.sym(Cmp, Lb.Name.cmp(k, j), LT{}, h1) : {Bool.or(Cmp.is_eq(_), Lc.Mem(rest, k)) == False{} : Bool}
      low.mem.names(rest, k, hr)

def find.none.mem.if(c: Cmp, +j: Re.Bs(), +rest: Lc.Names(), +k: Re.Bs(),
  ec: {Lb.Name.cmp(k, j) == c : Cmp},
  is_r: S.Is(~Re.Bs(), ~Lb.Name.cmp, rest),
  lo_r: S.Low(~Re.Bs(), ~Lb.Name.cmp, j, rest),
  e: {Lb.Sorted.find.if(Re.Bs(), c, j, u => Lc.Find(rest, k)) == None{} : Maybe<&2, Re.Bs()>},
  ih: {Lc.Find(rest, k) == None{} : Maybe<&2, Re.Bs()>} -> {Lc.Mem(rest, k) == False{} : Bool}) ->
  {Bool.or(Cmp.is_eq(c), Lc.Mem(rest, k)) == False{} : Bool}:
  match c e ec:
    case EQ{} e0 _:
      K.none.some(Re.Bs(), {True{} == False{} : Bool}, j, Equal.sym(Maybe<&2, Re.Bs()>, Some{j}, None{}, e0))
    case LT{} _ ec0:
      low.mem.names(rest, k, S.lows(~Re.Bs(), ~Lb.Name.cmp, ~Lc.name.trans, rest, k, S.low.trans(~Re.Bs(), ~Lb.Name.cmp, ~Lc.name.trans, rest, j, k, lo_r, ec0), is_r))
    case GT{} e0 _:
      ih(e0)

def find.none.mem(ks: Lc.Names(), +k: Re.Bs(), is_k: S.Is(~Re.Bs(), ~Lb.Name.cmp, ks), e: {Lc.Find(ks, k) == None{} : Maybe<&2, Re.Bs()>}) ->
  {Lc.Mem(ks, k) == False{} : Bool}:
  match ks is_k e:
    case Nil{} _ _:
      {==}
    case Con{+j, +rest} Tuple{lo, +ir} e0:
      find.none.mem.if(Lb.Name.cmp(k, j), j, rest, k, {==}, ir, lo, e0, q => find.none.mem(rest, k, ir, q))

def low.mem.uses(us: Lc.Uses(), +k: Re.Bs(), h: S.All(Lb.Use, us, y => {Lb.Use.cmp(Lb.Use{k, 0n}, y) == LT{} : Cmp})) ->
  {Lc.Mem(Lb.Uses.names(us), k) == False{} : Bool}:
  match us h:
    case Nil{} _:
      {==}
    case Con{Lb.Use{+j, _}, +rest} Tuple{h1, hr}:
      %Equal.sym(Cmp, Lb.Name.cmp(k, j), LT{}, h1) : {Bool.or(Cmp.is_eq(_), Lc.Mem(Lb.Uses.names(rest), k)) == False{} : Bool}
      low.mem.uses(rest, k, hr)

def look.none.mem.if(c: Cmp, +j: Re.Bs(), +n: Nat, +rest: Lc.Uses(), +k: Re.Bs(),
  ec: {Lb.Name.cmp(k, j) == c : Cmp},
  is_r: S.Is(~Lb.Use, ~Lb.Use.cmp, rest),
  lo_r: S.Low(~Lb.Use, ~Lb.Use.cmp, Lb.Use{j, n}, rest),
  e: {Lb.Sorted.find.if(Lb.Use, c, Lb.Use{j, n}, u => Lc.Look(rest, k)) == None{} : Maybe<&2, Lb.Use>},
  ih: {Lc.Look(rest, k) == None{} : Maybe<&2, Lb.Use>} -> {Lc.Mem(Lb.Uses.names(rest), k) == False{} : Bool}) ->
  {Bool.or(Cmp.is_eq(c), Lc.Mem(Lb.Uses.names(rest), k)) == False{} : Bool}:
  match c e ec:
    case EQ{} e0 _:
      K.none.some(Lb.Use, {True{} == False{} : Bool}, Lb.Use{j, n}, Equal.sym(Maybe<&2, Lb.Use>, Some{Lb.Use{j, n}}, None{}, e0))
    case LT{} _ ec0:
      low.mem.uses(rest, k, S.lows(~Lb.Use, ~Lb.Use.cmp, ~Lc.use.trans, rest, Lb.Use{k, 0n}, S.low.trans(~Lb.Use, ~Lb.Use.cmp, ~Lc.use.trans, rest, Lb.Use{j, n}, Lb.Use{k, 0n}, lo_r, ec0), is_r))
    case GT{} e0 _:
      ih(e0)

def look.none.mem(us: Lc.Uses(), +k: Re.Bs(), is_u: S.Is(~Lb.Use, ~Lb.Use.cmp, us), e: {Lc.Look(us, k) == None{} : Maybe<&2, Lb.Use>}) ->
  {Lc.Mem(Lb.Uses.names(us), k) == False{} : Bool}:
  match us is_u e:
    case Nil{} _ _:
      {==}
    case Con{Lb.Use{+j, +n}, +rest} Tuple{lo, +ir} e0:
      look.none.mem.if(Lb.Name.cmp(k, j), j, n, rest, k, {==}, ir, lo, e0, q => look.none.mem(rest, k, ir, q))

def look.none.rest(us: Lc.Uses(), +k: Re.Bs(), is_u: S.Is(~Lb.Use, ~Lb.Use.cmp, us), e: {Lc.Look(us, k) == None{} : Maybe<&2, Lb.Use>}) ->
  {Lc.Mem(Lb.Uses.rest(us), k) == False{} : Bool}:
  match us is_u e:
    case Nil{} _ _:
      {==}
    case Con{Lb.Use{+j, +n}, +rest} Tuple{lo, ir} e0:
      or.f.r(Cmp.is_eq(Lb.Name.cmp(k, j)), Lc.Mem(Lb.Uses.names(rest), k), look.none.mem(Con{Lb.Use{j, n}, rest}, k, (lo, ir), e0))

def zero.number(+os: Lc.Ops(), +k: Re.Bs(), ez: {Lc.Count(os, k) == 0n : Nat}) ->
  {Ll.Num(os, k) == 0 : U32}:
  +ls = Lc.Run(os)
  +us = Lb.Labels.at(ls, Lc.Cell(k))
  +elook : {Lc.Look(us, k) == None{} : Maybe<&2, Lb.Use>} =
    Equal.trans(Maybe<&2, Lb.Use>, Lc.Look(us, k), Lc.Seen(k, Lc.Count(os, k)), None{},
      Lc.at.find(os, k), Equal.cong(Nat, Maybe<&2, Lb.Use>, n => Lc.Seen(k, n), Lc.Count(os, k), 0n, ez))
  +efirst = first.look(us, k, elook)
  +elate = look.none.rest(us, k, Lc.at.is(os, Lc.Cell(k)), elook)
  +efind : {Lc.Find(Lb.Labels.others(ls), k) == None{} : Maybe<&2, Re.Bs()>} =
    Equal.trans(Maybe<&2, Re.Bs()>, Lc.Find(Lb.Labels.others(ls), k), Lc.Also(Lc.Late(ls, k), k, None{}), None{},
      Lc.others.find(os, k), Equal.cong(Bool, Maybe<&2, Re.Bs()>, b => Lc.Also(b, k, None{}), Lc.Late(ls, k), False{}, elate))
  +emem = find.none.mem(Lb.Labels.others(ls), k, Lc.others.is(os), efind)
  %Equal.sym(Bool, Lb.Uses.is_first(us, k), False{}, efirst) : {Lb.Label.index.if(_, U32.or(4194304, Lc.Cell(k)), u => Lb.Label.index(Lb.Labels.others(ls), k, 0)) == 0 : U32}
  Ll.index.none(Lb.Labels.others(ls), k, 0, emem)

def number.pos.go(n: Nat, +os: Lc.Ops(), +k: Re.Bs(), en: {Lc.Count(os, k) == n : Nat},
  h63: {U32.is_lt(63, Ll.Num(os, k)) == True{} : Bool}) -> Ll.Pos(n):
  match n en:
    case 0n ez:
      K.ff(Ll.Pos(0n), (%zero.number(os, k, ez) : {U32.is_lt(63, _) == True{} : Bool}; h63))
    case 1n+_ _:
      {==}

def number.pos(+os: Lc.Ops(), +k: Re.Bs(), h63: {U32.is_lt(63, Ll.Num(os, k)) == True{} : Bool}) -> Ll.Pos(Lc.Count(os, k)):
  number.pos.go(Lc.Count(os, k), os, k, {==}, h63)

# Bools, LabelsOk, Inj, and BodiesLabels
# --------------------------------------

def Bools(+ls: Lb.Labels) -> Data:
  K.P2({Lk.Label.of(Nt.Name.bool(False{}), ls) == 64 : U32},
       {Lk.Label.of(Nt.Name.bool(True{}), ls) == 65 : U32})

def bools.ok(+ls: Lb.Labels) -> Bools(ls):
  ({==}, {==})

def LabelsOk(+ls: Lb.Labels) -> Data:
  Sigma<&2, &2, Lc.Ops(), os => K.P2({ls == Lc.Run(os) : Lb.Labels}, Ll.Few(ls))>

def Inj(+ls: Lb.Labels) -> Data:
  LabelsOk(ls)

def label.of.bounds.if(bf: Bool, bt: Bool, +os: Lc.Ops(), +k: Re.Bs(),
  +f: Ll.Few(Lc.Run(os)), p: Ll.Pos(Lc.Count(os, k))) ->
  K.P2({U32.is_lt(63, Lk.Label.of.if(bf, 64, u => Lk.Label.of.if(bt, 65, v => Ll.Num(os, k)))) == True{} : Bool},
       {U32.is_lt(Lk.Label.of.if(bf, 64, u => Lk.Label.of.if(bt, 65, v => Ll.Num(os, k))), 16777216) == True{} : Bool}):
  match bf bt:
    case True{} _:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      (Q.lt.le.trans(63, 66, Ll.Num(os, k), {==}, Ll.number.big(os, k, f, p)), Ll.number.flat(os, k, f))

def label.of.bounds(+os: Lc.Ops(), +k: Re.Bs(), +f: Ll.Few(Lc.Run(os)), p: Ll.Pos(Lc.Count(os, k))) ->
  K.P2({U32.is_lt(63, Lk.Label.of(k, Lc.Run(os))) == True{} : Bool},
       {U32.is_lt(Lk.Label.of(k, Lc.Run(os)), 16777216) == True{} : Bool}):
  label.of.bounds.if(Sd.Name.is_eq(k, Nt.Name.bool(False{})), Sd.Name.is_eq(k, Nt.Name.bool(True{})), os, k, f, p)

def label.of.is(+ps: Pl.Places, +os: Lc.Ops(), +k: Re.Bs(), +f: Ll.Few(Lc.Run(os)), p: Ll.Pos(Lc.Count(os, k))) ->
  Re.Label(Re.Nums{ps, Lc.Run(os)}, k):
  (Lk.Label.of(k, Lc.Run(os)), ({==}, label.of.bounds(os, k, f, p)))

def num.ne64(-G: Type, +os: Lc.Ops(), +k: Re.Bs(), +f: Ll.Few(Lc.Run(os)), +e: {Ll.Num(os, k) == 64 : U32}) -> G:
  +p = number.pos(os, k, (%Equal.sym(U32, Ll.Num(os, k), 64, e) : {U32.is_lt(63, _) == True{} : Bool}; {==}))
  K.ff(G, (%e : {U32.is_le(66, _) == True{} : Bool}; Ll.number.big(os, k, f, p)))

def num.ne65(-G: Type, +os: Lc.Ops(), +k: Re.Bs(), +f: Ll.Few(Lc.Run(os)), +e: {Ll.Num(os, k) == 65 : U32}) -> G:
  +p = number.pos(os, k, (%Equal.sym(U32, Ll.Num(os, k), 65, e) : {U32.is_lt(63, _) == True{} : Bool}; {==}))
  K.ff(G, (%e : {U32.is_le(66, _) == True{} : Bool}; Ll.number.big(os, k, f, p)))

def u32.ne6465(-G: Type, e: {64 == 65 : U32}) -> G:
  K.ff(G, Equal.cong(U32, Bool, u => U32.is_eq(u, 64), 65, 64, Equal.sym(U32, 64, 65, e)))

def inj.cases(jf: Bool, jt: Bool, kf: Bool, kt: Bool, +os: Lc.Ops(), +f: Ll.Few(Lc.Run(os)), +j: Re.Bs(), +k: Re.Bs(), +x: U32,
  ejf: {Sd.Name.is_eq(j, Nt.Name.bool(False{})) == jf : Bool},
  ejt: {Sd.Name.is_eq(j, Nt.Name.bool(True{})) == jt : Bool},
  ekf: {Sd.Name.is_eq(k, Nt.Name.bool(False{})) == kf : Bool},
  ekt: {Sd.Name.is_eq(k, Nt.Name.bool(True{})) == kt : Bool},
  hj: {Lk.Label.of.if(jf, 64, u => Lk.Label.of.if(jt, 65, v => Ll.Num(os, j))) == x : U32},
  hk: {Lk.Label.of.if(kf, 64, u => Lk.Label.of.if(kt, 65, v => Ll.Num(os, k))) == x : U32},
  +h63: {U32.is_lt(63, x) == True{} : Bool}) -> {j == k : Re.Bs()}:
  match jf jt kf kt ejf ejt ekf ekt hj hk:
    case True{} _ True{} _ e1 _ e2 _ _ _:
      Equal.trans(Re.Bs(), j, Nt.Name.bool(False{}), k, Nmp.name.eq(j, Nt.Name.bool(False{}), e1), Equal.sym(Re.Bs(), k, Nt.Name.bool(False{}), Nmp.name.eq(k, Nt.Name.bool(False{}), e2)))
    case True{} _ False{} True{} _ _ _ _ e1 e2:
      u32.ne6465({j == k : Re.Bs()}, Equal.trans(U32, 64, x, 65, e1, Equal.sym(U32, 65, x, e2)))
    case True{} _ False{} False{} _ _ _ _ e1 e2:
      num.ne64({j == k : Re.Bs()}, os, k, f, Equal.trans(U32, Ll.Num(os, k), x, 64, e2, Equal.sym(U32, 64, x, e1)))
    case False{} True{} True{} _ _ _ _ _ e1 e2:
      u32.ne6465({j == k : Re.Bs()}, Equal.trans(U32, 64, x, 65, e2, Equal.sym(U32, 65, x, e1)))
    case False{} True{} False{} True{} _ e1 _ e2 _ _:
      Equal.trans(Re.Bs(), j, Nt.Name.bool(True{}), k, Nmp.name.eq(j, Nt.Name.bool(True{}), e1), Equal.sym(Re.Bs(), k, Nt.Name.bool(True{}), Nmp.name.eq(k, Nt.Name.bool(True{}), e2)))
    case False{} True{} False{} False{} _ _ _ _ e1 e2:
      num.ne65({j == k : Re.Bs()}, os, k, f, Equal.trans(U32, Ll.Num(os, k), x, 65, e2, Equal.sym(U32, 65, x, e1)))
    case False{} False{} True{} _ _ _ _ _ e1 e2:
      num.ne64({j == k : Re.Bs()}, os, j, f, Equal.trans(U32, Ll.Num(os, j), x, 64, e1, Equal.sym(U32, 64, x, e2)))
    case False{} False{} False{} True{} _ _ _ _ e1 e2:
      num.ne65({j == k : Re.Bs()}, os, j, f, Equal.trans(U32, Ll.Num(os, j), x, 65, e1, Equal.sym(U32, 65, x, e2)))
    case False{} False{} False{} False{} _ _ _ _ +e1 +e2:
      +pj = number.pos(os, j, (%Equal.sym(U32, Ll.Num(os, j), x, e1) : {U32.is_lt(63, _) == True{} : Bool}; h63))
      +pk = number.pos(os, k, (%Equal.sym(U32, Ll.Num(os, k), x, e2) : {U32.is_lt(63, _) == True{} : Bool}; h63))
      Ll.number.two(os, j, k, f, pj, pk, Equal.trans(U32, Ll.Num(os, j), x, Ll.Num(os, k), e1, Equal.sym(U32, Ll.Num(os, k), x, e2)))

# LAW: Label.of is injective on labels with number > 63
def inj.get(+ls: Lb.Labels, +j: Re.Bs(), +k: Re.Bs(), +x: U32,
  hu: Inj(ls), hj: {Lk.Label.of(j, ls) == x : U32}, hk: {Lk.Label.of(k, ls) == x : U32},
  h63: {U32.is_lt(63, x) == True{} : Bool}) -> {j == k : Re.Bs()}:
  (+os, (+erun, hf)) = hu
  +hf0 : Ll.Few(Lc.Run(os)) = (%erun : Ll.Few(_); hf)
  +hj0 : {Lk.Label.of(j, Lc.Run(os)) == x : U32} = (%erun : {Lk.Label.of(j, _) == x : U32}; hj)
  +hk0 : {Lk.Label.of(k, Lc.Run(os)) == x : U32} = (%erun : {Lk.Label.of(k, _) == x : U32}; hk)
  inj.cases(Sd.Name.is_eq(j, Nt.Name.bool(False{})), Sd.Name.is_eq(j, Nt.Name.bool(True{})),
    Sd.Name.is_eq(k, Nt.Name.bool(False{})), Sd.Name.is_eq(k, Nt.Name.bool(True{})),
    os, hf0, j, k, x, {==}, {==}, {==}, {==}, hj0, hk0, h63)

def WordsLabels(ws: List<&2, Cd.Word32>, +n: Re.Nums) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Cd.Word32.label{k}, rest}:
      K.P2(Re.Label(n, k), WordsLabels(rest, n))
    case Con{Cd.Word32.high{k, _}, rest}:
      K.P2(Re.Label(n, k), WordsLabels(rest, n))
    case Con{_, rest}:
      WordsLabels(rest, n)

def BodiesLabels(bs: List<&2, Cd.Body>, +n: Re.Nums) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, _, _, ws}, rest}:
      K.P2(WordsLabels(ws, n), BodiesLabels(rest, n))

def words.labels.go(ws: List<&2, Cd.Word32>, +r: Lc.Ops(), +rest_b: List<&2, Cd.Body>, +ps: Pl.Places,
  +f: Ll.Few(Lc.Run(Bodies.ops(rest_b, Words.ops(ws, r))))) ->
  WordsLabels(ws, Re.Nums{ps, Lc.Run(Bodies.ops(rest_b, Words.ops(ws, r)))}):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Cd.Word32.label{+k}, +rest}:
      (label.of.is(ps, Bodies.ops(rest_b, Words.ops(rest, Con{Lc.Op.more{k}, r})), k, f,
         bodies.ops.keep(rest_b, Words.ops(rest, Con{Lc.Op.more{k}, r}), k,
           words.ops.keep(rest, Con{Lc.Op.more{k}, r}, k, ops.more.here(k, r)))),
       words.labels.go(rest, Con{Lc.Op.more{k}, r}, rest_b, ps, f))
    case Con{Cd.Word32.high{+k, _}, +rest}:
      (label.of.is(ps, Bodies.ops(rest_b, Words.ops(rest, Con{Lc.Op.more{k}, r})), k, f,
         bodies.ops.keep(rest_b, Words.ops(rest, Con{Lc.Op.more{k}, r}), k,
           words.ops.keep(rest, Con{Lc.Op.more{k}, r}, k, ops.more.here(k, r)))),
       words.labels.go(rest, Con{Lc.Op.more{k}, r}, rest_b, ps, f))
    case Con{Cd.Word32.k{_}, +rest}:
      words.labels.go(rest, r, rest_b, ps, f)
    case Con{Cd.Word32.fn{_}, +rest}:
      words.labels.go(rest, r, rest_b, ps, f)

def bodies.labels.go(bs: List<&2, Cd.Body>, +r: Lc.Ops(), +ps: Pl.Places,
  +f: Ll.Few(Lc.Run(Bodies.ops(bs, r)))) ->
  BodiesLabels(bs, Re.Nums{ps, Lc.Run(Bodies.ops(bs, r))}):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      (words.labels.go(ws, r, rest, ps, f), bodies.labels.go(rest, Words.ops(ws, r), ps, f))

# LAW: Labels.of starting from Lb.Labels.none() satisfies LabelsOk and BodiesLabels when Labels.fit holds
def labels.program(+bs: List<&2, Cd.Body>, +ps: Pl.Places,
  +hres: {Lk.Labels.fit(Lk.Labels.of(bs, Lb.Labels.none())) == True{} : Bool}) ->
  K.P2(LabelsOk(Lk.Labels.of(bs, Lb.Labels.none())),
    BodiesLabels(bs, Re.Nums{ps, Lk.Labels.of(bs, Lb.Labels.none())})):
  +ls = Lk.Labels.of(bs, Lb.Labels.none())
  +os = Bodies.ops(bs, Nil{})
  +erun : {ls == Lc.Run(os) : Lb.Labels} = labels.of.run(bs, Nil{})
  +hf : Ll.Few(ls) = labels.fit.few(ls, hres)
  +hfr : Ll.Few(Lc.Run(os)) = (%erun : Ll.Few(_); hf)
  ((os, (erun, hf)),
   (%Equal.sym(Lb.Labels, ls, Lc.Run(os), erun) : BodiesLabels(bs, Re.Nums{ps, _}); bodies.labels.go(bs, Nil{}, ps, hfr)))

# Pigeonhole bound on Lb.Labels.others (for Build/proofs/{plain_labs,status}.bend)
# --------------------------------------------------------------------------------

def Name.has(xs: Lc.Names(), +k: Re.Bs()) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(Sd.Name.is_eq(x, k), Name.has(rest, k))

def Name.rem(xs: Lc.Names(), +k: Re.Bs()) -> Lc.Names():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +rest}:
      Bool.pick(Lc.Names(), Sd.Name.is_eq(x, k), Name.rem(rest, k), Con{x, Name.rem(rest, k)})

def rem.len.if(b: Bool, +x: Re.Bs(), +rest: Lc.Names(), +k: Re.Bs(), ih: {Nat.is_le(Ll.Len(Name.rem(rest, k)), Ll.Len(rest)) == True{} : Bool}) ->
  {Nat.is_le(Ll.Len(Bool.pick(Lc.Names(), b, Name.rem(rest, k), Con{x, Name.rem(rest, k)})), 1n+Ll.Len(rest)) == True{} : Bool}:
  match b:
    case True{}:
      K.le.succ(Ll.Len(Name.rem(rest, k)), Ll.Len(rest), ih)
    case False{}:
      ih

def rem.len.le(xs: Lc.Names(), +k: Re.Bs()) -> {Nat.is_le(Ll.Len(Name.rem(xs, k)), Ll.Len(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      rem.len.if(Sd.Name.is_eq(x, k), x, rest, k, rem.len.le(rest, k))

def rem.len.lt.if(b: Bool, +x: Re.Bs(), +rest: Lc.Names(), +k: Re.Bs(),
  h: {Bool.or(b, Name.has(rest, k)) == True{} : Bool},
  ih: {Name.has(rest, k) == True{} : Bool} -> {Nat.is_le(1n+Ll.Len(Name.rem(rest, k)), Ll.Len(rest)) == True{} : Bool}) ->
  {Nat.is_le(1n+Ll.Len(Bool.pick(Lc.Names(), b, Name.rem(rest, k), Con{x, Name.rem(rest, k)})), 1n+Ll.Len(rest)) == True{} : Bool}:
  match b h:
    case True{} _:
      rem.len.le(rest, k)
    case False{} h0:
      ih(h0)

def rem.len.lt(xs: Lc.Names(), +k: Re.Bs(), h: {Name.has(xs, k) == True{} : Bool}) ->
  {Nat.is_le(1n+Ll.Len(Name.rem(xs, k)), Ll.Len(xs)) == True{} : Bool}:
  match xs h:
    case Nil{} h0:
      K.ff({Nat.is_le(1n, 0n) == True{} : Bool}, h0)
    case Con{+x, +rest} h0:
      rem.len.lt.if(Sd.Name.is_eq(x, k), x, rest, k, h0, q => rem.len.lt(rest, k, q))

def or.mono(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool}, f: {b == True{} : Bool} -> {c == True{} : Bool}) ->
  {Bool.or(a, c) == True{} : Bool}:
  match a h:
    case True{} _:
      {==}
    case False{} h0:
      f(h0)

def rem.has.if(b: Bool, +x: Re.Bs(), +rest: Lc.Names(), +k: Re.Bs(), +j: Re.Bs(),
  eb: {Sd.Name.is_eq(x, k) == b : Bool},
  hne: {Lb.Name.cmp(k, j) == LT{} : Cmp},
  h: {Bool.or(Sd.Name.is_eq(x, j), Name.has(rest, j)) == True{} : Bool},
  ih: {Name.has(rest, j) == True{} : Bool} -> {Name.has(Name.rem(rest, k), j) == True{} : Bool}) ->
  {Name.has(Bool.pick(Lc.Names(), b, Name.rem(rest, k), Con{x, Name.rem(rest, k)}), j) == True{} : Bool}:
  match b eb:
    case True{} eb0:
      +exk = Nmp.name.eq(x, k, eb0)
      +h1 : {Sd.Name.is_eq(x, j) == False{} : Bool} =
        (%Equal.sym(Re.Bs(), x, k, exk) : {Sd.Name.is_eq(_, j) == False{} : Bool};
         %Equal.sym(Bool, Sd.Name.is_eq(k, j), Cmp.is_eq(Lb.Name.cmp(j, k)), Ll.same.names(k, j)) : {_ == False{} : Bool};
         %Equal.sym(Cmp, Lb.Name.cmp(j, k), Ord1.flip(Lb.Name.cmp(k, j)), Ln.name.flip(k, j)) : {Cmp.is_eq(_) == False{} : Bool};
         %Equal.sym(Cmp, Lb.Name.cmp(k, j), LT{}, hne) : {Cmp.is_eq(Ord1.flip(_)) == False{} : Bool}; {==})
      ih((%h1 : {Bool.or(_, Name.has(rest, j)) == True{} : Bool}; h))
    case False{} _:
      or.mono(Sd.Name.is_eq(x, j), Name.has(rest, j), Name.has(Name.rem(rest, k), j), h, ih)

def rem.has(xs: Lc.Names(), +k: Re.Bs(), +j: Re.Bs(),
  +hne: {Lb.Name.cmp(k, j) == LT{} : Cmp},
  h: {Name.has(xs, j) == True{} : Bool}) -> {Name.has(Name.rem(xs, k), j) == True{} : Bool}:
  match xs h:
    case Nil{} h0:
      K.ff({False{} == True{} : Bool}, h0)
    case Con{+x, +rest} h0:
      rem.has.if(Sd.Name.is_eq(x, k), x, rest, k, j, {==}, hne, h0, q => rem.has(rest, k, j, hne, q))

def all.rem(ks: Lc.Names(), +xs: Lc.Names(), +k: Re.Bs(),
  hlt: S.All(Re.Bs(), ks, j => {Lb.Name.cmp(k, j) == LT{} : Cmp}),
  hin: S.All(Re.Bs(), ks, j => {Name.has(xs, j) == True{} : Bool})) ->
  S.All(Re.Bs(), ks, j => {Name.has(Name.rem(xs, k), j) == True{} : Bool}):
  match ks hlt hin:
    case Nil{} _ _:
      Unit{}
    case Con{+j, +rest} Tuple{h1, hlt_r} Tuple{hi1, hin_r}:
      (rem.has(xs, k, j, h1, hi1), all.rem(rest, xs, k, hlt_r, hin_r))

# LAW: a strictly sorted list whose elements all occur in xs has length <= Len(xs)
def sorted.len.le(ks: Lc.Names(), +xs: Lc.Names(),
  is_k: S.Is(~Re.Bs(), ~Lb.Name.cmp, ks),
  hin: S.All(Re.Bs(), ks, j => {Name.has(xs, j) == True{} : Bool})) ->
  {Nat.is_le(Ll.Len(ks), Ll.Len(xs)) == True{} : Bool}:
  match ks is_k hin:
    case Nil{} _ _:
      match xs:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case Con{+k, +rest} Tuple{lo, +ir} Tuple{hk, hr}:
      +hlt = S.lows(~Re.Bs(), ~Lb.Name.cmp, ~Lc.name.trans, rest, k, lo, ir)
      +hih = sorted.len.le(rest, Name.rem(xs, k), ir, all.rem(rest, xs, k, hlt, hr))
      K.le.trans(1n+Ll.Len(rest), 1n+Ll.Len(Name.rem(xs, k)), Ll.Len(xs), hih, rem.len.lt(xs, k, hk))

def Ops.in(os: Lc.Ops(), +xs: Lc.Names()) -> Data:
  match os:
    case Nil{}:
      Unit
    case Con{Lc.Op.more{k}, rest}:
      K.P2({Name.has(xs, k) == True{} : Bool}, Ops.in(rest, xs))
    case Con{Lc.Op.less{_}, rest}:
      Ops.in(rest, xs)

def pos.ops.in.if(c: Cmp, +j: Re.Bs(), +rest: Lc.Ops(), +k: Re.Bs(), +xs: Lc.Names(),
  ec: {Lb.Name.cmp(k, j) == c : Cmp},
  hj: {Name.has(xs, j) == True{} : Bool},
  hp: Ll.Pos(Lc.Pick(c, 1n+Lc.Count(rest, k), Lc.Count(rest, k))),
  ih: Ll.Pos(Lc.Count(rest, k)) -> {Name.has(xs, k) == True{} : Bool}) ->
  {Name.has(xs, k) == True{} : Bool}:
  match c ec hp:
    case EQ{} ec0 _:
      %Equal.sym(Re.Bs(), k, j, Ln.name.eq(k, j, ec0)) : {Name.has(xs, _) == True{} : Bool}
      hj
    case LT{} _ hp0:
      ih(hp0)
    case GT{} _ hp0:
      ih(hp0)

def pos.ops.less(n: Nat, c: Cmp, h: Ll.Pos(Lc.Pick(c, Lc.Less(n), n))) -> Ll.Pos(n):
  match n c h:
    case 0n EQ{} h0:
      h0
    case 0n LT{} h0:
      h0
    case 0n GT{} h0:
      h0
    case 1n+_ _ _:
      {==}

def pos.ops.in(os: Lc.Ops(), +k: Re.Bs(), +xs: Lc.Names(),
  ho: Ops.in(os, xs), hp: Ll.Pos(Lc.Count(os, k))) -> {Name.has(xs, k) == True{} : Bool}:
  match os ho hp:
    case Nil{} _ hp0:
      K.ft({Name.has(xs, k) == True{} : Bool}, hp0)
    case Con{Lc.Op.more{+j}, +rest} Tuple{hj, hr} hp0:
      pos.ops.in.if(Lb.Name.cmp(k, j), j, rest, k, xs, {==}, hj, hp0, q => pos.ops.in(rest, k, xs, hr, q))
    case Con{Lc.Op.less{+j}, +rest} hr hp0:
      pos.ops.in(rest, k, xs, hr, pos.ops.less(Lc.Count(rest, k), Lb.Name.cmp(k, j), hp0))

def others.has.pos.go(n: Nat, +os: Lc.Ops(), +k: Re.Bs(), en: {Lc.Count(os, k) == n : Nat},
  hhas: S.Has(~Re.Bs(), ~Lb.Name.cmp, Lb.Labels.others(Lc.Run(os)), k)) -> Ll.Pos(n):
  match n en:
    case 0n ez:
      +ls = Lc.Run(os)
      +us = Lb.Labels.at(ls, Lc.Cell(k))
      +elook : {Lc.Look(us, k) == None{} : Maybe<&2, Lb.Use>} =
        Equal.trans(Maybe<&2, Lb.Use>, Lc.Look(us, k), Lc.Seen(k, Lc.Count(os, k)), None{},
          Lc.at.find(os, k), Equal.cong(Nat, Maybe<&2, Lb.Use>, m => Lc.Seen(k, m), Lc.Count(os, k), 0n, ez))
      +elate = look.none.rest(us, k, Lc.at.is(os, Lc.Cell(k)), elook)
      +efind : {Lc.Find(Lb.Labels.others(ls), k) == None{} : Maybe<&2, Re.Bs()>} =
        Equal.trans(Maybe<&2, Re.Bs()>, Lc.Find(Lb.Labels.others(ls), k), Lc.Also(Lc.Late(ls, k), k, None{}), None{},
          Lc.others.find(os, k), Equal.cong(Bool, Maybe<&2, Re.Bs()>, b => Lc.Also(b, k, None{}), Lc.Late(ls, k), False{}, elate))
      K.none.some(Re.Bs(), Ll.Pos(0n), k, Equal.trans(Maybe<&2, Re.Bs()>, None{}, Lc.Find(Lb.Labels.others(ls), k), Some{k}, Equal.sym(Maybe<&2, Re.Bs()>, Lc.Find(Lb.Labels.others(ls), k), None{}, efind), hhas))
    case 1n+_ _:
      {==}

def others.all.in(ks: Lc.Names(), +os: Lc.Ops(), +xs: Lc.Names(),
  +ho: Ops.in(os, xs),
  hall: S.All(Re.Bs(), ks, k => S.Has(~Re.Bs(), ~Lb.Name.cmp, Lb.Labels.others(Lc.Run(os)), k))) ->
  S.All(Re.Bs(), ks, k => {Name.has(xs, k) == True{} : Bool}):
  match ks hall:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{hk, hr}:
      (pos.ops.in(os, k, xs, ho, others.has.pos.go(Lc.Count(os, k), os, k, {==}, hk)), others.all.in(rest, os, xs, ho, hr))

# LAW: if every label in os occurs in xs, then Len(others(Run(os))) <= Len(xs)
def others.le.names(+os: Lc.Ops(), +xs: Lc.Names(), ho: Ops.in(os, xs)) ->
  {Nat.is_le(Ll.Len(Lb.Labels.others(Lc.Run(os))), Ll.Len(xs)) == True{} : Bool}:
  +ks = Lb.Labels.others(Lc.Run(os))
  +is_k = Lc.others.is(os)
  +hself = S.self.all(~Re.Bs(), ~Lb.Name.cmp, ~Lc.name.flip, ~Lc.name.trans, ~Lc.name.refl, ks, is_k)
  sorted.len.le(ks, xs, is_k, others.all.in(ks, os, xs, ho, hself))

# Fn.key injectivity
# ------------------

def Fn.valid(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.def{_, _, u}:
      N.fits(24n, u)
    case Nt.Fn.rt{u}:
      N.fits(24n, u)

def Bs.head(xs: Re.Bs(), d: Word(8n)) -> Word(8n):
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

def Bs.tail(xs: Re.Bs()) -> Re.Bs():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def bs.con.hd(+x: Word(8n), -y: Word(8n), -xs: Re.Bs(), -ys: Re.Bs(), h: {Con{x, xs} == Con{y, ys} : Re.Bs()}) -> {x == y : Word(8n)}:
  Equal.cong(Re.Bs(), Word(8n), l => Bs.head(l, x), Con{x, xs}, Con{y, ys}, h)

def bs.con.tl(-x: Word(8n), -y: Word(8n), -xs: Re.Bs(), -ys: Re.Bs(), h: {Con{x, xs} == Con{y, ys} : Re.Bs()}) -> {xs == ys : Re.Bs()}:
  Equal.cong(Re.Bs(), Re.Bs(), l => Bs.tail(l), Con{x, xs}, Con{y, ys}, h)

def CatB(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) -> Word(32n):
  W.cat(8n, 24n, b0, W.cat(8n, 16n, b1, W.cat(8n, 8n, b2, b3)))

def byte0.cat(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {Sd.Byte.from_u32(U32{CatB(b0, b1, b2, b3)}) == b0 : Word(8n)}:
  W.low.cat(8n, 24n, b0, W.cat(8n, 16n, b1, W.cat(8n, 8n, b2, b3)))

def byte1.cat(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) ->
  {Sd.Byte.from_u32(U32.shrn(U32{CatB(b0, b1, b2, b3)}, 8n)) == b1 : Word(8n)}:
  match b0 b1 b2 b3:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def byte2.cat(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) ->
  {Sd.Byte.from_u32(U32.shrn(U32{CatB(b0, b1, b2, b3)}, 16n)) == b2 : Word(8n)}:
  match b0 b1 b2 b3:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def catb.eta(w: Word(24n)) -> {W.cat(24n, 8n, w, Word.zero(8n)) == CatB(Sd.Word.low(8n, 16n, w), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w)), Word.zero(8n)) : Word(32n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def u24.catb(+u: Nat, +h: {N.fits(24n, u) == True{} : Bool}) ->
  {U32.from_nat(u) == U32{CatB(Sd.Word.low(8n, 16n, N.from(24n, u)), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, N.from(24n, u))), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, N.from(24n, u))), Word.zero(8n))} : U32}:
  +w = N.from(24n, u)
  Equal.trans(U32, U32.from_nat(u), U32{N.from(32n, u)}, U32{CatB(Sd.Word.low(8n, 16n, w), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w)), Word.zero(8n))},
    N.u32.from(u),
    Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, u), CatB(Sd.Word.low(8n, 16n, w), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w)), Word.zero(8n)),
      Equal.trans(Word(32n), N.from(32n, u), W.cat(24n, 8n, w, Word.zero(8n)),
        CatB(Sd.Word.low(8n, 16n, w), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w)), Word.zero(8n)),
        Equal.trans(Word(32n), N.from(32n, u), Sd.Word.pad(24n, 8n, w), W.cat(24n, 8n, w, Word.zero(8n)),
          Equal.sym(Word(32n), Sd.Word.pad(24n, 8n, w), N.from(32n, u), N.pad(u, 24n, 8n, h)),
          W.pad.cat(24n, 8n, w)),
        catb.eta(w))))

def u24.bytes.inj(+u1: Nat, +u2: Nat,
  +h1: {N.fits(24n, u1) == True{} : Bool}, +h2: {N.fits(24n, u2) == True{} : Bool},
  eb0: {Sd.Byte.from_u32(U32.from_nat(u1)) == Sd.Byte.from_u32(U32.from_nat(u2)) : Word(8n)},
  eb1: {Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)) == Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)) : Word(8n)},
  eb2: {Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)) == Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)) : Word(8n)}) ->
  {u1 == u2 : Nat}:
  +w1 = N.from(24n, u1)
  +w2 = N.from(24n, u2)
  +a0 = Sd.Word.low(8n, 16n, w1)
  +a1 = Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w1))
  +a2 = Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w1))
  +c0 = Sd.Word.low(8n, 16n, w2)
  +c1 = Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w2))
  +c2 = Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w2))
  +e1 = u24.catb(u1, h1)
  +e2 = u24.catb(u2, h2)
  +e0 : {a0 == c0 : Word(8n)} =
    Equal.trans(Word(8n), a0, Sd.Byte.from_u32(U32.from_nat(u1)), c0,
      Equal.trans(Word(8n), a0, Sd.Byte.from_u32(U32{CatB(a0, a1, a2, Word.zero(8n))}), Sd.Byte.from_u32(U32.from_nat(u1)),
        Equal.sym(Word(8n), Sd.Byte.from_u32(U32{CatB(a0, a1, a2, Word.zero(8n))}), a0, byte0.cat(a0, a1, a2, Word.zero(8n))),
        Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(x), U32{CatB(a0, a1, a2, Word.zero(8n))}, U32.from_nat(u1), Equal.sym(U32, U32.from_nat(u1), U32{CatB(a0, a1, a2, Word.zero(8n))}, e1))),
      Equal.trans(Word(8n), Sd.Byte.from_u32(U32.from_nat(u1)), Sd.Byte.from_u32(U32.from_nat(u2)), c0,
        eb0,
        Equal.trans(Word(8n), Sd.Byte.from_u32(U32.from_nat(u2)), Sd.Byte.from_u32(U32{CatB(c0, c1, c2, Word.zero(8n))}), c0,
          Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(x), U32.from_nat(u2), U32{CatB(c0, c1, c2, Word.zero(8n))}, e2),
          byte0.cat(c0, c1, c2, Word.zero(8n)))))
  +em1 : {a1 == c1 : Word(8n)} =
    Equal.trans(Word(8n), a1, Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), c1,
      Equal.trans(Word(8n), a1, Sd.Byte.from_u32(U32.shrn(U32{CatB(a0, a1, a2, Word.zero(8n))}, 8n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)),
        Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(U32{CatB(a0, a1, a2, Word.zero(8n))}, 8n)), a1, byte1.cat(a0, a1, a2, Word.zero(8n))),
        Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 8n)), U32{CatB(a0, a1, a2, Word.zero(8n))}, U32.from_nat(u1), Equal.sym(U32, U32.from_nat(u1), U32{CatB(a0, a1, a2, Word.zero(8n))}, e1))),
      Equal.trans(Word(8n), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), c1,
        eb1,
        Equal.trans(Word(8n), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Sd.Byte.from_u32(U32.shrn(U32{CatB(c0, c1, c2, Word.zero(8n))}, 8n)), c1,
          Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 8n)), U32.from_nat(u2), U32{CatB(c0, c1, c2, Word.zero(8n))}, e2),
          byte1.cat(c0, c1, c2, Word.zero(8n)))))
  +em2 : {a2 == c2 : Word(8n)} =
    Equal.trans(Word(8n), a2, Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), c2,
      Equal.trans(Word(8n), a2, Sd.Byte.from_u32(U32.shrn(U32{CatB(a0, a1, a2, Word.zero(8n))}, 16n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)),
        Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(U32{CatB(a0, a1, a2, Word.zero(8n))}, 16n)), a2, byte2.cat(a0, a1, a2, Word.zero(8n))),
        Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 16n)), U32{CatB(a0, a1, a2, Word.zero(8n))}, U32.from_nat(u1), Equal.sym(U32, U32.from_nat(u1), U32{CatB(a0, a1, a2, Word.zero(8n))}, e1))),
      Equal.trans(Word(8n), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), c2,
        eb2,
        Equal.trans(Word(8n), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), Sd.Byte.from_u32(U32.shrn(U32{CatB(c0, c1, c2, Word.zero(8n))}, 16n)), c2,
          Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 16n)), U32.from_nat(u2), U32{CatB(c0, c1, c2, Word.zero(8n))}, e2),
          byte2.cat(c0, c1, c2, Word.zero(8n)))))
  +ecat : {U32{CatB(a0, a1, a2, Word.zero(8n))} == U32{CatB(c0, c1, c2, Word.zero(8n))} : U32} =
    (%e0 : {U32{CatB(a0, a1, a2, Word.zero(8n))} == U32{CatB(_, c1, c2, Word.zero(8n))} : U32};
     %em1 : {U32{CatB(a0, a1, a2, Word.zero(8n))} == U32{CatB(a0, _, c2, Word.zero(8n))} : U32};
     %em2 : {U32{CatB(a0, a1, a2, Word.zero(8n))} == U32{CatB(a0, a1, _, Word.zero(8n))} : U32};
     {==})
  +eu : {U32.from_nat(u1) == U32.from_nat(u2) : U32} =
    Equal.trans(U32, U32.from_nat(u1), U32{CatB(a0, a1, a2, Word.zero(8n))}, U32.from_nat(u2),
      e1, Equal.trans(U32, U32{CatB(a0, a1, a2, Word.zero(8n))}, U32{CatB(c0, c1, c2, Word.zero(8n))}, U32.from_nat(u2),
        ecat, Equal.sym(U32, U32.from_nat(u2), U32{CatB(c0, c1, c2, Word.zero(8n))}, e2)))
  Equal.trans(Nat, u1, U32.to_nat(U32.from_nat(u1)), u2,
    Equal.sym(Nat, U32.to_nat(U32.from_nat(u1)), u1, U321.to.from(u1, N.fits.more(24n, 8n, u1, h1))),
    Equal.trans(Nat, U32.to_nat(U32.from_nat(u1)), U32.to_nat(U32.from_nat(u2)), u2,
      Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(u1), U32.from_nat(u2), eu),
      U321.to.from(u2, N.fits.more(24n, 8n, u2, h2))))

def key.of.inj(+s1: U32, +s2: U32, +u1: Nat, +u2: Nat, +k1: Re.Bs(), +k2: Re.Bs(),
  +h1: {N.fits(24n, u1) == True{} : Bool}, +h2: {N.fits(24n, u2) == True{} : Bool},
  +heq: {Lk.Key.of(s1, U32.from_nat(u1), k1) == Lk.Key.of(s2, U32.from_nat(u2), k2) : Re.Bs()}) ->
  K.P2({Sd.Byte.from_u32(s1) == Sd.Byte.from_u32(s2) : Word(8n)}, K.P2({u1 == u2 : Nat}, {k1 == k2 : Re.Bs()})):
  +es = bs.con.hd(Sd.Byte.from_u32(s1), Sd.Byte.from_u32(s2),
    Con{Sd.Byte.from_u32(U32.from_nat(u1)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1}}},
    Con{Sd.Byte.from_u32(U32.from_nat(u2)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}}}, heq)
  +t1 = bs.con.tl(Sd.Byte.from_u32(s1), Sd.Byte.from_u32(s2),
    Con{Sd.Byte.from_u32(U32.from_nat(u1)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1}}},
    Con{Sd.Byte.from_u32(U32.from_nat(u2)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}}}, heq)
  +eb0 = bs.con.hd(Sd.Byte.from_u32(U32.from_nat(u1)), Sd.Byte.from_u32(U32.from_nat(u2)),
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1}},
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}}, t1)
  +t2 = bs.con.tl(Sd.Byte.from_u32(U32.from_nat(u1)), Sd.Byte.from_u32(U32.from_nat(u2)),
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1}},
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}}, t1)
  +eb1 = bs.con.hd(Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)),
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1},
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}, t2)
  +t3 = bs.con.tl(Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)),
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1},
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}, t2)
  +eb2 = bs.con.hd(Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k1, k2, t3)
  +ek = bs.con.tl(Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k1, k2, t3)
  (es, (u24.bytes.inj(u1, u2, h1, h2, eb0, eb1, eb2), ek))

def side.byte.inj(s1: Nt.Side, s2: Nt.Side, h: {Sd.Byte.from_u32(Lk.Side.byte(s1)) == Sd.Byte.from_u32(Lk.Side.byte(s2)) : Word(8n)}) -> {s1 == s2 : Nt.Side}:
  match s1 s2 h:
    case Nt.Side.call{} Nt.Side.call{} _:
      {==}
    case Nt.Side.value{} Nt.Side.value{} _:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{} _:
      {==}
    case Nt.Side.call{} Nt.Side.value{} e:
      K.ft({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(0)), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), e))
    case Nt.Side.call{} Nt.Side.tree{} e:
      K.ft({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(0)), Sd.Byte.from_u32(0), Sd.Byte.from_u32(2), e))
    case Nt.Side.value{} Nt.Side.call{} e:
      K.ft({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(1)), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0), e))
    case Nt.Side.value{} Nt.Side.tree{} e:
      K.ft({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(1)), Sd.Byte.from_u32(1), Sd.Byte.from_u32(2), e))
    case Nt.Side.tree{} Nt.Side.call{} e:
      K.ft({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(2)), Sd.Byte.from_u32(2), Sd.Byte.from_u32(0), e))
    case Nt.Side.tree{} Nt.Side.value{} e:
      K.ft({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(2)), Sd.Byte.from_u32(2), Sd.Byte.from_u32(1), e))

def side.not.rt(-G: Type, s: Nt.Side, h: {Sd.Byte.from_u32(Lk.Side.byte(s)) == Sd.Byte.from_u32(3) : Word(8n)}) -> G:
  match s h:
    case Nt.Side.call{} e:
      K.ft(G, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(0)), Sd.Byte.from_u32(0), Sd.Byte.from_u32(3), e))
    case Nt.Side.value{} e:
      K.ft(G, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(1)), Sd.Byte.from_u32(1), Sd.Byte.from_u32(3), e))
    case Nt.Side.tree{} e:
      K.ft(G, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(2)), Sd.Byte.from_u32(2), Sd.Byte.from_u32(3), e))

def fn.key.inj.def(+s1: Nt.Side, +s2: Nt.Side, +k1: Re.Bs(), +k2: Re.Bs(), +u1: Nat, +u2: Nat,
  r: K.P2({Sd.Byte.from_u32(Lk.Side.byte(s1)) == Sd.Byte.from_u32(Lk.Side.byte(s2)) : Word(8n)}, K.P2({u1 == u2 : Nat}, {k1 == k2 : Re.Bs()}))) ->
  {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{s2, k2, u2} : Nt.Fn}:
  (es, (eu, ek)) = r
  %side.byte.inj(s1, s2, es) : {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{_, k2, u2} : Nt.Fn}
  %ek : {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{s1, _, u2} : Nt.Fn}
  %eu : {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{s1, k1, _} : Nt.Fn}
  {==}

def fn.key.inj.rt(+u1: Nat, +u2: Nat,
  r: K.P2({Sd.Byte.from_u32(3) == Sd.Byte.from_u32(3) : Word(8n)}, K.P2({u1 == u2 : Nat}, {Nil{} == Nil{} : Re.Bs()}))) ->
  {Nt.Fn.rt{u1} == Nt.Fn.rt{u2} : Nt.Fn}:
  (_, (eu, _)) = r
  Equal.cong(Nat, Nt.Fn, u => Nt.Fn.rt{u}, u1, u2, eu)

def fn.key.inj.def_rt(-G: Type, +s1: Nt.Side, +u1: Nat, +u2: Nat, +k1: Re.Bs(),
  r: K.P2({Sd.Byte.from_u32(Lk.Side.byte(s1)) == Sd.Byte.from_u32(3) : Word(8n)}, K.P2({u1 == u2 : Nat}, {k1 == Nil{} : Re.Bs()}))) -> G:
  (es, _) = r
  side.not.rt(G, s1, es)

def fn.key.inj.rt_def(-G: Type, +s2: Nt.Side, +u1: Nat, +u2: Nat, +k2: Re.Bs(),
  r: K.P2({Sd.Byte.from_u32(3) == Sd.Byte.from_u32(Lk.Side.byte(s2)) : Word(8n)}, K.P2({u1 == u2 : Nat}, {Nil{} == k2 : Re.Bs()}))) -> G:
  (es, _) = r
  side.not.rt(G, s2, Equal.sym(Word(8n), Sd.Byte.from_u32(3), Sd.Byte.from_u32(Lk.Side.byte(s2)), es))

# LAW: Fn.key is injective on valid functions (whose index fits in 24 bits)
def fn.key.inj(f1: Nt.Fn, f2: Nt.Fn,
  +h1: {Fn.valid(f1) == True{} : Bool}, +h2: {Fn.valid(f2) == True{} : Bool},
  heq: {Lk.Fn.key(f1) == Lk.Fn.key(f2) : Re.Bs()}) -> {f1 == f2 : Nt.Fn}:
  match f1 f2 h1 h2 heq:
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.def{+s2, +k2, +u2} hf1 hf2 e:
      fn.key.inj.def(s1, s2, k1, k2, u1, u2, key.of.inj(Lk.Side.byte(s1), Lk.Side.byte(s2), u1, u2, k1, k2, hf1, hf2, e))
    case Nt.Fn.rt{+u1} Nt.Fn.rt{+u2} hf1 hf2 e:
      fn.key.inj.rt(u1, u2, key.of.inj(3, 3, u1, u2, Nil{}, Nil{}, hf1, hf2, e))
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.rt{+u2} hf1 hf2 e:
      fn.key.inj.def_rt({Nt.Fn.def{s1, k1, u1} == Nt.Fn.rt{u2} : Nt.Fn}, s1, u1, u2, k1, key.of.inj(Lk.Side.byte(s1), 3, u1, u2, k1, Nil{}, hf1, hf2, e))
    case Nt.Fn.rt{+u1} Nt.Fn.def{+s2, +k2, +u2} hf1 hf2 e:
      fn.key.inj.rt_def({Nt.Fn.rt{u1} == Nt.Fn.def{s2, k2, u2} : Nt.Fn}, s2, u1, u2, k2, key.of.inj(3, Lk.Side.byte(s2), u1, u2, Nil{}, k2, hf1, hf2, e))

def fn.key.ne(+f1: Nt.Fn, +f2: Nt.Fn,
  +h1: {Fn.valid(f1) == True{} : Bool}, +h2: {Fn.valid(f2) == True{} : Bool},
  hne: {f1 != f2 : Nt.Fn}) -> {Sd.Name.is_eq(Lk.Fn.key(f1), Lk.Fn.key(f2)) == False{} : Bool}:
  Nmp.name.ne(Lk.Fn.key(f1), Lk.Fn.key(f2), ek => hne(fn.key.inj(f1, f2, h1, h2, ek)))

# Places via place_tree.bend
# --------------------------

# key k does not occur as any body's Fn.key in bs
def KeyAbsent(bs: List<&2, Cd.Body>, +k: Re.Bs()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, _, _}, rest}:
      K.P2({Sd.Name.is_eq(k, Lk.Fn.key(f)) == False{} : Bool}, KeyAbsent(rest, k))

# all bodies in bs have pairwise distinct Fn.keys
def DistinctKeys(bs: List<&2, Cd.Body>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, _, _}, rest}:
      K.P2(KeyAbsent(rest, Lk.Fn.key(f)), DistinctKeys(rest))

# every body in bs has Place.at at its running offset from at
def PlacesAt(bs: List<&2, Cd.Body>, +at: U32, +n: Re.Nums) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, len, _}, rest}:
      K.P2(Re.Place.at(n, f, at), PlacesAt(rest, U32.add(at, len), n))

# Places.of leaves keys absent from bs untouched
def places.absent(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +k: Re.Bs(), ha: KeyAbsent(bs, k)) ->
  {Nm.Trie.get(U32, k, Pt.Places.of(bs, at, t)) == Nm.Trie.get(U32, k, t) : Maybe<&2, U32>}:
  match bs ha:
    case Nil{} _:
      {==}
    case Con{Cd.Body{+f, _, +len, _}, +rest} Tuple{+hne, hrest}:
      Equal.trans(Maybe<&2, U32>,
        Nm.Trie.get(U32, k, Pt.Places.of(rest, U32.add(at, len), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t))),
        Nm.Trie.get(U32, k, Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t)),
        Nm.Trie.get(U32, k, t),
        places.absent(rest, U32.add(at, len), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t), k, hrest),
        Nmp.get.other(U32, k, Lk.Fn.key(f), Some{at}, t, hne))

def places.trie.at(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +full: List<&2, Cd.Body>, +ls: Lb.Labels,
  +et: {Pt.Places.of(bs, at, t) == Pt.Places.of(full, 5, Nm.Trie.empty{}) : Nm.Trie<U32>},
  hd: DistinctKeys(bs)) -> PlacesAt(bs, at, Re.Nums{Lk.Bodies.places(full), ls}):
  match bs et hd:
    case Nil{} _ _:
      Unit{}
    case Con{Cd.Body{+f, _, +len, _}, +rest} +et0 Tuple{habs, hd_r}:
      +t1 = Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t)
      +hp : {Pl.Places.get(Lk.Bodies.places(full), Lk.Fn.key(f), 5) == Some{at} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>,
          Pl.Places.get(Lk.Bodies.places(full), Lk.Fn.key(f), 5),
          Nm.Trie.get(U32, Lk.Fn.key(f), Pt.Places.of(full, 5, Nm.Trie.empty{})), Some{at},
          Pt.tree.is(full, 5, Lk.Fn.key(f)),
          Equal.trans(Maybe<&2, U32>,
            Nm.Trie.get(U32, Lk.Fn.key(f), Pt.Places.of(full, 5, Nm.Trie.empty{})),
            Nm.Trie.get(U32, Lk.Fn.key(f), Pt.Places.of(rest, U32.add(at, len), t1)), Some{at},
            Equal.cong(Nm.Trie<U32>, Maybe<&2, U32>, tr => Nm.Trie.get(U32, Lk.Fn.key(f), tr),
              Pt.Places.of(full, 5, Nm.Trie.empty{}), Pt.Places.of(rest, U32.add(at, len), t1),
              Equal.sym(Nm.Trie<U32>, Pt.Places.of(rest, U32.add(at, len), t1), Pt.Places.of(full, 5, Nm.Trie.empty{}), et0)),
            Equal.trans(Maybe<&2, U32>,
              Nm.Trie.get(U32, Lk.Fn.key(f), Pt.Places.of(rest, U32.add(at, len), t1)),
              Nm.Trie.get(U32, Lk.Fn.key(f), t1), Some{at},
              places.absent(rest, U32.add(at, len), t1, Lk.Fn.key(f), habs),
              Nmp.get.same(U32, Lk.Fn.key(f), Some{at}, t))))
      (hp, places.trie.at(rest, U32.add(at, len), t1, full, ls, et0, hd_r))

# LAW: Bodies.places assigns every distinct-key body its exact running offset from 5
def places.of(+bs: List<&2, Cd.Body>, +ls: Lb.Labels, hd: DistinctKeys(bs)) ->
  PlacesAt(bs, 5, Re.Nums{Lk.Bodies.places(bs), ls}):
  places.trie.at(bs, 5, Nm.Trie.empty{}, bs, ls, {==}, hd)

# Bodies.lack == False -> Re.Place for every Word32.fn
# ----------------------------------------------------

def WordsPlaces(ws: List<&2, Cd.Word32>, +n: Re.Nums) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Cd.Word32.fn{f}, rest}:
      K.P2(Re.Place(n, f), WordsPlaces(rest, n))
    case Con{_, rest}:
      WordsPlaces(rest, n)

def BodiesPlaces(bs: List<&2, Cd.Body>, +n: Re.Nums) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, _, _, ws}, rest}:
      K.P2(WordsPlaces(ws, n), BodiesPlaces(rest, n))

def is_none.some(m: Maybe<&2, U32>, h: {Maybe.is_none(&2, U32, m) == False{} : Bool}) ->
  Sigma<&2, &2, U32, x => {m == Some{x} : Maybe<&2, U32>}>:
  match m h:
    case None{} hf:
      K.ft(Sigma<&2, &2, U32, x => {None{} == Some{x} : Maybe<&2, U32>}>, hf)
    case Some{x} _:
      (x, {==})

# LAW: Words.lack == False implies every Word32.fn in ws has a Re.Place
def words.lack(ws: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels,
  +h: {Lk.Words.lack(ws, ps) == False{} : Bool}) -> WordsPlaces(ws, Re.Nums{ps, ls}):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Word32.fn{+f}, +rest} hl:
      +h1 = or.f.l(Maybe.is_none(&2, U32, Pl.Places.get(ps, Lk.Fn.key(f), 5)), Lk.Words.lack(rest, ps), hl)
      +h2 = or.f.r(Maybe.is_none(&2, U32, Pl.Places.get(ps, Lk.Fn.key(f), 5)), Lk.Words.lack(rest, ps), hl)
      (is_none.some(Pl.Places.get(ps, Lk.Fn.key(f), 5), h1), words.lack(rest, ps, ls, h2))
    case Con{Cd.Word32.k{_}, +rest} hl:
      words.lack(rest, ps, ls, hl)
    case Con{Cd.Word32.label{_}, +rest} hl:
      words.lack(rest, ps, ls, hl)
    case Con{Cd.Word32.high{_, _}, +rest} hl:
      words.lack(rest, ps, ls, hl)

# LAW: Bodies.lack == False implies every Word32.fn in bs has a Re.Place
def bodies.lack(bs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels,
  +h: {Lk.Bodies.lack(bs, ps) == False{} : Bool}) -> BodiesPlaces(bs, Re.Nums{ps, ls}):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{_, _, _, +ws}, +rest} hl:
      +h1 = or.f.l(Lk.Words.lack(ws, ps), Lk.Bodies.lack(rest, ps), hl)
      +h2 = or.f.r(Lk.Words.lack(ws, ps), Lk.Bodies.lack(rest, ps), hl)
      (words.lack(ws, ps, ls, h1), bodies.lack(rest, ps, ls, h2))
