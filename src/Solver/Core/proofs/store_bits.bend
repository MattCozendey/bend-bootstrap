import Base
import ../store.bend as S
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/proofs/shift.bend as Sh
import ./meaning.bend as Mg
import ./places.bend as P
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nums.bend as Nu

# The bits of the numbers of terms and of the masks of rows
# =========================================================

# Word concatenation and shift algebra via bit lists
# --------------------------------------------------

def BL() -> Data:
  List<&2, Bool>

def app(a: BL(), b: BL()) -> BL():
  List.append(&2, Bool, a, b)

def wlist(n: Nat, w: Word(n)) -> BL():
  match n w:
    case 0n WNil{}:
      Nil{}
    case 1n+p WCon{b, t}:
      Con{b, wlist(p, t)}

def bl_hd(x: BL()) -> Bool:
  match x:
    case Nil{}:
      False{}
    case Con{b, _}:
      b

def bl_tl(x: BL()) -> BL():
  match x:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def wlist_inj(n: Nat, a: Word(n), b: Word(n), +h: {wlist(n, a) == wlist(n, b) : BL()}) -> {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      W.con2.eq(p, x, y, t, u, Equal.cong(BL(), Bool, r => bl_hd(r), Con{x, wlist(p, t)}, Con{y, wlist(p, u)}, h),
        wlist_inj(p, t, u, Equal.cong(BL(), BL(), r => bl_tl(r), Con{x, wlist(p, t)}, Con{y, wlist(p, u)}, h)))

def wlist_cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) -> {wlist(Nat.add(n, m), W.cat(n, m, a, b)) == app(wlist(n, a), wlist(m, b)) : BL()}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      Equal.cong(BL(), BL(), r => Con{x, r}, wlist(Nat.add(p, m), W.cat(p, m, t, b)), app(wlist(p, t), wlist(m, b)), wlist_cat(p, m, t, b))

def wlist_pad(n: Nat, w: Word(n)) -> {wlist(1n+n, Word.shr.pad(n, w)) == app(wlist(n, w), Con{False{}, Nil{}}) : BL()}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      Equal.cong(BL(), BL(), r => Con{x, r}, wlist(1n+p, Word.shr.pad(p, t)), app(wlist(p, t), Con{False{}, Nil{}}), wlist_pad(p, t))

def wlist_zero(k: Nat) -> {app(wlist(k, Word.zero(k)), Con{False{}, Nil{}}) == wlist(1n+k, Word.zero(1n+k)) : BL()}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(BL(), BL(), r => Con{False{}, r}, app(wlist(p, Word.zero(p)), Con{False{}, Nil{}}), wlist(1n+p, Word.zero(1n+p)), wlist_zero(p))

def rpad(k: Nat, +m: Nat, w: Word(m)) -> Word(Nat.add(k, m)):
  match k:
    case 0n:
      w
    case 1n++p:
      Word.shr.pad(Nat.add(p, m), rpad(p, m, w))

def wlist_rpad(k: Nat, +m: Nat, +w: Word(m)) -> {wlist(Nat.add(k, m), rpad(k, m, w)) == app(wlist(m, w), wlist(k, Word.zero(k))) : BL()}:
  match k:
    case 0n:
      Equal.sym(BL(), app(wlist(m, w), Nil{}), wlist(m, w), K.app.nil(Bool, wlist(m, w)))
    case 1n++p:
      %wlist_zero(p) : {wlist(1n+Nat.add(p, m), Word.shr.pad(Nat.add(p, m), rpad(p, m, w))) == app(wlist(m, w), _) : BL()}
      %K.app.assoc(Bool, wlist(m, w), wlist(p, Word.zero(p)), Con{False{}, Nil{}}) : {wlist(1n+Nat.add(p, m), Word.shr.pad(Nat.add(p, m), rpad(p, m, w))) == _ : BL()}
      %Equal.sym(BL(), wlist(1n+Nat.add(p, m), Word.shr.pad(Nat.add(p, m), rpad(p, m, w))), app(wlist(Nat.add(p, m), rpad(p, m, w)), Con{False{}, Nil{}}), wlist_pad(Nat.add(p, m), rpad(p, m, w))) : {_ == app(app(wlist(m, w), wlist(p, Word.zero(p))), Con{False{}, Nil{}}) : BL()}
      Equal.cong(BL(), BL(), r => app(r, Con{False{}, Nil{}}), wlist(Nat.add(p, m), rpad(p, m, w)), app(wlist(m, w), wlist(p, Word.zero(p))), wlist_rpad(p, m, w))

def u32_eq(-a: Word(Nu.n32()), -b: Word(Nu.n32()), h: {a == b : Word(Nu.n32())}) -> {U32{a} == U32{b} : U32}:
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, a, b, h)

def shr_pad_comm(n: Nat, w: Word(n)) -> {Word.shr(1n+n, Word.shr.pad(n, w)) == Word.shr.pad(n, Word.shr(n, w)) : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{_, _}:
      {==}

def shr_by_pad(+n: Nat, k: Nat, +w: Word(n)) -> {Sd.Word.shr_by(1n+n, k, Word.shr.pad(n, w)) == Word.shr.pad(n, Sd.Word.shr_by(n, k, w)) : Word(1n+n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Word(1n+n), Word.shr(1n+n, Word.shr.pad(n, w)), Word.shr.pad(n, Word.shr(n, w)), shr_pad_comm(n, w)) : {Sd.Word.shr_by(1n+n, p, _) == Word.shr.pad(n, Sd.Word.shr_by(n, p, Word.shr(n, w))) : Word(1n+n)}
      shr_by_pad(n, p, Word.shr(n, w))

def shr_by_cat(k: Nat, +m: Nat, a: Word(k), +b: Word(m)) -> {Sd.Word.shr_by(Nat.add(k, m), k, W.cat(k, m, a, b)) == rpad(k, m, b) : Word(Nat.add(k, m))}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{_, +t}:
      %Equal.sym(Word(1n+Nat.add(p, m)), Sd.Word.shr_by(1n+Nat.add(p, m), p, Word.shr.pad(Nat.add(p, m), W.cat(p, m, t, b))), Word.shr.pad(Nat.add(p, m), Sd.Word.shr_by(Nat.add(p, m), p, W.cat(p, m, t, b))), shr_by_pad(Nat.add(p, m), p, W.cat(p, m, t, b))) : {_ == Word.shr.pad(Nat.add(p, m), rpad(p, m, b)) : Word(1n+Nat.add(p, m))}
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), x => Word.shr.pad(Nat.add(p, m), x), Sd.Word.shr_by(Nat.add(p, m), p, W.cat(p, m, t, b)), rpad(p, m, b), shr_by_cat(p, m, t, b))

def shl_put_pad(n: Nat, +c: Bool, w: Word(n)) -> {Word.shl.put(1n+n, c, Word.shr.pad(n, w)) == WCon{c, w} : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con.eq(1n+p, c, Word.shl.put(1n+p, b, Word.shr.pad(p, t)), WCon{b, t}, shl_put_pad(p, b, t))

def shl_pad(n: Nat, w: Word(n)) -> {Word.shl(1n+n, Word.shr.pad(n, w)) == WCon{False{}, w} : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con.eq(1n+p, False{}, Word.shl.put(1n+p, b, Word.shr.pad(p, t)), WCon{b, t}, shl_put_pad(p, b, t))

def shl_false(n: Nat, w: Word(n)) -> {Word.shl(1n+n, WCon{False{}, w}) == WCon{False{}, Word.shl(n, w)} : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{_, _}:
      {==}

def shl_by_false(+n: Nat, k: Nat, +w: Word(n)) -> {Sd.Word.shl_by(1n+n, k, WCon{False{}, w}) == WCon{False{}, Sd.Word.shl_by(n, k, w)} : Word(1n+n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Word(1n+n), Word.shl(1n+n, WCon{False{}, w}), WCon{False{}, Word.shl(n, w)}, shl_false(n, w)) : {Sd.Word.shl_by(1n+n, p, _) == WCon{False{}, Sd.Word.shl_by(n, p, Word.shl(n, w))} : Word(1n+n)}
      shl_by_false(n, p, Word.shl(n, w))

def shl_by_rpad(k: Nat, +m: Nat, +b: Word(m)) -> {Sd.Word.shl_by(Nat.add(k, m), k, rpad(k, m, b)) == W.cat(k, m, Word.zero(k), b) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Word(1n+Nat.add(p, m)), Word.shl(1n+Nat.add(p, m), Word.shr.pad(Nat.add(p, m), rpad(p, m, b))), WCon{False{}, rpad(p, m, b)}, shl_pad(Nat.add(p, m), rpad(p, m, b))) : {Sd.Word.shl_by(1n+Nat.add(p, m), p, _) == WCon{False{}, W.cat(p, m, Word.zero(p), b)} : Word(1n+Nat.add(p, m))}
      %Equal.sym(Word(1n+Nat.add(p, m)), Sd.Word.shl_by(1n+Nat.add(p, m), p, WCon{False{}, rpad(p, m, b)}), WCon{False{}, Sd.Word.shl_by(Nat.add(p, m), p, rpad(p, m, b))}, shl_by_false(Nat.add(p, m), p, rpad(p, m, b))) : {_ == WCon{False{}, W.cat(p, m, Word.zero(p), b)} : Word(1n+Nat.add(p, m))}
      W.con.eq(Nat.add(p, m), False{}, Sd.Word.shl_by(Nat.add(p, m), p, rpad(p, m, b)), W.cat(p, m, Word.zero(p), b), shl_by_rpad(p, m, b))

def u_shrn_by(k: Nat, +w: Word(Nu.n32())) -> {U32.shrn(U32{w}, k) == U32{Sd.Word.shr_by(Nu.n32(), k, w)} : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Sh.shrn.shr(p, U32{w}) : {_ == U32{Sd.Word.shr_by(Nu.n32(), p, Word.shr(Nu.n32(), w))} : U32}
      u_shrn_by(p, Word.shr(Nu.n32(), w))

def u_shln_by(k: Nat, +w: Word(Nu.n32())) -> {U32.shln(U32{w}, k) == U32{Sd.Word.shl_by(Nu.n32(), k, w)} : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Sh.shln.shl(p, U32{w}) : {_ == U32{Sd.Word.shl_by(Nu.n32(), p, Word.shl(Nu.n32(), w))} : U32}
      u_shln_by(p, Word.shl(Nu.n32(), w))

def rpad_is_cat(+k: Nat, +m: Nat, +a: Word(Nu.n32()), +b: Word(Nu.n32()), +w: Word(m),
  ha: {wlist(Nu.n32(), a) == wlist(Nat.add(k, m), rpad(k, m, w)) : BL()},
  hb: {wlist(Nu.n32(), b) == wlist(Nat.add(m, k), W.cat(m, k, w, Word.zero(k))) : BL()}) -> {a == b : Word(Nu.n32())}:
  wlist_inj(Nu.n32(), a, b,
    (%Equal.sym(BL(), wlist(Nu.n32(), a), wlist(Nat.add(k, m), rpad(k, m, w)), ha) : {_ == wlist(Nu.n32(), b) : BL()};
     %Equal.sym(BL(), wlist(Nu.n32(), b), wlist(Nat.add(m, k), W.cat(m, k, w, Word.zero(k))), hb) : {wlist(Nat.add(k, m), rpad(k, m, w)) == _ : BL()};
     %Equal.sym(BL(), wlist(Nat.add(k, m), rpad(k, m, w)), app(wlist(m, w), wlist(k, Word.zero(k))), wlist_rpad(k, m, w)) : {_ == wlist(Nat.add(m, k), W.cat(m, k, w, Word.zero(k))) : BL()};
     Equal.sym(BL(), wlist(Nat.add(m, k), W.cat(m, k, w, Word.zero(k))), app(wlist(m, w), wlist(k, Word.zero(k))), wlist_cat(m, k, w, Word.zero(k)))))

def cat_assoc_w(+a: Nat, +b: Nat, +c: Nat, +x: Word(a), +y: Word(b), +z: Word(c), +l: Word(Nu.n32()), +r: Word(Nu.n32()),
  hl: {wlist(Nu.n32(), l) == wlist(Nat.add(Nat.add(a, b), c), W.cat(Nat.add(a, b), c, W.cat(a, b, x, y), z)) : BL()},
  hr: {wlist(Nu.n32(), r) == wlist(Nat.add(a, Nat.add(b, c)), W.cat(a, Nat.add(b, c), x, W.cat(b, c, y, z))) : BL()}) -> {l == r : Word(Nu.n32())}:
  wlist_inj(Nu.n32(), l, r,
    (%Equal.sym(BL(), wlist(Nu.n32(), l), wlist(Nat.add(Nat.add(a, b), c), W.cat(Nat.add(a, b), c, W.cat(a, b, x, y), z)), hl) : {_ == wlist(Nu.n32(), r) : BL()};
     %Equal.sym(BL(), wlist(Nu.n32(), r), wlist(Nat.add(a, Nat.add(b, c)), W.cat(a, Nat.add(b, c), x, W.cat(b, c, y, z))), hr) : {wlist(Nat.add(Nat.add(a, b), c), W.cat(Nat.add(a, b), c, W.cat(a, b, x, y), z)) == _ : BL()};
     %Equal.sym(BL(), wlist(Nat.add(Nat.add(a, b), c), W.cat(Nat.add(a, b), c, W.cat(a, b, x, y), z)), app(wlist(Nat.add(a, b), W.cat(a, b, x, y)), wlist(c, z)), wlist_cat(Nat.add(a, b), c, W.cat(a, b, x, y), z)) : {_ == wlist(Nat.add(a, Nat.add(b, c)), W.cat(a, Nat.add(b, c), x, W.cat(b, c, y, z))) : BL()};
     %Equal.sym(BL(), wlist(Nat.add(a, b), W.cat(a, b, x, y)), app(wlist(a, x), wlist(b, y)), wlist_cat(a, b, x, y)) : {app(_, wlist(c, z)) == wlist(Nat.add(a, Nat.add(b, c)), W.cat(a, Nat.add(b, c), x, W.cat(b, c, y, z))) : BL()};
     %Equal.sym(BL(), wlist(Nat.add(a, Nat.add(b, c)), W.cat(a, Nat.add(b, c), x, W.cat(b, c, y, z))), app(wlist(a, x), wlist(Nat.add(b, c), W.cat(b, c, y, z))), wlist_cat(a, Nat.add(b, c), x, W.cat(b, c, y, z))) : {app(app(wlist(a, x), wlist(b, y)), wlist(c, z)) == _ : BL()};
     %Equal.sym(BL(), wlist(Nat.add(b, c), W.cat(b, c, y, z)), app(wlist(b, y), wlist(c, z)), wlist_cat(b, c, y, z)) : {app(app(wlist(a, x), wlist(b, y)), wlist(c, z)) == app(wlist(a, x), _) : BL()};
     K.app.assoc(Bool, wlist(a, x), wlist(b, y), wlist(c, z))))

def u_and_cat(+n: Nat, +m: Nat, +a: Word(n), +b: Word(n), +c: Word(m), +d: Word(m), +a2: Word(n), +c2: Word(m),
  ha: {Word.and(n, a, b) == a2 : Word(n)}, hc: {Word.and(m, c, d) == c2 : Word(m)}) ->
  {Word.and(Nat.add(n, m), W.cat(n, m, a, c), W.cat(n, m, b, d)) == W.cat(n, m, a2, c2) : Word(Nat.add(n, m))}:
  %ha : {Word.and(Nat.add(n, m), W.cat(n, m, a, c), W.cat(n, m, b, d)) == W.cat(n, m, _, c2) : Word(Nat.add(n, m))}
  %hc : {Word.and(Nat.add(n, m), W.cat(n, m, a, c), W.cat(n, m, b, d)) == W.cat(n, m, Word.and(n, a, b), _) : Word(Nat.add(n, m))}
  W.and.cat(n, m, a, b, c, d)

def u_or_cat(+n: Nat, +m: Nat, +a: Word(n), +b: Word(n), +c: Word(m), +d: Word(m), +a2: Word(n), +c2: Word(m),
  ha: {Word.or(n, a, b) == a2 : Word(n)}, hc: {Word.or(m, c, d) == c2 : Word(m)}) ->
  {Word.or(Nat.add(n, m), W.cat(n, m, a, c), W.cat(n, m, b, d)) == W.cat(n, m, a2, c2) : Word(Nat.add(n, m))}:
  %ha : {Word.or(Nat.add(n, m), W.cat(n, m, a, c), W.cat(n, m, b, d)) == W.cat(n, m, _, c2) : Word(Nat.add(n, m))}
  %hc : {Word.or(Nat.add(n, m), W.cat(n, m, a, c), W.cat(n, m, b, d)) == W.cat(n, m, Word.or(n, a, b), _) : Word(Nat.add(n, m))}
  W.or.cat(n, m, a, b, c, d)

def or_disj(+n: Nat, +m: Nat, +a: Word(n), +b: Word(m)) ->
  {Word.or(Nat.add(n, m), W.cat(n, m, Word.zero(n), b), W.cat(n, m, a, Word.zero(m))) == W.cat(n, m, a, b) : Word(Nat.add(n, m))}:
  u_or_cat(n, m, Word.zero(n), a, b, Word.zero(m), a, b, W.zero.or(n, a), W.or.zero(m, b))

def or_disj_r(+n: Nat, +m: Nat, +a: Word(n), +b: Word(m)) ->
  {Word.or(Nat.add(n, m), W.cat(n, m, a, Word.zero(m)), W.cat(n, m, Word.zero(n), b)) == W.cat(n, m, a, b) : Word(Nat.add(n, m))}:
  u_or_cat(n, m, a, Word.zero(n), Word.zero(m), b, a, b, W.or.zero(n, a), W.zero.or(m, b))

# Packed word builders
# --------------------

def W2(b0: Bool, b1: Bool) -> U32:
  U32{W.cat(2n, Nu.n30(), WCon{b0, WCon{b1, WNil{}}}, Word.zero(Nu.n30()))}

def W2w(w: Word(2n)) -> U32:
  U32{W.cat(2n, Nu.n30(), w, Word.zero(Nu.n30()))}

def W5w(w: Word(5n)) -> U32:
  U32{W.cat(5n, Nu.n27(), w, Word.zero(Nu.n27()))}

def W24(w: Word(Nu.n24())) -> U32:
  U32{W.cat(Nu.n24(), 8n, w, Word.zero(8n))}

def WTop(n: Bool) -> U32:
  U32{W.cat(Nu.n31(), 1n, Word.zero(Nu.n31()), WCon{n, WNil{}})}

def WRef(i: Word(Nu.n24()), k: Word(5n), l: Word(2n), n: Bool) -> U32:
  U32{W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, W.cat(2n, 1n, l, WCon{n, WNil{}})))}

def WMask(q: Word(2n), l: Word(Nu.n24()), nm: Bool, k: Word(5n)) -> U32:
  U32{W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k}))}

type Bits<-t: U32> is Data:
  Bits{w: Word(32n), e: {t == U32{w} : U32}}

def bits(t: U32) -> Bits<t>:
  match t:
    case U32{+w}:
      Bits{w, {==}}

# Bit-field extraction on packed terms and masks
# ----------------------------------------------

def shrn24(+i: Word(Nu.n24()), +hi: Word(8n)) -> {U32.shrn(U32{W.cat(Nu.n24(), 8n, i, hi)}, Nu.n24()) == U32{W.cat(8n, Nu.n24(), hi, Word.zero(Nu.n24()))} : U32}:
  %Equal.sym(U32, U32.shrn(U32{W.cat(Nu.n24(), 8n, i, hi)}, Nu.n24()), U32{Sd.Word.shr_by(Nu.n32(), Nu.n24(), W.cat(Nu.n24(), 8n, i, hi))}, u_shrn_by(Nu.n24(), W.cat(Nu.n24(), 8n, i, hi))) : {_ == U32{W.cat(8n, Nu.n24(), hi, Word.zero(Nu.n24()))} : U32}
  %Equal.sym(Word(Nu.n32()), Sd.Word.shr_by(Nu.n32(), Nu.n24(), W.cat(Nu.n24(), 8n, i, hi)), rpad(Nu.n24(), 8n, hi), shr_by_cat(Nu.n24(), 8n, i, hi)) : {U32{_} == U32{W.cat(8n, Nu.n24(), hi, Word.zero(Nu.n24()))} : U32}
  u32_eq(rpad(Nu.n24(), 8n, hi), W.cat(8n, Nu.n24(), hi, Word.zero(Nu.n24())), rpad_is_cat(Nu.n24(), 8n, rpad(Nu.n24(), 8n, hi), W.cat(8n, Nu.n24(), hi, Word.zero(Nu.n24())), hi, {==}, {==}))

def shrn29(+lo: Word(Nu.n29()), +hi: Word(3n)) -> {U32.shrn(U32{W.cat(Nu.n29(), 3n, lo, hi)}, Nu.n29()) == U32{W.cat(3n, Nu.n29(), hi, Word.zero(Nu.n29()))} : U32}:
  %Equal.sym(U32, U32.shrn(U32{W.cat(Nu.n29(), 3n, lo, hi)}, Nu.n29()), U32{Sd.Word.shr_by(Nu.n32(), Nu.n29(), W.cat(Nu.n29(), 3n, lo, hi))}, u_shrn_by(Nu.n29(), W.cat(Nu.n29(), 3n, lo, hi))) : {_ == U32{W.cat(3n, Nu.n29(), hi, Word.zero(Nu.n29()))} : U32}
  %Equal.sym(Word(Nu.n32()), Sd.Word.shr_by(Nu.n32(), Nu.n29(), W.cat(Nu.n29(), 3n, lo, hi)), rpad(Nu.n29(), 3n, hi), shr_by_cat(Nu.n29(), 3n, lo, hi)) : {U32{_} == U32{W.cat(3n, Nu.n29(), hi, Word.zero(Nu.n29()))} : U32}
  u32_eq(rpad(Nu.n29(), 3n, hi), W.cat(3n, Nu.n29(), hi, Word.zero(Nu.n29())), rpad_is_cat(Nu.n29(), 3n, rpad(Nu.n29(), 3n, hi), W.cat(3n, Nu.n29(), hi, Word.zero(Nu.n29())), hi, {==}, {==}))

def shrn27(+lo: Word(Nu.n27()), +k: Word(5n)) -> {U32.shrn(U32{W.cat(Nu.n27(), 5n, lo, k)}, Nu.n27()) == W5w(k) : U32}:
  %Equal.sym(U32, U32.shrn(U32{W.cat(Nu.n27(), 5n, lo, k)}, Nu.n27()), U32{Sd.Word.shr_by(Nu.n32(), Nu.n27(), W.cat(Nu.n27(), 5n, lo, k))}, u_shrn_by(Nu.n27(), W.cat(Nu.n27(), 5n, lo, k))) : {_ == W5w(k) : U32}
  %Equal.sym(Word(Nu.n32()), Sd.Word.shr_by(Nu.n32(), Nu.n27(), W.cat(Nu.n27(), 5n, lo, k)), rpad(Nu.n27(), 5n, k), shr_by_cat(Nu.n27(), 5n, lo, k)) : {U32{_} == W5w(k) : U32}
  u32_eq(rpad(Nu.n27(), 5n, k), W.cat(5n, Nu.n27(), k, Word.zero(Nu.n27())), rpad_is_cat(Nu.n27(), 5n, rpad(Nu.n27(), 5n, k), W.cat(5n, Nu.n27(), k, Word.zero(Nu.n27())), k, {==}, {==}))

def shrn2(+q: Word(2n), +hi: Word(Nu.n30())) -> {U32.shrn(U32{W.cat(2n, Nu.n30(), q, hi)}, 2n) == U32{W.cat(Nu.n30(), 2n, hi, Word.zero(2n))} : U32}:
  %Equal.sym(U32, U32.shrn(U32{W.cat(2n, Nu.n30(), q, hi)}, 2n), U32{Sd.Word.shr_by(Nu.n32(), 2n, W.cat(2n, Nu.n30(), q, hi))}, u_shrn_by(2n, W.cat(2n, Nu.n30(), q, hi))) : {_ == U32{W.cat(Nu.n30(), 2n, hi, Word.zero(2n))} : U32}
  %Equal.sym(Word(Nu.n32()), Sd.Word.shr_by(Nu.n32(), 2n, W.cat(2n, Nu.n30(), q, hi)), rpad(2n, Nu.n30(), hi), shr_by_cat(2n, Nu.n30(), q, hi)) : {U32{_} == U32{W.cat(Nu.n30(), 2n, hi, Word.zero(2n))} : U32}
  u32_eq(rpad(2n, Nu.n30(), hi), W.cat(Nu.n30(), 2n, hi, Word.zero(2n)), rpad_is_cat(2n, Nu.n30(), rpad(2n, Nu.n30(), hi), W.cat(Nu.n30(), 2n, hi, Word.zero(2n)), hi, {==}, {==}))

def shln24(+k: Word(5n)) -> {U32.shln(W5w(k), Nu.n24()) == U32{W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), W.cat(5n, 3n, k, Word.zero(3n)))} : U32}:
  +h: Word(8n) = W.cat(5n, 3n, k, Word.zero(3n))
  %cat_assoc_w(5n, 3n, Nu.n24(), k, Word.zero(3n), Word.zero(Nu.n24()), W.cat(8n, Nu.n24(), h, Word.zero(Nu.n24())), W.cat(5n, Nu.n27(), k, Word.zero(Nu.n27())), {==}, {==}) : {U32.shln(U32{_}, Nu.n24()) == U32{W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), h)} : U32}
  %rpad_is_cat(Nu.n24(), 8n, rpad(Nu.n24(), 8n, h), W.cat(8n, Nu.n24(), h, Word.zero(Nu.n24())), h, {==}, {==}) : {U32.shln(U32{_}, Nu.n24()) == U32{W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), h)} : U32}
  %Equal.sym(U32, U32.shln(U32{rpad(Nu.n24(), 8n, h)}, Nu.n24()), U32{Sd.Word.shl_by(Nu.n32(), Nu.n24(), rpad(Nu.n24(), 8n, h))}, u_shln_by(Nu.n24(), rpad(Nu.n24(), 8n, h))) : {_ == U32{W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), h)} : U32}
  u32_eq(Sd.Word.shl_by(Nu.n32(), Nu.n24(), rpad(Nu.n24(), 8n, h)), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), h), shl_by_rpad(Nu.n24(), 8n, h))

def shln29(+l: Word(2n)) -> {U32.shln(W2w(l), Nu.n29()) == U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))} : U32}:
  +h: Word(3n) = W.cat(2n, 1n, l, Word.zero(1n))
  %cat_assoc_w(2n, 1n, Nu.n29(), l, Word.zero(1n), Word.zero(Nu.n29()), W.cat(3n, Nu.n29(), h, Word.zero(Nu.n29())), W.cat(2n, Nu.n30(), l, Word.zero(Nu.n30())), {==}, {==}) : {U32.shln(U32{_}, Nu.n29()) == U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h)} : U32}
  %rpad_is_cat(Nu.n29(), 3n, rpad(Nu.n29(), 3n, h), W.cat(3n, Nu.n29(), h, Word.zero(Nu.n29())), h, {==}, {==}) : {U32.shln(U32{_}, Nu.n29()) == U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h)} : U32}
  %Equal.sym(U32, U32.shln(U32{rpad(Nu.n29(), 3n, h)}, Nu.n29()), U32{Sd.Word.shl_by(Nu.n32(), Nu.n29(), rpad(Nu.n29(), 3n, h))}, u_shln_by(Nu.n29(), rpad(Nu.n29(), 3n, h))) : {_ == U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h)} : U32}
  u32_eq(Sd.Word.shl_by(Nu.n32(), Nu.n29(), rpad(Nu.n29(), 3n, h)), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h), shl_by_rpad(Nu.n29(), 3n, h))

def shln2(+l: Word(Nu.n24())) -> {U32.shln(W24(l), 2n) == U32{W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, l, Word.zero(6n)))} : U32}:
  +h: Word(Nu.n30()) = W.cat(Nu.n24(), 6n, l, Word.zero(6n))
  %cat_assoc_w(Nu.n24(), 6n, 2n, l, Word.zero(6n), Word.zero(2n), W.cat(Nu.n30(), 2n, h, Word.zero(2n)), W.cat(Nu.n24(), 8n, l, Word.zero(8n)), {==}, {==}) : {U32.shln(U32{_}, 2n) == U32{W.cat(2n, Nu.n30(), Word.zero(2n), h)} : U32}
  %rpad_is_cat(2n, Nu.n30(), rpad(2n, Nu.n30(), h), W.cat(Nu.n30(), 2n, h, Word.zero(2n)), h, {==}, {==}) : {U32.shln(U32{_}, 2n) == U32{W.cat(2n, Nu.n30(), Word.zero(2n), h)} : U32}
  %Equal.sym(U32, U32.shln(U32{rpad(2n, Nu.n30(), h)}, 2n), U32{Sd.Word.shl_by(Nu.n32(), 2n, rpad(2n, Nu.n30(), h))}, u_shln_by(2n, rpad(2n, Nu.n30(), h))) : {_ == U32{W.cat(2n, Nu.n30(), Word.zero(2n), h)} : U32}
  u32_eq(Sd.Word.shl_by(Nu.n32(), 2n, rpad(2n, Nu.n30(), h)), W.cat(2n, Nu.n30(), Word.zero(2n), h), shl_by_rpad(2n, Nu.n30(), h))

def shln27(+k: Word(5n)) -> {U32.shln(W5w(k), Nu.n27()) == U32{W.cat(Nu.n27(), 5n, Word.zero(Nu.n27()), k)} : U32}:
  %rpad_is_cat(Nu.n27(), 5n, rpad(Nu.n27(), 5n, k), W.cat(5n, Nu.n27(), k, Word.zero(Nu.n27())), k, {==}, {==}) : {U32.shln(U32{_}, Nu.n27()) == U32{W.cat(Nu.n27(), 5n, Word.zero(Nu.n27()), k)} : U32}
  %Equal.sym(U32, U32.shln(U32{rpad(Nu.n27(), 5n, k)}, Nu.n27()), U32{Sd.Word.shl_by(Nu.n32(), Nu.n27(), rpad(Nu.n27(), 5n, k))}, u_shln_by(Nu.n27(), rpad(Nu.n27(), 5n, k))) : {_ == U32{W.cat(Nu.n27(), 5n, Word.zero(Nu.n27()), k)} : U32}
  u32_eq(Sd.Word.shl_by(Nu.n32(), Nu.n27(), rpad(Nu.n27(), 5n, k)), W.cat(Nu.n27(), 5n, Word.zero(Nu.n27()), k), shl_by_rpad(Nu.n27(), 5n, k))

def kind_cat(+i: Word(Nu.n24()), +k: Word(5n), +hi: Word(3n)) -> {S.Ref.kind(U32{W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi))}) == W5w(k) : U32}:
  %Equal.sym(U32, U32.shrn(U32{W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi))}, Nu.n24()), U32{W.cat(8n, Nu.n24(), W.cat(5n, 3n, k, hi), Word.zero(Nu.n24()))}, shrn24(i, W.cat(5n, 3n, k, hi))) : {U32.and(_, 31) == W5w(k) : U32}
  %Equal.sym(Word(Nu.n32()), W.cat(8n, Nu.n24(), W.cat(5n, 3n, k, hi), Word.zero(Nu.n24())), W.cat(5n, Nu.n27(), k, W.cat(3n, Nu.n24(), hi, Word.zero(Nu.n24()))), cat_assoc_w(5n, 3n, Nu.n24(), k, hi, Word.zero(Nu.n24()), W.cat(8n, Nu.n24(), W.cat(5n, 3n, k, hi), Word.zero(Nu.n24())), W.cat(5n, Nu.n27(), k, W.cat(3n, Nu.n24(), hi, Word.zero(Nu.n24()))), {==}, {==})) : {U32.and(U32{_}, 31) == W5w(k) : U32}
  u32_eq(Word.and(Nu.n32(), W.cat(5n, Nu.n27(), k, W.cat(3n, Nu.n24(), hi, Word.zero(Nu.n24()))), W.cat(5n, Nu.n27(), W.ones(5n), Word.zero(Nu.n27()))), W.cat(5n, Nu.n27(), k, Word.zero(Nu.n27())), W.mask.low(5n, Nu.n27(), k, W.cat(3n, Nu.n24(), hi, Word.zero(Nu.n24()))))

def at_cat(+i: Word(Nu.n24()), +hi: Word(8n)) -> {S.Ref.at(U32{W.cat(Nu.n24(), 8n, i, hi)}) == W24(i) : U32}:
  u32_eq(Word.and(Nu.n32(), W.cat(Nu.n24(), 8n, i, hi), W.cat(Nu.n24(), 8n, W.ones(Nu.n24()), Word.zero(8n))), W.cat(Nu.n24(), 8n, i, Word.zero(8n)), W.mask.low(Nu.n24(), 8n, i, hi))

def loose_cat(+lo: Word(Nu.n29()), +l: Word(2n), +n: Bool) -> {S.Ref.loose(U32{W.cat(Nu.n29(), 3n, lo, W.cat(2n, 1n, l, WCon{n, WNil{}}))}) == W2w(l) : U32}:
  %Equal.sym(U32, U32.shrn(U32{W.cat(Nu.n29(), 3n, lo, W.cat(2n, 1n, l, WCon{n, WNil{}}))}, Nu.n29()), U32{W.cat(3n, Nu.n29(), W.cat(2n, 1n, l, WCon{n, WNil{}}), Word.zero(Nu.n29()))}, shrn29(lo, W.cat(2n, 1n, l, WCon{n, WNil{}}))) : {U32.and(_, 3) == W2w(l) : U32}
  %Equal.sym(Word(Nu.n32()), W.cat(3n, Nu.n29(), W.cat(2n, 1n, l, WCon{n, WNil{}}), Word.zero(Nu.n29())), W.cat(2n, Nu.n30(), l, W.cat(1n, Nu.n29(), WCon{n, WNil{}}, Word.zero(Nu.n29()))), cat_assoc_w(2n, 1n, Nu.n29(), l, WCon{n, WNil{}}, Word.zero(Nu.n29()), W.cat(3n, Nu.n29(), W.cat(2n, 1n, l, WCon{n, WNil{}}), Word.zero(Nu.n29())), W.cat(2n, Nu.n30(), l, W.cat(1n, Nu.n29(), WCon{n, WNil{}}, Word.zero(Nu.n29()))), {==}, {==})) : {U32.and(U32{_}, 3) == W2w(l) : U32}
  u32_eq(Word.and(Nu.n32(), W.cat(2n, Nu.n30(), l, W.cat(1n, Nu.n29(), WCon{n, WNil{}}, Word.zero(Nu.n29()))), W.cat(2n, Nu.n30(), W.ones(2n), Word.zero(Nu.n30()))), W.cat(2n, Nu.n30(), l, Word.zero(Nu.n30())), W.mask.low(2n, Nu.n30(), l, W.cat(1n, Nu.n29(), WCon{n, WNil{}}, Word.zero(Nu.n29()))))

def closed_cat(+lo: Word(Nu.n29()), +l: Word(2n), +n: Bool) ->
  {U32.and(U32{W.cat(Nu.n29(), 3n, lo, W.cat(2n, 1n, l, WCon{n, WNil{}}))}, 1610612736) == U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))} : U32}:
  u32_eq(Word.and(Nu.n32(), W.cat(Nu.n29(), 3n, lo, W.cat(2n, 1n, l, WCon{n, WNil{}})), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, W.ones(2n), Word.zero(1n)))), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n))),
    u_and_cat(Nu.n29(), 3n, lo, Word.zero(Nu.n29()), W.cat(2n, 1n, l, WCon{n, WNil{}}), W.cat(2n, 1n, W.ones(2n), Word.zero(1n)), Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)), W.and.zero(Nu.n29(), lo), W.mask.low(2n, 1n, l, WCon{n, WNil{}})))

def new_cat(+lo: Word(Nu.n31()), +n: Bool) -> {U32.and(U32{W.cat(Nu.n31(), 1n, lo, WCon{n, WNil{}})}, 2147483648) == WTop(n) : U32}:
  u32_eq(Word.and(Nu.n32(), W.cat(Nu.n31(), 1n, lo, WCon{n, WNil{}}), W.cat(Nu.n31(), 1n, Word.zero(Nu.n31()), W.ones(1n))), W.cat(Nu.n31(), 1n, Word.zero(Nu.n31()), WCon{n, WNil{}}),
    u_and_cat(Nu.n31(), 1n, lo, Word.zero(Nu.n31()), WCon{n, WNil{}}, W.ones(1n), Word.zero(Nu.n31()), WCon{n, WNil{}}, W.and.zero(Nu.n31(), lo), W.and.ones(1n, WCon{n, WNil{}})))

def leaf_cat(+k: Word(5n), +i: Word(Nu.n24())) -> {S.Ref.leaf(W5w(k), W24(i)) == WRef(i, k, Word.zero(2n), False{}) : U32}:
  %Equal.sym(U32, U32.shln(W5w(k), Nu.n24()), U32{W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), W.cat(5n, 3n, k, Word.zero(3n)))}, shln24(k)) : {U32.or(_, W24(i)) == WRef(i, k, Word.zero(2n), False{}) : U32}
  u32_eq(Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), W.cat(5n, 3n, k, Word.zero(3n))), W.cat(Nu.n24(), 8n, i, Word.zero(8n))), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, Word.zero(3n))), or_disj(Nu.n24(), 8n, i, W.cat(5n, 3n, k, Word.zero(3n))))

def of_cat(+k: Word(5n), +i: Word(Nu.n24()), +l: Word(2n), +n: Bool) ->
  {U32.or(U32.or(U32.shln(W5w(k), Nu.n24()), W24(i)), U32.or(U32.shln(W2w(l), Nu.n29()), WTop(n))) == WRef(i, k, l, n) : U32}:
  %Equal.sym(U32, S.Ref.leaf(W5w(k), W24(i)), WRef(i, k, Word.zero(2n), False{}), leaf_cat(k, i)) : {U32.or(_, U32.or(U32.shln(W2w(l), Nu.n29()), WTop(n))) == WRef(i, k, l, n) : U32}
  %Equal.sym(U32, U32.shln(W2w(l), Nu.n29()), U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))}, shln29(l)) : {U32.or(WRef(i, k, Word.zero(2n), False{}), U32.or(_, WTop(n))) == WRef(i, k, l, n) : U32}
  %cat_assoc_w(Nu.n29(), 2n, 1n, Word.zero(Nu.n29()), Word.zero(2n), WCon{n, WNil{}}, W.cat(Nu.n31(), 1n, Word.zero(Nu.n31()), WCon{n, WNil{}}), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, Word.zero(2n), WCon{n, WNil{}})), {==}, {==}) : {U32.or(WRef(i, k, Word.zero(2n), False{}), U32.or(U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))}, U32{_})) == WRef(i, k, l, n) : U32}
  +e_hi: {Word.or(Nu.n32(), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n))), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, Word.zero(2n), WCon{n, WNil{}}))) == W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, WCon{n, WNil{}})) : Word(Nu.n32())} =
    u_or_cat(Nu.n29(), 3n, Word.zero(Nu.n29()), Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)), W.cat(2n, 1n, Word.zero(2n), WCon{n, WNil{}}), Word.zero(Nu.n29()), W.cat(2n, 1n, l, WCon{n, WNil{}}), {==}, or_disj_r(2n, 1n, l, WCon{n, WNil{}}))
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n))), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, Word.zero(2n), WCon{n, WNil{}}))), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, WCon{n, WNil{}})), e_hi) : {U32.or(WRef(i, k, Word.zero(2n), False{}), U32{_}) == WRef(i, k, l, n) : U32}
  %cat_assoc_w(Nu.n24(), 5n, 3n, i, k, Word.zero(3n), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), Word.zero(3n)), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, Word.zero(3n))), {==}, {==}) : {U32.or(U32{_}, U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, WCon{n, WNil{}}))}) == WRef(i, k, l, n) : U32}
  %cat_assoc_w(Nu.n24(), 5n, 3n, i, k, W.cat(2n, 1n, l, WCon{n, WNil{}}), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), W.cat(2n, 1n, l, WCon{n, WNil{}})), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, W.cat(2n, 1n, l, WCon{n, WNil{}}))), {==}, {==}) : {U32.or(U32{W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), Word.zero(3n))}, U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, WCon{n, WNil{}}))}) == U32{_} : U32}
  u32_eq(Word.or(Nu.n32(), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), Word.zero(3n)), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, WCon{n, WNil{}}))), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), W.cat(2n, 1n, l, WCon{n, WNil{}})), or_disj_r(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), W.cat(2n, 1n, l, WCon{n, WNil{}})))

def free_cat(+i: Word(Nu.n24())) ->
  {S.Ref.free(W24(i)) == WRef(i, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}, Word.zero(2n), True{}) : U32}:
  +k16: Word(5n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}
  %Equal.sym(U32, S.Ref.leaf(W5w(k16), W24(i)), WRef(i, k16, Word.zero(2n), False{}), leaf_cat(k16, i)) : {U32.or(_, 2147483648) == WRef(i, k16, Word.zero(2n), True{}) : U32}
  +lo31: Word(Nu.n31()) = W.cat(Nu.n29(), 2n, W.cat(Nu.n24(), 5n, i, k16), Word.zero(2n))
  +e0: {W.cat(Nu.n31(), 1n, lo31, Word.zero(1n)) == W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k16, Word.zero(3n))) : Word(Nu.n32())} =
    Equal.trans(Word(Nu.n32()), W.cat(Nu.n31(), 1n, lo31, Word.zero(1n)), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k16), Word.zero(3n)), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k16, Word.zero(3n))),
      cat_assoc_w(Nu.n29(), 2n, 1n, W.cat(Nu.n24(), 5n, i, k16), Word.zero(2n), Word.zero(1n), W.cat(Nu.n31(), 1n, lo31, Word.zero(1n)), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k16), Word.zero(3n)), {==}, {==}),
      cat_assoc_w(Nu.n24(), 5n, 3n, i, k16, Word.zero(3n), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k16), Word.zero(3n)), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k16, Word.zero(3n))), {==}, {==}))
  +e1: {W.cat(Nu.n31(), 1n, lo31, WCon{True{}, WNil{}}) == W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k16, W.cat(2n, 1n, Word.zero(2n), WCon{True{}, WNil{}}))) : Word(Nu.n32())} =
    Equal.trans(Word(Nu.n32()), W.cat(Nu.n31(), 1n, lo31, WCon{True{}, WNil{}}), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k16), W.cat(2n, 1n, Word.zero(2n), WCon{True{}, WNil{}})), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k16, W.cat(2n, 1n, Word.zero(2n), WCon{True{}, WNil{}}))),
      cat_assoc_w(Nu.n29(), 2n, 1n, W.cat(Nu.n24(), 5n, i, k16), Word.zero(2n), WCon{True{}, WNil{}}, W.cat(Nu.n31(), 1n, lo31, WCon{True{}, WNil{}}), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k16), W.cat(2n, 1n, Word.zero(2n), WCon{True{}, WNil{}})), {==}, {==}),
      cat_assoc_w(Nu.n24(), 5n, 3n, i, k16, W.cat(2n, 1n, Word.zero(2n), WCon{True{}, WNil{}}), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k16), W.cat(2n, 1n, Word.zero(2n), WCon{True{}, WNil{}})), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k16, W.cat(2n, 1n, Word.zero(2n), WCon{True{}, WNil{}}))), {==}, {==}))
  %e0 : {U32.or(U32{_}, 2147483648) == WRef(i, k16, Word.zero(2n), True{}) : U32}
  %e1 : {U32.or(U32{W.cat(Nu.n31(), 1n, lo31, Word.zero(1n))}, 2147483648) == U32{_} : U32}
  u32_eq(Word.or(Nu.n32(), W.cat(Nu.n31(), 1n, lo31, Word.zero(1n)), W.cat(Nu.n31(), 1n, Word.zero(Nu.n31()), WCon{True{}, WNil{}})), W.cat(Nu.n31(), 1n, lo31, WCon{True{}, WNil{}}), or_disj_r(Nu.n31(), 1n, lo31, WCon{True{}, WNil{}}))

def var_cat(+i: Word(Nu.n24()), +l: Word(2n)) ->
  {U32.or(S.Ref.leaf(23, W24(i)), U32.shln(W2w(l), Nu.n29())) == WRef(i, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}, l, False{}) : U32}:
  +k23: Word(5n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}
  %Equal.sym(U32, S.Ref.leaf(W5w(k23), W24(i)), WRef(i, k23, Word.zero(2n), False{}), leaf_cat(k23, i)) : {U32.or(_, U32.shln(W2w(l), Nu.n29())) == WRef(i, k23, l, False{}) : U32}
  %Equal.sym(U32, U32.shln(W2w(l), Nu.n29()), U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))}, shln29(l)) : {U32.or(WRef(i, k23, Word.zero(2n), False{}), _) == WRef(i, k23, l, False{}) : U32}
  %cat_assoc_w(Nu.n24(), 5n, 3n, i, k23, Word.zero(3n), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k23), Word.zero(3n)), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k23, Word.zero(3n))), {==}, {==}) : {U32.or(U32{_}, U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))}) == WRef(i, k23, l, False{}) : U32}
  %cat_assoc_w(Nu.n24(), 5n, 3n, i, k23, W.cat(2n, 1n, l, Word.zero(1n)), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k23), W.cat(2n, 1n, l, Word.zero(1n))), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k23, W.cat(2n, 1n, l, Word.zero(1n)))), {==}, {==}) : {U32.or(U32{W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k23), Word.zero(3n))}, U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))}) == U32{_} : U32}
  u32_eq(Word.or(Nu.n32(), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k23), Word.zero(3n)), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k23), W.cat(2n, 1n, l, Word.zero(1n))), or_disj_r(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k23), W.cat(2n, 1n, l, Word.zero(1n))))

def enum_cat(+i: Word(Nu.n24()), +k: Word(5n), +l: Word(2n), +n: Bool) ->
  {S.Labels.enum(WRef(i, k, l, n)) == WRef(i, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}, l, n) : U32}:
  +k20: Word(5n) = WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}
  +hi: Word(3n) = W.cat(2n, 1n, l, WCon{n, WNil{}})
  +e1: {Word.and(Nu.n32(), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi)), W.cat(Nu.n24(), 8n, W.ones(Nu.n24()), W.cat(5n, 3n, Word.zero(5n), W.ones(3n)))) == W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, Word.zero(5n), hi)) : Word(Nu.n32())} =
    u_and_cat(Nu.n24(), 8n, i, W.ones(Nu.n24()), W.cat(5n, 3n, k, hi), W.cat(5n, 3n, Word.zero(5n), W.ones(3n)), i, W.cat(5n, 3n, Word.zero(5n), hi), W.and.ones(Nu.n24(), i),
      u_and_cat(5n, 3n, k, Word.zero(5n), hi, W.ones(3n), Word.zero(5n), hi, W.and.zero(5n, k), W.and.ones(3n, hi)))
  %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi)), W.cat(Nu.n24(), 8n, W.ones(Nu.n24()), W.cat(5n, 3n, Word.zero(5n), W.ones(3n)))), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, Word.zero(5n), hi)), e1) : {U32.or(U32{_}, 335544320) == WRef(i, k20, l, n) : U32}
  u32_eq(Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, Word.zero(5n), hi)), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), W.cat(5n, 3n, k20, Word.zero(3n)))), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k20, hi)),
    u_or_cat(Nu.n24(), 8n, i, Word.zero(Nu.n24()), W.cat(5n, 3n, Word.zero(5n), hi), W.cat(5n, 3n, k20, Word.zero(3n)), i, W.cat(5n, 3n, k20, hi), W.or.zero(Nu.n24(), i), or_disj(5n, 3n, k20, hi)))

# Row masks
# ---------

def keep_cat(+q: Word(2n), +mid: Word(Nu.n24()), +nm: Bool, +k: Word(5n)) ->
  {S.Mask.keep(WMask(q, mid, nm, k)) == WMask(q, Word.zero(Nu.n24()), nm, Word.zero(5n)) : U32}:
  u32_eq(Word.and(Nu.n32(), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, mid, WCon{nm, k})), W.cat(2n, Nu.n30(), W.ones(2n), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(5n)}))),
    W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{nm, Word.zero(5n)})),
    u_and_cat(2n, Nu.n30(), q, W.ones(2n), W.cat(Nu.n24(), 6n, mid, WCon{nm, k}), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(5n)}), q, W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{nm, Word.zero(5n)}), W.and.ones(2n, q),
      u_and_cat(Nu.n24(), 6n, mid, Word.zero(Nu.n24()), WCon{nm, k}, WCon{True{}, Word.zero(5n)}, Word.zero(Nu.n24()), WCon{nm, Word.zero(5n)}, W.and.zero(Nu.n24(), mid),
        W.con2.eq(5n, Bool.and(nm, True{}), nm, Word.and(5n, k, Word.zero(5n)), Word.zero(5n), K.and.t(nm), W.and.zero(5n, k)))))

def mask_cat(+q: Word(2n), +mid: Word(Nu.n24()), +nm: Bool, +qk: Word(5n), +l: Word(Nu.n24()), +k: Word(5n)) ->
  {U32.or(S.Mask.keep(WMask(q, mid, nm, qk)), U32.or(U32.shln(W24(l), 2n), U32.shln(W5w(k), Nu.n27()))) == WMask(q, l, nm, k) : U32}:
  %Equal.sym(U32, S.Mask.keep(WMask(q, mid, nm, qk)), WMask(q, Word.zero(Nu.n24()), nm, Word.zero(5n)), keep_cat(q, mid, nm, qk)) : {U32.or(_, U32.or(U32.shln(W24(l), 2n), U32.shln(W5w(k), Nu.n27()))) == WMask(q, l, nm, k) : U32}
  %Equal.sym(U32, U32.shln(W24(l), 2n), U32{W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, l, Word.zero(6n)))}, shln2(l)) : {U32.or(WMask(q, Word.zero(Nu.n24()), nm, Word.zero(5n)), U32.or(_, U32.shln(W5w(k), Nu.n27()))) == WMask(q, l, nm, k) : U32}
  %Equal.sym(U32, U32.shln(W5w(k), Nu.n27()), U32{W.cat(Nu.n27(), 5n, Word.zero(Nu.n27()), k)}, shln27(k)) : {U32.or(WMask(q, Word.zero(Nu.n24()), nm, Word.zero(5n)), U32.or(U32{W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, l, Word.zero(6n)))}, _)) == WMask(q, l, nm, k) : U32}
  +ek0: {W.cat(Nu.n27(), 5n, Word.zero(Nu.n27()), k) == W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k})) : Word(Nu.n32())} =
    Equal.trans(Word(Nu.n32()), W.cat(Nu.n27(), 5n, Word.zero(Nu.n27()), k), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n25(), 5n, Word.zero(Nu.n25()), k)), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k})),
      cat_assoc_w(2n, Nu.n25(), 5n, Word.zero(2n), Word.zero(Nu.n25()), k, W.cat(Nu.n27(), 5n, Word.zero(Nu.n27()), k), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n25(), 5n, Word.zero(Nu.n25()), k)), {==}, {==}),
      Equal.cong(Word(Nu.n30()), Word(Nu.n32()), y => W.cat(2n, Nu.n30(), Word.zero(2n), y), W.cat(Nu.n25(), 5n, Word.zero(Nu.n25()), k), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k}),
        wlist_inj(Nu.n30(), W.cat(Nu.n25(), 5n, Word.zero(Nu.n25()), k), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k}),
          (%Equal.sym(BL(), wlist(Nu.n30(), W.cat(Nu.n25(), 5n, Word.zero(Nu.n25()), k)), app(wlist(Nu.n25(), Word.zero(Nu.n25())), wlist(5n, k)), wlist_cat(Nu.n25(), 5n, Word.zero(Nu.n25()), k)) : {_ == wlist(Nu.n30(), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k})) : BL()};
           Equal.sym(BL(), wlist(Nu.n30(), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k})), app(wlist(Nu.n24(), Word.zero(Nu.n24())), Con{False{}, wlist(5n, k)}), wlist_cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k}))))))
  %Equal.sym(Word(Nu.n32()), W.cat(Nu.n27(), 5n, Word.zero(Nu.n27()), k), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k})), ek0) : {U32.or(WMask(q, Word.zero(Nu.n24()), nm, Word.zero(5n)), U32.or(U32{W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, l, Word.zero(6n)))}, U32{_})) == WMask(q, l, nm, k) : U32}
  +e_lk: {Word.or(Nu.n32(), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, l, Word.zero(6n))), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k}))) == W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, l, WCon{False{}, k})) : Word(Nu.n32())} =
    u_or_cat(2n, Nu.n30(), Word.zero(2n), Word.zero(2n), W.cat(Nu.n24(), 6n, l, Word.zero(6n)), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k}), Word.zero(2n), W.cat(Nu.n24(), 6n, l, WCon{False{}, k}), {==}, or_disj_r(Nu.n24(), 6n, l, WCon{False{}, k}))
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, l, Word.zero(6n))), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{False{}, k}))), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, l, WCon{False{}, k})), e_lk) : {U32.or(WMask(q, Word.zero(Nu.n24()), nm, Word.zero(5n)), U32{_}) == WMask(q, l, nm, k) : U32}
  u32_eq(Word.or(Nu.n32(), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{nm, Word.zero(5n)})), W.cat(2n, Nu.n30(), Word.zero(2n), W.cat(Nu.n24(), 6n, l, WCon{False{}, k}))), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k})),
    u_or_cat(2n, Nu.n30(), q, Word.zero(2n), W.cat(Nu.n24(), 6n, Word.zero(Nu.n24()), WCon{nm, Word.zero(5n)}), W.cat(Nu.n24(), 6n, l, WCon{False{}, k}), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k}), W.or.zero(2n, q),
      u_or_cat(Nu.n24(), 6n, Word.zero(Nu.n24()), l, WCon{nm, Word.zero(5n)}, WCon{False{}, k}, l, WCon{nm, k}, W.zero.or(Nu.n24(), l),
        W.con2.eq(5n, Bool.or(nm, False{}), nm, Word.or(5n, Word.zero(5n), k), k, K.or.f(nm), W.zero.or(5n, k)))))

def mloose_cat(+q: Word(2n), +l: Word(Nu.n24()), +hi: Word(6n)) -> {S.Mask.loose(U32{W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, hi))}) == W24(l) : U32}:
  %Equal.sym(U32, U32.shrn(U32{W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, hi))}, 2n), U32{W.cat(Nu.n30(), 2n, W.cat(Nu.n24(), 6n, l, hi), Word.zero(2n))}, shrn2(q, W.cat(Nu.n24(), 6n, l, hi))) : {U32.and(_, 16777215) == W24(l) : U32}
  %Equal.sym(Word(Nu.n32()), W.cat(Nu.n30(), 2n, W.cat(Nu.n24(), 6n, l, hi), Word.zero(2n)), W.cat(Nu.n24(), 8n, l, W.cat(6n, 2n, hi, Word.zero(2n))), cat_assoc_w(Nu.n24(), 6n, 2n, l, hi, Word.zero(2n), W.cat(Nu.n30(), 2n, W.cat(Nu.n24(), 6n, l, hi), Word.zero(2n)), W.cat(Nu.n24(), 8n, l, W.cat(6n, 2n, hi, Word.zero(2n))), {==}, {==})) : {U32.and(U32{_}, 16777215) == W24(l) : U32}
  u32_eq(Word.and(Nu.n32(), W.cat(Nu.n24(), 8n, l, W.cat(6n, 2n, hi, Word.zero(2n))), W.cat(Nu.n24(), 8n, W.ones(Nu.n24()), Word.zero(8n))), W.cat(Nu.n24(), 8n, l, Word.zero(8n)), W.mask.low(Nu.n24(), 8n, l, W.cat(6n, 2n, hi, Word.zero(2n))))

def mquan_cat(+q: Word(2n), +hi: Word(Nu.n30())) -> {S.Quan.of(U32{W.cat(2n, Nu.n30(), q, hi)}) == W2w(q) : U32}:
  u32_eq(Word.and(Nu.n32(), W.cat(2n, Nu.n30(), q, hi), W.cat(2n, Nu.n30(), W.ones(2n), Word.zero(Nu.n30()))), W.cat(2n, Nu.n30(), q, Word.zero(Nu.n30())), W.mask.low(2n, Nu.n30(), q, hi))

def mnamed_cat(+lo: Word(Nu.n26()), +nm: Bool, +k: Word(5n)) ->
  {U32.and(U32{W.cat(Nu.n26(), 6n, lo, WCon{nm, k})}, 67108864) == U32{W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), WCon{nm, Word.zero(5n)})} : U32}:
  u32_eq(Word.and(Nu.n32(), W.cat(Nu.n26(), 6n, lo, WCon{nm, k}), W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), WCon{True{}, Word.zero(5n)})), W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), WCon{nm, Word.zero(5n)}),
    u_and_cat(Nu.n26(), 6n, lo, Word.zero(Nu.n26()), WCon{nm, k}, WCon{True{}, Word.zero(5n)}, Word.zero(Nu.n26()), WCon{nm, Word.zero(5n)}, W.and.zero(Nu.n26(), lo),
      W.con2.eq(5n, Bool.and(nm, True{}), nm, Word.and(5n, k, Word.zero(5n)), Word.zero(5n), K.and.t(nm), W.and.zero(5n, k))))

# Numbers of few bits
# -------------------

# x with the bits from d on away
def Cut(d: Nat, w: Nat, x: Word(w)) -> Word(w):
  match d w x:
    case _ 0n WNil{}:
      WNil{}
    case 0n 1n+p WCon{_, t}:
      WCon{False{}, Cut(0n, p, t)}
    case 1n+e 1n+p WCon{b, t}:
      WCon{b, Cut(e, p, t)}

# x has no bit from d on
def Low(d: Nat, w: Nat, x: Word(w)) -> Bool:
  match d w x:
    case _ 0n WNil{}:
      True{}
    case 0n 1n+p WCon{b, t}:
      Bool.and(Bool.not(b), Low(0n, p, t))
    case 1n+e 1n+p WCon{_, t}:
      Low(e, p, t)

def cut_zero(w: Nat, x: Word(w)) -> {Cut(0n, w, x) == Word.zero(w) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{_, +t}:
      W.con.eq(p, False{}, Cut(0n, p, t), Word.zero(p), cut_zero(p, t))

def cut_cat(d: Nat, +m: Nat, a: Word(d), +b: Word(m)) -> {Cut(d, Nat.add(d, m), W.cat(d, m, a, b)) == W.cat(d, m, a, Word.zero(m)) : Word(Nat.add(d, m))}:
  match d a:
    case 0n WNil{}:
      cut_zero(m, b)
    case 1n++e WCon{+x, +t}:
      W.con.eq(Nat.add(e, m), x, Cut(e, Nat.add(e, m), W.cat(e, m, t, b)), W.cat(e, m, t, Word.zero(m)), cut_cat(e, m, t, b))

def low_zero(m: Nat) -> Bo.True(Low(0n, m, Word.zero(m))):
  match m:
    case 0n:
      {==}
    case 1n+p:
      low_zero(p)

def low_cat(d: Nat, +m: Nat, a: Word(d)) -> Bo.True(Low(d, Nat.add(d, m), W.cat(d, m, a, Word.zero(m)))):
  match d a:
    case 0n WNil{}:
      low_zero(m)
    case 1n+e WCon{_, t}:
      low_cat(e, m, t)

def low_cut(d: Nat, w: Nat, x: Word(w), h: Bo.True(Low(d, w, x))) -> {x == Cut(d, w, x) : Word(w)}:
  match d w x:
    case 0n 0n WNil{}:
      {==}
    case 1n+_ 0n WNil{}:
      {==}
    case 0n 1n++p WCon{True{}, +t}:
      K.ff({WCon{True{}, t} == Cut(0n, 1n+p, WCon{True{}, t}) : Word(1n+p)}, h)
    case 0n 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, t, Cut(0n, p, t), low_cut(0n, p, t, h))
    case 1n++e 1n++p WCon{+b, +t}:
      W.con.eq(p, b, t, Cut(e, p, t), low_cut(e, p, t, h))

def double_zero(n: Nat, h: {Nat.double(n) == 0n : Nat}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.zero.succ({1n+p == 0n : Nat}, 1n+Nat.double(p), Equal.sym(Nat, 2n+Nat.double(p), 0n, h))

def zero_low(w: Nat, x: Word(w), h: {Word.to_nat(w, x) == 0n : Nat}) -> Bo.True(Low(0n, w, x)):
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, +t}:
      K.zero.succ(Bo.True(Low(0n, 1n+p, WCon{True{}, t})), Nat.double(Word.to_nat(p, t)), Equal.sym(Nat, 1n+Nat.double(Word.to_nat(p, t)), 0n, h))
    case 1n++p WCon{False{}, +t}:
      zero_low(p, t, double_zero(Word.to_nat(p, t), h))

def lt_low(d: Nat, w: Nat, x: Word(w), h: {Nat.is_lt(Word.to_nat(w, x), P.Pow(d)) == True{} : Bool}) -> Bo.True(Low(d, w, x)):
  match d w x:
    case 0n +w +x:
      zero_low(w, x, K.lt.one(Word.to_nat(w, x), h))
    case 1n+_ 0n WNil{}:
      {==}
    case 1n++e 1n++p WCon{+b, +t}:
      lt_low(e, p, t, Dou.lt.unbit(b, Word.to_nat(p, t), P.Pow(e), (%Q.to.bit(p, b, t) : {Nat.is_lt(_, P.Pow(1n+e)) == True{} : Bool}; h)))

def bit_lt(b: Bool, n: Nat, k: Nat, h: {Nat.is_lt(n, k) == True{} : Bool}) -> {Nat.is_lt(Q.bit(b, n), Nat.double(k)) == True{} : Bool}:
  match b n k:
    case True{} 0n 1n+_:
      {==}
    case False{} 0n 1n+_:
      {==}
    case True{} 1n+n 1n+k:
      bit_lt(True{}, n, k, h)
    case False{} 1n+n 1n+k:
      bit_lt(False{}, n, k, h)
    case +b +n 0n:
      K.lt.zero({Nat.is_lt(Q.bit(b, n), 0n) == True{} : Bool}, n, h)

def low_lt(d: Nat, w: Nat, x: Word(w), h: Bo.True(Low(d, w, x))) -> {Nat.is_lt(Word.to_nat(w, x), P.Pow(d)) == True{} : Bool}:
  match d w x:
    case +d 0n WNil{}:
      P.pow_pos(d)
    case 0n 1n++p WCon{True{}, +t}:
      K.ff({Nat.is_lt(Word.to_nat(1n+p, WCon{True{}, t}), 1n) == True{} : Bool}, h)
    case 0n 1n++p WCon{False{}, +t}:
      %Equal.sym(Nat, Word.to_nat(p, t), 0n, K.lt.one(Word.to_nat(p, t), low_lt(0n, p, t, h))) : {Nat.is_lt(Nat.double(_), 1n) == True{} : Bool}
      {==}
    case 1n++e 1n++p WCon{+b, +t}:
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), Q.bit(b, Word.to_nat(p, t)), Q.to.bit(p, b, t)) : {Nat.is_lt(_, P.Pow(1n+e)) == True{} : Bool}
      bit_lt(b, Word.to_nat(p, t), P.Pow(e), low_lt(e, p, t, h))

# x has d bits
def Fits(d: Nat, x: U32) -> Bool:
  match x:
    case U32{w}:
      Low(d, Nu.n32(), w)

def fits_nat(+d: Nat, x: U32, h: {Nat.is_lt(U32.to_nat(x), P.Pow(d)) == True{} : Bool}) -> {Fits(d, x) == True{} : Bool}:
  match x:
    case U32{+w}:
      lt_low(d, Nu.n32(), w, h)

def nat_fits(+d: Nat, x: U32, h: {Fits(d, x) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), P.Pow(d)) == True{} : Bool}:
  match x:
    case U32{+w}:
      low_lt(d, Nu.n32(), w, h)

def fits_word(+d: Nat, +m: Nat, +w: Word(Nat.add(d, m)), h: Bo.True(Low(d, Nat.add(d, m), w))) ->
  {w == W.cat(d, m, Sd.Word.low(d, m, w), Word.zero(m)) : Word(Nat.add(d, m))}:
  Equal.trans(Word(Nat.add(d, m)), w, Cut(d, Nat.add(d, m), w), W.cat(d, m, Sd.Word.low(d, m, w), Word.zero(m)),
    low_cut(d, Nat.add(d, m), w, h),
    (%W.cat.eta(d, m, w) : {Cut(d, Nat.add(d, m), _) == W.cat(d, m, Sd.Word.low(d, m, w), Word.zero(m)) : Word(Nat.add(d, m))};
     cut_cat(d, m, Sd.Word.low(d, m, w), Sd.Word.high(d, m, w))))

type Shape2<-x: U32> is Data:
  Shape2{b0: Bool, b1: Bool, e: {x == W2(b0, b1) : U32}}

def shape2.w(-x: U32, lo: Word(2n), e: {x == W2w(lo) : U32}) -> Shape2<x>:
  match lo:
    case WCon{b0, WCon{b1, WNil{}}}:
      Shape2{b0, b1, e}

def shape2(-x: U32, h: {Fits(2n, x) == True{} : Bool}, r: Bits<x>) -> Shape2<x>:
  match r:
    case Bits{+w, +e}:
      shape2.w(x, Sd.Word.low(2n, Nu.n30(), w),
        Equal.trans(U32, x, U32{w}, W2w(Sd.Word.low(2n, Nu.n30(), w)), e,
          u32_eq(w, W.cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w), Word.zero(Nu.n30())),
            fits_word(2n, Nu.n30(), w, (%e : {Fits(2n, _) == True{} : Bool}; h)))))

type Shape5<-x: U32> is Data:
  Shape5{w: Word(5n), e: {x == W5w(w) : U32}}

def shape5(-x: U32, h: {Fits(5n, x) == True{} : Bool}, r: Bits<x>) -> Shape5<x>:
  match r:
    case Bits{+w, +e}:
      Shape5{Sd.Word.low(5n, Nu.n27(), w),
        Equal.trans(U32, x, U32{w}, W5w(Sd.Word.low(5n, Nu.n27(), w)), e,
          u32_eq(w, W.cat(5n, Nu.n27(), Sd.Word.low(5n, Nu.n27(), w), Word.zero(Nu.n27())),
            fits_word(5n, Nu.n27(), w, (%e : {Fits(5n, _) == True{} : Bool}; h))))}

type Shape24<-x: U32> is Data:
  Shape24{w: Word(24n), e: {x == W24(w) : U32}}

def shape24(-x: U32, h: {Fits(Nu.n24(), x) == True{} : Bool}, r: Bits<x>) -> Shape24<x>:
  match r:
    case Bits{+w, +e}:
      Shape24{Sd.Word.low(Nu.n24(), 8n, w),
        Equal.trans(U32, x, U32{w}, W24(Sd.Word.low(Nu.n24(), 8n, w)), e,
          u32_eq(w, W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, w), Word.zero(8n)),
            fits_word(Nu.n24(), 8n, w, (%e : {Fits(Nu.n24(), _) == True{} : Bool}; h))))}

# bit 31
def w1_bit(w: Word(1n)) -> Bool:
  match w:
    case WCon{b, WNil{}}:
      b

def Top(x: U32) -> Bool:
  match x:
    case U32{w}:
      w1_bit(Sd.Word.high(Nu.n31(), 1n, w))

def top_go(b: Bool) -> {Bool.not(U32.is_zero(WTop(b))) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def top_and_w(+lo: Word(Nu.n31()), hi: Word(1n)) -> {U32.and(U32{W.cat(Nu.n31(), 1n, lo, hi)}, 2147483648) == WTop(w1_bit(hi)) : U32}:
  match hi:
    case WCon{+b, WNil{}}:
      new_cat(lo, b)

def top_and(x: U32) -> {U32.and(x, 2147483648) == WTop(Top(x)) : U32}:
  match x:
    case U32{+w}:
      %W.cat.eta(Nu.n31(), 1n, w) : {U32.and(U32{_}, 2147483648) == WTop(w1_bit(Sd.Word.high(Nu.n31(), 1n, w))) : U32}
      top_and_w(Sd.Word.low(Nu.n31(), 1n, w), Sd.Word.high(Nu.n31(), 1n, w))

def is_top(+x: U32) -> {Mg.Ref.is_new(x) == Top(x) : Bool}:
  Equal.trans(Bool, Mg.Ref.is_new(x), Bool.not(U32.is_zero(WTop(Top(x)))), Top(x),
    Equal.cong(U32, Bool, y => Bool.not(U32.is_zero(y)), U32.and(x, 2147483648), WTop(Top(x)), top_and(x)),
    top_go(Top(x)))

def top_cat(+lo: Word(Nu.n31()), +n: Bool) -> {Top(U32{W.cat(Nu.n31(), 1n, lo, WCon{n, WNil{}})}) == n : Bool}:
  Equal.cong(Word(1n), Bool, y => w1_bit(y), Sd.Word.high(Nu.n31(), 1n, W.cat(Nu.n31(), 1n, lo, WCon{n, WNil{}})), WCon{n, WNil{}}, W.high.cat(Nu.n31(), 1n, lo, WCon{n, WNil{}}))

def top_w24(+i: Word(Nu.n24())) -> Bo.False(Top(W24(i))):
  %cat_assoc_w(Nu.n24(), 7n, 1n, i, Word.zero(7n), Word.zero(1n), W.cat(Nu.n31(), 1n, W.cat(Nu.n24(), 7n, i, Word.zero(7n)), Word.zero(1n)), W.cat(Nu.n24(), 8n, i, Word.zero(8n)), {==}, {==}) : Bo.False(Top(U32{_}))
  top_cat(W.cat(Nu.n24(), 7n, i, Word.zero(7n)), False{})

def fits24_new.go(-j: U32, s: Shape24<j>) -> Bo.False(Mg.Ref.is_new(j)):
  match s:
    case Shape24{+i, e}:
      %Equal.sym(U32, j, W24(i), e) : Bo.False(Mg.Ref.is_new(_))
      Equal.trans(Bool, Mg.Ref.is_new(W24(i)), Top(W24(i)), False{}, is_top(W24(i)), top_w24(i))

def fits24_new(+j: U32, h: {Fits(Nu.n24(), j) == True{} : Bool}) -> Bo.False(Mg.Ref.is_new(j)):
  fits24_new.go(j, shape24(j, h, bits(j)))

def zero_two(b: Bool, c: Bool) -> {U32.is_zero(U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), WCon{b, WCon{c, WCon{False{}, WNil{}}}})}) == U32.is_zero(W2(b, c)) : Bool}:
  match b c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def closed_loose.w(+lo: Word(Nu.n29()), hi: Word(3n)) ->
  {S.Ref.is_closed(U32{W.cat(Nu.n29(), 3n, lo, hi)}) == U32.is_zero(S.Ref.loose(U32{W.cat(Nu.n29(), 3n, lo, hi)})) : Bool}:
  match hi:
    case WCon{+l0, WCon{+l1, WCon{+n, WNil{}}}}:
      +l: Word(2n) = WCon{l0, WCon{l1, WNil{}}}
      %Equal.sym(U32, U32.and(U32{W.cat(Nu.n29(), 3n, lo, W.cat(2n, 1n, l, WCon{n, WNil{}}))}, 1610612736), U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))}, closed_cat(lo, l, n)) : {U32.is_zero(_) == U32.is_zero(S.Ref.loose(U32{W.cat(Nu.n29(), 3n, lo, W.cat(2n, 1n, l, WCon{n, WNil{}}))})) : Bool}
      %Equal.sym(U32, S.Ref.loose(U32{W.cat(Nu.n29(), 3n, lo, W.cat(2n, 1n, l, WCon{n, WNil{}}))}), W2w(l), loose_cat(lo, l, n)) : {U32.is_zero(U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), W.cat(2n, 1n, l, Word.zero(1n)))}) == U32.is_zero(_) : Bool}
      zero_two(l0, l1)

# no index is asked for
def closed_loose(x: U32) -> {S.Ref.is_closed(x) == U32.is_zero(S.Ref.loose(x)) : Bool}:
  match x:
    case U32{+w}:
      %W.cat.eta(Nu.n29(), 3n, w) : {S.Ref.is_closed(U32{_}) == U32.is_zero(S.Ref.loose(U32{_})) : Bool}
      closed_loose.w(Sd.Word.low(Nu.n29(), 3n, w), Sd.Word.high(Nu.n29(), 3n, w))

def mkind_fits(x: U32) -> {Fits(5n, U32.shrn(x, Nu.n27())) == True{} : Bool}:
  match x:
    case U32{+w}:
      %W.cat.eta(Nu.n27(), 5n, w) : {Fits(5n, U32.shrn(U32{_}, Nu.n27())) == True{} : Bool}
      %Equal.sym(U32, U32.shrn(U32{W.cat(Nu.n27(), 5n, Sd.Word.low(Nu.n27(), 5n, w), Sd.Word.high(Nu.n27(), 5n, w))}, Nu.n27()), W5w(Sd.Word.high(Nu.n27(), 5n, w)), shrn27(Sd.Word.low(Nu.n27(), 5n, w), Sd.Word.high(Nu.n27(), 5n, w))) : {Fits(5n, _) == True{} : Bool}
      low_cat(5n, Nu.n27(), Sd.Word.high(Nu.n27(), 5n, w))

def mloose_fits(x: U32) -> {Fits(Nu.n24(), S.Mask.loose(x)) == True{} : Bool}:
  match x:
    case U32{+w}:
      +hi: Word(Nu.n30()) = Sd.Word.high(2n, Nu.n30(), w)
      %W.cat.eta(2n, Nu.n30(), w) : {Fits(Nu.n24(), S.Mask.loose(U32{_})) == True{} : Bool}
      %W.cat.eta(Nu.n24(), 6n, hi) : {Fits(Nu.n24(), S.Mask.loose(U32{W.cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w), _)})) == True{} : Bool}
      %Equal.sym(U32, S.Mask.loose(U32{W.cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w), W.cat(Nu.n24(), 6n, Sd.Word.low(Nu.n24(), 6n, hi), Sd.Word.high(Nu.n24(), 6n, hi)))}), W24(Sd.Word.low(Nu.n24(), 6n, hi)), mloose_cat(Sd.Word.low(2n, Nu.n30(), w), Sd.Word.low(Nu.n24(), 6n, hi), Sd.Word.high(Nu.n24(), 6n, hi))) : {Fits(Nu.n24(), _) == True{} : Bool}
      low_cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 6n, hi))

def mquan_fits(x: U32) -> {Fits(2n, S.Quan.of(x)) == True{} : Bool}:
  match x:
    case U32{+w}:
      %W.cat.eta(2n, Nu.n30(), w) : {Fits(2n, S.Quan.of(U32{_})) == True{} : Bool}
      %Equal.sym(U32, S.Quan.of(U32{W.cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w), Sd.Word.high(2n, Nu.n30(), w))}), W2w(Sd.Word.low(2n, Nu.n30(), w)), mquan_cat(Sd.Word.low(2n, Nu.n30(), w), Sd.Word.high(2n, Nu.n30(), w))) : {Fits(2n, _) == True{} : Bool}
      low_cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w))

def high_or(n: Nat, +m: Nat, a: Word(Nat.add(n, m)), b: Word(Nat.add(n, m))) ->
  {Sd.Word.high(n, m, Word.or(Nat.add(n, m), a, b)) == Word.or(m, Sd.Word.high(n, m, a), Sd.Word.high(n, m, b)) : Word(m)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b:
        case WCon{_, t} WCon{_, u}:
          high_or(p, m, t, u)

def w1_or(a: Word(1n), b: Word(1n)) -> {w1_bit(Word.or(1n, a, b)) == Bool.or(w1_bit(a), w1_bit(b)) : Bool}:
  match a b:
    case WCon{_, WNil{}} WCon{_, WNil{}}:
      {==}

def top_or(x: U32, y: U32) -> {Top(U32.or(x, y)) == Bool.or(Top(x), Top(y)) : Bool}:
  match x y:
    case U32{+a} U32{+b}:
      %Equal.sym(Word(1n), Sd.Word.high(Nu.n31(), 1n, Word.or(Nu.n32(), a, b)), Word.or(1n, Sd.Word.high(Nu.n31(), 1n, a), Sd.Word.high(Nu.n31(), 1n, b)), high_or(Nu.n31(), 1n, a, b)) : {w1_bit(_) == Bool.or(w1_bit(Sd.Word.high(Nu.n31(), 1n, a)), w1_bit(Sd.Word.high(Nu.n31(), 1n, b))) : Bool}
      w1_or(Sd.Word.high(Nu.n31(), 1n, a), Sd.Word.high(Nu.n31(), 1n, b))

# The number of a term
# --------------------

def Ref.raw(k: U32, i: U32, l: U32, n: U32) -> U32:
  U32.or(U32.or(U32.shln(k, Nu.n24()), i), U32.or(U32.shln(l, Nu.n29()), n))

type RefIs<-t: U32, -k: U32, -i: U32, -l: U32, -n: Bool> is Data:
  RefIs{ek: {S.Ref.kind(t) == k : U32}, ea: {S.Ref.at(t) == i : U32}, el: {S.Ref.loose(t) == l : U32}, en: {Mg.Ref.is_new(t) == n : Bool}}

def New(b: Bool) -> U32:
  Bool.pick(U32, b, 2147483648, 0)

def new_shape(b: Bool) -> {New(b) == WTop(b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ref_bits(+i: Word(Nu.n24()), +k: Word(5n), +l: Word(2n), +n: Bool) -> RefIs<WRef(i, k, l, n), W5w(k), W24(i), W2w(l), n>:
  +hi: Word(3n) = W.cat(2n, 1n, l, WCon{n, WNil{}})
  +ek: {S.Ref.kind(WRef(i, k, l, n)) == W5w(k) : U32} = kind_cat(i, k, hi)
  +ea: {S.Ref.at(WRef(i, k, l, n)) == W24(i) : U32} = at_cat(i, W.cat(5n, 3n, k, hi))
  +el: {S.Ref.loose(WRef(i, k, l, n)) == W2w(l) : U32} =
    (%cat_assoc_w(Nu.n24(), 5n, 3n, i, k, hi, W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), hi), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi)), {==}, {==}) : {S.Ref.loose(U32{_}) == W2w(l) : U32};
     loose_cat(W.cat(Nu.n24(), 5n, i, k), l, n))
  +e31: {W.cat(Nu.n31(), 1n, W.cat(Nu.n29(), 2n, W.cat(Nu.n24(), 5n, i, k), l), WCon{n, WNil{}}) == W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi)) : Word(Nu.n32())} =
    Equal.trans(Word(Nu.n32()), W.cat(Nu.n31(), 1n, W.cat(Nu.n29(), 2n, W.cat(Nu.n24(), 5n, i, k), l), WCon{n, WNil{}}), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), hi), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi)),
      cat_assoc_w(Nu.n29(), 2n, 1n, W.cat(Nu.n24(), 5n, i, k), l, WCon{n, WNil{}}, W.cat(Nu.n31(), 1n, W.cat(Nu.n29(), 2n, W.cat(Nu.n24(), 5n, i, k), l), WCon{n, WNil{}}), W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), hi), {==}, {==}),
      cat_assoc_w(Nu.n24(), 5n, 3n, i, k, hi, W.cat(Nu.n29(), 3n, W.cat(Nu.n24(), 5n, i, k), hi), W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi)), {==}, {==}))
  +en: {Mg.Ref.is_new(WRef(i, k, l, n)) == n : Bool} =
    (%e31 : {Mg.Ref.is_new(U32{_}) == n : Bool};
     Equal.trans(Bool, Mg.Ref.is_new(U32{W.cat(Nu.n31(), 1n, W.cat(Nu.n29(), 2n, W.cat(Nu.n24(), 5n, i, k), l), WCon{n, WNil{}})}),
       Top(U32{W.cat(Nu.n31(), 1n, W.cat(Nu.n29(), 2n, W.cat(Nu.n24(), 5n, i, k), l), WCon{n, WNil{}})}), n,
       is_top(U32{W.cat(Nu.n31(), 1n, W.cat(Nu.n29(), 2n, W.cat(Nu.n24(), 5n, i, k), l), WCon{n, WNil{}})}),
       top_cat(W.cat(Nu.n29(), 2n, W.cat(Nu.n24(), 5n, i, k), l), n)))
  RefIs{ek, ea, el, en}

def ref_raw(-k: U32, -i: U32, -l: U32, +n: Bool, sk: Shape5<k>, si: Shape24<i>, sl: Shape2<l>) -> RefIs<Ref.raw(k, i, l, New(n)), k, i, l, n>:
  match sk si sl:
    case Shape5{+kw, ek} Shape24{+iw, ei} Shape2{+l0, +l1, el}:
      +lw: Word(2n) = WCon{l0, WCon{l1, WNil{}}}
      %Equal.sym(U32, k, W5w(kw), ek) : RefIs<Ref.raw(_, i, l, New(n)), _, i, l, n>
      %Equal.sym(U32, i, W24(iw), ei) : RefIs<Ref.raw(W5w(kw), _, l, New(n)), W5w(kw), _, l, n>
      %Equal.sym(U32, l, W2w(lw), el) : RefIs<Ref.raw(W5w(kw), W24(iw), _, New(n)), W5w(kw), W24(iw), _, n>
      %Equal.sym(U32, New(n), WTop(n), new_shape(n)) : RefIs<Ref.raw(W5w(kw), W24(iw), W2w(lw), _), W5w(kw), W24(iw), W2w(lw), n>
      %Equal.sym(U32, Ref.raw(W5w(kw), W24(iw), W2w(lw), WTop(n)), WRef(iw, kw, lw, n), of_cat(kw, iw, lw, n)) : RefIs<_, W5w(kw), W24(iw), W2w(lw), n>
      ref_bits(iw, kw, lw, n)

def leaf_is(-k: U32, -i: U32, sk: Shape5<k>, si: Shape24<i>) -> RefIs<S.Ref.leaf(k, i), k, i, 0, False{}>:
  match sk si:
    case Shape5{+kw, ek} Shape24{+iw, ei}:
      %Equal.sym(U32, k, W5w(kw), ek) : RefIs<S.Ref.leaf(_, i), _, i, 0, False{}>
      %Equal.sym(U32, i, W24(iw), ei) : RefIs<S.Ref.leaf(W5w(kw), _), W5w(kw), _, 0, False{}>
      %Equal.sym(U32, S.Ref.leaf(W5w(kw), W24(iw)), WRef(iw, kw, Word.zero(2n), False{}), leaf_cat(kw, iw)) : RefIs<_, W5w(kw), W24(iw), 0, False{}>
      ref_bits(iw, kw, Word.zero(2n), False{})

def free_is(-i: U32, si: Shape24<i>) -> RefIs<S.Ref.free(i), 16, i, 0, True{}>:
  match si:
    case Shape24{+iw, ei}:
      +k16: Word(5n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}
      %Equal.sym(U32, i, W24(iw), ei) : RefIs<S.Ref.free(_), 16, _, 0, True{}>
      %Equal.sym(U32, S.Ref.free(W24(iw)), WRef(iw, k16, Word.zero(2n), True{}), free_cat(iw)) : RefIs<_, 16, W24(iw), 0, True{}>
      ref_bits(iw, k16, Word.zero(2n), True{})

def Var.raw(i: U32, l: U32) -> U32:
  U32.or(S.Ref.leaf(23, i), U32.shln(l, Nu.n29()))

def var_is(-i: U32, -l: U32, si: Shape24<i>, sl: Shape2<l>) -> RefIs<Var.raw(i, l), 23, i, l, False{}>:
  match si sl:
    case Shape24{+iw, ei} Shape2{+l0, +l1, el}:
      +lw: Word(2n) = WCon{l0, WCon{l1, WNil{}}}
      +k23: Word(5n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}
      %Equal.sym(U32, i, W24(iw), ei) : RefIs<Var.raw(_, l), 23, _, l, False{}>
      %Equal.sym(U32, l, W2w(lw), el) : RefIs<Var.raw(W24(iw), _), 23, W24(iw), _, False{}>
      %Equal.sym(U32, Var.raw(W24(iw), W2w(lw)), WRef(iw, k23, lw, False{}), var_cat(iw, lw)) : RefIs<_, 23, W24(iw), W2w(lw), False{}>
      ref_bits(iw, k23, lw, False{})

def enum_is.k20(+i: Word(Nu.n24()), +k: Word(5n), +lw: Word(2n), +n: Bool) -> RefIs<S.Labels.enum(WRef(i, k, lw, n)), 20, W24(i), W2w(lw), n>:
  +k20: Word(5n) = WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}
  %Equal.sym(U32, S.Labels.enum(WRef(i, k, lw, n)), WRef(i, k20, lw, n), enum_cat(i, k, lw, n)) : RefIs<_, 20, W24(i), W2w(lw), n>
  ref_bits(i, k20, lw, n)

def enum_is.fin(+i: Word(Nu.n24()), +k: Word(5n), +lw: Word(2n), +n: Bool, r: RefIs<WRef(i, k, lw, n), W5w(k), W24(i), W2w(lw), n>) ->
  RefIs<S.Labels.enum(WRef(i, k, lw, n)), 20, S.Ref.at(WRef(i, k, lw, n)), S.Ref.loose(WRef(i, k, lw, n)), Mg.Ref.is_new(WRef(i, k, lw, n))>:
  match r:
    case RefIs{_, ea, el, en}:
      %Equal.sym(U32, S.Ref.at(WRef(i, k, lw, n)), W24(i), ea) : RefIs<S.Labels.enum(WRef(i, k, lw, n)), 20, _, S.Ref.loose(WRef(i, k, lw, n)), Mg.Ref.is_new(WRef(i, k, lw, n))>
      %Equal.sym(U32, S.Ref.loose(WRef(i, k, lw, n)), W2w(lw), el) : RefIs<S.Labels.enum(WRef(i, k, lw, n)), 20, W24(i), _, Mg.Ref.is_new(WRef(i, k, lw, n))>
      %Equal.sym(Bool, Mg.Ref.is_new(WRef(i, k, lw, n)), n, en) : RefIs<S.Labels.enum(WRef(i, k, lw, n)), 20, W24(i), W2w(lw), _>
      enum_is.k20(i, k, lw, n)

def enum_is.w(+i: Word(Nu.n24()), +k: Word(5n), hi: Word(3n)) ->
  RefIs<S.Labels.enum(U32{W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi))}), 20, S.Ref.at(U32{W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi))}), S.Ref.loose(U32{W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi))}), Mg.Ref.is_new(U32{W.cat(Nu.n24(), 8n, i, W.cat(5n, 3n, k, hi))})>:
  match hi:
    case WCon{+l0, WCon{+l1, WCon{+n, WNil{}}}}:
      +lw: Word(2n) = WCon{l0, WCon{l1, WNil{}}}
      enum_is.fin(i, k, lw, n, ref_bits(i, k, lw, n))

# the enum of a list has its place and its other bits
def enum_is(x: U32) -> RefIs<S.Labels.enum(x), 20, S.Ref.at(x), S.Ref.loose(x), Mg.Ref.is_new(x)>:
  match x:
    case U32{+w}:
      +hi: Word(8n) = Sd.Word.high(Nu.n24(), 8n, w)
      %W.cat.eta(Nu.n24(), 8n, w) : RefIs<S.Labels.enum(U32{_}), 20, S.Ref.at(U32{_}), S.Ref.loose(U32{_}), Mg.Ref.is_new(U32{_})>
      %W.cat.eta(5n, 3n, hi) : RefIs<S.Labels.enum(U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, w), _)}), 20, S.Ref.at(U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, w), _)}), S.Ref.loose(U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, w), _)}), Mg.Ref.is_new(U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, w), _)})>
      enum_is.w(Sd.Word.low(Nu.n24(), 8n, w), Sd.Word.low(5n, 3n, hi), Sd.Word.high(5n, 3n, hi))

# The mask of a row
# -----------------

def Mask.of(q: U32, l: U32, k: U32) -> U32:
  U32.or(q, U32.or(U32.shln(l, 2n), U32.shln(k, Nu.n27())))

type MaskIs<-m: U32, -q: U32, -l: U32, -k: U32> is Data:
  MaskIs{ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, eq: {S.Quan.of(m) == S.Quan.of(q) : U32}, en: {S.Mask.named(m) == S.Mask.named(q) : Bool}}

def mask_split27(+q: Word(2n), +l: Word(Nu.n24()), +nm: Bool, +k: Word(5n)) ->
  {W.cat(Nu.n27(), 5n, W.cat(2n, Nu.n25(), q, W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}})), k) == W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k})) : Word(Nu.n32())}:
  wlist_inj(Nu.n32(), W.cat(Nu.n27(), 5n, W.cat(2n, Nu.n25(), q, W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}})), k), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k})),
    (%Equal.sym(BL(), wlist(Nu.n32(), W.cat(Nu.n27(), 5n, W.cat(2n, Nu.n25(), q, W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}})), k)), app(wlist(Nu.n27(), W.cat(2n, Nu.n25(), q, W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}}))), wlist(5n, k)), wlist_cat(Nu.n27(), 5n, W.cat(2n, Nu.n25(), q, W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}})), k)) : {_ == wlist(Nu.n32(), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k}))) : BL()};
     %Equal.sym(BL(), wlist(Nu.n27(), W.cat(2n, Nu.n25(), q, W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}}))), app(wlist(2n, q), wlist(Nu.n25(), W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}}))), wlist_cat(2n, Nu.n25(), q, W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}}))) : {app(_, wlist(5n, k)) == wlist(Nu.n32(), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k}))) : BL()};
     %Equal.sym(BL(), wlist(Nu.n25(), W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}})), app(wlist(Nu.n24(), l), Con{nm, Nil{}}), wlist_cat(Nu.n24(), 1n, l, WCon{nm, WNil{}})) : {app(app(wlist(2n, q), _), wlist(5n, k)) == wlist(Nu.n32(), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k}))) : BL()};
     %Equal.sym(BL(), wlist(Nu.n32(), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k}))), app(wlist(2n, q), wlist(Nu.n30(), W.cat(Nu.n24(), 6n, l, WCon{nm, k}))), wlist_cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k}))) : {app(app(wlist(2n, q), app(wlist(Nu.n24(), l), Con{nm, Nil{}})), wlist(5n, k)) == _ : BL()};
     %Equal.sym(BL(), wlist(Nu.n30(), W.cat(Nu.n24(), 6n, l, WCon{nm, k})), app(wlist(Nu.n24(), l), Con{nm, wlist(5n, k)}), wlist_cat(Nu.n24(), 6n, l, WCon{nm, k})) : {app(app(wlist(2n, q), app(wlist(Nu.n24(), l), Con{nm, Nil{}})), wlist(5n, k)) == app(wlist(2n, q), _) : BL()};
     %Equal.sym(BL(), app(app(wlist(2n, q), app(wlist(Nu.n24(), l), Con{nm, Nil{}})), wlist(5n, k)), app(wlist(2n, q), app(app(wlist(Nu.n24(), l), Con{nm, Nil{}}), wlist(5n, k))), K.app.assoc(Bool, wlist(2n, q), app(wlist(Nu.n24(), l), Con{nm, Nil{}}), wlist(5n, k))) : {_ == app(wlist(2n, q), app(wlist(Nu.n24(), l), Con{nm, wlist(5n, k)})) : BL()};
     Equal.cong(BL(), BL(), y => app(wlist(2n, q), y), app(app(wlist(Nu.n24(), l), Con{nm, Nil{}}), wlist(5n, k)), app(wlist(Nu.n24(), l), Con{nm, wlist(5n, k)}), K.app.assoc(Bool, wlist(Nu.n24(), l), Con{nm, Nil{}}, wlist(5n, k)))))

def mask_go(+q: Word(2n), +mid: Word(Nu.n24()), +nm: Bool, +qk: Word(5n), +l: Word(Nu.n24()), +k: Word(5n)) ->
  MaskIs<WMask(q, l, nm, k), WMask(q, mid, nm, qk), W24(l), W5w(k)>:
  +ek: {U32.shrn(WMask(q, l, nm, k), Nu.n27()) == W5w(k) : U32} =
    (%mask_split27(q, l, nm, k) : {U32.shrn(U32{_}, Nu.n27()) == W5w(k) : U32};
     shrn27(W.cat(2n, Nu.n25(), q, W.cat(Nu.n24(), 1n, l, WCon{nm, WNil{}})), k))
  +el: {S.Mask.loose(WMask(q, l, nm, k)) == W24(l) : U32} = mloose_cat(q, l, WCon{nm, k})
  +eq: {S.Quan.of(WMask(q, l, nm, k)) == S.Quan.of(WMask(q, mid, nm, qk)) : U32} =
    (%Equal.sym(U32, S.Quan.of(WMask(q, l, nm, k)), W2w(q), mquan_cat(q, W.cat(Nu.n24(), 6n, l, WCon{nm, k}))) : {_ == S.Quan.of(WMask(q, mid, nm, qk)) : U32};
     Equal.sym(U32, S.Quan.of(WMask(q, mid, nm, qk)), W2w(q), mquan_cat(q, W.cat(Nu.n24(), 6n, mid, WCon{nm, qk}))))
  +en1: {U32.and(WMask(q, l, nm, k), 67108864) == U32{W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), WCon{nm, Word.zero(5n)})} : U32} =
    (%cat_assoc_w(2n, Nu.n24(), 6n, q, l, WCon{nm, k}, W.cat(Nu.n26(), 6n, W.cat(2n, Nu.n24(), q, l), WCon{nm, k}), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, l, WCon{nm, k})), {==}, {==}) : {U32.and(U32{_}, 67108864) == U32{W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), WCon{nm, Word.zero(5n)})} : U32};
     mnamed_cat(W.cat(2n, Nu.n24(), q, l), nm, k))
  +en2: {U32.and(WMask(q, mid, nm, qk), 67108864) == U32{W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), WCon{nm, Word.zero(5n)})} : U32} =
    (%cat_assoc_w(2n, Nu.n24(), 6n, q, mid, WCon{nm, qk}, W.cat(Nu.n26(), 6n, W.cat(2n, Nu.n24(), q, mid), WCon{nm, qk}), W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, mid, WCon{nm, qk})), {==}, {==}) : {U32.and(U32{_}, 67108864) == U32{W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), WCon{nm, Word.zero(5n)})} : U32};
     mnamed_cat(W.cat(2n, Nu.n24(), q, mid), nm, qk))
  +en: {S.Mask.named(WMask(q, l, nm, k)) == S.Mask.named(WMask(q, mid, nm, qk)) : Bool} =
    Equal.cong(U32, Bool, y => Bool.not(U32.is_zero(y)), U32.and(WMask(q, l, nm, k), 67108864), U32.and(WMask(q, mid, nm, qk), 67108864),
      (%Equal.sym(U32, U32.and(WMask(q, l, nm, k), 67108864), U32{W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), WCon{nm, Word.zero(5n)})}, en1) : {_ == U32.and(WMask(q, mid, nm, qk), 67108864) : U32};
       Equal.sym(U32, U32.and(WMask(q, mid, nm, qk), 67108864), U32{W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), WCon{nm, Word.zero(5n)})}, en2)))
  MaskIs{ek, el, eq, en}

def mask_is.w(+q: Word(2n), +mid: Word(Nu.n24()), hi: Word(6n), -l: U32, -k: U32, hq: {S.Mask.keep(U32{W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, mid, hi))}) == U32{W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, mid, hi))} : U32}, sl: Shape24<l>, sk: Shape5<k>) ->
  MaskIs<Mask.of(U32{W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, mid, hi))}, l, k), U32{W.cat(2n, Nu.n30(), q, W.cat(Nu.n24(), 6n, mid, hi))}, l, k>:
  match hi sl sk:
    case WCon{+nm, +qk} Shape24{+lw, el} Shape5{+kw, ek}:
      %Equal.sym(U32, l, W24(lw), el) : MaskIs<Mask.of(WMask(q, mid, nm, qk), _, k), WMask(q, mid, nm, qk), _, k>
      %Equal.sym(U32, k, W5w(kw), ek) : MaskIs<Mask.of(WMask(q, mid, nm, qk), W24(lw), _), WMask(q, mid, nm, qk), W24(lw), _>
      %hq : MaskIs<Mask.of(_, W24(lw), W5w(kw)), WMask(q, mid, nm, qk), W24(lw), W5w(kw)>
      %Equal.sym(U32, Mask.of(S.Mask.keep(WMask(q, mid, nm, qk)), W24(lw), W5w(kw)), WMask(q, lw, nm, kw), mask_cat(q, mid, nm, qk, lw, kw)) : MaskIs<_, WMask(q, mid, nm, qk), W24(lw), W5w(kw)>
      mask_go(q, mid, nm, qk, lw, kw)

def mask_is(q: U32, -l: U32, -k: U32, hq: {S.Mask.keep(q) == q : U32}, sl: Shape24<l>, sk: Shape5<k>) -> MaskIs<Mask.of(q, l, k), q, l, k>:
  match q:
    case U32{+w}:
      +hi: Word(Nu.n30()) = Sd.Word.high(2n, Nu.n30(), w)
      %W.cat.eta(2n, Nu.n30(), w) : MaskIs<Mask.of(U32{_}, l, k), U32{_}, l, k>
      %W.cat.eta(Nu.n24(), 6n, hi) : MaskIs<Mask.of(U32{W.cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w), _)}, l, k), U32{W.cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w), _)}, l, k>
      mask_is.w(Sd.Word.low(2n, Nu.n30(), w), Sd.Word.low(Nu.n24(), 6n, hi), Sd.Word.high(Nu.n24(), 6n, hi), l, k,
        (%Equal.sym(Word(Nu.n30()), W.cat(Nu.n24(), 6n, Sd.Word.low(Nu.n24(), 6n, hi), Sd.Word.high(Nu.n24(), 6n, hi)), hi, W.cat.eta(Nu.n24(), 6n, hi)) : {S.Mask.keep(U32{W.cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w), _)}) == U32{W.cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w), _)} : U32};
         %Equal.sym(Word(Nu.n32()), W.cat(2n, Nu.n30(), Sd.Word.low(2n, Nu.n30(), w), hi), w, W.cat.eta(2n, Nu.n30(), w)) : {S.Mask.keep(U32{_}) == U32{_} : U32};
         hq),
        sl, sk)

# 5-bit table equality
# --------------------

def W5(c0: Bool, c1: Bool, c2: Bool, c3: Bool, c4: Bool) -> U32:
  W5w(WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WNil{}}}}}})

def eq5_at(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool) -> Bool:
  Nat.is_eq(F(W5(a, b, c, d, e)), G(U32.to_nat(W5(a, b, c, d, e))))

def eq5_c4(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool, +d: Bool) -> Bool:
  Bool.and(eq5_at(F, G, a, b, c, d, True{}), eq5_at(F, G, a, b, c, d, False{}))

def eq5_c3(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool) -> Bool:
  Bool.and(eq5_c4(F, G, a, b, c, True{}), eq5_c4(F, G, a, b, c, False{}))

def eq5_c2(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool) -> Bool:
  Bool.and(eq5_c3(F, G, a, b, True{}), eq5_c3(F, G, a, b, False{}))

def eq5_c1(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool) -> Bool:
  Bool.and(eq5_c2(F, G, a, True{}), eq5_c2(F, G, a, False{}))

def eq5_c0(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat) -> Bool:
  Bool.and(eq5_c1(F, G, True{}), eq5_c1(F, G, False{}))

def eq5_p4(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool, +d: Bool, e: Bool, h: Bo.True(eq5_c4(F, G, a, b, c, d))) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match e:
    case True{}:
      K.eq.nat(F(W5(a, b, c, d, True{})), G(U32.to_nat(W5(a, b, c, d, True{}))), K.and.l(eq5_at(F, G, a, b, c, d, True{}), eq5_at(F, G, a, b, c, d, False{}), h))
    case False{}:
      K.eq.nat(F(W5(a, b, c, d, False{})), G(U32.to_nat(W5(a, b, c, d, False{}))), K.and.r(eq5_at(F, G, a, b, c, d, True{}), eq5_at(F, G, a, b, c, d, False{}), h))

def eq5_p3(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool, d: Bool, e: Bool, h: Bo.True(eq5_c3(F, G, a, b, c))) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match d:
    case True{}:
      eq5_p4(F, G, a, b, c, True{}, e, K.and.l(eq5_c4(F, G, a, b, c, True{}), eq5_c4(F, G, a, b, c, False{}), h))
    case False{}:
      eq5_p4(F, G, a, b, c, False{}, e, K.and.r(eq5_c4(F, G, a, b, c, True{}), eq5_c4(F, G, a, b, c, False{}), h))

def eq5_p2(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, c: Bool, d: Bool, e: Bool, h: Bo.True(eq5_c2(F, G, a, b))) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match c:
    case True{}:
      eq5_p3(F, G, a, b, True{}, d, e, K.and.l(eq5_c3(F, G, a, b, True{}), eq5_c3(F, G, a, b, False{}), h))
    case False{}:
      eq5_p3(F, G, a, b, False{}, d, e, K.and.r(eq5_c3(F, G, a, b, True{}), eq5_c3(F, G, a, b, False{}), h))

def eq5_p1(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, h: Bo.True(eq5_c1(F, G, a))) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match b:
    case True{}:
      eq5_p2(F, G, a, True{}, c, d, e, K.and.l(eq5_c2(F, G, a, True{}), eq5_c2(F, G, a, False{}), h))
    case False{}:
      eq5_p2(F, G, a, False{}, c, d, e, K.and.r(eq5_c2(F, G, a, True{}), eq5_c2(F, G, a, False{}), h))

def eq_nat5(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, h: Bo.True(eq5_c0(F, G))) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match a:
    case True{}:
      eq5_p1(F, G, True{}, b, c, d, e, K.and.l(eq5_c1(F, G, True{}), eq5_c1(F, G, False{}), h))
    case False{}:
      eq5_p1(F, G, False{}, b, c, d, e, K.and.r(eq5_c1(F, G, True{}), eq5_c1(F, G, False{}), h))

def eq_nat5_w(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, w: Word(5n), h: Bo.True(eq5_c0(F, G))) -> {F(W5w(w)) == G(U32.to_nat(W5w(w))) : Nat}:
  match w:
    case WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WNil{}}}}}}:
      eq_nat5(F, G, a, b, c, d, e, h)

def eq_kind(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, x: U32, h: Bo.True(eq5_c0(F, G))) -> {F(S.Ref.kind(x)) == G(U32.to_nat(S.Ref.kind(x))) : Nat}:
  match x:
    case U32{+w}:
      +hi: Word(8n) = Sd.Word.high(Nu.n24(), 8n, w)
      %W.cat.eta(Nu.n24(), 8n, w) : {F(S.Ref.kind(U32{_})) == G(U32.to_nat(S.Ref.kind(U32{_}))) : Nat}
      %W.cat.eta(5n, 3n, hi) : {F(S.Ref.kind(U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, w), _)})) == G(U32.to_nat(S.Ref.kind(U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, w), _)}))) : Nat}
      %Equal.sym(U32, S.Ref.kind(U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, w), W.cat(5n, 3n, Sd.Word.low(5n, 3n, hi), Sd.Word.high(5n, 3n, hi)))}), W5w(Sd.Word.low(5n, 3n, hi)), kind_cat(Sd.Word.low(Nu.n24(), 8n, w), Sd.Word.low(5n, 3n, hi), Sd.Word.high(5n, 3n, hi))) : {F(_) == G(U32.to_nat(_)) : Nat}
      eq_nat5_w(F, G, Sd.Word.low(5n, 3n, hi), h)
