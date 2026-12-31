import Base
import ../../../src/Shared/ctrl.bend as Ct
import ../../../src/Shared/shared.bend as Sd
import ../../../src/Shared/num/int.bend as In
import ../../../src/Shared/num/float.bend as Fl
import ../../../src/Shared/proofs/amount.bend as Am

# Written by num.py. Main's text of the number defs that the branch changed, and the proof that each equals the branch's for all inputs

def old.Int.mod_width.step(+n: Nat, +v: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_ge(v, n), Nat.sub(v, n), v)

def old.Int.cmp_s(+n: Nat, a: Word(n), b: Word(n)) -> Cmp:
  Word.cmp(n, Word.xor(n, a, Sd.Word.top(n)), Word.xor(n, b, Sd.Word.top(n)))

def old.Int.abs(+n: Nat, +w: Word(n)) -> Word(n):
  Bool.pick(Word(n), Sd.Word.msb(n, w), In.Int.neg(n, w), w)

def old.Int.div_s.if(+n: Nat, z: Bool, differ: Bool, a: Word(n), b: Word(n)) ->
  Maybe<&2, Word(n)>:
  match z:
    case True{}:
      None{}
    case False{}:
      In.Int.div_s.of(n, differ, Pair.fst(Word(n), Word(n), Sd.Word.divmod(n, n, a, b)))

def old.Int.div_s(+n: Nat, +a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  old.Int.div_s.if(n, Sd.Word.is_zero(n, b), Bool.xor(Sd.Word.msb(n, a), Sd.Word.msb(n, b)),
    In.Int.abs(n, a), In.Int.abs(n, b))

def old.Int.rem_s.if(+n: Nat, z: Bool, neg: Bool, a: Word(n), b: Word(n)) ->
  Maybe<&2, Word(n)>:
  match z:
    case True{}:
      None{}
    case False{}:
      +r = Pair.snd(Word(n), Word(n), Sd.Word.divmod(n, n, a, b))
      Some{Bool.pick(Word(n), neg, In.Int.neg(n, r), r)}

def old.Int.rem_s(+n: Nat, +a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  old.Int.rem_s.if(n, Sd.Word.is_zero(n, b), Sd.Word.msb(n, a), In.Int.abs(n, a), In.Int.abs(n, b))

def old.Int.shr_s.of(n: Nat, s: Bool, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      Sd.Word.push(p, s, t)

def old.Int.shr_s.go(+n: Nat, k: Nat, +w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+p:
      old.Int.shr_s.go(n, p, In.Int.shr_s.of(n, Sd.Word.msb(n, w), w))

def old.Int.ctz.if(+p: Nat, b: Bool, c: Word(p)) -> Word(1n+p):
  match b:
    case True{}:
      Word.zero(1n+p)
    case False{}:
      Word.inc(1n+p, Word.shr.pad(p, c))

def old.Int.ctz(+n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      old.Int.ctz.if(p, b, old.Int.ctz(p, t))

def old.Int.sat.pick(-n: Nat, below: Bool, above: Bool, lo: Word(n), hi: Word(n), w: Word(n)) ->
  Word(n):
  match below:
    case True{}:
      lo
    case False{}:
      Bool.pick(Word(n), above, hi, w)

def old.Int.sat_s(+n: Nat, +k: Nat, +w: Word(Nat.add(n, k))) -> Word(n):
  old.Int.sat.pick(n,
    In.Int.is_lt_s(Nat.add(n, k), w, Sd.Word.extend(n, k, True{}, Sd.Word.top(n))),
    In.Int.is_gt_s(Nat.add(n, k), w, Sd.Word.extend(n, k, True{}, Word.not(n, Sd.Word.top(n)))),
    Sd.Word.top(n), Word.not(n, Sd.Word.top(n)), Sd.Word.low(n, k, w))

def old.Int.sat_u(+n: Nat, +k: Nat, +w: Word(Nat.add(n, k))) -> Word(n):
  old.Int.sat.pick(n,
    Sd.Word.msb(Nat.add(n, k), w),
    In.Int.is_gt_u(Nat.add(n, k), w, Sd.Word.pad(n, k, Word.not(n, Word.zero(n)))),
    Word.zero(n), Word.not(n, Word.zero(n)), Sd.Word.low(n, k, w))

def old.Float.minmax(
  +m: Nat, +e: Nat, max: Bool, o: Maybe<&2, Cmp>, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))
) -> Fl.Float.Out<Fl.Float.width(m, e)>:
  match o:
    case None{}:
      Fl.Float.Out.nan{Fl.Float.Class.is_arithmetic(Nat.add(m, 1n), Fl.Float.classify(m, e, a))
        || Fl.Float.Class.is_arithmetic(Nat.add(m, 1n), Fl.Float.classify(m, e, b))}
    case Some{LT{}}:
      Fl.Float.Out.val{Bool.pick(Word(Fl.Float.width(m, e)), max, b, a)}
    case Some{GT{}}:
      Fl.Float.Out.val{Bool.pick(Word(Fl.Float.width(m, e)), max, a, b)}
    case Some{EQ{}}:
      Fl.Float.Out.val{Bool.pick(Word(Fl.Float.width(m, e)), Bool.xor(max, Sd.Word.msb(Fl.Float.width(m, e), a)), a, b)}

def old.Float.order(+m: Nat, +e: Nat, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))) -> Maybe<&2, Cmp>:
  Bool.pick(Maybe<&2, Cmp>,
    Fl.Float.Class.is_nan(Nat.add(m, 1n), Fl.Float.classify(m, e, a)) || Fl.Float.Class.is_nan(Nat.add(m, 1n), Fl.Float.classify(m, e, b)),
    None{}, Some{Fl.Float.order.of(m, e, Fl.Float.unpack(m, e, a), Fl.Float.unpack(m, e, b))})

def old.Float.order.of(+m: Nat, +e: Nat, a: Bool & Word(Nat.add(m, e)), b: Bool & Word(Nat.add(m, e))) -> Cmp:
  match a b:
    case Tuple{False{}, ma} Tuple{False{}, mb}:
      Word.cmp(Nat.add(m, e), ma, mb)
    case Tuple{True{}, ma} Tuple{True{}, mb}:
      Word.cmp(Nat.add(m, e), mb, ma)
    case Tuple{False{}, ma} Tuple{True{}, mb}:
      Bool.pick(Cmp, Sd.Word.is_zero(Nat.add(m, e), ma) && Sd.Word.is_zero(Nat.add(m, e), mb), EQ{}, GT{})
    case Tuple{True{}, ma} Tuple{False{}, mb}:
      Bool.pick(Cmp, Sd.Word.is_zero(Nat.add(m, e), ma) && Sd.Word.is_zero(Nat.add(m, e), mb), EQ{}, LT{})

def old.Float.sum.of(+n: Nat, x: Fl.Float.Real<n>, y: Fl.Float.Real<n>) -> Fl.Float.Real<1n+n>:
  match x y:
    case Fl.Float.Real{+sa, +ga, +qa} Fl.Float.Real{+sb, +gb, +qb}:
      Bool.pick(Fl.Float.Real<1n+n>, U32.is_ge(qa, qb),
        Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb), Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa))

def old.Float.trunc_sat_u.of(+n: Nat, r: Fl.Float.Int<n>) -> Word(n):
  match r:
    case Fl.Float.Int.nan{}:
      Word.zero(n)
    case Fl.Float.Int.over{s}:
      Bool.pick(Word(n), s, Word.zero(n), Word.not(n, Word.zero(n)))
    case Fl.Float.Int.of{s, mag}:
      Bool.pick(Word(n), s, Word.zero(n), mag)

def old.Float.trunc_sat_s.of(+n: Nat, r: Fl.Float.Int<n>) -> Word(n):
  match r:
    case Fl.Float.Int.nan{}:
      Word.zero(n)
    case Fl.Float.Int.over{s}:
      Bool.pick(Word(n), s, Sd.Word.top(n), Word.not(n, Sd.Word.top(n)))
    case Fl.Float.Int.of{False{}, +mag}:
      Bool.pick(Word(n), Sd.Word.msb(n, mag), Word.not(n, Sd.Word.top(n)), mag)
    case Fl.Float.Int.of{True{}, +mag}:
      Bool.pick(Word(n), Cmp.is_le(Word.cmp(n, mag, Sd.Word.top(n))), Word.sub(n, Word.zero(n), mag), Sd.Word.top(n))

def old.Float.to_int.num(+n: Nat, +w: Nat, s: Bool, +g: Word(w), +q: U32) -> Fl.Float.Int<n>:
  Fl.Float.to_int.fit(n, w, s, Sd.Word.split(n, w, Bool.pick(Word(Nat.add(n, w)), U32.is_ge(q, Fl.Float.offset()),
      Sd.Word.shl_by(Nat.add(n, w), U32.to_nat(U32.min(U32.sub(q, Fl.Float.offset()), U32.from_nat(n))), Sd.Word.resize(w, Nat.add(n, w), g)),
      Sd.Word.resize(w, Nat.add(n, w), Sd.Word.shr_by(w, U32.to_nat(U32.min(U32.sub(Fl.Float.offset(), q), U32.from_nat(w))), g)))))

def old.Float.trunc_u.of(+n: Nat, r: Fl.Float.Int<n>) -> Maybe<&2, Word(n)>:
  match r:
    case Fl.Float.Int.of{s, +mag}:
      Bool.pick(Maybe<&2, Word(n)>, s && Bool.not(Sd.Word.is_zero(n, mag)), None{}, Some{mag})
    case _:
      None{}

def old.Float.trunc_s.of(+n: Nat, r: Fl.Float.Int<n>) -> Maybe<&2, Word(n)>:
  match r:
    case Fl.Float.Int.of{False{}, +mag}:
      Bool.pick(Maybe<&2, Word(n)>, Sd.Word.msb(n, mag), None{}, Some{mag})
    case Fl.Float.Int.of{True{}, +mag}:
      Bool.pick(Maybe<&2, Word(n)>, Cmp.is_le(Word.cmp(n, mag, Sd.Word.top(n))),
        Some{Word.sub(n, Word.zero(n), mag)}, None{})
    case _:
      None{}

def old.Float.convert_s(+m: Nat, +e: Nat, +n: Nat, +i: Word(n)) -> Word(Fl.Float.width(m, e)):
  Fl.Float.round(m, e, n, Fl.Float.Real{Sd.Word.msb(n, i),
    Bool.pick(Word(n), Sd.Word.msb(n, i), Word.sub(n, Word.zero(n), i), i), Fl.Float.offset()})

def old.Float.Real.integral(d: Fl.Float.Dir, +w: Nat, x: Fl.Float.Real<w>) -> Fl.Float.Real<w>:
  match x:
    case Fl.Float.Real{+s, +g, +q}:
      Bool.pick(Fl.Float.Real<w>, U32.is_ge(q, Fl.Float.offset()), Fl.Float.Real{s, g, q},
        Fl.Float.Real.integral.of(d, w, s,
          Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(Fl.Float.offset(), q), U32.from_nat(2n+w))), 2n+w,
            WCon{False{}, WCon{False{}, g}})))

# Picks: main worked out both sides, the branch only the one it takes
def pick(-A: Type, c: Bool, -x: A, -y: A) -> {Bool.pick(A, c, x, y) == Ct.Pick.lazy(A, c, u => x, u => y) : A}:
  match c:
    case True{}: {==}
    case False{}: {==}

def pick.if(~A: Data, c: Bool, -x: A, -y: A) -> {Bool.pick(A, c, x, y) == Ct.If(~A, c, u => x, u => y) : A}:
  match c:
    case True{}: {==}
    case False{}: {==}

def pick.or(~A: Data, a: Bool, b: Bool, -x: A, -y: A) -> {Bool.pick(A, a || b, x, y) == Ct.If(~A, Ct.Or.then(a, u => b), u => x, u => y) : A}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def and(a: Bool, b: Bool) -> {(a && b) == Ct.And.then(a, u => b) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def or(a: Bool, b: Bool) -> {(a || b) == Ct.Or.then(a, u => b) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# Whole numbers
def Int.mod_width.step(+n: Nat, +v: Nat) -> {old.Int.mod_width.step(n, v) == In.Int.mod_width.step(n, v) : Nat}:
  pick.if(~Nat, Nat.is_ge(v, n), Nat.sub(v, n), v)

def Int.cmp_s(+n: Nat, a: Word(n), b: Word(n)) -> {old.Int.cmp_s(n, a, b) == In.Int.cmp_s(n, a, b) : Cmp}:
  {==}

def Int.abs(+n: Nat, +w: Word(n)) -> {old.Int.abs(n, w) == In.Int.abs(n, w) : Word(n)}:
  pick(Word(n), Sd.Word.msb(n, w), In.Int.neg(n, w), w)

def div_s.if(+n: Nat, z: Bool, -d: Bool, -a: Word(n), -b: Word(n)) -> {old.Int.div_s.if(n, z, d, a, b) ==
  Ct.Pick.lazy(Maybe<&2, Word(n)>, z, u => None{}, u => In.Int.div_s.of(n, d, Pair.fst(Word(n), Word(n), Sd.Word.divmod(n, n, a, b)))) : Maybe<&2, Word(n)>}:
  match z:
    case True{}: {==}
    case False{}: {==}

def Int.div_s(+n: Nat, +a: Word(n), +b: Word(n)) -> {old.Int.div_s(n, a, b) == In.Int.div_s(n, a, b) : Maybe<&2, Word(n)>}:
  div_s.if(n, Sd.Word.is_zero(n, b), Bool.xor(Sd.Word.msb(n, a), Sd.Word.msb(n, b)), In.Int.abs(n, a), In.Int.abs(n, b))

def rem_s.if(+n: Nat, z: Bool, g: Bool, -a: Word(n), -b: Word(n)) -> {old.Int.rem_s.if(n, z, g, a, b) ==
  Ct.Pick.lazy(Maybe<&2, Word(n)>, z, u => None{}, u => Some{Ct.Pick.lazy(Word(n), g, u2 => In.Int.neg(n, Pair.snd(Word(n), Word(n), Sd.Word.divmod(n, n, a, b))),
    u2 => Pair.snd(Word(n), Word(n), Sd.Word.divmod(n, n, a, b)))}) : Maybe<&2, Word(n)>}:
  match z g:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def Int.rem_s(+n: Nat, +a: Word(n), +b: Word(n)) -> {old.Int.rem_s(n, a, b) == In.Int.rem_s(n, a, b) : Maybe<&2, Word(n)>}:
  rem_s.if(n, Sd.Word.is_zero(n, b), Sd.Word.msb(n, a), In.Int.abs(n, a), In.Int.abs(n, b))

def Int.shr_s.of(n: Nat, s: Bool, w: Word(n)) -> {old.Int.shr_s.of(n, s, w) == In.Int.shr_s.of(n, s, w) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{_, _}: {==}

# the sign stays: so the branch may read it once
def push.msb(p: Nat, +s: Bool, t: Word(p)) -> {Sd.Word.msb(1n+p, Sd.Word.push(p, s, t)) == s : Bool}:
  match p t:
    case 0n WNil{}: {==}
    case 1n++q WCon{+b, +r}: Equal.trans(Bool, Sd.Word.msb(2n+q, WCon{b, Sd.Word.push(q, s, r)}), Sd.Word.msb(1n+q, Sd.Word.push(q, s, r)), s,
      Am.msb.tail(q, b, Sd.Word.push(q, s, r)), push.msb(q, s, r))

def sign(n: Nat, w: Word(n)) -> {Sd.Word.msb(n, In.Int.shr_s.of(n, Sd.Word.msb(n, w), w)) == Sd.Word.msb(n, w) : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{+b, +t}: push.msb(p, Sd.Word.msb(1n+p, WCon{b, t}), t)

def Int.shr_s.go(+n: Nat, k: Nat, +w: Word(n)) -> {old.Int.shr_s.go(n, k, w) == In.Int.shr_s.go(n, k, w) : Word(n)}:
  match k:
    case 0n: {==}
    case 1n++p:
      %sign(n, w) : {old.Int.shr_s.go(n, p, In.Int.shr_s.of(n, Sd.Word.msb(n, w), w)) == In.Int.shr_s.loop(n, p, _, In.Int.shr_s.of(n, Sd.Word.msb(n, w), w)) : Word(n)}
      Int.shr_s.go(n, p, In.Int.shr_s.of(n, Sd.Word.msb(n, w), w))

def Int.ctz(+n: Nat, w: Word(n)) -> {old.Int.ctz(n, w) == In.Int.ctz(n, w) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{True{}, _}: {==}
    case 1n++p WCon{False{}, +t}: Equal.cong(Word(p), Word(1n+p), x => Word.inc(1n+p, Word.shr.pad(p, x)), old.Int.ctz(p, t), In.Int.ctz(p, t), Int.ctz(p, t))

def sat(-n: Nat, a: Bool, b: Bool, -lo: Word(n), -hi: Word(n), -w: Word(n)) -> {old.Int.sat.pick(n, a, b, lo, hi, w) ==
  Ct.Pick.lazy(Word(n), a, u => lo, u => Ct.Pick.lazy(Word(n), b, u2 => hi, u2 => w)) : Word(n)}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def Int.sat_s(+n: Nat, +k: Nat, +w: Word(Nat.add(n, k))) -> {old.Int.sat_s(n, k, w) == In.Int.sat_s(n, k, w) : Word(n)}:
  sat(n, In.Int.is_lt_s(Nat.add(n, k), w, Sd.Word.extend(n, k, True{}, Sd.Word.top(n))),
    In.Int.is_gt_s(Nat.add(n, k), w, Sd.Word.extend(n, k, True{}, Word.not(n, Sd.Word.top(n)))),
    Sd.Word.top(n), Word.not(n, Sd.Word.top(n)), Sd.Word.low(n, k, w))

def Int.sat_u(+n: Nat, +k: Nat, +w: Word(Nat.add(n, k))) -> {old.Int.sat_u(n, k, w) == In.Int.sat_u(n, k, w) : Word(n)}:
  sat(n, Sd.Word.msb(Nat.add(n, k), w), In.Int.is_gt_u(Nat.add(n, k), w, Sd.Word.pad(n, k, Word.not(n, Word.zero(n)))),
    Word.zero(n), Word.not(n, Word.zero(n)), Sd.Word.low(n, k, w))

# Floats
def order(first: Bool, -n: Nat, -sa: Bool, -ga: Word(n), -qa: U32, -sb: Bool, -gb: Word(n), -qb: U32) -> {
  Bool.pick(Fl.Float.Real<1n+n>, first, Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb), Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa)) ==
  Fl.Float.sum.order(first, n, sa, ga, qa, sb, gb, qb) : Fl.Float.Real<1n+n>}:
  match first:
    case True{}: {==}
    case False{}: {==}

def Float.sum.of(+n: Nat, x: Fl.Float.Real<n>, y: Fl.Float.Real<n>) -> {old.Float.sum.of(n, x, y) == Fl.Float.sum.of(n, x, y) : Fl.Float.Real<1n+n>}:
  match x y:
    case Fl.Float.Real{+sa, +ga, +qa} Fl.Float.Real{+sb, +gb, +qb}: order(U32.is_ge(qa, qb), n, sa, ga, qa, sb, gb, qb)

def normal(-n: Nat, c: Bool, -x: Fl.Float.Real<n>, -y: Fl.Float.Real<n>) -> {Bool.pick(Fl.Float.Real<n>, c, x, y) == Fl.Float.normalize.if(n, c, x, u => y) : Fl.Float.Real<n>}:
  match c:
    case True{}: {==}
    case False{}: {==}

def Float.Real.integral(+d: Fl.Float.Dir, +w: Nat, x: Fl.Float.Real<w>) -> {old.Float.Real.integral(d, w, x) == Fl.Float.Real.integral(d, w, x) : Fl.Float.Real<w>}:
  match x:
    case Fl.Float.Real{+s, +g, +q}: normal(w, U32.is_ge(q, Fl.Float.offset()), Fl.Float.Real{s, g, q}, Fl.Float.Real.integral.of(d, w, s,
      Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(Fl.Float.offset(), q), U32.from_nat(2n+w))), 2n+w, WCon{False{}, WCon{False{}, g}})))

def Float.order.of(+m: Nat, +e: Nat, a: Bool & Word(Nat.add(m, e)), b: Bool & Word(Nat.add(m, e))) -> {old.Float.order.of(m, e, a, b) == Fl.Float.order.of(m, e, a, b) : Cmp}:
  match a b:
    case Tuple{False{}, _} Tuple{False{}, _}: {==}
    case Tuple{True{}, _} Tuple{True{}, _}: {==}
    case Tuple{False{}, +x} Tuple{True{}, +y}:
      Equal.cong(Bool, Cmp, c => Bool.pick(Cmp, c, EQ{}, GT{}), Sd.Word.is_zero(Nat.add(m, e), x) && Sd.Word.is_zero(Nat.add(m, e), y),
        Ct.And.then(Sd.Word.is_zero(Nat.add(m, e), x), u => Sd.Word.is_zero(Nat.add(m, e), y)), and(Sd.Word.is_zero(Nat.add(m, e), x), Sd.Word.is_zero(Nat.add(m, e), y)))
    case Tuple{True{}, +x} Tuple{False{}, +y}:
      Equal.cong(Bool, Cmp, c => Bool.pick(Cmp, c, EQ{}, LT{}), Sd.Word.is_zero(Nat.add(m, e), x) && Sd.Word.is_zero(Nat.add(m, e), y),
        Ct.And.then(Sd.Word.is_zero(Nat.add(m, e), x), u => Sd.Word.is_zero(Nat.add(m, e), y)), and(Sd.Word.is_zero(Nat.add(m, e), x), Sd.Word.is_zero(Nat.add(m, e), y)))

def Float.order(+m: Nat, +e: Nat, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))) -> {old.Float.order(m, e, a, b) == Fl.Float.order(m, e, a, b) : Maybe<&2, Cmp>}:
  pick.or(~Maybe<&2, Cmp>, Fl.Float.Class.is_nan(Nat.add(m, 1n), Fl.Float.classify(m, e, a)), Fl.Float.Class.is_nan(Nat.add(m, 1n), Fl.Float.classify(m, e, b)),
    None{}, Some{Fl.Float.order.of(m, e, Fl.Float.unpack(m, e, a), Fl.Float.unpack(m, e, b))})

def Float.minmax(+m: Nat, +e: Nat, -max: Bool, o: Maybe<&2, Cmp>, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))) -> {
  old.Float.minmax(m, e, max, o, a, b) == Fl.Float.minmax(m, e, max, o, a, b) : Fl.Float.Out<Fl.Float.width(m, e)>}:
  match o:
    case None{}:
      +x = {Fl.Float.Class.is_arithmetic(Nat.add(m, 1n), Fl.Float.classify(m, e, a)) : Bool}
      +y = {Fl.Float.Class.is_arithmetic(Nat.add(m, 1n), Fl.Float.classify(m, e, b)) : Bool}
      Equal.cong(Bool, Fl.Float.Out<Fl.Float.width(m, e)>, c => Fl.Float.Out.nan{c}, x || y, Ct.Or.then(x, u => y), or(x, y))
    case Some{LT{}}: {==}
    case Some{GT{}}: {==}
    case Some{EQ{}}: {==}

def Float.to_int.num(+n: Nat, +w: Nat, +s: Bool, +g: Word(w), +q: U32) -> {old.Float.to_int.num(n, w, s, g, q) == Fl.Float.to_int.num(n, w, s, g, q) : Fl.Float.Int<n>}:
  +c = {U32.is_ge(q, Fl.Float.offset()) : Bool}
  +x = {Sd.Word.shl_by(Nat.add(n, w), U32.to_nat(U32.min(U32.sub(q, Fl.Float.offset()), U32.from_nat(n))), Sd.Word.resize(w, Nat.add(n, w), g)) : Word(Nat.add(n, w))}
  +y = {Sd.Word.resize(w, Nat.add(n, w), Sd.Word.shr_by(w, U32.to_nat(U32.min(U32.sub(Fl.Float.offset(), q), U32.from_nat(w))), g)) : Word(Nat.add(n, w))}
  Equal.cong(Word(Nat.add(n, w)), Fl.Float.Int<n>, p => Fl.Float.to_int.fit(n, w, s, Sd.Word.split(n, w, p)),
    Bool.pick(Word(Nat.add(n, w)), c, x, y), Ct.Pick.lazy(Word(Nat.add(n, w)), c, u => x, u => y), pick(Word(Nat.add(n, w)), c, x, y))

def Float.trunc_u.of(+n: Nat, r: Fl.Float.Int<n>) -> {old.Float.trunc_u.of(n, r) == Fl.Float.trunc_u.of(n, r) : Maybe<&2, Word(n)>}:
  match r:
    case Fl.Float.Int.of{+s, +mag}:
      +z = {Bool.not(Sd.Word.is_zero(n, mag)) : Bool}
      Equal.cong(Bool, Maybe<&2, Word(n)>, c => Bool.pick(Maybe<&2, Word(n)>, c, None{}, Some{mag}), s && z, Ct.And.then(s, u => z), and(s, z))
    case Fl.Float.Int.nan{}: {==}
    case Fl.Float.Int.over{_}: {==}

def Float.trunc_s.of(+n: Nat, r: Fl.Float.Int<n>) -> {old.Float.trunc_s.of(n, r) == Fl.Float.trunc_s.of(n, r) : Maybe<&2, Word(n)>}:
  match r:
    case Fl.Float.Int.of{False{}, _}: {==}
    case Fl.Float.Int.of{True{}, +mag}: pick(Maybe<&2, Word(n)>, Cmp.is_le(Word.cmp(n, mag, Sd.Word.top(n))), Some{Word.sub(n, Word.zero(n), mag)}, None{})
    case Fl.Float.Int.nan{}: {==}
    case Fl.Float.Int.over{_}: {==}

def Float.trunc_sat_u.of(+n: Nat, r: Fl.Float.Int<n>) -> {old.Float.trunc_sat_u.of(n, r) == Fl.Float.trunc_sat_u.of(n, r) : Word(n)}:
  match r:
    case Fl.Float.Int.nan{}: {==}
    case Fl.Float.Int.over{s}: pick(Word(n), s, Word.zero(n), Word.not(n, Word.zero(n)))
    case Fl.Float.Int.of{s, +mag}: pick(Word(n), s, Word.zero(n), mag)

def Float.trunc_sat_s.of(+n: Nat, r: Fl.Float.Int<n>) -> {old.Float.trunc_sat_s.of(n, r) == Fl.Float.trunc_sat_s.of(n, r) : Word(n)}:
  match r:
    case Fl.Float.Int.nan{}: {==}
    case Fl.Float.Int.over{s}: pick(Word(n), s, Sd.Word.top(n), Word.not(n, Sd.Word.top(n)))
    case Fl.Float.Int.of{False{}, +mag}: pick(Word(n), Sd.Word.msb(n, mag), Word.not(n, Sd.Word.top(n)), mag)
    case Fl.Float.Int.of{True{}, +mag}: pick(Word(n), Cmp.is_le(Word.cmp(n, mag, Sd.Word.top(n))), Word.sub(n, Word.zero(n), mag), Sd.Word.top(n))

def Float.convert_s(+m: Nat, +e: Nat, +n: Nat, +i: Word(n)) -> {old.Float.convert_s(m, e, n, i) == Fl.Float.convert_s(m, e, n, i) : Word(Fl.Float.width(m, e))}:
  +s = {Sd.Word.msb(n, i) : Bool}
  +x = {Word.sub(n, Word.zero(n), i) : Word(n)}
  Equal.cong(Word(n), Word(Fl.Float.width(m, e)), p => Fl.Float.round(m, e, n, Fl.Float.Real{s, p, Fl.Float.offset()}),
    Bool.pick(Word(n), s, x, i), Ct.Pick.lazy(Word(n), s, u => x, u => i), pick(Word(n), s, x, i))
