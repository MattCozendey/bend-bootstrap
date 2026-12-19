import Base
import ../../../Wasm/impl.bend as W
import ../../../Shared/shared.bend as R
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_start_memory.bend as B
import ../../need_big.bend as N
import ../Lookup/compare.bend as D
import ../Packed/impl.bend as L
import ./check.bend as C
import ./words.bend as T
import ./proof.bend as P

def bool.and_comm(+a: Bool, +b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def word.and_comm(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +hb = bool.and_comm(ab, bb)
          +ht = word.and_comm(p, at, bt)
          Equal.trans(Word(1n+p), WCon{Bool.and(ab, bb), Word.and(p, at, bt)}, WCon{Bool.and(bb, ab), Word.and(p, at, bt)}, WCon{Bool.and(bb, ab), Word.and(p, bt, at)},
            Equal.cong(Bool, Word(1n+p), z => WCon{z, Word.and(p, at, bt)}, Bool.and(ab, bb), Bool.and(bb, ab), hb),
            Equal.cong(Word(p), Word(1n+p), z => WCon{Bool.and(bb, ab), z}, Word.and(p, at, bt), Word.and(p, bt, at), ht))

def u32.and_comm(+a: U32, +b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{+aw} U32{+bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, aw, bw), Word.and(32n, bw, aw), word.and_comm(32n, aw, bw))

def view(+l: Bool, +r: Bool, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Con{a, Con{b, Con{c, Con{d, _}}}}: [a, T.pick(l, b), c, T.pick(r, d)]
    case _: []

def project(+v: U32, +l: Bool, +r: Bool) ->
  {D.octets(U32.and(T.mask(l, r), v)) == view(l, r, D.octets(v)) : List<&2, Word(8n)>}:
  match v:
    case U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      match l r:
        case True{} True{}: {==}
        case True{} False{}: {==}
        case False{} True{}: {==}
        case False{} False{}: {==}

def pack_ok(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) ->
  {D.octets(T.pack(a, b, c, d)) == [a, b, c, d] : List<&2, Word(8n)>}:
  match a b c d:
    case WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WNil{}}}}}}}}} WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WNil{}}}}}}}}} WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WNil{}}}}}}}}} WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}: {==}

def head(xs: List<&2, Word(8n)>) -> Word(8n):
  match xs:
    case Nil{}: Word.zero(8n)
    case Con{a, _}: a

def tail(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}: []
    case Con{_, rest}: rest

def four(+i: Word(8n), +j: Word(8n), +k: Word(8n), +l: Word(8n),
  +a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n),
  +eq: {view(T.keep(a), T.keep(c), [i, j, k, l]) == view(T.keep(a), T.keep(c), [a, b, c, d]) : List<&2, Word(8n)>}) ->
  T.agrees([i, j, k, l], [a, b, c, d]):
  +xs = view(T.keep(a), T.keep(c), [i, j, k, l])
  +ys = view(T.keep(a), T.keep(c), [a, b, c, d])
  +p = Equal.cong(List<&2, Word(8n)>, Word(8n), z => head(z), xs, ys, eq)
  +q = Equal.cong(List<&2, Word(8n)>, Word(8n), z => head(tail(z)), xs, ys, eq)
  +r = Equal.cong(List<&2, Word(8n)>, Word(8n), z => head(tail(tail(z))), xs, ys, eq)
  +s = Equal.cong(List<&2, Word(8n)>, Word(8n), z => head(tail(tail(tail(z)))), xs, ys, eq)
  (p, (q, (r, (s, Unit{}))))

def matched(+v: U32, +a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n),
  h: {U32.and(v, T.mask(T.keep(a), T.keep(c))) == U32.and(T.mask(T.keep(a), T.keep(c)), T.pack(a, b, c, d)) : U32}) ->
  T.agrees(D.octets(v), [a, b, c, d]):
  +l = T.keep(a)
  +r = T.keep(c)
  +mask = T.mask(l, r)
  +w = T.pack(a, b, c, d)
  e = Equal.trans(U32, U32.and(mask, v), U32.and(v, mask), U32.and(mask, w), u32.and_comm(mask, v), h)
  eq = Equal.cong(U32, List<&2, Word(8n)>, z => D.octets(z), U32.and(mask, v), U32.and(mask, w), e)
  t = Equal.trans(List<&2, Word(8n)>, D.octets(U32.and(mask, v)), D.octets(U32.and(mask, w)), view(l, r, D.octets(w)), eq, project(w, l, r))
  +u = Equal.trans(List<&2, Word(8n)>, view(l, r, D.octets(v)), D.octets(U32.and(mask, v)), view(l, r, D.octets(w)),
    Equal.sym(List<&2, Word(8n)>, D.octets(U32.and(mask, v)), view(l, r, D.octets(v)), project(v, l, r)), t)
  four(R.Byte.from_u32(v), R.Byte.from_u32(U32.shrn(v, 8n)), R.Byte.from_u32(U32.shrn(v, 16n)), R.Byte.from_u32(U32.shrn(v, 24n)),
    a, b, c, d, (%pack_ok(a, b, c, d) : {view(l, r, D.octets(v)) == view(l, r, _) : List<&2, Word(8n)>}; u))

def passed(res: Maybe<List<&2, C.Check>>, +m: W.Wasm.Bytes, +x: U32) -> Data:
  match res:
    case None{}: Empty
    case Some{ts}: P.matches(ts, m, x)

def peel(+off: U32, +mask: U32, +value: U32, r: Maybe<List<&2, C.Check>>, +m: W.Wasm.Bytes, +x: U32,
  h: passed(T.prepend(C.Check{off, mask, value}, r), m, x)) ->
  S.P2({P.word(m, x, off, mask) == value : U32}, passed(r, m, x)):
  match r:
    case None{}: Empty.absurd(S.P2({P.word(m, x, off, mask) == value : U32}, Empty), h)
    case Some{ts}: h

def advance(n: Nat, +a: U32, +b: U32) -> {U32.add(a, Z.incn(n, b)) == Z.incn(n, U32.add(a, b)) : U32}:
  match n:
    case 0n: {==}
    case 1n+p:
      %Z.add.inc(a, b) : {U32.add(a, Z.incn(p, U32.inc(b))) == Z.incn(p, _) : U32}
      advance(p, a, U32.inc(b))

def join(+n: Nat, +m: W.Wasm.Bytes, +x: U32, +a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n),
  +rest: List<&2, Word(8n)>, h: T.agrees(Q.RB(4n, m, x), [a, b, c, d]),
  hr: T.agrees(Q.RB(n, m, Z.incn(4n, x)), rest)) ->
  T.agrees(Q.RB(4n+n, m, x), a <> b <> c <> d <> rest):
  (p, tail1) = h
  (q, tail2) = tail1
  (r, tail3) = tail2
  (s, _) = tail3
  (p, (q, (r, (s, hr))))

def first_of(-X: Data, -Y: Data, h: S.P2(X, Y)) -> X:
  (x, _) = h
  x

def second_of(-X: Data, -Y: Data, h: S.P2(X, Y)) -> Y:
  (_, y) = h
  y

def rb_ok(+template: List<&2, Word(8n)>, +off: U32, +m: W.Wasm.Bytes, +x: U32,
  h: passed(T.loop(template, off), m, x)) ->
  T.agrees(Q.RB(List.length(&2, Word(8n), template), m, U32.add(x, off)), template):
  match template:
    case Nil{}: Unit{}
    case Con{a, Nil{}}: h
    case Con{+a, Con{+b, Nil{}}}: Empty.absurd(T.agrees(Q.RB(2n, m, U32.add(x, off)), [a, b]), h)
    case Con{+a, Con{+b, Con{+c, Nil{}}}}: Empty.absurd(T.agrees(Q.RB(3n, m, U32.add(x, off)), [a, b, c]), h)
    case Con{+a, Con{+b, Con{+c, Con{+d, +rest}}}}:
      +addr = U32.add(x, off)
      +mask = T.mask(T.keep(a), T.keep(c))
      +n = List.length(&2, Word(8n), rest)
      +pair = peel(off, mask, U32.and(mask, T.pack(a, b, c, d)), T.loop(rest, U32.add(off, 4)), m, x, h)
      e = first_of({P.word(m, x, off, mask) == U32.and(mask, T.pack(a, b, c, d)) : U32}, passed(T.loop(rest, U32.add(off, 4)), m, x), pair)
      more = second_of({P.word(m, x, off, mask) == U32.and(mask, T.pack(a, b, c, d)) : U32}, passed(T.loop(rest, U32.add(off, 4)), m, x), pair)
      first = matched(L.load(m, addr), a, b, c, d, e)
      next = rb_ok(rest, U32.add(off, 4), m, x, more)
      join(n, m, addr, a, b, c, d, rest,
        (%D.load(m, addr) : T.agrees(_, [a, b, c, d]); first),
        (%advance(4n, x, off) : T.agrees(Q.RB(n, m, _), rest);
         %D.addr(4n, off) : T.agrees(Q.RB(n, m, U32.add(x, _)), rest); next))

def sound(+input: List<&2, Word(8n)>, +template: List<&2, Word(8n)>, +tests: List<&2, C.Check>,
  +m: W.Wasm.Bytes, +a: U32, made: {T.plan(template) == Some{tests} : Maybe<List<&2, C.Check>>},
  size: {List.length(&2, Word(8n), input) == List.length(&2, Word(8n), template) : Nat},
  +width: Nat, +max: {width == Z.H.W(32n) : Nat}, +fits: N.Le(1n+Nat.add(List.length(&2, Word(8n), input), U32.to_nat(a)), width),
  ok: P.matches(tests, W.Wasm.write.bytes(input, a, m), a)) -> T.agrees(input, template):
  +image = W.Wasm.write.bytes(input, a, m)
  +len = List.length(&2, Word(8n), template)
  h = rb_ok(template, 0, image, a, (%Equal.sym(Maybe<List<&2, C.Check>>, T.plan(template), Some{tests}, made) : passed(_, image, a); ok))
  %B.rb.wb(input, a, m, U32.to_nat(a), {==}, width, max, fits) : T.agrees(_, template)
  %Equal.sym(Nat, List.length(&2, Word(8n), input), len, size) : T.agrees(Q.RB(_, image, a), template)
  %Y.U32.add_zero(a) : T.agrees(Q.RB(len, image, _), template)
  h
