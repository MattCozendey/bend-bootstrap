# A run that keeps a rule keeps each rule that allows more
# ========================================================
#
# For two rules of ./checked.bend, where o2 allows what o does (More): a run of o is wrong, or it is the run of o2 (FACT ins). The same for the run up to its first jump (Run, FACT leg). Made by handover/inside/checked_more.py from checked_same.bend

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./leg.bend as Leg
import ./checked.bend as Ck
import ./checked_same.bend as Cs
import ./same_res.bend as Sm
import ../../Runtime/proofs/gc_spec.bend as Sp
import ../../Runtime/proofs/bulk_mark.bend as Bm

def Either2(-A: Data, -B: Data) -> Data:
  Either<&2, &2, A, B>

# x is no value, or it is y
def Un(-A: Data, +x: Maybe<&2, A>, +y: Maybe<&2, A>) -> Data:
  Either2({x == None{} : Maybe<&2, A>}, {x == y : Maybe<&2, A>})

# r is wrong. A run that takes more steps does so with each rule that allows more, so it is not bad here
def Bad(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      False{}
    case Nt.Res.trap{}:
      False{}
    case Nt.Res.wrong{}:
      True{}
    case Nt.Res.more{}:
      False{}

# r is wrong, or it is p
def Sub(+r: Nt.Res, +p: Nt.Res) -> Data:
  Either2({Bad(r) == True{} : Bool}, {r == p : Nt.Res})

def Mub(+r: Nt.Made, +p: Nt.Made) -> Data:
  Either2({r == Nt.Made.wrong{} : Nt.Made}, {r == p : Nt.Made})

def chain(-A: Data, -B: Data, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -F: Maybe<&2, A> -> Maybe<&2, B>, -G: Maybe<&2, A> -> Maybe<&2, B>, h: Un(A, x, y), z: {F(None{}) == None{} : Maybe<&2, B>}, k: Un(B, F(x), G(x))) -> Un(B, F(x), G(y)):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Maybe<&2, A>, x, None{}, e) : {F(_) == None{} : Maybe<&2, B>}; z)}
    case Inr{e}:
      %e : Un(B, F(x), G(_))
      k

def rchain(-A: Data, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -F: Maybe<&2, A> -> Nt.Res, -G: Maybe<&2, A> -> Nt.Res, h: Un(A, x, y), z: {Bad(F(None{})) == True{} : Bool}, k: Sub(F(x), G(x))) -> Sub(F(x), G(y)):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Maybe<&2, A>, x, None{}, e) : {Bad(F(_)) == True{} : Bool}; z)}
    case Inr{e}:
      %e : Sub(F(x), G(_))
      k

def pick(-A: Data, b: Bool, c: Bool, -x: Maybe<&2, A>, h: {b == True{} : Bool} -> {c == True{} : Bool}) -> Un(A, Bool.pick(Maybe<&2, A>, b, x, None{}), Bool.pick(Maybe<&2, A>, c, x, None{})):
  match b c h:
    case False{} _ _:
      Inl{{==}}
    case True{} True{} _:
      Inr{{==}}
    case True{} False{} g:
      K.ff(Un(A, x, None{}), g({==}))

def both(-A: Data, -B: Data, -C: Data, -x: Maybe<&2, A>, -x2: Maybe<&2, A>, -y: Maybe<&2, B>, -y2: Maybe<&2, B>, -H: Maybe<&2, A> -> Maybe<&2, B> -> Maybe<&2, C>, hx: Un(A, x, x2), hy: Un(B, y, y2), z1: {H(None{}, y) == None{} : Maybe<&2, C>}, z2: {H(x, None{}) == None{} : Maybe<&2, C>}) -> Un(C, H(x, y), H(x2, y2)):
  chain(A, C, x, x2, a => H(a, y), a => H(a, y2), hx, z1, chain(B, C, y, y2, b => H(x, b), b => H(x, b), hy, z2, Inr{{==}}))

# The rules
# ---------

# each span of ps is one of qs
def Has(ps: Ck.Spans(), +a: Nat, +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Ck.Span{b, k}, rest}:
      Either2(Sigma<&2, &2, {b == a : Nat}, _ => {k == n : Nat}>, Has(rest, a, n))

def Within(ps: Ck.Spans(), +qs: Ck.Spans()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Ck.Span{+a, +n}, rest}:
      Sigma<&2, &2, Has(qs, a, n), _ => Within(rest, qs)>

# the n words from a on are in one span of ps
def Into(ps: Ck.Spans(), +a: Nat, +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Ck.Span{+b, +k}, rest}:
      Either2(Sigma<&2, &2, {Nat.is_le(b, a) == True{} : Bool}, _ => {Nat.is_le(Nat.add(n, a), Nat.add(k, b)) == True{} : Bool}>, Into(rest, a, n))

# each span of ps is before lo, or in one of qs
def Cover(ps: Ck.Spans(), +qs: Ck.Spans(), +lo: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Ck.Span{+a, +n}, rest}:
      Sigma<&2, &2, Either2({Nat.is_le(Nat.add(n, a), lo) == True{} : Bool}, Into(qs, a, n)), _ => Cover(rest, qs, lo)>

# o2 allows what o does
def More(o: Ck.Rule, o2: Ck.Rule) -> Data:
  match o o2:
    case Ck.Rule{+lo, seen, +off, +shut, +forks, +marks} Ck.Rule{+lo2, +seen2, off2, shut2, +forks2, +marks2}:
      Sigma<&2, &2, {Nat.is_le(lo2, lo) == True{} : Bool}, _ => Sigma<&2, &2, Within(seen, seen2), _ => Sigma<&2, &2, Cover(off2, off, lo), _ => Sigma<&2, &2, Within(shut2, shut), _ => Sigma<&2, &2, {forks == forks2 : Maybe<&2, List<&2, Nat>>}, _ => {marks == marks2 : Bool}>>>>>

def within.more(ps: Ck.Spans(), +qs: Ck.Spans(), +x: Ck.Span, h: Within(ps, qs)) -> Within(ps, Con{x, qs}):
  match ps x h:
    case Nil{} _ _:
      Unit{}
    case Con{Ck.Span{+a, +n}, +rest} Ck.Span{+b, +k} Tuple{g, r}:
      (Inr{g}, within.more(rest, qs, Ck.Span{b, k}, r))

def within.refl(ps: Ck.Spans()) -> Within(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Ck.Span{+a, +n}, +rest}:
      (Inl{({==}, {==})}, within.more(rest, rest, Ck.Span{a, n}, within.refl(rest)))

def into.of(qs: Ck.Spans(), +a: Nat, +n: Nat, g: Has(qs, a, n)) -> Into(qs, a, n):
  match qs g:
    case Nil{} z:
      z
    case Con{Ck.Span{+b, +k}, +rest} Inl{Tuple{+p, +q}}:
      %Equal.sym(Nat, b, a, p) : Either2(Sigma<&2, &2, {Nat.is_le(_, a) == True{} : Bool}, _ => {Nat.is_le(Nat.add(n, a), Nat.add(k, _)) == True{} : Bool}>, Into(rest, a, n))
      %Equal.sym(Nat, k, n, q) : Either2(Sigma<&2, &2, {Nat.is_le(a, a) == True{} : Bool}, _ => {Nat.is_le(Nat.add(n, a), Nat.add(_, a)) == True{} : Bool}>, Into(rest, a, n))
      Inl{(K.le.refl(a), K.le.refl(Nat.add(n, a)))}
    case Con{Ck.Span{+b, +k}, +rest} Inr{z}:
      Inr{into.of(rest, a, n, z)}

def cover.of(ps: Ck.Spans(), +qs: Ck.Spans(), +lo: Nat, h: Within(ps, qs)) -> Cover(ps, qs, lo):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Ck.Span{+a, +n}, +rest} Tuple{g, r}:
      (Inr{into.of(qs, a, n, g)}, cover.of(rest, qs, lo, r))

def or.right(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.left(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({b == True{} : Bool}, h)

def or.case(a: Bool, +b: Bool, -G: Data, h: {(a || b) == True{} : Bool}, f: {a == True{} : Bool} -> G, g: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

def in.has(qs: Ck.Spans(), +a: Nat, +n: Nat, +x: Nat, +h: {(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) == True{} : Bool}, g: Has(qs, a, n)) -> {Ck.In(qs, x) == True{} : Bool}:
  match qs g:
    case Nil{} z:
      Empty.absurd({Ck.In(Nil{}, x) == True{} : Bool}, z)
    case Con{Ck.Span{+b, +k}, +rest} Inl{Tuple{+p, +q}}:
      %Equal.sym(Nat, b, a, p) : {((Nat.is_le(_, x) && Nat.is_lt(x, Nat.add(k, _))) || Ck.In(rest, x)) == True{} : Bool}
      %Equal.sym(Nat, k, n, q) : {((Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(_, a))) || Ck.In(rest, x)) == True{} : Bool}
      or.left(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a)), Ck.In(rest, x), h)
    case Con{Ck.Span{+b, +k}, +rest} Inr{z}:
      or.right(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b)), Ck.In(rest, x), in.has(rest, a, n, x, h, z))

def in.within(ps: Ck.Spans(), +qs: Ck.Spans(), +x: Nat, w: Within(ps, qs), h: {Ck.In(ps, x) == True{} : Bool}) -> {Ck.In(qs, x) == True{} : Bool}:
  match ps w:
    case Nil{} _:
      K.ff({Ck.In(qs, x) == True{} : Bool}, h)
    case Con{Ck.Span{+a, +n}, +rest} Tuple{+g, +k}:
      or.case(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a)), Ck.In(rest, x), {Ck.In(qs, x) == True{} : Bool}, h, e => in.has(qs, a, n, x, e, g), e => in.within(rest, qs, x, k, e))

def in.span(+b: Nat, +k: Nat, +a: Nat, +n: Nat, +x: Nat, +l: {Nat.is_le(b, a) == True{} : Bool}, +u: {Nat.is_le(Nat.add(n, a), Nat.add(k, b)) == True{} : Bool}, +e: {(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) == True{} : Bool}) -> {(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b))) == True{} : Bool}:
  K.and.i(Nat.is_le(b, x), Nat.is_lt(x, Nat.add(k, b)), K.le.trans(b, a, x, l, K.and.l(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(n, a)), e)),
    K.le.lt(x, Nat.add(k, b), K.le.trans(1n+x, Nat.add(n, a), Nat.add(k, b), K.lt.le(x, Nat.add(n, a), K.and.r(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(n, a)), e)), u)))

def in.into(qs: Ck.Spans(), +a: Nat, +n: Nat, +x: Nat, +e: {(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) == True{} : Bool}, g: Into(qs, a, n)) -> {Ck.In(qs, x) == True{} : Bool}:
  match qs g:
    case Nil{} z:
      Empty.absurd({Ck.In(Nil{}, x) == True{} : Bool}, z)
    case Con{Ck.Span{+b, +k}, +rest} Inl{Tuple{+l, +u}}:
      or.left(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b)), Ck.In(rest, x), in.span(b, k, a, n, x, l, u, e))
    case Con{Ck.Span{+b, +k}, +rest} Inr{z}:
      or.right(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b)), Ck.In(rest, x), in.into(rest, a, n, x, e, z))

def le.not(x: Nat, a: Nat, h: {Nat.is_le(1n+x, a) == True{} : Bool}, g: {Nat.is_le(a, x) == True{} : Bool}) -> Empty:
  match x a h g:
    case _ 0n h0 _:
      K.ff(Empty, h0)
    case 0n 1n+_ _ g0:
      K.ff(Empty, g0)
    case 1n+q 1n+c h0 g0:
      le.not(q, c, h0, g0)

def in.one(+qs: Ck.Spans(), +lo: Nat, +a: Nat, +n: Nat, +x: Nat, +l: {Nat.is_le(lo, x) == True{} : Bool}, +e: {(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) == True{} : Bool}, g: Either2({Nat.is_le(Nat.add(n, a), lo) == True{} : Bool}, Into(qs, a, n))) -> {Ck.In(qs, x) == True{} : Bool}:
  match g:
    case Inl{b}:
      Empty.absurd({Ck.In(qs, x) == True{} : Bool}, le.not(x, lo, K.le.trans(1n+x, Nat.add(n, a), lo, K.lt.le(x, Nat.add(n, a), K.and.r(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(n, a)), e)), b), l))
    case Inr{z}:
      in.into(qs, a, n, x, e, z)

def in.cover(ps: Ck.Spans(), +qs: Ck.Spans(), +lo: Nat, +x: Nat, +l: {Nat.is_le(lo, x) == True{} : Bool}, w: Cover(ps, qs, lo), h: {Ck.In(ps, x) == True{} : Bool}) -> {Ck.In(qs, x) == True{} : Bool}:
  match ps w:
    case Nil{} _:
      K.ff({Ck.In(qs, x) == True{} : Bool}, h)
    case Con{Ck.Span{+a, +n}, +rest} Tuple{+g, +k}:
      or.case(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a)), Ck.In(rest, x), {Ck.In(qs, x) == True{} : Bool}, h, e => in.one(qs, lo, a, n, x, l, e, g), e => in.cover(rest, qs, lo, x, l, k, e))

def not.flip(a: Bool, b: Bool, f: {b == True{} : Bool} -> {a == True{} : Bool}, h: {Bool.not(a) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match a b:
    case _ False{}:
      {==}
    case True{} True{}:
      h
    case False{} True{}:
      K.ff({Bool.not(True{}) == True{} : Bool}, f({==}))

def le.down(+lo: Nat, +lo2: Nat, +x: Nat, l: {Nat.is_le(lo2, lo) == True{} : Bool}, h: {Nat.is_le(lo, x) == True{} : Bool}) -> {Nat.is_le(lo2, x) == True{} : Bool}:
  K.le.trans(lo2, lo, x, l, h)

def below(+lo: Nat, +lo2: Nat, +off: Ck.Spans(), +off2: Ck.Spans(), +x: Nat, +l: {Nat.is_le(lo2, lo) == True{} : Bool}, +f: Cover(off2, off, lo), +h: {(Nat.is_le(lo, x) && Bool.not(Ck.In(off, x))) == True{} : Bool}) -> {(Nat.is_le(lo2, x) && Bool.not(Ck.In(off2, x))) == True{} : Bool}:
  K.and.i(Nat.is_le(lo2, x), Bool.not(Ck.In(off2, x)), le.down(lo, lo2, x, l, K.and.l(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)), h)), not.flip(Ck.In(off, x), Ck.In(off2, x), e => in.cover(off2, off, lo, x, K.and.l(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)), h), f, e), K.and.r(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)), h)))

def below0(+lo: Nat, +lo2: Nat, +marks: Bool, +off: Ck.Spans(), +off2: Ck.Spans(), +x: Nat, +l: {Nat.is_le(lo2, lo) == True{} : Bool}, +f: Cover(off2, off, lo), +h: {(Nat.is_le(lo, x) && (Ck.Past0(marks, x) && Bool.not(Ck.In(off, x)))) == True{} : Bool}) -> {(Nat.is_le(lo2, x) && (Ck.Past0(marks, x) && Bool.not(Ck.In(off2, x)))) == True{} : Bool}:
  +a = K.and.l(Nat.is_le(lo, x), Ck.Past0(marks, x) && Bool.not(Ck.In(off, x)), h)
  +b = K.and.r(Nat.is_le(lo, x), Ck.Past0(marks, x) && Bool.not(Ck.In(off, x)), h)
  +g = below(lo, lo2, off, off2, x, l, f, K.and.i(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)), a, K.and.r(Ck.Past0(marks, x), Bool.not(Ck.In(off, x)), b)))
  K.and.i(Nat.is_le(lo2, x), Ck.Past0(marks, x) && Bool.not(Ck.In(off2, x)), K.and.l(Nat.is_le(lo2, x), Bool.not(Ck.In(off2, x)), g), K.and.i(Ck.Past0(marks, x), Bool.not(Ck.In(off2, x)), K.and.l(Ck.Past0(marks, x), Bool.not(Ck.In(off, x)), b), K.and.r(Nat.is_le(lo2, x), Bool.not(Ck.In(off2, x)), g)))

def ok(o: Ck.Rule, o2: Ck.Rule, +x: Nat, mo: More(o, o2), h: {Ck.Ok(o, x) == True{} : Bool}) -> {Ck.Ok(o2, x) == True{} : Bool}:
  match o o2 mo:
    case Ck.Rule{+lo, +seen, +off, +shut, +forks, +marks} Ck.Rule{+lo2, +seen2, +off2, +shut2, +forks2, +marks2} Tuple{+l, Tuple{+s, Tuple{+f, Tuple{_, Tuple{_, +em}}}}}:
      %em : {((Nat.is_le(lo2, x) && (Ck.Past0(_, x) && Bool.not(Ck.In(off2, x)))) || Ck.In(seen2, x)) == True{} : Bool}
      or.case(Nat.is_le(lo, x) && (Ck.Past0(marks, x) && Bool.not(Ck.In(off, x))), Ck.In(seen, x), {((Nat.is_le(lo2, x) && (Ck.Past0(marks, x) && Bool.not(Ck.In(off2, x)))) || Ck.In(seen2, x)) == True{} : Bool}, h,
        e => or.left(Nat.is_le(lo2, x) && (Ck.Past0(marks, x) && Bool.not(Ck.In(off2, x))), Ck.In(seen2, x), below0(lo, lo2, marks, off, off2, x, l, f, e)),
        e => or.right(Nat.is_le(lo2, x) && (Ck.Past0(marks, x) && Bool.not(Ck.In(off2, x))), Ck.In(seen2, x), in.within(seen, seen2, x, s, e)))

def put(o: Ck.Rule, o2: Ck.Rule, +x: Nat, mo: More(o, o2), +h: {Ck.Put.ok(o, x) == True{} : Bool}) -> {Ck.Put.ok(o2, x) == True{} : Bool}:
  match o o2 mo:
    case Ck.Rule{+lo, +seen, +off, +shut, +forks, +marks} Ck.Rule{+lo2, +seen2, +off2, +shut2, +forks2, +marks2} Tuple{+l, Tuple{_, Tuple{+f, Tuple{+w, _}}}}:
      +a = K.and.l(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)) && Bool.not(Ck.In(shut, x)), h)
      +b = K.and.r(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)) && Bool.not(Ck.In(shut, x)), h)
      K.and.i(Nat.is_le(lo2, x), Bool.not(Ck.In(off2, x)) && Bool.not(Ck.In(shut2, x)), le.down(lo, lo2, x, l, a),
        K.and.i(Bool.not(Ck.In(off2, x)), Bool.not(Ck.In(shut2, x)), not.flip(Ck.In(off, x), Ck.In(off2, x), e => in.cover(off2, off, lo, x, a, f, e), K.and.l(Bool.not(Ck.In(off, x)), Bool.not(Ck.In(shut, x)), b)),
          not.flip(Ck.In(shut, x), Ck.In(shut2, x), e => in.within(shut2, shut, x, w, e), K.and.r(Bool.not(Ck.In(off, x)), Bool.not(Ck.In(shut, x)), b))))

def past0(o: Ck.Rule, o2: Ck.Rule, +x: Nat, mo: More(o, o2), +h: {Ck.Rule.past0(o, x) == True{} : Bool}) -> {Ck.Rule.past0(o2, x) == True{} : Bool}:
  match o o2 mo:
    case Ck.Rule{_, _, _, _, _, +marks} Ck.Rule{_, _, _, _, _, +marks2} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +e}}}}}:
      %e : {Ck.Past0(_, x) == True{} : Bool}
      h

def byte0(+o: Ck.Rule, +o2: Ck.Rule, +x: Nat, +mo: More(o, o2), +h: {Ck.Byte.ok(o, x) == True{} : Bool}) -> {Ck.Byte.ok(o2, x) == True{} : Bool}:
  K.and.i(Ck.Rule.past0(o2, x), Ck.Put.ok(o2, x), past0(o, o2, x, mo, K.and.l(Ck.Rule.past0(o, x), Ck.Put.ok(o, x), h)), put(o, o2, x, mo, K.and.r(Ck.Rule.past0(o, x), Ck.Put.ok(o, x), h)))

def puts(+o: Ck.Rule, +o2: Ck.Rule, +a: Nat, n: Nat, +mo: More(o, o2), +h: {Ck.Puts.ok(o, a, n) == True{} : Bool}) -> {Ck.Puts.ok(o2, a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.and.i(Ck.Put.ok(o2, Nat.add(p, a)), Ck.Puts.ok(o2, a, p), put(o, o2, Nat.add(p, a), mo, K.and.l(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h)), puts(o, o2, a, p, mo, K.and.r(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h)))

def fork(forks: Maybe<&2, List<&2, Nat>>, t: Nt.Cell, +marks: Bool, +marks2: Bool, +lo: Nat, +lo2: Nat, +seen: Ck.Spans(), +seen2: Ck.Spans(), +off: Ck.Spans(), +off2: Ck.Spans(), +shut: Ck.Spans(), +shut2: Ck.Spans(), +a: Nat, h: {Ck.Fork.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, a) == True{} : Bool}) -> {Ck.Fork.ok(Ck.Rule{lo2, seen2, off2, shut2, forks, marks2}, t, a) == True{} : Bool}:
  match forks t:
    case Some{_} Nt.Cell.ctor{_, _}:
      {==}
    case Some{_} Nt.Cell.pair{_}:
      {==}
    case Some{_} Nt.Cell.con{}:
      {==}
    case Some{_} Nt.Cell.fun{}:
      {==}
    case Some{_} Nt.Cell.exp{}:
      {==}
    case Some{_} Nt.Cell.frame{}:
      h
    case None{} Nt.Cell.ctor{_, _}:
      {==}
    case None{} Nt.Cell.pair{_}:
      {==}
    case None{} Nt.Cell.con{}:
      {==}
    case None{} Nt.Cell.fun{}:
      {==}
    case None{} Nt.Cell.exp{}:
      {==}
    case None{} Nt.Cell.frame{}:
      {==}

def fork.ok(o: Ck.Rule, o2: Ck.Rule, +t: Nt.Cell, +a: Nat, mo: More(o, o2), h: {Ck.Fork.ok(o, t, a) == True{} : Bool}) -> {Ck.Fork.ok(o2, t, a) == True{} : Bool}:
  match o o2 mo:
    case Ck.Rule{+lo, +seen, +off, +shut, +forks, +marks} Ck.Rule{+lo2, +seen2, +off2, +shut2, +forks2, +marks2} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}:
      %e : {Ck.Fork.ok(Ck.Rule{lo2, seen2, off2, shut2, _, marks2}, t, a) == True{} : Bool}
      fork(forks, t, marks, marks2, lo, lo2, seen, seen2, off, off2, shut, shut2, a, h)

def cell.ok(+o: Ck.Rule, +o2: Ck.Rule, +t: Nt.Cell, +a: Nat, +n: Nat, +mo: More(o, o2), +h: {Ck.Cell.ok(o, t, a, n) == True{} : Bool}) -> {Ck.Cell.ok(o2, t, a, n) == True{} : Bool}:
  K.and.i(Ck.Fork.ok(o2, t, a), Ck.Puts.ok(o2, a, n), fork.ok(o, o2, t, a, mo, K.and.l(Ck.Fork.ok(o, t, a), Ck.Puts.ok(o, a, n), h)), puts(o, o2, a, n, mo, K.and.r(Ck.Fork.ok(o, t, a), Ck.Puts.ok(o, a, n), h)))

# Expressions
# -----------

def load(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Un(Nt.Wd, Ck.Mem.load(o, m, pages, w, i), Ck.Mem.load(o2, m, pages, w, i)):
  pick(Nt.Wd, Ck.Ok(o, Ck.Adr(w, i)), Ck.Ok(o2, Ck.Adr(w, i)), Nt.Mem.load(m, pages, w, i), h => ok(o, o2, Ck.Adr(w, i), mo, h))

def byte(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, p: Nt.Place) -> Un(Nt.Wd, Ck.Mem.byte(o, m, pages, p), Ck.Mem.byte(o2, m, pages, p)):
  match p:
    case Nt.Place{+a, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Mem.load(o, m, pages, Nt.Wd.adr{a}, 0n), Ck.Mem.load(o2, m, pages, Nt.Wd.adr{a}, 0n), w => Nt.Raw.get(w, i), w => Nt.Raw.get(w, i), load(o, o2, mo, m, pages, Nt.Wd.adr{a}, 0n), {==}, Inr{{==}})

def load.of(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Un(Nt.Wd, Ck.Exp.load.run(o, m, pages, w, i), Ck.Exp.load.run(o2, m, pages, w, i)):
  match w:
    case Some{+x}:
      load(o, o2, mo, m, pages, x, i)
    case None{}:
      Inl{{==}}

def field.if(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), ok: Bool, +m: Ck.Words(), +pages: Nat, w: Nt.Wd, +i: Nat) -> Un(Nt.Wd, Ck.Exp.field.if(o, ok, m, pages, w, i), Ck.Exp.field.if(o2, ok, m, pages, w, i)):
  match ok w:
    case False{} _:
      Inl{{==}}
    case True{} Nt.Wd.ptr{+t, +d, +a, +u}:
      load(o, o2, mo, m, pages, Nt.Wd.ptr{t, d, a, u}, i)
    case True{} Nt.Wd.ctor{_}:
      Inr{{==}}
    case True{} Nt.Wd.odd{_}:
      Inr{{==}}
    case True{} Nt.Wd.lab{_}:
      Inr{{==}}
    case True{} Nt.Wd.rfl{}:
      Inr{{==}}
    case True{} Nt.Wd.opq{}:
      Inr{{==}}
    case True{} Nt.Wd.nil{}:
      Inr{{==}}
    case True{} Nt.Wd.nat{_}:
      Inr{{==}}
    case True{} Nt.Wd.word{_, _}:
      Inr{{==}}
    case True{} Nt.Wd.u32{_}:
      Inr{{==}}
    case True{} Nt.Wd.fun{_}:
      Inr{{==}}
    case True{} Nt.Wd.exp{_}:
      Inr{{==}}
    case True{} Nt.Wd.none{}:
      Inr{{==}}
    case True{} Nt.Wd.hdr{_, _}:
      Inr{{==}}
    case True{} Nt.Wd.fwd{_}:
      Inr{{==}}
    case True{} Nt.Wd.adr{_}:
      Inr{{==}}
    case True{} Nt.Wd.num{_}:
      Inr{{==}}
    case True{} Nt.Wd.arr{_, _, _, _}:
      Inr{{==}}
    case True{} Nt.Wd.flat{_, _}:
      Inr{{==}}
    case True{} Nt.Wd.slot{_, _}:
      Inr{{==}}
    case True{} Nt.Wd.raw{_}:
      Inr{{==}}

def field.of(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, +k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Un(Nt.Wd, Ck.Exp.field.run(o, m, pages, k, w, i), Ck.Exp.field.run(o2, m, pages, k, w, i)):
  match w:
    case Some{+x}:
      field.if(o, o2, mo, Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, pages, x, i)
    case None{}:
      Inl{{==}}

def byte.at(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, +b: Nat, y: Nt.Wd) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, Some{Nt.Wd.adr{b}}, Some{y}), Ck.Exp.byte.run(o2, m, pages, Some{Nt.Wd.adr{b}}, Some{y})):
  match y:
    case Nt.Wd.num{+n}:
      byte(o, o2, mo, m, pages, Nt.Place.of(n, b))
    case Nt.Wd.ptr{_, _, _, _}:
      Inl{{==}}
    case Nt.Wd.ctor{_}:
      Inl{{==}}
    case Nt.Wd.odd{_}:
      Inl{{==}}
    case Nt.Wd.lab{_}:
      Inl{{==}}
    case Nt.Wd.rfl{}:
      Inl{{==}}
    case Nt.Wd.opq{}:
      Inl{{==}}
    case Nt.Wd.nil{}:
      Inl{{==}}
    case Nt.Wd.nat{_}:
      Inl{{==}}
    case Nt.Wd.word{_, _}:
      Inl{{==}}
    case Nt.Wd.u32{_}:
      Inl{{==}}
    case Nt.Wd.fun{_}:
      Inl{{==}}
    case Nt.Wd.exp{_}:
      Inl{{==}}
    case Nt.Wd.none{}:
      Inl{{==}}
    case Nt.Wd.hdr{_, _}:
      Inl{{==}}
    case Nt.Wd.fwd{_}:
      Inl{{==}}
    case Nt.Wd.adr{_}:
      Inl{{==}}
    case Nt.Wd.arr{_, _, _, _}:
      Inl{{==}}
    case Nt.Wd.flat{_, _}:
      Inl{{==}}
    case Nt.Wd.slot{_, _}:
      Inl{{==}}
    case Nt.Wd.raw{_}:
      Inl{{==}}

def byte.in(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, x: Nt.Wd, +y: Nt.Wd) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, Some{x}, Some{y}), Ck.Exp.byte.run(o2, m, pages, Some{x}, Some{y})):
  match x:
    case Nt.Wd.adr{+b}:
      byte.at(o, o2, mo, m, pages, b, y)
    case Nt.Wd.ptr{_, _, _, _}:
      Inl{{==}}
    case Nt.Wd.ctor{_}:
      Inl{{==}}
    case Nt.Wd.odd{_}:
      Inl{{==}}
    case Nt.Wd.lab{_}:
      Inl{{==}}
    case Nt.Wd.rfl{}:
      Inl{{==}}
    case Nt.Wd.opq{}:
      Inl{{==}}
    case Nt.Wd.nil{}:
      Inl{{==}}
    case Nt.Wd.nat{_}:
      Inl{{==}}
    case Nt.Wd.word{_, _}:
      Inl{{==}}
    case Nt.Wd.u32{_}:
      Inl{{==}}
    case Nt.Wd.fun{_}:
      Inl{{==}}
    case Nt.Wd.exp{_}:
      Inl{{==}}
    case Nt.Wd.none{}:
      Inl{{==}}
    case Nt.Wd.hdr{_, _}:
      Inl{{==}}
    case Nt.Wd.fwd{_}:
      Inl{{==}}
    case Nt.Wd.num{_}:
      Inl{{==}}
    case Nt.Wd.arr{_, _, _, _}:
      Inl{{==}}
    case Nt.Wd.flat{_, _}:
      Inl{{==}}
    case Nt.Wd.slot{_, _}:
      Inl{{==}}
    case Nt.Wd.raw{_}:
      Inl{{==}}

def op.snd(+o: Nt.Op, x: Maybe<&2, Nt.Wd>) -> {Nt.Exp.op.run(o, x, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def op.fst(+o: Nt.Op, y: Maybe<&2, Nt.Wd>) -> {Nt.Exp.op.run(o, None{}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def op.un(+o: Nt.Op, +x: Maybe<&2, Nt.Wd>, -x2: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, -y2: Maybe<&2, Nt.Wd>, hx: Un(Nt.Wd, x, x2), hy: Un(Nt.Wd, y, y2)) -> Un(Nt.Wd, Nt.Exp.op.run(o, x, y), Nt.Exp.op.run(o, x2, y2)):
  both(Nt.Wd, Nt.Wd, Nt.Wd, x, x2, y, y2, a => b => Nt.Exp.op.run(o, a, b), hx, hy, op.fst(o, y), op.snd(o, x))

def test.snd(+o: Nt.Test, x: Maybe<&2, Nt.Wd>) -> {Nt.Exp.test.run(o, x, None{}) == None{} : Maybe<&2, Bool>}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def test.fst(+o: Nt.Test, y: Maybe<&2, Nt.Wd>) -> {Nt.Exp.test.run(o, None{}, y) == None{} : Maybe<&2, Bool>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def test.un(+o: Nt.Test, +x: Maybe<&2, Nt.Wd>, -x2: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, -y2: Maybe<&2, Nt.Wd>, hx: Un(Nt.Wd, x, x2), hy: Un(Nt.Wd, y, y2)) -> Un(Bool, Nt.Exp.test.run(o, x, y), Nt.Exp.test.run(o, x2, y2)):
  both(Nt.Wd, Nt.Wd, Bool, x, x2, y, y2, a => b => Nt.Exp.test.run(o, a, b), hx, hy, test.fst(o, y), test.snd(o, x))

def cons.snd(x: Maybe<&2, Nt.Wd>) -> {Nt.Wds.cons(x, None{}) == None{} : Maybe<&2, List<&2, Nt.Wd>>}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def cons.fst(y: Maybe<&2, List<&2, Nt.Wd>>) -> {Nt.Wds.cons(None{}, y) == None{} : Maybe<&2, List<&2, Nt.Wd>>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def cons.un(+x: Maybe<&2, Nt.Wd>, -x2: Maybe<&2, Nt.Wd>, +y: Maybe<&2, List<&2, Nt.Wd>>, -y2: Maybe<&2, List<&2, Nt.Wd>>, hx: Un(Nt.Wd, x, x2), hy: Un(List<&2, Nt.Wd>, y, y2)) -> Un(List<&2, Nt.Wd>, Nt.Wds.cons(x, y), Nt.Wds.cons(x2, y2)):
  both(Nt.Wd, List<&2, Nt.Wd>, List<&2, Nt.Wd>, x, x2, y, y2, a => b => Nt.Wds.cons(a, b), hx, hy, cons.fst(y), cons.snd(x))

def place.snd.at(x: Nt.Wd) -> {Nt.Wd.place(Some{x}, None{}) == None{} : Maybe<&2, Nt.Place>}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def place.snd(x: Maybe<&2, Nt.Wd>) -> {Nt.Wd.place(x, None{}) == None{} : Maybe<&2, Nt.Place>}:
  match x:
    case Some{+a}:
      place.snd.at(a)
    case None{}:
      {==}

def place.fst(y: Maybe<&2, Nt.Wd>) -> {Nt.Wd.place(None{}, y) == None{} : Maybe<&2, Nt.Place>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def place.un(+x: Maybe<&2, Nt.Wd>, -x2: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, -y2: Maybe<&2, Nt.Wd>, hx: Un(Nt.Wd, x, x2), hy: Un(Nt.Wd, y, y2)) -> Un(Nt.Place, Nt.Wd.place(x, y), Nt.Wd.place(x2, y2)):
  both(Nt.Wd, Nt.Wd, Nt.Place, x, x2, y, y2, a => b => Nt.Wd.place(a, b), hx, hy, place.fst(y), place.snd(x))

def byte.none.at(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, x: Nt.Wd) -> {Ck.Exp.byte.run(o, m, pages, Some{x}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def byte.none(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>) -> {Ck.Exp.byte.run(o, m, pages, x, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Some{+a}:
      byte.none.at(o, o2, mo, m, pages, a)
    case None{}:
      {==}

def byte.first(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, y: Maybe<&2, Nt.Wd>) -> {Ck.Exp.byte.run(o, m, pages, None{}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def byte.of(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>, y: Maybe<&2, Nt.Wd>) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, x, y), Ck.Exp.byte.run(o2, m, pages, x, y)):
  match x y:
    case Some{+a} Some{+b}:
      byte.in(o, o2, mo, m, pages, a, b)
    case Some{+a} None{}:
      Inl{byte.none.at(o, o2, mo, m, pages, a)}
    case None{} +b:
      Inl{byte.first(o, o2, mo, m, pages, b)}

def byte.un(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +m: Ck.Words(), +pages: Nat, +x: Maybe<&2, Nt.Wd>, -x2: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, -y2: Maybe<&2, Nt.Wd>, hx: Un(Nt.Wd, x, x2), hy: Un(Nt.Wd, y, y2)) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, x, y), Ck.Exp.byte.run(o2, m, pages, x2, y2)):
  chain(Nt.Wd, Nt.Wd, x, x2, a => Ck.Exp.byte.run(o, m, pages, a, y), a => Ck.Exp.byte.run(o2, m, pages, a, y2), hx, byte.first(o, o2, mo, m, pages, y),
    chain(Nt.Wd, Nt.Wd, y, y2, b => Ck.Exp.byte.run(o, m, pages, x, b), b => Ck.Exp.byte.run(o2, m, pages, x, b), hy, byte.none(o, o2, mo, m, pages, x), byte.of(o, o2, mo, m, pages, x, y)))

def if.same(t: Maybe<&2, Bool>, -a: Maybe<&2, Nt.Wd>, -a2: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -b2: Maybe<&2, Nt.Wd>, ha: Un(Nt.Wd, a, a2), hb: Un(Nt.Wd, b, b2)) -> Un(Nt.Wd, Nt.Exp.if.run(t, a, b), Nt.Exp.if.run(t, a2, b2)):
  match t:
    case Some{True{}}:
      ha
    case Some{False{}}:
      hb
    case None{}:
      Inl{{==}}

# FACT
def exp(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), e: Nt.Exp, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat) -> Un(Nt.Wd, Ck.Exp.run(o, e, ls, m, gs, pages), Ck.Exp.run(o2, e, ls, m, gs, pages)):
  match e:
    case Nt.Exp.loc{_}:
      Inr{{==}}
    case Nt.Exp.imm{_}:
      Inr{{==}}
    case Nt.Exp.reg{_}:
      Inr{{==}}
    case Nt.Exp.load{+x, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Exp.run(o, x, ls, m, gs, pages), Ck.Exp.run(o2, x, ls, m, gs, pages), w => Ck.Exp.load.run(o, m, pages, w, i), w => Ck.Exp.load.run(o2, m, pages, w, i), exp(o, o2, mo, x, ls, m, gs, pages), {==}, load.of(o, o2, mo, m, pages, Ck.Exp.run(o, x, ls, m, gs, pages), i))
    case Nt.Exp.field{+k, +x, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Exp.run(o, x, ls, m, gs, pages), Ck.Exp.run(o2, x, ls, m, gs, pages), w => Ck.Exp.field.run(o, m, pages, k, w, i), w => Ck.Exp.field.run(o2, m, pages, k, w, i), exp(o, o2, mo, x, ls, m, gs, pages), {==}, field.of(o, o2, mo, m, pages, k, Ck.Exp.run(o, x, ls, m, gs, pages), i))
    case Nt.Exp.byte{+x, +y}:
      byte.un(o, o2, mo, m, pages, Ck.Exp.run(o, x, ls, m, gs, pages), Ck.Exp.run(o2, x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages), Ck.Exp.run(o2, y, ls, m, gs, pages), exp(o, o2, mo, x, ls, m, gs, pages), exp(o, o2, mo, y, ls, m, gs, pages))
    case Nt.Exp.op{+p, +x, +y}:
      op.un(p, Ck.Exp.run(o, x, ls, m, gs, pages), Ck.Exp.run(o2, x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages), Ck.Exp.run(o2, y, ls, m, gs, pages), exp(o, o2, mo, x, ls, m, gs, pages), exp(o, o2, mo, y, ls, m, gs, pages))
    case Nt.Exp.if{+p, +x, +y, +a, +b}:
      +t = Nt.Exp.test.run(p, Ck.Exp.run(o, x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages))
      chain(Bool, Nt.Wd, t, Nt.Exp.test.run(p, Ck.Exp.run(o2, x, ls, m, gs, pages), Ck.Exp.run(o2, y, ls, m, gs, pages)), v => Nt.Exp.if.run(v, Ck.Exp.run(o, a, ls, m, gs, pages), Ck.Exp.run(o, b, ls, m, gs, pages)), v => Nt.Exp.if.run(v, Ck.Exp.run(o2, a, ls, m, gs, pages), Ck.Exp.run(o2, b, ls, m, gs, pages)),
        test.un(p, Ck.Exp.run(o, x, ls, m, gs, pages), Ck.Exp.run(o2, x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages), Ck.Exp.run(o2, y, ls, m, gs, pages), exp(o, o2, mo, x, ls, m, gs, pages), exp(o, o2, mo, y, ls, m, gs, pages)), {==},
        if.same(t, Ck.Exp.run(o, a, ls, m, gs, pages), Ck.Exp.run(o2, a, ls, m, gs, pages), Ck.Exp.run(o, b, ls, m, gs, pages), Ck.Exp.run(o2, b, ls, m, gs, pages), exp(o, o2, mo, a, ls, m, gs, pages), exp(o, o2, mo, b, ls, m, gs, pages)))

def exps(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), es: List<&2, Nt.Exp>, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat) -> Un(List<&2, Nt.Wd>, Ck.Exp.runs(o, es, ls, m, gs, pages), Ck.Exp.runs(o2, es, ls, m, gs, pages)):
  match es:
    case Nil{}:
      Inr{{==}}
    case Con{+e, +rest}:
      cons.un(Ck.Exp.run(o, e, ls, m, gs, pages), Ck.Exp.run(o2, e, ls, m, gs, pages), Ck.Exp.runs(o, rest, ls, m, gs, pages), Ck.Exp.runs(o2, rest, ls, m, gs, pages), exp(o, o2, mo, e, ls, m, gs, pages), exps(o, o2, mo, rest, ls, m, gs, pages))

# FACT
def s.exp(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), s: Nt.State, +e: Nt.Exp, +ls: Ck.Words()) -> Un(Nt.Wd, Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls)):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exp(o, o2, mo, e, ls, m, gs, pages)

def s.exps(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), s: Nt.State, +es: List<&2, Nt.Exp>, +ls: Ck.Words()) -> Un(List<&2, Nt.Wd>, Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls)):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exps(o, o2, mo, es, ls, m, gs, pages)

def s.test(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +s: Nt.State, +t: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: Ck.Words()) -> Un(Bool, Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls)):
  test.un(t, Ck.State.exp(o, s, x, ls), Ck.State.exp(o2, s, x, ls), Ck.State.exp(o, s, y, ls), Ck.State.exp(o2, s, y, ls), s.exp(o, o2, mo, s, x, ls), s.exp(o, o2, mo, s, y, ls))

def s.store(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Un(Nt.State, Ck.State.store(o, s, a, w), Ck.State.store(o2, s, a, w)):
  pick(Nt.State, Ck.Put.ok(o, a), Ck.Put.ok(o2, a), Nt.State.store(s, a, w), h => put(o, o2, a, mo, h))

def s.put.of(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Un(Nt.State, Ck.State.put.of(o, w, s, a), Ck.State.put.of(o2, w, s, a)):
  match w:
    case Some{+x}:
      pick(Nt.State, Ck.Byte.ok(o, a), Ck.Byte.ok(o2, a), Nt.State.store(s, a, x), h => byte0(o, o2, a, mo, h))
    case None{}:
      Inl{{==}}

def s.put(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +s: Nt.State, p: Nt.Place, +b: Word(8n)) -> Un(Nt.State, Ck.State.put(o, s, p, b), Ck.State.put(o2, s, p, b)):
  match p:
    case Nt.Place{+a, +i}:
      s.put.of(o, o2, mo, Nt.Raw.put(i, Nt.State.get(s, a), b), s, a)

def cell.if(b: Bool, c: Bool, -x: Nt.Made, h: {b == True{} : Bool} -> {c == True{} : Bool}) -> Mub(Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}), Bool.pick(Nt.Made, c, x, Nt.Made.wrong{})):
  match b c h:
    case False{} _ _:
      Inl{{==}}
    case True{} True{} _:
      Inr{{==}}
    case True{} False{} g:
      K.ff(Mub(x, Nt.Made.wrong{}), g({==}))

def s.cell(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +s: Nt.State, +t: Nt.Cell, +ws: Ck.Words()) -> Mub(Ck.State.cell(o, s, t, ws), Ck.State.cell(o2, s, t, ws)):
  cell.if(Ck.Cell.ok(o, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(o2, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(s, t, ws), h => cell.ok(o, o2, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws), mo, h))

def s.flat(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +s: Nt.State, +a: Nt.Exp, +ls: Ck.Words()) -> Un(Nt.Wd, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, a, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls))):
  chain(Nt.Wd, Nt.Wd, Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), w => Nt.Flat.get(Nt.State.flat(s), w), w => Nt.Flat.get(Nt.State.flat(s), w), s.exp(o, o2, mo, s, a, ls), {==}, Inr{{==}})

def s.set(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +s: Nt.State, +a: Nt.Exp, +ls: Ck.Words(), +v: Nt.Wd) -> Un(Nt.State, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), v), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), v), s)):
  chain(Nt.Wd, Nt.State, Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), w => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), w, v), s), w => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), w, v), s), s.exp(o, o2, mo, s, a, ls), {==}, Inr{{==}})

def s.adr(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +s: Nt.State, +a: Nt.Exp, +ls: Ck.Words(), +i: Nat) -> Un(Nat, Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Ck.State.exp(o2, s, a, ls), i)):
  chain(Nt.Wd, Nat, Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), w => Nt.Wd.plus(w, i), w => Nt.Wd.plus(w, i), s.exp(o, o2, mo, s, a, ls), {==}, Inr{{==}})

# Results
# -------

def r.word.same(x: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, k: @+a: Nt.Wd -> Sub(f(a), g(a))) -> Sub(Nt.Res.word(x, f), Nt.Res.word(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      Inl{{==}}

def r.word(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, h: Un(Nt.Wd, x, y), -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, k: @+a: Nt.Wd -> Sub(f(a), g(a))) -> Sub(Nt.Res.word(x, f), Nt.Res.word(y, g)):
  rchain(Nt.Wd, x, y, a => Nt.Res.word(a, f), a => Nt.Res.word(a, g), h, {==}, r.word.same(x, f, g, k))

def r.words.same(x: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, k: @+a: List<&2, Nt.Wd> -> Sub(f(a), g(a))) -> Sub(Nt.Res.words(x, f), Nt.Res.words(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      Inl{{==}}

def r.words(+x: Maybe<&2, List<&2, Nt.Wd>>, -y: Maybe<&2, List<&2, Nt.Wd>>, h: Un(List<&2, Nt.Wd>, x, y), -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, k: @+a: List<&2, Nt.Wd> -> Sub(f(a), g(a))) -> Sub(Nt.Res.words(x, f), Nt.Res.words(y, g)):
  rchain(List<&2, Nt.Wd>, x, y, a => Nt.Res.words(a, f), a => Nt.Res.words(a, g), h, {==}, r.words.same(x, f, g, k))

def r.state.same(x: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, k: @+a: Nt.State -> Sub(f(a), g(a))) -> Sub(Nt.Res.state(x, f), Nt.Res.state(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      Inl{{==}}

def r.state(+x: Maybe<&2, Nt.State>, -y: Maybe<&2, Nt.State>, h: Un(Nt.State, x, y), -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, k: @+a: Nt.State -> Sub(f(a), g(a))) -> Sub(Nt.Res.state(x, f), Nt.Res.state(y, g)):
  rchain(Nt.State, x, y, a => Nt.Res.state(a, f), a => Nt.Res.state(a, g), h, {==}, r.state.same(x, f, g, k))

def r.code.same(x: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.code(x, f), Nt.Res.code(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      Inl{{==}}

def r.code(+x: Maybe<&2, Nt.Ins>, -y: Maybe<&2, Nt.Ins>, h: Un(Nt.Ins, x, y), -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.code(x, f), Nt.Res.code(y, g)):
  rchain(Nt.Ins, x, y, a => Nt.Res.code(a, f), a => Nt.Res.code(a, g), h, {==}, r.code.same(x, f, g, k))

def r.place.same(x: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, k: @+a: Nt.Place -> Sub(f(a), g(a))) -> Sub(Nt.Res.place(x, f), Nt.Res.place(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      Inl{{==}}

def r.place(+x: Maybe<&2, Nt.Place>, -y: Maybe<&2, Nt.Place>, h: Un(Nt.Place, x, y), -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, k: @+a: Nt.Place -> Sub(f(a), g(a))) -> Sub(Nt.Res.place(x, f), Nt.Res.place(y, g)):
  rchain(Nt.Place, x, y, a => Nt.Res.place(a, f), a => Nt.Res.place(a, g), h, {==}, r.place.same(x, f, g, k))

def r.adr.same(x: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.adr(x, f), Nt.Res.adr(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      Inl{{==}}

def r.adr(+x: Maybe<&2, Nat>, -y: Maybe<&2, Nat>, h: Un(Nat, x, y), -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.adr(x, f), Nt.Res.adr(y, g)):
  rchain(Nat, x, y, a => Nt.Res.adr(a, f), a => Nt.Res.adr(a, g), h, {==}, r.adr.same(x, f, g, k))

def r.num.at(x: Nt.Wd, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.num(Some{x}, f), Nt.Res.num(Some{x}, g)):
  match x:
    case Nt.Wd.num{+a}:
      k(a)
    case Nt.Wd.ptr{_, _, _, _}:
      Inl{{==}}
    case Nt.Wd.ctor{_}:
      Inl{{==}}
    case Nt.Wd.odd{_}:
      Inl{{==}}
    case Nt.Wd.lab{_}:
      Inl{{==}}
    case Nt.Wd.rfl{}:
      Inl{{==}}
    case Nt.Wd.opq{}:
      Inl{{==}}
    case Nt.Wd.nil{}:
      Inl{{==}}
    case Nt.Wd.nat{_}:
      Inl{{==}}
    case Nt.Wd.word{_, _}:
      Inl{{==}}
    case Nt.Wd.u32{_}:
      Inl{{==}}
    case Nt.Wd.fun{_}:
      Inl{{==}}
    case Nt.Wd.exp{_}:
      Inl{{==}}
    case Nt.Wd.none{}:
      Inl{{==}}
    case Nt.Wd.hdr{_, _}:
      Inl{{==}}
    case Nt.Wd.fwd{_}:
      Inl{{==}}
    case Nt.Wd.adr{_}:
      Inl{{==}}
    case Nt.Wd.arr{_, _, _, _}:
      Inl{{==}}
    case Nt.Wd.flat{_, _}:
      Inl{{==}}
    case Nt.Wd.slot{_, _}:
      Inl{{==}}
    case Nt.Wd.raw{_}:
      Inl{{==}}

def r.byte.word(n: Nat, w: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(Some{Nt.Wd.word{n, w}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, w}}, g)):
  match n w:
    case 0n _:
      Inl{{==}}
    case 1n _:
      Inl{{==}}
    case 2n _:
      Inl{{==}}
    case 3n _:
      Inl{{==}}
    case 4n _:
      Inl{{==}}
    case 5n _:
      Inl{{==}}
    case 6n _:
      Inl{{==}}
    case 7n _:
      Inl{{==}}
    case 8n +b:
      k(b)
    case 9n+_ _:
      Inl{{==}}

def r.byte.at(x: Nt.Wd, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(Some{x}, f), Nt.Res.byte(Some{x}, g)):
  match x:
    case Nt.Wd.word{+n, +w}:
      r.byte.word(n, w, f, g, k)
    case Nt.Wd.ptr{_, _, _, _}:
      Inl{{==}}
    case Nt.Wd.ctor{_}:
      Inl{{==}}
    case Nt.Wd.odd{_}:
      Inl{{==}}
    case Nt.Wd.lab{_}:
      Inl{{==}}
    case Nt.Wd.rfl{}:
      Inl{{==}}
    case Nt.Wd.opq{}:
      Inl{{==}}
    case Nt.Wd.nil{}:
      Inl{{==}}
    case Nt.Wd.nat{_}:
      Inl{{==}}
    case Nt.Wd.u32{_}:
      Inl{{==}}
    case Nt.Wd.fun{_}:
      Inl{{==}}
    case Nt.Wd.exp{_}:
      Inl{{==}}
    case Nt.Wd.none{}:
      Inl{{==}}
    case Nt.Wd.hdr{_, _}:
      Inl{{==}}
    case Nt.Wd.fwd{_}:
      Inl{{==}}
    case Nt.Wd.adr{_}:
      Inl{{==}}
    case Nt.Wd.num{_}:
      Inl{{==}}
    case Nt.Wd.arr{_, _, _, _}:
      Inl{{==}}
    case Nt.Wd.flat{_, _}:
      Inl{{==}}
    case Nt.Wd.slot{_, _}:
      Inl{{==}}
    case Nt.Wd.raw{_}:
      Inl{{==}}

def r.num.same(x: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.num(x, f), Nt.Res.num(x, g)):
  match x:
    case Some{+a}:
      r.num.at(a, f, g, k)
    case None{}:
      Inl{{==}}

def r.num(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, h: Un(Nt.Wd, x, y), -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.num(x, f), Nt.Res.num(y, g)):
  rchain(Nt.Wd, x, y, a => Nt.Res.num(a, f), a => Nt.Res.num(a, g), h, {==}, r.num.same(x, f, g, k))

def r.byte.same(x: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(x, f), Nt.Res.byte(x, g)):
  match x:
    case Some{+a}:
      r.byte.at(a, f, g, k)
    case None{}:
      Inl{{==}}

def r.byte(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, h: Un(Nt.Wd, x, y), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(x, f), Nt.Res.byte(y, g)):
  rchain(Nt.Wd, x, y, a => Nt.Res.byte(a, f), a => Nt.Res.byte(a, g), h, {==}, r.byte.same(x, f, g, k))

def r.then.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      k(w, s)
    case Nt.Res.trap{}:
      Inr{{==}}
    case Nt.Res.wrong{}:
      Inr{{==}}
    case Nt.Res.more{}:
      Inr{{==}}

def r.then.bad(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, e: {Bad(r) == True{} : Bool}) -> {Bad(Nt.Res.then(r, f)) == True{} : Bool}:
  match r:
    case Nt.Res.ret{+w, +s}:
      K.ff({Bad(Nt.Res.then(Nt.Res.ret{w, s}, f)) == True{} : Bool}, e)
    case Nt.Res.trap{}:
      K.ff({Bad(Nt.Res.then(Nt.Res.trap{}, f)) == True{} : Bool}, e)
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      K.ff({Bad(Nt.Res.then(Nt.Res.more{}, f)) == True{} : Bool}, e)

def r.then(+r: Nt.Res, -p: Nt.Res, h: Sub(r, p), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.then(r, f), Nt.Res.then(p, g)):
  match h:
    case Inl{e}:
      Inl{r.then.bad(r, f, e)}
    case Inr{e}:
      %e : Sub(Nt.Res.then(r, f), Nt.Res.then(_, g))
      r.then.same(r, f, g, k)

def r.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.need.if(b, w, s, f), Nt.Res.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      Inr{{==}}
    case Some{False{}}:
      k(w, s)
    case None{}:
      Inl{{==}}

def r.need.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.need(r, f), Nt.Res.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      r.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, k)
    case Nt.Res.trap{}:
      Inr{{==}}
    case Nt.Res.wrong{}:
      Inr{{==}}
    case Nt.Res.more{}:
      Inr{{==}}

def r.need.bad(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, e: {Bad(r) == True{} : Bool}) -> {Bad(Nt.Res.need(r, f)) == True{} : Bool}:
  match r:
    case Nt.Res.ret{+w, +s}:
      K.ff({Bad(Nt.Res.need(Nt.Res.ret{w, s}, f)) == True{} : Bool}, e)
    case Nt.Res.trap{}:
      K.ff({Bad(Nt.Res.need(Nt.Res.trap{}, f)) == True{} : Bool}, e)
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      K.ff({Bad(Nt.Res.need(Nt.Res.more{}, f)) == True{} : Bool}, e)

def r.need(+r: Nt.Res, -p: Nt.Res, h: Sub(r, p), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.need(r, f), Nt.Res.need(p, g)):
  match h:
    case Inl{e}:
      Inl{r.need.bad(r, f, e)}
    case Inr{e}:
      %e : Sub(Nt.Res.need(r, f), Nt.Res.need(_, g))
      r.need.same(r, f, g, k)

def l.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Leg.need.if(b, w, s, f), Leg.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      Inr{{==}}
    case Some{False{}}:
      k(w, s)
    case None{}:
      Inl{{==}}

def l.need.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Leg.need(r, f), Leg.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      l.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, k)
    case Nt.Res.trap{}:
      Inr{{==}}
    case Nt.Res.wrong{}:
      Inr{{==}}
    case Nt.Res.more{}:
      Inr{{==}}

def l.need.bad(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, e: {Bad(r) == True{} : Bool}) -> {Bad(Leg.need(r, f)) == True{} : Bool}:
  match r:
    case Nt.Res.ret{+w, +s}:
      K.ff({Bad(Leg.need(Nt.Res.ret{w, s}, f)) == True{} : Bool}, e)
    case Nt.Res.trap{}:
      K.ff({Bad(Leg.need(Nt.Res.trap{}, f)) == True{} : Bool}, e)
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      K.ff({Bad(Leg.need(Nt.Res.more{}, f)) == True{} : Bool}, e)

def l.need(+r: Nt.Res, -p: Nt.Res, h: Sub(r, p), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Leg.need(r, f), Leg.need(p, g)):
  match h:
    case Inl{e}:
      Inl{l.need.bad(r, f, e)}
    case Inr{e}:
      %e : Sub(Leg.need(r, f), Leg.need(_, g))
      l.need.same(r, f, g, k)

def r.made.same(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      k(w, s)
    case Nt.Made.wrong{}:
      Inl{{==}}

def r.made(+r: Nt.Made, -p: Nt.Made, h: Mub(r, p), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.made(r, f), Nt.Res.made(p, g)):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Nt.Made, r, Nt.Made.wrong{}, e) : {Bad(Nt.Res.made(_, f)) == True{} : Bool}; {==})}
    case Inr{e}:
      %e : Sub(Nt.Res.made(r, f), Nt.Res.made(_, g))
      r.made.same(r, f, g, k)

def r.if.same(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, k: Sub(f(Unit{}), f2(Unit{})), j: Sub(g(Unit{}), g2(Unit{}))) -> Sub(Nt.Res.if(b, f, g), Nt.Res.if(b, f2, g2)):
  match b:
    case Some{True{}}:
      k
    case Some{False{}}:
      j
    case None{}:
      Inl{{==}}

def r.if(+b: Maybe<&2, Bool>, -b2: Maybe<&2, Bool>, h: Un(Bool, b, b2), -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, k: Sub(f(Unit{}), f2(Unit{})), j: Sub(g(Unit{}), g2(Unit{}))) -> Sub(Nt.Res.if(b, f, g), Nt.Res.if(b2, f2, g2)):
  rchain(Bool, b, b2, a => Nt.Res.if(a, f, g), a => Nt.Res.if(a, f2, g2), h, {==}, r.if.same(b, f, g, f2, g2, k, j))

def r.fix.same(b: Maybe<&2, Bool>, -w: Maybe<&2, Nt.Wd>, -w2: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, k: Sub(Nt.Res.word(w, f), Nt.Res.word(w2, f2)), j: Sub(g(Unit{}), g2(Unit{}))) -> Sub(Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w2, f2, g2)):
  match b:
    case Some{True{}}:
      k
    case Some{False{}}:
      j
    case None{}:
      Inl{{==}}

def r.fix(+b: Maybe<&2, Bool>, -b2: Maybe<&2, Bool>, h: Un(Bool, b, b2), +w: Maybe<&2, Nt.Wd>, -w2: Maybe<&2, Nt.Wd>, hw: Un(Nt.Wd, w, w2), -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, k: @+a: Nt.Wd -> Sub(f(a), f2(a)), j: Sub(g(Unit{}), g2(Unit{}))) -> Sub(Nt.Res.fix(b, w, f, g), Nt.Res.fix(b2, w2, f2, g2)):
  rchain(Bool, b, b2, a => Nt.Res.fix(a, w, f, g), a => Nt.Res.fix(a, w2, f2, g2), h, {==}, r.fix.same(b, w, w2, f, g, f2, g2, r.word(w, w2, hw, f, f2, k), j))

def r.goto.if(b: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.goto.if(b, c, f), Nt.Res.goto.if(b, c, g)):
  match b:
    case True{}:
      k(c)
    case False{}:
      Inr{{==}}

def r.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.goto(d, n, f), Nt.Res.goto(d, n, g)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      r.goto.if(Nat.is_eq(m, n), c, f, g, k)
    case None{}:
      Inl{{==}}

def r.goto.at(+d: Maybe<&2, Nt.Fun>, -d2: Maybe<&2, Nt.Fun>, h: Un(Nt.Fun, d, d2), +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.goto(d, n, f), Nt.Res.goto(d2, n, g)):
  rchain(Nt.Fun, d, d2, a => Nt.Res.goto(a, n, f), a => Nt.Res.goto(a, n, g), h, {==}, r.goto(d, n, f, g, k))

# Functions
# ---------

# both ask about the mark of f, or none does
def marked(o: Ck.Rule, o2: Ck.Rule, mo: More(o, o2), +f: Nt.Fn) -> {Ck.Marked(o, f) == Ck.Marked(o2, f) : Bool}:
  match o o2 mo:
    case Ck.Rule{_, _, _, _, _, +marks} Ck.Rule{_, _, _, _, _, +marks2} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +e}}}}}:
      %e : {(marks && Ck.Is.bulk(f)) == (_ && Ck.Is.bulk(f)) : Bool}
      {==}

def s.find(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +fs: List<&2, Nt.Fun>, +f: Nt.Fn) -> {Ck.Plain.find(o, fs, f) == Ck.Plain.find(o2, fs, f) : Maybe<&2, Nt.Fun>}:
  Equal.cong(Bool, Maybe<&2, Nt.Fun>, b => Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, Nt.Fun.find(fs, f)), Ck.Marked(o, f), Ck.Marked(o2, f), marked(o, o2, mo, f))

def s.code(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat) -> Un(Nt.Ins, Nt.Fun.code(Ck.Plain.find(o, fs, f), n), Nt.Fun.code(Ck.Plain.find(o2, fs, f), n)):
  %s.find(o, o2, mo, fs, f) : Un(Nt.Ins, Nt.Fun.code(Ck.Plain.find(o, fs, f), n), Nt.Fun.code(_, n))
  Inr{{==}}

def s.named(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Fn>) -> Un(Nt.Fun, Ck.Plain.named(o, fs, m), Ck.Plain.named(o2, fs, m)):
  match m:
    case Some{+f}:
      %s.find(o, o2, mo, fs, f) : Un(Nt.Fun, Ck.Plain.find(o, fs, f), _)
      Inr{{==}}
    case None{}:
      Inr{{==}}

def spots(+o: Ck.Rule, +o2: Ck.Rule, ps: List<&2, Sp.Spot>, +mo: More(o, o2), +h: {Ck.Spots.ok(o, ps) == True{} : Bool}) -> {Ck.Spots.ok(o2, ps) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{+a, +n}, +r}:
      K.and.i(Ck.Puts.ok(o2, a, n), Ck.Spots.ok(o2, r), puts(o, o2, a, n, mo, K.and.l(Ck.Puts.ok(o, a, n), Ck.Spots.ok(o, r), h)), spots(o, o2, r, mo, K.and.r(Ck.Puts.ok(o, a, n), Ck.Spots.ok(o, r), h)))

def bad.wrong(r: Nt.Res, e: {Bad(r) == True{} : Bool}) -> {Nt.Res.wrong{} == r : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, +s}:
      K.ff({Nt.Res.wrong{} == Nt.Res.ret{w, s} : Nt.Res}, e)
    case Nt.Res.trap{}:
      K.ff({Nt.Res.wrong{} == Nt.Res.trap{} : Nt.Res}, e)
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      K.ff({Nt.Res.wrong{} == Nt.Res.more{} : Nt.Res}, e)

def m.both(b: Bool) -> {Bad(Bool.pick(Nt.Res, b, Nt.Res.wrong{}, Nt.Res.wrong{})) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the whole code takes more steps, or the one result is wrong
def m.meet(all: Nt.Res, +r2: Nt.Res) -> Sub(Ck.Meet(all, Nt.Res.wrong{}), Ck.Meet(all, r2)):
  match all:
    case Nt.Res.ret{+w, +s}:
      Inl{m.both(Sm.Same(Nt.Res.ret{w, s}, Nt.Res.wrong{}))}
    case Nt.Res.trap{}:
      Inl{m.both(Sm.Same(Nt.Res.trap{}, Nt.Res.wrong{}))}
    case Nt.Res.wrong{}:
      Inl{m.both(Sm.Same(Nt.Res.wrong{}, Nt.Res.wrong{}))}
    case Nt.Res.more{}:
      Inr{{==}}

def m.bad(b: Bool, c: Bool, +all: Nt.Res, +r2: Nt.Res, e: {b == True{} : Bool} -> {c == True{} : Bool}) -> Sub(Bool.pick(Nt.Res, b, Ck.Meet(all, Nt.Res.wrong{}), Nt.Res.wrong{}), Bool.pick(Nt.Res, c, Ck.Meet(all, r2), Nt.Res.wrong{})):
  match b c e:
    case False{} _ _:
      Inl{{==}}
    case True{} True{} _:
      m.meet(all, r2)
    case True{} False{} g:
      K.ff(Sub(Ck.Meet(all, Nt.Res.wrong{}), Nt.Res.wrong{}), g({==}))

def m.ok(b: Bool, c: Bool, +r: Nt.Res, e: {b == True{} : Bool} -> {c == True{} : Bool}) -> Sub(Bool.pick(Nt.Res, b, r, Nt.Res.wrong{}), Bool.pick(Nt.Res, c, r, Nt.Res.wrong{})):
  match b c e:
    case False{} _ _:
      Inl{{==}}
    case True{} True{} _:
      Inr{{==}}
    case True{} False{} g:
      K.ff(Sub(r, Nt.Res.wrong{}), g({==}))

# all is the run of the whole code from ws and s
def m.sub(+b: Bool, +c: Bool, +all: Nt.Res, +r: Nt.Res, +r2: Nt.Res, h: Sub(r, r2), e: {b == True{} : Bool} -> {c == True{} : Bool}) -> Sub(Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{}), Bool.pick(Nt.Res, c, Ck.Meet(all, r2), Nt.Res.wrong{})):
  match h:
    case Inl{g}:
      %bad.wrong(r, g) : Sub(Bool.pick(Nt.Res, b, Ck.Meet(all, _), Nt.Res.wrong{}), Bool.pick(Nt.Res, c, Ck.Meet(all, r2), Nt.Res.wrong{}))
      m.bad(b, c, all, r2, e)
    case Inr{g}:
      %g : Sub(Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{}), Bool.pick(Nt.Res, c, Ck.Meet(all, _), Nt.Res.wrong{}))
      m.ok(b, c, Ck.Meet(all, r), e)

def m.run(e: Maybe<&2, Bm.Entry>, +b: Bool, +c: Bool, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Sub(go(ws)(s), go2(ws)(s)), k: {b == True{} : Bool} -> {c == True{} : Bool}) -> Sub(Ck.Mark.run(e, b, all, go), Ck.Mark.run(e, c, all, go2)):
  match e:
    case Some{Bm.Entry{+ws, +s}}:
      m.sub(b, c, all, go(ws)(s), go2(ws)(s), h(ws)(s), k)
    case None{}:
      Inl{{==}}

def call.if(b: Bool, +o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Sub(go(ws)(s), go2(ws)(s))) -> Sub(Ck.Call.if(b, o, f, ws, s, all, go), Ck.Call.if(b, o2, f, ws, s, all, go2)):
  match b:
    case True{}:
      m.run(Bm.Fn.entry(f, ws, s), Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)), Ck.Spots.ok(o2, Bm.Fn.writes(f, ws, s)), all, go, go2, h, e => spots(o, o2, Bm.Fn.writes(f, ws, s), mo, e))
    case False{}:
      h(ws)(s)

def call(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Sub(go(ws)(s), go2(ws)(s))) -> Sub(Ck.Call.run(o, f, ws, s, all, go), Ck.Call.run(o2, f, ws, s, all, go2)):
  %marked(o, o2, mo, f) : Sub(Ck.Call.run(o, f, ws, s, all, go), Ck.Call.if(_, o2, f, ws, s, all, go2))
  call.if(Ck.Marked(o, f), o, o2, mo, f, ws, s, all, go, go2, h)


def ins(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Sub(Ck.Ins.run(o, n, c, ls, s, fs), Ck.Ins.run(o2, n, c, ls, s, fs)):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(o2, 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), s.test(o, o2, mo, s, t, x, y, ls), z => Ck.Ins.run(o, 0n, h, ls, s, fs), z => Ck.Ins.run(o, 0n, m, ls, s, fs), z => Ck.Ins.run(o2, 0n, h, ls, s, fs), z => Ck.Ins.run(o2, 0n, m, ls, s, fs), ins(o, o2, mo, 0n, h, ls, s, fs), ins(o, o2, mo, 0n, m, ls, s, fs))
    case 1n+(+p) Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), s.test(o, o2, mo, s, t, x, y, ls), z => Ck.Ins.run(o, 1n+p, h, ls, s, fs), z => Ck.Ins.run(o, 1n+p, m, ls, s, fs), z => Ck.Ins.run(o2, 1n+p, h, ls, s, fs), z => Ck.Ins.run(o2, 1n+p, m, ls, s, fs), ins(o, o2, mo, 1n+p, h, ls, s, fs), ins(o, o2, mo, 1n+p, m, ls, s, fs))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Ck.State.cell(o2, s, t, ws), w => u => Ck.Ins.run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), Ck.State.cell(o2, s, t, ws), s.cell(o, o2, mo, s, t, ws), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Ck.State.cell(o2, s, t, ws), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), Ck.State.cell(o2, s, t, ws), s.cell(o, o2, mo, s, t, ws), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Ck.State.exp(o2, s, a, ls), i), s.adr(o, o2, mo, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs))), b => Nt.Res.word(Ck.State.exp(o2, s, e, ls), w => Nt.Res.state(Ck.State.store(o2, s, b, w), u => Ck.Ins.run(o2, 0n, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Ck.State.store(o2, s, b, w), u => Ck.Ins.run(o2, 0n, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), Ck.State.store(o2, s, b, w), s.store(o, o2, mo, s, b, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs), u => Ck.Ins.run(o2, 0n, d, ls, u, fs), +u => ins(o, o2, mo, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Ck.State.exp(o2, s, a, ls), i), s.adr(o, o2, mo, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs))), b => Nt.Res.word(Ck.State.exp(o2, s, e, ls), w => Nt.Res.state(Ck.State.store(o2, s, b, w), u => Ck.Ins.run(o2, 1n+p, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Ck.State.store(o2, s, b, w), u => Ck.Ins.run(o2, 1n+p, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), Ck.State.store(o2, s, b, w), s.store(o, o2, mo, s, b, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs), u => Ck.Ins.run(o2, 1n+p, d, ls, u, fs), +u => ins(o, o2, mo, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Ck.Ins.run(o, 0n, d, ls, Nt.State.set(s, i, w), fs), w => Ck.Ins.run(o2, 0n, d, ls, Nt.State.set(s, i, w), fs), +w => ins(o, o2, mo, 0n, d, ls, Nt.State.set(s, i, w), fs))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Ck.Ins.run(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs), w => Ck.Ins.run(o2, 1n+p, d, ls, Nt.State.set(s, i, w), fs), +w => ins(o, o2, mo, 1n+p, d, ls, Nt.State.set(s, i, w), fs))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Ck.State.exp(o2, s, a, ls), Ck.State.exp(o2, s, x, ls)), place.un(Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), Ck.State.exp(o, s, x, ls), Ck.State.exp(o2, s, x, ls), s.exp(o, o2, mo, s, a, ls), s.exp(o, o2, mo, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 0n, d, ls, u, fs))), p9 => Nt.Res.byte(Ck.State.exp(o2, s, e, ls), b => Nt.Res.state(Ck.State.put(o2, s, p9, b), u => Ck.Ins.run(o2, 0n, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 0n, d, ls, u, fs)), b => Nt.Res.state(Ck.State.put(o2, s, p9, b), u => Ck.Ins.run(o2, 0n, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), Ck.State.put(o2, s, p9, b), s.put(o, o2, mo, s, p9, b), u => Ck.Ins.run(o, 0n, d, ls, u, fs), u => Ck.Ins.run(o2, 0n, d, ls, u, fs), +u => ins(o, o2, mo, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Ck.State.exp(o2, s, a, ls), Ck.State.exp(o2, s, x, ls)), place.un(Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), Ck.State.exp(o, s, x, ls), Ck.State.exp(o2, s, x, ls), s.exp(o, o2, mo, s, a, ls), s.exp(o, o2, mo, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs))), p9 => Nt.Res.byte(Ck.State.exp(o2, s, e, ls), b => Nt.Res.state(Ck.State.put(o2, s, p9, b), u => Ck.Ins.run(o2, 1n+p, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs)), b => Nt.Res.state(Ck.State.put(o2, s, p9, b), u => Ck.Ins.run(o2, 1n+p, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), Ck.State.put(o2, s, p9, b), s.put(o, o2, mo, s, p9, b), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs), u => Ck.Ins.run(o2, 1n+p, d, ls, u, fs), +u => ins(o, o2, mo, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o2, s, e, ls)), s.flat(o, o2, mo, s, e, ls), w => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(o2, 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o2, s, e, ls)), s.flat(o, o2, mo, s, e, ls), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Ck.Ins.run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), u => Ck.Ins.run(o2, 0n, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), s.set(o, o2, mo, s, a, ls, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs), u => Ck.Ins.run(o2, 0n, d, ls, u, fs), +u => ins(o, o2, mo, 0n, d, ls, u, fs)))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), u => Ck.Ins.run(o2, 1n+p, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), s.set(o, o2, mo, s, a, ls, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs), u => Ck.Ins.run(o2, 1n+p, d, ls, u, fs), +u => ins(o, o2, mo, 1n+p, d, ls, u, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(o2, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs)), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Inr{{==}}, b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.then(Ck.Call.run(o2, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs)), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), Ck.Call.run(o2, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs)), call(o, o2, mo, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs), +ws2 => +s0 => ins(o, o2, mo, p, b, ws2, s0, fs)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, _, _, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), s.test(o, o2, mo, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), s.exp(o, o2, mo, s, a, ls), w => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, w => Ck.Ins.run(o2, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, +w => ins(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), s, fs), Inr{{==}})
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), s.test(o, o2, mo, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), s.exp(o, o2, mo, s, a, ls), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), w => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o2, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o2, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o2, p, b, ws, s, fs), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), +w => ins(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o2, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o2, p, b, ws, s, fs), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Ck.Plain.find(o2, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), s.code(o, o2, mo, fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.need(Ck.Ins.run(o2, p, b, ws, s, fs), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.need(Ck.Ins.run(o, p, b, ws, s, fs), Ck.Ins.run(o2, p, b, ws, s, fs), ins(o, o2, mo, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o, p, b, ws, s, fs)), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o2, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o2, p, b, ws, s, fs)), +ws => r.code(Nt.Fun.code(Ck.Plain.find(o, fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Ck.Plain.find(o2, fs, f), List.length(&2, Nt.Wd, ws)), s.code(o, o2, mo, fs, f, List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o, p, b, ws, s, fs), b => Ck.Ins.run(o2, p, b, ws, s, fs), +b => ins(o, o2, mo, p, b, ws, s, fs)))
    case 0n Nt.Ins.goto{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.word(Ck.State.exp(o, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o, p, b, ws, s, fs))), ws => Nt.Res.word(Ck.State.exp(o2, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(o2, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o2, p, b, ws, s, fs))), +ws => r.word(Ck.State.exp(o, s, i, ls), Ck.State.exp(o2, s, i, ls), s.exp(o, o2, mo, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o, p, b, ws, s, fs)), x => Nt.Res.goto(Ck.Plain.named(o2, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o2, p, b, ws, s, fs)), +x => r.goto.at(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), Ck.Plain.named(o2, fs, Nt.Wd.fn(x)), s.named(o, o2, mo, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o, p, b, ws, s, fs), b => Ck.Ins.run(o2, p, b, ws, s, fs), +b => ins(o, o2, mo, p, b, ws, s, fs))))
    case 0n Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => Inr{{==}})
    case 1n+(+p) Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => Inr{{==}})
    case 0n Nt.Ins.trap{}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.trap{}:
      Inr{{==}}

# FACT
def leg(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Sub(Cs.Run(o, n, c, ls, s, fs), Cs.Run(o2, n, c, ls, s, fs)):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Cs.Run(o2, 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), s.test(o, o2, mo, s, t, x, y, ls), z => Cs.Run(o, 0n, h, ls, s, fs), z => Cs.Run(o, 0n, m, ls, s, fs), z => Cs.Run(o2, 0n, h, ls, s, fs), z => Cs.Run(o2, 0n, m, ls, s, fs), leg(o, o2, mo, 0n, h, ls, s, fs), leg(o, o2, mo, 0n, m, ls, s, fs))
    case 1n+(+p) Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), s.test(o, o2, mo, s, t, x, y, ls), z => Cs.Run(o, 1n+p, h, ls, s, fs), z => Cs.Run(o, 1n+p, m, ls, s, fs), z => Cs.Run(o2, 1n+p, h, ls, s, fs), z => Cs.Run(o2, 1n+p, m, ls, s, fs), leg(o, o2, mo, 1n+p, h, ls, s, fs), leg(o, o2, mo, 1n+p, m, ls, s, fs))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Ck.State.cell(o2, s, t, ws), w => u => Cs.Run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), Ck.State.cell(o2, s, t, ws), s.cell(o, o2, mo, s, t, ws), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Cs.Run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Ck.State.cell(o2, s, t, ws), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), Ck.State.cell(o2, s, t, ws), s.cell(o, o2, mo, s, t, ws), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Ck.State.exp(o2, s, a, ls), i), s.adr(o, o2, mo, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Cs.Run(o, 0n, d, ls, u, fs))), b => Nt.Res.word(Ck.State.exp(o2, s, e, ls), w => Nt.Res.state(Ck.State.store(o2, s, b, w), u => Cs.Run(o2, 0n, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Cs.Run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Ck.State.store(o2, s, b, w), u => Cs.Run(o2, 0n, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), Ck.State.store(o2, s, b, w), s.store(o, o2, mo, s, b, w), u => Cs.Run(o, 0n, d, ls, u, fs), u => Cs.Run(o2, 0n, d, ls, u, fs), +u => leg(o, o2, mo, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Ck.State.exp(o2, s, a, ls), i), s.adr(o, o2, mo, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Cs.Run(o, 1n+p, d, ls, u, fs))), b => Nt.Res.word(Ck.State.exp(o2, s, e, ls), w => Nt.Res.state(Ck.State.store(o2, s, b, w), u => Cs.Run(o2, 1n+p, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Cs.Run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Ck.State.store(o2, s, b, w), u => Cs.Run(o2, 1n+p, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), Ck.State.store(o2, s, b, w), s.store(o, o2, mo, s, b, w), u => Cs.Run(o, 1n+p, d, ls, u, fs), u => Cs.Run(o2, 1n+p, d, ls, u, fs), +u => leg(o, o2, mo, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Cs.Run(o, 0n, d, ls, Nt.State.set(s, i, w), fs), w => Cs.Run(o2, 0n, d, ls, Nt.State.set(s, i, w), fs), +w => leg(o, o2, mo, 0n, d, ls, Nt.State.set(s, i, w), fs))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Cs.Run(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs), w => Cs.Run(o2, 1n+p, d, ls, Nt.State.set(s, i, w), fs), +w => leg(o, o2, mo, 1n+p, d, ls, Nt.State.set(s, i, w), fs))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Ck.State.exp(o2, s, a, ls), Ck.State.exp(o2, s, x, ls)), place.un(Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), Ck.State.exp(o, s, x, ls), Ck.State.exp(o2, s, x, ls), s.exp(o, o2, mo, s, a, ls), s.exp(o, o2, mo, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Cs.Run(o, 0n, d, ls, u, fs))), p9 => Nt.Res.byte(Ck.State.exp(o2, s, e, ls), b => Nt.Res.state(Ck.State.put(o2, s, p9, b), u => Cs.Run(o2, 0n, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Cs.Run(o, 0n, d, ls, u, fs)), b => Nt.Res.state(Ck.State.put(o2, s, p9, b), u => Cs.Run(o2, 0n, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), Ck.State.put(o2, s, p9, b), s.put(o, o2, mo, s, p9, b), u => Cs.Run(o, 0n, d, ls, u, fs), u => Cs.Run(o2, 0n, d, ls, u, fs), +u => leg(o, o2, mo, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Ck.State.exp(o2, s, a, ls), Ck.State.exp(o2, s, x, ls)), place.un(Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), Ck.State.exp(o, s, x, ls), Ck.State.exp(o2, s, x, ls), s.exp(o, o2, mo, s, a, ls), s.exp(o, o2, mo, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Cs.Run(o, 1n+p, d, ls, u, fs))), p9 => Nt.Res.byte(Ck.State.exp(o2, s, e, ls), b => Nt.Res.state(Ck.State.put(o2, s, p9, b), u => Cs.Run(o2, 1n+p, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Cs.Run(o, 1n+p, d, ls, u, fs)), b => Nt.Res.state(Ck.State.put(o2, s, p9, b), u => Cs.Run(o2, 1n+p, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), Ck.State.put(o2, s, p9, b), s.put(o, o2, mo, s, p9, b), u => Cs.Run(o, 1n+p, d, ls, u, fs), u => Cs.Run(o2, 1n+p, d, ls, u, fs), +u => leg(o, o2, mo, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Cs.Run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Cs.Run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Cs.Run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Cs.Run(o2, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o2, s, e, ls)), s.flat(o, o2, mo, s, e, ls), w => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Cs.Run(o2, 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o2, s, e, ls)), s.flat(o, o2, mo, s, e, ls), w => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Cs.Run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), u => Cs.Run(o2, 0n, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), s.set(o, o2, mo, s, a, ls, w), u => Cs.Run(o, 0n, d, ls, u, fs), u => Cs.Run(o2, 0n, d, ls, u, fs), +u => leg(o, o2, mo, 0n, d, ls, u, fs)))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Cs.Run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), u => Cs.Run(o2, 1n+p, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), s.set(o, o2, mo, s, a, ls, w), u => Cs.Run(o, 1n+p, d, ls, u, fs), u => Cs.Run(o2, 1n+p, d, ls, u, fs), +u => leg(o, o2, mo, 1n+p, d, ls, u, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(o2, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs)), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Inr{{==}}, b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.then(Ck.Call.run(o2, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs)), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), Ck.Call.run(o2, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs)), call(o, o2, mo, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs), +ws2 => +s0 => ins(o, o2, mo, p, b, ws2, s0, fs)), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, _, _, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), s.test(o, o2, mo, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), s.exp(o, o2, mo, s, a, ls), w => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, w => Cs.Run(o2, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, +w => leg(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), s, fs), Inr{{==}})
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), s.test(o, o2, mo, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), s.exp(o, o2, mo, s, a, ls), w => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), w => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o2, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o2, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o2, p, b, ws, s, fs), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), +w => leg(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o2, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o2, p, b, ws, s, fs), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Ck.Plain.find(o2, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), s.code(o, o2, mo, fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Leg.need(Ck.Ins.run(o2, p, b, ws, s, fs), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => l.need(Ck.Ins.run(o, p, b, ws, s, fs), Ck.Ins.run(o2, p, b, ws, s, fs), ins(o, o2, mo, p, b, ws, s, fs), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Cs.Run(o2, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Leg.jump(p, f, ws, s), ws => Leg.jump(p, f, ws, s), +ws => Inr{{==}})
    case 0n Nt.Ins.goto{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      r.words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), s.exps(o, o2, mo, s, es, ls), ws => Nt.Res.word(Ck.State.exp(o, s, i, ls), x => Leg.goto(p, x, ws, s)), ws => Nt.Res.word(Ck.State.exp(o2, s, i, ls), x => Leg.goto(p, x, ws, s)), +ws => r.word(Ck.State.exp(o, s, i, ls), Ck.State.exp(o2, s, i, ls), s.exp(o, o2, mo, s, i, ls), x => Leg.goto(p, x, ws, s), x => Leg.goto(p, x, ws, s), +x => Inr{{==}}))
    case 0n Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Leg.done(w, s), w => Leg.done(w, s), +w => Inr{{==}})
    case 1n+(+p) Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), s.exp(o, o2, mo, s, e, ls), w => Leg.done(w, s), w => Leg.done(w, s), +w => Inr{{==}})
    case 0n Nt.Ins.trap{}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.trap{}:
      Inr{{==}}
