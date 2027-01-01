import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Ng
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/together.bend as T
import ./lanes_done_like.bend as Dl
import ./lanes_turn_reads.bend as Re
import ./lanes_walk_reads.bend as Wr

# A turn keeps away from the free words
# =====================================
#
# For Done.law. LEMMA bar: a turn that reads its own words of control (Reads.own), reads and writes as each turn may (Touches.may), and does not read a count of pages that is free, reads no free word (Bar of ./lanes_done_like.bend)

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# One number in the spans
# -----------------------
def or.l(a: Bool, +b: Bool, h: Yes(a)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(b), h)

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def no.l(a: Bool, +b: Bool, h: Yes(Bool.not(a || b))) -> No(a):
  match a:
    case True{}:
      K.ff(No(True{}), h)
    case False{}:
      {==}

def no.r(a: Bool, +b: Bool, h: Yes(Bool.not(a || b))) -> Yes(Bool.not(b)):
  match a:
    case True{}:
      K.ff(Yes(Bool.not(b)), h)
    case False{}:
      h

def no.one(a: Bool, h: Yes(Bool.not(a))) -> No(a):
  match a:
    case True{}:
      K.ff(No(True{}), h)
    case False{}:
      {==}

def here(+a: Nat, +k: Nat, +rest: Ck.Spans(), +n: Nat, le: Yes(Nat.is_le(a, n)), lt: Yes(Nat.is_lt(n, Nat.add(k, a)))) -> Yes(Ck.In(Con{Ck.Span{a, k}, rest}, n)):
  or.l(Nat.is_le(a, n) && Nat.is_lt(n, Nat.add(k, a)), Ck.In(rest, n), K.and.i(Nat.is_le(a, n), Nat.is_lt(n, Nat.add(k, a)), le, lt))

def later(+a: Nat, +k: Nat, +rest: Ck.Spans(), +n: Nat, h: Yes(Ck.In(rest, n))) -> Yes(Ck.In(Con{Ck.Span{a, k}, rest}, n)):
  or.r(Nat.is_le(a, n) && Nat.is_lt(n, Nat.add(k, a)), Ck.In(rest, n), h)

def when.skip(b: Bool, +a: Nat, +k: Nat, +rest: Ck.Spans(), +n: Nat, h: Yes(Ck.In(rest, n))) -> Yes(Ck.In(Dl.When(b, a, k, rest), n)):
  match b:
    case True{}:
      later(a, k, rest, n, h)
    case False{}:
      h

def when.at(b: Bool, +a: Nat, +rest: Ck.Spans(), +n: Nat, h: Yes(b), +e: {n == a : Nat}) -> Yes(Ck.In(Dl.When(b, a, 1n, rest), n)):
  match b:
    case True{}:
      %Equal.sym(Nat, n, a, e) : Yes(Ck.In(Con{Ck.Span{a, 1n}, rest}, _))
      here(a, 1n, rest, a, K.le.refl(a), K.lt.next(a))
    case False{}:
      K.ff(Yes(Ck.In(rest, n)), h)

def same.no(n: Nat) -> No(Nat.is_lt(n, n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      same.no(p)

# the next number
def up(+a: Nat, +n: Nat, le: Yes(Nat.is_le(a, n)), ne: No(Nat.is_eq(a, n))) -> Yes(Nat.is_le(1n+a, n)):
  K.lt.le(a, n, K.lt.before(a, n, K.le.lt(a, 1n+n, le), ne))

def Own(+links: Nat) -> Ck.Spans():
  [Ck.Span{0n, 1n}, Ck.Span{16n, 18n}, Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}]

def Most(+links: Nat, +thirty: Bool, +eight: Bool, +n: Nat) -> Data:
  Yes(Ck.In(Dl.When(Bool.not(thirty), 34n, 1n, Dl.When(Bool.not(eight), 38n, 1n, Own(links))), n))

def both(+links: Nat, +thirty: Bool, +eight: Bool, +n: Nat, h: Yes(Ck.In(Own(links), n))) -> Most(links, thirty, eight, n):
  when.skip(Bool.not(thirty), 34n, 1n, Dl.When(Bool.not(eight), 38n, 1n, Own(links)), n, when.skip(Bool.not(eight), 38n, 1n, Own(links), n, h))

# from the word 46 on
def high(+links: Nat, +n: Nat, +le: Yes(Nat.is_le(46n, n)), +lt: Yes(Nat.is_lt(n, links)), +l5: Yes(Nat.is_le(50n, links)), +a: No(Nat.is_eq(46n, n)), +b: No(Nat.is_eq(47n, n)), +c: No(Nat.is_eq(48n, n)), +d: No(Nat.is_eq(49n, n))) -> Yes(Ck.In(Own(links), n)):
  +r4 = {here(50n, Nat.sub(links, 50n), [Ck.Span{Nat.add(links, 96n), 4n}], n, up(49n, n, up(48n, n, up(47n, n, up(46n, n, le, a), b), c), d), (%K.add.comm(50n, Nat.sub(links, 50n)) : Yes(Nat.is_lt(n, _)); (%Equal.sym(Nat, Nat.add(50n, Nat.sub(links, 50n)), links, K.le.sub(50n, links, l5)) : Yes(Nat.is_lt(n, _)); lt))) : Yes(Ck.In([Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n))}
  later(0n, 1n, [Ck.Span{16n, 18n}, Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, later(16n, 18n, [Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n,
    later(35n, 3n, [Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, later(39n, 7n, [Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, r4))))

def frame(+links: Nat, +n: Nat, +le: Yes(Nat.is_le(39n, n)), +lt: Yes(Nat.is_lt(n, 46n))) -> Yes(Ck.In(Own(links), n)):
  later(0n, 1n, [Ck.Span{16n, 18n}, Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, later(16n, 18n, [Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n,
    later(35n, 3n, [Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, here(39n, 7n, [Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, le, lt))))

def three(+links: Nat, +n: Nat, +le: Yes(Nat.is_le(35n, n)), +lt: Yes(Nat.is_lt(n, 38n))) -> Yes(Ck.In(Own(links), n)):
  later(0n, 1n, [Ck.Span{16n, 18n}, Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, later(16n, 18n, [Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n,
    here(35n, 3n, [Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, le, lt)))

def regs(+links: Nat, +n: Nat, +le: Yes(Nat.is_le(16n, n)), +lt: Yes(Nat.is_lt(n, 34n))) -> Yes(Ck.In(Own(links), n)):
  later(0n, 1n, [Ck.Span{16n, 18n}, Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, here(16n, 18n, [Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}], n, le, lt))

# what is known of the word n
def Open(+links: Nat, +thirty: Bool, +eight: Bool, +n: Nat) -> Data:
  Gc.And(Gc.And(Yes(Nat.is_lt(n, links)), Yes(Nat.is_le(50n, links))), Gc.And(Gc.And(Gc.Alt(Yes(Bool.not(thirty)), No(Nat.is_eq(34n, n))), Gc.Alt(Yes(Bool.not(eight)), No(Nat.is_eq(38n, n)))), Gc.And(Gc.And(No(Nat.is_eq(46n, n)), No(Nat.is_eq(47n, n))), Gc.And(No(Nat.is_eq(48n, n)), No(Nat.is_eq(49n, n))))))

def from46(b: Bool, +links: Nat, +thirty: Bool, +eight: Bool, +n: Nat, +le: Yes(Nat.is_le(39n, n)), e: {Nat.is_lt(n, 46n) == b : Bool}, h: Open(links, thirty, eight, n)) -> Most(links, thirty, eight, n):
  match b e h:
    case True{} e _:
      both(links, thirty, eight, n, frame(links, n, le, e))
    case False{} e Tuple{Tuple{l, l5}, Tuple{_, Tuple{Tuple{a, x}, Tuple{c, d}}}}:
      both(links, thirty, eight, n, high(links, n, K.lt.not(n, 46n, e), l, l5, a, x, c, d))

def no.eq(-G: Data, +b: Bool, h: Yes(b), g: No(b)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), g))

def at38(b: Bool, +links: Nat, +thirty: Bool, +eight: Bool, +n: Nat, +le: Yes(Nat.is_le(38n, n)), +e: {Nat.is_eq(38n, n) == b : Bool}, h: Open(links, thirty, eight, n)) -> Most(links, thirty, eight, n):
  match b h:
    case True{} Tuple{_, Tuple{Tuple{_, Inl{y}}, _}}:
      when.skip(Bool.not(thirty), 34n, 1n, Dl.When(Bool.not(eight), 38n, 1n, Own(links)), n, when.at(Bool.not(eight), 38n, Own(links), n, y, Equal.sym(Nat, 38n, n, K.eq.nat(38n, n, e))))
    case True{} Tuple{_, Tuple{Tuple{_, Inr{g}}, _}}:
      no.eq(Most(links, thirty, eight, n), Nat.is_eq(38n, n), e, g)
    case False{} h0:
      from46(Nat.is_lt(n, 46n), links, thirty, eight, n, up(38n, n, le, e), {==}, h0)

def from38(b: Bool, +links: Nat, +thirty: Bool, +eight: Bool, +n: Nat, +le: Yes(Nat.is_le(35n, n)), e: {Nat.is_lt(n, 38n) == b : Bool}, h: Open(links, thirty, eight, n)) -> Most(links, thirty, eight, n):
  match b:
    case True{}:
      both(links, thirty, eight, n, three(links, n, le, e))
    case False{}:
      at38(Nat.is_eq(38n, n), links, thirty, eight, n, K.lt.not(n, 38n, e), {==}, h)

def at34(b: Bool, +links: Nat, +thirty: Bool, +eight: Bool, +n: Nat, +le: Yes(Nat.is_le(34n, n)), +e: {Nat.is_eq(34n, n) == b : Bool}, h: Open(links, thirty, eight, n)) -> Most(links, thirty, eight, n):
  match b h:
    case True{} Tuple{_, Tuple{Tuple{Inl{y}, _}, _}}:
      when.at(Bool.not(thirty), 34n, Dl.When(Bool.not(eight), 38n, 1n, Own(links)), n, y, Equal.sym(Nat, 34n, n, K.eq.nat(34n, n, e)))
    case True{} Tuple{_, Tuple{Tuple{Inr{g}, _}, _}}:
      no.eq(Most(links, thirty, eight, n), Nat.is_eq(34n, n), e, g)
    case False{} h0:
      from38(Nat.is_lt(n, 38n), links, thirty, eight, n, up(34n, n, le, e), {==}, h0)

def from34(b: Bool, +links: Nat, +thirty: Bool, +eight: Bool, +n: Nat, +le: Yes(Nat.is_le(16n, n)), e: {Nat.is_lt(n, 34n) == b : Bool}, h: Open(links, thirty, eight, n)) -> Most(links, thirty, eight, n):
  match b:
    case True{}:
      both(links, thirty, eight, n, regs(links, n, le, e))
    case False{}:
      at34(Nat.is_eq(34n, n), links, thirty, eight, n, K.lt.not(n, 34n, e), {==}, h)

def free.no(f: Dl.Free, b: U32, +i: U32, +e: No(U32.is_eq(b, 0))) -> No(Dl.Is.free(f, b, i)):
  match f b e:
    case Dl.Free{+l, +t, +g, +w} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} e0:
      K.ft(No(Dl.Is.free(Dl.Free{l, t, g, w}, 0, i)), e0)
    case Dl.Free{_, _, _, _} U32{WCon{True{}, _}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{True{}, _}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{True{}, _}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}

def past.no(f: Dl.Free, b: U32, +i: U32, +e: No(U32.is_eq(b, 0))) -> No(Dl.Is.past(f, b, i)):
  match f b e:
    case Dl.Free{+l, +t, +g, +w} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} e0:
      K.ft(No(Dl.Is.past(Dl.Free{l, t, g, w}, 0, i)), e0)
    case Dl.Free{_, _, _, _} U32{WCon{True{}, _}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{True{}, _}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{True{}, _}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}
    case Dl.Free{_, _, _, _} U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      {==}

# One touch of control
# --------------------
def differs(+c: U32, +i: U32, h: No(U32.is_eq(c, i))) -> No(Nat.is_eq(U32.to_nat(c), U32.to_nat(i))):
  %Ng.eq.to(c, i) : No(_)
  h

def count.of(+free: Bool, +c: U32, +i: U32, h: Gc.Alt(No(free), No(U32.is_eq(c, i)))) -> Gc.Alt(Yes(Bool.not(free)), No(Nat.is_eq(U32.to_nat(c), U32.to_nat(i)))):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Bool, free, False{}, e) : Yes(Bool.not(_)); {==})}
    case Inr{e}:
      Inr{differs(c, i, e)}

def fifty(+two: Nat) -> Yes(Nat.is_le(50n, Sl.Slice.links(two))):
  {==}

def among(+i: U32, h: Yes(Ls.Reads(i))) -> Gc.And(Gc.And(No(Nat.is_eq(46n, U32.to_nat(i))), No(Nat.is_eq(47n, U32.to_nat(i)))), Gc.And(No(Nat.is_eq(48n, U32.to_nat(i))), No(Nat.is_eq(49n, U32.to_nat(i))))):
  +h0 = K.and.l(Bool.not(Ls.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(Ls.Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), h)
  +h2 = no.r(U32.is_eq(3, i), Ls.Among([46, 47, 48, 49], i), no.r(U32.is_eq(1, i), Ls.Among([3, 46, 47, 48, 49], i), h0))
  +h3 = no.r(U32.is_eq(46, i), Ls.Among([47, 48, 49], i), h2)
  +h4 = no.r(U32.is_eq(47, i), Ls.Among([48, 49], i), h3)
  +h5 = no.r(U32.is_eq(48, i), Ls.Among([49], i), h4)
  ((differs(46, i, no.l(U32.is_eq(46, i), Ls.Among([47, 48, 49], i), h2)), differs(47, i, no.l(U32.is_eq(47, i), Ls.Among([48, 49], i), h3))), (differs(48, i, no.l(U32.is_eq(48, i), Ls.Among([49], i), h4)), differs(49, i, no.l(U32.is_eq(49, i), False{}, h5))))

def All(+two: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +i: U32) -> Data:
  Yes(Ck.In(Dl.Control.kept(Sl.Slice.links(two), thirty, eight, waits), U32.to_nat(i)))

def Rest(+two: Nat, +thirty: Bool, +eight: Bool) -> Ck.Spans():
  Dl.When(Bool.not(thirty), 34n, 1n, Dl.When(Bool.not(eight), 38n, 1n, Own(Sl.Slice.links(two))))

def half(waits: Bool, +two: Nat, +thirty: Bool, +eight: Bool, +i: U32, +c: U32, +k: Yes(Nat.is_le(4n, U32.to_nat(c)) && Nat.is_lt(U32.to_nat(c), 6n)), w: Yes(waits), e: Yes(U32.is_eq(i, c))) -> All(two, thirty, eight, waits, i):
  match waits:
    case True{}:
      %Equal.sym(U32, i, c, U3.u32.eq(i, c, e)) : All(two, thirty, eight, True{}, _)
      or.l(Nat.is_le(4n, U32.to_nat(c)) && Nat.is_lt(U32.to_nat(c), 6n), Ck.In(Rest(two, thirty, eight), U32.to_nat(c)), k)
    case False{}:
      K.ff(All(two, thirty, eight, False{}, i), w)

def halves(a: Bool, +waits: Bool, +two: Nat, +thirty: Bool, +eight: Bool, +i: U32, +w: Yes(waits), +ea: {U32.is_eq(i, 4) == a : Bool}, h: Yes(Bool.or(a, U32.is_eq(i, 5)))) -> All(two, thirty, eight, waits, i):
  match a:
    case True{}:
      half(waits, two, thirty, eight, i, 4, {==}, w, ea)
    case False{}:
      half(waits, two, thirty, eight, i, 5, {==}, w, h)

def read.if(a: Bool, +two: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +i: U32, +ea: {Bool.and(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))) == a : Bool}, +h: Yes(Bool.or(a, Bool.and(waits, Bool.or(U32.is_eq(i, 4), U32.is_eq(i, 5))))),
  r: Yes(Ls.Reads(i)), t: Gc.Alt(No(thirty), No(U32.is_eq(34, i))), e: Gc.Alt(No(eight), No(U32.is_eq(38, i)))) -> All(two, thirty, eight, waits, i):
  match a:
    case True{}:
      +n = U32.to_nat(i)
      when.skip(waits, 4n, 2n, Rest(two, thirty, eight), n, from34(Nat.is_lt(n, 34n), Sl.Slice.links(two), thirty, eight, n, K.and.l(Nat.is_le(16n, n), Nat.is_le(1n+n, Sl.Slice.links(two)), ea), {==},
        ((K.le.lt(n, Sl.Slice.links(two), K.and.r(Nat.is_le(16n, n), Nat.is_le(1n+n, Sl.Slice.links(two)), ea)), fifty(two)), ((count.of(thirty, 34, i, t), count.of(eight, 38, i, e)), among(i, r)))))
    case False{}:
      halves(U32.is_eq(i, 4), waits, two, thirty, eight, i, K.and.l(waits, Bool.or(U32.is_eq(i, 4), U32.is_eq(i, 5)), h), {==}, K.and.r(waits, Bool.or(U32.is_eq(i, 4), U32.is_eq(i, 5)), h))

def Fr(+two: Nat, +thirty: Bool, +eight: Bool, +waits: Bool) -> Dl.Free:
  Dl.Free{Sl.Slice.links(two), thirty, eight, waits}

def not.of(a: Bool, h: No(a)) -> Yes(Bool.not(a)):
  %Equal.sym(Bool, a, False{}, h) : Yes(Bool.not(_))
  {==}

def kept.not(a: Bool, h: Yes(a)) -> Yes(Bool.not(Bool.not(a))):
  %Equal.sym(Bool, a, True{}, h) : Yes(Bool.not(Bool.not(_)))
  {==}

# a word that the turn reads
def read.at(a: Bool, +two: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +b: U32, +i: U32, +ea: {U32.is_eq(b, 0) == a : Bool}, +m: Yes(Bool.not(a) || Ls.Reads.in(Gr.U(two), i)), +o: Yes(Bool.or(Bool.not(a), Wr.Read.own(two, waits, i))), t: Gc.Alt(No(thirty), No(a && U32.is_eq(34, i))), e: Gc.Alt(No(eight), No(a && U32.is_eq(38, i)))) -> Yes(Bool.not(Dl.Is.free(Fr(two, thirty, eight, waits), b, i))):
  match a:
    case True{}:
      %Equal.sym(U32, b, 0, U3.u32.eq(b, 0, ea)) : Yes(Bool.not(Dl.Is.free(Fr(two, thirty, eight, waits), _, i)))
      kept.not(Ck.In(Dl.Control.kept(Sl.Slice.links(two), thirty, eight, waits), U32.to_nat(i)),
        read.if(Bool.and(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))), two, thirty, eight, waits, i, {==}, o, K.and.l(Ls.Reads(i), Ls.Under(Gr.U(two), i), m), t, e))
    case False{}:
      not.of(Dl.Is.free(Fr(two, thirty, eight, waits), b, i), free.no(Fr(two, thirty, eight, waits), b, i, ea))

def past.if(b: Bool, +links: Nat, +n: Nat, +e: {Nat.is_le(links, n) == b : Bool}, +h: Yes(Nat.is_le(1n+n, links))) -> Yes(Bool.not(b)):
  match b:
    case True{}:
      K.ft(Yes(False{}), Equal.trans(Bool, True{}, Nat.is_lt(n, n), False{}, Equal.sym(Bool, Nat.is_lt(n, n), True{}, K.lt.le.lt(n, links, n, K.le.lt(n, links, h), e)), same.no(n)))
    case False{}:
      {==}

def not.past(+links: Nat, +n: Nat, h: Yes(Nat.is_le(1n+n, links))) -> Yes(Bool.not(Nat.is_le(links, n))):
  past.if(Nat.is_le(links, n), links, n, {==}, h)

def write.at(a: Bool, +two: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +b: U32, +i: U32, +f: Re.Fits(two), +ea: {U32.is_eq(b, 0) == a : Bool}, m: Yes(Bool.not(a) || Fi.Writes(Gr.U(two), i))) -> Yes(Bool.not(Dl.Is.past(Fr(two, thirty, eight, waits), b, i))):
  match a:
    case True{}:
      %Equal.sym(U32, b, 0, U3.u32.eq(b, 0, ea)) : Yes(Bool.not(Dl.Is.past(Fr(two, thirty, eight, waits), _, i)))
      not.past(Sl.Slice.links(two), U32.to_nat(i), Re.under(two, i, f, K.and.r(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5], i)), Ls.Under(Gr.U(two), i), m)))
    case False{}:
      not.of(Dl.Is.past(Fr(two, thirty, eight, waits), b, i), past.no(Fr(two, thirty, eight, waits), b, i, ea))

def alt.l(+free: Bool, +a: Bool, +b: Bool, h: Gc.Alt(No(free), No(a || b))) -> Gc.Alt(No(free), No(a)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{no.l(a, b, not.of(a || b, e))}

def alt.r(+free: Bool, +a: Bool, +b: Bool, h: Gc.Alt(No(free), No(a || b))) -> Gc.Alt(No(free), No(b)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{no.one(b, no.r(a, b, not.of(a || b, e)))}

# LEMMA
def bar(ts: T.Touches(), +two: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +f: Re.Fits(two), +m: Yes(Fi.Touches.may(Gr.U(two), ts)), +o: Yes(Wr.Reads.own(ts, two, waits)), +t: Gc.Alt(No(thirty), No(Ls.Touches.pages(ts))), +e: Gc.Alt(No(eight), No(Ls.Touches.arrays(ts)))) -> Yes(Dl.Bar(Fr(two, thirty, eight, waits), ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{T.Touch{False{}, +b, +i}, +rest}:
      +x = {T.Touch{False{}, b, i} : T.Touch}
      K.and.i(Bool.not(Dl.Is.free(Fr(two, thirty, eight, waits), b, i)), Dl.Bar(Fr(two, thirty, eight, waits), rest),
        read.at(U32.is_eq(b, 0), two, thirty, eight, waits, b, i, {==}, K.and.l(Fi.Touch.may(Gr.U(two), x), Fi.Touches.may(Gr.U(two), rest), m), K.and.l(Wr.Touch.reads(x, two, waits), Wr.Reads.own(rest, two, waits), o), alt.l(thirty, Ls.Touch.pages(x), Ls.Touches.pages(rest), t), alt.l(eight, Ls.Touch.arrays(x), Ls.Touches.arrays(rest), e)),
        bar(rest, two, thirty, eight, waits, f, K.and.r(Fi.Touch.may(Gr.U(two), x), Fi.Touches.may(Gr.U(two), rest), m), K.and.r(Wr.Touch.reads(x, two, waits), Wr.Reads.own(rest, two, waits), o), alt.r(thirty, Ls.Touch.pages(x), Ls.Touches.pages(rest), t), alt.r(eight, Ls.Touch.arrays(x), Ls.Touches.arrays(rest), e)))
    case Con{T.Touch{True{}, +b, +i}, +rest}:
      +x = {T.Touch{True{}, b, i} : T.Touch}
      K.and.i(Bool.not(Dl.Is.past(Fr(two, thirty, eight, waits), b, i)), Dl.Bar(Fr(two, thirty, eight, waits), rest),
        write.at(U32.is_eq(b, 0), two, thirty, eight, waits, b, i, f, {==}, K.and.l(Fi.Touch.may(Gr.U(two), x), Fi.Touches.may(Gr.U(two), rest), m)),
        bar(rest, two, thirty, eight, waits, f, K.and.r(Fi.Touch.may(Gr.U(two), x), Fi.Touches.may(Gr.U(two), rest), m), K.and.r(Wr.Touch.reads(x, two, waits), Wr.Reads.own(rest, two, waits), o), t, e))
