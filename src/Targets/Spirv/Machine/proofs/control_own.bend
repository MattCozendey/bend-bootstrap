import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as N
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/numop.bend as Np
import ./together.bend as T
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./control_text.bend as Ct

# The fixed places of a lane are its own
# ======================================
#
# ./control_text.bend finds in the text that each fixed place is an own register or an own link. Here such a place is in the zones of the lane, for each size of the program, each bank
# and each number of lanes.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Has(ps: C.Parts(), +j: Nat, +who: Nat) -> Data:
  {C.Who(ps, j) == Some{who} : Maybe<&2, Nat>}

# The links of each lane
# ----------------------

def Named(who: Nat, k: Nat) -> Nat:
  match who:
    case 0n:
      0n
    case 1n+_:
      k

# the same runs, for the owner k
def Mark(ps: C.Parts(), +k: Nat) -> C.Parts():
  match ps:
    case Nil{}:
      Nil{}
    case Con{C.Part{n, who}, rest}:
      Con{C.Part{n, Named(who, k)}, Mark(rest, k)}

def marked.of(x: Bool, +p: Nat, +who: Nat, +k: Nat, +a: Maybe<&2, Nat>, +c: Maybe<&2, Nat>, h: {Bool.pick(Maybe<&2, Nat>, x, Some{p}, a) == Some{1n+who} : Maybe<&2, Nat>}, go: @g: {a == Some{1n+who} : Maybe<&2, Nat>} -> {c == Some{k} : Maybe<&2, Nat>}) ->
  {Bool.pick(Maybe<&2, Nat>, x, Some{Named(p, k)}, c) == Some{k} : Maybe<&2, Nat>}:
  match x:
    case True{}:
      %Equal.sym(Nat, p, 1n+who, K.some.inj(Nat, p, 1n+who, h)) : {Some{Named(_, k)} == Some{k} : Maybe<&2, Nat>}
      {==}
    case False{}:
      go(h)

def marked(ps: C.Parts(), +j: Nat, +who: Nat, +k: Nat, +h: Has(ps, j, 1n+who)) -> Has(Mark(ps, k), j, k):
  match ps:
    case Nil{}:
      K.none.some(Nat, Has(Nil{}, j, k), 1n+who, h)
    case Con{C.Part{+n, +p}, +rest}:
      marked.of(Nat.is_lt(j, n), p, who, k, C.Who(rest, Nat.sub(j, n)), C.Who(Mark(rest, k), Nat.sub(j, n)), h, g => marked(rest, Nat.sub(j, n), who, k, g))

# the runs of ps are those of qs, and what somebody has in ps, that one has in qs
def Fewer(ps: C.Parts(), qs: C.Parts()) -> Data:
  match ps qs:
    case Nil{} Nil{}:
      Unit
    case Con{C.Part{n, +p}, rest} Con{C.Part{m, q}, more}:
      K.P2({n == m : Nat}, K.P2(Either<&2, &2, {p == 0n : Nat}, {p == q : Nat}>, Fewer(rest, more)))
    case _ _:
      Empty

def fewer.of(x: Bool, +p: Nat, +q: Nat, +who: Nat, +a: Maybe<&2, Nat>, +c: Maybe<&2, Nat>, o: Either<&2, &2, {p == 0n : Nat}, {p == q : Nat}>, +h: {Bool.pick(Maybe<&2, Nat>, x, Some{p}, a) == Some{1n+who} : Maybe<&2, Nat>},
  go: @g: {a == Some{1n+who} : Maybe<&2, Nat>} -> {c == Some{1n+who} : Maybe<&2, Nat>}) -> {Bool.pick(Maybe<&2, Nat>, x, Some{q}, c) == Some{1n+who} : Maybe<&2, Nat>}:
  match x o:
    case True{} Inl{e}:
      K.lt.zero({Some{q} == Some{1n+who} : Maybe<&2, Nat>}, 0n, (%Equal.trans(Nat, 1n+who, p, 0n, Equal.sym(Nat, p, 1n+who, K.some.inj(Nat, p, 1n+who, h)), e) : {Nat.is_lt(0n, _) == True{} : Bool}; {==}))
    case True{} Inr{e}:
      %e : {Some{_} == Some{1n+who} : Maybe<&2, Nat>}
      h
    case False{} _:
      go(h)

def fewer(ps: C.Parts(), qs: C.Parts(), +j: Nat, +who: Nat, f: Fewer(ps, qs), +h: Has(ps, j, 1n+who)) -> Has(qs, j, 1n+who):
  match ps qs f:
    case Nil{} Nil{} _:
      h
    case Nil{} Con{+x, +more} z:
      Empty.absurd(Has(Con{x, more}, j, 1n+who), z)
    case Con{+x, +rest} Nil{} z:
      Empty.absurd(Has(Nil{}, j, 1n+who), z)
    case Con{C.Part{+n, +p}, +rest} Con{C.Part{+m, +q}, +more} Tuple{e, Tuple{o, +f2}}:
      %e : {Bool.pick(Maybe<&2, Nat>, Nat.is_lt(j, _), Some{q}, C.Who(more, Nat.sub(j, _))) == Some{1n+who} : Maybe<&2, Nat>}
      fewer.of(Nat.is_lt(j, n), p, q, who, C.Who(rest, Nat.sub(j, n)), C.Who(more, Nat.sub(j, n)), o, h, g => fewer(rest, more, Nat.sub(j, n), who, f2, g))

# with fewer lanes, nobody reads more of the parities
def lanes(b: Bool, +w: U32) -> Fewer(C.Links(0n, b, 64), C.Links(0n, b, w)):
  match b:
    case False{}:
      ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}},
        ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}},
        ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, Unit{}))))))))))))))))))))))))))))))))))))))))))
    case True{}:
      ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}},
        ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}},
        ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, Unit{}))))))))))))))))))))))))))))))))))))))))))

def owned(m: Maybe<&2, Nat>, +who: Nat, h: Yes(Ct.Word.own(m, who))) -> {m == Some{who} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      K.ff({None{} == Some{who} : Maybe<&2, Nat>}, h)
    case Some{+p}:
      %K.eq.nat(p, who, h) : {Some{p} == Some{_} : Maybe<&2, Nat>}
      {==}

def others(b: Bool, +p: Nat, +w: U32, +j: Nat, +h: Has(C.Links(1n, b, 64), j, 2n)) -> Has(C.Links(1n+p, b, w), j, 2n+p):
  match b:
    case False{}:
      marked(C.Links(1n, False{}, 64), j, 1n, 2n+p, h)
    case True{}:
      marked(C.Links(1n, True{}, 64), j, 1n, 2n+p, h)

def Four(+j: Nat) -> Bool:
  Ct.Word.own(C.Who(C.Links(0n, False{}, 64), j), 1n) && (Ct.Word.own(C.Who(C.Links(0n, True{}, 64), j), 1n) && (Ct.Word.own(C.Who(C.Links(1n, False{}, 64), j), 2n) && Ct.Word.own(C.Who(C.Links(1n, True{}, 64), j), 2n)))

def A(+j: Nat) -> Bool:
  Ct.Word.own(C.Who(C.Links(0n, False{}, 64), j), 1n)

def B(+j: Nat) -> Bool:
  Ct.Word.own(C.Who(C.Links(0n, True{}, 64), j), 1n)

def E(+j: Nat) -> Bool:
  Ct.Word.own(C.Who(C.Links(1n, False{}, 64), j), 2n)

def F(+j: Nat) -> Bool:
  Ct.Word.own(C.Who(C.Links(1n, True{}, 64), j), 2n)

# AN OWN LINK is of its lane, for each lane, each bank, and each number of lanes
def link(l: Nat, b: Bool, +w: U32, +j: Nat, +h: Yes(Four(j))) -> Has(C.Links(l, b, w), j, 1n+l):
  match l b:
    case 0n False{}:
      fewer(C.Links(0n, False{}, 64), C.Links(0n, False{}, w), j, 0n, lanes(False{}, w), owned(C.Who(C.Links(0n, False{}, 64), j), 1n, K.and.l(A(j), B(j) && (E(j) && F(j)), h)))
    case 0n True{}:
      fewer(C.Links(0n, True{}, 64), C.Links(0n, True{}, w), j, 0n, lanes(True{}, w), owned(C.Who(C.Links(0n, True{}, 64), j), 1n, K.and.l(B(j), E(j) && F(j), K.and.r(A(j), B(j) && (E(j) && F(j)), h))))
    case 1n++p False{}:
      others(False{}, p, w, j, owned(C.Who(C.Links(1n, False{}, 64), j), 2n, K.and.l(E(j), F(j), K.and.r(B(j), E(j) && F(j), K.and.r(A(j), B(j) && (E(j) && F(j)), h)))))
    case 1n++p True{}:
      others(True{}, p, w, j, owned(C.Who(C.Links(1n, True{}, 64), j), 2n, K.and.r(E(j), F(j), K.and.r(B(j), E(j) && F(j), K.and.r(A(j), B(j) && (E(j) && F(j)), h)))))

# The registers
# -------------

def reg.first(j: Nat, +two: Nat, h: Yes(Nat.is_lt(j, 128n)), g: Yes(Bool.not(C.Common(j)))) -> Has(C.Regs(0n, two), j, 1n):
  match j:
    case 0n:
      {==}
    case 1n:
      K.ff(Has(C.Regs(0n, two), 1n, 1n), g)
    case 2n:
      K.ff(Has(C.Regs(0n, two), 2n, 1n), g)
    case 3n++r:
      %Equal.sym(Nat, Nat.sub(r, 0n), r, K.sub.zero(r)) : {Bool.pick(Maybe<&2, Nat>, Nat.is_lt(r, 0n), Some{0n}, C.Who([C.Part{Nat.add(125n, Nat.mul(32n, two)), 1n}], _)) == Some{1n} : Maybe<&2, Nat>}
      %Equal.sym(Bool, Nat.is_lt(r, 0n), False{}, K.lt.none(r)) : {Bool.pick(Maybe<&2, Nat>, _, Some{0n}, C.Who([C.Part{Nat.add(125n, Nat.mul(32n, two)), 1n}], r)) == Some{1n} : Maybe<&2, Nat>}
      %Equal.sym(Bool, Nat.is_lt(r, Nat.add(125n, Nat.mul(32n, two))), True{}, K.lt.add(r, 125n, Nat.mul(32n, two), h)) : {Bool.pick(Maybe<&2, Nat>, _, Some{1n}, None{}) == Some{1n} : Maybe<&2, Nat>}
      {==}

# AN OWN REGISTER is of its lane
def reg(l: Nat, +j: Nat, +two: Nat, +h: Yes(Nat.is_lt(j, 128n)), g: Yes(Bool.not(C.Common(j)))) -> Has(C.Regs(l, two), j, 1n+l):
  match l:
    case 0n:
      reg.first(j, two, h, g)
    case 1n++p:
      %Equal.sym(Bool, Nat.is_lt(j, Nat.add(128n, Nat.mul(32n, two))), True{}, K.lt.add(j, 128n, Nat.mul(32n, two), h)) : {Bool.pick(Maybe<&2, Nat>, _, Some{2n+p}, None{}) == Some{2n+p} : Maybe<&2, Nat>}
      {==}

# The slices, end to end
# ----------------------

def Rel(+two: Nat) -> Nat:
  Nat.add(128n, Nat.mul(32n, two))

def regs.len(l: Nat, +two: Nat) -> {C.Len(C.Regs(l, two)) == Rel(two) : Nat}:
  match l:
    case 0n:
      %Equal.sym(Nat, Nat.add(Nat.add(125n, Nat.mul(32n, two)), 0n), Nat.add(125n, Nat.mul(32n, two)), K.add.zero(Nat.add(125n, Nat.mul(32n, two)))) : {3n+_ == Rel(two) : Nat}
      {==}
    case 1n+p:
      K.add.zero(Rel(two))

def links.len(l: Nat, b: Bool, +w: U32) -> {C.Len(C.Links(l, b, w)) == 128n : Nat}:
  match l b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ False{}:
      {==}
    case 1n+_ True{}:
      {==}

def and.len(xs: C.Parts(), +ys: C.Parts()) -> {C.Len(C.And(xs, ys)) == Nat.add(C.Len(xs), C.Len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{C.Part{+n, _}, +rest}:
      %Equal.sym(Nat, C.Len(C.And(rest, ys)), Nat.add(C.Len(rest), C.Len(ys)), and.len(rest, ys)) : {Nat.add(n, _) == Nat.add(Nat.add(n, C.Len(rest)), C.Len(ys)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(n, C.Len(rest)), C.Len(ys)), Nat.add(n, Nat.add(C.Len(rest), C.Len(ys))), K.add.assoc(n, C.Len(rest), C.Len(ys)))

def slice.len(+l: Nat, +two: Nat, +b: Bool, +w: U32) -> {C.Len(C.Slice(l, two, b, w)) == C.Size(two) : Nat}:
  %Equal.sym(Nat, C.Len(C.Slice(l, two, b, w)), Nat.add(C.Len(C.Regs(l, two)), C.Len(C.Links(l, b, w))), and.len(C.Regs(l, two), C.Links(l, b, w))) : {_ == C.Size(two) : Nat}
  %Equal.sym(Nat, C.Len(C.Regs(l, two)), Rel(two), regs.len(l, two)) : {Nat.add(_, C.Len(C.Links(l, b, w))) == C.Size(two) : Nat}
  %Equal.sym(Nat, C.Len(C.Links(l, b, w)), 128n, links.len(l, b, w)) : {Nat.add(Rel(two), _) == C.Size(two) : Nat}
  K.add.comm(Rel(two), 128n)

# the word j of the slice m, counted from the slice l on
def slices(m: Nat, k: Nat, +l: Nat, +two: Nat, +b: Bool, +w: U32, +j: Nat, +who: Nat, +o: Yes(Nat.is_lt(m, k)), +h: Has(C.Slice(Nat.add(m, l), two, b, w), j, who)) -> Has(C.Slices(k, l, two, b, w), Nat.add(Nat.mul(m, C.Size(two)), j), who):
  match m k:
    case 0n 0n:
      K.ff(Has(Nil{}, j, who), o)
    case 0n 1n++q:
      C.within(C.Slice(l, two, b, w), C.Slices(q, 1n+l, two, b, w), j, who, h)
    case 1n++p 0n:
      K.ff(Has(Nil{}, Nat.add(Nat.mul(1n+p, C.Size(two)), j), who), o)
    case 1n++p 1n++q:
      +more = C.Slices(q, 1n+l, two, b, w)
      +at = Nat.add(Nat.mul(p, C.Size(two)), j)
      %Equal.sym(Nat, Nat.add(Nat.add(C.Size(two), Nat.mul(p, C.Size(two))), j), Nat.add(C.Size(two), at), K.add.assoc(C.Size(two), Nat.mul(p, C.Size(two)), j)) : Has(C.And(C.Slice(l, two, b, w), more), _, who)
      %slice.len(l, two, b, w) : Has(C.And(C.Slice(l, two, b, w), more), Nat.add(_, at), who)
      %Equal.sym(Maybe<&2, Nat>, C.Who(C.And(C.Slice(l, two, b, w), more), Nat.add(C.Len(C.Slice(l, two, b, w)), at)), C.Who(more, at), C.behind(C.Slice(l, two, b, w), more, at)) : {_ == Some{who} : Maybe<&2, Nat>}
      slices(p, q, 1n+l, two, b, w, j, who, o, (%Equal.sym(Nat, Nat.add(p, 1n+l), 1n+Nat.add(p, l), K.add.succ(p, l)) : Has(C.Slice(_, two, b, w), j, who); h))

# a word of the slice l, in control
def there(+l: Nat, +two: Nat, +b: Bool, +w: U32, +j: Nat, +who: Nat, +o: Yes(Nat.is_lt(l, 64n)), +h: Has(C.Slice(l, two, b, w), j, who)) -> Has(C.Control(two, b, w), Nat.add(Nat.mul(l, C.Size(two)), j), who):
  C.within(C.Slices(64n, 0n, two, b, w), C.Counts(64n, 0n), Nat.add(Nat.mul(l, C.Size(two)), j), who,
    slices(l, 64n, 0n, two, b, w, j, who, o, (%Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : Has(C.Slice(_, two, b, w), j, who); h)))

def link.there(+l: Nat, +two: Nat, +b: Bool, +w: U32, +j: Nat, +who: Nat, +h: Has(C.Links(l, b, w), j, who)) -> Has(C.Slice(l, two, b, w), Nat.add(Rel(two), j), who):
  %regs.len(l, two) : Has(C.Slice(l, two, b, w), Nat.add(_, j), who)
  %Equal.sym(Maybe<&2, Nat>, C.Who(C.Slice(l, two, b, w), Nat.add(C.Len(C.Regs(l, two)), j)), C.Who(C.Links(l, b, w), j), C.behind(C.Regs(l, two), C.Links(l, b, w), j)) : {_ == Some{who} : Maybe<&2, Nat>}
  h

# THE FIXED PLACES
# ----------------

def may(m: Maybe<&2, Nat>, +l: Nat, +w: Bool, h: {m == Some{1n+l} : Maybe<&2, Nat>}) -> Yes(C.Maybe.may(m, l, w)):
  %Equal.sym(Maybe<&2, Nat>, m, Some{1n+l}, h) : Yes(C.Maybe.may(_, l, w))
  Bo.or.l(Nat.is_eq(1n+l, 1n+l), Nat.is_eq(1n+l, 0n) && Bool.not(w), K.eq.refl(l))

# LAW: an own link of the lane l, read or written, is in the zones of the lane. i: its word in the whole buffer
def links(+l: Nat, +two: Nat, +b: Bool, +w: U32, +j: Nat, +v: Bool, +i: U32, +e: {U32.to_nat(i) == Nat.add(Nat.mul(l, C.Size(two)), Nat.add(Rel(two), j)) : Nat}, +o: Yes(Nat.is_lt(l, 64n)), +h: Yes(Four(j))) ->
  Yes(Zo.Zones.have(D.Zones(l, C.Row(C.Control(two, b, w), 0, 0n)), T.Touch{v, 0, i})):
  C.word(C.Control(two, b, w), 0, 0n, Nat.add(Nat.mul(l, C.Size(two)), Nat.add(Rel(two), j)), l, v, i, e,
    may(C.Who(C.Control(two, b, w), Nat.add(Nat.mul(l, C.Size(two)), Nat.add(Rel(two), j))), l, v, there(l, two, b, w, Nat.add(Rel(two), j), 1n+l, o, link.there(l, two, b, w, j, 1n+l, link(l, b, w, j, h)))))

# LAW: so is an own register
def regs(+l: Nat, +two: Nat, +b: Bool, +w: U32, +j: Nat, +v: Bool, +i: U32, +e: {U32.to_nat(i) == Nat.add(Nat.mul(l, C.Size(two)), j) : Nat}, +o: Yes(Nat.is_lt(l, 64n)), +h: Yes(Nat.is_lt(j, 128n)), +g: Yes(Bool.not(C.Common(j)))) ->
  Yes(Zo.Zones.have(D.Zones(l, C.Row(C.Control(two, b, w), 0, 0n)), T.Touch{v, 0, i})):
  C.word(C.Control(two, b, w), 0, 0n, Nat.add(Nat.mul(l, C.Size(two)), j), l, v, i, e,
    may(C.Who(C.Control(two, b, w), Nat.add(Nat.mul(l, C.Size(two)), j)), l, v, there(l, two, b, w, j, 1n+l, o, C.within(C.Regs(l, two), C.Links(l, b, w), j, 1n+l, reg(l, j, two, h, g)))))

# LAW: what the others read of the slice m in this dispatch: each word that the row gives to nobody. j: its place among the links
def said(+m: Nat, +l: Nat, +two: Nat, +b: Bool, +w: U32, +j: Nat, +i: U32, +e: {U32.to_nat(i) == Nat.add(Nat.mul(m, C.Size(two)), Nat.add(Rel(two), j)) : Nat}, +o: Yes(Nat.is_lt(m, 64n)), +h: Has(C.Links(m, b, w), j, 0n)) ->
  Yes(Zo.Zones.have(D.Zones(l, C.Row(C.Control(two, b, w), 0, 0n)), T.Touch{False{}, 0, i})):
  C.word(C.Control(two, b, w), 0, 0n, Nat.add(Nat.mul(m, C.Size(two)), Nat.add(Rel(two), j)), l, False{}, i, e,
    (%Equal.sym(Maybe<&2, Nat>, C.Who(C.Control(two, b, w), Nat.add(Nat.mul(m, C.Size(two)), Nat.add(Rel(two), j))), Some{0n}, there(m, two, b, w, Nat.add(Rel(two), j), 0n, o, link.there(m, two, b, w, j, 0n, h))) : Yes(C.Maybe.may(_, l, False{})); {==}))
