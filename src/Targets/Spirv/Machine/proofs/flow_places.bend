import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./touched.bend as To
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./control_text.bend as Ct
import ./control_own.bend as Co
import ./control_sites.bend as Cs
import ./flow_facts.bend as Fa

# The places of control that follow from the facts of a code
# ==========================================================
#
# An index has a known place when it is the start of the slice with a known word behind it, or the start of the links too, or a known word of the links of the first lane (First of
# ../group.bend). The lane may then touch it when it is its own, or only reads it and nobody writes it in this dispatch.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the first lane, or another one: the links of all others have the same parts
def Like(l: Nat) -> Nat:
  match l:
    case 0n:
      0n
    case 1n+_:
      1n

# the link c is of the lane l alone
def Owned(l: Nat, +b: Bool, +c: Nat) -> Bool:
  +k = Like(l)
  Ct.Word.own(C.Who(C.Links(k, b, 64), c), 1n+k)

# nobody writes the link c of a lane like l. With one lane the first one has all parities
def Unowned(+k: Nat, +b: Bool, +c: Nat) -> Bool:
  Ct.Word.own(C.Who(C.Links(k, b, 1), c), 0n)

# A part that nobody writes
# -------------------------

def Wider(ps: C.Parts(), qs: C.Parts()) -> Data:
  match ps qs:
    case Nil{} Nil{}:
      Unit
    case Con{C.Part{n, +p}, rest} Con{C.Part{m, q}, more}:
      K.P2({n == m : Nat}, K.P2(Either<&2, &2, {p == 1n : Nat}, {p == q : Nat}>, Wider(rest, more)))
    case _ _:
      Empty

def wider.of(x: Bool, +p: Nat, +q: Nat, +a: Maybe<&2, Nat>, +c: Maybe<&2, Nat>, o: Either<&2, &2, {p == 1n : Nat}, {p == q : Nat}>, +h: {Bool.pick(Maybe<&2, Nat>, x, Some{p}, a) == Some{0n} : Maybe<&2, Nat>},
  go: @g: {a == Some{0n} : Maybe<&2, Nat>} -> {c == Some{0n} : Maybe<&2, Nat>}) -> {Bool.pick(Maybe<&2, Nat>, x, Some{q}, c) == Some{0n} : Maybe<&2, Nat>}:
  match x o:
    case True{} Inl{e}:
      K.ff({Some{q} == Some{0n} : Maybe<&2, Nat>}, (%Equal.trans(Nat, 1n, p, 0n, Equal.sym(Nat, p, 1n, e), K.some.inj(Nat, p, 0n, h)) : {False{} == Nat.is_eq(_, 0n) : Bool}; {==}))
    case True{} Inr{e}:
      %e : {Some{_} == Some{0n} : Maybe<&2, Nat>}
      h
    case False{} _:
      go(h)

def wider(ps: C.Parts(), qs: C.Parts(), +j: Nat, f: Wider(ps, qs), +h: Co.Has(ps, j, 0n)) -> Co.Has(qs, j, 0n):
  match ps qs f:
    case Nil{} Nil{} _:
      h
    case Nil{} Con{+x, +more} z:
      Empty.absurd(Co.Has(Con{x, more}, j, 0n), z)
    case Con{+x, +rest} Nil{} z:
      Empty.absurd(Co.Has(Nil{}, j, 0n), z)
    case Con{C.Part{+n, +p}, +rest} Con{C.Part{+m, +q}, +more} Tuple{e, Tuple{o, +f2}}:
      %e : {Bool.pick(Maybe<&2, Nat>, Nat.is_lt(j, _), Some{q}, C.Who(more, Nat.sub(j, _))) == Some{0n} : Maybe<&2, Nat>}
      wider.of(Nat.is_lt(j, n), p, q, C.Who(rest, Nat.sub(j, n)), C.Who(more, Nat.sub(j, n)), o, h, g => wider(rest, more, Nat.sub(j, n), f2, g))

# with more lanes, no other word has an owner
def lanes(b: Bool, +w: U32) -> Wider(C.Links(0n, b, 1), C.Links(0n, b, w)):
  match b:
    case False{}:
      ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, Unit{}))))))))))))))))))))))))))))))))))))))))))
    case True{}:
      ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inl{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, ({==}, (Inr{{==}}, Unit{}))))))))))))))))))))))))))))))))))))))))))

def freed.of(x: Bool, +p: Nat, +k: Nat, +a: Maybe<&2, Nat>, +c: Maybe<&2, Nat>, h: {Bool.pick(Maybe<&2, Nat>, x, Some{p}, a) == Some{0n} : Maybe<&2, Nat>}, go: @g: {a == Some{0n} : Maybe<&2, Nat>} -> {c == Some{0n} : Maybe<&2, Nat>}) ->
  {Bool.pick(Maybe<&2, Nat>, x, Some{Co.Named(p, k)}, c) == Some{0n} : Maybe<&2, Nat>}:
  match x:
    case True{}:
      %Equal.sym(Nat, p, 0n, K.some.inj(Nat, p, 0n, h)) : {Some{Co.Named(_, k)} == Some{0n} : Maybe<&2, Nat>}
      {==}
    case False{}:
      go(h)

def freed(ps: C.Parts(), +j: Nat, +k: Nat, +h: Co.Has(ps, j, 0n)) -> Co.Has(Co.Mark(ps, k), j, 0n):
  match ps:
    case Nil{}:
      h
    case Con{C.Part{+n, +p}, +rest}:
      freed.of(Nat.is_lt(j, n), p, k, C.Who(rest, Nat.sub(j, n)), C.Who(Co.Mark(rest, k), Nat.sub(j, n)), h, g => freed(rest, Nat.sub(j, n), k, g))

# NOBODY WRITES A FREE LINK
def unowned(l: Nat, b: Bool, +w: U32, +j: Nat, +h: Yes(Unowned(Like(l), b, j))) -> Co.Has(C.Links(l, b, w), j, 0n):
  match l b:
    case 0n False{}:
      wider(C.Links(0n, False{}, 1), C.Links(0n, False{}, w), j, lanes(False{}, w), Co.owned(C.Who(C.Links(0n, False{}, 1), j), 0n, h))
    case 0n True{}:
      wider(C.Links(0n, True{}, 1), C.Links(0n, True{}, w), j, lanes(True{}, w), Co.owned(C.Who(C.Links(0n, True{}, 1), j), 0n, h))
    case 1n++p False{}:
      freed(C.Links(1n, False{}, 1), j, 2n+p, Co.owned(C.Who(C.Links(1n, False{}, 1), j), 0n, h))
    case 1n++p True{}:
      freed(C.Links(1n, True{}, 1), j, 2n+p, Co.owned(C.Who(C.Links(1n, True{}, 1), j), 0n, h))

# AN OWN LINK is of its lane
def own(l: Nat, b: Bool, +w: U32, +j: Nat, +h: Yes(Owned(l, b, j))) -> Co.Has(C.Links(l, b, w), j, 1n+l):
  match l b:
    case 0n False{}:
      Co.fewer(C.Links(0n, False{}, 64), C.Links(0n, False{}, w), j, 0n, Co.lanes(False{}, w), Co.owned(C.Who(C.Links(0n, False{}, 64), j), 1n, h))
    case 0n True{}:
      Co.fewer(C.Links(0n, True{}, 64), C.Links(0n, True{}, w), j, 0n, Co.lanes(True{}, w), Co.owned(C.Who(C.Links(0n, True{}, 64), j), 1n, h))
    case 1n++p False{}:
      Co.others(False{}, p, w, j, Co.owned(C.Who(C.Links(1n, False{}, 64), j), 2n, h))
    case 1n++p True{}:
      Co.others(True{}, p, w, j, Co.owned(C.Who(C.Links(1n, True{}, 64), j), 2n, h))

# Known places
# ------------

def Bin.is_sub(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.sub{}:
      True{}
    case _:
      False{}

# what the variable u is taken from
def Taken(i: Sh.Exp, +u: U32) -> Maybe<&2, Sh.Exp>:
  match i:
    case Sh.Exp.op{o, x, y}:
      Cs.Strip.if(Bin.is_sub(o) && Cs.Var.is(y, u), x)
    case _:
      None{}

# a register
def At.reg(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{c}:
      Ct.Reg.own(c)

# a link of the lane's own slice. w: whether the lane writes it
def At.link(m: Maybe<&2, U32>, +l: Nat, +b: Bool, +w: Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+c}:
      Owned(l, b, U32.to_nat(c)) || (Bool.not(w) && Unowned(Like(l), b, U32.to_nat(c)))

# a link of the first lane, that is read
def At.first(m: Maybe<&2, U32>, +b: Bool, +w: Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{c}:
      Bool.not(w) && Unowned(Like(0n), b, U32.to_nat(c))

def At.taken(m: Maybe<&2, Sh.Exp>, +fs: Fa.Facts(), +b: Bool, +w: Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{e}:
      At.first(Fa.Off(e, fs), b, w)

# behind the start of the links
def At.rel(m: Maybe<&2, Sh.Exp>, +fs: Fa.Facts(), +l: Nat, +b: Bool, +w: Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+y}:
      At.link(Fa.Off(y, fs), l, b, w) || At.taken(Taken(y, G.Base()), fs, b, w)

# behind the start of the slice
def At.base(m: Maybe<&2, Sh.Exp>, +fs: Fa.Facts(), +l: Nat, +b: Bool, +w: Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+x}:
      At.reg(Fa.Off(x, fs)) || At.rel(Cs.Strip(x, G.Rel()), fs, l, b, w)

# WHETHER A SITE HAS A KNOWN PLACE that the lane l may touch, with the facts fs, in a dispatch that reads the bank b
def Known(s: To.Site, +fs: Fa.Facts(), +l: Nat, +b: Bool) -> Bool:
  match s:
    case To.Site{+w, c, i}:
      U32.is_eq(c, 0) && At.base(Cs.Strip(i, G.Base()), fs, l, b, w)

# They are in the zones
# ---------------------

def sub.is(o: Sh.Bin, h: Yes(Bin.is_sub(o))) -> {o == Sh.Bin.sub{} : Sh.Bin}:
  match o:
    case Sh.Bin.add{}:
      K.ff({Sh.Bin.add{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.sub{}:
      {==}
    case Sh.Bin.mul{}:
      K.ff({Sh.Bin.mul{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.div{}:
      K.ff({Sh.Bin.div{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.mod{}:
      K.ff({Sh.Bin.mod{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.and{}:
      K.ff({Sh.Bin.and{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.or{}:
      K.ff({Sh.Bin.or{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.xor{}:
      K.ff({Sh.Bin.xor{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.shl{}:
      K.ff({Sh.Bin.shl{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.shr{}:
      K.ff({Sh.Bin.shr{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.eq{}:
      K.ff({Sh.Bin.eq{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.ne{}:
      K.ff({Sh.Bin.ne{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.lt{}:
      K.ff({Sh.Bin.lt{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.ge{}:
      K.ff({Sh.Bin.ge{} == Sh.Bin.sub{} : Sh.Bin}, h)

def taken.if(x: Bool, +o: Sh.Bin, +v: Sh.Exp, +u: U32, +y: Sh.Exp, +e: Sh.Exp, +ex: {(Bin.is_sub(o) && Cs.Var.is(v, u)) == x : Bool}, h: {Cs.Strip.if(x, y) == Some{e} : Maybe<&2, Sh.Exp>}) -> {Sh.Exp.op{o, y, v} == Ma.Sub(e, Ma.V(u)) : Sh.Exp}:
  match x:
    case True{}:
      +a = sub.is(o, K.and.l(Bin.is_sub(o), Cs.Var.is(v, u), ex))
      +c = Cs.var.is(v, u, K.and.r(Bin.is_sub(o), Cs.Var.is(v, u), ex))
      %a : {Sh.Exp.op{o, y, v} == Sh.Exp.op{_, e, Ma.V(u)} : Sh.Exp}
      %c : {Sh.Exp.op{o, y, v} == Sh.Exp.op{o, e, _} : Sh.Exp}
      %K.some.inj(Sh.Exp, y, e, h) : {Sh.Exp.op{o, y, v} == Sh.Exp.op{o, _, v} : Sh.Exp}
      {==}
    case False{}:
      K.none.some(Sh.Exp, {Sh.Exp.op{o, y, v} == Ma.Sub(e, Ma.V(u)) : Sh.Exp}, e, h)

def taken(i: Sh.Exp, +u: U32, +e: Sh.Exp, h: {Taken(i, u) == Some{e} : Maybe<&2, Sh.Exp>}) -> {i == Ma.Sub(e, Ma.V(u)) : Sh.Exp}:
  match i:
    case Sh.Exp.op{+o, +y, +v}:
      taken.if(Bin.is_sub(o) && Cs.Var.is(v, u), o, v, u, y, e, {==}, h)
    case Sh.Exp.k{+a}:
      K.none.some(Sh.Exp, {Sh.Exp.k{a} == Ma.Sub(e, Ma.V(u)) : Sh.Exp}, e, h)
    case Sh.Exp.var{+a}:
      K.none.some(Sh.Exp, {Sh.Exp.var{a} == Ma.Sub(e, Ma.V(u)) : Sh.Exp}, e, h)
    case Sh.Exp.at{+a, +c}:
      K.none.some(Sh.Exp, {Sh.Exp.at{a, c} == Ma.Sub(e, Ma.V(u)) : Sh.Exp}, e, h)
    case Sh.Exp.ones{+a}:
      K.none.some(Sh.Exp, {Sh.Exp.ones{a} == Ma.Sub(e, Ma.V(u)) : Sh.Exp}, e, h)
    case Sh.Exp.pick{+a, +c, +d}:
      K.none.some(Sh.Exp, {Sh.Exp.pick{a, c, d} == Ma.Sub(e, Ma.V(u)) : Sh.Exp}, e, h)
    case Sh.Exp.lane{}:
      K.none.some(Sh.Exp, {Sh.Exp.lane{} == Ma.Sub(e, Ma.V(u)) : Sh.Exp}, e, h)

# what is known of a lane while its code runs: where its slice and its links start
def Lane(+l: Nat, +two: Nat, +ws: List<&2, U32>) -> Data:
  K.P2({Me.At(U32, ws, G.Base(), 0) == Some{Gr.U(Nat.mul(l, C.Size(two)))} : Maybe<&2, U32>}, {Me.At(U32, ws, G.Rel(), 0) == Some{Gr.U(Co.Rel(two))} : Maybe<&2, U32>})

def small.if(x: Bool, +m: Nat, +b: Bool, +w: U32, +j: Nat, +who: Nat, +e: {Nat.is_le(j, 128n) == x : Bool}, +h: Co.Has(C.Links(m, b, w), j, who)) -> Yes(x):
  match x:
    case True{}:
      {==}
    case False{}:
      K.none.some(Nat, Yes(False{}), who, Equal.trans(Maybe<&2, Nat>, None{}, C.Who(C.Links(m, b, w), j), Some{who},
        Equal.sym(Maybe<&2, Nat>, C.Who(C.Links(m, b, w), j), None{}, Cs.none(C.Links(m, b, w), j, (%Equal.sym(Nat, C.Len(C.Links(m, b, w)), 128n, Co.links.len(m, b, w)) : Yes(Nat.is_le(_, j)); Cs.le.other(j, 128n, e)))), h))

def small(+m: Nat, +b: Bool, +w: U32, +j: Nat, +who: Nat, +h: Co.Has(C.Links(m, b, w), j, who)) -> Yes(Nat.is_le(j, 128n)):
  small.if(Nat.is_le(j, 128n), m, b, w, j, who, {==}, h)

# the link c of the slice m has the owner who, and so the lane l may do that
def link(+m: Nat, +l: Nat, +two: Nat, +b: Bool, +w: U32, +who: Nat, +c: U32, +v: Bool, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(m, 64n)), +h: Co.Has(C.Links(m, b, w), U32.to_nat(c), who), +may: Yes(C.May(who, l, v)),
  e: {U32.add(Gr.U(Nat.mul(m, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), c)) == j : U32}) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  +at = Nat.add(Nat.mul(m, C.Size(two)), Nat.add(Co.Rel(two), U32.to_nat(c)))
  %e : Cs.Zoned(l, two, b, w, T.Touch{v, 0, _})
  C.word(C.Control(two, b, w), 0, 0n, at, l, v, U32.add(Gr.U(Nat.mul(m, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), c)), Cs.link.nat(m, two, c, f, o, small(m, b, w, U32.to_nat(c), who, h)),
    (%Equal.sym(Maybe<&2, Nat>, C.Who(C.Control(two, b, w), at), Some{who}, Co.there(m, two, b, w, Nat.add(Co.Rel(two), U32.to_nat(c)), who, o, Co.link.there(m, two, b, w, U32.to_nat(c), who, h))) : Yes(C.Maybe.may(_, l, v)); may))

def may.own(+l: Nat, +v: Bool) -> Yes(C.May(1n+l, l, v)):
  Bo.or.l(Nat.is_eq(1n+l, 1n+l), Nat.is_eq(1n+l, 0n) && Bool.not(v), K.eq.refl(l))

def at.link.of(+c: U32, +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +e2: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), c)) == j : U32},
  h: Yes(Owned(l, b, U32.to_nat(c)) || (Bool.not(v) && Unowned(Like(l), b, U32.to_nat(c))))) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  Bo.or.case(Owned(l, b, U32.to_nat(c)), Bool.not(v) && Unowned(Like(l), b, U32.to_nat(c)), Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}), h,
    g => link(l, l, two, b, w, 1n+l, c, v, j, f, o, own(l, b, w, U32.to_nat(c), g), may.own(l, v), e2),
    +g => link(l, l, two, b, w, 0n, c, v, j, f, o, unowned(l, b, w, U32.to_nat(c), K.and.r(Bool.not(v), Unowned(Like(l), b, U32.to_nat(c)), g)), K.and.l(Bool.not(v), Unowned(Like(l), b, U32.to_nat(c)), g), e2))

def at.link(m: Maybe<&2, U32>, +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +q: U32, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), same: @c: U32 -> @g: {m == Some{c} : Maybe<&2, U32>} -> {q == c : U32},
  +e: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), q)) == j : U32}, h: Yes(At.link(m, l, b, v))) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match m:
    case None{}:
      K.ff(Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}), h)
    case Some{+c}:
      at.link.of(c, l, two, b, w, v, j, f, o, (%same(c)({==}) : {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), _)) == j : U32}; e), h)

# the word c of the links of the first lane, as the lane reads it: from the start of its own slice on
def first.word(+two: Nat, +start: U32, +rel: U32, +c: U32) -> {U32.add(start, U32.add(rel, U32.sub(c, start))) == U32.add(Gr.U(Nat.mul(0n, C.Size(two))), U32.add(rel, c)) : U32}:
  Gr.eq(Nil{}, [start, rel, c], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.s{Gr.G.v{2n}, Gr.G.v{0n}}}}, Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, {==})

def first.at(+l: Nat, +two: Nat, +c: U32, +j: U32, e: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), U32.sub(c, Gr.U(Nat.mul(l, C.Size(two)))))) == j : U32}) -> {U32.add(Gr.U(Nat.mul(0n, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), c)) == j : U32}:
  %first.word(two, Gr.U(Nat.mul(l, C.Size(two))), Gr.U(Co.Rel(two)), c) : {_ == j : U32}
  e

def at.first.of(+c: U32, +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +j: U32, +f: Cs.Fits(two), +e: {U32.add(Gr.U(Nat.mul(0n, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), c)) == j : U32}, +h: Yes(Bool.not(v) && Unowned(Like(0n), b, U32.to_nat(c)))) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  link(0n, l, two, b, w, 0n, c, v, j, f, {==}, unowned(0n, b, w, U32.to_nat(c), K.and.r(Bool.not(v), Unowned(Like(0n), b, U32.to_nat(c)), h)), K.and.l(Bool.not(v), Unowned(Like(0n), b, U32.to_nat(c)), h), e)

def at.first(m: Maybe<&2, U32>, +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +q: U32, +j: U32, +f: Cs.Fits(two), same: @c: U32 -> @g: {m == Some{c} : Maybe<&2, U32>} -> {q == c : U32},
  +e: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), U32.sub(q, Gr.U(Nat.mul(l, C.Size(two)))))) == j : U32}, +h: Yes(At.first(m, b, v))) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match m:
    case None{}:
      K.ff(Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}), h)
    case Some{+c}:
      at.first.of(c, l, two, b, w, v, j, f, first.at(l, two, c, j, (%same(c)({==}) : {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), U32.sub(_, Gr.U(Nat.mul(l, C.Size(two)))))) == j : U32}; e)), h)

# THE KNOWN PLACES ARE IN THE ZONES
# ---------------------------------

# the value of a difference with a variable
def minus.of(m: Maybe<&2, U32>, +s: U32, +q: U32, h: {Maybe.bind(&2, U32, U32, m, a => Some{U32.sub(a, s)}) == Some{q} : Maybe<&2, U32>}) -> Sigma<&2, &2, U32, +k => K.P2({m == Some{k} : Maybe<&2, U32>}, {U32.sub(k, s) == q : U32})>:
  match m:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, U32, +k => K.P2({None{} == Some{k} : Maybe<&2, U32>}, {U32.sub(k, s) == q : U32})>, q, h)
    case Some{+k}:
      (k, ({==}, K.some.inj(U32, U32.sub(k, s), q, h)))

def minus(+u: U32, +s: U32, +x: Sh.Exp, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +q: U32, at: {Me.At(U32, ws, u, 0) == Some{s} : Maybe<&2, U32>}, h: {Me.Exp.eval(Ma.Sub(x, Ma.V(u)), n, ws, ds) == Some{q} : Maybe<&2, U32>}) ->
  Sigma<&2, &2, U32, +k => K.P2({Me.Exp.eval(x, n, ws, ds) == Some{k} : Maybe<&2, U32>}, {U32.sub(k, s) == q : U32})>:
  minus.of(Me.Exp.eval(x, n, ws, ds), s, q,
    (%at : {Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, ws, ds), +a => Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(Sh.Bin.sub{}, a, d))) == Some{q} : Maybe<&2, U32>}; h))

def at.taken.of(+e: Sh.Exp, +fs: Fa.Facts(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +q: U32, +j: U32, +f: Cs.Fits(two), +hs: Fa.Holds(fs, ws),
  +e1: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), q)) == j : U32}, +h: Yes(At.first(Fa.Off(e, fs), b, v)), r: Sigma<&2, &2, U32, +k => K.P2({Me.Exp.eval(e, n, ws, ds) == Some{k} : Maybe<&2, U32>}, {U32.sub(k, Gr.U(Nat.mul(l, C.Size(two)))) == q : U32})>) ->
  Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match r:
    case (+k, (+ek, +eq)):
      at.first(Fa.Off(e, fs), l, two, b, w, v, k, j, f, c => g => Fa.off(e, fs, c, k, n, ws, ds, hs, ek, g),
        (%Equal.sym(U32, U32.sub(k, Gr.U(Nat.mul(l, C.Size(two)))), q, eq) : {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), _)) == j : U32}; e1), h)

def at.taken(m: Maybe<&2, Sh.Exp>, +y: Sh.Exp, +fs: Fa.Facts(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +q: U32, +j: U32, +f: Cs.Fits(two), +hs: Fa.Holds(fs, ws),
  +base: {Me.At(U32, ws, G.Base(), 0) == Some{Gr.U(Nat.mul(l, C.Size(two)))} : Maybe<&2, U32>}, +e1: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), q)) == j : U32}, +ey: {Me.Exp.eval(y, n, ws, ds) == Some{q} : Maybe<&2, U32>},
  iq: {Taken(y, G.Base()) == m : Maybe<&2, Sh.Exp>}, +h: Yes(At.taken(m, fs, b, v))) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match m:
    case None{}:
      K.ff(Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}), h)
    case Some{+e}:
      at.taken.of(e, fs, l, two, b, w, v, n, ws, ds, q, j, f, hs, e1, h, minus(G.Base(), Gr.U(Nat.mul(l, C.Size(two))), e, n, ws, ds, q, base, (%taken(y, G.Base(), e, iq) : {Me.Exp.eval(_, n, ws, ds) == Some{q} : Maybe<&2, U32>}; ey)))

def at.rel.of(+y: Sh.Exp, +fs: Fa.Facts(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +k: U32, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +hs: Fa.Holds(fs, ws),
  +base: {Me.At(U32, ws, G.Base(), 0) == Some{Gr.U(Nat.mul(l, C.Size(two)))} : Maybe<&2, U32>}, +e1: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), k) == j : U32}, +h: Yes(At.link(Fa.Off(y, fs), l, b, v) || At.taken(Taken(y, G.Base()), fs, b, v)),
  r: Sigma<&2, &2, U32, +q => K.P2({Me.Exp.eval(y, n, ws, ds) == Some{q} : Maybe<&2, U32>}, {U32.add(Gr.U(Co.Rel(two)), q) == k : U32})>) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match r:
    case (+q, (+ey, +ek)):
      +e2 = Equal.trans(U32, U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), q)), U32.add(Gr.U(Nat.mul(l, C.Size(two))), k), j, Equal.cong(U32, U32, z => U32.add(Gr.U(Nat.mul(l, C.Size(two))), z), U32.add(Gr.U(Co.Rel(two)), q), k, ek), e1)
      Bo.or.case(At.link(Fa.Off(y, fs), l, b, v), At.taken(Taken(y, G.Base()), fs, b, v), Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}), h,
        g => at.link(Fa.Off(y, fs), l, two, b, w, v, q, j, f, o, c => p => Fa.off(y, fs, c, q, n, ws, ds, hs, ey, p), e2, g), g => at.taken(Taken(y, G.Base()), y, fs, l, two, b, w, v, n, ws, ds, q, j, f, hs, base, e2, ey, {==}, g))

def at.rel(m: Maybe<&2, Sh.Exp>, +x: Sh.Exp, +fs: Fa.Facts(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +k: U32, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +hs: Fa.Holds(fs, ws),
  g: Lane(l, two, ws), +e1: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), k) == j : U32}, +ex: {Me.Exp.eval(x, n, ws, ds) == Some{k} : Maybe<&2, U32>}, iq: {Cs.Strip(x, G.Rel()) == m : Maybe<&2, Sh.Exp>}, +h: Yes(At.rel(m, fs, l, b, v))) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match m g:
    case None{} _:
      K.ff(Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}), h)
    case Some{+y} Tuple{+base, +rel}:
      at.rel.of(y, fs, l, two, b, w, v, n, ws, ds, k, j, f, o, hs, base, e1, h, Cs.plus(G.Rel(), Gr.U(Co.Rel(two)), y, n, ws, ds, k, rel, (%Cs.strip(x, G.Rel(), y, iq) : {Me.Exp.eval(_, n, ws, ds) == Some{k} : Maybe<&2, U32>}; ex)))

def at.reg(m: Maybe<&2, U32>, +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +k: U32, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), same: @c: U32 -> @g: {m == Some{c} : Maybe<&2, U32>} -> {k == c : U32},
  e: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), k) == j : U32}, h: Yes(At.reg(m))) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match m:
    case None{}:
      K.ff(Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}), h)
    case Some{+c}:
      Cs.reg.at(l, two, b, w, v, c, j, f, o, h, (%same(c)({==}) : {U32.add(Gr.U(Nat.mul(l, C.Size(two))), _) == j : U32}; e))

def at.base.of(+x: Sh.Exp, +fs: Fa.Facts(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +hs: Fa.Holds(fs, ws), +g: Lane(l, two, ws),
  +h: Yes(At.reg(Fa.Off(x, fs)) || At.rel(Cs.Strip(x, G.Rel()), fs, l, b, v)), r: Sigma<&2, &2, U32, +k => K.P2({Me.Exp.eval(x, n, ws, ds) == Some{k} : Maybe<&2, U32>}, {U32.add(Gr.U(Nat.mul(l, C.Size(two))), k) == j : U32})>) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match r:
    case (+k, (+ex, +e1)):
      Bo.or.case(At.reg(Fa.Off(x, fs)), At.rel(Cs.Strip(x, G.Rel()), fs, l, b, v), Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}), h,
        q => at.reg(Fa.Off(x, fs), l, two, b, w, v, k, j, f, o, c => p => Fa.off(x, fs, c, k, n, ws, ds, hs, ex, p), e1, q), q => at.rel(Cs.Strip(x, G.Rel()), x, fs, l, two, b, w, v, n, ws, ds, k, j, f, o, hs, g, e1, ex, {==}, q))

def base.at(+l: Nat, +two: Nat, +ws: List<&2, U32>, g: Lane(l, two, ws)) -> {Me.At(U32, ws, G.Base(), 0) == Some{Gr.U(Nat.mul(l, C.Size(two)))} : Maybe<&2, U32>}:
  K.p2.fst({Me.At(U32, ws, G.Base(), 0) == Some{Gr.U(Nat.mul(l, C.Size(two)))} : Maybe<&2, U32>}, {Me.At(U32, ws, G.Rel(), 0) == Some{Gr.U(Co.Rel(two))} : Maybe<&2, U32>}, g)

def at.base(m: Maybe<&2, Sh.Exp>, +i: Sh.Exp, +fs: Fa.Facts(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +hs: Fa.Holds(fs, ws), +g: Lane(l, two, ws),
  +e: {Me.Exp.eval(i, n, ws, ds) == Some{j} : Maybe<&2, U32>}, iq: {Cs.Strip(i, G.Base()) == m : Maybe<&2, Sh.Exp>}, +h: Yes(At.base(m, fs, l, b, v))) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match m:
    case None{}:
      K.ff(Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}), h)
    case Some{+x}:
      at.base.of(x, fs, l, two, b, w, v, n, ws, ds, j, f, o, hs, g, h, Cs.plus(G.Base(), Gr.U(Nat.mul(l, C.Size(two))), x, n, ws, ds, j, base.at(l, two, ws, g), (%Cs.strip(i, G.Base(), x, iq) : {Me.Exp.eval(_, n, ws, ds) == Some{j} : Maybe<&2, U32>}; e)))

# LAW: a touch of a site with a known place is in the zones of the lane
def known(s: To.Site, t: T.Touch, +fs: Fa.Facts(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +hs: Fa.Holds(fs, ws), +g: Lane(l, two, ws), +h: Yes(Known(s, fs, l, b)),
  e: To.Is(t, s, n, ws, ds)) -> Cs.Zoned(l, two, b, w, t):
  match s t e:
    case To.Site{+v, +c, +i} T.Touch{+u, +d, +j} Tuple{Tuple{+eu, +ec}, +ev}:
      +z = Equal.trans(U32, d, c, 0, ec, Np.eq.of(c, 0, K.and.l(U32.is_eq(c, 0), At.base(Cs.Strip(i, G.Base()), fs, l, b, v), h)))
      %Equal.sym(U32, d, 0, z) : Cs.Zoned(l, two, b, w, T.Touch{u, _, j})
      %Equal.sym(Bool, u, v, eu) : Cs.Zoned(l, two, b, w, T.Touch{_, 0, j})
      at.base(Cs.Strip(i, G.Base()), i, fs, l, two, b, w, v, n, ws, ds, j, f, o, hs, g, ev, {==}, K.and.r(U32.is_eq(c, 0), At.base(Cs.Strip(i, G.Base()), fs, l, b, v), h))
