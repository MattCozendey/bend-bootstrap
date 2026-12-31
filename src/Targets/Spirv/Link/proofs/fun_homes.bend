# Functions of two homes have two names
# =====================================
#
# The name of a function says its home. So the functions of a home never clash with those of another one.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Ns
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../../../shared/parts.bend as Pt
import ../../../shared/proofs/home_order.bend as Or
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./cache_homes.bend as Ch
import ./fit_order.bend as Fo
import ./fun_state.bend as Fa
import ./nums.bend as Nu
import ./order.bend as Od
import ./pack_all.bend as Pk

def Fs() -> Data:
  Od.Fns()

def Bs() -> Data:
  List<&2, Word(8n)>

# The home of a name
# ------------------

def Home.of(f: Nt.Fn) -> Nt.Home:
  match f:
    case Nt.Fn.def{s, k, _}:
      Nt.Home.def{s, k}
    case Nt.Fn.rt{_}:
      Nt.Home.rt{}

def Of(b: Cd.Body) -> Nt.Home:
  match b:
    case Cd.Body{f, _, _, _}:
      Home.of(f)

def Tail(l: Bs()) -> Bs():
  List.tail(&2, Word(8n), l)

def Four(l: Bs()) -> Bs():
  Tail(Tail(Tail(Tail(l))))

def Head(l: Bs()) -> Word(8n):
  match l:
    case Nil{}:
      Sd.Byte.from_u32(0)
    case Con{a, _}:
      a

def key.home(f: Nt.Fn, g: Nt.Fn, +e: {Lk.Fn.key(f) == Lk.Fn.key(g) : Bs()}) -> {Home.of(f) == Home.of(g) : Nt.Home}:
  match f g:
    case Nt.Fn.def{+s, +k, +u} Nt.Fn.def{+t, +j, +v}:
      +x = Lk.Key.of(Lk.Side.byte(s), U32.from_nat(u), k)
      +y = Lk.Key.of(Lk.Side.byte(t), U32.from_nat(v), j)
      K.cong2(Nt.Side, Bs(), Nt.Home, a => b => Nt.Home.def{a, b}, s, t, k, j, Nu.side.byte.inj(s, t, Equal.cong(Bs(), Word(8n), l => Head(l), x, y, e)), Equal.cong(Bs(), Bs(), l => Four(l), x, y, e))
    case Nt.Fn.def{+s, +k, +u} Nt.Fn.rt{+v}:
      Nu.side.not.rt({Nt.Home.def{s, k} == Nt.Home.rt{} : Nt.Home}, s, Equal.cong(Bs(), Word(8n), l => Head(l), Lk.Key.of(Lk.Side.byte(s), U32.from_nat(u), k), Lk.Key.of(3, U32.from_nat(v), Nil{}), e))
    case Nt.Fn.rt{+u} Nt.Fn.def{+t, +j, +v}:
      Nu.side.not.rt({Nt.Home.rt{} == Nt.Home.def{t, j} : Nt.Home}, t, Equal.sym(Word(8n), Sd.Byte.from_u32(3), Sd.Byte.from_u32(Lk.Side.byte(t)),
        Equal.cong(Bs(), Word(8n), l => Head(l), Lk.Key.of(3, U32.from_nat(u), Nil{}), Lk.Key.of(Lk.Side.byte(t), U32.from_nat(v), j), e)))
    case Nt.Fn.rt{_} Nt.Fn.rt{_}:
      {==}

def body.home(x: Cd.Body, y: Cd.Body, +e: {Sd.Name.is_eq(Lk.Body.key(x), Lk.Body.key(y)) == True{} : Bool}) -> {Of(x) == Of(y) : Nt.Home}:
  match x y:
    case Cd.Body{+f, _, _, _} Cd.Body{+g, _, _, _}:
      key.home(f, g, Np.name.eq(Lk.Fn.key(f), Lk.Fn.key(g), e))

# each function of bs is of the home h
def In(+h: Nt.Home, bs: Fs()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2({Of(b) == h : Nt.Home}, In(h, rest))

def has.if(c: Bool, +b: Cd.Body, +h: Nt.Home, +y: Cd.Body, +more: Bool, +q: {Of(b) == h : Nt.Home}, +e: {Sd.Name.is_eq(Fo.Key(b), Lk.Body.key(y)) == c : Bool}, ih: {more == True{} : Bool} -> {Of(y) == h : Nt.Home}, g: {Bool.or(c, more) == True{} : Bool}) -> {Of(y) == h : Nt.Home}:
  match c:
    case True{}:
      Equal.trans(Nt.Home, Of(y), Of(b), h, Equal.sym(Nt.Home, Of(b), Of(y), body.home(b, y, e)), q)
    case False{}:
      ih(g)

def has.home(bs: Fs(), +h: Nt.Home, +y: Cd.Body, a: In(h, bs), e: {Fo.Has(Lk.Body.key(y), bs) == True{} : Bool}) -> {Of(y) == h : Nt.Home}:
  match bs a:
    case Nil{} _:
      K.ff({Of(y) == h : Nt.Home}, e)
    case Con{+b, +rest} Tuple{+q, more}:
      has.if(Sd.Name.is_eq(Fo.Key(b), Lk.Body.key(y)), b, h, y, Fo.Has(Lk.Body.key(y), rest), q, {==}, c => has.home(rest, h, y, more, c), e)

# What the compiler makes
# -----------------------

def home.fn(h: Nt.Home, +u: Nat) -> {Home.of(Nt.Home.fn(h, u)) == h : Nt.Home}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def out.of(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Of(Cd.Out.body(o, f, k)) == Home.of(f) : Nt.Home}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def funs.in(fs: List<&2, Nt.Fun>, +h: Nt.Home, +u: Nat, +e: {Nt.Fun.are_of(fs, h, u) == True{} : Bool}) -> In(h, C.Funs.bodies(fs, Nil{})):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+g, +n, +c}, +rest}:
      +a = K.and.l(Nt.Fn.is_eq(g, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), e)
      +o = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      (K.trans3(Nt.Home, Of(Cd.Out.body(o, g, n)), Home.of(g), Home.of(Nt.Home.fn(h, u)), h, out.of(o, g, n), Equal.cong(Nt.Fn, Nt.Home, f => Home.of(f), g, Nt.Home.fn(h, u), Ns.fn.eq(g, Nt.Home.fn(h, u), a)), home.fn(h, u)),
        funs.in(rest, h, 1n+u, K.and.r(Nt.Fn.is_eq(g, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), e)))

def made.in(+o: Fs(), +h: Nt.Home, m: Tu.Made(~Fs(), ~C.Obj.of, o, h, 0n)) -> In(h, o):
  match m:
    case Tuple{+fs, Tuple{e, a}}:
      %Equal.sym(Fs(), o, C.Obj.of(fs), e) : In(h, _)
      funs.in(fs, h, 0n, a)

def may.in(p: Maybe<&2, Fs()>, +h: Nt.Home, m: Tu.Made.if(~Fs(), ~C.Obj.of, p, h)) -> In(h, Pk.Of(p)):
  match p:
    case None{}:
      Unit{}
    case Some{+o}:
      made.in(o, h, m)

# Programs
# --------

# each home of g is one of the source, and has functions of its own
def Homed(g: Ch.Reg()) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Pt.Part{+h, o}, rest}:
      K.P2(K.P2({Tu.Home.is_def(h) == True{} : Bool}, In(h, o)), Homed(rest))

def add.if(c: Cmp, +h: Nt.Home, +q: Fs(), +i: Nt.Home, +o: Fs(), +rest: Ch.Reg(), -new: Ch.Reg(), a: K.P2({Tu.Home.is_def(h) == True{} : Bool}, In(h, q)), b: K.P2({Tu.Home.is_def(i) == True{} : Bool}, In(i, o)), m: Homed(rest), n: Homed(new)) ->
  Homed(Lb.Sorted.set.if(Pt.Part<Fs()>, c, Pt.Part{h, q}, Pt.Part{i, o}, rest, u => new)):
  match c:
    case LT{}:
      (a, (b, m))
    case EQ{}:
      (a, m)
    case GT{}:
      (b, n)

def add.homed(g: Ch.Reg(), +h: Nt.Home, +q: Fs(), +a: K.P2({Tu.Home.is_def(h) == True{} : Bool}, In(h, q)), m: Homed(g)) -> Homed(G.Reg.add(Fs(), g, Pt.Part{h, q})):
  match g m:
    case Nil{} _:
      (a, Unit{})
    case Con{Pt.Part{+i, +o}, +rest} Tuple{b, +more}:
      add.if(Hm.Home.cmp(h, i), h, q, i, o, rest, G.Reg.add(Fs(), rest, Pt.Part{h, q}), a, b, more, add.homed(rest, h, q, a, more))

def cut.if(c: Cmp, +i: Nt.Home, +o: Fs(), +rest: Ch.Reg(), -new: Ch.Reg(), b: K.P2({Tu.Home.is_def(i) == True{} : Bool}, In(i, o)), m: Homed(rest), n: Homed(new)) -> Homed(Lb.Sorted.cut.if(Pt.Part<Fs()>, c, Pt.Part{i, o}, rest, u => new)):
  match c:
    case LT{}:
      (b, m)
    case EQ{}:
      m
    case GT{}:
      (b, n)

def cut.homed(g: Ch.Reg(), +h: Nt.Home, m: Homed(g)) -> Homed(G.Reg.cut(Fs(), g, h)):
  match g m:
    case Nil{} _:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest} Tuple{b, +more}:
      cut.if(Hm.Home.cmp(h, i), i, o, rest, G.Reg.cut(Fs(), rest, h), b, more, cut.homed(rest, h, more))

def put.homed(p: Maybe<&2, Fs()>, +g: Ch.Reg(), +h: Nt.Home, d: {Tu.Home.is_def(h) == True{} : Bool}, a: In(h, Pk.Of(p)), m: Homed(g)) -> Homed(G.Reg.put(Fs(), g, h, p)):
  match p:
    case None{}:
      cut.homed(g, h, m)
    case Some{+q}:
      add.homed(g, h, q, (d, a), m)

def has.cat(a: Fs(), +b: Fs(), +k: Bs()) -> {Fo.Has(k, Od.Cat(a, b)) == Bool.or(Fo.Has(k, a), Fo.Has(k, b)) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +c = Sd.Name.is_eq(Fo.Key(x), k)
      %Equal.sym(Bool, Bool.or(Bool.or(c, Fo.Has(k, rest)), Fo.Has(k, b)), Bool.or(c, Bool.or(Fo.Has(k, rest), Fo.Has(k, b))), Bls.or.assoc(c, Fo.Has(k, rest), Fo.Has(k, b))) : {Bool.or(c, Fo.Has(k, Od.Cat(rest, b))) == _ : Bool}
      Equal.cong(Bool, Bool, u => Bool.or(c, u), Fo.Has(k, Od.Cat(rest, b)), Bool.or(Fo.Has(k, rest), Fo.Has(k, b)), has.cat(rest, b, k))

def part.none(c: Bool, +o: Fs(), +y: Cd.Body, +i: Nt.Home, +h: Nt.Home, +ey: {Of(y) == i : Nt.Home}, +a: In(h, o), +no: {Cmp.is_eq(Hm.Home.cmp(i, h)) == False{} : Bool}, +e: {Fo.Has(Lk.Body.key(y), o) == c : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      +same : {i == h : Nt.Home} = Equal.trans(Nt.Home, i, Of(y), h, Equal.sym(Nt.Home, Of(y), i, ey), has.home(o, h, y, a, e))
      (%Or.home.refl(h) : {Cmp.is_eq(_) == False{} : Bool}; (%same : {Cmp.is_eq(Hm.Home.cmp(_, h)) == False{} : Bool}; no))
    case False{}:
      {==}

def both.none(+o: Fs(), +rest: Fs(), +y: Cd.Body, +i: Nt.Home, +h: Nt.Home, +ey: {Of(y) == i : Nt.Home}, +a: In(h, o), +no: {Cmp.is_eq(Hm.Home.cmp(i, h)) == False{} : Bool}, m: {Fo.Has(Lk.Body.key(y), rest) == False{} : Bool}) -> {Fo.Has(Lk.Body.key(y), Od.Cat(o, rest)) == False{} : Bool}:
  +k = Lk.Body.key(y)
  %Equal.sym(Bool, Fo.Has(k, Od.Cat(o, rest)), Bool.or(Fo.Has(k, o), Fo.Has(k, rest)), has.cat(o, rest, k)) : {_ == False{} : Bool}
  Bls.or.f.i(Fo.Has(k, o), Fo.Has(k, rest), part.none(Fo.Has(k, o), o, y, i, h, ey, a, no, {==}), m)

def def.not(h: Nt.Home, d: {Tu.Home.is_def(h) == True{} : Bool}) -> {Cmp.is_eq(Hm.Home.cmp(Nt.Home.rt{}, h)) == False{} : Bool}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.ff({Cmp.is_eq(Hm.Home.cmp(Nt.Home.rt{}, Nt.Home.rt{})) == False{} : Bool}, d)

# FACT: a function of a home that g has not is not there
def none.if(c: Cmp, +i: Nt.Home, +h: Nt.Home, +o: Fs(), +rest: Ch.Reg(), +y: Cd.Body, +ey: {Of(y) == i : Nt.Home}, +a: In(h, o), +lo: G.Low(Fs(), h, rest), +ec: {Hm.Home.cmp(i, h) == c : Cmp},
  ih: {G.Get(Fs(), rest, i) == None{} : Maybe<&2, Fs()>} -> {Fo.Has(Lk.Body.key(y), Ch.Flat(rest)) == False{} : Bool},
  e: {G.Its(Fs(), Lb.Sorted.find.if(Pt.Part<Fs()>, c, Pt.Part{h, o}, u => G.Find(Fs(), rest, i))) == None{} : Maybe<&2, Fs()>}) -> {Fo.Has(Lk.Body.key(y), Od.Cat(o, Ch.Flat(rest))) == False{} : Bool}:
  match c:
    case EQ{}:
      K.none.some(Fs(), {Fo.Has(Lk.Body.key(y), Od.Cat(o, Ch.Flat(rest))) == False{} : Bool}, o, Equal.sym(Maybe<&2, Fs()>, Some{o}, None{}, e))
    case LT{}:
      both.none(o, Ch.Flat(rest), y, i, h, ey, a, (%Equal.sym(Cmp, Hm.Home.cmp(i, h), LT{}, ec) : {Cmp.is_eq(_) == False{} : Bool}; {==}),
        ih(Equal.cong(Maybe<&2, Pt.Part<Fs()>>, Maybe<&2, Fs()>, m => G.Its(Fs(), m), G.Find(Fs(), rest, i), None{}, G.low.find(Fs(), rest, i, G.low.trans(Fs(), rest, h, i, lo, ec)))))
    case GT{}:
      both.none(o, Ch.Flat(rest), y, i, h, ey, a, (%Equal.sym(Cmp, Hm.Home.cmp(i, h), GT{}, ec) : {Cmp.is_eq(_) == False{} : Bool}; {==}), ih(e))

def flat.none(g: Ch.Reg(), +i: Nt.Home, +y: Cd.Body, +ey: {Of(y) == i : Nt.Home}, m: Homed(g), s: G.Is(Fs(), g), e: {G.Get(Fs(), g, i) == None{} : Maybe<&2, Fs()>}) -> {Fo.Has(Lk.Body.key(y), Ch.Flat(g)) == False{} : Bool}:
  match g m s:
    case Nil{} _ _:
      {==}
    case Con{Pt.Part{+h, +o}, +rest} Tuple{Tuple{_, +a}, +more} Tuple{+lo, +sr}:
      none.if(Hm.Home.cmp(i, h), i, h, o, rest, y, ey, a, lo, {==}, q => flat.none(rest, i, y, ey, more, sr, q), e)

# FACT: and one of the runtime is not there
def flat.rt(g: Ch.Reg(), +y: Cd.Body, +ey: {Of(y) == Nt.Home.rt{} : Nt.Home}, m: Homed(g)) -> {Fo.Has(Lk.Body.key(y), Ch.Flat(g)) == False{} : Bool}:
  match g m:
    case Nil{} _:
      {==}
    case Con{Pt.Part{+h, +o}, +rest} Tuple{Tuple{+d, +a}, more}:
      both.none(o, Ch.Flat(rest), y, Nt.Home.rt{}, h, ey, a, def.not(h, d), flat.rt(rest, y, ey, more))

# Names that differ
# -----------------

# no function of xs has a name of f
def Apart(xs: Fs(), +f: Fs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2({Fo.Has(Lk.Body.key(x), f) == False{} : Bool}, Apart(rest, f))

def apart.none(xs: Fs(), +i: Nt.Home, +g: Ch.Reg(), a: In(i, xs), +m: Homed(g), +s: G.Is(Fs(), g), +e: {G.Get(Fs(), g, i) == None{} : Maybe<&2, Fs()>}) -> Apart(xs, Ch.Flat(g)):
  match xs a:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{q, more}:
      (flat.none(g, i, x, q, m, s, e), apart.none(rest, i, g, more, m, s, e))

def apart.rt(xs: Fs(), +g: Ch.Reg(), a: In(Nt.Home.rt{}, xs), +m: Homed(g)) -> Apart(xs, Ch.Flat(g)):
  match xs a:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{q, more}:
      (flat.rt(g, x, q, m), apart.rt(rest, g, more, m))

def apart.cat(xs: Fs(), +f: Fs(), +g: Fs(), a: Apart(xs, f), b: Apart(xs, g)) -> Apart(xs, Od.Cat(f, g)):
  match xs a b:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} Tuple{p, more} Tuple{q, others}:
      +k = Lk.Body.key(x)
      ((%Equal.sym(Bool, Fo.Has(k, Od.Cat(f, g)), Bool.or(Fo.Has(k, f), Fo.Has(k, g)), has.cat(f, g, k)) : {_ == False{} : Bool}; Bls.or.f.i(Fo.Has(k, f), Fo.Has(k, g), p, q)), apart.cat(rest, f, g, more, others))

def apart.behind(xs: Fs(), +f: Fs(), +g: Fs(), a: Apart(xs, Od.Cat(f, g))) -> Apart(xs, g):
  match xs a:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{p, more}:
      +k = Lk.Body.key(x)
      (Bls.or.f.r(Fo.Has(k, f), Fo.Has(k, g), (%has.cat(f, g, k) : {_ == False{} : Bool}; p)), apart.behind(rest, f, g, more))

def apart.order(xs: Fs(), +f: Fs(), +g: Fs(), a: Apart(xs, f), +o: Od.Ord(f, g)) -> Apart(xs, g):
  match xs a:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{p, more}:
      ((%Fo.has.order(f, g, Lk.Body.key(x), o) : {_ == False{} : Bool}; p), apart.order(rest, f, g, more, o))

def dist.cat(xs: Fs(), +f: Fs(), +d: {Fo.Dist(xs) == True{} : Bool}, +e: {Fo.Dist(f) == True{} : Bool}, a: Apart(xs, f)) -> {Fo.Dist(Od.Cat(xs, f)) == True{} : Bool}:
  match xs a:
    case Nil{} _:
      e
    case Con{+x, +rest} Tuple{p, more}:
      +k = Lk.Body.key(x)
      +n = Fa.head.new(x, rest, d)
      K.and.i(Bool.not(Fo.Has(k, Od.Cat(rest, f))), Fo.Dist(Od.Cat(rest, f)), Bls.not.of_false(Fo.Has(k, Od.Cat(rest, f)), (%Equal.sym(Bool, Fo.Has(k, Od.Cat(rest, f)), Bool.or(Fo.Has(k, rest), Fo.Has(k, f)), has.cat(rest, f, k)) : {_ == False{} : Bool}; Bls.or.f.i(Fo.Has(k, rest), Fo.Has(k, f), n, p))),
        dist.cat(rest, f, K.and.r(Bool.not(Fo.Has(k, rest)), Fo.Dist(rest), d), e, more))

def dist.l(xs: Fs(), +f: Fs(), +d: {Fo.Dist(Od.Cat(xs, f)) == True{} : Bool}) -> {Fo.Dist(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +k = Lk.Body.key(x)
      +n : {Bool.or(Fo.Has(k, rest), Fo.Has(k, f)) == False{} : Bool} = (%has.cat(rest, f, k) : {_ == False{} : Bool}; Fa.head.new(x, Od.Cat(rest, f), d))
      K.and.i(Bool.not(Fo.Has(k, rest)), Fo.Dist(rest), Bls.not.of_false(Fo.Has(k, rest), Bls.or.f.l(Fo.Has(k, rest), Fo.Has(k, f), n)), dist.l(rest, f, K.and.r(Bool.not(Fo.Has(k, Od.Cat(rest, f))), Fo.Dist(Od.Cat(rest, f)), d)))

def dist.r(xs: Fs(), +f: Fs(), +d: {Fo.Dist(Od.Cat(xs, f)) == True{} : Bool}) -> {Fo.Dist(f) == True{} : Bool}:
  match xs:
    case Nil{}:
      d
    case Con{+x, +rest}:
      dist.r(rest, f, K.and.r(Bool.not(Fo.Has(Lk.Body.key(x), Od.Cat(rest, f))), Fo.Dist(Od.Cat(rest, f)), d))

def dist.apart(xs: Fs(), +f: Fs(), +d: {Fo.Dist(Od.Cat(xs, f)) == True{} : Bool}) -> Apart(xs, f):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +k = Lk.Body.key(x)
      +n : {Bool.or(Fo.Has(k, rest), Fo.Has(k, f)) == False{} : Bool} = (%has.cat(rest, f, k) : {_ == False{} : Bool}; Fa.head.new(x, Od.Cat(rest, f), d))
      (Bls.or.f.r(Fo.Has(k, rest), Fo.Has(k, f), n), dist.apart(rest, f, K.and.r(Bool.not(Fo.Has(k, Od.Cat(rest, f))), Fo.Dist(Od.Cat(rest, f)), d)))
