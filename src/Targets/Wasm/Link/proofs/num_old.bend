# Link: the members before the new numbers
# ========================================
#
# What a step makes of the members before it gives the new numbers: each home has the
# object that it has after the edits (old.obj); a function that is still there has its
# number (old.stays), and one that is not has none (old.goes).

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../numbers.bend as Nb
import ../../../shared/proofs/home_order.bend as O
import ../../../shared/proofs/label_sorted.bend as S
import ./num_func.bend as F
import ../../../shared/proofs/registry.bend as G
import ./num_edit.bend as E
import ./num_mem.bend as Me
import ./num_moving.bend as V
import ./num_state.bend as St
import ./num_pages.bend as P
import ../../../../Shared/tree.bend as Tr
import ../../../shared/parts.bend as Pt
import ../../../shared/backend.bend as Be
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/proofs/turns.bend as Tu
import ../../../shared/proofs/home_map.bend as Hp

def Got() -> Data:
  Maybe<&2, Lk.Member>

def Get(+ms: Me.Members(), +h: Nt.Home) -> Got():
  Hm.Homes.get(Lk.Member, h, ms)

# the member of a home after its edit e, when it was m
def Then(e: Maybe<&2, Be.Edit<Ob.Obj>>, m: Got()) -> Got():
  match e:
    case None{}:
      m
    case Some{Be.Edit{_, _, p}}:
      Lk.Edit.member(p, m)

def Def(+h: Nt.Home) -> Data:
  {Tu.Home.is_def(h) == True{} : Bool}

# a home without an edit
def quiet(es: List<&2, Be.Edit<Ob.Obj>>, +ms: Me.Members(), +h: Nt.Home, +e: {Tu.Edited(Ob.Obj, es, h) == None{} : Maybe<&2, Be.Edit<Ob.Obj>>}) -> {Get(Lk.Edits.members(es, ms), h) == Get(ms, h) : Got()}:
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+i, +o, +p}, +rest}:
      +m = Hm.Homes.set(Lk.Member, i, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, i, ms)), ms)
      Equal.trans(Got(), Get(Lk.Edits.members(rest, m), h), Get(m, h), Get(ms, h), quiet(rest, m, h, Tu.none.r(Ob.Obj, Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Tu.Edited(Ob.Obj, rest, h), e)),
        Hp.get.other(Lk.Member, i, h, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, i, ms)), ms, Tu.none.l(Ob.Obj, Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Tu.Edited(Ob.Obj, rest, h), e)))

def then.if(t: Bool, +h: Nt.Home, +i: Nt.Home, +o: Maybe<&2, Ob.Obj>, +p: Maybe<&2, Ob.Obj>, +rest: List<&2, Be.Edit<Ob.Obj>>, +ms: Me.Members(), +et: {Cmp.is_eq(Hm.Home.cmp(h, i)) == t : Bool}, d: Def(h), q: {Tu.Edited(Ob.Obj, rest, i) == None{} : Maybe<&2, Be.Edit<Ob.Obj>>},
  ih: {Get(Lk.Edits.members(rest, Hm.Homes.set(Lk.Member, i, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, i, ms)), ms)), h) == Then(Tu.Edited(Ob.Obj, rest, h), Get(Hm.Homes.set(Lk.Member, i, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, i, ms)), ms), h)) : Got()}) ->
  {Get(Lk.Edits.members(rest, Hm.Homes.set(Lk.Member, i, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, i, ms)), ms)), h) == Then(Tu.Edited.if(Ob.Obj, t, Be.Edit{i, o, p}, Tu.Edited(Ob.Obj, rest, h)), Get(ms, h)) : Got()}:
  match t:
    case True{}:
      +hi = O.home.eq(h, i, Wo.is_eq.cmp(Hm.Home.cmp(h, i), et))
      %hi : {Get(Lk.Edits.members(rest, Hm.Homes.set(Lk.Member, _, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, _, ms)), ms)), h) == Lk.Edit.member(p, Get(ms, h)) : Got()}
      +m = Hm.Homes.set(Lk.Member, h, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, h, ms)), ms)
      Equal.trans(Got(), Get(Lk.Edits.members(rest, m), h), Get(m, h), Lk.Edit.member(p, Get(ms, h)), quiet(rest, m, h, (%Equal.sym(Nt.Home, h, i, hi) : {Tu.Edited(Ob.Obj, rest, _) == None{} : Maybe<&2, Be.Edit<Ob.Obj>>}; q)),
        Hp.get.set(Lk.Member, h, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, h, ms)), ms, d))
    case False{}:
      %Hp.get.other(Lk.Member, i, h, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, i, ms)), ms, et) :
        {Get(Lk.Edits.members(rest, Hm.Homes.set(Lk.Member, i, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, i, ms)), ms)), h) == Then(Tu.Edited(Ob.Obj, rest, h), _) : Got()}
      ih

# FACT: the member of a home after the edits
def edited(es: List<&2, Be.Edit<Ob.Obj>>, -g: G.Reg(Ob.Obj), +ms: Me.Members(), +h: Nt.Home, +d: Def(h), f: Tu.Fair(Ob.Obj, es, g)) -> {Get(Lk.Edits.members(es, ms), h) == Then(Tu.Edited(Ob.Obj, es, h), Get(ms, h)) : Got()}:
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+i, +o, +p}, +rest}:
      (_, f1) = f
      (_, f2) = f1
      (q, more) = f2
      then.if(Cmp.is_eq(Hm.Home.cmp(h, i)), h, i, o, p, rest, ms, {==}, d, q, edited(rest, g, Hm.Homes.set(Lk.Member, i, Lk.Edit.member(p, Hm.Homes.get(Lk.Member, i, ms)), ms), h, d, more))

# Numbers that go
# ---------------

# the functions fs without a number
def Zeros(fs: F.Fns()) -> List<&2, Lk.Put>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Lk.Put{f, 0}, Zeros(rest)}

def zeros(fs: F.Fns(), +ms: Me.Members()) -> {Lk.Members.zero(fs, ms) == Lk.Members.numbers(Zeros(fs), ms) : Me.Members()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      zeros(rest, Lk.Members.number(Lk.Put{f, 0}, ms))

def Fine(fs: F.Fns()) -> Data:
  S.All(Lk.Func, fs, f => Me.Fine(f))

def zeros.fine(fs: F.Fns(), h: Fine(fs)) -> Me.Fines(Zeros(fs)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (hf, hr) = h
      (hf, zeros.fine(rest, hr))

def At0(m: E.One()) -> Maybe<&2, U32>:
  match m:
    case Some{_}:
      Some{0}
    case None{}:
      None{}

def at0.first(m: E.One(), c: Cmp, +f: Lk.Func) -> {E.First(U32, At0(m), Me.At(Cmp.is_eq(c), 0)) == At0(E.First(Lk.Func, m, S.At(Lk.Func, c, Some{f}, None{}))) : Maybe<&2, U32>}:
  match m c:
    case Some{_} _:
      {==}
    case None{} LT{}:
      {==}
    case None{} EQ{}:
      {==}
    case None{} GT{}:
      {==}

def zeros.last(fs: F.Fns(), +z: Lk.Func) -> {Me.Last(Zeros(fs), z) == At0(E.In(fs, z)) : Maybe<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %Equal.sym(Maybe<&2, U32>, Me.Last(Zeros(rest), z), At0(E.In(rest, z)), zeros.last(rest, z)) : {E.First(U32, _, Me.At(Cmp.is_eq(Lk.Func.cmp(z, f)), 0)) == At0(E.First(Lk.Func, E.In(rest, z), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}))) : Maybe<&2, U32>}
      at0.first(E.In(rest, z), Lk.Func.cmp(z, f), f)

# The functions that go have numbers that fit
# -------------------------------------------

def Small(+g: G.Reg(Ob.Obj)) -> Data:
  {N.fits(Nu.n27(), St.Count(g)) == True{} : Bool}

def count.if(c: Cmp, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(Ob.Obj), +h: Nt.Home, ih: {Nat.is_le(Lk.Maybe.count(G.Get(Ob.Obj, rest, h)), St.Count(rest)) == True{} : Bool}) ->
  {Nat.is_le(Lk.Maybe.count(G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, o}, u => G.Find(Ob.Obj, rest, h)))), Nat.add(Lk.Obj.count(o), St.Count(rest))) == True{} : Bool}:
  match c:
    case LT{}:
      K.le.of_zero(Nat.add(Lk.Obj.count(o), St.Count(rest)))
    case EQ{}:
      K.le.add(Lk.Obj.count(o), St.Count(rest))
    case GT{}:
      K.le.trans(Lk.Maybe.count(G.Get(Ob.Obj, rest, h)), St.Count(rest), Nat.add(Lk.Obj.count(o), St.Count(rest)), ih, K.le.right(Lk.Obj.count(o), St.Count(rest)))

# a home has no more functions than the program
def count.le(g: G.Reg(Ob.Obj), +h: Nt.Home) -> {Nat.is_le(Lk.Maybe.count(G.Get(Ob.Obj, g, h)), St.Count(g)) == True{} : Bool}:
  match g:
    case Nil{}:
      {==}
    case Con{Pt.Part{+i, +o}, +rest}:
      count.if(Hm.Home.cmp(h, i), i, o, rest, h, count.le(rest, h))

def fns.fine(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), +hb: {N.fits(Nu.n32(), Nat.add(n, List.length(&2, Ob.Body, bs))) == True{} : Bool}, hr: Fine(r)) -> Fine(F.Fns.of(bs, h, n, r)):
  match bs:
    case Nil{}:
      hr
    case Con{+b, +rest}:
      +hc = {(%K.add.succ(n, List.length(&2, Ob.Body, rest)) : {N.fits(Nu.n32(), _) == True{} : Bool}; hb) : {N.fits(Nu.n32(), 1n+Nat.add(n, List.length(&2, Ob.Body, rest))) == True{} : Bool}}
      ((F.own(h, n, b), N.fits.pred(Nu.n32(), n, N.fits.le(Nu.n32(), 1n+n, 1n+Nat.add(n, List.length(&2, Ob.Body, rest)), K.le.add(n, List.length(&2, Ob.Body, rest)), hc))), fns.fine(rest, h, 1n+n, r, hc, hr))

def funcs.fine(p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +r: F.Fns(), hb: {N.fits(Nu.n32(), Lk.Maybe.count(p)) == True{} : Bool}, hr: Fine(r)) -> Fine(Lk.Maybe.funcs(h, p, r)):
  match p:
    case Some{+o}:
      %Equal.sym(F.Fns(), Lk.Home.funcs(h, o, r), F.Fns.of(Lk.Obj.bodies(o), h, 0n, r), F.home.funcs(h, o, r)) : Fine(_)
      fns.fine(Lk.Obj.bodies(o), h, 0n, r, (%Equal.sym(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Lk.Obj.count(o), E.count.len(o)) : {N.fits(Nu.n32(), _) == True{} : Bool}; hb), hr)
    case None{}:
      hr

def from.if(b: Bool, +f: Lk.Func, +r: F.Fns(), hf: Me.Fine(f), hr: Fine(r)) -> Fine(Lk.Funcs.from.if(b, f, r)):
  match b:
    case True{}:
      hr
    case False{}:
      (hf, hr)

def from.fine(fs: F.Fns(), +n: Nat, h: Fine(fs)) -> Fine(Lk.Funcs.from(fs, n)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (hf, hr) = h
      from.if(Nat.is_lt(Lk.Func.number(f), n), f, Lk.Funcs.from(rest, n), hf, from.fine(rest, n, hr))

def cuts.if(b: Bool, +h: Nt.Home, +o: Maybe<&2, Ob.Obj>, +n: Nat, +r: F.Fns(), hb: {N.fits(Nu.n32(), Lk.Maybe.count(o)) == True{} : Bool}, +hr: Fine(r)) -> Fine(Lk.Edits.cuts.if(b, h, o, n, r)):
  match b:
    case True{}:
      hr
    case False{}:
      V.append.all(Lk.Funcs.from(Lk.Maybe.funcs(h, o, Nil{}), n), r, f => Me.Fine(f), from.fine(Lk.Maybe.funcs(h, o, Nil{}), n, funcs.fine(o, h, Nil{}, hb, Unit{})), hr)

# FACT: the functions that go have numbers that fit
def cuts.fine(es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +s: Small(g), f: Tu.Fair(Ob.Obj, es, g)) -> Fine(Lk.Edits.cuts(es)):
  match es:
    case Nil{}:
      Unit{}
    case Con{Be.Edit{+h, +o, +p}, +rest}:
      (_, f1) = f
      (old, f2) = f1
      (_, more) = f2
      cuts.if(Nat.is_le(Lk.Maybe.count(o), Lk.Maybe.count(p)), h, o, Lk.Maybe.count(p), Lk.Edits.cuts(rest),
        (%old : {N.fits(Nu.n32(), Lk.Maybe.count(_)) == True{} : Bool}; N.fits.le(Nu.n32(), Lk.Maybe.count(G.Get(Ob.Obj, g, h)), St.Count(g), count.le(g, h), N.fits.more(Nu.n27(), 5n, St.Count(g), s))), cuts.fine(rest, g, s, more))

# The members of the program after the edits
# ------------------------------------------

def Now(+es: List<&2, Be.Edit<Ob.Obj>>, +ms: Me.Members()) -> Me.Members():
  Lk.Members.zero(Lk.Edits.cuts(es), Lk.Edits.members(es, ms))

# the object of a home after its edit e
def Next(e: Maybe<&2, Be.Edit<Ob.Obj>>, m: Maybe<&2, Ob.Obj>) -> Maybe<&2, Ob.Obj>:
  match e:
    case None{}:
      m
    case Some{Be.Edit{_, _, p}}:
      p

def then.obj(e: Maybe<&2, Be.Edit<Ob.Obj>>, m: Got()) -> {Lk.Member.obj(Then(e, m)) == Next(e, Lk.Member.obj(m)) : Maybe<&2, Ob.Obj>}:
  match e:
    case None{}:
      {==}
    case Some{Be.Edit{_, _, Some{_}}}:
      {==}
    case Some{Be.Edit{_, _, None{}}}:
      {==}

def next.is(e: Maybe<&2, Be.Edit<Ob.Obj>>, +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c0: Ob.Body, s: E.Says(es, g, h, u, c0, e)) -> {Next(e, G.Get(Ob.Obj, g, h)) == G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)) : Maybe<&2, Ob.Obj>}:
  match e:
    case None{}:
      (_, s1) = s
      (_, a) = s1
      Equal.sym(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), G.Get(Ob.Obj, g, h), a)
    case Some{Be.Edit{_, +o, +p}}:
      (_, s1) = s
      (_, s2) = s1
      (a, _) = s2
      Equal.sym(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), p, a)

def zero.obj(+es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +ms: Me.Members(), +h: Nt.Home, +d: Def(h), +s: Small(g), +f: Tu.Fair(Ob.Obj, es, g)) -> {Me.Its(Now(es, ms), h) == Me.Its(Lk.Edits.members(es, ms), h) : Maybe<&2, Ob.Obj>}:
  %Equal.sym(Me.Members(), Now(es, ms), Lk.Members.numbers(Zeros(Lk.Edits.cuts(es)), Lk.Edits.members(es, ms)), zeros(Lk.Edits.cuts(es), Lk.Edits.members(es, ms))) : {Me.Its(_, h) == Me.Its(Lk.Edits.members(es, ms), h) : Maybe<&2, Ob.Obj>}
  Me.numbers.obj(Zeros(Lk.Edits.cuts(es)), Lk.Edits.members(es, ms), h, d, zeros.fine(Lk.Edits.cuts(es), cuts.fine(es, g, s, f)))

# FACT: each home has the object that it has after the edits
def old.obj(+es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +ms: Me.Members(), +h: Nt.Home, +d: Def(h), +gi: G.Is(Ob.Obj, g), +s: Small(g), +f: Tu.Fair(Ob.Obj, es, g), o: {Me.Its(ms, h) == G.Get(Ob.Obj, g, h) : Maybe<&2, Ob.Obj>}) -> {Me.Its(Now(es, ms), h) == G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h) : Maybe<&2, Ob.Obj>}:
  +e = Tu.Edited(Ob.Obj, es, h)
  Equal.trans(Maybe<&2, Ob.Obj>, Me.Its(Now(es, ms), h), Me.Its(Lk.Edits.members(es, ms), h), G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), zero.obj(es, g, ms, h, d, s, f),
    (%Equal.sym(Got(), Get(Lk.Edits.members(es, ms), h), Then(e, Get(ms, h)), edited(es, g, ms, h, d, f)) : {Lk.Member.obj(_) == G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h) : Maybe<&2, Ob.Obj>};
     Equal.trans(Maybe<&2, Ob.Obj>, Lk.Member.obj(Then(e, Get(ms, h))), Next(e, Me.Its(ms, h)), G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), then.obj(e, Get(ms, h)),
       (%Equal.sym(Maybe<&2, Ob.Obj>, Me.Its(ms, h), G.Get(Ob.Obj, g, h), o) : {Next(e, _) == G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h) : Maybe<&2, Ob.Obj>};
        Equal.trans(Maybe<&2, Ob.Obj>, Next(e, G.Get(Ob.Obj, g, h)), G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), next.is(e, es, g, h, 0n, Ob.Body.filler(), E.says(es, g, h, 0n, Ob.Body.filler(), f)),
          Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), G.edits.get(Ob.Obj, es, g, h, gi)))))))

# The numbers after the edits
# ---------------------------

def Num(+ms: Me.Members(), +h: Nt.Home, +u: Nat) -> U32:
  Me.Num(ms, h, u)

def Fits(+u: Nat) -> Data:
  {N.fits(Nu.n32(), u) == True{} : Bool}

def zero.num(+es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +ms: Me.Members(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +d: Def(h), +hu: Fits(u), +s: Small(g), +f: Tu.Fair(Ob.Obj, es, g)) ->
  {Num(Now(es, ms), h, u) == Me.Got(Lk.Member.obj(Then(Tu.Edited(Ob.Obj, es, h), Get(ms, h))), At0(E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0))), Ob.Fns.at(Lk.Member.fns(Then(Tu.Edited(Ob.Obj, es, h), Get(ms, h))), u)) : U32}:
  %edited(es, g, ms, h, d, f) : {Num(Now(es, ms), h, u) == Me.Got(Lk.Member.obj(_), At0(E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0))), Ob.Fns.at(Lk.Member.fns(_), u)) : U32}
  %zeros.last(Lk.Edits.cuts(es), F.Fn(h, u, c0)) : {Num(Now(es, ms), h, u) == Me.Got(Me.Its(Lk.Edits.members(es, ms), h), _, Num(Lk.Edits.members(es, ms), h, u)) : U32}
  %Equal.sym(Me.Members(), Now(es, ms), Lk.Members.numbers(Zeros(Lk.Edits.cuts(es)), Lk.Edits.members(es, ms)), zeros(Lk.Edits.cuts(es), Lk.Edits.members(es, ms))) :
    {Num(_, h, u) == Me.Got(Me.Its(Lk.Edits.members(es, ms), h), Me.Last(Zeros(Lk.Edits.cuts(es)), F.Fn(h, u, c0)), Num(Lk.Edits.members(es, ms), h, u)) : U32}
  Me.numbers.num(Zeros(Lk.Edits.cuts(es)), Lk.Edits.members(es, ms), h, u, c0, d, hu, zeros.fine(Lk.Edits.cuts(es), cuts.fine(es, g, s, f)))

def Is(m: E.One()) -> Data:
  {V.Is.some(m) == True{} : Bool}

# the function u of an object is there only when it is less than how many there are
def of.lt(b: Bool, +p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, eb: {Nat.is_lt(u, Lk.Maybe.count(p)) == b : Bool}, i: Is(E.Of(p, h, u))) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      (%E.of.past(p, h, u, K.lt.not(u, Lk.Maybe.count(p), eb)) : {V.Is.some(_) == True{} : Bool}; i)

def stays.if(e: Maybe<&2, Be.Edit<Ob.Obj>>, +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +m: Got(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, s: E.Says(es, g, h, u, c0, e), +i: Is(E.Of(Next(e, G.Get(Ob.Obj, g, h)), h, u))) ->
  {Me.Got(Lk.Member.obj(Then(e, m)), At0(E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0))), Ob.Fns.at(Lk.Member.fns(Then(e, m)), u)) == Ob.Fns.at(Lk.Member.fns(m), u) : U32}:
  match e:
    case None{}:
      (_, s1) = s
      (ct, _) = s1
      %Equal.sym(E.One(), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), None{}, ct) : {Me.Got(Lk.Member.obj(m), At0(_), Ob.Fns.at(Lk.Member.fns(m), u)) == Ob.Fns.at(Lk.Member.fns(m), u) : U32}
      Me.got.none(Lk.Member.obj(m), Ob.Fns.at(Lk.Member.fns(m), u))
    case Some{Be.Edit{_, _, None{}}}:
      K.ff({Ob.Fns.at(Tr.Tree.none{}, u) == Ob.Fns.at(Lk.Member.fns(m), u) : U32}, i)
    case Some{Be.Edit{_, +o, Some{+q}}}:
      (_, s1) = s
      (ct, _) = s1
      %Equal.sym(E.One(), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.Late(Nat.is_lt(u, Lk.Obj.count(q)), E.Of(o, h, u)), ct) : {Maybe.default(&2, U32, At0(_), Ob.Fns.at(Lk.Member.fns(m), u)) == Ob.Fns.at(Lk.Member.fns(m), u) : U32}
      %Equal.sym(Bool, Nat.is_lt(u, Lk.Obj.count(q)), True{}, of.lt(Nat.is_lt(u, Lk.Obj.count(q)), Some{q}, h, u, {==}, i)) : {Maybe.default(&2, U32, At0(E.Late(_, E.Of(o, h, u))), Ob.Fns.at(Lk.Member.fns(m), u)) == Ob.Fns.at(Lk.Member.fns(m), u) : U32}
      {==}

def fun.next(+es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +gi: G.Is(Ob.Obj, g), f: Tu.Fair(Ob.Obj, es, g)) -> {St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u) == E.Of(Next(Tu.Edited(Ob.Obj, es, h), G.Get(Ob.Obj, g, h)), h, u) : E.One()}:
  %Equal.sym(Maybe<&2, Ob.Obj>, Next(Tu.Edited(Ob.Obj, es, h), G.Get(Ob.Obj, g, h)), G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), next.is(Tu.Edited(Ob.Obj, es, h), es, g, h, u, c0, E.says(es, g, h, u, c0, f))) : {St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u) == E.Of(_, h, u) : E.One()}
  %Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), G.edits.get(Ob.Obj, es, g, h, gi)) : {E.Of(_, h, u) == E.Of(G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), h, u) : E.One()}
  {==}

# FACT: a function that is still there has the number that it had
def old.stays(+es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +ms: Me.Members(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +d: Def(h), +hu: Fits(u), +gi: G.Is(Ob.Obj, g), +s: Small(g), +f: Tu.Fair(Ob.Obj, es, g), +i: Is(St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u))) ->
  {Num(Now(es, ms), h, u) == Num(ms, h, u) : U32}:
  Equal.trans(U32, Num(Now(es, ms), h, u), Me.Got(Lk.Member.obj(Then(Tu.Edited(Ob.Obj, es, h), Get(ms, h))), At0(E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0))), Ob.Fns.at(Lk.Member.fns(Then(Tu.Edited(Ob.Obj, es, h), Get(ms, h))), u)), Num(ms, h, u),
    zero.num(es, g, ms, h, u, c0, d, hu, s, f),
    stays.if(Tu.Edited(Ob.Obj, es, h), es, g, Get(ms, h), h, u, c0, E.says(es, g, h, u, c0, f), (%fun.next(es, g, h, u, c0, gi, f) : Is(_); i)))

def goes.last(m: E.One(), +n: U32, o: {m == None{} : E.One()} -> {n == 0 : U32}) -> {Maybe.default(&2, U32, At0(m), n) == 0 : U32}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      o({==})

def goes.if(e: Maybe<&2, Be.Edit<Ob.Obj>>, +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +m: Got(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, s: E.Says(es, g, h, u, c0, e), +i: {E.Of(Next(e, G.Get(Ob.Obj, g, h)), h, u) == None{} : E.One()}, o: {St.Fun(g, h, u) == None{} : E.One()} -> {Ob.Fns.at(Lk.Member.fns(m), u) == 0 : U32}) ->
  {Me.Got(Lk.Member.obj(Then(e, m)), At0(E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0))), Ob.Fns.at(Lk.Member.fns(Then(e, m)), u)) == 0 : U32}:
  match e:
    case None{}:
      (_, s1) = s
      (ct, _) = s1
      %Equal.sym(E.One(), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), None{}, ct) : {Me.Got(Lk.Member.obj(m), At0(_), Ob.Fns.at(Lk.Member.fns(m), u)) == 0 : U32}
      Equal.trans(U32, Me.Got(Lk.Member.obj(m), None{}, Ob.Fns.at(Lk.Member.fns(m), u)), Ob.Fns.at(Lk.Member.fns(m), u), 0, Me.got.none(Lk.Member.obj(m), Ob.Fns.at(Lk.Member.fns(m), u)), o(i))
    case Some{Be.Edit{_, _, None{}}}:
      {==}
    case Some{Be.Edit{_, +o0, Some{+q}}}:
      (_, s1) = s
      (ct, s2) = s1
      (_, old) = s2
      %Equal.sym(E.One(), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.Late(Nat.is_lt(u, Lk.Obj.count(q)), E.Of(o0, h, u)), ct) : {Maybe.default(&2, U32, At0(_), Ob.Fns.at(Lk.Member.fns(m), u)) == 0 : U32}
      %Equal.sym(E.One(), E.Late(Nat.is_lt(u, Lk.Obj.count(q)), E.Of(o0, h, u)), E.Of(o0, h, u), P.late.all(Nat.is_lt(u, Lk.Obj.count(q)), Some{q}, h, u, E.Of(o0, h, u), {==}, i)) : {Maybe.default(&2, U32, At0(_), Ob.Fns.at(Lk.Member.fns(m), u)) == 0 : U32}
      goes.last(E.Of(o0, h, u), Ob.Fns.at(Lk.Member.fns(m), u), e => o((%Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, g, h), o0, old) : {E.Of(_, h, u) == None{} : E.One()}; e)))

# FACT: a function that is not there has no number
def old.goes(+es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +ms: Me.Members(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +d: Def(h), +hu: Fits(u), +gi: G.Is(Ob.Obj, g), +s: Small(g), +f: Tu.Fair(Ob.Obj, es, g), +i: {St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u) == None{} : E.One()},
  o: {St.Fun(g, h, u) == None{} : E.One()} -> {Num(ms, h, u) == 0 : U32}) -> {Num(Now(es, ms), h, u) == 0 : U32}:
  Equal.trans(U32, Num(Now(es, ms), h, u), Me.Got(Lk.Member.obj(Then(Tu.Edited(Ob.Obj, es, h), Get(ms, h))), At0(E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0))), Ob.Fns.at(Lk.Member.fns(Then(Tu.Edited(Ob.Obj, es, h), Get(ms, h))), u)), 0,
    zero.num(es, g, ms, h, u, c0, d, hu, s, f),
    goes.if(Tu.Edited(Ob.Obj, es, h), es, g, Get(ms, h), h, u, c0, E.says(es, g, h, u, c0, f), (%fun.next(es, g, h, u, c0, gi, f) : {_ == None{} : E.One()}; i), o))
