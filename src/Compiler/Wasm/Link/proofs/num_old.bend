# Link: the members before the new numbers
# ========================================
#
# What a step makes of the members before it gives the new numbers: each home has the
# object that it has after the edits (old.obj); a function that is still there has its
# number (old.stays), and one that is not has none (old.goes).

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_mem.bend as Me
import ./num_moving.bend as V
import ./num_state.bend as St
import ./num_pages.bend as P
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/word.bend as W

def Got() -> Data:
  Maybe<&2, Lk.Member>

def Get(+ms: Me.Members(), +h: Nt.Home) -> Got():
  Lk.Homes.get(Lk.Member, h, ms)

# the member of a home after its edit e, when it was m
def Then(e: E.Edit(), m: Got()) -> Got():
  match e:
    case None{}:
      m
    case Some{Lk.Edit{_, _, p}}:
      Lk.Edit.member(p, m)

def Def(+h: Nt.Home) -> Data:
  K.Yes(E.Def.is(h))

# a home without an edit
def quiet(es: List<&2, Lk.Edit>, +ms: Me.Members(), +h: Nt.Home, +e: {E.Edited(es, h) == None{} : E.Edit()}) -> {Get(Lk.Edits.members(es, ms), h) == Get(ms, h) : Got()}:
  match es:
    case Nil{}:
      {==}
    case Con{Lk.Edit{+i, +o, +p}, +rest}:
      +t1 = Lk.Edit.member(p, Lk.Homes.get(Lk.Member, i, ms))
      +m = Lk.Homes.set(Lk.Member, i, t1, ms)
      %Me.get.other(Lk.Member, i, h, t1, ms, E.none.l(Cmp.is_eq(Lk.Home.cmp(h, i)), Lk.Edit{i, o, p}, E.Edited(rest, h), e)) : {Get(Lk.Edits.members(rest, m), h) == _ : Got()}
      quiet(rest, m, h, E.none.r(Cmp.is_eq(Lk.Home.cmp(h, i)), Lk.Edit{i, o, p}, E.Edited(rest, h), e))

# FACT: the member of a home after the edits
def edited(es: List<&2, Lk.Edit>, -g: G.Reg(), +ms: Me.Members(), +h: Nt.Home, +d: Def(h), f: E.Fair(es, g)) -> {Get(Lk.Edits.members(es, ms), h) == Then(E.Edited(es, h), Get(ms, h)) : Got()}:
  match es:
    case Nil{}:
      {==}
    case Con{Lk.Edit{+i, +o, +p}, +rest}:
      (_, f1) = f
      (_, f2) = f1
      (q, more) = f2
      +t3 = Lk.Edit.member(p, Lk.Homes.get(Lk.Member, h, ms))
      +t2 = Lk.Edit.member(p, Lk.Homes.get(Lk.Member, i, ms))
      +t1 = Lk.Homes.set(Lk.Member, i, t2, ms)
      By.bool.of(Cmp.is_eq(Lk.Home.cmp(h, i)), t => {Get(Lk.Edits.members(rest, t1), h) == Then(E.Edited.if(t, Lk.Edit{i, o, p}, E.Edited(rest, h)), Get(ms, h)) : Got()}, +et => (+hi = O.eq.cmp(h, i, et); %hi : {Get(Lk.Edits.members(rest, Lk.Homes.set(Lk.Member, _, Lk.Edit.member(p, Lk.Homes.get(Lk.Member, _, ms)), ms)), h) == Lk.Edit.member(p, Get(ms, h)) : Got()}; +m = Lk.Homes.set(Lk.Member, h, t3, ms); (%Me.get.set(Lk.Member, h, t3, ms, d) : {Get(Lk.Edits.members(rest, m), h) == _ : Got()}; quiet(rest, m, h, (%Equal.sym(Nt.Home, h, i, hi) : {E.Edited(rest, _) == None{} : E.Edit()}; q)))), et => (%Me.get.other(Lk.Member, i, h, t2, ms, et) : {Get(Lk.Edits.members(rest, t1), h) == Then(E.Edited(rest, h), _) : Got()}; edited(rest, g, t1, h, d, more)))

# Numbers that go
# ---------------

# the functions fs without a number
def Zeros(fs: F.Fns()) -> List<&2, Lk.Put>:
  match fs:
    case Nil{}:
      fs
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
    case Con{_, +rest}:
      (hf, hr) = h
      (hf, zeros.fine(rest, hr))

def At0(m: E.One()) -> Maybe<&2, U32>:
  match m:
    case Some{_}:
      Some{0}
    case None{}:
      m

def zeros.last(fs: F.Fns(), +z: Lk.Func) -> {Me.Last(Zeros(fs), z) == At0(E.In(fs, z)) : Maybe<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %Equal.sym(Maybe<&2, U32>, Me.Last(Zeros(rest), z), At0(E.In(rest, z)), zeros.last(rest, z)) : {E.First(U32, _, Me.At(Cmp.is_eq(Lk.Func.cmp(z, f)), 0)) == At0(E.First(Lk.Func, E.In(rest, z), S.at.cmp(z, f))) : Maybe<&2, U32>}
      {\{Some: _ => _ => {==}; \{None: \{LT: {==}; \{EQ: {==}; \{GT: {==}; \{}}}}; \{}}} : @m2: E.One() -> @c2: Cmp -> {E.First(U32, At0(m2), Me.At(Cmp.is_eq(c2), 0)) == At0(E.First(Lk.Func, m2, S.At(Lk.Func, c2, Some{f}, None{}))) : Maybe<&2, U32>}}(E.In(rest, z), Lk.Func.cmp(z, f))

# The functions that go have numbers that fit
# -------------------------------------------

def Small(+g: G.Reg()) -> Data:
  K.Yes(N.fits(27n, St.Count(g)))

# a home has no more functions than the program
def count.le(g: G.Reg(), +h: Nt.Home) -> K.Yes(Nat.is_le(Lk.Maybe.count(G.Get(g, h)), St.Count(g))):
  match g:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +o}, +rest}:
      By.cmp(Lk.Home.cmp(h, i), c => {Nat.is_le(Lk.Maybe.count(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h))))), St.add.Count(o, rest)) == True{} : Bool}, K.le.of_zero(St.add.Count(o, rest)), K.le.add(Lk.Obj.count(o), St.Count(rest)), K.le.trans(Lk.Maybe.count(G.Get(rest, h)), St.Count(rest), St.add.Count(o, rest), count.le(rest, h), (%K.add.comm(St.Count(rest), Lk.Obj.count(o)) : K.Yes(Nat.is_le(St.Count(rest), _)); K.le.add(St.Count(rest), Lk.Obj.count(o)))))

def fns.fine(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), +hb: K.Yes(N.fits(32n, Nat.add(n, List.length(&2, Ob.Body, bs)))), hr: Fine(r)) -> Fine(F.Fns.of(bs, h, n, r)):
  match bs:
    case Nil{}:
      hr
    case Con{+b, +rest}:
      +hc = {(%K.add.succ(n, List.length(&2, Ob.Body, rest)) : K.Yes(N.fits(32n, _)); hb) : K.Yes(N.fits(32n, 1n+Nat.add(n, List.length(&2, Ob.Body, rest))))}
      ((F.own(h, n, b), N.fits.le(32n, 1n+n, 1n+Nat.add(n, List.length(&2, Ob.Body, rest)), K.le.add(n, List.length(&2, Ob.Body, rest)), hc)), fns.fine(rest, h, 1n+n, r, hc, hr))

def from.fine(fs: F.Fns(), +n: Nat, h: Fine(fs)) -> Fine(Lk.Funcs.from(fs, n)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (hf, +hr) = h
      By.bool(Nat.is_lt(Lk.Func.number(f), n), b => Fine(Lk.Funcs.from.if(b, f, Lk.Funcs.from(rest, n))), from.fine(rest, n, hr), (hf, from.fine(rest, n, hr)))

# FACT: the functions that go have numbers that fit
def cuts.fine(es: List<&2, Lk.Edit>, +g: G.Reg(), +s: Small(g), f: E.Fair(es, g)) -> Fine(Lk.Edits.cuts(es)):
  match es:
    case Nil{}:
      Unit{}
    case Con{Lk.Edit{+h, +o, +p}, +rest}:
      (_, f1) = f
      (old, f2) = f1
      (_, more_c) = f2
      +more = {more_c : E.Fair(rest, g)}
      By.bool(Nat.is_le(Lk.Maybe.count(o), Lk.Maybe.count(p)), b => Fine(Lk.Edits.cuts.if(b, h, o, Lk.Maybe.count(p), Lk.Edits.cuts(rest))), cuts.fine(rest, g, s, more), V.append.all(Lk.Funcs.from(Lk.Maybe.funcs(h, o, Nil{}), Lk.Maybe.count(p)), Lk.Edits.cuts(rest), f3 => Me.Fine(f3), from.fine(Lk.Maybe.funcs(h, o, Nil{}), Lk.Maybe.count(p), {\{Some: +o2 => hb2 => (%Equal.sym(F.Fns(), Lk.Home.funcs(h, o2, Nil{}), F.Fns.of(Lk.Obj.bodies(o2), h, 0n, Nil{}), F.home.funcs(h, o2, Nil{})) : Fine(_); fns.fine(Lk.Obj.bodies(o2), h, 0n, Nil{}, (%Equal.sym(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(o2)), Lk.Obj.count(o2), E.count.len(o2)) : K.Yes(N.fits(32n, _)); hb2), Unit{})); \{None: hb2 => Unit{}; \{}}} : @p2: G.Obj() -> @hb2: K.Yes(N.fits(32n, Lk.Maybe.count(p2))) -> Fine(Lk.Maybe.funcs(h, p2, Nil{}))}(o, (%old : K.Yes(N.fits(32n, Lk.Maybe.count(_))); N.fits.le(32n, Lk.Maybe.count(G.Get(g, h)), St.Count(g), count.le(g, h), N.fits.more(27n, 5n, St.Count(g), s))))), cuts.fine(rest, g, s, more)))

# The members of the program after the edits
# ------------------------------------------

def Now(+es: List<&2, Lk.Edit>, +ms: Me.Members()) -> Me.Members():
  Lk.Members.zero(Lk.Edits.cuts(es), Lk.Edits.members(es, ms))

# the object of a home after its edit e
def Next(e: E.Edit(), m: G.Obj()) -> G.Obj():
  match e:
    case None{}:
      m
    case Some{Lk.Edit{_, _, p}}:
      p

def then.obj(e: E.Edit(), m: Got()) -> {Lk.Member.obj(Then(e, m)) == Next(e, Lk.Member.obj(m)) : G.Obj()}:
  match e:
    case None{}:
      {==}
    case Some{Lk.Edit{_, _, Some{_}}}:
      {==}
    case Some{Lk.Edit{_, _, None{}}}:
      {==}

def next.is(e: E.Edit(), +es: List<&2, Lk.Edit>, +g: G.Reg(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, s: E.Says(es, g, h, u, c0, e)) -> {Next(e, G.Get(g, h)) == G.After(es, h, G.Get(g, h)) : G.Obj()}:
  match e:
    case None{}:
      (_, s1) = s
      (_, a) = s1
      Equal.sym(G.Obj(), G.After(es, h, G.Get(g, h)), G.Get(g, h), a)
    case Some{Lk.Edit{_, _, +p}}:
      (_, s1) = s
      (_, s2) = s1
      (a, _) = s2
      Equal.sym(G.Obj(), G.After(es, h, G.Get(g, h)), p, a)

# FACT: each home has the object that it has after the edits
def old.obj(+es: List<&2, Lk.Edit>, +g: G.Reg(), +ms: Me.Members(), +h: Nt.Home, +d: Def(h), +gi: G.Is(g), +s: Small(g), +f: E.Fair(es, g), o: {Me.Its(ms, h) == G.Get(g, h) : G.Obj()}) -> {Me.Its(Now(es, ms), h) == G.Get(G.Reg.edits(es, g), h) : G.Obj()}:
  +t3 = Lk.Edits.cuts(es)
  -t2 = G.Get(G.Reg.edits(es, g), h)
  +t1 = Lk.Edits.members(es, ms)
  +e = E.Edited(es, h)
  Equal.trans(G.Obj(), Me.Its(Now(es, ms), h), Me.Its(t1, h), t2, (%Equal.sym(Me.Members(), Now(es, ms), Lk.Members.numbers(Zeros(t3), t1), zeros(t3, t1)) : {Me.Its(_, h) == Me.Its(t1, h) : G.Obj()}; Me.numbers.obj(Zeros(t3), t1, h, d, zeros.fine(t3, cuts.fine(es, g, s, f)))),
    (%Equal.sym(Got(), Get(t1, h), Then(e, Get(ms, h)), edited(es, g, ms, h, d, f)) : {Lk.Member.obj(_) == t2 : G.Obj()};
     Equal.trans(G.Obj(), Lk.Member.obj(Then(e, Get(ms, h))), Next(e, Me.Its(ms, h)), t2, then.obj(e, Get(ms, h)),
       (%Equal.sym(G.Obj(), Me.Its(ms, h), G.Get(g, h), o) : {Next(e, _) == t2 : G.Obj()};
        (%Equal.sym(G.Obj(), t2, G.After(es, h, G.Get(g, h)), G.edits.get(es, g, h, gi)) : {Next(e, G.Get(g, h)) == _ : G.Obj()}; next.is(e, es, g, h, 0n, Ob.Body.filler(), E.says(es, g, h, 0n, Ob.Body.filler(), f)))))))

# The numbers after the edits
# ---------------------------

def Num(+ms: Me.Members(), +h: Nt.Home, +u: Nat) -> U32:
  Me.Num(ms, h, u)

def Fits(+u: Nat) -> Data:
  K.Yes(N.fits(32n, 1n+u))

def Is(m: E.One()) -> Data:
  K.Yes(V.Is.some(m))

# the function u of an object is there only when it is less than how many there are
def of.lt(b: Bool, +p: G.Obj(), +h: Nt.Home, +u: Nat, eb: {Nat.is_lt(u, Lk.Maybe.count(p)) == b : Bool}, i: Is(E.Of(p, h, u))) -> K.Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      (%E.of.past(p, h, u, K.lt.not(u, Lk.Maybe.count(p), eb)) : K.Yes(V.Is.some(_)); i)

def stays.if(e: E.Edit(), +es: List<&2, Lk.Edit>, +g: G.Reg(), +m: Got(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, s: E.Says(es, g, h, u, c0, e), +i: Is(E.Of(Next(e, G.Get(g, h)), h, u))) ->
  {Me.Got(Lk.Member.obj(Then(e, m)), At0(E.in.cuts(es, h, u, c0)), Ob.Fns.at(Lk.Member.fns(Then(e, m)), u)) == Ob.Fns.at(Lk.Member.fns(m), u) : U32}:
  match e:
    case None{}:
      (_, s1) = s
      (ct, _) = s1
      -t1 = Ob.Fns.at(Lk.Member.fns(m), u)
      %Equal.sym(E.One(), E.in.cuts(es, h, u, c0), e, ct) : {Me.Got(Lk.Member.obj(m), At0(_), t1) == t1 : U32}
      Me.got.none(Lk.Member.obj(m), t1)
    case Some{Lk.Edit{_, _, None{}}}:
      K.ff({Ob.Fns.at(Ob.Fns.none{}, u) == Ob.Fns.at(Lk.Member.fns(m), u) : U32}, i)
    case Some{Lk.Edit{_, +o, Some{+q}}}:
      (_, s1) = s
      (ct, _) = s1
      -t2 = Ob.Fns.at(Lk.Member.fns(m), u)
      %Equal.sym(E.One(), E.in.cuts(es, h, u, c0), E.Late(Nat.is_lt(u, Lk.Obj.count(q)), E.Of(o, h, u)), ct) : {Maybe.default(&2, U32, At0(_), t2) == t2 : U32}
      %Equal.sym(Bool, Nat.is_lt(u, Lk.Obj.count(q)), True{}, of.lt(Nat.is_lt(u, Lk.Obj.count(q)), Some{q}, h, u, {==}, i)) : {Maybe.default(&2, U32, At0(E.Late(_, E.Of(o, h, u))), t2) == t2 : U32}
      {==}

def fun.next(+es: List<&2, Lk.Edit>, +g: G.Reg(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +gi: G.Is(g), f: E.Fair(es, g)) -> {St.Fun(G.Reg.edits(es, g), h, u) == E.Of(Next(E.Edited(es, h), G.Get(g, h)), h, u) : E.One()}:
  -t1 = G.After(es, h, G.Get(g, h))
  %Equal.sym(G.Obj(), Next(E.Edited(es, h), G.Get(g, h)), t1, next.is(E.Edited(es, h), es, g, h, u, c0, E.says(es, g, h, u, c0, f))) : {St.Fun(G.Reg.edits(es, g), h, u) == E.Of(_, h, u) : E.One()}
  %Equal.sym(G.Obj(), G.Get(G.Reg.edits(es, g), h), t1, G.edits.get(es, g, h, gi)) : {E.Of(_, h, u) == E.Of(t1, h, u) : E.One()}
  {==}

def goes.if(e: E.Edit(), +es: List<&2, Lk.Edit>, +g: G.Reg(), +m: Got(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, s: E.Says(es, g, h, u, c0, e), +i: {E.Of(Next(e, G.Get(g, h)), h, u) == None{} : E.One()}, o: {St.Fun(g, h, u) == None{} : E.One()} -> {Ob.Fns.at(Lk.Member.fns(m), u) == 0 : U32}) ->
  {Me.Got(Lk.Member.obj(Then(e, m)), At0(E.in.cuts(es, h, u, c0)), Ob.Fns.at(Lk.Member.fns(Then(e, m)), u)) == 0 : U32}:
  match e:
    case None{}:
      (_, s1) = s
      (ct, _) = s1
      -t1 = Ob.Fns.at(Lk.Member.fns(m), u)
      %Equal.sym(E.One(), E.in.cuts(es, h, u, c0), None{}, ct) : {Me.Got(Lk.Member.obj(m), At0(_), t1) == 0 : U32}
      %o(i) : {Me.Got(Lk.Member.obj(m), None{}, t1) == _ : U32}
      Me.got.none(Lk.Member.obj(m), t1)
    case Some{Lk.Edit{_, _, None{}}}:
      {==}
    case Some{Lk.Edit{_, +o0, Some{+q}}}:
      (_, s1) = s
      (ct, s2) = s1
      (_, old) = s2
      -t3 = E.Late(Nat.is_lt(u, Lk.Obj.count(q)), E.Of(o0, h, u))
      -t2 = Ob.Fns.at(Lk.Member.fns(m), u)
      %Equal.sym(E.One(), E.in.cuts(es, h, u, c0), t3, ct) : {Maybe.default(&2, U32, At0(_), t2) == 0 : U32}
      %Equal.sym(E.One(), t3, E.Of(o0, h, u), P.late.all(Nat.is_lt(u, Lk.Obj.count(q)), Some{q}, h, u, E.Of(o0, h, u), {==}, i)) : {Maybe.default(&2, U32, At0(_), t2) == 0 : U32}
      {\{Some: _ => o2 => {==}; \{None: o2 => o2({==}); \{}}} : @m2: E.One() -> @o2: ({m2 == None{} : E.One()} -> {t2 == 0 : U32}) -> {Maybe.default(&2, U32, At0(m2), t2) == 0 : U32}}(E.Of(o0, h, u), e => o((%Equal.sym(G.Obj(), G.Get(g, h), o0, old) : {E.Of(_, h, u) == None{} : E.One()}; e)))
