import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_jumps.bend as J
import ./lanes_now.bend as N
import ./lanes_shows_task.bend as Ta
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw

# The last entry is given, when the variable Phase is 1
# =====================================================
#
# LEMMA given: Join.given of ./lanes_now.bend, for a lane that tracks its task (Tracks of ./lanes_jumps.bend) and sees that the phase of its last entry is 1.

def Es() -> Data:
  List<&2, S.Entry>

def Vs() -> Data:
  List<&2, U32>

# the word of the phase of the last entry is 1. i: the place of the first entry
def Ph(es: Es(), +v: Mm.Buffers, +two: Nat, +i: U32) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{_, Nil{}}:
      S.Link.is(v, two, U32.inc(i), 1)
    case Con{_, Con{b, rest}}:
      Ph(Con{b, rest}, v, two, U32.add(i, 2))

# the same for n entries, with the own work, by its number
def Wd(n: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(p))), 1)

def has.same(+vs: Vs(), +i: U32, +a: U32, +b: U32, +x: S.Vars.has(vs, i, a), +y: S.Vars.has(vs, i, b)) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Me.At(U32, vs, i, 0), Some{b}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{a}, x), y))

def no.phase(-A: Data, +vs: Vs(), +z: S.Vars.has(vs, G.Phase(), 0), +ph: S.Vars.has(vs, G.Phase(), 1)) -> A:
  K.ft(A, (%has.same(vs, G.Phase(), 0, 1, z, ph) : {True{} == U32.is_eq(0, _) : Bool}; {==}))

def word(n: Nat, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +two: Nat, +s: S.Space, h: J.Last(n, k, vs, v, two, s), +ph: S.Vars.has(vs, G.Phase(), 1)) -> Wd(n, v, two):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{_, Tuple{_, Tuple{_, Inl{Tuple{_, Tuple{+f, Tuple{+a, +b}}}}}}}:
      (%has.same(vs, G.Phase(), f, 1, b, ph) : S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(p))), _); a)
    case 1n+(+p) Tuple{_, Tuple{_, Tuple{_, Inr{Tuple{_, +z}}}}}:
      no.phase(Wd(1n+p, v, two), vs, z, ph)

def all.in(n: Nat, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +two: Nat, +s: S.Space, h: J.Last(n, k, vs, v, two, s), +ph: S.Vars.has(vs, G.Phase(), 1)) -> {n == k : Nat}:
  match n h:
    case 0n Tuple{_, +z}:
      no.phase({0n == k : Nat}, vs, z, ph)
    case 1n+(+p) Tuple{_, Tuple{_, Tuple{_, Inl{Tuple{+e, _}}}}}:
      K.eq.nat(1n+p, k, e)
    case 1n+(+p) Tuple{_, Tuple{_, Tuple{_, Inr{Tuple{_, +z}}}}}:
      no.phase({1n+p == k : Nat}, vs, z, ph)

# a lane has eight entries or fewer
def places(own: Maybe<&2, S.Own>, es: Es(), +v: Mm.Buffers, +two: Nat, h8: Gc.Le(J.Offered(own, es), 8n), h: Wd(J.Offered(own, es), v, two)) -> Ph(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))):
  match own es h8 h:
    case None{} Nil{} _ h:
      Unit{}
    case None{} Con{_, Nil{}} _ h:
      h
    case None{} Con{_, Con{_, Nil{}}} _ h:
      h
    case None{} Con{_, Con{_, Con{_, Nil{}}}} _ h:
      h
    case None{} Con{_, Con{_, Con{_, Con{_, Nil{}}}}} _ h:
      h
    case None{} Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}} _ h:
      h
    case None{} Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}} _ h:
      h
    case None{} Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}} _ h:
      h
    case None{} Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}} _ h:
      h
    case None{} Con{+e1, Con{+e2, Con{+e3, Con{+e4, Con{+e5, Con{+e6, Con{+e7, Con{+e8, Con{+e9, +rest}}}}}}}}} h8 _:
      K.ff(Ph(Con{e1, Con{e2, Con{e3, Con{e4, Con{e5, Con{e6, Con{e7, Con{e8, Con{e9, rest}}}}}}}}}, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(None{}))))), h8)
    case Some{_} Nil{} _ h:
      Unit{}
    case Some{_} Con{_, Nil{}} _ h:
      h
    case Some{_} Con{_, Con{_, Nil{}}} _ h:
      h
    case Some{_} Con{_, Con{_, Con{_, Nil{}}}} _ h:
      h
    case Some{_} Con{_, Con{_, Con{_, Con{_, Nil{}}}}} _ h:
      h
    case Some{_} Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}} _ h:
      h
    case Some{_} Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}} _ h:
      h
    case Some{_} Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}} _ h:
      h
    case Some{+o} Con{+e1, Con{+e2, Con{+e3, Con{+e4, Con{+e5, Con{+e6, Con{+e7, Con{+e8, +rest}}}}}}}} h8 _:
      K.ff(Ph(Con{e1, Con{e2, Con{e3, Con{e4, Con{e5, Con{e6, Con{e7, Con{e8, rest}}}}}}}}, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(Some{o}))))), h8)

def one(p: S.Phase, +x: {S.Phase.number(p) == 1 : U32}) -> {p == S.Phase.given{} : S.Phase}:
  match p:
    case S.Phase.given{}:
      {==}
    case S.Phase.open{}:
      K.ft({S.Phase.open{} == S.Phase.given{} : S.Phase}, (%x : {True{} == U32.is_eq(0, _) : Bool}; {==}))
    case S.Phase.self{+r}:
      K.ft({S.Phase.self{r} == S.Phase.given{} : S.Phase}, (%x : {True{} == U32.is_eq(2, _) : Bool}; {==}))

def entry(e: S.Entry, +v: Mm.Buffers, +two: Nat, +i: U32, h: S.Offers.at([e], v, two, i), +x: S.Link.is(v, two, U32.inc(i), 1)) -> {N.Entry.phase(e) == S.Phase.given{} : S.Phase}:
  match e h:
    case S.Entry{_, _, +p, _} Tuple{Tuple{_, +a}, _}:
      one(p, K.some.inj(U32, S.Phase.number(p), 1, Equal.trans(Maybe<&2, U32>, Some{S.Phase.number(p)}, S.Link(v, two, U32.inc(i)), Some{1}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, U32.inc(i)), Some{S.Phase.number(p)}, a), x)))
    case S.Entry.closed{_, _} Tuple{Tuple{_, +a}, _}:
      K.ft({S.Phase.open{} == S.Phase.given{} : S.Phase}, (%K.some.inj(U32, 4, 1, Equal.trans(Maybe<&2, U32>, Some{4}, S.Link(v, two, U32.inc(i)), Some{1}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, U32.inc(i)), Some{4}, a), x)) : {True{} == U32.is_eq(4, _) : Bool}; {==}))

def off.one(b: S.Entry, +rest: Es(), +v: Mm.Buffers, +two: Nat, +i: U32, h: S.Offers.at(Con{b, rest}, v, two, i)) -> S.Offers.at([b], v, two, i):
  match b h:
    case S.Entry{_, _, _, _} Tuple{a, _}:
      (a, Unit{})
    case S.Entry.closed{_, _} Tuple{a, _}:
      (a, Unit{})

def off.rest(b: S.Entry, +rest: Es(), +v: Mm.Buffers, +two: Nat, +i: U32, h: S.Offers.at(Con{b, rest}, v, two, i)) -> S.Offers.at(rest, v, two, U32.add(i, 2)):
  match b h:
    case S.Entry{_, _, _, _} Tuple{_, a}:
      a
    case S.Entry.closed{_, _} Tuple{_, a}:
      a

def more(rest: Es(), +b: S.Entry, +d: S.Phase, +v: Mm.Buffers, +two: Nat, +i: U32, h: S.Offers.at(Con{b, rest}, v, two, i), x: Ph(Con{b, rest}, v, two, i)) -> {N.Entries.phase(Con{b, rest}, d) == S.Phase.given{} : S.Phase}:
  match rest h x:
    case Nil{} h +x:
      entry(b, v, two, i, h, x)
    case Con{+b2, +rest2} h x:
      more(rest2, b2, N.Entry.phase(b), v, two, U32.add(i, 2), off.rest(b, Con{b2, rest2}, v, two, i, h), x)

def phase(es: Es(), +v: Mm.Buffers, +two: Nat, +i: U32, h: S.Offers.at(es, v, two, i), x: Ph(es, v, two, i)) -> N.Last.given(es):
  match es h x:
    case Nil{} _ _:
      {==}
    case Con{+b, +rest} h x:
      more(rest, b, S.Phase.given{}, v, two, i, h, x)

def none(+o: Nat, +d: Nat, +s: Nat, +x: Nat, +h: Gc.Le(Nat.add(Nat.add(o, Nat.add(d, s)), x), Nat.add(o, d))) -> Gc.Le(x, 0n):
  +ts = {[Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{3n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}] : List<&2, Li.Two>}
  Li.le([o, d, s, x], ts, Li.E.v{3n}, Li.E.k{0n}, (h, Unit{}), {==})

def zero(n: Nat, h: Gc.Le(n, 0n)) -> {n == 0n : Nat}:
  match n h:
    case 0n _:
      {==}
    case 1n+(+p) h:
      K.ff({1n+p == 0n : Nat}, h)

# no frame is noted
def count(+own: Maybe<&2, S.Own>, +es: Es(), +ns: List<&2, S.Noted>, +k: Nat, +e: {J.Count(own, es, ns) == k : Nat}, h: J.Split(own, es, k)) -> {J.Count(own, es, ns) == J.Offered(own, es) : Nat}:
  (+ds, (+os, (+q, (_, (_, +kq))))) = h
  +o = S.Own.count(own)
  +x = List.length(&2, S.Noted, ns)
  +el = {Equal.trans(Nat, List.length(&2, S.Entry, es), List.length(&2, S.Entry, List.append(&2, S.Entry, ds, os)), Nat.add(Ta.Len(ds), Ta.Len(os)), Equal.cong(Es(), Nat, z => List.length(&2, S.Entry, z), es, List.append(&2, S.Entry, ds, os), q), Ta.len.app(ds, os)) : {List.length(&2, S.Entry, es) == Nat.add(Ta.Len(ds), Ta.Len(os)) : Nat}}
  +t = {Equal.trans(Nat, J.Count(own, es, ns), k, Nat.add(o, Ta.Len(ds)), e, kq) : {J.Count(own, es, ns) == Nat.add(o, Ta.Len(ds)) : Nat}}
  +z = {zero(x, none(o, Ta.Len(ds), Ta.Len(os), x, (%el : Gc.Le(Nat.add(Nat.add(o, _), x), Nat.add(o, Ta.Len(ds))); (%t : Gc.Le(J.Count(own, es, ns), _); K.le.refl(J.Count(own, es, ns)))))) : {x == 0n : Nat}}
  %Equal.sym(Nat, x, 0n, z) : {Nat.add(J.Offered(own, es), _) == J.Offered(own, es) : Nat}
  K.add.zero(J.Offered(own, es))

# LEMMA
def given(+own: Maybe<&2, S.Own>, +es: Es(), +ns: List<&2, S.Noted>, +enters: Bool, +vs: Vs(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, +h8: Gc.Le(J.Offered(own, es), 8n), +ph: S.Vars.has(vs, G.Phase(), 1), h: J.Tracks(own, es, ns, False{}, enters, vs, v, n, ms, two, cs, s)) -> N.Last.given(es):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{+k, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+sp, _}, _}}}}, Tuple{+l, Tuple{_, Tuple{+of, _}}}}}:
      +e = {all.in(J.Count(own, es, ns), k, vs, v, two, s, l, ph) : {J.Count(own, es, ns) == k : Nat}}
      phase(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), of, places(own, es, v, two, h8, (%count(own, es, ns, k, e, sp) : Wd(_, v, two); word(J.Count(own, es, ns), k, vs, v, two, s, l, ph))))
