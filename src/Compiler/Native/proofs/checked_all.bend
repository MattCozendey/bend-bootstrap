import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./checked.bend as Ck
import ./passes.bend as Ps
import ./checked_passes.bend as Pc

# The run that allows everything
# ==============================
#
# FACT ins: with the rule Ck.Rule.all the checked run of ./checked.bend is the run of ../impl.bend. FACT passes: so a run that passes by a stop does it in the checked run too. FACT there: the function of a stop has a code.
# The first part is made from checked_same.bend of the track simwasm: there each case is `wrong, or the same`, here it is `the same`.

def All() -> Ck.Rule:
  Ck.Rule.all()

def Un(-A: Data, +x: Maybe<&2, A>, +y: Maybe<&2, A>) -> Data:
  {x == y : Maybe<&2, A>}

def Sub(+r: Nt.Res, +p: Nt.Res) -> Data:
  {r == p : Nt.Res}

def Mub(+r: Nt.Made, +p: Nt.Made) -> Data:
  {r == p : Nt.Made}

def le.zero(x: Nat) -> {Nat.is_le(0n, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+_:
      {==}

def ok(+x: Nat) -> {Ck.Ok(All(), x) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(0n, x), True{}, le.zero(x)) : {(_ && True{}) || False{} == True{} : Bool}
  {==}

def put(+x: Nat) -> {Ck.Put.ok(All(), x) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(0n, x), True{}, le.zero(x)) : {_ && True{} == True{} : Bool}
  {==}

def puts(n: Nat, +a: Nat) -> {Ck.Puts.ok(All(), a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.and.i(Ck.Put.ok(All(), Nat.add(p, a)), Ck.Puts.ok(All(), a, p), put(Nat.add(p, a)), puts(p, a))

def chain(-A: Data, -B: Data, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -F: Maybe<&2, A> -> Maybe<&2, B>, -G: Maybe<&2, A> -> Maybe<&2, B>, h: Un(A, x, y), z: {F(None{}) == None{} : Maybe<&2, B>}, k: Un(B, F(x), G(x))) -> Un(B, F(x), G(y)):
  %h : Un(B, F(x), G(_))
  k

def rchain(-A: Data, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -F: Maybe<&2, A> -> Nt.Res, -G: Maybe<&2, A> -> Nt.Res, h: Un(A, x, y), z: {F(None{}) == Nt.Res.wrong{} : Nt.Res}, k: Sub(F(x), G(x))) -> Sub(F(x), G(y)):
  %h : Sub(F(x), G(_))
  k

def both(-A: Data, -B: Data, -C: Data, -x: Maybe<&2, A>, -x2: Maybe<&2, A>, -y: Maybe<&2, B>, -y2: Maybe<&2, B>, -H: Maybe<&2, A> -> Maybe<&2, B> -> Maybe<&2, C>, hx: Un(A, x, x2), hy: Un(B, y, y2), z1: {H(None{}, y) == None{} : Maybe<&2, C>}, z2: {H(x, None{}) == None{} : Maybe<&2, C>}) -> Un(C, H(x, y), H(x2, y2)):
  chain(A, C, x, x2, a => H(a, y), a => H(a, y2), hx, z1, chain(B, C, y, y2, b => H(x, b), b => H(x, b), hy, z2, {==}))

# Expressions
# -----------

def load(+m: Ck.Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Un(Nt.Wd, Ck.Mem.load(All(), m, pages, w, i), Nt.Mem.load(m, pages, w, i)):
  %Equal.sym(Bool, Ck.Ok(All(), Ck.Adr(w, i)), True{}, ok(Ck.Adr(w, i))) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pages, w, i), None{}) == Nt.Mem.load(m, pages, w, i) : Maybe<&2, Nt.Wd>}
  {==}

def byte(+m: Ck.Words(), +pages: Nat, p: Nt.Place) -> Un(Nt.Wd, Ck.Mem.byte(All(), m, pages, p), Nt.Mem.byte(m, pages, p)):
  match p:
    case Nt.Place{+a, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Mem.load(All(), m, pages, Nt.Wd.adr{a}, 0n), Nt.Mem.load(m, pages, Nt.Wd.adr{a}, 0n), w => Nt.Raw.get(w, i), w => Nt.Raw.get(w, i), load(m, pages, Nt.Wd.adr{a}, 0n), {==}, {==})

def load.of(+m: Ck.Words(), +pages: Nat, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Un(Nt.Wd, Ck.Exp.load.run(All(), m, pages, w, i), Nt.Exp.load.run(m, pages, w, i)):
  match w:
    case Some{+x}:
      load(m, pages, x, i)
    case None{}:
      {==}

def field.if(ok: Bool, +m: Ck.Words(), +pages: Nat, w: Nt.Wd, +i: Nat) -> Un(Nt.Wd, Ck.Exp.field.if(All(), ok, m, pages, w, i), Nt.Exp.field.if(ok, m, pages, w, i)):
  match ok w:
    case False{} _:
      {==}
    case True{} Nt.Wd.ptr{+t, +d, +a, +u}:
      load(m, pages, Nt.Wd.ptr{t, d, a, u}, i)
    case True{} Nt.Wd.ctor{_}:
      {==}
    case True{} Nt.Wd.odd{_}:
      {==}
    case True{} Nt.Wd.lab{_}:
      {==}
    case True{} Nt.Wd.rfl{}:
      {==}
    case True{} Nt.Wd.opq{}:
      {==}
    case True{} Nt.Wd.nil{}:
      {==}
    case True{} Nt.Wd.nat{_}:
      {==}
    case True{} Nt.Wd.word{_, _}:
      {==}
    case True{} Nt.Wd.u32{_}:
      {==}
    case True{} Nt.Wd.fun{_}:
      {==}
    case True{} Nt.Wd.exp{_}:
      {==}
    case True{} Nt.Wd.none{}:
      {==}
    case True{} Nt.Wd.hdr{_, _}:
      {==}
    case True{} Nt.Wd.fwd{_}:
      {==}
    case True{} Nt.Wd.adr{_}:
      {==}
    case True{} Nt.Wd.num{_}:
      {==}
    case True{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case True{} Nt.Wd.flat{_, _}:
      {==}
    case True{} Nt.Wd.slot{_, _}:
      {==}
    case True{} Nt.Wd.raw{_}:
      {==}

def field.of(+m: Ck.Words(), +pages: Nat, +k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Un(Nt.Wd, Ck.Exp.field.run(All(), m, pages, k, w, i), Nt.Exp.field.run(m, pages, k, w, i)):
  match w:
    case Some{+x}:
      field.if(Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, pages, x, i)
    case None{}:
      {==}

def byte.at(+m: Ck.Words(), +pages: Nat, +b: Nat, y: Nt.Wd) -> Un(Nt.Wd, Ck.Exp.byte.run(All(), m, pages, Some{Nt.Wd.adr{b}}, Some{y}), Nt.Exp.byte.run(m, pages, Some{Nt.Wd.adr{b}}, Some{y})):
  match y:
    case Nt.Wd.num{+n}:
      byte(m, pages, Nt.Place.of(n, b))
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
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def byte.in(+m: Ck.Words(), +pages: Nat, x: Nt.Wd, +y: Nt.Wd) -> Un(Nt.Wd, Ck.Exp.byte.run(All(), m, pages, Some{x}, Some{y}), Nt.Exp.byte.run(m, pages, Some{x}, Some{y})):
  match x:
    case Nt.Wd.adr{+b}:
      byte.at(m, pages, b, y)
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

def byte.none.at(+m: Ck.Words(), +pages: Nat, x: Nt.Wd) -> {Ck.Exp.byte.run(All(), m, pages, Some{x}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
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

def byte.none(+m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>) -> {Ck.Exp.byte.run(All(), m, pages, x, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Some{+a}:
      byte.none.at(m, pages, a)
    case None{}:
      {==}

def byte.first(+m: Ck.Words(), +pages: Nat, y: Maybe<&2, Nt.Wd>) -> {Ck.Exp.byte.run(All(), m, pages, None{}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def plain.none.at(+m: Ck.Words(), +pages: Nat, x: Nt.Wd) -> {Nt.Exp.byte.run(m, pages, Some{x}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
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

def plain.none(+m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>) -> {Nt.Exp.byte.run(m, pages, x, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Some{+a}:
      plain.none.at(m, pages, a)
    case None{}:
      {==}

def plain.first(+m: Ck.Words(), +pages: Nat, y: Maybe<&2, Nt.Wd>) -> {Nt.Exp.byte.run(m, pages, None{}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def byte.of(+m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>, y: Maybe<&2, Nt.Wd>) -> Un(Nt.Wd, Ck.Exp.byte.run(All(), m, pages, x, y), Nt.Exp.byte.run(m, pages, x, y)):
  match x y:
    case Some{+a} Some{+b}:
      byte.in(m, pages, a, b)
    case Some{+a} None{}:
      Equal.trans(Maybe<&2, Nt.Wd>, Ck.Exp.byte.run(All(), m, pages, Some{a}, None{}), None{}, Nt.Exp.byte.run(m, pages, Some{a}, None{}), byte.none.at(m, pages, a), Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.byte.run(m, pages, Some{a}, None{}), None{}, plain.none.at(m, pages, a)))
    case None{} +b:
      Equal.trans(Maybe<&2, Nt.Wd>, Ck.Exp.byte.run(All(), m, pages, None{}, b), None{}, Nt.Exp.byte.run(m, pages, None{}, b), byte.first(m, pages, b), Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.byte.run(m, pages, None{}, b), None{}, plain.first(m, pages, b)))

def byte.un(+m: Ck.Words(), +pages: Nat, +x: Maybe<&2, Nt.Wd>, -x2: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, -y2: Maybe<&2, Nt.Wd>, hx: Un(Nt.Wd, x, x2), hy: Un(Nt.Wd, y, y2)) -> Un(Nt.Wd, Ck.Exp.byte.run(All(), m, pages, x, y), Nt.Exp.byte.run(m, pages, x2, y2)):
  chain(Nt.Wd, Nt.Wd, x, x2, a => Ck.Exp.byte.run(All(), m, pages, a, y), a => Nt.Exp.byte.run(m, pages, a, y2), hx, byte.first(m, pages, y),
    chain(Nt.Wd, Nt.Wd, y, y2, b => Ck.Exp.byte.run(All(), m, pages, x, b), b => Nt.Exp.byte.run(m, pages, x, b), hy, byte.none(m, pages, x), byte.of(m, pages, x, y)))

def if.same(t: Maybe<&2, Bool>, -a: Maybe<&2, Nt.Wd>, -a2: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -b2: Maybe<&2, Nt.Wd>, ha: Un(Nt.Wd, a, a2), hb: Un(Nt.Wd, b, b2)) -> Un(Nt.Wd, Nt.Exp.if.run(t, a, b), Nt.Exp.if.run(t, a2, b2)):
  match t:
    case Some{True{}}:
      ha
    case Some{False{}}:
      hb
    case None{}:
      {==}


def exp(e: Nt.Exp, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat) -> Un(Nt.Wd, Ck.Exp.run(All(), e, ls, m, gs, pages), Nt.Exp.run(e, ls, m, gs, pages)):
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{_}:
      {==}
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Exp.run(All(), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), w => Ck.Exp.load.run(All(), m, pages, w, i), w => Nt.Exp.load.run(m, pages, w, i), exp(x, ls, m, gs, pages), {==}, load.of(m, pages, Ck.Exp.run(All(), x, ls, m, gs, pages), i))
    case Nt.Exp.field{+k, +x, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Exp.run(All(), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), w => Ck.Exp.field.run(All(), m, pages, k, w, i), w => Nt.Exp.field.run(m, pages, k, w, i), exp(x, ls, m, gs, pages), {==}, field.of(m, pages, k, Ck.Exp.run(All(), x, ls, m, gs, pages), i))
    case Nt.Exp.byte{+x, +y}:
      byte.un(m, pages, Ck.Exp.run(All(), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(All(), y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp(x, ls, m, gs, pages), exp(y, ls, m, gs, pages))
    case Nt.Exp.op{+p, +x, +y}:
      op.un(p, Ck.Exp.run(All(), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(All(), y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp(x, ls, m, gs, pages), exp(y, ls, m, gs, pages))
    case Nt.Exp.if{+p, +x, +y, +a, +b}:
      +t = Nt.Exp.test.run(p, Ck.Exp.run(All(), x, ls, m, gs, pages), Ck.Exp.run(All(), y, ls, m, gs, pages))
      chain(Bool, Nt.Wd, t, Nt.Exp.test.run(p, Nt.Exp.run(x, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages)), v => Nt.Exp.if.run(v, Ck.Exp.run(All(), a, ls, m, gs, pages), Ck.Exp.run(All(), b, ls, m, gs, pages)), v => Nt.Exp.if.run(v, Nt.Exp.run(a, ls, m, gs, pages), Nt.Exp.run(b, ls, m, gs, pages)),
        test.un(p, Ck.Exp.run(All(), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(All(), y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp(x, ls, m, gs, pages), exp(y, ls, m, gs, pages)), {==},
        if.same(t, Ck.Exp.run(All(), a, ls, m, gs, pages), Nt.Exp.run(a, ls, m, gs, pages), Ck.Exp.run(All(), b, ls, m, gs, pages), Nt.Exp.run(b, ls, m, gs, pages), exp(a, ls, m, gs, pages), exp(b, ls, m, gs, pages)))

def exps(es: List<&2, Nt.Exp>, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat) -> Un(List<&2, Nt.Wd>, Ck.Exp.runs(All(), es, ls, m, gs, pages), Nt.Exp.runs(es, ls, m, gs, pages)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      cons.un(Ck.Exp.run(All(), e, ls, m, gs, pages), Nt.Exp.run(e, ls, m, gs, pages), Ck.Exp.runs(All(), rest, ls, m, gs, pages), Nt.Exp.runs(rest, ls, m, gs, pages), exp(e, ls, m, gs, pages), exps(rest, ls, m, gs, pages))


def s.exp(s: Nt.State, +e: Nt.Exp, +ls: Ck.Words()) -> Un(Nt.Wd, Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls)):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exp(e, ls, m, gs, pages)

def s.exps(s: Nt.State, +es: List<&2, Nt.Exp>, +ls: Ck.Words()) -> Un(List<&2, Nt.Wd>, Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls)):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exps(es, ls, m, gs, pages)

def s.test(+s: Nt.State, +t: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: Ck.Words()) -> Un(Bool, Ck.State.test(All(), s, t, x, y, ls), Nt.State.test(s, t, x, y, ls)):
  test.un(t, Ck.State.exp(All(), s, x, ls), Nt.State.exp(s, x, ls), Ck.State.exp(All(), s, y, ls), Nt.State.exp(s, y, ls), s.exp(s, x, ls), s.exp(s, y, ls))

def s.store(+s: Nt.State, +a: Nat, +w: Nt.Wd) -> Un(Nt.State, Ck.State.store(All(), s, a, w), Nt.State.store(s, a, w)):
  %Equal.sym(Bool, Ck.Put.ok(All(), a), True{}, put(a)) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(s, a, w), None{}) == Nt.State.store(s, a, w) : Maybe<&2, Nt.State>}
  {==}

def s.put.of(w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Un(Nt.State, Ck.State.put.of(All(), w, s, a), Nt.State.put.of(w, s, a)):
  match w:
    case Some{+x}:
      s.store(s, a, x)
    case None{}:
      {==}

def s.put(+s: Nt.State, p: Nt.Place, +b: Word(8n)) -> Un(Nt.State, Ck.State.put(All(), s, p, b), Nt.State.put(s, p, b)):
  match p:
    case Nt.Place{+a, +i}:
      s.put.of(Nt.Raw.put(i, Nt.State.get(s, a), b), s, a)

def s.cell(+s: Nt.State, +t: Nt.Cell, +ws: Ck.Words()) -> Mub(Ck.State.cell(All(), s, t, ws), Nt.State.cell(s, t, ws)):
  %Equal.sym(Bool, Ck.Puts.ok(All(), Ck.State.next(s), List.length(&2, Nt.Wd, ws)), True{}, puts(List.length(&2, Nt.Wd, ws), Ck.State.next(s))) : {Bool.pick(Nt.Made, _, Nt.State.cell(s, t, ws), Nt.Made.wrong{}) == Nt.State.cell(s, t, ws) : Nt.Made}
  {==}

def s.flat(+s: Nt.State, +a: Nt.Exp, +ls: Ck.Words()) -> Un(Nt.Wd, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, a, ls))):
  chain(Nt.Wd, Nt.Wd, Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), w => Nt.Flat.get(Nt.State.flat(s), w), w => Nt.Flat.get(Nt.State.flat(s), w), s.exp(s, a, ls), {==}, {==})

def s.set(+s: Nt.State, +a: Nt.Exp, +ls: Ck.Words(), +v: Nt.Wd) -> Un(Nt.State, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), v), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), v), s)):
  chain(Nt.Wd, Nt.State, Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), w => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), w, v), s), w => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), w, v), s), s.exp(s, a, ls), {==}, {==})

def s.adr(+s: Nt.State, +a: Nt.Exp, +ls: Ck.Words(), +i: Nat) -> Un(Nat, Nt.Wd.plus(Ck.State.exp(All(), s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i)):
  chain(Nt.Wd, Nat, Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), w => Nt.Wd.plus(w, i), w => Nt.Wd.plus(w, i), s.exp(s, a, ls), {==}, {==})

# Results
# -------

def r.word.same(x: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, k: @+a: Nt.Wd -> Sub(f(a), g(a))) -> Sub(Nt.Res.word(x, f), Nt.Res.word(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      {==}

def r.word(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, h: Un(Nt.Wd, x, y), -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, k: @+a: Nt.Wd -> Sub(f(a), g(a))) -> Sub(Nt.Res.word(x, f), Nt.Res.word(y, g)):
  rchain(Nt.Wd, x, y, a => Nt.Res.word(a, f), a => Nt.Res.word(a, g), h, {==}, r.word.same(x, f, g, k))

def r.words.same(x: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, k: @+a: List<&2, Nt.Wd> -> Sub(f(a), g(a))) -> Sub(Nt.Res.words(x, f), Nt.Res.words(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      {==}

def r.words(+x: Maybe<&2, List<&2, Nt.Wd>>, -y: Maybe<&2, List<&2, Nt.Wd>>, h: Un(List<&2, Nt.Wd>, x, y), -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, k: @+a: List<&2, Nt.Wd> -> Sub(f(a), g(a))) -> Sub(Nt.Res.words(x, f), Nt.Res.words(y, g)):
  rchain(List<&2, Nt.Wd>, x, y, a => Nt.Res.words(a, f), a => Nt.Res.words(a, g), h, {==}, r.words.same(x, f, g, k))

def r.state.same(x: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, k: @+a: Nt.State -> Sub(f(a), g(a))) -> Sub(Nt.Res.state(x, f), Nt.Res.state(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      {==}

def r.state(+x: Maybe<&2, Nt.State>, -y: Maybe<&2, Nt.State>, h: Un(Nt.State, x, y), -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, k: @+a: Nt.State -> Sub(f(a), g(a))) -> Sub(Nt.Res.state(x, f), Nt.Res.state(y, g)):
  rchain(Nt.State, x, y, a => Nt.Res.state(a, f), a => Nt.Res.state(a, g), h, {==}, r.state.same(x, f, g, k))

def r.code.same(x: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.code(x, f), Nt.Res.code(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      {==}

def r.code(+x: Maybe<&2, Nt.Ins>, -y: Maybe<&2, Nt.Ins>, h: Un(Nt.Ins, x, y), -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.code(x, f), Nt.Res.code(y, g)):
  rchain(Nt.Ins, x, y, a => Nt.Res.code(a, f), a => Nt.Res.code(a, g), h, {==}, r.code.same(x, f, g, k))

def r.place.same(x: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, k: @+a: Nt.Place -> Sub(f(a), g(a))) -> Sub(Nt.Res.place(x, f), Nt.Res.place(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      {==}

def r.place(+x: Maybe<&2, Nt.Place>, -y: Maybe<&2, Nt.Place>, h: Un(Nt.Place, x, y), -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, k: @+a: Nt.Place -> Sub(f(a), g(a))) -> Sub(Nt.Res.place(x, f), Nt.Res.place(y, g)):
  rchain(Nt.Place, x, y, a => Nt.Res.place(a, f), a => Nt.Res.place(a, g), h, {==}, r.place.same(x, f, g, k))

def r.adr.same(x: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.adr(x, f), Nt.Res.adr(x, g)):
  match x:
    case Some{+a}:
      k(a)
    case None{}:
      {==}

def r.adr(+x: Maybe<&2, Nat>, -y: Maybe<&2, Nat>, h: Un(Nat, x, y), -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.adr(x, f), Nt.Res.adr(y, g)):
  rchain(Nat, x, y, a => Nt.Res.adr(a, f), a => Nt.Res.adr(a, g), h, {==}, r.adr.same(x, f, g, k))

def r.num.at(x: Nt.Wd, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.num(Some{x}, f), Nt.Res.num(Some{x}, g)):
  match x:
    case Nt.Wd.num{+a}:
      k(a)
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
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def r.byte.word(n: Nat, w: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(Some{Nt.Wd.word{n, w}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, w}}, g)):
  match n w:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n +b:
      k(b)
    case 9n+_ _:
      {==}

def r.byte.at(x: Nt.Wd, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(Some{x}, f), Nt.Res.byte(Some{x}, g)):
  match x:
    case Nt.Wd.word{+n, +w}:
      r.byte.word(n, w, f, g, k)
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

def r.num.same(x: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.num(x, f), Nt.Res.num(x, g)):
  match x:
    case Some{+a}:
      r.num.at(a, f, g, k)
    case None{}:
      {==}

def r.num(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, h: Un(Nt.Wd, x, y), -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+a: Nat -> Sub(f(a), g(a))) -> Sub(Nt.Res.num(x, f), Nt.Res.num(y, g)):
  rchain(Nt.Wd, x, y, a => Nt.Res.num(a, f), a => Nt.Res.num(a, g), h, {==}, r.num.same(x, f, g, k))

def r.byte.same(x: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(x, f), Nt.Res.byte(x, g)):
  match x:
    case Some{+a}:
      r.byte.at(a, f, g, k)
    case None{}:
      {==}

def r.byte(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, h: Un(Nt.Wd, x, y), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(x, f), Nt.Res.byte(y, g)):
  rchain(Nt.Wd, x, y, a => Nt.Res.byte(a, f), a => Nt.Res.byte(a, g), h, {==}, r.byte.same(x, f, g, k))

def r.then.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      k(w, s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def r.then(+r: Nt.Res, -p: Nt.Res, h: Sub(r, p), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.then(r, f), Nt.Res.then(p, g)):
  %h : Sub(Nt.Res.then(r, f), Nt.Res.then(_, g))
  r.then.same(r, f, g, k)

def r.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.need.if(b, w, s, f), Nt.Res.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      k(w, s)
    case None{}:
      {==}

def r.need.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.need(r, f), Nt.Res.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      r.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, k)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def r.need(+r: Nt.Res, -p: Nt.Res, h: Sub(r, p), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.need(r, f), Nt.Res.need(p, g)):
  %h : Sub(Nt.Res.need(r, f), Nt.Res.need(_, g))
  r.need.same(r, f, g, k)

def r.made.same(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      k(w, s)
    case Nt.Made.wrong{}:
      {==}

def r.made(+r: Nt.Made, -p: Nt.Made, h: Mub(r, p), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))) -> Sub(Nt.Res.made(r, f), Nt.Res.made(p, g)):
  %h : Sub(Nt.Res.made(r, f), Nt.Res.made(_, g))
  r.made.same(r, f, g, k)

def r.if.same(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, k: Sub(f(Unit{}), f2(Unit{})), j: Sub(g(Unit{}), g2(Unit{}))) -> Sub(Nt.Res.if(b, f, g), Nt.Res.if(b, f2, g2)):
  match b:
    case Some{True{}}:
      k
    case Some{False{}}:
      j
    case None{}:
      {==}

def r.if(+b: Maybe<&2, Bool>, -b2: Maybe<&2, Bool>, h: Un(Bool, b, b2), -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, k: Sub(f(Unit{}), f2(Unit{})), j: Sub(g(Unit{}), g2(Unit{}))) -> Sub(Nt.Res.if(b, f, g), Nt.Res.if(b2, f2, g2)):
  rchain(Bool, b, b2, a => Nt.Res.if(a, f, g), a => Nt.Res.if(a, f2, g2), h, {==}, r.if.same(b, f, g, f2, g2, k, j))

def r.fix.same(b: Maybe<&2, Bool>, -w: Maybe<&2, Nt.Wd>, -w2: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, k: Sub(Nt.Res.word(w, f), Nt.Res.word(w2, f2)), j: Sub(g(Unit{}), g2(Unit{}))) -> Sub(Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w2, f2, g2)):
  match b:
    case Some{True{}}:
      k
    case Some{False{}}:
      j
    case None{}:
      {==}

def r.fix(+b: Maybe<&2, Bool>, -b2: Maybe<&2, Bool>, h: Un(Bool, b, b2), +w: Maybe<&2, Nt.Wd>, -w2: Maybe<&2, Nt.Wd>, hw: Un(Nt.Wd, w, w2), -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, k: @+a: Nt.Wd -> Sub(f(a), f2(a)), j: Sub(g(Unit{}), g2(Unit{}))) -> Sub(Nt.Res.fix(b, w, f, g), Nt.Res.fix(b2, w2, f2, g2)):
  rchain(Bool, b, b2, a => Nt.Res.fix(a, w, f, g), a => Nt.Res.fix(a, w2, f2, g2), h, {==}, r.fix.same(b, w, w2, f, g, f2, g2, r.word(w, w2, hw, f, f2, k), j))

def r.goto.if(b: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.goto.if(b, c, f), Nt.Res.goto.if(b, c, g)):
  match b:
    case True{}:
      k(c)
    case False{}:
      {==}

def r.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.goto(d, n, f), Nt.Res.goto(d, n, g)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      r.goto.if(Nat.is_eq(m, n), c, f, g, k)
    case None{}:
      {==}

# The runs
# --------


# this rule asks about no mark
def named.all(+fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Fn>) -> {Ck.Plain.named(All(), fs, m) == Nt.Fun.named(fs, m) : Maybe<&2, Nt.Fun>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def ins(n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Sub(Ck.Ins.run(All(), n, c, ls, s, fs), Nt.Ins.run(n, c, ls, s, fs)):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(All(), s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(s, t, x, y, ls), z => Ck.Ins.run(All(), 0n, h, ls, s, fs), z => Ck.Ins.run(All(), 0n, m, ls, s, fs), z => Nt.Ins.run(0n, h, ls, s, fs), z => Nt.Ins.run(0n, m, ls, s, fs), ins(0n, h, ls, s, fs), ins(0n, m, ls, s, fs))
    case 1n+(+p) Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(All(), s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(s, t, x, y, ls), z => Ck.Ins.run(All(), 1n+p, h, ls, s, fs), z => Ck.Ins.run(All(), 1n+p, m, ls, s, fs), z => Nt.Ins.run(1n+p, h, ls, s, fs), z => Nt.Ins.run(1n+p, m, ls, s, fs), ins(1n+p, h, ls, s, fs), ins(1n+p, m, ls, s, fs))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Nt.Res.made(Ck.State.cell(All(), s, t, ws), w => u => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(All(), s, t, ws), Nt.State.cell(s, t, ws), s.cell(s, t, ws), w => u => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Nt.Res.made(Ck.State.cell(All(), s, t, ws), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(All(), s, t, ws), Nt.State.cell(s, t, ws), s.cell(s, t, ws), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(All(), s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), s.adr(s, a, ls, i), b => Nt.Res.word(Ck.State.exp(All(), s, e, ls), w => Nt.Res.state(Ck.State.store(All(), s, b, w), u => Ck.Ins.run(All(), 0n, d, ls, u, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), u => Nt.Ins.run(0n, d, ls, u, fs))), +b => r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Nt.Res.state(Ck.State.store(All(), s, b, w), u => Ck.Ins.run(All(), 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), u => Nt.Ins.run(0n, d, ls, u, fs)), +w => r.state(Ck.State.store(All(), s, b, w), Nt.State.store(s, b, w), s.store(s, b, w), u => Ck.Ins.run(All(), 0n, d, ls, u, fs), u => Nt.Ins.run(0n, d, ls, u, fs), +u => ins(0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(All(), s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), s.adr(s, a, ls, i), b => Nt.Res.word(Ck.State.exp(All(), s, e, ls), w => Nt.Res.state(Ck.State.store(All(), s, b, w), u => Ck.Ins.run(All(), 1n+p, d, ls, u, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), u => Nt.Ins.run(1n+p, d, ls, u, fs))), +b => r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Nt.Res.state(Ck.State.store(All(), s, b, w), u => Ck.Ins.run(All(), 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), u => Nt.Ins.run(1n+p, d, ls, u, fs)), +w => r.state(Ck.State.store(All(), s, b, w), Nt.State.store(s, b, w), s.store(s, b, w), u => Ck.Ins.run(All(), 1n+p, d, ls, u, fs), u => Nt.Ins.run(1n+p, d, ls, u, fs), +u => ins(1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ck.Ins.run(All(), 0n, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(0n, d, ls, Nt.State.set(s, i, w), fs), +w => ins(0n, d, ls, Nt.State.set(s, i, w), fs))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ck.Ins.run(All(), 1n+p, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(1n+p, d, ls, Nt.State.set(s, i, w), fs), +w => ins(1n+p, d, ls, Nt.State.set(s, i, w), fs))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(All(), s, a, ls), Ck.State.exp(All(), s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.un(Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(All(), s, x, ls), Nt.State.exp(s, x, ls), s.exp(s, a, ls), s.exp(s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(All(), s, e, ls), b => Nt.Res.state(Ck.State.put(All(), s, p9, b), u => Ck.Ins.run(All(), 0n, d, ls, u, fs))), p9 => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Nt.Ins.run(0n, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), b => Nt.Res.state(Ck.State.put(All(), s, p9, b), u => Ck.Ins.run(All(), 0n, d, ls, u, fs)), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Nt.Ins.run(0n, d, ls, u, fs)), +b => r.state(Ck.State.put(All(), s, p9, b), Nt.State.put(s, p9, b), s.put(s, p9, b), u => Ck.Ins.run(All(), 0n, d, ls, u, fs), u => Nt.Ins.run(0n, d, ls, u, fs), +u => ins(0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(All(), s, a, ls), Ck.State.exp(All(), s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.un(Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(All(), s, x, ls), Nt.State.exp(s, x, ls), s.exp(s, a, ls), s.exp(s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(All(), s, e, ls), b => Nt.Res.state(Ck.State.put(All(), s, p9, b), u => Ck.Ins.run(All(), 1n+p, d, ls, u, fs))), p9 => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Nt.Ins.run(1n+p, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), b => Nt.Res.state(Ck.State.put(All(), s, p9, b), u => Ck.Ins.run(All(), 1n+p, d, ls, u, fs)), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Nt.Ins.run(1n+p, d, ls, u, fs)), +b => r.state(Ck.State.put(All(), s, p9, b), Nt.State.put(s, p9, b), s.put(s, p9, b), u => Ck.Ins.run(All(), 1n+p, d, ls, u, fs), u => Nt.Ins.run(1n+p, d, ls, u, fs), +u => ins(1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), {==}, w => u => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), {==}, w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), {==}, w => u => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), {==}, w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(All(), s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), s.flat(s, e, ls), w => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(All(), s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), s.flat(s, e, ls), w => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), u => Ck.Ins.run(All(), 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Nt.Ins.run(0n, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s.set(s, a, ls, w), u => Ck.Ins.run(All(), 0n, d, ls, u, fs), u => Nt.Ins.run(0n, d, ls, u, fs), +u => ins(0n, d, ls, u, fs)))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), u => Ck.Ins.run(All(), 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Nt.Ins.run(1n+p, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s.set(s, a, ls, w), u => Ck.Ins.run(All(), 1n+p, d, ls, u, fs), u => Nt.Ins.run(1n+p, d, ls, u, fs), +u => ins(1n+p, d, ls, u, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      r.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), {==}, b => Nt.Res.then(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.then(Ck.Ins.run(All(), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), ins(p, b, ws, s, fs), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(1n+p, d, Nt.Wds.snoc(ls, w), u, fs))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, _, _, +d}:
      r.fix(Ck.State.test(All(), s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(s, t, x, y, ls), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), s.exp(s, a, ls), w => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, +w => ins(0n, d, Nt.Wds.snoc(ls, w), s, fs), {==})
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      r.fix(Ck.State.test(All(), s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(s, t, x, y, ls), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), s.exp(s, a, ls), w => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(All(), s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), +w => ins(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), r.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), {==}, b => Nt.Res.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.need(Ck.Ins.run(All(), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), ins(p, b, ws, s, fs), w => u => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      r.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(All(), p, b, ws, s, fs)), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), {==}, b => Ck.Ins.run(All(), p, b, ws, s, fs), b => Nt.Ins.run(p, b, ws, s, fs), +b => ins(p, b, ws, s, fs)))
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      r.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Nt.Res.word(Ck.State.exp(All(), s, i, ls), x => Nt.Res.goto(Ck.Plain.named(All(), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(All(), p, b, ws, s, fs))), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws => r.word(Ck.State.exp(All(), s, i, ls), Nt.State.exp(s, i, ls), s.exp(s, i, ls), x => Nt.Res.goto(Ck.Plain.named(All(), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(All(), p, b, ws, s, fs)), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), +x => (%named.all(fs, Nt.Wd.fn(x)) : Sub(Nt.Res.goto(Ck.Plain.named(All(), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(All(), p, b, ws, s, fs)), Nt.Res.goto(_, List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))); r.goto(Ck.Plain.named(All(), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(All(), p, b, ws, s, fs), b => Nt.Ins.run(p, b, ws, s, fs), +b => ins(p, b, ws, s, fs)))))
    case 0n Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 1n+(+p) Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+(+p) Nt.Ins.trap{}:
      {==}

# A run that passes by a stop
# --------------------------

def i.word.same(x: Maybe<&2, Nt.Wd>, -g: Nt.Wd -> Data, -f: Nt.Wd -> Data, h: Ps.In.word(x, g), k: @+a: Nt.Wd -> g(a) -> f(a)) -> Ps.In.word(x, f):
  match x h:
    case Some{+a} h:
      k(a)(h)
    case None{} h:
      Empty.absurd(Ps.In.word(None{}, f), h)

def i.word(+x: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, e: {x == y : Maybe<&2, Nt.Wd>}, -g: Nt.Wd -> Data, -f: Nt.Wd -> Data, h: Ps.In.word(y, g), k: @+a: Nt.Wd -> g(a) -> f(a)) -> Ps.In.word(x, f):
  %Equal.sym(Maybe<&2, Nt.Wd>, x, y, e) : Ps.In.word(_, f)
  i.word.same(y, g, f, h, k)

def i.words.same(x: Maybe<&2, List<&2, Nt.Wd>>, -g: List<&2, Nt.Wd> -> Data, -f: List<&2, Nt.Wd> -> Data, h: Ps.In.words(x, g), k: @+a: List<&2, Nt.Wd> -> g(a) -> f(a)) -> Ps.In.words(x, f):
  match x h:
    case Some{+a} h:
      k(a)(h)
    case None{} h:
      Empty.absurd(Ps.In.words(None{}, f), h)

def i.words(+x: Maybe<&2, List<&2, Nt.Wd>>, +y: Maybe<&2, List<&2, Nt.Wd>>, e: {x == y : Maybe<&2, List<&2, Nt.Wd>>}, -g: List<&2, Nt.Wd> -> Data, -f: List<&2, Nt.Wd> -> Data, h: Ps.In.words(y, g), k: @+a: List<&2, Nt.Wd> -> g(a) -> f(a)) -> Ps.In.words(x, f):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, x, y, e) : Ps.In.words(_, f)
  i.words.same(y, g, f, h, k)

def i.state.same(x: Maybe<&2, Nt.State>, -g: Nt.State -> Data, -f: Nt.State -> Data, h: Ps.In.state(x, g), k: @+a: Nt.State -> g(a) -> f(a)) -> Ps.In.state(x, f):
  match x h:
    case Some{+a} h:
      k(a)(h)
    case None{} h:
      Empty.absurd(Ps.In.state(None{}, f), h)

def i.state(+x: Maybe<&2, Nt.State>, +y: Maybe<&2, Nt.State>, e: {x == y : Maybe<&2, Nt.State>}, -g: Nt.State -> Data, -f: Nt.State -> Data, h: Ps.In.state(y, g), k: @+a: Nt.State -> g(a) -> f(a)) -> Ps.In.state(x, f):
  %Equal.sym(Maybe<&2, Nt.State>, x, y, e) : Ps.In.state(_, f)
  i.state.same(y, g, f, h, k)

def i.code.same(x: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Data, -f: Nt.Ins -> Data, h: Ps.In.code(x, g), k: @+a: Nt.Ins -> g(a) -> f(a)) -> Ps.In.code(x, f):
  match x h:
    case Some{+a} h:
      k(a)(h)
    case None{} h:
      Empty.absurd(Ps.In.code(None{}, f), h)

def i.code(+x: Maybe<&2, Nt.Ins>, +y: Maybe<&2, Nt.Ins>, e: {x == y : Maybe<&2, Nt.Ins>}, -g: Nt.Ins -> Data, -f: Nt.Ins -> Data, h: Ps.In.code(y, g), k: @+a: Nt.Ins -> g(a) -> f(a)) -> Ps.In.code(x, f):
  %Equal.sym(Maybe<&2, Nt.Ins>, x, y, e) : Ps.In.code(_, f)
  i.code.same(y, g, f, h, k)

def i.place.same(x: Maybe<&2, Nt.Place>, -g: Nt.Place -> Data, -f: Nt.Place -> Data, h: Ps.In.place(x, g), k: @+a: Nt.Place -> g(a) -> f(a)) -> Ps.In.place(x, f):
  match x h:
    case Some{+a} h:
      k(a)(h)
    case None{} h:
      Empty.absurd(Ps.In.place(None{}, f), h)

def i.place(+x: Maybe<&2, Nt.Place>, +y: Maybe<&2, Nt.Place>, e: {x == y : Maybe<&2, Nt.Place>}, -g: Nt.Place -> Data, -f: Nt.Place -> Data, h: Ps.In.place(y, g), k: @+a: Nt.Place -> g(a) -> f(a)) -> Ps.In.place(x, f):
  %Equal.sym(Maybe<&2, Nt.Place>, x, y, e) : Ps.In.place(_, f)
  i.place.same(y, g, f, h, k)

def i.adr.same(x: Maybe<&2, Nat>, -g: Nat -> Data, -f: Nat -> Data, h: Ps.In.adr(x, g), k: @+a: Nat -> g(a) -> f(a)) -> Ps.In.adr(x, f):
  match x h:
    case Some{+a} h:
      k(a)(h)
    case None{} h:
      Empty.absurd(Ps.In.adr(None{}, f), h)

def i.adr(+x: Maybe<&2, Nat>, +y: Maybe<&2, Nat>, e: {x == y : Maybe<&2, Nat>}, -g: Nat -> Data, -f: Nat -> Data, h: Ps.In.adr(y, g), k: @+a: Nat -> g(a) -> f(a)) -> Ps.In.adr(x, f):
  %Equal.sym(Maybe<&2, Nat>, x, y, e) : Ps.In.adr(_, f)
  i.adr.same(y, g, f, h, k)

def i.made.same(x: Nt.Made, -g: Nt.Wd -> Nt.State -> Data, -f: Nt.Wd -> Nt.State -> Data, h: Ps.In.made(x, g), k: @+a: Nt.Wd -> @+b: Nt.State -> g(a)(b) -> f(a)(b)) -> Ps.In.made(x, f):
  match x h:
    case Nt.Made{+a, +b} h:
      k(a)(b)(h)
    case Nt.Made.wrong{} h:
      Empty.absurd(Ps.In.made(Nt.Made.wrong{}, f), h)

def i.made(+x: Nt.Made, +y: Nt.Made, e: {x == y : Nt.Made}, -g: Nt.Wd -> Nt.State -> Data, -f: Nt.Wd -> Nt.State -> Data, h: Ps.In.made(y, g), k: @+a: Nt.Wd -> @+b: Nt.State -> g(a)(b) -> f(a)(b)) -> Ps.In.made(x, f):
  %Equal.sym(Nt.Made, x, y, e) : Ps.In.made(_, f)
  i.made.same(y, g, f, h, k)

def i.then.same(x: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -f: Nt.Wd -> Nt.State -> Data, h: Ps.In.then(x, g), k: @+a: Nt.Wd -> @+b: Nt.State -> g(a)(b) -> f(a)(b)) -> Ps.In.then(x, f):
  match x h:
    case Nt.Res.ret{+a, +b} h:
      k(a)(b)(h)
    case Nt.Res.trap{} h:
      Empty.absurd(Ps.In.then(Nt.Res.trap{}, f), h)
    case Nt.Res.wrong{} h:
      Empty.absurd(Ps.In.then(Nt.Res.wrong{}, f), h)
    case Nt.Res.more{} h:
      Empty.absurd(Ps.In.then(Nt.Res.more{}, f), h)

def i.then(+x: Nt.Res, +y: Nt.Res, e: {x == y : Nt.Res}, -g: Nt.Wd -> Nt.State -> Data, -f: Nt.Wd -> Nt.State -> Data, h: Ps.In.then(y, g), k: @+a: Nt.Wd -> @+b: Nt.State -> g(a)(b) -> f(a)(b)) -> Ps.In.then(x, f):
  %Equal.sym(Nt.Res, x, y, e) : Ps.In.then(_, f)
  i.then.same(y, g, f, h, k)

def i.need(+x: Nt.Res, +y: Nt.Res, e: {x == y : Nt.Res}, -g: Nt.Wd -> Nt.State -> Data, -f: Nt.Wd -> Nt.State -> Data, h: Ps.In.need(y, g), k: @+a: Nt.Wd -> @+b: Nt.State -> g(a)(b) -> f(a)(b)) -> Ps.In.need(x, f):
  match h:
    case Tuple{+w, Tuple{+s, Tuple{a, Tuple{b, i}}}}:
      (w, (s, (Equal.trans(Nt.Res, x, y, Nt.Res.ret{w, s}, e, a), (b, k(w)(s)(i)))))

def i.byte(+x: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, e: {x == y : Maybe<&2, Nt.Wd>}, -g: Word(8n) -> Data, -f: Word(8n) -> Data, h: Ps.In.byte(y, g), k: @+a: Word(8n) -> g(a) -> f(a)) -> Ps.In.byte(x, f):
  match h:
    case Tuple{+b, Tuple{a, i}}:
      (b, ((%Equal.sym(Maybe<&2, Nt.Wd>, x, y, e) : Ps.Byte.of(_, b); a), k(b)(i)))

def i.num(+x: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, e: {x == y : Maybe<&2, Nt.Wd>}, -g: Nat -> Data, -f: Nat -> Data, h: Ps.In.num(y, g), k: @+a: Nat -> g(a) -> f(a)) -> Ps.In.num(x, f):
  match h:
    case Tuple{+n, Tuple{a, i}}:
      (n, (Equal.trans(Maybe<&2, Nt.Wd>, x, y, Some{Nt.Wd.num{n}}, e, a), k(n)(i)))

def i.if.same(x: Maybe<&2, Bool>, -g: Unit -> Data, -h: Unit -> Data, -f: Unit -> Data, -j: Unit -> Data, r: Ps.In.if(x, g, h), k: g(Unit{}) -> f(Unit{}), l: h(Unit{}) -> j(Unit{})) -> Ps.In.if(x, f, j):
  match x r:
    case Some{True{}} r:
      k(r)
    case Some{False{}} r:
      l(r)
    case None{} r:
      Empty.absurd(Ps.In.if(None{}, f, j), r)

def i.if(+x: Maybe<&2, Bool>, +y: Maybe<&2, Bool>, e: {x == y : Maybe<&2, Bool>}, -g: Unit -> Data, -h: Unit -> Data, -f: Unit -> Data, -j: Unit -> Data, r: Ps.In.if(y, g, h), k: g(Unit{}) -> f(Unit{}), l: h(Unit{}) -> j(Unit{})) -> Ps.In.if(x, f, j):
  %Equal.sym(Maybe<&2, Bool>, x, y, e) : Ps.In.if(_, f, j)
  i.if.same(y, g, h, f, j, r, k, l)

def i.fix.same(x: Maybe<&2, Bool>, +v: Maybe<&2, Nt.Wd>, +w: Maybe<&2, Nt.Wd>, d: {v == w : Maybe<&2, Nt.Wd>}, -g: Nt.Wd -> Data, -h: Unit -> Data, -f: Nt.Wd -> Data, -j: Unit -> Data, r: Ps.In.fix(x, w, g, h), k: @+a: Nt.Wd -> g(a) -> f(a), l: h(Unit{}) -> j(Unit{})) -> Ps.In.fix(x, v, f, j):
  match x r:
    case Some{True{}} r:
      i.word(v, w, d, g, f, r, k)
    case Some{False{}} r:
      l(r)
    case None{} r:
      Empty.absurd(Ps.In.fix(None{}, v, f, j), r)

def i.fix(+x: Maybe<&2, Bool>, +y: Maybe<&2, Bool>, e: {x == y : Maybe<&2, Bool>}, +v: Maybe<&2, Nt.Wd>, +w: Maybe<&2, Nt.Wd>, d: {v == w : Maybe<&2, Nt.Wd>}, -g: Nt.Wd -> Data, -h: Unit -> Data, -f: Nt.Wd -> Data, -j: Unit -> Data, r: Ps.In.fix(y, w, g, h), k: @+a: Nt.Wd -> g(a) -> f(a), l: h(Unit{}) -> j(Unit{})) -> Ps.In.fix(x, v, f, j):
  %Equal.sym(Maybe<&2, Bool>, x, y, e) : Ps.In.fix(_, v, f, j)
  i.fix.same(y, v, w, d, g, h, f, j, r, k, l)

def alt(b: Bool, -X: Data, -P: Data, -Q: Data, h: Ps.Pick(b, X, P), k: P -> Q) -> Ps.Alt(X, Q):
  match b:
    case True{}:
      (True{}, h)
    case False{}:
      (False{}, k(h))

def i.enter(+p: Nat, +f: Nt.Fn, +ws: Ck.Words(), +s: Nt.State, +fs: Ps.Fs(), +g: Ps.Stop, -P: Nt.Ins -> Data, -Q: Nt.Ins -> Data, h: Ps.Enter(p, f, ws, s, fs, g, P), k: @+c: Nt.Ins -> P(c) -> Q(c)) -> Ps.Enter(p, f, ws, s, fs, g, Q):
  match h:
    case Tuple{+c, Tuple{e, Tuple{+b, i}}}:
      (c, (e, alt(b, {Ps.Stop{p, f, ws, s} == g : Ps.Stop}, P(c), Q(c), i, k(c))))

def found(+p: Nat, +x: Nt.Wd, +ws: Ck.Words(), +s: Nt.State, +fs: Ps.Fs(), +g: Ps.Stop, -P: Nt.Ins -> Data, -Q: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => Ps.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Ps.Enter(p, f, ws, s, fs, g, P))>, k: @+c: Nt.Ins -> P(c) -> Q(c)) ->
  Sigma<&2, &2, Nt.Fn, f => Ps.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Ps.Enter(p, f, ws, s, fs, g, Q))>:
  match h:
    case Tuple{+f, Tuple{e, i}}:
      (f, (e, i.enter(p, f, ws, s, fs, g, P, Q, i, k)))

# FACT
def passes(n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: Ps.Fs(), +g: Ps.Stop, h: Ps.Passes(n, c, ls, s, fs, g)) -> Pc.Passes(All(), n, c, ls, s, fs, g):
  match n c h:
    case 0n Nt.Ins.let{+e, +d} h:
      i.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => i => passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g, i))
    case 0n Nt.Ins.if{+o, +x, +y, +a, +b} h:
      i.if(Ck.State.test(All(), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), s.test(s, o, x, y, ls), u => Ps.Passes(0n, a, ls, s, fs, g), u => Ps.Passes(0n, b, ls, s, fs, g), u => Pc.Passes(All(), 0n, a, ls, s, fs, g), u => Pc.Passes(All(), 0n, b, ls, s, fs, g), h, i => passes(0n, a, ls, s, fs, g, i), i => passes(0n, b, ls, s, fs, g, i))
    case 0n Nt.Ins.cell{+t, +es, +d} h:
      i.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Ps.In.made(Nt.State.cell(s, t, ws), w => u => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), u, fs, g)), ws => Ps.In.made(Ck.State.cell(All(), s, t, ws), w => u => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs, g)), h, +ws => i => i.made(Ck.State.cell(All(), s, t, ws), Nt.State.cell(s, t, ws), s.cell(s, t, ws), w => u => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), u, fs, g), w => u => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs, g), i, +w => +u => j => passes(0n, d, Nt.Wds.snoc(ls, w), u, fs, g, j)))
    case 0n Nt.Ins.store{+a, +i0, +e, +d} h:
      i.adr(Nt.Wd.plus(Ck.State.exp(All(), s, a, ls), i0), Nt.Wd.plus(Nt.State.exp(s, a, ls), i0), s.adr(s, a, ls, i0), b => Ps.In.word(Nt.State.exp(s, e, ls), w => Ps.In.state(Nt.State.store(s, b, w), u => Ps.Passes(0n, d, ls, u, fs, g))), b => Ps.In.word(Ck.State.exp(All(), s, e, ls), w => Ps.In.state(Ck.State.store(All(), s, b, w), u => Pc.Passes(All(), 0n, d, ls, u, fs, g))), h, +b => i => i.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ps.In.state(Nt.State.store(s, b, w), u => Ps.Passes(0n, d, ls, u, fs, g)), w => Ps.In.state(Ck.State.store(All(), s, b, w), u => Pc.Passes(All(), 0n, d, ls, u, fs, g)), i, +w => j => i.state(Ck.State.store(All(), s, b, w), Nt.State.store(s, b, w), s.store(s, b, w), u => Ps.Passes(0n, d, ls, u, fs, g), u => Pc.Passes(All(), 0n, d, ls, u, fs, g), j, +u => l => passes(0n, d, ls, u, fs, g, l))))
    case 0n Nt.Ins.set{+i0, +e, +d} h:
      i.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ps.Passes(0n, d, ls, Nt.State.set(s, i0, w), fs, g), w => Pc.Passes(All(), 0n, d, ls, Nt.State.set(s, i0, w), fs, g), h, +w => i => passes(0n, d, ls, Nt.State.set(s, i0, w), fs, g, i))
    case 0n Nt.Ins.put{+a, +x, +e, +d} h:
      i.place(Nt.Wd.place(Ck.State.exp(All(), s, a, ls), Ck.State.exp(All(), s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.un(Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(All(), s, x, ls), Nt.State.exp(s, x, ls), s.exp(s, a, ls), s.exp(s, x, ls)), q => Ps.In.byte(Nt.State.exp(s, e, ls), b => Ps.In.state(Nt.State.put(s, q, b), u => Ps.Passes(0n, d, ls, u, fs, g))), q => Ps.In.byte(Ck.State.exp(All(), s, e, ls), b => Ps.In.state(Ck.State.put(All(), s, q, b), u => Pc.Passes(All(), 0n, d, ls, u, fs, g))), h, +q => i => i.byte(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), b => Ps.In.state(Nt.State.put(s, q, b), u => Ps.Passes(0n, d, ls, u, fs, g)), b => Ps.In.state(Ck.State.put(All(), s, q, b), u => Pc.Passes(All(), 0n, d, ls, u, fs, g)), i, +b => j => i.state(Ck.State.put(All(), s, q, b), Nt.State.put(s, q, b), s.put(s, q, b), u => Ps.Passes(0n, d, ls, u, fs, g), u => Pc.Passes(All(), 0n, d, ls, u, fs, g), j, +u => l => passes(0n, d, ls, u, fs, g, l))))
    case 0n Nt.Ins.grow{+e, +d} h:
      i.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), k => Ps.In.made(Nt.State.grow(s, k), w => u => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), u, fs, g)), k => Ps.In.made(Nt.State.grow(s, k), w => u => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs, g)), h, +k => i => i.made(Nt.State.grow(s, k), Nt.State.grow(s, k), {==}, w => u => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), u, fs, g), w => u => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs, g), i, +w => +u => j => passes(0n, d, Nt.Wds.snoc(ls, w), u, fs, g, j)))
    case 0n Nt.Ins.flat_grow{+e, +d} h:
      i.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), k => Ps.In.made(Nt.State.flat.grow(s, k), w => u => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), u, fs, g)), k => Ps.In.made(Nt.State.flat.grow(s, k), w => u => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs, g)), h, +k => i => i.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), {==}, w => u => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), u, fs, g), w => u => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), u, fs, g), i, +w => +u => j => passes(0n, d, Nt.Wds.snoc(ls, w), u, fs, g, j)))
    case 0n Nt.Ins.flat_get{+e, +d} h:
      i.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(All(), s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), s.flat(s, e, ls), w => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => i => passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g, i))
    case 0n Nt.Ins.flat_set{+a, +e, +d} h:
      i.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ps.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Ps.Passes(0n, d, ls, u, fs, g)), w => Ps.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), u => Pc.Passes(All(), 0n, d, ls, u, fs, g)), h, +w => i => i.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s.set(s, a, ls, w), u => Ps.Passes(0n, d, ls, u, fs, g), u => Pc.Passes(All(), 0n, d, ls, u, fs, g), i, +u => j => passes(0n, d, ls, u, fs, g, j)))
    case 1n+(+p) Nt.Ins.let{+e, +d} h:
      i.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => i => passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, i))
    case 1n+(+p) Nt.Ins.if{+o, +x, +y, +a, +b} h:
      i.if(Ck.State.test(All(), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), s.test(s, o, x, y, ls), u => Ps.Passes(1n+p, a, ls, s, fs, g), u => Ps.Passes(1n+p, b, ls, s, fs, g), u => Pc.Passes(All(), 1n+p, a, ls, s, fs, g), u => Pc.Passes(All(), 1n+p, b, ls, s, fs, g), h, i => passes(1n+p, a, ls, s, fs, g, i), i => passes(1n+p, b, ls, s, fs, g, i))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d} h:
      i.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Ps.In.made(Nt.State.cell(s, t, ws), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), ws => Ps.In.made(Ck.State.cell(All(), s, t, ws), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), h, +ws => i => i.made(Ck.State.cell(All(), s, t, ws), Nt.State.cell(s, t, ws), s.cell(s, t, ws), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), i, +w => +u => j => passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g, j)))
    case 1n+(+p) Nt.Ins.store{+a, +i0, +e, +d} h:
      i.adr(Nt.Wd.plus(Ck.State.exp(All(), s, a, ls), i0), Nt.Wd.plus(Nt.State.exp(s, a, ls), i0), s.adr(s, a, ls, i0), b => Ps.In.word(Nt.State.exp(s, e, ls), w => Ps.In.state(Nt.State.store(s, b, w), u => Ps.Passes(1n+p, d, ls, u, fs, g))), b => Ps.In.word(Ck.State.exp(All(), s, e, ls), w => Ps.In.state(Ck.State.store(All(), s, b, w), u => Pc.Passes(All(), 1n+p, d, ls, u, fs, g))), h, +b => i => i.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ps.In.state(Nt.State.store(s, b, w), u => Ps.Passes(1n+p, d, ls, u, fs, g)), w => Ps.In.state(Ck.State.store(All(), s, b, w), u => Pc.Passes(All(), 1n+p, d, ls, u, fs, g)), i, +w => j => i.state(Ck.State.store(All(), s, b, w), Nt.State.store(s, b, w), s.store(s, b, w), u => Ps.Passes(1n+p, d, ls, u, fs, g), u => Pc.Passes(All(), 1n+p, d, ls, u, fs, g), j, +u => l => passes(1n+p, d, ls, u, fs, g, l))))
    case 1n+(+p) Nt.Ins.set{+i0, +e, +d} h:
      i.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ps.Passes(1n+p, d, ls, Nt.State.set(s, i0, w), fs, g), w => Pc.Passes(All(), 1n+p, d, ls, Nt.State.set(s, i0, w), fs, g), h, +w => i => passes(1n+p, d, ls, Nt.State.set(s, i0, w), fs, g, i))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d} h:
      i.place(Nt.Wd.place(Ck.State.exp(All(), s, a, ls), Ck.State.exp(All(), s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.un(Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(All(), s, x, ls), Nt.State.exp(s, x, ls), s.exp(s, a, ls), s.exp(s, x, ls)), q => Ps.In.byte(Nt.State.exp(s, e, ls), b => Ps.In.state(Nt.State.put(s, q, b), u => Ps.Passes(1n+p, d, ls, u, fs, g))), q => Ps.In.byte(Ck.State.exp(All(), s, e, ls), b => Ps.In.state(Ck.State.put(All(), s, q, b), u => Pc.Passes(All(), 1n+p, d, ls, u, fs, g))), h, +q => i => i.byte(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), b => Ps.In.state(Nt.State.put(s, q, b), u => Ps.Passes(1n+p, d, ls, u, fs, g)), b => Ps.In.state(Ck.State.put(All(), s, q, b), u => Pc.Passes(All(), 1n+p, d, ls, u, fs, g)), i, +b => j => i.state(Ck.State.put(All(), s, q, b), Nt.State.put(s, q, b), s.put(s, q, b), u => Ps.Passes(1n+p, d, ls, u, fs, g), u => Pc.Passes(All(), 1n+p, d, ls, u, fs, g), j, +u => l => passes(1n+p, d, ls, u, fs, g, l))))
    case 1n+(+p) Nt.Ins.grow{+e, +d} h:
      i.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), k => Ps.In.made(Nt.State.grow(s, k), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), k => Ps.In.made(Nt.State.grow(s, k), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), h, +k => i => i.made(Nt.State.grow(s, k), Nt.State.grow(s, k), {==}, w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), i, +w => +u => j => passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g, j)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d} h:
      i.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), k => Ps.In.made(Nt.State.flat.grow(s, k), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), k => Ps.In.made(Nt.State.flat.grow(s, k), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), h, +k => i => i.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), {==}, w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), i, +w => +u => j => passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g, j)))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d} h:
      i.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(All(), s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), s.flat(s, e, ls), w => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => i => passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, i))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d} h:
      i.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), s.exp(s, e, ls), w => Ps.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Ps.Passes(1n+p, d, ls, u, fs, g)), w => Ps.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), u => Pc.Passes(All(), 1n+p, d, ls, u, fs, g)), h, +w => i => i.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s.set(s, a, ls, w), u => Ps.Passes(1n+p, d, ls, u, fs, g), u => Pc.Passes(All(), 1n+p, d, ls, u, fs, g), i, +u => j => passes(1n+p, d, ls, u, fs, g, j)))
    case 0n Nt.Ins.call{+f, +es, +d} h:
      Empty.absurd(Pc.Passes(All(), 0n, Nt.Ins.call{f, es, d}, ls, s, fs, g), h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d} h:
      i.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Ps.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ps.In.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g))), ws => Ps.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ps.In.then(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g))), h, +ws => i => i.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), {==}, b => Ps.In.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), b => Ps.In.then(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), i, +b => j => i.then(Ck.Ins.run(All(), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), ins(p, b, ws, s, fs), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), j, +w => +u => l => passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g, l))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d} h:
      i.fix(Ck.State.test(All(), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), s.test(s, o, x, y, ls), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), s.exp(s, a, ls), w => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, w => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, h, +w => i => passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g, i), i => i)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} h:
      i.fix(Ck.State.test(All(), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), s.test(s, o, x, y, ls), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), s.exp(s, a, ls), w => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), z => Ps.In.words(Nt.State.exps(s, es, ls), ws => Ps.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ps.In.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)))), w => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), z => Ps.In.words(Ck.State.exps(All(), s, es, ls), ws => Ps.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ps.In.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)))), h, +w => i => passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, i), i9 => i.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Ps.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ps.In.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g))), ws => Ps.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ps.In.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g))), i9, +ws => i => i.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), {==}, b => Ps.In.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), b => Ps.In.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g)), i, +b => j => i.need(Ck.Ins.run(All(), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), ins(p, b, ws, s, fs), w => u => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), w => u => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g), j, +w => +u => l => passes(1n+p, d, Nt.Wds.snoc(ls, w), u, fs, g, l)))))
    case 0n Nt.Ins.jump{+f, +es} h:
      Empty.absurd(Pc.Passes(All(), 0n, Nt.Ins.jump{f, es}, ls, s, fs, g), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es} h:
      i.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Ps.Enter(p, f, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g)), ws => Ps.Enter(p, f, ws, s, fs, g, b => Pc.Passes(All(), p, b, ws, s, fs, g)), h, +ws => i => i.enter(p, f, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g), b => Pc.Passes(All(), p, b, ws, s, fs, g), i, +b => j => passes(p, b, ws, s, fs, g, j)))
    case 0n Nt.Ins.goto{+i0, +es} h:
      Empty.absurd(Pc.Passes(All(), 0n, Nt.Ins.goto{i0, es}, ls, s, fs, g), h)
    case 1n+(+p) Nt.Ins.goto{+i0, +es} h:
      i.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), s.exps(s, es, ls), ws => Ps.In.word(Nt.State.exp(s, i0, ls), x => Sigma<&2, &2, Nt.Fn, f => Ps.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Ps.Enter(p, f, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g)))>), ws => Ps.In.word(Ck.State.exp(All(), s, i0, ls), x => Sigma<&2, &2, Nt.Fn, f => Ps.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Ps.Enter(p, f, ws, s, fs, g, b => Pc.Passes(All(), p, b, ws, s, fs, g)))>), h, +ws => i => i.word(Ck.State.exp(All(), s, i0, ls), Nt.State.exp(s, i0, ls), s.exp(s, i0, ls), x => Sigma<&2, &2, Nt.Fn, f => Ps.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Ps.Enter(p, f, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g)))>, x => Sigma<&2, &2, Nt.Fn, f => Ps.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Ps.Enter(p, f, ws, s, fs, g, b => Pc.Passes(All(), p, b, ws, s, fs, g)))>, i, +x => j => found(p, x, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g), b => Pc.Passes(All(), p, b, ws, s, fs, g), j, +b => l => passes(p, b, ws, s, fs, g, l))))
    case 0n Nt.Ins.ret{+e} h:
      Empty.absurd(Pc.Passes(All(), 0n, Nt.Ins.ret{e}, ls, s, fs, g), h)
    case 0n Nt.Ins.trap{} h:
      Empty.absurd(Pc.Passes(All(), 0n, Nt.Ins.trap{}, ls, s, fs, g), h)
    case 1n+(+p) Nt.Ins.ret{+e} h:
      Empty.absurd(Pc.Passes(All(), 1n+p, Nt.Ins.ret{e}, ls, s, fs, g), h)
    case 1n+(+p) Nt.Ins.trap{} h:
      Empty.absurd(Pc.Passes(All(), 1n+p, Nt.Ins.trap{}, ls, s, fs, g), h)

# FACT: the function where the run stops has a code
def There(g: Ps.Stop, +fs: Ps.Fs()) -> Data:
  match g:
    case Ps.Stop{_, +f, +ws, _}:
      Sigma<&2, &2, Nt.Ins, c => {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}>

def t.if(b: Bool, +p: Nat, +f: Nt.Fn, +ws: Ck.Words(), +s: Nt.State, +fs: Ps.Fs(), +g: Ps.Stop, +c: Nt.Ins, -P: Data, +e: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}, h: Ps.Pick(b, {Ps.Stop{p, f, ws, s} == g : Ps.Stop}, P), next: P -> There(g, fs)) -> There(g, fs):
  match b:
    case True{}:
      %h : There(_, fs)
      (c, e)
    case False{}:
      next(h)

def t.enter(+p: Nat, +f: Nt.Fn, +ws: Ck.Words(), +s: Nt.State, +fs: Ps.Fs(), +g: Ps.Stop, -P: Nt.Ins -> Data, h: Ps.Enter(p, f, ws, s, fs, g, P), next: @+c: Nt.Ins -> P(c) -> There(g, fs)) -> There(g, fs):
  (+c, (+e, (+b, i))) = h
  t.if(b, p, f, ws, s, fs, g, c, P(c), e, i, next(c))

def t.named(+p: Nat, +x: Nt.Wd, +ws: Ck.Words(), +s: Nt.State, +fs: Ps.Fs(), +g: Ps.Stop, -P: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => Ps.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Ps.Enter(p, f, ws, s, fs, g, P))>, next: @+c: Nt.Ins -> P(c) -> There(g, fs)) -> There(g, fs):
  (+f, (a, i)) = h
  t.enter(p, f, ws, s, fs, g, P, i, next)

def there(n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: Ps.Fs(), +g: Ps.Stop, h: Ps.Passes(n, c, ls, s, fs, g)) -> There(g, fs):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Ps.in.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ps.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => There(g, fs), h, +w => k => there(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      Ps.in.if(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(n0, a, ls, s, fs), u => Nt.Ins.run(n0, b, ls, s, fs), u => Ps.Passes(n0, a, ls, s, fs, g), u => Ps.Passes(n0, b, ls, s, fs, g), r => There(g, fs), h, k => there(n0, a, ls, s, fs, g, k), k => there(n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Ps.in.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Ps.In.made(Nt.State.cell(s, t, ws), w => s2 => Ps.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => There(g, fs), h, +ws => k =>
        Ps.in.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ps.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => There(g, fs), k, +w => +s2 => l => there(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Ps.in.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), b => Ps.In.word(Nt.State.exp(s, e, ls), w => Ps.In.state(Nt.State.store(s, b, w), s2 => Ps.Passes(n0, d, ls, s2, fs, g))), r => There(g, fs), h, +b => k =>
        Ps.in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Ps.In.state(Nt.State.store(s, b, w), s2 => Ps.Passes(n0, d, ls, s2, fs, g)), r => There(g, fs), k, +w => l =>
          Ps.in.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Ps.Passes(n0, d, ls, s2, fs, g), r => There(g, fs), l, +s2 => m => there(n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Ps.in.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => Ps.Passes(n0, d, ls, Nt.State.set(s, i, w), fs, g), r => There(g, fs), h, +w => k => there(n0, d, ls, Nt.State.set(s, i, w), fs, g, k))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Ps.in.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q => Ps.In.byte(Nt.State.exp(s, e, ls), b => Ps.In.state(Nt.State.put(s, q, b), s2 => Ps.Passes(n0, d, ls, s2, fs, g))), r => There(g, fs), h, +q => k =>
        Ps.in.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), b => Ps.In.state(Nt.State.put(s, q, b), s2 => Ps.Passes(n0, d, ls, s2, fs, g)), r => There(g, fs), k, +b => l =>
          Ps.in.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Ps.Passes(n0, d, ls, s2, fs, g), r => There(g, fs), l, +s2 => m => there(n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Ps.in.num(Nt.State.exp(s, e, ls), k0 => Nt.Res.made(Nt.State.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Ps.In.made(Nt.State.grow(s, k0), w => s2 => Ps.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => There(g, fs), h, +k0 => k =>
        Ps.in.made(Nt.State.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ps.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => There(g, fs), k, +w => +s2 => l => there(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Ps.in.num(Nt.State.exp(s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Ps.In.made(Nt.State.flat.grow(s, k0), w => s2 => Ps.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => There(g, fs), h, +k0 => k =>
        Ps.in.made(Nt.State.flat.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ps.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => There(g, fs), k, +w => +s2 => l => there(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Ps.in.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ps.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => There(g, fs), h, +w => k => there(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Ps.in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Ps.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Ps.Passes(n0, d, ls, s2, fs, g)), r => There(g, fs), h, +w => k =>
        Ps.in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Ps.Passes(n0, d, ls, s2, fs, g), r => There(g, fs), k, +s2 => l => there(n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Empty.absurd(There(g, fs), h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Ps.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Ps.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ps.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => There(g, fs), h, +ws => k =>
        Ps.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Ps.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => There(g, fs), k, +b => l =>
          Ps.in.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => There(g, fs), l, +w => +s2 => m => there(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Ps.in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => Ps.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, r => There(g, fs), h, +w => k => there(0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => Empty.absurd(There(g, fs), k))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Ps.in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        u => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g),
        u => Ps.In.words(Nt.State.exps(s, es, ls), +ws => Ps.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ps.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), r => There(g, fs), h, +w => k => there(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 =>
        Ps.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Ps.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ps.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => There(g, fs), k0, +ws => k =>
          Ps.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Ps.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => There(g, fs), k, +b => l =>
            Ps.in.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ps.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => There(g, fs), l, +w => +s2 => m => there(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m)))))
    case 0n Nt.Ins.jump{+f, +es}:
      Empty.absurd(There(g, fs), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Ps.in.words(Nt.State.exps(s, es, ls), +ws => Ps.Fn.run(p, f, ws, s, fs), +ws => Ps.Enter(p, f, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g)), r => There(g, fs), h, +ws => k => t.enter(p, f, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g), k, +b => l => there(p, b, ws, s, fs, g, l)))
    case 0n Nt.Ins.goto{+i, +es}:
      Empty.absurd(There(g, fs), h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Ps.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws => Ps.In.word(Nt.State.exp(s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Ps.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Ps.Enter(p, f, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g)))>), r => There(g, fs), h, +ws => k =>
        Ps.in.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), x => Sigma<&2, &2, Nt.Fn, f => Ps.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Ps.Enter(p, f, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g)))>, r => There(g, fs), k, +x => l => t.named(p, x, ws, s, fs, g, b => Ps.Passes(p, b, ws, s, fs, g), l, +b => m => there(p, b, ws, s, fs, g, m))))
    case 0n Nt.Ins.ret{+e}:
      Empty.absurd(There(g, fs), h)
    case 1n+(+p) Nt.Ins.ret{+e}:
      Empty.absurd(There(g, fs), h)
    case 0n Nt.Ins.trap{}:
      Empty.absurd(There(g, fs), h)
    case 1n+(+p) Nt.Ins.trap{}:
      Empty.absurd(There(g, fs), h)
