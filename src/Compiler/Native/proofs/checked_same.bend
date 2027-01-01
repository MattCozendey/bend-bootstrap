# A checked run that has a result is the run
# ==========================================
#
# For each rule o of ./checked.bend: a run of it is wrong, or it is the run of ../impl.bend (FACT ins). The same for the run up to its first jump, of ./leg.bend (Run, FACT leg). Made by handover/inside/checked_same.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./leg.bend as Leg
import ./checked.bend as Ck
import ./same_res.bend as Sm
import ../../Runtime/proofs/bulk_mark.bend as Bm

def Either2(-A: Data, -B: Data) -> Data:
  Either<&2, &2, A, B>

# x is no value, or it is y
def Un(-A: Data, +x: Maybe<&2, A>, +y: Maybe<&2, A>) -> Data:
  Either2({x == None{} : Maybe<&2, A>}, {x == y : Maybe<&2, A>})

# r is wrong, or it is p
# r does not come to an end: it is wrong, or it takes more steps
def Bad(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      False{}
    case Nt.Res.trap{}:
      False{}
    case Nt.Res.wrong{}:
      True{}
    case Nt.Res.more{}:
      True{}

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

def pick(-A: Data, b: Bool, -x: Maybe<&2, A>) -> Un(A, Bool.pick(Maybe<&2, A>, b, x, None{}), x):
  match b:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

def both(-A: Data, -B: Data, -C: Data, -x: Maybe<&2, A>, -x2: Maybe<&2, A>, -y: Maybe<&2, B>, -y2: Maybe<&2, B>, -H: Maybe<&2, A> -> Maybe<&2, B> -> Maybe<&2, C>, hx: Un(A, x, x2), hy: Un(B, y, y2), z1: {H(None{}, y) == None{} : Maybe<&2, C>}, z2: {H(x, None{}) == None{} : Maybe<&2, C>}) -> Un(C, H(x, y), H(x2, y2)):
  chain(A, C, x, x2, a => H(a, y), a => H(a, y2), hx, z1, chain(B, C, y, y2, b => H(x, b), b => H(x, b), hy, z2, Inr{{==}}))

# Expressions
# -----------

def load(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Un(Nt.Wd, Ck.Mem.load(o, m, pages, w, i), Nt.Mem.load(m, pages, w, i)):
  pick(Nt.Wd, Ck.Ok(o, Ck.Adr(w, i)), Nt.Mem.load(m, pages, w, i))

def byte(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, p: Nt.Place) -> Un(Nt.Wd, Ck.Mem.byte(o, m, pages, p), Nt.Mem.byte(m, pages, p)):
  match p:
    case Nt.Place{+a, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Mem.load(o, m, pages, Nt.Wd.adr{a}, 0n), Nt.Mem.load(m, pages, Nt.Wd.adr{a}, 0n), w => Nt.Raw.get(w, i), w => Nt.Raw.get(w, i), load(o, m, pages, Nt.Wd.adr{a}, 0n), {==}, Inr{{==}})

def load.of(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Un(Nt.Wd, Ck.Exp.load.run(o, m, pages, w, i), Nt.Exp.load.run(m, pages, w, i)):
  match w:
    case Some{+x}:
      load(o, m, pages, x, i)
    case None{}:
      Inl{{==}}

def field.if(+o: Ck.Rule, ok: Bool, +m: Ck.Words(), +pages: Nat, w: Nt.Wd, +i: Nat) -> Un(Nt.Wd, Ck.Exp.field.if(o, ok, m, pages, w, i), Nt.Exp.field.if(ok, m, pages, w, i)):
  match ok w:
    case False{} _:
      Inl{{==}}
    case True{} Nt.Wd.ptr{+t, +d, +a, +u}:
      load(o, m, pages, Nt.Wd.ptr{t, d, a, u}, i)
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

def field.of(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, +k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Un(Nt.Wd, Ck.Exp.field.run(o, m, pages, k, w, i), Nt.Exp.field.run(m, pages, k, w, i)):
  match w:
    case Some{+x}:
      field.if(o, Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, pages, x, i)
    case None{}:
      Inl{{==}}

def byte.at(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, +b: Nat, y: Nt.Wd) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, Some{Nt.Wd.adr{b}}, Some{y}), Nt.Exp.byte.run(m, pages, Some{Nt.Wd.adr{b}}, Some{y})):
  match y:
    case Nt.Wd.num{+n}:
      byte(o, m, pages, Nt.Place.of(n, b))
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

def byte.in(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, x: Nt.Wd, +y: Nt.Wd) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, Some{x}, Some{y}), Nt.Exp.byte.run(m, pages, Some{x}, Some{y})):
  match x:
    case Nt.Wd.adr{+b}:
      byte.at(o, m, pages, b, y)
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

def byte.none.at(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, x: Nt.Wd) -> {Ck.Exp.byte.run(o, m, pages, Some{x}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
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

def byte.none(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>) -> {Ck.Exp.byte.run(o, m, pages, x, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Some{+a}:
      byte.none.at(o, m, pages, a)
    case None{}:
      {==}

def byte.first(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, y: Maybe<&2, Nt.Wd>) -> {Ck.Exp.byte.run(o, m, pages, None{}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def byte.of(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>, y: Maybe<&2, Nt.Wd>) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, x, y), Nt.Exp.byte.run(m, pages, x, y)):
  match x y:
    case Some{+a} Some{+b}:
      byte.in(o, m, pages, a, b)
    case Some{+a} None{}:
      Inl{byte.none.at(o, m, pages, a)}
    case None{} +b:
      Inl{byte.first(o, m, pages, b)}

def byte.un(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, +x: Maybe<&2, Nt.Wd>, -x2: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, -y2: Maybe<&2, Nt.Wd>, hx: Un(Nt.Wd, x, x2), hy: Un(Nt.Wd, y, y2)) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, x, y), Nt.Exp.byte.run(m, pages, x2, y2)):
  chain(Nt.Wd, Nt.Wd, x, x2, a => Ck.Exp.byte.run(o, m, pages, a, y), a => Nt.Exp.byte.run(m, pages, a, y2), hx, byte.first(o, m, pages, y),
    chain(Nt.Wd, Nt.Wd, y, y2, b => Ck.Exp.byte.run(o, m, pages, x, b), b => Nt.Exp.byte.run(m, pages, x, b), hy, byte.none(o, m, pages, x), byte.of(o, m, pages, x, y)))

def if.same(t: Maybe<&2, Bool>, -a: Maybe<&2, Nt.Wd>, -a2: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -b2: Maybe<&2, Nt.Wd>, ha: Un(Nt.Wd, a, a2), hb: Un(Nt.Wd, b, b2)) -> Un(Nt.Wd, Nt.Exp.if.run(t, a, b), Nt.Exp.if.run(t, a2, b2)):
  match t:
    case Some{True{}}:
      ha
    case Some{False{}}:
      hb
    case None{}:
      Inl{{==}}

# FACT
def exp(+o: Ck.Rule, e: Nt.Exp, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat) -> Un(Nt.Wd, Ck.Exp.run(o, e, ls, m, gs, pages), Nt.Exp.run(e, ls, m, gs, pages)):
  match e:
    case Nt.Exp.loc{_}:
      Inr{{==}}
    case Nt.Exp.imm{_}:
      Inr{{==}}
    case Nt.Exp.reg{_}:
      Inr{{==}}
    case Nt.Exp.load{+x, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), w => Ck.Exp.load.run(o, m, pages, w, i), w => Nt.Exp.load.run(m, pages, w, i), exp(o, x, ls, m, gs, pages), {==}, load.of(o, m, pages, Ck.Exp.run(o, x, ls, m, gs, pages), i))
    case Nt.Exp.field{+k, +x, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), w => Ck.Exp.field.run(o, m, pages, k, w, i), w => Nt.Exp.field.run(m, pages, k, w, i), exp(o, x, ls, m, gs, pages), {==}, field.of(o, m, pages, k, Ck.Exp.run(o, x, ls, m, gs, pages), i))
    case Nt.Exp.byte{+x, +y}:
      byte.un(o, m, pages, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp(o, x, ls, m, gs, pages), exp(o, y, ls, m, gs, pages))
    case Nt.Exp.op{+p, +x, +y}:
      op.un(p, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp(o, x, ls, m, gs, pages), exp(o, y, ls, m, gs, pages))
    case Nt.Exp.if{+p, +x, +y, +a, +b}:
      +t = Nt.Exp.test.run(p, Ck.Exp.run(o, x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages))
      chain(Bool, Nt.Wd, t, Nt.Exp.test.run(p, Nt.Exp.run(x, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages)), v => Nt.Exp.if.run(v, Ck.Exp.run(o, a, ls, m, gs, pages), Ck.Exp.run(o, b, ls, m, gs, pages)), v => Nt.Exp.if.run(v, Nt.Exp.run(a, ls, m, gs, pages), Nt.Exp.run(b, ls, m, gs, pages)),
        test.un(p, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp(o, x, ls, m, gs, pages), exp(o, y, ls, m, gs, pages)), {==},
        if.same(t, Ck.Exp.run(o, a, ls, m, gs, pages), Nt.Exp.run(a, ls, m, gs, pages), Ck.Exp.run(o, b, ls, m, gs, pages), Nt.Exp.run(b, ls, m, gs, pages), exp(o, a, ls, m, gs, pages), exp(o, b, ls, m, gs, pages)))

def exps(+o: Ck.Rule, es: List<&2, Nt.Exp>, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat) -> Un(List<&2, Nt.Wd>, Ck.Exp.runs(o, es, ls, m, gs, pages), Nt.Exp.runs(es, ls, m, gs, pages)):
  match es:
    case Nil{}:
      Inr{{==}}
    case Con{+e, +rest}:
      cons.un(Ck.Exp.run(o, e, ls, m, gs, pages), Nt.Exp.run(e, ls, m, gs, pages), Ck.Exp.runs(o, rest, ls, m, gs, pages), Nt.Exp.runs(rest, ls, m, gs, pages), exp(o, e, ls, m, gs, pages), exps(o, rest, ls, m, gs, pages))

# FACT
def s.exp(+o: Ck.Rule, s: Nt.State, +e: Nt.Exp, +ls: Ck.Words()) -> Un(Nt.Wd, Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls)):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exp(o, e, ls, m, gs, pages)

def s.exps(+o: Ck.Rule, s: Nt.State, +es: List<&2, Nt.Exp>, +ls: Ck.Words()) -> Un(List<&2, Nt.Wd>, Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls)):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exps(o, es, ls, m, gs, pages)

def s.test(+o: Ck.Rule, +s: Nt.State, +t: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: Ck.Words()) -> Un(Bool, Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls)):
  test.un(t, Ck.State.exp(o, s, x, ls), Nt.State.exp(s, x, ls), Ck.State.exp(o, s, y, ls), Nt.State.exp(s, y, ls), s.exp(o, s, x, ls), s.exp(o, s, y, ls))

def s.store(+o: Ck.Rule, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Un(Nt.State, Ck.State.store(o, s, a, w), Nt.State.store(s, a, w)):
  pick(Nt.State, Ck.Put.ok(o, a), Nt.State.store(s, a, w))

def s.put.of(+o: Ck.Rule, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Un(Nt.State, Ck.State.put.of(o, w, s, a), Nt.State.put.of(w, s, a)):
  match w:
    case Some{+x}:
      pick(Nt.State, Ck.Byte.ok(o, a), Nt.State.store(s, a, x))
    case None{}:
      Inl{{==}}

def s.put(+o: Ck.Rule, +s: Nt.State, p: Nt.Place, +b: Word(8n)) -> Un(Nt.State, Ck.State.put(o, s, p, b), Nt.State.put(s, p, b)):
  match p:
    case Nt.Place{+a, +i}:
      s.put.of(o, Nt.Raw.put(i, Nt.State.get(s, a), b), s, a)

def cell.if(b: Bool, -x: Nt.Made) -> Mub(Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}), x):
  match b:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

def s.cell(+o: Ck.Rule, +s: Nt.State, +t: Nt.Cell, +ws: Ck.Words()) -> Mub(Ck.State.cell(o, s, t, ws), Nt.State.cell(s, t, ws)):
  cell.if(Ck.Cell.ok(o, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(s, t, ws))

def s.flat(+o: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +ls: Ck.Words()) -> Un(Nt.Wd, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, a, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, a, ls))):
  chain(Nt.Wd, Nt.Wd, Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), w => Nt.Flat.get(Nt.State.flat(s), w), w => Nt.Flat.get(Nt.State.flat(s), w), s.exp(o, s, a, ls), {==}, Inr{{==}})

def s.set(+o: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +ls: Ck.Words(), +v: Nt.Wd) -> Un(Nt.State, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), v), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), v), s)):
  chain(Nt.Wd, Nt.State, Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), w => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), w, v), s), w => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), w, v), s), s.exp(o, s, a, ls), {==}, Inr{{==}})

def s.adr(+o: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +ls: Ck.Words(), +i: Nat) -> Un(Nat, Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i)):
  chain(Nt.Wd, Nat, Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), w => Nt.Wd.plus(w, i), w => Nt.Wd.plus(w, i), s.exp(o, s, a, ls), {==}, Inr{{==}})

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
      {==}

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
      {==}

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
      {==}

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

def none.or(b: Bool, -x: Maybe<&2, Nt.Fun>) -> Un(Nt.Fun, Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, x), x):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{{==}}

def s.find(+o: Ck.Rule, +fs: List<&2, Nt.Fun>, +f: Nt.Fn) -> Un(Nt.Fun, Ck.Plain.find(o, fs, f), Nt.Fun.find(fs, f)):
  none.or(Ck.Marked(o, f), Nt.Fun.find(fs, f))

def s.named(+o: Ck.Rule, +fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Fn>) -> Un(Nt.Fun, Ck.Plain.named(o, fs, m), Nt.Fun.named(fs, m)):
  match m:
    case Some{+g}:
      s.find(o, fs, g)
    case None{}:
      Inl{{==}}

def s.code(+o: Ck.Rule, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat) -> Un(Nt.Ins, Nt.Fun.code(Ck.Plain.find(o, fs, f), n), Nt.Fun.code(Nt.Fun.find(fs, f), n)):
  chain(Nt.Fun, Nt.Ins, Ck.Plain.find(o, fs, f), Nt.Fun.find(fs, f), a => Nt.Fun.code(a, n), a => Nt.Fun.code(a, n), s.find(o, fs, f), {==}, Inr{{==}})

# all is the run of the whole code from ws and s
def m.same(b: Bool, +all: Nt.Res, +r: Nt.Res, +e: {Sm.Same(all, r) == b : Bool}) -> Sub(Bool.pick(Nt.Res, b, r, Nt.Res.wrong{}), all):
  match b:
    case True{}:
      Inr{Equal.sym(Nt.Res, all, r, Sm.same.eq(all, r, e))}
    case False{}:
      Inl{{==}}

def m.meet(b: Bool, +all: Nt.Res, +r: Nt.Res) -> Sub(Bool.pick(Nt.Res, b, Nt.Res.more{}, Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{})), all):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      m.same(Sm.Same(all, r), all, r, {==})

def m.if(ok: Bool, +all: Nt.Res, +r: Nt.Res) -> Sub(Bool.pick(Nt.Res, ok, Ck.Meet(all, r), Nt.Res.wrong{}), all):
  match ok:
    case True{}:
      m.meet(Ck.Is.more(all) || Ck.Is.more(r), all, r)
    case False{}:
      Inl{{==}}

def m.run(e: Maybe<&2, Bm.Entry>, +ok: Bool, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res) -> Sub(Ck.Mark.run(e, ok, all, go), all):
  match e:
    case Some{Bm.Entry{+ws, +s}}:
      m.if(ok, all, go(ws)(s))
    case None{}:
      Inl{{==}}

def call.if(b: Bool, +o: Ck.Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: Sub(go(ws)(s), all)) -> Sub(Ck.Call.if(b, o, f, ws, s, all, go), all):
  match b:
    case True{}:
      m.run(Bm.Fn.entry(f, ws, s), Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)), all, go)
    case False{}:
      h

# FACT: a call is the run of the whole code
def call(+o: Ck.Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: Sub(go(ws)(s), all)) -> Sub(Ck.Call.run(o, f, ws, s, all, go), all):
  call.if(Ck.Marked(o, f), o, f, ws, s, all, go, h)

# The runs
# --------

# leg.bend, run
def Run(+own9: Ck.Rule, n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Nt.Res.word(Ck.State.exp(own9, s, e, ls), w => Run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Nt.Res.if(Ck.State.test(own9, s, o, x, y, ls), u => Run(own9, n0, h, ls, s, fs), u => Run(own9, n0, m, ls, s, fs))
    case +n0 Nt.Ins.cell{t, es, d}:
      Nt.Res.words(Ck.State.exps(own9, s, es, ls), ws => Nt.Res.made(Ck.State.cell(own9, s, t, ws), w => s2 => Run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Nt.Res.adr(Nt.Wd.plus(Ck.State.exp(own9, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(own9, s, e, ls), w =>
        Nt.Res.state(Ck.State.store(own9, s, b, w), s2 => Run(own9, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{i, e, d}:
      Nt.Res.word(Ck.State.exp(own9, s, e, ls), w => Run(own9, n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Nt.Res.place(Nt.Wd.place(Ck.State.exp(own9, s, a, ls), Ck.State.exp(own9, s, x, ls)), p => Nt.Res.byte(Ck.State.exp(own9, s, e, ls), b =>
        Nt.Res.state(Ck.State.put(own9, s, p, b), s2 => Run(own9, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{e, d}:
      Nt.Res.num(Ck.State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(own9, s, e, ls)), w => Run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Nt.Res.word(Ck.State.exp(own9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(own9, s, a, ls), w), s), s2 => Run(own9, n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Nt.Res.num(Ck.State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.call{+f, es, +d}:
      Nt.Res.words(Ck.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b =>
        Nt.Res.then(Ck.Call.run(own9, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(own9, p, b, ws2, s0, fs)), w => s2 => Run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Nt.Res.fix(Ck.State.test(own9, s, o, x, y, ls), Ck.State.exp(own9, s, a, ls), w => Run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{})
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}:
      Nt.Res.fix(Ck.State.test(own9, s, o, x, y, ls), Ck.State.exp(own9, s, a, ls), w => Run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u =>
        Nt.Res.words(Ck.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(own9, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
          Leg.need(Ck.Ins.run(own9, p, b, ws, s, fs), w => s2 => Run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.jump{+f, es}:
      Nt.Res.words(Ck.State.exps(own9, s, es, ls), +ws => Leg.jump(p, f, ws, s))
    case 0n Nt.Ins.goto{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.goto{i, es}:
      Nt.Res.words(Ck.State.exps(own9, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(own9, s, i, ls), x => Leg.goto(p, x, ws, s)))
    case _ Nt.Ins.ret{e}:
      Nt.Res.word(Ck.State.exp(own9, s, e, ls), w => Leg.done(w, s))
    case _ Nt.Ins.trap{}:
      Nt.Res.trap{}


# FACT
def ins(+o: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Sub(Ck.Ins.run(o, n, c, ls, s, fs), Nt.Ins.run(n, c, ls, s, fs)):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(o, s, t, x, y, ls), z => Ck.Ins.run(o, 0n, h, ls, s, fs), z => Ck.Ins.run(o, 0n, m, ls, s, fs), z => Nt.Ins.run(0n, h, ls, s, fs), z => Nt.Ins.run(0n, m, ls, s, fs), ins(o, 0n, h, ls, s, fs), ins(o, 0n, m, ls, s, fs))
    case 1n+(+p) Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(o, s, t, x, y, ls), z => Ck.Ins.run(o, 1n+p, h, ls, s, fs), z => Ck.Ins.run(o, 1n+p, m, ls, s, fs), z => Nt.Ins.run(1n+p, h, ls, s, fs), z => Nt.Ins.run(1n+p, m, ls, s, fs), ins(o, 1n+p, h, ls, s, fs), ins(o, 1n+p, m, ls, s, fs))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), Nt.State.cell(s, t, ws), s.cell(o, s, t, ws), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), Nt.State.cell(s, t, ws), s.cell(o, s, t, ws), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), s.adr(o, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), u => Nt.Ins.run(0n, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), u => Nt.Ins.run(0n, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), Nt.State.store(s, b, w), s.store(o, s, b, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs), u => Nt.Ins.run(0n, d, ls, u, fs), +u => ins(o, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), s.adr(o, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), u => Nt.Ins.run(1n+p, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), u => Nt.Ins.run(1n+p, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), Nt.State.store(s, b, w), s.store(o, s, b, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs), u => Nt.Ins.run(1n+p, d, ls, u, fs), +u => ins(o, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Ck.Ins.run(o, 0n, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(0n, d, ls, Nt.State.set(s, i, w), fs), +w => ins(o, 0n, d, ls, Nt.State.set(s, i, w), fs))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Ck.Ins.run(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(1n+p, d, ls, Nt.State.set(s, i, w), fs), +w => ins(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.un(Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(o, s, x, ls), Nt.State.exp(s, x, ls), s.exp(o, s, a, ls), s.exp(o, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 0n, d, ls, u, fs))), p9 => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Nt.Ins.run(0n, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 0n, d, ls, u, fs)), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Nt.Ins.run(0n, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), Nt.State.put(s, p9, b), s.put(o, s, p9, b), u => Ck.Ins.run(o, 0n, d, ls, u, fs), u => Nt.Ins.run(0n, d, ls, u, fs), +u => ins(o, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.un(Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(o, s, x, ls), Nt.State.exp(s, x, ls), s.exp(o, s, a, ls), s.exp(o, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs))), p9 => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Nt.Ins.run(1n+p, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs)), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Nt.Ins.run(1n+p, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), Nt.State.put(s, p9, b), s.put(o, s, p9, b), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs), u => Nt.Ins.run(1n+p, d, ls, u, fs), +u => ins(o, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), s.flat(o, s, e, ls), w => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), s.flat(o, s, e, ls), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Ck.Ins.run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Nt.Ins.run(0n, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s.set(o, s, a, ls, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs), u => Nt.Ins.run(0n, d, ls, u, fs), +u => ins(o, 0n, d, ls, u, fs)))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Nt.Ins.run(1n+p, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s.set(o, s, a, ls, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs), u => Nt.Ins.run(1n+p, d, ls, u, fs), +u => ins(o, 1n+p, d, ls, u, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Inr{{==}}, b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), Nt.Ins.run(p, b, ws, s, fs), call(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), ins(o, p, b, ws, s, fs)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, _, _, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), s.exp(o, s, a, ls), w => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, +w => ins(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), Inr{{==}})
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), s.exp(o, s, a, ls), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), +w => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), s.code(o, fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.need(Ck.Ins.run(o, p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), ins(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o, p, b, ws, s, fs)), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), +ws => r.code(Nt.Fun.code(Ck.Plain.find(o, fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), s.code(o, fs, f, List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o, p, b, ws, s, fs), b => Nt.Ins.run(p, b, ws, s, fs), +b => ins(o, p, b, ws, s, fs)))
    case 0n Nt.Ins.goto{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.word(Ck.State.exp(o, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o, p, b, ws, s, fs))), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws => r.word(Ck.State.exp(o, s, i, ls), Nt.State.exp(s, i, ls), s.exp(o, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o, p, b, ws, s, fs)), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), +x => r.goto.at(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), Nt.Fun.named(fs, Nt.Wd.fn(x)), s.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o, p, b, ws, s, fs), b => Nt.Ins.run(p, b, ws, s, fs), +b => ins(o, p, b, ws, s, fs))))
    case 0n Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => Inr{{==}})
    case 1n+(+p) Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => Inr{{==}})
    case 0n Nt.Ins.trap{}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.trap{}:
      Inr{{==}}

# FACT
def leg(+o: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Sub(Run(o, n, c, ls, s, fs), Leg.run(n, c, ls, s, fs)):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Leg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(o, s, t, x, y, ls), z => Run(o, 0n, h, ls, s, fs), z => Run(o, 0n, m, ls, s, fs), z => Leg.run(0n, h, ls, s, fs), z => Leg.run(0n, m, ls, s, fs), leg(o, 0n, h, ls, s, fs), leg(o, 0n, m, ls, s, fs))
    case 1n+(+p) Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(o, s, t, x, y, ls), z => Run(o, 1n+p, h, ls, s, fs), z => Run(o, 1n+p, m, ls, s, fs), z => Leg.run(1n+p, h, ls, s, fs), z => Leg.run(1n+p, m, ls, s, fs), leg(o, 1n+p, h, ls, s, fs), leg(o, 1n+p, m, ls, s, fs))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => u => Leg.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), Nt.State.cell(s, t, ws), s.cell(o, s, t, ws), w => u => Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Leg.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), Nt.State.cell(s, t, ws), s.cell(o, s, t, ws), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), s.adr(o, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Run(o, 0n, d, ls, u, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), u => Leg.run(0n, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), u => Leg.run(0n, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), Nt.State.store(s, b, w), s.store(o, s, b, w), u => Run(o, 0n, d, ls, u, fs), u => Leg.run(0n, d, ls, u, fs), +u => leg(o, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), s.adr(o, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Run(o, 1n+p, d, ls, u, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), u => Leg.run(1n+p, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), u => Leg.run(1n+p, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), Nt.State.store(s, b, w), s.store(o, s, b, w), u => Run(o, 1n+p, d, ls, u, fs), u => Leg.run(1n+p, d, ls, u, fs), +u => leg(o, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Run(o, 0n, d, ls, Nt.State.set(s, i, w), fs), w => Leg.run(0n, d, ls, Nt.State.set(s, i, w), fs), +w => leg(o, 0n, d, ls, Nt.State.set(s, i, w), fs))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Run(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs), w => Leg.run(1n+p, d, ls, Nt.State.set(s, i, w), fs), +w => leg(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.un(Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(o, s, x, ls), Nt.State.exp(s, x, ls), s.exp(o, s, a, ls), s.exp(o, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Run(o, 0n, d, ls, u, fs))), p9 => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Leg.run(0n, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Run(o, 0n, d, ls, u, fs)), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Leg.run(0n, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), Nt.State.put(s, p9, b), s.put(o, s, p9, b), u => Run(o, 0n, d, ls, u, fs), u => Leg.run(0n, d, ls, u, fs), +u => leg(o, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.un(Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(o, s, x, ls), Nt.State.exp(s, x, ls), s.exp(o, s, a, ls), s.exp(o, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Run(o, 1n+p, d, ls, u, fs))), p9 => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Leg.run(1n+p, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Run(o, 1n+p, d, ls, u, fs)), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Leg.run(1n+p, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), Nt.State.put(s, p9, b), s.put(o, s, p9, b), u => Run(o, 1n+p, d, ls, u, fs), u => Leg.run(1n+p, d, ls, u, fs), +u => leg(o, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Leg.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Leg.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Leg.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Leg.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), s.flat(o, s, e, ls), w => Run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Leg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), s.flat(o, s, e, ls), w => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Leg.run(0n, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s.set(o, s, a, ls, w), u => Run(o, 0n, d, ls, u, fs), u => Leg.run(0n, d, ls, u, fs), +u => leg(o, 0n, d, ls, u, fs)))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Leg.run(1n+p, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s.set(o, s, a, ls, w), u => Run(o, 1n+p, d, ls, u, fs), u => Leg.run(1n+p, d, ls, u, fs), +u => leg(o, 1n+p, d, ls, u, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Inr{{==}}, b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), Nt.Ins.run(p, b, ws, s, fs), call(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), ins(o, p, b, ws, s, fs)), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, _, _, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), s.exp(o, s, a, ls), w => Run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, w => Leg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, +w => leg(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), Inr{{==}})
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), s.exp(o, s, a, ls), w => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), w => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), +w => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), s.code(o, fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => l.need(Ck.Ins.run(o, p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), ins(o, p, b, ws, s, fs), w => u => Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Leg.jump(p, f, ws, s), ws => Leg.jump(p, f, ws, s), +ws => Inr{{==}})
    case 0n Nt.Ins.goto{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls), ws => Nt.Res.word(Ck.State.exp(o, s, i, ls), x => Leg.goto(p, x, ws, s)), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), +ws => r.word(Ck.State.exp(o, s, i, ls), Nt.State.exp(s, i, ls), s.exp(o, s, i, ls), x => Leg.goto(p, x, ws, s), x => Leg.goto(p, x, ws, s), +x => Inr{{==}}))
    case 0n Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Leg.done(w, s), w => Leg.done(w, s), +w => Inr{{==}})
    case 1n+(+p) Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), s.exp(o, s, e, ls), w => Leg.done(w, s), w => Leg.done(w, s), +w => Inr{{==}})
    case 0n Nt.Ins.trap{}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.trap{}:
      Inr{{==}}
