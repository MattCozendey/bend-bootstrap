import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./checked.bend as Ck

# What a run that keeps a rule computes is what the plain run computes
# ====================================================================

def Wds() -> Data:
  List<&2, Nt.Wd>

def Mu() -> Data:
  Maybe<&2, Nt.Wd>

# b has each result that a has
def Under(-A: Data, +a: Maybe<&2, A>, +b: Maybe<&2, A>) -> Data:
  Either<&2, &2, {a == None{} : Maybe<&2, A>}, {a == b : Maybe<&2, A>}>

def use(-A: Data, +a: Maybe<&2, A>, +b: Maybe<&2, A>, +x: A, u: Under(A, a, b), +e: {a == Some{x} : Maybe<&2, A>}) -> {b == Some{x} : Maybe<&2, A>}:
  match u:
    case Inl{+n}:
      K.none.some(A, {b == Some{x} : Maybe<&2, A>}, x, (%n : {_ == Some{x} : Maybe<&2, A>}; e))
    case Inr{+q}:
      %q : {_ == Some{x} : Maybe<&2, A>}
      e

# the value v was used by f: a none stays a none
def then(-A: Data, -B: Data, -f: Maybe<&2, A> -> Maybe<&2, B>, +a: Maybe<&2, A>, +b: Maybe<&2, A>, u: Under(A, a, b), +n: {f(None{}) == None{} : Maybe<&2, B>}) -> Under(B, f(a), f(b)):
  match u:
    case Inl{+e}:
      %Equal.sym(Maybe<&2, A>, a, None{}, e) : Under(B, f(_), f(b))
      Inl{n}
    case Inr{+e}:
      %e : Under(B, f(a), f(_))
      Inr{{==}}

def trans(-A: Data, +a: Maybe<&2, A>, +b: Maybe<&2, A>, +c: Maybe<&2, A>, u: Under(A, a, b), v: Under(A, b, c)) -> Under(A, a, c):
  match u:
    case Inl{e}:
      Inl{e}
    case Inr{+e}:
      %Equal.sym(Maybe<&2, A>, a, b, e) : Under(A, _, c)
      v

def pick(-A: Data, b: Bool, +x: Maybe<&2, A>) -> Under(A, Bool.pick(Maybe<&2, A>, b, x, None{}), x):
  match b:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

# Expressions
# -----------

def load(w: Mu(), +q: Ck.Rule, +m: Wds(), +pg: Nat, +i: Nat) -> Under(Nt.Wd, Ck.Exp.load.run(q, m, pg, w, i), Nt.Exp.load.run(m, pg, w, i)):
  match w:
    case Some{+x}:
      pick(Nt.Wd, Ck.Ok(q, Ck.Adr(x, i)), Nt.Mem.load(m, pg, x, i))
    case None{}:
      Inl{{==}}

def raw(+x: Mu(), +y: Mu(), +i: Nat, u: Under(Nt.Wd, x, y)) -> Under(Nt.Wd, Nt.Raw.get(x, i), Nt.Raw.get(y, i)):
  then(Nt.Wd, Nt.Wd, z => Nt.Raw.get(z, i), x, y, u, {==})

def byte(p: Nt.Place, +q: Ck.Rule, +m: Wds(), +pg: Nat) -> Under(Nt.Wd, Ck.Mem.byte(q, m, pg, p), Nt.Mem.byte(m, pg, p)):
  match p:
    case Nt.Place{+a, +i}:
      raw(Ck.Mem.load(q, m, pg, Nt.Wd.adr{a}, 0n), Nt.Mem.load(m, pg, Nt.Wd.adr{a}, 0n), i, pick(Nt.Wd, Ck.Ok(q, Nat.add(0n, a)), Nt.Mem.load(m, pg, Nt.Wd.adr{a}, 0n)))

def field.if(ok: Bool, +w: Nt.Wd, +q: Ck.Rule, +m: Wds(), +pg: Nat, +i: Nat) -> Under(Nt.Wd, Ck.Exp.field.if(q, ok, m, pg, w, i), Nt.Exp.field.if(ok, m, pg, w, i)):
  match ok w:
    case False{} _:
      Inr{{==}}
    case True{} Nt.Wd.ptr{+a0, +a1, +a2, +a3}:
      pick(Nt.Wd, Ck.Ok(q, Nat.add(i, a2)), Nt.Mem.load(m, pg, Nt.Wd.ptr{a0, a1, a2, a3}, i))
    case True{} Nt.Wd.ctor{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.odd{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.lab{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.rfl{}:
      Inr{{==}}
    case True{} Nt.Wd.opq{}:
      Inr{{==}}
    case True{} Nt.Wd.nil{}:
      Inr{{==}}
    case True{} Nt.Wd.nat{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.word{+a0, +a1}:
      Inr{{==}}
    case True{} Nt.Wd.u32{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.fun{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.exp{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.none{}:
      Inr{{==}}
    case True{} Nt.Wd.hdr{+a0, +a1}:
      Inr{{==}}
    case True{} Nt.Wd.fwd{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.adr{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.num{+a0}:
      Inr{{==}}
    case True{} Nt.Wd.arr{+a0, +a1, +a2, +a3}:
      Inr{{==}}
    case True{} Nt.Wd.flat{+a0, +a1}:
      Inr{{==}}
    case True{} Nt.Wd.slot{+a0, +a1}:
      Inr{{==}}
    case True{} Nt.Wd.raw{+a0}:
      Inr{{==}}

def field(w: Mu(), +q: Ck.Rule, +m: Wds(), +pg: Nat, +k: List<&2, Word(8n)>, +i: Nat) -> Under(Nt.Wd, Ck.Exp.field.run(q, m, pg, k, w, i), Nt.Exp.field.run(m, pg, k, w, i)):
  match w:
    case Some{+x}:
      field.if(Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), x, q, m, pg, i)
    case None{}:
      Inl{{==}}

def byte.none(a: Mu(), +m: Wds(), +pg: Nat) -> {Nt.Exp.byte.run(m, pg, a, None{}) == None{} : Mu()}:
  match a:
    case None{}:
      {==}
    case Some{Nt.Wd.ptr{+a0, +a1, +a2, +a3}}:
      {==}
    case Some{Nt.Wd.ctor{+a0}}:
      {==}
    case Some{Nt.Wd.odd{+a0}}:
      {==}
    case Some{Nt.Wd.lab{+a0}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{+a0}}:
      {==}
    case Some{Nt.Wd.word{+a0, +a1}}:
      {==}
    case Some{Nt.Wd.u32{+a0}}:
      {==}
    case Some{Nt.Wd.fun{+a0}}:
      {==}
    case Some{Nt.Wd.exp{+a0}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{+a0, +a1}}:
      {==}
    case Some{Nt.Wd.fwd{+a0}}:
      {==}
    case Some{Nt.Wd.adr{+a0}}:
      {==}
    case Some{Nt.Wd.num{+a0}}:
      {==}
    case Some{Nt.Wd.arr{+a0, +a1, +a2, +a3}}:
      {==}
    case Some{Nt.Wd.flat{+a0, +a1}}:
      {==}
    case Some{Nt.Wd.slot{+a0, +a1}}:
      {==}
    case Some{Nt.Wd.raw{+a0}}:
      {==}

def byte.at(b: Mu(), +n: Nat, +q: Ck.Rule, +m: Wds(), +pg: Nat) -> Under(Nt.Wd, Ck.Exp.byte.run(q, m, pg, Some{Nt.Wd.adr{n}}, b), Nt.Exp.byte.run(m, pg, Some{Nt.Wd.adr{n}}, b)):
  match b:
    case None{}:
      Inl{{==}}
    case Some{Nt.Wd.ptr{+a0, +a1, +a2, +a3}}:
      Inl{{==}}
    case Some{Nt.Wd.ctor{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.odd{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.lab{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.rfl{}}:
      Inl{{==}}
    case Some{Nt.Wd.opq{}}:
      Inl{{==}}
    case Some{Nt.Wd.nil{}}:
      Inl{{==}}
    case Some{Nt.Wd.nat{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.word{+a0, +a1}}:
      Inl{{==}}
    case Some{Nt.Wd.u32{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.fun{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.exp{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.none{}}:
      Inl{{==}}
    case Some{Nt.Wd.hdr{+a0, +a1}}:
      Inl{{==}}
    case Some{Nt.Wd.fwd{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.adr{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.num{+a0}}:
      byte(Nt.Place.of(a0, n), q, m, pg)
    case Some{Nt.Wd.arr{+a0, +a1, +a2, +a3}}:
      Inl{{==}}
    case Some{Nt.Wd.flat{+a0, +a1}}:
      Inl{{==}}
    case Some{Nt.Wd.slot{+a0, +a1}}:
      Inl{{==}}
    case Some{Nt.Wd.raw{+a0}}:
      Inl{{==}}

def byte.run(a: Mu(), +b: Mu(), +q: Ck.Rule, +m: Wds(), +pg: Nat) -> Under(Nt.Wd, Ck.Exp.byte.run(q, m, pg, a, b), Nt.Exp.byte.run(m, pg, a, b)):
  match a:
    case None{}:
      Inl{{==}}
    case Some{Nt.Wd.ptr{+a0, +a1, +a2, +a3}}:
      Inl{{==}}
    case Some{Nt.Wd.ctor{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.odd{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.lab{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.rfl{}}:
      Inl{{==}}
    case Some{Nt.Wd.opq{}}:
      Inl{{==}}
    case Some{Nt.Wd.nil{}}:
      Inl{{==}}
    case Some{Nt.Wd.nat{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.word{+a0, +a1}}:
      Inl{{==}}
    case Some{Nt.Wd.u32{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.fun{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.exp{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.none{}}:
      Inl{{==}}
    case Some{Nt.Wd.hdr{+a0, +a1}}:
      Inl{{==}}
    case Some{Nt.Wd.fwd{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.adr{+a0}}:
      byte.at(b, a0, q, m, pg)
    case Some{Nt.Wd.num{+a0}}:
      Inl{{==}}
    case Some{Nt.Wd.arr{+a0, +a1, +a2, +a3}}:
      Inl{{==}}
    case Some{Nt.Wd.flat{+a0, +a1}}:
      Inl{{==}}
    case Some{Nt.Wd.slot{+a0, +a1}}:
      Inl{{==}}
    case Some{Nt.Wd.raw{+a0}}:
      Inl{{==}}

# of two values
def two(-A: Data, -B: Data, -C: Data, -f: Maybe<&2, A> -> Maybe<&2, B> -> Maybe<&2, C>, +a: Maybe<&2, A>, +a2: Maybe<&2, A>, +b: Maybe<&2, B>, +b2: Maybe<&2, B>, u: Under(A, a, a2), v: Under(B, b, b2),
  +l: {f(None{})(b) == None{} : Maybe<&2, C>}, +r: {f(a)(None{}) == None{} : Maybe<&2, C>}) -> Under(C, f(a)(b), f(a2)(b2)):
  match u v:
    case Inl{+e} _:
      Inl{(%Equal.sym(Maybe<&2, A>, a, None{}, e) : {f(_)(b) == None{} : Maybe<&2, C>}; l)}
    case Inr{_} Inl{+g}:
      Inl{(%Equal.sym(Maybe<&2, B>, b, None{}, g) : {f(a)(_) == None{} : Maybe<&2, C>}; r)}
    case Inr{+e} Inr{+g}:
      %e : Under(C, f(a)(b), f(_)(b2))
      %g : Under(C, f(a)(b), f(a)(_))
      Inr{{==}}

def op.none(a: Mu(), +o: Nt.Op) -> {Nt.Exp.op.run(o, a, None{}) == None{} : Mu()}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      {==}

def test.none(a: Mu(), +o: Nt.Test) -> {Nt.Exp.test.run(o, a, None{}) == None{} : Maybe<&2, Bool>}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      {==}

def cons.none(a: Mu()) -> {Nt.Wds.cons(a, None{}) == None{} : Maybe<&2, Wds()>}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      {==}

def test(+o: Nt.Test, +a: Mu(), +a2: Mu(), +b: Mu(), +b2: Mu(), +u: Under(Nt.Wd, a, a2), +v: Under(Nt.Wd, b, b2)) -> Under(Bool, Nt.Exp.test.run(o, a, b), Nt.Exp.test.run(o, a2, b2)):
  two(Nt.Wd, Nt.Wd, Bool, x => y => Nt.Exp.test.run(o, x, y), a, a2, b, b2, u, v, {==}, test.none(a, o))

def if.at(t: Maybe<&2, Bool>, +a: Mu(), +a2: Mu(), +b: Mu(), +b2: Mu(), u: Under(Nt.Wd, a, a2), v: Under(Nt.Wd, b, b2)) -> Under(Nt.Wd, Nt.Exp.if.run(t, a, b), Nt.Exp.if.run(t, a2, b2)):
  match t:
    case Some{True{}}:
      u
    case Some{False{}}:
      v
    case None{}:
      Inl{{==}}

# LEMMA exp, exps: a word that the checked expression has is the word of the plain one
def exp(e: Nt.Exp, +q: Ck.Rule, +ls: Wds(), +m: Wds(), +gs: Wds(), +pg: Nat) -> Under(Nt.Wd, Ck.Exp.run(q, e, ls, m, gs, pg), Nt.Exp.run(e, ls, m, gs, pg)):
  match e:
    case Nt.Exp.loc{_}:
      Inr{{==}}
    case Nt.Exp.imm{_}:
      Inr{{==}}
    case Nt.Exp.reg{_}:
      Inr{{==}}
    case Nt.Exp.load{+x, +i}:
      +a = Ck.Exp.run(q, x, ls, m, gs, pg)
      +b = Nt.Exp.run(x, ls, m, gs, pg)
      trans(Nt.Wd, Ck.Exp.load.run(q, m, pg, a, i), Nt.Exp.load.run(m, pg, a, i), Nt.Exp.load.run(m, pg, b, i), load(a, q, m, pg, i), then(Nt.Wd, Nt.Wd, z => Nt.Exp.load.run(m, pg, z, i), a, b, exp(x, q, ls, m, gs, pg), {==}))
    case Nt.Exp.field{+k, +x, +i}:
      +a = Ck.Exp.run(q, x, ls, m, gs, pg)
      +b = Nt.Exp.run(x, ls, m, gs, pg)
      trans(Nt.Wd, Ck.Exp.field.run(q, m, pg, k, a, i), Nt.Exp.field.run(m, pg, k, a, i), Nt.Exp.field.run(m, pg, k, b, i), field(a, q, m, pg, k, i), then(Nt.Wd, Nt.Wd, z => Nt.Exp.field.run(m, pg, k, z, i), a, b, exp(x, q, ls, m, gs, pg), {==}))
    case Nt.Exp.byte{+x, +y}:
      +a = Ck.Exp.run(q, x, ls, m, gs, pg)
      +b = Ck.Exp.run(q, y, ls, m, gs, pg)
      +a2 = Nt.Exp.run(x, ls, m, gs, pg)
      +b2 = Nt.Exp.run(y, ls, m, gs, pg)
      trans(Nt.Wd, Ck.Exp.byte.run(q, m, pg, a, b), Nt.Exp.byte.run(m, pg, a, b), Nt.Exp.byte.run(m, pg, a2, b2), byte.run(a, b, q, m, pg),
        two(Nt.Wd, Nt.Wd, Nt.Wd, v => w => Nt.Exp.byte.run(m, pg, v, w), a, a2, b, b2, exp(x, q, ls, m, gs, pg), exp(y, q, ls, m, gs, pg), {==}, byte.none(a, m, pg)))
    case Nt.Exp.op{+o, +x, +y}:
      +a = Ck.Exp.run(q, x, ls, m, gs, pg)
      +b = Ck.Exp.run(q, y, ls, m, gs, pg)
      two(Nt.Wd, Nt.Wd, Nt.Wd, v => w => Nt.Exp.op.run(o, v, w), a, Nt.Exp.run(x, ls, m, gs, pg), b, Nt.Exp.run(y, ls, m, gs, pg), exp(x, q, ls, m, gs, pg), exp(y, q, ls, m, gs, pg), {==}, op.none(a, o))
    case Nt.Exp.if{+o, +x, +y, +c, +d}:
      +a = Ck.Exp.run(q, x, ls, m, gs, pg)
      +b = Ck.Exp.run(q, y, ls, m, gs, pg)
      +a2 = Nt.Exp.run(x, ls, m, gs, pg)
      +b2 = Nt.Exp.run(y, ls, m, gs, pg)
      +t = Nt.Exp.test.run(o, a, b)
      +t2 = Nt.Exp.test.run(o, a2, b2)
      +c1 = Ck.Exp.run(q, c, ls, m, gs, pg)
      +d1 = Ck.Exp.run(q, d, ls, m, gs, pg)
      +c2 = Nt.Exp.run(c, ls, m, gs, pg)
      +d2 = Nt.Exp.run(d, ls, m, gs, pg)
      trans(Nt.Wd, Nt.Exp.if.run(t, c1, d1), Nt.Exp.if.run(t, c2, d2), Nt.Exp.if.run(t2, c2, d2), if.at(t, c1, c2, d1, d2, exp(c, q, ls, m, gs, pg), exp(d, q, ls, m, gs, pg)),
        then(Bool, Nt.Wd, z => Nt.Exp.if.run(z, c2, d2), t, t2, test(o, a, a2, b, b2, exp(x, q, ls, m, gs, pg), exp(y, q, ls, m, gs, pg)), {==}))

def exps(es: List<&2, Nt.Exp>, +q: Ck.Rule, +ls: Wds(), +m: Wds(), +gs: Wds(), +pg: Nat) -> Under(Wds(), Ck.Exp.runs(q, es, ls, m, gs, pg), Nt.Exp.runs(es, ls, m, gs, pg)):
  match es:
    case Nil{}:
      Inr{{==}}
    case Con{+e, +rest}:
      +a = Ck.Exp.run(q, e, ls, m, gs, pg)
      two(Nt.Wd, Wds(), Wds(), v => w => Nt.Wds.cons(v, w), a, Nt.Exp.run(e, ls, m, gs, pg), Ck.Exp.runs(q, rest, ls, m, gs, pg), Nt.Exp.runs(rest, ls, m, gs, pg), exp(e, q, ls, m, gs, pg), exps(rest, q, ls, m, gs, pg), {==}, cons.none(a))
