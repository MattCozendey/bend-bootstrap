import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/half.bend as H
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/amount.bend as Am
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ./digits.bend as Dg
import ../../../../../Shared/proofs/nums.bend as Nu

# The float nearest to a number, by its definition
# ================================================
#
# Float.round of ../../../../../Shared/num/float.bend looks at the first 26 digits, where the last
# one is also 1 when one after it is, and at the exponent.

def Fits(+w: Nat, +n: Nat) -> Data:
  {N.fits(w, n) == True{} : Bool}

# Digits of words
# ---------------

def jam.word(b: Bool, +w: Nat, +m: Nat) -> {Fl.Float.jam(1n+w, N.from(1n+w, m), b) == N.from(1n+w, Dg.Jam(b, m)) : Word(1n+w)}:
  match b:
    case True{}:
      %Equal.sym(Word(1n+w), N.from(1n+w, m), WCon{Q.odd(m), N.from(w, Q.half(m))}, Q.from.half(m, w)) : {Fl.Float.jam(1n+w, _, True{}) == N.from(1n+w, Q.bit(True{}, Q.half(m))) : Word(1n+w)}
      %Equal.sym(Word(1n+w), N.from(1n+w, Q.bit(True{}, Q.half(m))), WCon{True{}, N.from(w, Q.half(m))}, Q.from.bit(True{}, Q.half(m), w)) : {WCon{Bool.or(Q.odd(m), True{}), N.from(w, Q.half(m))} == _ : Word(1n+w)}
      %Equal.sym(Bool, Bool.or(Q.odd(m), True{}), True{}, K.or.t(Q.odd(m))) : {WCon{_, N.from(w, Q.half(m))} == WCon{True{}, N.from(w, Q.half(m))} : Word(1n+w)}
      {==}
    case False{}:
      %Equal.sym(Word(1n+w), N.from(1n+w, m), WCon{Q.odd(m), N.from(w, Q.half(m))}, Q.from.half(m, w)) : {Fl.Float.jam(1n+w, _, False{}) == _ : Word(1n+w)}
      %Equal.sym(Bool, Bool.or(Q.odd(m), False{}), Q.odd(m), K.or.f(Q.odd(m))) : {WCon{_, N.from(w, Q.half(m))} == WCon{Q.odd(m), N.from(w, Q.half(m))} : Word(1n+w)}
      {==}

def step.word(+w: Nat, +n: Nat, h: Fits(1n+w, n)) -> {Fl.Float.shr_jam.step(1n+w, N.from(1n+w, n)) == N.from(1n+w, Dg.Jam(Q.odd(n), Q.half(n))) : Word(1n+w)}:
  %Equal.sym(Word(1n+w), N.from(1n+w, n), WCon{Q.odd(n), N.from(w, Q.half(n))}, Q.from.half(n, w)) : {Fl.Float.shr_jam.step(1n+w, _) == N.from(1n+w, Dg.Jam(Q.odd(n), Q.half(n))) : Word(1n+w)}
  %Equal.sym(Word(1n+w), Word.shr.pad(w, N.from(w, Q.half(n))), N.from(1n+w, Q.half(n)), Q.pad1(Q.half(n), w, Q.fits.half(n, w, h))) : {Fl.Float.jam(1n+w, _, Q.odd(n)) == N.from(1n+w, Dg.Jam(Q.odd(n), Q.half(n))) : Word(1n+w)}
  jam.word(Q.odd(n), w, Q.half(n))

def jam.fits(b: Bool, +w: Nat, +m: Nat, h: Fits(1n+w, m)) -> Fits(1n+w, Dg.Jam(b, m)):
  match b:
    case True{}:
      Q.fits.bit(True{}, Q.half(m), w, Q.fits.half(m, w, h))
    case False{}:
      h

def step.fits(+w: Nat, +n: Nat, h: Fits(1n+w, n)) -> Fits(1n+w, Dg.Jam(Q.odd(n), Q.half(n))):
  jam.fits(Q.odd(n), w, Q.half(n), Q.half.fits(n, w, h))

def lose.fits(k: Nat, +w: Nat, +n: Nat, h: Fits(1n+w, n)) -> Fits(1n+w, Dg.Lose(k, n)):
  match k:
    case 0n:
      h
    case 1n+p:
      lose.fits(p, w, Dg.Jam(Q.odd(n), Q.half(n)), step.fits(w, n, h))

def lose.word(k: Nat, +w: Nat, +n: Nat, +h: Fits(1n+w, n)) -> {Fl.Float.shr_jam(k, 1n+w, N.from(1n+w, n)) == N.from(1n+w, Dg.Lose(k, n)) : Word(1n+w)}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Word(1n+w), Fl.Float.shr_jam.step(1n+w, N.from(1n+w, n)), N.from(1n+w, Dg.Jam(Q.odd(n), Q.half(n))), step.word(w, n, h)) : {Fl.Float.shr_jam(p, 1n+w, _) == N.from(1n+w, Dg.Lose(p, Dg.Jam(Q.odd(n), Q.half(n)))) : Word(1n+w)}
      lose.word(p, w, Dg.Jam(Q.odd(n), Q.half(n)), step.fits(w, n, h))

# Sizes of words
# --------------

def nil(w: Word(0n)) -> {WNil{} == w : Word(0n)}:
  match w:
    case WNil{}:
      {==}

# fewer bits
def cut(m: Nat, n: Nat, +a: Nat, h: Li.Le(m, n)) -> {Sd.Word.resize(n, m, N.from(n, a)) == N.from(m, a) : Word(m)}:
  match m n:
    case 0n +n:
      %Equal.sym(Word(0n), Sd.Word.resize(n, 0n, N.from(n, a)), WNil{}, W.resize.none(n, N.from(n, a))) : {_ == N.from(0n, a) : Word(0n)}
      nil(N.from(0n, a))
    case 1n+p 0n:
      K.ff({Sd.Word.resize(0n, 1n+p, N.from(0n, a)) == N.from(1n+p, a) : Word(1n+p)}, h)
    case 1n++p 1n++q:
      %Equal.sym(Word(1n+q), N.from(1n+q, a), WCon{Q.odd(a), N.from(q, Q.half(a))}, Q.from.half(a, q)) : {Sd.Word.resize(1n+q, 1n+p, _) == N.from(1n+p, a) : Word(1n+p)}
      %Equal.sym(Word(1n+p), N.from(1n+p, a), WCon{Q.odd(a), N.from(p, Q.half(a))}, Q.from.half(a, p)) : {WCon{Q.odd(a), Sd.Word.resize(q, p, N.from(q, Q.half(a)))} == _ : Word(1n+p)}
      W.con.eq(p, Q.odd(a), Sd.Word.resize(q, p, N.from(q, Q.half(a))), N.from(p, Q.half(a)), cut(p, q, Q.half(a), h))

# more bits
def pad(n: Nat, m: Nat, +a: Nat, +h: Fits(n, a), g: Li.Le(n, m)) -> {Sd.Word.resize(n, m, N.from(n, a)) == N.from(m, a) : Word(m)}:
  match n m:
    case 0n 0n:
      nil(N.from(0n, a))
    case 0n 1n++q:
      %Equal.sym(Nat, a, 0n, Dg.fits.none(a, h)) : {Sd.Word.resize(0n, 1n+q, N.from(0n, _)) == N.from(1n+q, _) : Word(1n+q)}
      {==}
    case 1n++p 0n:
      K.ff({Sd.Word.resize(1n+p, 0n, N.from(1n+p, a)) == N.from(0n, a) : Word(0n)}, g)
    case 1n++p 1n++q:
      %Equal.sym(Word(1n+p), N.from(1n+p, a), WCon{Q.odd(a), N.from(p, Q.half(a))}, Q.from.half(a, p)) : {Sd.Word.resize(1n+p, 1n+q, _) == N.from(1n+q, a) : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, a), WCon{Q.odd(a), N.from(q, Q.half(a))}, Q.from.half(a, q)) : {WCon{Q.odd(a), Sd.Word.resize(p, q, N.from(p, Q.half(a)))} == _ : Word(1n+q)}
      W.con.eq(q, Q.odd(a), Sd.Word.resize(p, q, N.from(p, Q.half(a))), N.from(q, Q.half(a)), pad(p, q, Q.half(a), Q.fits.half(a, p, h), g))

# The first digit goes to the top
# -------------------------------

def msb(p: Nat, +a: Nat) -> {Sd.Word.msb(1n+p, N.from(1n+p, a)) == Q.odd(Q.halved(p, a)) : Bool}:
  match p:
    case 0n:
      %Equal.sym(Word(1n), N.from(1n, a), WCon{Q.odd(a), N.from(0n, Q.half(a))}, Q.from.half(a, 0n)) : {Sd.Word.msb(1n, _) == Q.odd(a) : Bool}
      %nil(N.from(0n, Q.half(a))) : {Sd.Word.msb(1n, WCon{Q.odd(a), _}) == Q.odd(a) : Bool}
      {==}
    case 1n++q:
      %Equal.sym(Word(2n+q), N.from(2n+q, a), WCon{Q.odd(a), N.from(1n+q, Q.half(a))}, Q.from.half(a, 1n+q)) : {Sd.Word.msb(2n+q, _) == Q.odd(Q.halved(q, Q.half(a))) : Bool}
      %msb(q, Q.half(a)) : {Sd.Word.msb(2n+q, WCon{Q.odd(a), N.from(1n+q, Q.half(a))}) == _ : Bool}
      Am.msb.tail(q, Q.odd(a), N.from(1n+q, Q.half(a)))

def normal.end(e: Nat, +p: Nat, +s: Bool, +g: Word(1n+p), +q: U32, h: {Sd.Word.msb(1n+p, g) == True{} : Bool}) -> {Fl.Float.normalize(e, 1n+p, s, g, q) == Fl.Float.Real{s, g, q} : Fl.Float.Real<1n+p>}:
  match e:
    case 0n:
      {==}
    case 1n++e:
      %Equal.sym(Bool, Sd.Word.msb(1n+p, g), True{}, h) : {Fl.Float.normalize.if(1n+p, _, Fl.Float.Real{s, g, q}, u => Fl.Float.normalize(e, 1n+p, s, Word.shl(1n+p, g), U32.sub(q, 1))) == Fl.Float.Real{s, g, q} : Fl.Float.Real<1n+p>}
      {==}

def below(+d: Nat, +p: Nat, +k: Nat, +m: Nat, +h: Dg.Top(k, m), g: Dg.Eq(1n+Nat.add(d, k), p)) -> {Sd.Word.msb(1n+p, N.from(1n+p, m)) == False{} : Bool}:
  %Equal.sym(Bool, Sd.Word.msb(1n+p, N.from(1n+p, m)), Q.odd(Q.halved(p, m)), msb(p, m)) : {_ == False{} : Bool}
  %g : {Q.odd(Q.halved(_, m)) == False{} : Bool}
  %(Li.eq([k, d], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}, {==})) : {Q.odd(Q.halved(_, m)) == False{} : Bool}
  %Equal.sym(Nat, Q.halved(Nat.add(k, 1n+d), m), Q.halved(1n+d, Q.halved(k, m)), Dg.halved.add(k, 1n+d, m)) : {Q.odd(_) == False{} : Bool}
  %Equal.sym(Nat, Q.halved(k, m), 1n, h) : {Q.odd(Q.halved(1n+d, _)) == False{} : Bool}
  %Equal.sym(Nat, Q.halved(d, 0n), 0n, Dg.halved.zero(d)) : {Q.odd(_) == False{} : Bool}
  {==}

# the number that Float.normalize shifts: d steps are left to do
def normal(d: Nat, +e: Nat, +p: Nat, +k: Nat, +s: Bool, +m: Nat, +q: U32, +h: Dg.Top(k, m), +g: Dg.Eq(Nat.add(d, k), p)) ->
  {Fl.Float.normalize(Nat.add(d, e), 1n+p, s, N.from(1n+p, m), q) == Fl.Float.Real{s, N.from(1n+p, Q.times2(d, m)), U32.sub(q, Gr.U(d))} : Fl.Float.Real<1n+p>}:
  match d:
    case 0n:
      %Equal.sym(U32, U32.sub(q, 0), q, H.u32.sub.zero(q)) : {Fl.Float.normalize(e, 1n+p, s, N.from(1n+p, m), q) == Fl.Float.Real{s, N.from(1n+p, m), _} : Fl.Float.Real<1n+p>}
      normal.end(e, p, s, N.from(1n+p, m), q,
        (%Equal.sym(Bool, Sd.Word.msb(1n+p, N.from(1n+p, m)), Q.odd(Q.halved(p, m)), msb(p, m)) : {_ == True{} : Bool};
         %g : {Q.odd(Q.halved(_, m)) == True{} : Bool};
         %Equal.sym(Nat, Q.halved(k, m), 1n, h) : {Q.odd(_) == True{} : Bool};
         {==} : {Sd.Word.msb(1n+p, N.from(1n+p, m)) == True{} : Bool}))
    case 1n++d:
      %Equal.sym(Bool, Sd.Word.msb(1n+p, N.from(1n+p, m)), False{}, below(d, p, k, m, h, g)) :
        {Fl.Float.normalize.if(1n+p, _, Fl.Float.Real{s, N.from(1n+p, m), q}, u => Fl.Float.normalize(Nat.add(d, e), 1n+p, s, Word.shl(1n+p, N.from(1n+p, m)), U32.sub(q, 1))) == Fl.Float.Real{s, N.from(1n+p, Q.times2(d, Nat.double(m))), U32.sub(q, Gr.U(1n+d))} : Fl.Float.Real<1n+p>}
      %Equal.sym(Word(1n+p), Word.shl(1n+p, N.from(1n+p, m)), N.from(1n+p, Nat.double(m)), Q.shl.one(1n+p, m)) :
        {Fl.Float.normalize(Nat.add(d, e), 1n+p, s, _, U32.sub(q, 1)) == Fl.Float.Real{s, N.from(1n+p, Q.times2(d, Nat.double(m))), U32.sub(q, Gr.U(1n+d))} : Fl.Float.Real<1n+p>}
      %(Gr.eq([d], [q], Gr.G.s{Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.s{Gr.G.v{0n}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, {==})) : {Fl.Float.normalize(Nat.add(d, e), 1n+p, s, N.from(1n+p, Nat.double(m)), U32.sub(q, 1)) == Fl.Float.Real{s, N.from(1n+p, Q.times2(d, Nat.double(m))), _} : Fl.Float.Real<1n+p>}
      normal(d, e, p, 1n+k, s, Nat.double(m), U32.sub(q, 1),
        (%Equal.sym(Nat, Q.half(Nat.double(m)), m, Dg.half.double(m)) : Dg.Eq(Q.halved(k, _), 1n); h : Dg.Top(1n+k, Nat.double(m))),
        Li.eq([d, k, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (g, Unit{}), {==}, {==}))

# The rounding
# ------------

# a float
def Bits() -> Data:
  Word(Nu.n32())

# the number g * 2^q of 1 + k digits, rounded
def Near(+s: Bool, +k: Nat, +g: Nat, +q: U32) -> Bits():
  Fl.Float.round.final(Nu.n23(), 8n, s, N.from(Nu.n26(), Dg.Lose(k, Q.times2(Nu.n25(), g))), U32.sub(U32.add(q, Gr.U(k)), 25))

def zero.not(+w: Nat, +k: Nat, g: Nat, h: Dg.Top(k, g), +f: Fits(w, g)) -> {Sd.Word.is_zero(w, N.from(w, g)) == False{} : Bool}:
  match g:
    case 0n:
      K.zero.succ({Sd.Word.is_zero(w, N.from(w, 0n)) == False{} : Bool}, 0n, (%Dg.halved.zero(k) : Dg.Eq(_, 1n); h : Dg.Eq(0n, 1n)))
    case 1n++p:
      %Equal.sym(Cmp, Word.cmp(w, N.from(w, 1n+p), N.from(w, 0n)), Nat.cmp(1n+p, 0n), Q.cmp(w, 1n+p, 0n, f, N.fits.le(w, 0n, 1n+p, {==}, f))) : {Cmp.is_eq(_) == False{} : Bool}
      {==}

# the exponent that is left
def exponent(+q: U32, +d: Nat, +k: Nat, +v: Nat, +e: Dg.Eq(Nat.add(d, k), Nat.add(v, Nu.n26()))) -> {U32.add(U32.sub(q, Gr.U(d)), Gr.U(1n+v)) == U32.sub(U32.add(q, Gr.U(k)), 25) : U32}:
  %(Gr.eq([d, k, v], [q], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.v{0n}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.a{Gr.G.s{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}, {==})) : {_ == U32.sub(U32.add(q, Gr.U(k)), 25) : U32}
  %Equal.sym(Nat, Nat.add(d, k), Nat.add(v, Nu.n26()), e) : {U32.add(U32.add(U32.sub(q, Gr.U(_)), Gr.U(1n+v)), Gr.U(k)) == U32.sub(U32.add(q, Gr.U(k)), 25) : U32}
  Gr.eq([v, k], [q], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.v{0n}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.k{Nu.n26()}}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{1n}}}, Gr.G.k{25}}, {==})

def wide(+v: Nat, +s: Bool, +g: Nat, +q: U32, +k: Nat, +d: Nat, +h: Dg.Top(k, g), +e: Dg.Eq(Nat.add(d, k), Nat.add(v, Nu.n26()))) ->
  {Fl.Float.round.wide(Nu.n23(), 8n, 1n+v, Fl.Float.Real{s, N.from(1n+Nat.add(v, Nu.n26()), Q.times2(d, g)), U32.sub(q, Gr.U(d))}) == Near(s, k, g, q) : Bits()}:
  +f = {
    (%(Li.eq([d, k, v], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{Nu.n26()}}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{Nu.n26()}}}, (e, Unit{}), {==}, {==})) : Fits(_, Q.times2(d, g)); D.fits.times2(d, 1n+k, g, Dg.fits.of(k, g, h)) : Fits(1n+Nat.add(v, Nu.n26()), Q.times2(d, g)))
    : Fits(1n+Nat.add(v, Nu.n26()), Q.times2(d, g))}
  %Equal.sym(Word(1n+Nat.add(v, Nu.n26())), Fl.Float.shr_jam(1n+v, 1n+Nat.add(v, Nu.n26()), N.from(1n+Nat.add(v, Nu.n26()), Q.times2(d, g))), N.from(1n+Nat.add(v, Nu.n26()), Dg.Lose(1n+v, Q.times2(d, g))), lose.word(1n+v, Nat.add(v, Nu.n26()), Q.times2(d, g), f)) :
    {Fl.Float.round.final(Nu.n23(), 8n, s, Sd.Word.resize(1n+Nat.add(v, Nu.n26()), Nu.n26(), _), U32.add(U32.sub(q, Gr.U(d)), U32.from_nat(1n+v))) == Near(s, k, g, q) : Bits()}
  %Equal.sym(Word(Nu.n26()), Sd.Word.resize(1n+Nat.add(v, Nu.n26()), Nu.n26(), N.from(1n+Nat.add(v, Nu.n26()), Dg.Lose(1n+v, Q.times2(d, g)))), N.from(Nu.n26(), Dg.Lose(1n+v, Q.times2(d, g))), cut(Nu.n26(), 1n+Nat.add(v, Nu.n26()), Dg.Lose(1n+v, Q.times2(d, g)), Li.le([v], [], Li.E.k{Nu.n26()}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{Nu.n26()}}}, Unit{}, {==}))) :
    {Fl.Float.round.final(Nu.n23(), 8n, s, _, U32.add(U32.sub(q, Gr.U(d)), U32.from_nat(1n+v))) == Near(s, k, g, q) : Bits()}
  %Equal.sym(Nat, Dg.Lose(1n+v, Q.times2(d, g)), Dg.Lose(k, Q.times2(Nu.n25(), g)), Dg.lose.move(1n+v, d, k, Nu.n25(), g, Li.eq([v, k, d], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{Nu.n26()}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n25()}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (Li.flip(Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.k{Nu.n26()}}, [v, k, d], e), Unit{}), {==}, {==}))) :
    {Fl.Float.round.final(Nu.n23(), 8n, s, N.from(Nu.n26(), _), U32.add(U32.sub(q, Gr.U(d)), U32.from_nat(1n+v))) == Near(s, k, g, q) : Bits()}
  %Equal.sym(U32, U32.from_nat(1n+v), Gr.U(1n+v), N.u32.from(1n+v)) : {Fl.Float.round.final(Nu.n23(), 8n, s, N.from(Nu.n26(), Dg.Lose(k, Q.times2(Nu.n25(), g))), U32.add(U32.sub(q, Gr.U(d)), _)) == Near(s, k, g, q) : Bits()}
  %Equal.sym(U32, U32.add(U32.sub(q, Gr.U(d)), Gr.U(1n+v)), U32.sub(U32.add(q, Gr.U(k)), 25), exponent(q, d, k, v, e)) : {Fl.Float.round.final(Nu.n23(), 8n, s, N.from(Nu.n26(), Dg.Lose(k, Q.times2(Nu.n25(), g))), _) == Near(s, k, g, q) : Bits()}
  {==}

# FACT: Float.round of a number that is not 0
def round.of(+v: Nat, +s: Bool, +g: Nat, +q: U32, +k: Nat, +d: Nat, +h: Dg.Top(k, g), +f: Fits(1n+v, g), +e: Dg.Eq(Nat.add(d, k), Nat.add(v, Nu.n26()))) ->
  {Fl.Float.round(Nu.n23(), 8n, 1n+v, Fl.Float.Real{s, N.from(1n+v, g), q}) == Near(s, k, g, q) : Bits()}:
  %Equal.sym(Bool, Sd.Word.is_zero(1n+v, N.from(1n+v, g)), False{}, zero.not(1n+v, k, g, h, f)) :
    {Fl.Float.round.if(Nu.n23(), 8n, _, Fl.Float.zero(Nu.n23(), 8n, s), u => Fl.Float.round.wide(Nu.n23(), 8n, 1n+v, Fl.Float.normalize(1n+Nat.add(v, Nu.n26()), 1n+Nat.add(v, Nu.n26()), s, Sd.Word.resize(1n+v, 1n+Nat.add(v, Nu.n26()), N.from(1n+v, g)), q))) == Near(s, k, g, q) : Bits()}
  %Equal.sym(Word(1n+Nat.add(v, Nu.n26())), Sd.Word.resize(1n+v, 1n+Nat.add(v, Nu.n26()), N.from(1n+v, g)), N.from(1n+Nat.add(v, Nu.n26()), g), pad(1n+v, 1n+Nat.add(v, Nu.n26()), g, f, K.le.add(v, Nu.n26()))) :
    {Fl.Float.round.wide(Nu.n23(), 8n, 1n+v, Fl.Float.normalize(1n+Nat.add(v, Nu.n26()), 1n+Nat.add(v, Nu.n26()), s, _, q)) == Near(s, k, g, q) : Bits()}
  %(Li.eq([d, k, v], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{Nu.n26()}}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{Nu.n26()}}}, (e, Unit{}), {==}, {==})) :
    {Fl.Float.round.wide(Nu.n23(), 8n, 1n+v, Fl.Float.normalize(_, 1n+Nat.add(v, Nu.n26()), s, N.from(1n+Nat.add(v, Nu.n26()), g), q)) == Near(s, k, g, q) : Bits()}
  %Equal.sym(Fl.Float.Real<1n+Nat.add(v, Nu.n26())>, Fl.Float.normalize(Nat.add(d, 1n+k), 1n+Nat.add(v, Nu.n26()), s, N.from(1n+Nat.add(v, Nu.n26()), g), q), Fl.Float.Real{s, N.from(1n+Nat.add(v, Nu.n26()), Q.times2(d, g)), U32.sub(q, Gr.U(d))}, normal(d, 1n+k, Nat.add(v, Nu.n26()), k, s, g, q, h, e)) :
    {Fl.Float.round.wide(Nu.n23(), 8n, 1n+v, _) == Near(s, k, g, q) : Bits()}
  wide(v, s, g, q, k, d, h, e)

def round(+v: Nat, +s: Bool, +g: Nat, +q: U32, +k: Nat, h: Dg.Top(k, g), f: Fits(1n+v, g), +l: Li.Le(k, v)) ->
  {Fl.Float.round(Nu.n23(), 8n, 1n+v, Fl.Float.Real{s, N.from(1n+v, g), q}) == Near(s, k, g, q) : Bits()}:
  round.of(v, s, g, q, k, Nat.add(Nu.n26(), Nat.sub(v, k)), h, f, Li.eq([Nat.sub(v, k), k, v], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.a{Li.E.k{Nu.n26()}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{Nu.n26()}}, (K.le.sub(k, v, l), Unit{}), {==}, {==}))
