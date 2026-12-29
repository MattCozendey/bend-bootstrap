import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Shared/proofs/linear.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ./digits.bend as Dg
import ./nearest.bend as Ne
import ./numbers.bend as Nu

# The last step of the rounding, on numbers
# =========================================
#
# Of the 26 digits, 24 stay, plus one when the others are more than a half, or a half and the 24 are
# odd. The float is these digits, and the exponent times 2^23 more, or the infinity.

def Bits() -> Data:
  Word(32n)

def One(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# whether the 24 digits before the last two ones of t are one more
def Up(+t: Nat) -> Bool:
  Bool.and(Q.odd(Q.half(t)), Bool.or(Q.odd(t), Q.odd(Q.half(Q.half(t)))))

def Keep(+t: Nat) -> Nat:
  Nat.add(One(Up(t)), Q.half(Q.half(t)))

# the float of the sign s whose other bits are the number m
def Float(s: Bool, m: Nat) -> Bits():
  Sd.Word.cat(31n, 1n, N.from(31n, m), WCon{s, WNil{}})

def Inf(s: Bool) -> Bits():
  Fl.Float.inf(23n, 8n, s)

def Done(+s: Bool, +b: Nat, +t: Nat) -> Bits():
  Bool.pick(Bits(), U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, Keep(t)))), 255), Inf(s), Float(s, Nat.add(Q.times2(23n, b), Keep(t))))

# Words in parts
# --------------

def high(n: Nat, +m: Nat, +a: Nat) -> {Sd.Word.high(n, m, N.from(Nat.add(n, m), a)) == N.from(m, Q.halved(n, a)) : Word(m)}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Word(1n+Nat.add(p, m)), N.from(1n+Nat.add(p, m), a), WCon{Q.odd(a), N.from(Nat.add(p, m), Q.half(a))}, Q.from.half(a, Nat.add(p, m))) : {Sd.Word.high(1n+p, m, _) == N.from(m, Q.halved(p, Q.half(a))) : Word(m)}
      high(p, m, Q.half(a))

# the digits of a, and b more after them
def join(n: Nat, +m: Nat, +a: Nat, +b: Nat) -> {Sd.Word.cat(n, m, N.from(n, a), N.from(m, Nat.add(b, Q.halved(n, a)))) == N.from(Nat.add(n, m), Nat.add(Q.times2(n, b), a)) : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      %Ne.nil(N.from(0n, a)) : {Sd.Word.cat(0n, m, _, N.from(m, Nat.add(b, a))) == N.from(m, Nat.add(b, a)) : Word(m)}
      {==}
    case 1n++p:
      %Equal.sym(Word(1n+p), N.from(1n+p, a), WCon{Q.odd(a), N.from(p, Q.half(a))}, Q.from.half(a, p)) :
        {Sd.Word.cat(1n+p, m, _, N.from(m, Nat.add(b, Q.halved(p, Q.half(a))))) == N.from(1n+Nat.add(p, m), Nat.add(Q.times2(1n+p, b), a)) : Word(1n+Nat.add(p, m))}
      %Equal.sym(Word(1n+Nat.add(p, m)), N.from(1n+Nat.add(p, m), Nat.add(Q.times2(1n+p, b), a)), WCon{Q.odd(Nat.add(Q.times2(1n+p, b), a)), N.from(Nat.add(p, m), Q.half(Nat.add(Q.times2(1n+p, b), a)))}, Q.from.half(Nat.add(Q.times2(1n+p, b), a), Nat.add(p, m))) :
        {WCon{Q.odd(a), Sd.Word.cat(p, m, N.from(p, Q.half(a)), N.from(m, Nat.add(b, Q.halved(p, Q.half(a)))))} == _ : Word(1n+Nat.add(p, m))}
      %Q.times2.out(p, b) :
        {WCon{Q.odd(a), Sd.Word.cat(p, m, N.from(p, Q.half(a)), N.from(m, Nat.add(b, Q.halved(p, Q.half(a)))))} == WCon{Q.odd(Nat.add(_, a)), N.from(Nat.add(p, m), Q.half(Nat.add(_, a)))} : Word(1n+Nat.add(p, m))}
      %Equal.sym(Bool, Q.odd(Nat.add(Nat.double(Q.times2(p, b)), a)), Q.odd(a), Dg.odd.sum(Q.times2(p, b), a)) :
        {WCon{Q.odd(a), Sd.Word.cat(p, m, N.from(p, Q.half(a)), N.from(m, Nat.add(b, Q.halved(p, Q.half(a)))))} == WCon{_, N.from(Nat.add(p, m), Q.half(Nat.add(Nat.double(Q.times2(p, b)), a)))} : Word(1n+Nat.add(p, m))}
      %Equal.sym(Nat, Q.half(Nat.add(Nat.double(Q.times2(p, b)), a)), Nat.add(Q.times2(p, b), Q.half(a)), Dg.half.sum(Q.times2(p, b), a)) :
        {WCon{Q.odd(a), Sd.Word.cat(p, m, N.from(p, Q.half(a)), N.from(m, Nat.add(b, Q.halved(p, Q.half(a)))))} == WCon{Q.odd(a), N.from(Nat.add(p, m), _)} : Word(1n+Nat.add(p, m))}
      W.con.eq(Nat.add(p, m), Q.odd(a), Sd.Word.cat(p, m, N.from(p, Q.half(a)), N.from(m, Nat.add(b, Q.halved(p, Q.half(a))))), N.from(Nat.add(p, m), Nat.add(Q.times2(p, b), Q.half(a))), join(p, m, Q.half(a), b))

# the sign after the other bits
def pack(+s: Bool, m: Word(31n)) -> {Fl.Float.pack(23n, 8n, s, m) == Sd.Word.cat(31n, 1n, m, WCon{s, WNil{}}) : Bits()}:
  match m:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, WCon{c8, WCon{c9, WCon{d0, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# The last step
# -------------

def field.no(+s: Bool, +b: Nat, +k: Nat) -> {Fl.Float.round.field(23n, 8n, s, False{}, N.from(23n, k), Gr.U(Nat.add(b, Q.halved(23n, k)))) == Float(s, Nat.add(Q.times2(23n, b), k)) : Bits()}:
  %Equal.sym(Word(8n), Sd.Word.resize(32n, 8n, N.from(32n, Nat.add(b, Q.halved(23n, k)))), N.from(8n, Nat.add(b, Q.halved(23n, k))), Ne.cut(8n, 32n, Nat.add(b, Q.halved(23n, k)), {==})) :
    {Fl.Float.pack(23n, 8n, s, Sd.Word.cat(23n, 8n, N.from(23n, k), _)) == Float(s, Nat.add(Q.times2(23n, b), k)) : Bits()}
  %Equal.sym(Word(31n), Sd.Word.cat(23n, 8n, N.from(23n, k), N.from(8n, Nat.add(b, Q.halved(23n, k)))), N.from(31n, Nat.add(Q.times2(23n, b), k)), join(23n, 8n, k, b)) :
    {Fl.Float.pack(23n, 8n, s, _) == Float(s, Nat.add(Q.times2(23n, b), k)) : Bits()}
  pack(s, N.from(31n, Nat.add(Q.times2(23n, b), k)))

def field(c: Bool, +s: Bool, +b: Nat, +k: Nat) -> {Fl.Float.round.field(23n, 8n, s, c, N.from(23n, k), Gr.U(Nat.add(b, Q.halved(23n, k)))) == Bool.pick(Bits(), c, Inf(s), Float(s, Nat.add(Q.times2(23n, b), k))) : Bits()}:
  match c:
    case True{}:
      {==}
    case False{}:
      field.no(s, b, k)

def bits(+s: Bool, +b: Nat, +k: Nat, +f: Ne.Fits(25n, k)) ->
  {Fl.Float.round.bits(23n, 8n, s, Sd.Word.split(23n, 2n, N.from(25n, k)), Gr.U(b)) == Bool.pick(Bits(), U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, k))), 255), Inf(s), Float(s, Nat.add(Q.times2(23n, b), k))) : Bits()}:
  %Equal.sym(Word(23n), Sd.Word.low(23n, 2n, N.from(25n, k)), N.from(23n, k), N.low(k, 23n, 2n)) :
    {Fl.Float.round.bits(23n, 8n, s, (_, Sd.Word.high(23n, 2n, N.from(25n, k))), Gr.U(b)) == Bool.pick(Bits(), U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, k))), 255), Inf(s), Float(s, Nat.add(Q.times2(23n, b), k))) : Bits()}
  %Equal.sym(Word(2n), Sd.Word.high(23n, 2n, N.from(25n, k)), N.from(2n, Q.halved(23n, k)), high(23n, 2n, k)) :
    {Fl.Float.round.bits(23n, 8n, s, (N.from(23n, k), _), Gr.U(b)) == Bool.pick(Bits(), U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, k))), 255), Inf(s), Float(s, Nat.add(Q.times2(23n, b), k))) : Bits()}
  %Equal.sym(Word(32n), Sd.Word.resize(2n, 32n, N.from(2n, Q.halved(23n, k))), N.from(32n, Q.halved(23n, k)), Ne.pad(2n, 32n, Q.halved(23n, k), Dg.halved.fits(23n, 2n, k, f), {==})) :
    {Fl.Float.round.field(23n, 8n, s, U32.is_ge(U32.add(Gr.U(b), U32{_}), 255), N.from(23n, k), U32.add(Gr.U(b), U32{_})) == Bool.pick(Bits(), U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, k))), 255), Inf(s), Float(s, Nat.add(Q.times2(23n, b), k))) : Bits()}
  %Gr.nat(b, Q.halved(23n, k)) :
    {Fl.Float.round.field(23n, 8n, s, U32.is_ge(_, 255), N.from(23n, k), _) == Bool.pick(Bits(), U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, k))), 255), Inf(s), Float(s, Nat.add(Q.times2(23n, b), k))) : Bits()}
  field(U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, k))), 255), s, b, k)

def more(b: Bool, +k: Nat) -> {Bool.pick(Word(25n), b, Word.inc(25n, N.from(25n, k)), N.from(25n, k)) == N.from(25n, Nat.add(One(b), k)) : Word(25n)}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def double.le(+k: Nat) -> Li.Le(k, Nat.double(k)):
  Li.le([k], [], Li.E.v{0n}, Li.E.d{Li.E.v{0n}}, Unit{}, {==})

def one.fits(b: Bool, +k: Nat, +h: Ne.Fits(24n, k)) -> Ne.Fits(25n, Nat.add(One(b), k)):
  match b:
    case True{}:
      N.fits.le(25n, 1n+k, 1n+Nat.double(k), double.le(k), Q.fits.bit(True{}, k, 24n, h))
    case False{}:
      N.fits.le(25n, k, Nat.double(k), double.le(k), Q.fits.double(k, 24n, h))

def keep.fits(+t: Nat, h: Ne.Fits(26n, t)) -> Ne.Fits(25n, Keep(t)):
  one.fits(Up(t), Q.half(Q.half(t)), Q.fits.half(Q.half(t), 24n, Q.fits.half(t, 25n, h)))

def open(+t: Nat) -> {N.from(26n, t) == WCon{Q.odd(t), WCon{Q.odd(Q.half(t)), WCon{Q.odd(Q.half(Q.half(t))), N.from(23n, Q.half(Q.half(Q.half(t))))}}} : Word(26n)}:
  %Equal.sym(Word(26n), N.from(26n, t), WCon{Q.odd(t), N.from(25n, Q.half(t))}, Q.from.half(t, 25n)) : {_ == WCon{Q.odd(t), WCon{Q.odd(Q.half(t)), WCon{Q.odd(Q.half(Q.half(t))), N.from(23n, Q.half(Q.half(Q.half(t))))}}} : Word(26n)}
  %Equal.sym(Word(25n), N.from(25n, Q.half(t)), WCon{Q.odd(Q.half(t)), N.from(24n, Q.half(Q.half(t)))}, Q.from.half(Q.half(t), 24n)) : {WCon{Q.odd(t), _} == WCon{Q.odd(t), WCon{Q.odd(Q.half(t)), WCon{Q.odd(Q.half(Q.half(t))), N.from(23n, Q.half(Q.half(Q.half(t))))}}} : Word(26n)}
  %Equal.sym(Word(24n), N.from(24n, Q.half(Q.half(t))), WCon{Q.odd(Q.half(Q.half(t))), N.from(23n, Q.half(Q.half(Q.half(t))))}, Q.from.half(Q.half(Q.half(t)), 23n)) : {WCon{Q.odd(t), WCon{Q.odd(Q.half(t)), _}} == WCon{Q.odd(t), WCon{Q.odd(Q.half(t)), WCon{Q.odd(Q.half(Q.half(t))), N.from(23n, Q.half(Q.half(Q.half(t))))}}} : Word(26n)}
  {==}

def up(+s: Bool, +b: Nat, +t: Nat, +h: Ne.Fits(26n, t)) -> {Fl.Float.round.up(23n, 8n, s, N.from(26n, t), Gr.U(b)) == Done(s, b, t) : Bits()}:
  %Equal.sym(Word(26n), N.from(26n, t), WCon{Q.odd(t), WCon{Q.odd(Q.half(t)), WCon{Q.odd(Q.half(Q.half(t))), N.from(23n, Q.half(Q.half(Q.half(t))))}}}, open(t)) : {Fl.Float.round.up(23n, 8n, s, _, Gr.U(b)) == Done(s, b, t) : Bits()}
  %Q.from.half(Q.half(Q.half(t)), 23n) :
    {Fl.Float.round.bits(23n, 8n, s, Sd.Word.split(23n, 2n, Bool.pick(Word(25n), Up(t), Word.inc(25n, Sd.Word.resize(24n, 25n, _)), Sd.Word.resize(24n, 25n, _))), Gr.U(b)) == Done(s, b, t) : Bits()}
  %Equal.sym(Word(25n), Sd.Word.resize(24n, 25n, N.from(24n, Q.half(Q.half(t)))), N.from(25n, Q.half(Q.half(t))), Ne.pad(24n, 25n, Q.half(Q.half(t)), Q.fits.half(Q.half(t), 24n, Q.fits.half(t, 25n, h)), {==})) :
    {Fl.Float.round.bits(23n, 8n, s, Sd.Word.split(23n, 2n, Bool.pick(Word(25n), Up(t), Word.inc(25n, _), _)), Gr.U(b)) == Done(s, b, t) : Bits()}
  %Equal.sym(Word(25n), Bool.pick(Word(25n), Up(t), Word.inc(25n, N.from(25n, Q.half(Q.half(t)))), N.from(25n, Q.half(Q.half(t)))), N.from(25n, Keep(t)), more(Up(t), Q.half(Q.half(t)))) :
    {Fl.Float.round.bits(23n, 8n, s, Sd.Word.split(23n, 2n, _), Gr.U(b)) == Done(s, b, t) : Bits()}
  bits(s, b, Keep(t), keep.fits(t, h))

# The exponent
# ------------
#
# x: the exponent of the first digit; c: the one of the smallest number with all digits.

def by(+x: Nat, +q: U32, e: {U32.add(q, 25) == Gr.U(x) : U32}) -> {U32.add(U32.add(q, 23), 2) == Gr.U(x) : U32}:
  %e : {U32.add(U32.add(q, 23), 2) == _ : U32}
  Gr.eq([], [q], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{23}}, Gr.G.k{2}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{25}}, {==})

def Final(+s: Bool, +t: Nat, +x: U32, +m: U32) -> Bits():
  Fl.Float.round.up(23n, 8n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(m, x), 26)), 26n, N.from(26n, t)), U32.sub(m, 65410))

def final.x(+s: Bool, +t: Nat, +x: Nat, +q: U32, e: {U32.add(q, 25) == Gr.U(x) : U32}) -> {Fl.Float.round.final(23n, 8n, s, N.from(26n, t), q) == Final(s, t, Gr.U(x), U32.max(Gr.U(x), 65410)) : Bits()}:
  %by(x, q, e) : {Fl.Float.round.final(23n, 8n, s, N.from(26n, t), q) == Final(s, t, _, U32.max(_, 65410)) : Bits()}
  {==}

# all digits stay
def normal(+s: Bool, +t: Nat, +b: Nat, +c: Nat, +h: Ne.Fits(26n, t), +hc: {65410 == Gr.U(c) : U32}, +f: Nu.Fits(Nat.add(b, c))) -> {Final(s, t, Gr.U(Nat.add(b, c)), U32.max(Gr.U(Nat.add(b, c)), 65410)) == Done(s, b, t) : Bits()}:
  %Equal.sym(U32, 65410, Gr.U(c), hc) : {Final(s, t, Gr.U(Nat.add(b, c)), Bool.pick(U32, U32.is_lt(Gr.U(Nat.add(b, c)), _), _, Gr.U(Nat.add(b, c)))) == Done(s, b, t) : Bits()}
  %Equal.sym(Bool, U32.is_lt(Gr.U(Nat.add(b, c)), Gr.U(c)), False{}, Nu.lt.no(Nat.add(b, c), c, f, N.fits.le(32n, c, Nat.add(b, c), Dv.le.right(b, c), f), Dv.le.right(b, c))) :
    {Final(s, t, Gr.U(Nat.add(b, c)), Bool.pick(U32, _, Gr.U(c), Gr.U(Nat.add(b, c)))) == Done(s, b, t) : Bits()}
  %(Gr.eq([b, c], [], Gr.G.k{0}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, {==})) : {Fl.Float.round.up(23n, 8n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(_, 26)), 26n, N.from(26n, t)), U32.sub(Gr.U(Nat.add(b, c)), 65410)) == Done(s, b, t) : Bits()}
  %Equal.sym(U32, 65410, Gr.U(c), hc) : {Fl.Float.round.up(23n, 8n, s, N.from(26n, t), U32.sub(Gr.U(Nat.add(b, c)), _)) == Done(s, b, t) : Bits()}
  %(Gr.eq([b, c], [], Gr.G.n{Li.E.v{0n}}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{1n}}}, {==})) : {Fl.Float.round.up(23n, 8n, s, N.from(26n, t), _) == Done(s, b, t) : Bits()}
  up(s, b, t, h)

def min26.if(b: Bool, +d: Nat, +f: Nu.Fits(d)) -> {U32.to_nat(Bool.pick(U32, b, Gr.U(d), 26)) == Bool.pick(Nat, b, d, 26n) : Nat}:
  match b:
    case True{}:
      Nu.to(d, f)
    case False{}:
      {==}

def min26(+d: Nat, +f: Nu.Fits(d)) -> {U32.to_nat(U32.min(Gr.U(d), 26)) == Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n) : Nat}:
  %Equal.sym(Bool, U32.is_lt(Gr.U(d), 26), Nat.is_lt(d, 26n), Nu.lt(d, 26n, f, {==})) : {U32.to_nat(Bool.pick(U32, _, Gr.U(d), 26)) == Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n) : Nat}
  min26.if(Nat.is_lt(d, 26n), d, f)

# the last d digits are lost
def less(+s: Bool, +t: Nat, +x: Nat, +d: Nat, +c: Nat, +h: Ne.Fits(26n, t), +hc: {65410 == Gr.U(c) : U32}, +fc: Nu.Fits(c), +e: {Nat.add(d, x) == c : Nat}, +l: Li.Le(1n, d)) ->
  {Final(s, t, Gr.U(x), U32.max(Gr.U(x), 65410)) == Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t)) : Bits()}:
  %Equal.sym(U32, 65410, Gr.U(c), hc) : {Final(s, t, Gr.U(x), Bool.pick(U32, U32.is_lt(Gr.U(x), _), _, Gr.U(x))) == Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t)) : Bits()}
  %Equal.sym(Bool, U32.is_lt(Gr.U(x), Gr.U(c)), True{}, Nu.lt.yes(x, c, N.fits.le(32n, x, c, Li.le([x, c, d], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, [x, c, d]), Li.Ev(Li.E.v{1n}, [x, c, d]), e), Unit{}), {==}), fc), fc, Li.le([x, c, d], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.k{1n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, [x, c, d]), Li.Ev(Li.E.v{1n}, [x, c, d]), e), (l, Unit{})), {==}))) :
    {Final(s, t, Gr.U(x), Bool.pick(U32, _, Gr.U(c), Gr.U(x))) == Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t)) : Bits()}
  %e : {Fl.Float.round.up(23n, 8n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(Gr.U(_), Gr.U(x)), 26)), 26n, N.from(26n, t)), U32.sub(Gr.U(c), 65410)) == Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t)) : Bits()}
  %(Gr.eq([d, x], [], Gr.G.n{Li.E.v{0n}}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{1n}}}, {==})) : {Fl.Float.round.up(23n, 8n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(_, 26)), 26n, N.from(26n, t)), U32.sub(Gr.U(c), 65410)) == Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t)) : Bits()}
  %hc : {Fl.Float.round.up(23n, 8n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(Gr.U(d), 26)), 26n, N.from(26n, t)), U32.sub(_, 65410)) == Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t)) : Bits()}
  %Equal.sym(Nat, U32.to_nat(U32.min(Gr.U(d), 26)), Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), min26(d, N.fits.le(32n, d, c, Li.le([d, c, x], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, [d, c, x]), Li.Ev(Li.E.v{1n}, [d, c, x]), e), Unit{}), {==}), fc))) :
    {Fl.Float.round.up(23n, 8n, s, Fl.Float.shr_jam(_, 26n, N.from(26n, t)), 0) == Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t)) : Bits()}
  %Equal.sym(Word(26n), Fl.Float.shr_jam(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), 26n, N.from(26n, t)), N.from(26n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t)), Ne.lose.word(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), 25n, t, h)) :
    {Fl.Float.round.up(23n, 8n, s, _, 0) == Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t)) : Bits()}
  up(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), t), Ne.lose.fits(Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n), 25n, t, h))
