# Link: the code of a test does what the test says
# ================================================
#
# When Native says b, the code of the test leaves b on the stack.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./kinds.bend as Kd
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ../../../../Shared/proofs/u32.bend as U321

# A single word test reads either its kind, a flag, or both halves.
type Trial is Data:
  Trial{p: Pc.Pl, ps: Pc.Is(), x: Nt.Wd, y: Nt.Wd, hx: U32, lx: U32, st: Pc.Els(), h: U32, l: U32, b: Bool, o: Nt.Test}

def Trial.Run(z: Trial, -test: U32 -> U32 -> Bool, -source: Nu.Nums -> Nt.Wd -> Bool) -> Type:
  match z:
    case Trial{+p, +ps, +x, y, +hx, +lx, +st, +h, +l, +b, +o}:
      @+rx: Re.Is(Pc.Pl.n(p), x, hx, lx) ->
      @+e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>} ->
      (Re.Ok(Pc.Pl.n(p), x) -> {source(Pc.Pl.n(p), x) == b : Bool}) ->
      Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, test(hx, lx), st) ->
      Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)

def Trial.Tagged(z: Trial) -> Data:
  match z:
    case Trial{+p, _, _, _, _, _, _, _, _, _, o}:
      K.P2(Nu.Made(Pc.Pl.n(p)), {Se.Test.is_kind(o) == True{} : Bool})

def kind(z: Trial, -read: U32 -> Bool, proof: Trial.Tagged(z)) ->
  Trial.Run(z, a => _ => read(U32.shrn(a, 7n)), n => x => read(Lk.Wd.kind(n, x))):
  match z:
    case Trial{+p, +ps, +x, +y, +hx, +lx, +st, +h, +l, +b, +o}:
      (+m, valid) = proof
      +rx => +e => decide => run =>
        +n = Pc.Pl.n(p)
        +w = Se.whole(x, o, y, n, hx, lx, b, rx, e)
        +t = Se.tagged(x, o, y, b, valid, e)
        %decide(Se.Whole.ok(n, x, hx, lx, w)) : Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
        %Se.kind(n, x, hx, lx, m, w, t) : Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, read(_), st)
        run

def flag(z: Trial, +i: Nat, proof: Trial.Tagged(z),
  read: @+k: U32 -> @+f: U32 -> Tg.Few(k) -> Tg.Seven(f) -> {U321.Bit(U32.shrn(Em.Hi(k, f), i)) == U321.Bit(U32.shrn(f, i)) : Bool}) ->
  Trial.Run(z, a => _ => U321.Bit(U32.shrn(a, i)), _ => x => U321.Bit(U32.shrn(Lk.Wd.flags(x), i))):
  match z:
    case Trial{+p, +ps, +x, +y, +hx, +lx, +st, +h, +l, +b, +o}:
      (+m, valid) = proof
      +rx => +e => decide => run =>
        +n = Pc.Pl.n(p)
        +w = Se.whole(x, o, y, n, hx, lx, b, rx, e)
        +ok = Se.Whole.ok(n, x, hx, lx, w)
        +t = Se.tagged(x, o, y, b, valid, e)
        %decide(ok) : Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
        %read(Lk.Wd.kind(n, x), Lk.Wd.flags(x), Lk.few(x, n, m, ok), Lk.seven(x, n, ok)) : Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
        %Se.high(n, x, hx, lx, w, t) : Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U321.Bit(U32.shrn(_, i)), st)
        run

# Constructors
# ------------

# a word is below the first one of the kind j when its kind is
def lt.first(+h: U32, +l: U32, +k: U32, +f: U32, +j: U32, eh: {h == Em.Hi(k, f) : U32}, hk: Tg.Few(k), hf: Tg.Seven(f), hj: Tg.Few(j)) -> {U321.Lt(h, l, Em.Hi(j, 0), 0) == U32.is_lt(k, j) : Bool}:
  +g = Em.Hi(j, 0)
  %Equal.sym(Bool, U32.is_lt(l, 0), False{}, Tg.ge.lt(U32.cmp(l, 0), H.ge.zero(l))) : {Bool.or(U32.is_lt(h, g), Bool.and(U32.is_eq(h, g), _)) == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_eq(h, g), False{}), False{}, K.and.f(U32.is_eq(h, g))) : {Bool.or(U32.is_lt(h, g), _) == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, Bool.or(U32.is_lt(h, g), False{}), U32.is_lt(h, g), K.or.f(U32.is_lt(h, g))) : {_ == U32.is_lt(k, j) : Bool}
  %Equal.sym(U32, h, Em.Hi(k, f), eh) : {U32.is_lt(_, g) == U32.is_lt(k, j) : Bool}
  Tg.lt(k, f, j, hk, hf, hj)

def below(+n: Nu.Nums, +x: Nt.Wd, +hx: U32, +lx: U32, +j: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +t: {Lk.Wd.is_tagged(x) == True{} : Bool}, hj: Tg.Few(j)) -> {U321.Lt(hx, lx, Em.Hi(j, 0), 0) == U32.is_lt(Lk.Wd.kind(n, x), j) : Bool}:
  +k = Se.Whole.ok(n, x, hx, lx, w)
  lt.first(hx, lx, Lk.Wd.kind(n, x), Lk.Wd.flags(x), j, Se.high(n, x, hx, lx, w, t), Lk.few(x, n, m, k), Lk.seven(x, n, k), hj)

def is_ctor(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.is_ctor{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.is_ctor{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.is_ctor{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.is_ctor{}, y, b, {==}, e)
  %Equal.trans(Bool, Bool.not(U321.Lt(hx, lx, 2048, 0)), Bool.not(U32.is_lt(Lk.Wd.kind(n, x), 16)), b, Equal.cong(Bool, Bool, c => Bool.not(c), U321.Lt(hx, lx, 2048, 0), U32.is_lt(Lk.Wd.kind(n, x), 16), below(n, x, hx, lx, 16, m, w, t, {==})), Kd.is_ctor(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.is_ctor{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.is_ctor(p, ps, hx, lx, st, h, l, r)
