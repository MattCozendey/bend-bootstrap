# compiler: layer B8, the proofs of memory/spec.bend
# =================================================
#
# One def per law of memory/spec.bend. The
# routes: eval.stops ports ev.stops (eval_facts.bend at 4ebef88); need.peak,
# budget.need, input.need and need.lim port memory_bound.bend's arithmetic
# (largest.*, start.size, first.le, k.le, big.le, w.le, room.need,
# memory.le), with 3 S for 2 S and |i| <= S / 72 for |i| <= S; code.fits
# ports cir_fits.bend (Fits is kept by every statement; M.input takes a new
# cell first); round.mem and input.mem step the round and M.input as their
# moves' and routines' proofs do, with the free list's discipline: a new cell
# is taken only when the free list is empty, so next - first is then the
# live cells' number.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../../need_big.bend as N
import ../../Cir/simulation_memory_bytes.bend as SB
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ../routines/spec.bend as R
import ./spec.bend as Me
import ../logic/impl.bend as LgP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../../img_small.bend as PG
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../header/spec.bend as Hs
import ../header/impl.bend as HsP
import ../routines/input.bend as RI
import ../heap/view.bend as HpV

# Kit
# ---

# a Bool that is true, from its truth as a type
def me.fromT(b: Bool, t: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, t)

# The limit's bytes (memory_bound.bend at 4ebef88)
# ------------------------------------------------

def me.D_mono(k: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(N.D(k, a), N.D(k, b)):
  match k:
    case 0n:
      h
    case 1n+(+q):
      N.double_mono(N.D(q, a), N.D(q, b), me.D_mono(q, a, b, h))

# the pages of min(m, 65536) are the limit's
def me.lim.y(+m: U32, +lim: U32, elim: {lim == Wa.Wasm.min(m, 65536) : U32}) ->
  N.Le(U32.to_nat(Wa.Wasm.min.if(Cmp.is_le(U32.cmp(m, 65536)), m, 65536)), U32.to_nat(lim)):
  %Equal.sym(U32, lim, Wa.Wasm.min(m, 65536), elim) :
    N.Le(U32.to_nat(Wa.Wasm.min.if(Cmp.is_le(U32.cmp(m, 65536)), m, 65536)), U32.to_nat(_))
  N.le_refl(U32.to_nat(Wa.Wasm.min(m, 65536)))

# so they are at most the pages min(lim, 65536) that Lim counts, by the
# branch of U32.is_le(lim, 65536)
def me.lim.pages(b: Bool, +lim: U32, +y: Nat, hy: N.Le(y, U32.to_nat(65536)), hl: N.Le(y, U32.to_nat(lim))) ->
  N.Le(y, U32.to_nat(Wa.Wasm.min.if(b, lim, 65536))):
  match b:
    case True{}:
      hl
    case False{}:
      %{{==} : {65536 == Wa.Wasm.min.if(False{}, lim, 65536) : U32}} : N.Le(y, U32.to_nat(_))
      hy

# the bytes of m pages are within the limit lim = min(m, 65536)
def me.memory.le(+m: U32, +lim: U32, elim: {lim == Wa.Wasm.min(m, 65536) : U32}) ->
  N.Le(Pg.Program.memory(m), N.D(16n, U32.to_nat(Wa.Wasm.min(lim, 65536)))):
  +L = N.D(16n, U32.to_nat(Wa.Wasm.min(lim, 65536)))
  +y = U32.to_nat(Wa.Wasm.min.if(Cmp.is_le(U32.cmp(m, 65536)), m, 65536))
  +t = U32.to_nat(65536)
  +z = U32.to_nat(Wa.Wasm.min(lim, 65536))
  +hy = N.min.case(Cmp.is_le(U32.cmp(m, 65536)), m, 65536, {==})
  +hz = me.lim.pages(U32.is_le(lim, 65536), lim, y, hy, me.lim.y(m, lim, elim))
  +e2 = Equal.trans(Nat, Nat.mul(t, y), Nat.mul(N.D(16n, 1n), y), N.D(16n, y),
    Equal.cong(Nat, Nat, x => Nat.mul(x, y), t, N.D(16n, 1n), N.val_65536()), N.mul_D(16n, y))
  +h2 = N.le_rw_r(Nat.mul(65536n, y), Nat.mul(t, y), N.D(16n, y), e2, N.mul_mono_l(65536n, t, y, N.le_65536()))
  +h3 = N.le_trans(Nat.mul(65536n, y), N.D(16n, y), L, h2, me.D_mono(16n, y, z, hz))
  N.bridge(m, L, N.le_rw_l(Nat.mul(65536n, y), Nat.add(y, Nat.mul(65535n, y)), L, N.mul_succ(65535n, y), h3))

# the limit of Cir.result's start, from Start
def me.start.lim(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32,
  +first: U32, +hs: {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}) -> {lim == Wa.Wasm.min(m, 65536) : U32}:
  +c1 = U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
  +c2 = U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m)
  +c3 = U32.is_eq(lim, Wa.Wasm.min(m, 65536))
  +c4 = I.Mb.is(Wa.Wasm.length32(i), len)
  +c6 = U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)))
  +h5 = K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(c1, c2), c3), c4), I.Mb.is(Cr.Cir.alloc.pages(k, len,
    Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg)), c6, hs)
  +h4 = K.bool.and_l(Bool.and(Bool.and(Bool.and(c1, c2), c3), c4), I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg), h5)
  +h3 = K.bool.and_l(Bool.and(Bool.and(c1, c2), c3), c4, h4)
  SB.U32.eq(lim, Wa.Wasm.min(m, 65536), K.bool.and_r(Bool.and(c1, c2), c3, h3))

# Eval's facts: a value has no step (eval_facts.bend at 4ebef88, ported:
# its defs prefixed evf., definitions.bend's two kit lemmas written here)
# --------------------------------------------------------------------------

def evf.P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def evf.bool.t(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def evf.bool.ft(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%e : evf.bool.t(_); Unit{}))

def evf.st.none(x: Maybe<Bk.Term>) -> Type:
  match x:
    case None{}:
      Unit
    case Some{_}:
      Empty

def evf.st.ne(-u: Bk.Term, e: {None{} == Some{u} : Maybe<Bk.Term>}) -> Empty:
  %e : evf.st.none(_)
  Unit{}

# Kit
# ---

def evf.ft(-G: Type, e: {True{} == False{} : Bool}) -> G:
  evf.bool.ft(G, Equal.sym(Bool, True{}, False{}, e))

def evf.and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def evf.and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      evf.bool.ft({b == True{} : Bool}, h)

def evf.and.f(a: Bool, -b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

# a step is not none
def evf.sm.ne(-u: Bk.Term, e: {Some{u} == None{} : Maybe<Bk.Term>}) -> Empty:
  evf.st.ne(u, Equal.sym(Maybe<Bk.Term>, Some{u}, None{}, e))

# x is True when y is, and y is False when x is
def evf.bool.back(b: Bool, -x: Bool, -y: Bool, eb: {x == b : Bool}, more: {x == False{} : Bool} -> {y == False{} : Bool},
  hy: {y == True{} : Bool}) -> {x == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      evf.bool.ft({x == True{} : Bool}, Equal.trans(Bool, False{}, y, True{}, Equal.sym(Bool, y, False{}, more(eb)), hy))

# A walk that does not wait does not wait with more arguments
# ------------------------------------------------------------

def evf.w.if(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>,
  h: {El.Eval.waits(El.Eval.walk.if(b, r)) == False{} : Bool},
  g: {El.Eval.waits(r) == False{} : Bool} -> {El.Eval.waits(s) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.if(b, s)) == False{} : Bool}:
  match b:
    case True{}:
      g(h)
    case False{}:
      {==}

def evf.w.pick(b: Bool, -r1: Maybe<Maybe<Bk.Term>>, -s1: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>, -s2: Maybe<Maybe<Bk.Term>>,
  h: {El.Eval.waits(El.Eval.walk.pick(b, r1, s1)) == False{} : Bool},
  g1: {El.Eval.waits(r1) == False{} : Bool} -> {El.Eval.waits(r2) == False{} : Bool},
  g2: {El.Eval.waits(s1) == False{} : Bool} -> {El.Eval.waits(s2) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.pick(b, r2, s2)) == False{} : Bool}:
  match b:
    case True{}:
      g1(h)
    case False{}:
      g2(h)

def evf.w.app(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, -v: Bk.Term,
  h: {El.Eval.waits(El.Eval.walk.app(b, r, u)) == False{} : Bool},
  g: {El.Eval.waits(r) == False{} : Bool} -> {El.Eval.waits(s) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.app(b, s, v)) == False{} : Bool}:
  match b:
    case True{}:
      g(h)
    case False{}:
      {==}

# the walk of the case tree t, with e bound, on xs then ys
def evf.WM(t: Bk.Term, e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, ys: List<&2, El.Arg>) -> Type:
  {El.Eval.waits(El.Eval.walk(t, e, List.append(&2, El.Arg, xs, ys))) == False{} : Bool}

def evf.walk.more(t: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  h: {El.Eval.waits(El.Eval.walk(t, e, xs)) == False{} : Bool}) -> evf.WM(t, e, xs, ys):
  match t:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      match xs:
        case Nil{}:
          evf.ft(evf.WM(Bk.Term.Lam{z0, z1}, e, Nil{}, ys), h)
        case Con{El.Arg{+q, +x}, +rest}:
          evf.w.if(El.Quan.binds(z0, q, x), El.Eval.walk(z1, Con{x, e}, rest), El.Eval.walk(z1, Con{x, e}, List.append(&2, El.Arg, rest, ys)), h,
            hr => evf.walk.more(z1, Con{x, e}, rest, ys, hr))
    case Bk.Term.App{+z0, +z1, +z2}:
      match z2:
        case Bk.Term.Var{+y0}:
          evf.w.app(El.Term.takes(El.Term.head(z1)), El.Eval.walk(z1, e, Con{El.Arg{z0, El.Env.sub(e, y0)}, xs}),
            El.Eval.walk(z1, e, Con{El.Arg{z0, El.Env.sub(e, y0)}, List.append(&2, El.Arg, xs, ys)}),
            El.Term.spine(xs, El.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Var{y0}}, e, 0n)),
            El.Term.spine(List.append(&2, El.Arg, xs, ys), El.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Var{y0}}, e, 0n)), h,
            hr => evf.walk.more(z1, e, Con{El.Arg{z0, El.Env.sub(e, y0)}, xs}, ys, hr))
        case Bk.Term.Ref{+y0}:
          {==}
        case Bk.Term.Ann{+y0, +y1}:
          {==}
        case Bk.Term.Let{+y0, +y1, +y2}:
          {==}
        case Bk.Term.Typ{+y0}:
          {==}
        case Bk.Term.Min{+y0, +y1}:
          {==}
        case Bk.Term.All{+y0, +y1, +y2}:
          {==}
        case Bk.Term.Lam{+y0, +y1}:
          {==}
        case Bk.Term.App{+y0, +y1, +y2}:
          {==}
        case Bk.Term.Sig{+y0, +y1, +y2}:
          {==}
        case Bk.Term.Tup{+y0, +y1, +y2}:
          {==}
        case Bk.Term.Prj{+y0}:
          {==}
        case Bk.Term.Enu{+y0}:
          {==}
        case Bk.Term.Lab{+y0}:
          {==}
        case Bk.Term.Mat{+y0, +y1, +y2}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{+y0, +y1, +y2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{+y0, +y1, +y2}:
          {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      match xs:
        case Nil{}:
          evf.ft(evf.WM(Bk.Term.Prj{z0}, e, Nil{}, ys), h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Var{+y0}:
              {==}
            case Bk.Term.Ref{+y0}:
              {==}
            case Bk.Term.Ann{+y0, +y1}:
              {==}
            case Bk.Term.Let{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Typ{+y0}:
              {==}
            case Bk.Term.Min{+y0, +y1}:
              {==}
            case Bk.Term.All{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Lam{+y0, +y1}:
              {==}
            case Bk.Term.App{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Sig{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Tup{+y0, +y1, +y2}:
              evf.w.if(El.Quan.live(q), El.Eval.walk(z0, e, Con{El.Arg{El.Quan.fld(y0, q), y1}, Con{El.Arg{q, y2}, rest}}),
                El.Eval.walk(z0, e, Con{El.Arg{El.Quan.fld(y0, q), y1}, Con{El.Arg{q, y2}, List.append(&2, El.Arg, rest, ys)}}), h,
                hr => evf.walk.more(z0, e, Con{El.Arg{El.Quan.fld(y0, q), y1}, Con{El.Arg{q, y2}, rest}}, ys, hr))
            case Bk.Term.Prj{+y0}:
              {==}
            case Bk.Term.Enu{+y0}:
              {==}
            case Bk.Term.Lab{+y0}:
              {==}
            case Bk.Term.Mat{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{+y0, +y1, +y2}:
              {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match xs:
        case Nil{}:
          evf.ft(evf.WM(Bk.Term.Mat{z0, z1, z2}, e, Nil{}, ys), h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Var{+y0}:
              {==}
            case Bk.Term.Ref{+y0}:
              {==}
            case Bk.Term.Ann{+y0, +y1}:
              {==}
            case Bk.Term.Let{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Typ{+y0}:
              {==}
            case Bk.Term.Min{+y0, +y1}:
              {==}
            case Bk.Term.All{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Lam{+y0, +y1}:
              {==}
            case Bk.Term.App{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Sig{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Tup{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Prj{+y0}:
              {==}
            case Bk.Term.Enu{+y0}:
              {==}
            case Bk.Term.Lab{+y0}:
              evf.w.if(El.Quan.live(q), El.Eval.walk.pick(Sd.Name.is_eq(y0, z0), El.Eval.walk(z1, e, rest), El.Eval.walk(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, rest})),
                El.Eval.walk.pick(Sd.Name.is_eq(y0, z0), El.Eval.walk(z1, e, List.append(&2, El.Arg, rest, ys)), El.Eval.walk(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, List.append(&2, El.Arg, rest, ys)})), h,
                hr => evf.w.pick(Sd.Name.is_eq(y0, z0), El.Eval.walk(z1, e, rest), El.Eval.walk(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, rest}),
                  El.Eval.walk(z1, e, List.append(&2, El.Arg, rest, ys)), El.Eval.walk(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, List.append(&2, El.Arg, rest, ys)}), hr,
                  a1 => evf.walk.more(z1, e, rest, ys, a1), a2 => evf.walk.more(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, rest}, ys, a2)))
            case Bk.Term.Mat{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{+y0, +y1, +y2}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{+y0, +y1, +y2}:
              {==}
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          evf.ft(evf.WM(Bk.Term.Efq{}, e, Nil{}, ys), h)
        case Con{+x, +rest}:
          {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

# the same for a call's walk, from the head of its spine
def evf.cwd.more(mb: Maybe<Bk.Def>, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  h: {El.Eval.waits(El.Eval.callWalk.def(mb, xs)) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.def(mb, List.append(&2, El.Arg, xs, ys))) == False{} : Bool}:
  match mb:
    case None{}:
      {==}
    case Some{Bk.Def{+k, +T, +v, +o}}:
      evf.walk.more(v, Nil{}, xs, ys, h)

def evf.cwh.more(+ds: List<&2, Bk.Def>, hd: Bk.Term, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  h: {El.Eval.waits(El.Eval.callWalk.head(ds, hd, xs)) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.head(ds, hd, List.append(&2, El.Arg, xs, ys))) == False{} : Bool}:
  match hd:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      evf.cwd.more(El.Book.get(ds, z0), xs, ys, h)
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

# the arguments of a spine, in front of xs then ys
def evf.args.app(t: Bk.Term, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) ->
  {El.Term.args(t, List.append(&2, El.Arg, xs, ys)) == List.append(&2, El.Arg, El.Term.args(t, xs), ys) : List<&2, El.Arg>}:
  match t:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      evf.args.app(z1, Con{El.Arg{z0, z2}, xs}, ys)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

# a call's walk that does not wait does not wait with one more argument
def evf.cw.app(+ds: List<&2, Bk.Def>, +u: Bk.Term, +q: Bk.Quan, +a: Bk.Term,
  h: {El.Eval.waits(El.Eval.callWalk(ds, u)) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, u, a})) == False{} : Bool}:
  %Equal.sym(List<&2, El.Arg>, El.Term.args(u, List.append(&2, El.Arg, Nil{}, [El.Arg{q, a}])), List.append(&2, El.Arg, El.Term.args(u, Nil{}), [El.Arg{q, a}]),
    evf.args.app(u, Nil{}, [El.Arg{q, a}])) : {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(u), _)) == False{} : Bool}
  evf.cwh.more(ds, El.Term.head(u), El.Term.args(u, Nil{}), [El.Arg{q, a}], h)

def evf.cw.acc(+ds: List<&2, Bk.Def>, +f: Bk.Term, +acc: List<&2, El.Arg>,
  hw: {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), El.Term.args(f, acc))) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), List.append(&2, El.Arg, El.Term.args(f, Nil{}), acc))) == True{} : Bool}:
  %evf.args.app(f, Nil{}, acc) : {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), _)) == True{} : Bool}
  hw

# a call's walk that waits with more arguments waits with none
def evf.cw.back(+ds: List<&2, Bk.Def>, +f: Bk.Term, +acc: List<&2, El.Arg>,
  hw: {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), El.Term.args(f, acc))) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk(ds, f)) == True{} : Bool}:
  +hw2 = evf.cw.acc(ds, f, acc, hw)
  evf.bool.back(El.Eval.waits(El.Eval.callWalk(ds, f)), El.Eval.waits(El.Eval.callWalk(ds, f)),
    El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), List.append(&2, El.Arg, El.Term.args(f, Nil{}), acc))), {==},
    e => evf.cwh.more(ds, El.Term.head(f), El.Term.args(f, Nil{}), acc, e), hw2)

# Values
# ------

# a spine of a def on arguments that are values is a value when its walk waits
def evf.vals.tf(+ds: List<&2, Bk.Def>, u: Bk.Term, ht: {El.Eval.vals(ds, u, True{}) == True{} : Bool}) ->
  {El.Eval.vals(ds, u, False{}) == El.Eval.waits(El.Eval.callWalk(ds, u)) : Bool}:
  match u:
    case Bk.Term.Var{+z0}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Var{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Var{z0})) : Bool}, ht)
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Ann{z0, z1}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Ann{z0, z1})) : Bool}, ht)
    case Bk.Term.Let{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Let{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Let{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Typ{+z0}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Typ{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Typ{z0})) : Bool}, ht)
    case Bk.Term.Min{+z0, +z1}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Min{z0, z1}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Min{z0, z1})) : Bool}, ht)
    case Bk.Term.All{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.All{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.All{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Lam{+z0, +z1}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Lam{z0, z1}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Lam{z0, z1})) : Bool}, ht)
    case Bk.Term.App{+z0, +z1, +z2}:
      %Equal.sym(Bool, Bool.and(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{}))), True{}, ht) :
        {Bool.and(_, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}))) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})) : Bool}
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Sig{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Sig{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Tup{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Tup{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Prj{+z0}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Prj{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Prj{z0})) : Bool}, ht)
    case Bk.Term.Enu{+z0}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Enu{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Enu{z0})) : Bool}, ht)
    case Bk.Term.Lab{+z0}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Lab{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Lab{z0})) : Bool}, ht)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Mat{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Mat{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Efq{}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Efq{}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Efq{})) : Bool}, ht)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Eql{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Eql{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Rfl{}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Rfl{}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Rfl{})) : Bool}, ht)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.vals(ds, Bk.Term.Rwt{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Rwt{z0, z1, z2})) : Bool}, ht)

# the call of a walk that waits is none
def evf.call.none(ok: Bool, r: Maybe<Maybe<Bk.Term>>, h: {El.Eval.waits(r) == True{} : Bool}) -> {El.Eval.call.if(ok, r) == None{} : Maybe<Bk.Term>}:
  match ok:
    case True{}:
      match r:
        case None{}:
          evf.bool.ft({El.Eval.call.if(True{}, None{}) == None{} : Maybe<Bk.Term>}, h)
        case Some{+s}:
          match s:
            case None{}:
              {==}
            case Some{+u}:
              evf.bool.ft({El.Eval.call.if(True{}, Some{Some{u}}) == None{} : Maybe<Bk.Term>}, h)
    case False{}:
      {==}

# the redex of a spine of a def is its call
def evf.redex.call(+ds: List<&2, Bk.Def>, g: Bk.Term, +q: Bk.Quan, +x: Bk.Term, ht: {El.Eval.vals(ds, g, True{}) == True{} : Bool}) ->
  {El.Eval.redex(ds, q, g, x) == El.Eval.call(ds, Bk.Term.App{q, g, x}) : Maybe<Bk.Term>}:
  match g:
    case Bk.Term.Var{+z0}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Var{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Var{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Ann{z0, z1}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Ann{z0, z1}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Let{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Let{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Typ{+z0}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Typ{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Typ{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Min{+z0, +z1}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Min{z0, z1}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Min{z0, z1}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.All{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.All{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lam{+z0, +z1}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Lam{z0, z1}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Lam{z0, z1}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Sig{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Tup{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Prj{+z0}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Prj{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Enu{+z0}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Enu{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Enu{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lab{+z0}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Lab{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Lab{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Mat{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Efq{}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Efq{}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Efq{}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Eql{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rfl{}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Rfl{}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Rfl{}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      evf.bool.ft({El.Eval.redex(ds, q, Bk.Term.Rwt{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)

# App q f x has no step, when f has none, is a value, and x has none and is a
# value when q is live, and the redex is none
def evf.app.none(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool, -r: Maybe<Bk.Term>,
  esf: {sf == None{} : Maybe<Bk.Term>}, hx: {Bool.or(Bool.not(live), vx) == True{} : Bool},
  esx: {vx == True{} : Bool} -> {sx == None{} : Maybe<Bk.Term>}, er: {r == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}:
  match sf:
    case Some{+f2}:
      Empty.absurd({El.Eval.step.app(q, f, x, Some{f2}, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}, evf.sm.ne(f2, esf))
    case None{}:
      match vf:
        case False{}:
          {==}
        case True{}:
          match live:
            case False{}:
              er
            case True{}:
              match sx:
                case Some{+x2}:
                  Empty.absurd({El.Eval.step.app(q, f, x, None{}, True{}, True{}, Some{x2}, vx, r) == None{} : Maybe<Bk.Term>}, evf.sm.ne(x2, esx(hx)))
                case None{}:
                  match vx:
                    case True{}:
                      er
                    case False{}:
                      {==}

# Tup q a b has no step, when a has none when it is a value and q live, and b
# has none
def evf.tup.none(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>,
  hx: {Bool.or(Bool.not(live), va) == True{} : Bool}, esa: {va == True{} : Bool} -> {sa == None{} : Maybe<Bk.Term>},
  esb: {sb == None{} : Maybe<Bk.Term>}) -> {El.Eval.step.tup(q, a, b, live, sa, va, sb) == None{} : Maybe<Bk.Term>}:
  match live:
    case False{}:
      %Equal.sym(Maybe<Bk.Term>, sb, None{}, esb) : {El.Eval.step.tup_b(q, a, _) == None{} : Maybe<Bk.Term>}
      {==}
    case True{}:
      match sa:
        case Some{+a2}:
          Empty.absurd({El.Eval.step.tup(q, a, b, True{}, Some{a2}, va, sb) == None{} : Maybe<Bk.Term>}, evf.sm.ne(a2, esa(hx)))
        case None{}:
          match va:
            case True{}:
              %Equal.sym(Maybe<Bk.Term>, sb, None{}, esb) : {El.Eval.step.tup_b(q, a, _) == None{} : Maybe<Bk.Term>}
              {==}
            case False{}:
              {==}

# A value has no step
# -------------------

# what evf.stops says has no step: a value (a False), or a spine of a def on
# arguments that are values, whose walk with more arguments acc waits (a True)
def evf.SH(a: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, +acc: List<&2, El.Arg>) -> Data:
  match a:
    case False{}:
      {El.Eval.vals(ds, t, False{}) == True{} : Bool}
    case True{}:
      evf.P2({El.Eval.vals(ds, t, True{}) == True{} : Bool},
        {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(t), El.Term.args(t, acc))) == True{} : Bool})

def evf.stops(t: Bk.Term, a: Bool, +ds: List<&2, Bk.Def>, +acc: List<&2, El.Arg>, +h: evf.SH(a, ds, t, acc)) ->
  {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Var{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Var{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Ref{+z0}:
      match a:
        case False{}:
          evf.call.none(True{}, El.Eval.callWalk(ds, Bk.Term.Ref{z0}), h)
        case True{}:
          (ht, hw) = h
          evf.call.none(True{}, El.Eval.callWalk(ds, Bk.Term.Ref{z0}), evf.cw.back(ds, Bk.Term.Ref{z0}, acc, hw))
    case Bk.Term.Ann{+z0, +z1}:
      match a:
        case False{}:
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Ann{z0, z1}) == None{} : Maybe<Bk.Term>}, h)
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Ann{z0, z1}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Let{+z0, +z1, +z2}:
      match a:
        case False{}:
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Let{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, h)
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Let{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Typ{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Typ{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Min{+z0, +z1}:
      match a:
        case False{}:
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Min{z0, z1}) == None{} : Maybe<Bk.Term>}, h)
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Min{z0, z1}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.All{+z0, +z1, +z2}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.All{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lam{+z0, +z1}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Lam{z0, z1}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.App{+z0, +z1, +z2}:
      match a:
        case False{}:
          +ok = evf.and.l(Bool.and(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{}))), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), h)
          +hw = evf.and.r(Bool.and(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{}))), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), h)
          +hg = evf.and.l(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ok)
          +hx = evf.and.r(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ok)
          +er = Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, z0, z1, z2), El.Eval.call(ds, Bk.Term.App{z0, z1, z2}), None{},
            evf.redex.call(ds, z1, z0, z2, hg),
            evf.call.none(El.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, True{}), El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}), hw))
          evf.app.none(z0, z1, z2, El.Eval.step(ds, z1), El.Eval.vals(ds, z1, False{}), El.Quan.live(z0), El.Eval.step(ds, z2), El.Eval.vals(ds, z2, False{}),
            El.Eval.redex(ds, z0, z1, z2), evf.stops(z1, True{}, ds, [El.Arg{z0, z2}], (hg, hw)), hx, e => evf.stops(z2, False{}, ds, Nil{}, e), er)
        case True{}:
          (+ht, +hw) = h
          +hg = evf.and.l(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ht)
          +hx = evf.and.r(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ht)
          +er = Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, z0, z1, z2), El.Eval.call(ds, Bk.Term.App{z0, z1, z2}), None{},
            evf.redex.call(ds, z1, z0, z2, hg),
            evf.call.none(El.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, True{}), El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}), evf.cw.back(ds, Bk.Term.App{z0, z1, z2}, acc, hw)))
          evf.app.none(z0, z1, z2, El.Eval.step(ds, z1), El.Eval.vals(ds, z1, False{}), El.Quan.live(z0), El.Eval.step(ds, z2), El.Eval.vals(ds, z2, False{}),
            El.Eval.redex(ds, z0, z1, z2), evf.stops(z1, True{}, ds, Con{El.Arg{z0, z2}, acc}, (hg, hw)), hx, e => evf.stops(z2, False{}, ds, Nil{}, e), er)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Sig{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      match a:
        case False{}:
          +hx = evf.and.l(Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z1, False{})), El.Eval.vals(ds, z2, False{}), h)
          +hb = evf.and.r(Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z1, False{})), El.Eval.vals(ds, z2, False{}), h)
          evf.tup.none(z0, z1, z2, El.Quan.live(z0), El.Eval.step(ds, z1), El.Eval.vals(ds, z1, False{}), El.Eval.step(ds, z2), hx,
            e => evf.stops(z1, False{}, ds, Nil{}, e), evf.stops(z2, False{}, ds, Nil{}, hb))
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Tup{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Prj{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Prj{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Enu{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Enu{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lab{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Lab{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Mat{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Efq{}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Efq{}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Eql{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rfl{}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Rfl{}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      match a:
        case False{}:
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Rwt{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, h)
        case True{}:
          (ht, hw) = h
          evf.bool.ft({El.Eval.step(ds, Bk.Term.Rwt{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)

# a value has no step (Lean's eval_value)
def evf.ev.stops(+ds: List<&2, Bk.Def>, +t: Bk.Term, h: {El.Eval.vals(ds, t, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  evf.stops(t, False{}, ds, Nil{}, h)

# Output fits at halt 0 (16-byte cells, 11-field Cir.State, Cir.exec.go with funcs)
# --------------------------------------------------------------------------------

def cf.D_mono(k: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(N.D(k, a), N.D(k, b)):
  match k:
    case 0n:
      h
    case 1n+(+q):
      N.double_mono(N.D(q, a), N.D(q, b), cf.D_mono(q, a, b, h))

def cf.le_double(+a: Nat) -> N.Le(a, Nat.double(a)):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      N.le_succ(p, Nat.double(p), cf.le_double(p))

def cf.D_ge(k: Nat, +a: Nat) -> N.Le(a, N.D(k, a)):
  match k:
    case 0n:
      N.le_refl(a)
    case 1n+(+q):
      N.le_trans(a, N.D(q, a), Nat.double(N.D(q, a)), cf.D_ge(q, a), cf.le_double(N.D(q, a)))

def cf.u32_nat_eq(+a: U32, +b: U32, e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b,
    Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a)),
    Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), e),
      Z.from.to(b)))

def cf.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def cf.succ_inj(+a: Nat, +b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, z => cf.pred(z), 1n+a, 1n+b, e)

def cf.double_inj(+a: Nat, +b: Nat, e: {Nat.double(a) == Nat.double(b) : Nat}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      Empty.absurd({0n == 1n+q : Nat}, N.le_rw_r(1n, 2n+Nat.double(q), 0n, Equal.sym(Nat, 0n, 2n+Nat.double(q), e), N.le_zero(1n+Nat.double(q))))
    case 1n+(+p) 0n:
      Empty.absurd({1n+p == 0n : Nat}, N.le_rw_r(1n, 2n+Nat.double(p), 0n, e, N.le_zero(1n+Nat.double(p))))
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, p, q,
        cf.double_inj(p, q, cf.succ_inj(Nat.double(p), Nat.double(q), cf.succ_inj(1n+Nat.double(p), 1n+Nat.double(q), e))))

def cf.D_inj(k: Nat, +a: Nat, +b: Nat, e: {N.D(k, a) == N.D(k, b) : Nat}) -> {a == b : Nat}:
  match k:
    case 0n:
      e
    case 1n+(+q):
      cf.D_inj(q, a, b, cf.double_inj(N.D(q, a), N.D(q, b), e))

def cf.pout(n: Nat, c: Bool, w: Word(n)) -> Bool:
  match n:
    case 0n:
      c
    case 1n+q:
      match w:
        case WCon{b, t}:
          cf.pout(q, b, t)

def cf.shl_put(n: Nat, c: Bool, +w: Word(n)) ->
  {Nat.add(Word.to_nat(n, Word.shl.put(n, c, w)), N.D(n, Z.H.bn(cf.pout(n, c, w)))) ==
    Nat.add(Z.H.bn(c), Nat.double(Word.to_nat(n, w))) : Nat}:
  match n:
    case 0n:
      match c w:
        case False{} WNil{}:
          {==}
        case True{} WNil{}:
          {==}
    case 1n+(+q):
      match c w:
        case False{} WCon{False{}, +t}:
          +ih = cf.shl_put(q, False{}, t)
          Equal.trans(Nat,
            Nat.add(Nat.double(Word.to_nat(q, Word.shl.put(q, False{}, t))), Nat.double(N.D(q, Z.H.bn(cf.pout(q, False{}, t))))),
            Nat.double(Nat.add(Word.to_nat(q, Word.shl.put(q, False{}, t)), N.D(q, Z.H.bn(cf.pout(q, False{}, t))))),
            Nat.double(Nat.double(Word.to_nat(q, t))),
            Z.H.dd(Word.to_nat(q, Word.shl.put(q, False{}, t)), N.D(q, Z.H.bn(cf.pout(q, False{}, t)))),
            Equal.cong(Nat, Nat, z => Nat.double(z),
              Nat.add(Word.to_nat(q, Word.shl.put(q, False{}, t)), N.D(q, Z.H.bn(cf.pout(q, False{}, t)))),
              Nat.double(Word.to_nat(q, t)), ih))
        case True{} WCon{False{}, +t}:
          +ih = cf.shl_put(q, False{}, t)
          Equal.cong(Nat, Nat, z => 1n+z,
            Nat.add(Nat.double(Word.to_nat(q, Word.shl.put(q, False{}, t))), Nat.double(N.D(q, Z.H.bn(cf.pout(q, False{}, t))))),
            Nat.double(Nat.double(Word.to_nat(q, t))),
            Equal.trans(Nat,
              Nat.add(Nat.double(Word.to_nat(q, Word.shl.put(q, False{}, t))), Nat.double(N.D(q, Z.H.bn(cf.pout(q, False{}, t))))),
              Nat.double(Nat.add(Word.to_nat(q, Word.shl.put(q, False{}, t)), N.D(q, Z.H.bn(cf.pout(q, False{}, t))))),
              Nat.double(Nat.double(Word.to_nat(q, t))),
              Z.H.dd(Word.to_nat(q, Word.shl.put(q, False{}, t)), N.D(q, Z.H.bn(cf.pout(q, False{}, t)))),
              Equal.cong(Nat, Nat, z => Nat.double(z),
                Nat.add(Word.to_nat(q, Word.shl.put(q, False{}, t)), N.D(q, Z.H.bn(cf.pout(q, False{}, t)))),
                Nat.double(Word.to_nat(q, t)), ih)))
        case False{} WCon{True{}, +t}:
          +ih = cf.shl_put(q, True{}, t)
          Equal.trans(Nat,
            Nat.add(Nat.double(Word.to_nat(q, Word.shl.put(q, True{}, t))), Nat.double(N.D(q, Z.H.bn(cf.pout(q, True{}, t))))),
            Nat.double(Nat.add(Word.to_nat(q, Word.shl.put(q, True{}, t)), N.D(q, Z.H.bn(cf.pout(q, True{}, t))))),
            2n+Nat.double(Nat.double(Word.to_nat(q, t))),
            Z.H.dd(Word.to_nat(q, Word.shl.put(q, True{}, t)), N.D(q, Z.H.bn(cf.pout(q, True{}, t)))),
            Equal.cong(Nat, Nat, z => Nat.double(z),
              Nat.add(Word.to_nat(q, Word.shl.put(q, True{}, t)), N.D(q, Z.H.bn(cf.pout(q, True{}, t)))),
              1n+Nat.double(Word.to_nat(q, t)), ih))
        case True{} WCon{True{}, +t}:
          +ih = cf.shl_put(q, True{}, t)
          Equal.cong(Nat, Nat, z => 1n+z,
            Nat.add(Nat.double(Word.to_nat(q, Word.shl.put(q, True{}, t))), Nat.double(N.D(q, Z.H.bn(cf.pout(q, True{}, t))))),
            2n+Nat.double(Nat.double(Word.to_nat(q, t))),
            Equal.trans(Nat,
              Nat.add(Nat.double(Word.to_nat(q, Word.shl.put(q, True{}, t))), Nat.double(N.D(q, Z.H.bn(cf.pout(q, True{}, t))))),
              Nat.double(Nat.add(Word.to_nat(q, Word.shl.put(q, True{}, t)), N.D(q, Z.H.bn(cf.pout(q, True{}, t))))),
              2n+Nat.double(Nat.double(Word.to_nat(q, t))),
              Z.H.dd(Word.to_nat(q, Word.shl.put(q, True{}, t)), N.D(q, Z.H.bn(cf.pout(q, True{}, t)))),
              Equal.cong(Nat, Nat, z => Nat.double(z),
                Nat.add(Word.to_nat(q, Word.shl.put(q, True{}, t)), N.D(q, Z.H.bn(cf.pout(q, True{}, t)))),
                1n+Nat.double(Word.to_nat(q, t)), ih)))

def cf.noc_w(o: Bool, +n: Nat, +V: Nat, +X: Nat, +W: Nat, +hW: {W == Z.H.W(n) : Nat},
  e: {Nat.add(V, N.D(n, Z.H.bn(o))) == X : Nat}, h: N.Le(1n+X, W)) -> {V == X : Nat}:
  match o:
    case False{}:
      Equal.trans(Nat, V, Nat.add(V, N.D(n, 0n)), X, Z.H.noc.z(n, V), e)
    case True{}:
      +ew = Equal.trans(Nat, Nat.add(V, W), Nat.add(V, N.D(n, Z.H.bn(True{}))), X,
        Equal.cong(Nat, Nat, z => Nat.add(V, z), W, N.D(n, Z.H.bn(True{})), Equal.trans(Nat, W, Z.H.W(n), N.D(n, Z.H.bn(True{})), hW, Z.w.d(n))),
        e)
      +hge = N.le_rw_r(W, Nat.add(V, W), X, ew, N.le_add_l(V, W))
      Empty.absurd({V == X : Nat}, N.not_succ_le(W, N.le_trans(1n+W, 1n+X, W, hge, h)))

def cf.shl_eq_put(n: Nat, w: Word(n)) -> {Word.shl(n, w) == Word.shl.put(n, False{}, w) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{_, _}:
          {==}

def cf.shl_exact(+s: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  h: N.Le(1n+Nat.double(U32.to_nat(s)), W)) ->
  {U32.to_nat(U32.shl(s)) == Nat.double(U32.to_nat(s)) : Nat}:
  match s:
    case U32{+sw}:
      Equal.trans(Nat, Word.to_nat(32n, Word.shl(32n, sw)), Word.to_nat(32n, Word.shl.put(32n, False{}, sw)), Nat.double(Word.to_nat(32n, sw)),
        Equal.cong(Word(32n), Nat, z => Word.to_nat(32n, z), Word.shl(32n, sw), Word.shl.put(32n, False{}, sw), cf.shl_eq_put(32n, sw)),
        cf.noc_w(cf.pout(32n, False{}, sw), 32n, Word.to_nat(32n, Word.shl.put(32n, False{}, sw)), Nat.double(Word.to_nat(32n, sw)),
          W, hW, cf.shl_put(32n, False{}, sw), h))

def cf.shln_exact(j: Nat, +u: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +h: N.Le(1n+N.D(j, U32.to_nat(u)), W)) ->
  {U32.to_nat(U32.shln(u, j)) == N.D(j, U32.to_nat(u)) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+(+q):
      +s = U32.shln(u, q)
      +hq = N.le_trans(1n+N.D(q, U32.to_nat(u)), 1n+Nat.double(N.D(q, U32.to_nat(u))), W,
        cf.le_double(N.D(q, U32.to_nat(u))), h)
      +eq = cf.shln_exact(q, u, W, hW, hq)
      +hs = N.le_rw_l(1n+Nat.double(N.D(q, U32.to_nat(u))), 1n+Nat.double(U32.to_nat(s)), W,
        Equal.cong(Nat, Nat, z => 1n+Nat.double(z), N.D(q, U32.to_nat(u)), U32.to_nat(s),
          Equal.sym(Nat, U32.to_nat(s), N.D(q, U32.to_nat(u)), eq)), h)
      Equal.trans(Nat, U32.to_nat(U32.shl(s)), Nat.double(U32.to_nat(s)), Nat.double(N.D(q, U32.to_nat(u))),
        cf.shl_exact(s, W, hW, hs),
        Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(s), N.D(q, U32.to_nat(u)), eq))

def cf.at.nat(+c: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, h: N.Le(1n+N.D(4n, U32.to_nat(c)), W)) ->
  {U32.to_nat(Cr.Cir.at(c)) == N.D(4n, U32.to_nat(c)) : Nat}:
  cf.shln_exact(4n, c, W, hW, h)

def cf.shr_up(x: U32) -> N.Le(1n+U32.to_nat(x), Nat.double(1n+U32.to_nat(U32.shr(x)))):
  match x:
    case U32{w}:
      match w:
        case WCon{False{}, +t}:
          +a = Word.to_nat(31n, t)
          N.le_rw_r(1n+Nat.double(a), Nat.double(1n+a), Nat.double(1n+Word.to_nat(32n, Word.shr.pad(31n, t))),
            Equal.cong(Nat, Nat, v => Nat.double(1n+v), a, Word.to_nat(32n, Word.shr.pad(31n, t)),
              Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), a, Z.pad.val(31n, t))),
            N.le_add_l(1n, 1n+Nat.double(a)))
        case WCon{True{}, +t}:
          +a = Word.to_nat(31n, t)
          N.le_rw_r(2n+Nat.double(a), Nat.double(1n+a), Nat.double(1n+Word.to_nat(32n, Word.shr.pad(31n, t))),
            Equal.cong(Nat, Nat, v => Nat.double(1n+v), a, Word.to_nat(32n, Word.shr.pad(31n, t)),
              Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), a, Z.pad.val(31n, t))),
            N.le_refl(2n+Nat.double(a)))

def cf.shrn_up(+k: Nat, +x: U32) -> N.Le(1n+U32.to_nat(x), N.D(k, 1n+U32.to_nat(U32.shrn(x, k)))):
  match k:
    case 0n:
      N.le_refl(1n+U32.to_nat(x))
    case 1n+(+q):
      +y = U32.shr(x)
      +Sq = U32.to_nat(U32.shrn(y, q))
      +h = N.le_trans(1n+U32.to_nat(x), Nat.double(1n+U32.to_nat(y)), Nat.double(N.D(q, 1n+Sq)), cf.shr_up(x),
        N.double_mono(1n+U32.to_nat(y), N.D(q, 1n+Sq), cf.shrn_up(q, y)))
      N.le_rw_r(1n+U32.to_nat(x), Nat.double(N.D(q, 1n+Sq)), Nat.double(N.D(q, 1n+U32.to_nat(U32.shrn(x, 1n+q)))),
        Equal.cong(U32, Nat, z => Nat.double(N.D(q, 1n+U32.to_nat(z))), U32.shrn(y, q), U32.shrn(x, 1n+q),
          Equal.sym(U32, U32.shrn(x, 1n+q), U32.shrn(y, q), Z.shrn.succ(x, q))), h)

def cf.lit_268435456() -> {268435456 == U32{N.bit(32n, 28n)} : U32}:
  {==}

def cf.val_268435456() -> {U32.to_nat(268435456) == N.D(28n, 1n) : Nat}:
  %Equal.sym(U32, 268435456, U32{N.bit(32n, 28n)}, cf.lit_268435456()) : {U32.to_nat(_) == N.D(28n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 28n)}), Word.to_nat(32n, N.bit(32n, 28n)), N.u32_to_nat(N.bit(32n, 28n))) : {_ == N.D(28n, 1n) : Nat}
  N.bit_val(32n, 28n, Unit{})

def cf.p28_w() -> {N.D(4n, N.D(28n, 1n)) == Z.H.W(32n) : Nat}:
  Equal.trans(Nat, N.D(4n, N.D(28n, 1n)), N.D(32n, 1n), Z.H.W(32n),
    N.D_add(4n, 28n, 32n, 1n, {==}), Z.d32.w(Z.H.W(32n), {==}))

def cf.is_max(n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+q:
      match w:
        case WCon{False{}, _}:
          False{}
        case WCon{True{}, t}:
          cf.is_max(q, t)

def cf.winc_eq(n: Nat, +w: Word(n)) -> {Nat.add(Word.to_nat(n, Word.inc(n, w)), N.D(n, Z.H.bn(cf.is_max(n, w)))) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+q):
      match w:
        case WCon{False{}, +t}:
          Equal.sym(Nat, 1n+Nat.double(Word.to_nat(q, t)), Nat.add(1n+Nat.double(Word.to_nat(q, t)), N.D(1n+q, 0n)),
            Z.H.noc.z(1n+q, 1n+Nat.double(Word.to_nat(q, t))))
        case WCon{True{}, +t}:
          Equal.trans(Nat,
            Nat.add(Nat.double(Word.to_nat(q, Word.inc(q, t))), Nat.double(N.D(q, Z.H.bn(cf.is_max(q, t))))),
            Nat.double(Nat.add(Word.to_nat(q, Word.inc(q, t)), N.D(q, Z.H.bn(cf.is_max(q, t))))),
            2n+Nat.double(Word.to_nat(q, t)),
            Z.H.dd(Word.to_nat(q, Word.inc(q, t)), N.D(q, Z.H.bn(cf.is_max(q, t)))),
            Equal.cong(Nat, Nat, z => Nat.double(z),
              Nat.add(Word.to_nat(q, Word.inc(q, t)), N.D(q, Z.H.bn(cf.is_max(q, t)))),
              1n+Word.to_nat(q, t), cf.winc_eq(q, t)))

def cf.inc_nat(+x: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, h: N.Le(2n+U32.to_nat(x), W)) ->
  {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat}:
  match x:
    case U32{+w}:
      cf.noc_w(cf.is_max(32n, w), 32n, Word.to_nat(32n, Word.inc(32n, w)), 1n+Word.to_nat(32n, w),
        W, hW, cf.winc_eq(32n, w), h)

def cf.nle_of.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_le(c) == False{} : Bool}) -> N.Le(1n+y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n+y, x), N.false_ne_true(Equal.sym(Bool, True{}, False{}, e)))
    case EQ{}:
      Empty.absurd(N.Le(1n+y, x), N.false_ne_true(Equal.sym(Bool, True{}, False{}, e)))
    case GT{}:
      r

def cf.nle_of(+a: U32, +b: U32, e: {U32.is_le(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  cf.nle_of.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def cf.some_inj(+a: U32, +b: U32, e: {Some{a} == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, a), Some{a}, Some{b}, e)

def cf.is_some(m: Maybe<&2, U32>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def cf.none_some(-p: U32, e: {None{} == Some{p} : Maybe<&2, U32>}) -> Empty:
  %Equal.sym(Maybe<&2, U32>, None{}, Some{p}, e) : cf.is_some(_)
  Unit{}

def cf.Mem.bytes(+p: U32) -> Nat:
  N.D(16n, U32.to_nat(Wa.Wasm.min(p, 65536)))

def cf.Fits.of(+nx: U32, +pg: U32, +on: U32) -> Data:
  N.Le(Nat.add(N.D(4n, U32.to_nat(nx)), U32.to_nat(on)), cf.Mem.bytes(pg))

def cf.Fits(st: Cr.Cir.State) -> Data:
  match st:
    case Cr.Cir.State{_, _, _, nx, _, _, pg, _, _, _, on}:
      cf.Fits.of(nx, pg, on)

def cf.FitsOut(o: Cr.Cir.Out) -> Data:
  match o:
    case Cr.Cir.Out.next{st}:
      cf.Fits(st)
    case Cr.Cir.Out.br{_, st}:
      cf.Fits(st)
    case Cr.Cir.Out.halt{_, st}:
      cf.Fits(st)
    case _:
      Unit

def cf.NewCells(st: Cr.Cir.State) -> Data:
  match st:
    case Cr.Cir.State{_, _, fr, _, _, _, _, _, _, _, _}:
      {fr == 0 : U32}

def cf.min.eq(+p: U32) -> {Wa.Wasm.min.if(U32.is_le(p, 65536), p, 65536) == Wa.Wasm.min(p, 65536) : U32}:
  {==}

def cf.min.big(+p: U32) -> {65536 == Wa.Wasm.min.if(False{}, p, 65536) : U32}:
  {==}

def cf.min.le(+p: U32, +G: Nat, eG: {U32.to_nat(65536) == G : Nat}) -> N.Le(U32.to_nat(Wa.Wasm.min(p, 65536)), G):
  N.le_rw_r(U32.to_nat(Wa.Wasm.min(p, 65536)), U32.to_nat(65536), G, eG,
    (%cf.min.eq(p) : N.Le(U32.to_nat(_), U32.to_nat(65536)); N.min.case(U32.is_le(p, 65536), p, 65536, {==})))

def cf.min.le_p.if(b: Bool, +p: U32, e: {U32.is_le(p, 65536) == b : Bool}) ->
  N.Le(U32.to_nat(Wa.Wasm.min.if(b, p, 65536)), U32.to_nat(p)):
  match b:
    case True{}:
      N.le_refl(U32.to_nat(p))
    case False{}:
      %cf.min.big(p) : N.Le(U32.to_nat(_), U32.to_nat(p))
      N.weaken(U32.to_nat(65536), U32.to_nat(p), cf.nle_of(p, 65536, e))

def cf.min.le_p(+p: U32) -> N.Le(U32.to_nat(Wa.Wasm.min(p, 65536)), U32.to_nat(p)):
  %cf.min.eq(p) : N.Le(U32.to_nat(_), U32.to_nat(p))
  cf.min.le_p.if(U32.is_le(p, 65536), p, {==})

def cf.min.ge.if(b: Bool, +p: U32, +x: Nat, +G: Nat, eG: {U32.to_nat(65536) == G : Nat}, h1: N.Le(x, U32.to_nat(p)), h2: N.Le(x, G)) ->
  N.Le(x, U32.to_nat(Wa.Wasm.min.if(b, p, 65536))):
  match b:
    case True{}:
      h1
    case False{}:
      %cf.min.big(p) : N.Le(x, U32.to_nat(_))
      N.le_rw_r(x, G, U32.to_nat(65536), Equal.sym(Nat, U32.to_nat(65536), G, eG), h2)

def cf.min.ge(+p: U32, +x: Nat, +G: Nat, eG: {U32.to_nat(65536) == G : Nat}, h1: N.Le(x, U32.to_nat(p)), h2: N.Le(x, G)) ->
  N.Le(x, U32.to_nat(Wa.Wasm.min(p, 65536))):
  %cf.min.eq(p) : N.Le(x, U32.to_nat(_))
  cf.min.ge.if(U32.is_le(p, 65536), p, x, G, eG, h1, h2)

def cf.mem.eq(+p: U32) -> {N.D(16n, U32.to_nat(Wa.Wasm.min(p, 65536))) == cf.Mem.bytes(p) : Nat}:
  {==}

def cf.mem.le(+p: U32, +W: Nat, +G: Nat, eG: {U32.to_nat(65536) == G : Nat}, hG: {N.D(16n, G) == W : Nat}) ->
  N.Le(cf.Mem.bytes(p), W):
  +y = U32.to_nat(Wa.Wasm.min(p, 65536))
  N.le_rw_l(N.D(16n, y), cf.Mem.bytes(p), W, cf.mem.eq(p), N.le_rw_r(N.D(16n, y), N.D(16n, G), W, hG, cf.D_mono(16n, y, G, cf.min.le(p, G, eG))))

def cf.mem.le_p(+p: U32) -> N.Le(cf.Mem.bytes(p), N.D(16n, U32.to_nat(p))):
  +y = U32.to_nat(Wa.Wasm.min(p, 65536))
  N.le_rw_l(N.D(16n, y), cf.Mem.bytes(p), N.D(16n, U32.to_nat(p)), cf.mem.eq(p), cf.D_mono(16n, y, U32.to_nat(p), cf.min.le_p(p)))

def cf.mem.ge(+p: U32, +x: Nat, h: N.Le(x, U32.to_nat(Wa.Wasm.min(p, 65536)))) -> N.Le(N.D(16n, x), cf.Mem.bytes(p)):
  +y = U32.to_nat(Wa.Wasm.min(p, 65536))
  N.le_rw_r(N.D(16n, x), N.D(16n, y), cf.Mem.bytes(p), cf.mem.eq(p), cf.D_mono(16n, x, y, h))

def cf.w32() -> {N.D(16n, U32.to_nat(65536)) == Z.H.W(32n) : Nat}:
  %Equal.sym(Nat, U32.to_nat(65536), N.D(16n, 1n), N.val_65536()) : {N.D(16n, _) == Z.H.W(32n) : Nat}
  Equal.trans(Nat, N.D(16n, N.D(16n, 1n)), N.D(32n, 1n), Z.H.W(32n),
    N.D_add(16n, 16n, 32n, 1n, {==}), Z.d32.w(Z.H.W(32n), {==}))

def cf.succ_le_double(+g: Nat, h1: N.Le(1n, g)) -> N.Le(1n+g, Nat.double(g)):
  match g:
    case 0n:
      Empty.absurd(N.Le(1n, 0n), h1)
    case 1n+p:
      cf.le_double(p)

def cf.room.need(i: Bool, g: Bool, +p0: U32, +nd: U32, +p: U32, ei: {U32.is_le(nd, p0) == i : Bool},
  e: {Cr.Cir.room.if(i, g, p0, nd) == Some{p} : Maybe<&2, U32>}) -> N.Le(U32.to_nat(nd), U32.to_nat(p)):
  match i g:
    case True{} _:
      %cf.some_inj(p0, p, e) : N.Le(U32.to_nat(nd), U32.to_nat(_))
      Z.le.of(nd, p0, ei)
    case False{} True{}:
      %cf.some_inj(nd, p, e) : N.Le(U32.to_nat(nd), U32.to_nat(_))
      N.le_refl(U32.to_nat(nd))
    case False{} False{}:
      Empty.absurd(N.Le(U32.to_nat(nd), U32.to_nat(p)), cf.none_some(p, e))

def cf.room.le(+b: U32, +p0: U32, +lim: U32, +p: U32, e: {Cr.Cir.room(b, p0, lim) == Some{p} : Maybe<&2, U32>},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat}) ->
  N.Le(1n+U32.to_nat(b), cf.Mem.bytes(p)):
  +B = U32.to_nat(b)
  +sh = U32.shrn(b, 16n)
  +SH = U32.to_nat(sh)
  +nd = U32.inc(sh)
  +hB = Z.u32.w(b, W, hW)
  +hsh = Z.shrn.le(16n, b)
  +h65 = Z.dlt(16n, SH, G, N.le_rw_r(1n+N.D(16n, SH), W, N.D(16n, G), Equal.sym(Nat, N.D(16n, G), W, hG),
    N.le_trans(1n+N.D(16n, SH), 1n+B, W, hsh, hB)))
  +h1G = N.le_trans(1n, 1n+SH, G, N.le_zero(SH), h65)
  +h2sh = N.le_trans(2n+SH, 1n+G, W, h65,
    N.le_rw_r(1n+G, N.D(16n, G), W, hG,
      N.le_trans(1n+G, Nat.double(G), N.D(16n, G), cf.succ_le_double(G, h1G), cf.D_ge(15n, Nat.double(G)))))
  +en = cf.inc_nat(sh, W, hW, h2sh)
  +e1 = Equal.sym(Nat, U32.to_nat(nd), 1n+SH, en)
  +hp = cf.room.need(U32.is_le(nd, p0), U32.is_le(nd, lim), p0, nd, p, {==}, e)
  +hm = cf.min.ge(p, U32.to_nat(nd), G, eG, hp, N.le_rw_l(1n+SH, U32.to_nat(nd), G, e1, h65))
  +hup = {(%e1 : N.Le(1n+B, N.D(16n, _)); cf.shrn_up(16n, b)) : N.Le(1n+B, N.D(16n, U32.to_nat(nd)))}
  N.le_trans(1n+B, N.D(16n, U32.to_nat(nd)), cf.Mem.bytes(p), hup, cf.mem.ge(p, U32.to_nat(nd), hm))

def cf.fits.end.lt(z: Bool, +p: U32, +E: U32, +ez: {U32.is_zero(E) == z : Bool}, h: N.Le(U32.to_nat(E), cf.Mem.bytes(p))) ->
  {Wa.Wasm.fits.end(False{}, p, E) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(E), True{}, ez) : {Bool.or(_, U32.is_lt(U32.shrn(U32.sub(E, 1), 16n), p)) == True{} : Bool}
      {==}
    case False{}:
      +d = U32.sub(E, 1)
      +sh = U32.shrn(d, 16n)
      +h1 = Z.nz.of(E, ez)
      +hd = N.le_rw_l(U32.to_nat(E), 1n+U32.to_nat(d), N.D(16n, U32.to_nat(p)), Equal.sym(Nat, 1n+U32.to_nat(d), U32.to_nat(E), Z.dec.nat(E, h1)),
        N.le_trans(U32.to_nat(E), cf.Mem.bytes(p), N.D(16n, U32.to_nat(p)), h, cf.mem.le_p(p)))
      +c3 = Z.lt.to(sh, p, Z.dlt(16n, U32.to_nat(sh), U32.to_nat(p),
        N.le_trans(1n+N.D(16n, U32.to_nat(sh)), 1n+U32.to_nat(d), N.D(16n, U32.to_nat(p)), Z.shrn.le(16n, d), hd)))
      %Equal.sym(Bool, U32.is_zero(E), False{}, ez) : {Bool.or(_, U32.is_lt(sh, p)) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(sh, p), True{}, c3) : {Bool.or(False{}, _) == True{} : Bool}
      {==}

def cf.wasm.fits.lt(+p: U32, +a: U32, +l: U32, +h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(l)), cf.Mem.bytes(p)),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, hS: N.Le(1n+Nat.add(U32.to_nat(a), U32.to_nat(l)), W)) ->
  {Wa.Wasm.fits(p, a, l) == True{} : Bool}:
  +E = U32.add(a, l)
  +S0 = Nat.add(U32.to_nat(a), U32.to_nat(l))
  +eE = Z.u32.add_ex(a, l, W, hW, hS)
  +c1 = Z.nlt.of(E, a, N.le_rw_r(U32.to_nat(a), S0, U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), S0, eE), N.le_add_r(U32.to_nat(a), U32.to_nat(l))))
  %Equal.sym(Bool, U32.is_lt(E, a), False{}, c1) : {Wa.Wasm.fits.end(_, p, E) == True{} : Bool}
  cf.fits.end.lt(U32.is_zero(E), p, E, {==}, N.le_rw_l(S0, U32.to_nat(E), cf.Mem.bytes(p), Equal.sym(Nat, U32.to_nat(E), S0, eE), h))

def cf.top.pos(+A0: Nat, +L0: Nat, +W: Nat, eS: {Nat.add(A0, L0) == W : Nat}, hL: N.Le(1n+L0, W)) -> N.Le(1n, A0):
  match A0:
    case 0n:
      Empty.absurd(N.Le(1n, 0n), N.not_succ_le(L0, N.le_rw_r(1n+L0, W, L0, Equal.sym(Nat, L0, W, eS), hL)))
    case 1n+q:
      N.le_zero(q)

def cf.full.if(b: Bool, +p: U32, e: {U32.is_le(65536, p) == b : Bool}, +W: Nat, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat},
  +hG: {N.D(16n, G) == W : Nat}, h: N.Le(W, cf.Mem.bytes(p))) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      +PG0 = U32.to_nat(p)
      +hp = N.le_trans(1n+N.D(16n, PG0), N.D(16n, 1n+PG0), N.D(16n, G), Z.D.succ(16n, PG0),
        cf.D_mono(16n, 1n+PG0, G, N.le_rw_r(1n+PG0, U32.to_nat(65536), G, eG, cf.nle_of(65536, p, e))))
      +hw = N.le_trans(1n+W, 1n+N.D(16n, PG0), N.D(16n, G), N.le_trans(W, cf.Mem.bytes(p), N.D(16n, PG0), h, cf.mem.le_p(p)), hp)
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(W, N.le_rw_r(1n+W, N.D(16n, G), W, hG, hw)))

def cf.wasm.fits.top(+p: U32, +a: U32, +l: U32, +h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(l)), cf.Mem.bytes(p)),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eS: {Nat.add(U32.to_nat(a), U32.to_nat(l)) == W : Nat}) -> {Wa.Wasm.fits(p, a, l) == True{} : Bool}:
  +E = U32.add(a, l)
  +e0 = Z.u32.add_top(a, l, W, hW, eS)
  +ha = cf.top.pos(U32.to_nat(a), U32.to_nat(l), W, eS, Z.u32.w(l, W, hW))
  +c1 = Z.lt.to(E, a, N.le_rw_l(1n, 1n+U32.to_nat(E), U32.to_nat(a),
    Equal.cong(Nat, Nat, z => 1n+z, 0n, U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), 0n, e0)), ha))
  %Equal.sym(Bool, U32.is_lt(E, a), True{}, c1) : {Wa.Wasm.fits.end(_, p, E) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(E), True{}, Z.z.to(E, e0)) : {Bool.and(_, U32.is_le(65536, p)) == True{} : Bool}
  cf.full.if(U32.is_le(65536, p), p, {==}, W, G, eG, hG, N.le_rw_l(Nat.add(U32.to_nat(a), U32.to_nat(l)), W, cf.Mem.bytes(p), eS, h))

def cf.wasm.fits.cases(+p: U32, +a: U32, +l: U32, +h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(l)), cf.Mem.bytes(p)),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  s: Either<&2, &2, N.Le(1n+Nat.add(U32.to_nat(a), U32.to_nat(l)), W), {Nat.add(U32.to_nat(a), U32.to_nat(l)) == W : Nat}>) ->
  {Wa.Wasm.fits(p, a, l) == True{} : Bool}:
  match s:
    case Inl{hS}:
      cf.wasm.fits.lt(p, a, l, h, W, hW, hS)
    case Inr{eS}:
      cf.wasm.fits.top(p, a, l, h, W, hW, G, eG, hG, eS)

def cf.wasm.fits.of(+p: U32, +a: U32, +l: U32, +h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(l)), cf.Mem.bytes(p)),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat}) ->
  {Wa.Wasm.fits(p, a, l) == True{} : Bool}:
  +S0 = Nat.add(U32.to_nat(a), U32.to_nat(l))
  cf.wasm.fits.cases(p, a, l, h, W, hW, G, eG, hG, Z.le.split(S0, W, N.le_trans(S0, cf.Mem.bytes(p), W, h, cf.mem.le(p, W, G, eG, hG))))

def cf.add_le_0(b: Nat, +W: Nat, h: N.Le(Nat.add(W, b), W)) -> {b == 0n : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+(+q):
      +h1 = N.le_rw_l(Nat.add(W, 1n+q), 1n+Nat.add(W, q), W, N.add_succ_r(W, q), h)
      Empty.absurd({1n+q == 0n : Nat}, N.not_succ_le(W, N.le_trans(1n+W, 1n+Nat.add(W, q), W, N.le_add_r(W, q), h1)))

def cf.fits.wasm.cases(+nx: U32, +pg: U32, +on: U32, +h: cf.Fits.of(nx, pg, on),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P28: Nat, +eP28: {U32.to_nat(268435456) == P28 : Nat}, +hP28: {N.D(4n, P28) == W : Nat},
  sp: Either<&2, &2, N.Le(1n+N.D(4n, U32.to_nat(nx)), W), {N.D(4n, U32.to_nat(nx)) == W : Nat}>) ->
  {Wa.Wasm.fits(pg, Cr.Cir.at(nx), on) == True{} : Bool}:
  match sp:
    case Inl{hlt}:
      +T = N.D(4n, U32.to_nat(nx))
      +A0 = U32.to_nat(Cr.Cir.at(nx))
      +ea = cf.at.nat(nx, W, hW, hlt)
      cf.wasm.fits.of(pg, Cr.Cir.at(nx), on, N.le_rw_l(Nat.add(T, U32.to_nat(on)), Nat.add(A0, U32.to_nat(on)), cf.Mem.bytes(pg),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(on)), T, A0, Equal.sym(Nat, A0, T, ea)), h), W, hW, G, eG, hG)
    case Inr{+heq}:
      +hW0 = N.le_trans(Nat.add(N.D(4n, U32.to_nat(nx)), U32.to_nat(on)), cf.Mem.bytes(pg), W, h, cf.mem.le(pg, W, G, eG, hG))
      +hWon = N.le_rw_l(Nat.add(N.D(4n, U32.to_nat(nx)), U32.to_nat(on)), Nat.add(W, U32.to_nat(on)), W,
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(on)), N.D(4n, U32.to_nat(nx)), W, heq), hW0)
      +eon0 = cf.add_le_0(U32.to_nat(on), W, hWon)
      +eon = cf.u32_nat_eq(on, 0, eon0)
      +enx_n = Equal.trans(Nat, U32.to_nat(nx), P28, U32.to_nat(268435456),
        cf.D_inj(4n, U32.to_nat(nx), P28, Equal.trans(Nat, N.D(4n, U32.to_nat(nx)), W, N.D(4n, P28),
          heq, Equal.sym(Nat, N.D(4n, P28), W, hP28))),
        Equal.sym(Nat, U32.to_nat(268435456), P28, eP28))
      +enx = cf.u32_nat_eq(nx, 268435456, enx_n)
      %Equal.sym(U32, nx, 268435456, enx) : {Wa.Wasm.fits(pg, Cr.Cir.at(_), on) == True{} : Bool}
      %Equal.sym(U32, on, 0, eon) : {Wa.Wasm.fits(pg, Cr.Cir.at(268435456), _) == True{} : Bool}
      {==}

def cf.fits.wasm.go(+nx: U32, +pg: U32, +on: U32, +h: cf.Fits.of(nx, pg, on),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P28: Nat, +eP28: {U32.to_nat(268435456) == P28 : Nat}, +hP28: {N.D(4n, P28) == W : Nat}) ->
  {Wa.Wasm.fits(pg, Cr.Cir.at(nx), on) == True{} : Bool}:
  +T = N.D(4n, U32.to_nat(nx))
  +hT = N.le_trans(T, cf.Mem.bytes(pg), W,
    N.le_trans(T, Nat.add(T, U32.to_nat(on)), cf.Mem.bytes(pg), N.le_add_r(T, U32.to_nat(on)), h),
    cf.mem.le(pg, W, G, eG, hG))
  cf.fits.wasm.cases(nx, pg, on, h, W, hW, G, eG, hG, P28, eP28, hP28, Z.le.split(T, W, hT))

def cf.fits.wasm(+nx: U32, +pg: U32, +on: U32, +h: cf.Fits.of(nx, pg, on)) ->
  {Wa.Wasm.fits(pg, Cr.Cir.at(nx), on) == True{} : Bool}:
  cf.fits.wasm.go(nx, pg, on, h, Z.H.W(32n), {==}, U32.to_nat(65536), {==}, cf.w32(), N.D(28n, 1n), cf.val_268435456(), cf.p28_w())

def cf.zero.nat(+a: U32, e: {U32.is_zero(a) == True{} : Bool}) -> {U32.to_nat(a) == 0n : Nat}:
  N.rel_eq(U32.cmp(a, 0), U32.to_nat(a), U32.to_nat(0), N.U32.rel(a, 0), N.toT(U32.is_zero(a), e))

def cf.alloc.room(+nx: U32, +pg: U32, +lm: U32, +on: U32, +p: U32,
  ez: {U32.is_zero(on) == True{} : Bool}, el: {U32.is_lt(nx, 268435456) == True{} : Bool},
  e: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lm) == Some{p} : Maybe<&2, U32>},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P28: Nat, +eP28: {U32.to_nat(268435456) == P28 : Nat}, +hP28: {N.D(4n, P28) == W : Nat}) ->
  cf.Fits.of(U32.inc(nx), p, on):
  +X = U32.to_nat(nx)
  +T = N.D(4n, X)
  +b = U32.add(Cr.Cir.at(nx), 15)
  +hnx = N.le_rw_r(1n+X, U32.to_nat(268435456), P28, eP28, Z.lt.of(nx, 268435456, el))
  +h16W = N.le_rw_r(N.D(4n, 1n+X), N.D(4n, P28), W, hP28, cf.D_mono(4n, 1n+X, P28, hnx))
  +hatW = N.le_trans(1n+T, 16n+T, W, N.le_add_l(15n, 1n+T), h16W)
  +ea = cf.at.nat(nx, W, hW, hatW)
  +eb_sum = Equal.trans(Nat, Nat.add(U32.to_nat(Cr.Cir.at(nx)), U32.to_nat(15)), Nat.add(T, 15n), 15n+T,
    Equal.cong(Nat, Nat, z => Nat.add(z, 15n), U32.to_nat(Cr.Cir.at(nx)), T, ea), Z.add.comm(T, 15n))
  +hbW = N.le_rw_l(16n+T, 1n+Nat.add(U32.to_nat(Cr.Cir.at(nx)), U32.to_nat(15)), W,
    Equal.cong(Nat, Nat, z => 1n+z, 15n+T, Nat.add(U32.to_nat(Cr.Cir.at(nx)), U32.to_nat(15)),
      Equal.sym(Nat, Nat.add(U32.to_nat(Cr.Cir.at(nx)), U32.to_nat(15)), 15n+T, eb_sum)), h16W)
  +eb = Equal.trans(Nat, U32.to_nat(b), Nat.add(U32.to_nat(Cr.Cir.at(nx)), U32.to_nat(15)), 15n+T,
    Z.u32.add_ex(Cr.Cir.at(nx), 15, W, hW, hbW), eb_sum)
  +h16 = N.le_rw_l(1n+U32.to_nat(b), 16n+T, cf.Mem.bytes(p),
    Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(b), 15n+T, eb), cf.room.le(b, pg, lm, p, e, W, hW, G, eG, hG))
  +hincW = N.le_trans(2n+X, 16n+T, W, N.le_trans(2n+X, 16n+X, 16n+T, N.le_add_l(14n, 2n+X), cf.D_ge(4n, X)), h16W)
  +einc = cf.inc_nat(nx, W, hW, hincW)
  +e1 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+X, einc) : {Nat.add(N.D(4n, _), U32.to_nat(on)) == 16n+T : Nat};
      %Equal.sym(Nat, U32.to_nat(on), 0n, cf.zero.nat(on, ez)) : {Nat.add(N.D(4n, 1n+X), _) == 16n+T : Nat};
      N.add_zero(16n+T)) : {Nat.add(N.D(4n, U32.to_nat(U32.inc(nx))), U32.to_nat(on)) == 16n+T : Nat}}
  N.le_rw_l(16n+T, Nat.add(N.D(4n, U32.to_nat(U32.inc(nx))), U32.to_nat(on)), cf.Mem.bytes(p),
    Equal.sym(Nat, Nat.add(N.D(4n, U32.to_nat(U32.inc(nx))), U32.to_nat(on)), 16n+T, e1), h16)

def cf.emit.room(+nx: U32, +on: U32, +pg: U32, +lm: U32, +p: U32,
  +ok: {Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)) == True{} : Bool},
  e: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), on), pg, lm) == Some{p} : Maybe<&2, U32>},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P28: Nat, +eP28: {U32.to_nat(268435456) == P28 : Nat}, +hP28: {N.D(4n, P28) == W : Nat}) ->
  cf.Fits.of(nx, p, U32.inc(on)):
  +X = U32.to_nat(nx)
  +ON = U32.to_nat(on)
  +T = N.D(4n, X)
  +a = Cr.Cir.at(nx)
  +b = U32.add(a, on)
  +hnx = N.le_rw_r(1n+X, U32.to_nat(268435456), P28, eP28,
    Z.lt.of(nx, 268435456, K.bool.and_l(U32.is_lt(nx, 268435456), U32.is_ge(b, on), ok)))
  +h16W = N.le_rw_r(N.D(4n, 1n+X), N.D(4n, P28), W, hP28, cf.D_mono(4n, 1n+X, P28, hnx))
  +ea = cf.at.nat(nx, W, hW, N.le_trans(1n+T, 16n+T, W, N.le_add_l(15n, 1n+T), h16W))
  +eb = Z.ge.add_ex(a, on, W, hW, K.bool.and_r(U32.is_lt(nx, 268435456), U32.is_ge(b, on), ok))
  +e3 = Equal.trans(Nat, Nat.add(T, ON), Nat.add(U32.to_nat(a), ON), U32.to_nat(b),
    Equal.cong(Nat, Nat, z => Nat.add(z, ON), T, U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), T, ea)),
    Equal.sym(Nat, U32.to_nat(b), Nat.add(U32.to_nat(a), ON), eb))
  +e2 = Equal.trans(Nat, Nat.add(T, 1n+ON), 1n+Nat.add(T, ON), 1n+U32.to_nat(b), N.add_succ_r(T, ON),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(T, ON), U32.to_nat(b), e3))
  +hs = N.add_mono(T, T, U32.to_nat(U32.inc(on)), 1n+ON, N.le_refl(T), N.U32.inc_le(on))
  N.le_trans(Nat.add(T, U32.to_nat(U32.inc(on))), 1n+U32.to_nat(b), cf.Mem.bytes(p),
    N.le_rw_r(Nat.add(T, U32.to_nat(U32.inc(on))), Nat.add(T, 1n+ON), 1n+U32.to_nat(b), e2, hs),
    cf.room.le(b, pg, lm, p, e, W, hW, G, eG, hG))

# Fits preservation over all of Cir.exec.go
# -----------------------------------------

def cf.st_on(st: Cr.Cir.State) -> U32:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, on}:
      on

def cf.st_nx(st: Cr.Cir.State) -> U32:
  match st:
    case Cr.Cir.State{_, _, _, nx, _, _, _, _, _, _, _}:
      nx

def cf.fits.set.of(rs: Maybe<&2, List<&2, U32>>, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.set.of(rs, st)):
  match rs st:
    case Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h
    case None{} _:
      Unit{}

def cf.fits.set(r: Nat, v: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.set(r, v, st)):
  match v st:
    case Some{x} Cr.Cir.State{rg, _, _, _, _, _, _, _, _, _, _}:
      cf.fits.set.of(Cr.Cir.regs.set(rg, r, x), st, h)
    case None{} _:
      Unit{}

def cf.fits.store.if(ok: Bool, k: Nat, +i: U32, v: U32, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.store.if(ok, k, i, v, st)):
  match ok st:
    case True{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h
    case False{} _:
      Unit{}

def cf.fits.store(k: Nat, c: Maybe<&2, U32>, v: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.Fits(st)) ->
  cf.FitsOut(Cr.Cir.exec.store(k, c, v, st)):
  match c v st:
    case Some{+i} Some{x} Cr.Cir.State{_, _, _, +nx, +fi, +im, _, _, _, _, _}:
      cf.fits.store.if(Cr.Cir.is_cell(i, im, fi, nx), k, i, x, st, h)
    case Some{_} None{} _:
      Unit{}
    case None{} _ _:
      Unit{}

def cf.fits.release.if(ok: Bool, +i: U32, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.release.if(ok, i, st)):
  match ok st:
    case True{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h
    case False{} _:
      Unit{}

def cf.fits.release(c: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.release(c, st)):
  match c st:
    case Some{+i} Cr.Cir.State{_, _, _, +nx, +fi, +im, _, _, _, _, _}:
      cf.fits.release.if(Bool.not(U32.is_zero(i)) && Cr.Cir.is_cell(i, im, fi, nx), i, st, h)
    case None{} _:
      Unit{}

def cf.fits.took(r: Nat, +i: U32, init: Maybe<&2, Cr.Cir.Cell>, +st: Cr.Cir.State, fr: U32, +nx: U32, +pg: U32,
  h: cf.Fits.of(nx, pg, cf.st_on(st))) -> cf.FitsOut(Cr.Cir.exec.took(r, i, init, st, fr, nx, pg)):
  match init st:
    case Some{val} Cr.Cir.State{rg, cl, _, _, fi, im, _, lm, inp, ou, on}:
      cf.fits.set(r, Some{i}, Cr.Cir.State{rg, Cr.Cir.Cells.set(cl, i, val), fr, nx, fi, im, pg, lm, inp, ou, on}, h)
    case None{} Cr.Cir.State{rg, cl, _, _, fi, im, _, lm, inp, ou, on}:
      cf.fits.set(r, Some{i}, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, h)

def cf.fits.bump.of(pm: Maybe<&2, U32>, r: Nat, init: Cr.Cir.Cell, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  ez: {U32.is_zero(on) == True{} : Bool}, el: {U32.is_lt(nx, 268435456) == True{} : Bool},
  e: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lm) == pm : Maybe<&2, U32>}) ->
  cf.FitsOut(Cr.Cir.exec.bump.of(r, init, nx, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, pm)):
  match pm:
    case Some{+p}:
      cf.fits.took(r, nx, Some{init}, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, 0, U32.inc(nx), p,
        cf.alloc.room(nx, pg, lm, on, p, ez, el, e, Z.H.W(32n), {==}, U32.to_nat(65536), {==}, cf.w32(), N.D(28n, 1n), cf.val_268435456(), cf.p28_w()))
    case None{}:
      Unit{}

def cf.fits.bump.if(c: Bool, r: Nat, init: Cr.Cir.Cell, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  ez: {U32.is_zero(on) == True{} : Bool}, el: {U32.is_lt(nx, 268435456) == c : Bool}) ->
  cf.FitsOut(Cr.Cir.exec.bump.if(c, r, init, nx, pg, lm, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on})):
  match c:
    case True{}:
      cf.fits.bump.of(Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lm), r, init, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, ez, el, {==})
    case False{}:
      Unit{}

def cf.fits.bump(ok: Bool, r: Nat, init: Cr.Cir.Cell, +st: Cr.Cir.State,
  eok: {Bool.and(U32.is_zero(cf.st_on(st)), Bool.not(U32.is_zero(cf.st_nx(st)))) == ok : Bool}) ->
  cf.FitsOut(Cr.Cir.exec.bump(ok, r, init, st)):
  match ok st:
    case True{} Cr.Cir.State{rg, cl, fr, +nx, fi, im, +pg, lm, inp, ou, +on}:
      cf.fits.bump.if(U32.is_lt(nx, 268435456), r, init, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on,
        K.bool.and_l(U32.is_zero(on), Bool.not(U32.is_zero(nx)), eok), {==})
    case False{} _:
      Unit{}

def cf.fits.pop.if(ok: Bool, r: Nat, init: Maybe<&2, Cr.Cir.Cell>, +fr: U32, +st: Cr.Cir.State, h: cf.Fits(st)) ->
  cf.FitsOut(Cr.Cir.exec.pop.if(ok, r, init, fr, st)):
  match ok st:
    case True{} Cr.Cir.State{rg, cl, fr0, nx, fi, im, pg, lm, inp, ou, on}:
      cf.fits.took(r, fr, init, st, Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr)), nx, pg, h)
    case False{} _:
      Unit{}

def cf.fits.take(is_empty: Bool, r: Nat, bump_init: Cr.Cir.Cell, reuse_init: Maybe<&2, Cr.Cir.Cell>, +st: Cr.Cir.State, h: cf.Fits(st)) ->
  cf.FitsOut(Cr.Cir.exec.take(is_empty, r, bump_init, reuse_init, st)):
  match is_empty st:
    case True{} Cr.Cir.State{_, _, _, +nx, _, _, _, _, _, _, +on}:
      cf.fits.bump(Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(nx))), r, bump_init, st, {==})
    case False{} Cr.Cir.State{_, _, +fr, +nx, +fi, +im, _, _, _, _, _}:
      cf.fits.pop.if(Cr.Cir.is_cell(fr, im, fi, nx), r, reuse_init, fr, st, h)

def cf.fits.alloc(r: Nat, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.alloc(r, st)):
  match st:
    case Cr.Cir.State{_, _, fr, _, _, _, _, _, _, _, _}:
      cf.fits.take(U32.is_zero(fr), r, Cr.Cir.Cell.zero(), None{}, st, h)

def cf.fits.make(r: Nat, f0: Maybe<&2, U32>, f1: Maybe<&2, U32>, f2: Maybe<&2, U32>, f3: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.Fits(st)) ->
  cf.FitsOut(Cr.Cir.exec.make(r, f0, f1, f2, f3, st)):
  match f0 f1 f2 f3 st:
    case Some{v0} Some{v1} Some{v2} Some{v3} Cr.Cir.State{_, _, fr, _, _, _, _, _, _, _, _}:
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
      cf.fits.take(U32.is_zero(fr), r, cell, Some{cell}, st, h)
    case Some{_} Some{_} Some{_} None{} _:
      Unit{}
    case Some{_} Some{_} None{} _ _:
      Unit{}
    case Some{_} None{} _ _ _:
      Unit{}
    case None{} _ _ _ _:
      Unit{}

def cf.fits.emit.of(pm: Maybe<&2, U32>, x: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32,
  +pg: U32, +lm: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  ok: {Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)) == True{} : Bool},
  e: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), on), pg, lm) == pm : Maybe<&2, U32>}) ->
  cf.FitsOut(Cr.Cir.exec.emit.of(pm, x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on})):
  match pm:
    case Some{+p}:
      cf.emit.room(nx, on, pg, lm, p, ok, e, Z.H.W(32n), {==}, U32.to_nat(65536), {==}, cf.w32(), N.D(28n, 1n), cf.val_268435456(), cf.p28_w())
    case None{}:
      Unit{}

def cf.fits.emit.if(c: Bool, x: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32,
  +pg: U32, +lm: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  ok: {Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)) == c : Bool}) ->
  cf.FitsOut(Cr.Cir.exec.emit.if(c, U32.add(Cr.Cir.at(nx), on), x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on})):
  match c:
    case True{}:
      cf.fits.emit.of(Cr.Cir.room(U32.add(Cr.Cir.at(nx), on), pg, lm), x, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, ok, {==})
    case False{}:
      Unit{}

def cf.fits.emit(v: Maybe<&2, U32>, +st: Cr.Cir.State) -> cf.FitsOut(Cr.Cir.exec.emit(v, st)):
  match v st:
    case Some{x} Cr.Cir.State{rg, cl, fr, +nx, fi, im, pg, lm, inp, ou, +on}:
      cf.fits.emit.if(Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)), x, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, {==})
    case None{} _:
      Unit{}

def cf.fits.emit.in(in_func: Bool, v: Cr.Cir.Expr, +st: Cr.Cir.State) -> cf.FitsOut(Cr.Cir.exec.emit.in(in_func, v, st)):
  match in_func:
    case True{}:
      Unit{}
    case False{}:
      cf.fits.emit(Cr.Cir.eval.in(False{}, v, st), st)

def cf.fits.halt.in(in_func: Bool, s: U32, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.halt.in(in_func, s, st)):
  match in_func:
    case True{}:
      Unit{}
    case False{}:
      h

def cf.fits.then(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, ho: cf.FitsOut(o), hk: @t: Cr.Cir.State -> cf.Fits(t) -> cf.FitsOut(k(t))) ->
  cf.FitsOut(Cr.Cir.exec.then(o, k)):
  match o:
    case Cr.Cir.Out.next{st}:
      hk(st, ho)
    case Cr.Cir.Out.br{_, _}:
      ho
    case Cr.Cir.Out.halt{_, _}:
      ho
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.fits.exit_block(o: Cr.Cir.Out, ho: cf.FitsOut(o)) -> cf.FitsOut(Cr.Cir.exec.exit_block(o)):
  match o:
    case Cr.Cir.Out.next{_}:
      ho
    case Cr.Cir.Out.br{0n, _}:
      ho
    case Cr.Cir.Out.br{1n+_, _}:
      ho
    case Cr.Cir.Out.halt{_, _}:
      ho
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.fits.no_br(o: Cr.Cir.Out, ho: cf.FitsOut(o)) -> cf.FitsOut(Cr.Cir.exec.no_br(o)):
  match o:
    case Cr.Cir.Out.next{_}:
      ho
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      ho
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.fits.if.of(z: Bool, -yes: Unit -> Cr.Cir.Out, -no: Unit -> Cr.Cir.Out, hy: cf.FitsOut(yes(Unit{})), hn: cf.FitsOut(no(Unit{}))) ->
  cf.FitsOut(Cr.Cir.exec.if.of(z, yes, no)):
  match z:
    case False{}:
      hy
    case True{}:
      hn

def cf.fits.if(c: Maybe<&2, U32>, -yes: Unit -> Cr.Cir.Out, -no: Unit -> Cr.Cir.Out, hy: cf.FitsOut(yes(Unit{})), hn: cf.FitsOut(no(Unit{}))) ->
  cf.FitsOut(Cr.Cir.exec.if(c, yes, no)):
  match c:
    case Some{x}:
      cf.fits.if.of(U32.is_zero(x), yes, no, hy, hn)
    case None{}:
      Unit{}

def cf.fits.br_depth(d: Nat, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.br_depth(d, st)):
  match d:
    case 0n:
      h
    case 1n+_:
      h

def cf.fits.br_table(v: Maybe<&2, U32>, n: Nat, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.br_table(v, n, st)):
  match v:
    case Some{x}:
      cf.fits.br_depth(Cr.Cir.br_table.target(n, x, 0n), st, h)
    case None{}:
      Unit{}

def cf.fits.arm.after(r: Cr.Cir.Out, rem: Nat, hr: cf.FitsOut(r)) -> cf.FitsOut(Cr.Cir.exec.arm.after(r, rem)):
  match r:
    case Cr.Cir.Out.next{st}:
      cf.fits.br_depth(rem, st, hr)
    case Cr.Cir.Out.br{0n, _}:
      hr
    case Cr.Cir.Out.br{1n+_, _}:
      hr
    case Cr.Cir.Out.halt{_, _}:
      hr
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.fits.arm(r: Cr.Cir.Out, rem: Nat, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +body: Cr.Cir.Stmt,
  hr: cf.FitsOut(r), hb: @t: Cr.Cir.State -> cf.Fits(t) -> cf.FitsOut(Cr.Cir.exec.go(f, funcs, in_func, body, t))) ->
  cf.FitsOut(Cr.Cir.exec.arm(r, rem, t => Cr.Cir.exec.go(f, funcs, in_func, body, t))):
  match r:
    case Cr.Cir.Out.next{+st}:
      cf.fits.arm.after(Cr.Cir.exec.go(f, funcs, in_func, body, st), rem, hb(st, hr))
    case Cr.Cir.Out.br{0n, _}:
      hr
    case Cr.Cir.Out.br{1n+_, _}:
      hr
    case Cr.Cir.Out.halt{_, _}:
      hr
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.fits.switch_end(r: Cr.Cir.Out, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +other: Cr.Cir.Stmt,
  hr: cf.FitsOut(r), ho: @t: Cr.Cir.State -> cf.Fits(t) -> cf.FitsOut(Cr.Cir.exec.go(f, funcs, in_func, other, t))) ->
  cf.FitsOut(Cr.Cir.exec.switch_end(r, t => Cr.Cir.exec.go(f, funcs, in_func, other, t))):
  match r:
    case Cr.Cir.Out.next{+st}:
      cf.fits.exit_block(Cr.Cir.exec.go(f, funcs, in_func, other, st), ho(st, hr))
    case Cr.Cir.Out.br{0n, _}:
      hr
    case Cr.Cir.Out.br{1n+_, _}:
      hr
    case Cr.Cir.Out.halt{_, _}:
      hr
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.fits.call.oom_check(is_oom: Bool, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.call.oom_check(is_oom, st)):
  match is_oom:
    case True{}:
      Unit{}
    case False{}:
      h

def cf.fits.call.store(rs: Maybe<&2, List<&2, U32>>, oom_zero: Bool, rvals: List<&2, U32>, +st2: Cr.Cir.State, h: cf.Fits(st2)) ->
  cf.FitsOut(Cr.Cir.exec.call.store(rs, oom_zero, rvals, st2)):
  match rs st2:
    case Some{regs2} Cr.Cir.State{_, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2}:
      cf.fits.call.oom_check(Cr.Cir.call.is_oom_vals(oom_zero, rvals),
        Cr.Cir.State{regs2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2}, h)
    case None{} _:
      Unit{}

def cf.fits.call.ret(rvals: Maybe<&2, List<&2, U32>>, caller_regs: List<&2, U32>, dsts: List<&2, Nat>, oom_zero: Bool,
  +st2: Cr.Cir.State, h: cf.Fits(st2)) -> cf.FitsOut(Cr.Cir.exec.call.ret(rvals, caller_regs, dsts, oom_zero, st2)):
  match rvals:
    case Some{+vs}:
      cf.fits.call.store(Cr.Cir.regs.set_many(caller_regs, dsts, vs), oom_zero, vs, st2, h)
    case None{}:
      Unit{}

def cf.fits.call.oom_ok(ok: Bool) -> cf.FitsOut(Cr.Cir.exec.call.oom_ok(ok)):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def cf.fits.call.done(r: Cr.Cir.Out, ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>, +caller_regs: List<&2, U32>,
  +dsts: List<&2, Nat>, oom_zero: Bool, hr: cf.FitsOut(r)) -> cf.FitsOut(Cr.Cir.exec.call.done(r, ret, oom, caller_regs, dsts, oom_zero)):
  match r:
    case Cr.Cir.Out.next{+st2}:
      cf.fits.call.ret(Cr.Cir.eval.many(True{}, ret, st2), caller_regs, dsts, oom_zero, st2, hr)
    case Cr.Cir.Out.out_of_memory{}:
      cf.fits.call.oom_ok(
        oom_zero && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
        Cr.Cir.call.is_oom_vals(True{}, oom) && Cr.Cir.regs.all_in(List.length(&2, U32, caller_regs), dsts))
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}

def cf.fits.call.run(ok: Bool, +p: Nat, +regs: Nat, +body: Cr.Cir.Stmt, ret: List<&2, Cr.Cir.Expr>, oom: List<&2, U32>,
  vals: List<&2, U32>, dsts: List<&2, Nat>, oom_zero: Bool, +st: Cr.Cir.State,
  +g: Nat, +funcs: List<&2, Cr.Cir.Func>, h: cf.Fits(st),
  hrun: @b: Cr.Cir.Stmt -> @cst: Cr.Cir.State -> cf.Fits(cst) -> cf.FitsOut(Cr.Cir.exec.go(g, funcs, True{}, b, cst))) ->
  cf.FitsOut(Cr.Cir.exec.call.run(ok, p, regs, body, ret, oom, vals, dsts, oom_zero, st, b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst))):
  match ok st:
    case True{} Cr.Cir.State{caller_regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      +callee_regs = List.append(&2, U32, vals, List.replicate(U32, Nat.sub(regs, p), 0))
      +callee_st : Cr.Cir.State = Cr.Cir.State{callee_regs, cells, free, next, first, image, pages, limit, input, out, outn}
      cf.fits.call.done(Cr.Cir.exec.go(g, funcs, True{}, body, callee_st), ret, oom, caller_regs, dsts, oom_zero, hrun(body, callee_st, h))
    case False{} _:
      Unit{}

def cf.fits.call.of(mf: Maybe<&2, Cr.Cir.Func>, mvals: Maybe<&2, List<&2, U32>>, +dsts: List<&2, Nat>, oom_zero: Bool,
  +st: Cr.Cir.State, +g: Nat, +funcs: List<&2, Cr.Cir.Func>, h: cf.Fits(st),
  hrun: @b: Cr.Cir.Stmt -> @cst: Cr.Cir.State -> cf.Fits(cst) -> cf.FitsOut(Cr.Cir.exec.go(g, funcs, True{}, b, cst))) ->
  cf.FitsOut(Cr.Cir.exec.call.of(mf, mvals, dsts, oom_zero, st, b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst))):
  match mf mvals:
    case Some{Cr.Cir.Func{+p, +regs, body, +ret, oom}} Some{+vals}:
      +ok = Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, regs) &&
            Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts))
      cf.fits.call.run(ok, p, regs, body, ret, oom, vals, dsts, oom_zero, st, g, funcs, h, hrun)
    case Some{_} None{}:
      Unit{}
    case None{} _:
      Unit{}

def cf.fits.exec(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, s: Cr.Cir.Stmt, +st: Cr.Cir.State, +h: cf.Fits(st)) ->
  cf.FitsOut(Cr.Cir.exec.go(f, funcs, in_func, s, st)):
  match f s:
    case _ Cr.Cir.Stmt.nop{}:
      h
    case _ Cr.Cir.Stmt.set{r, e}:
      cf.fits.set(r, Cr.Cir.eval.in(in_func, e, st), st, h)
    case _ Cr.Cir.Stmt.store{k, c, v}:
      cf.fits.store(k, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st, h)
    case _ Cr.Cir.Stmt.alloc{r}:
      cf.fits.alloc(r, st, h)
    case _ Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      cf.fits.make(r, Cr.Cir.eval.in(in_func, f0, st), Cr.Cir.eval.in(in_func, f1, st),
        Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st, h)
    case _ Cr.Cir.Stmt.release{c}:
      cf.fits.release(Cr.Cir.eval.in(in_func, c, st), st, h)
    case _ Cr.Cir.Stmt.emit{v}:
      cf.fits.emit.in(in_func, v, st)
    case _ Cr.Cir.Stmt.seq{+a, +b}:
      cf.fits.then(Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, b, t),
        cf.fits.exec(f, funcs, in_func, a, st, h), t => ht => cf.fits.exec(f, funcs, in_func, b, t, ht))
    case _ Cr.Cir.Stmt.if{+c, +t, +e}:
      cf.fits.no_br(
        Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st), u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st)),
        cf.fits.if(Cr.Cir.eval.in(in_func, c, st), u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st),
          cf.fits.exec(f, funcs, in_func, t, st, h), cf.fits.exec(f, funcs, in_func, e, st, h)))
    case _ Cr.Cir.Stmt.br_table{e, n}:
      cf.fits.br_table(Cr.Cir.eval.in(in_func, e, st), n, st, h)
    case _ Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      cf.fits.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, f, funcs, in_func, body,
        cf.fits.exec(f, funcs, in_func, inner, st, h), t => ht => cf.fits.exec(f, funcs, in_func, body, t, ht))
    case _ Cr.Cir.Stmt.switch_end{+inner, +other}:
      cf.fits.switch_end(Cr.Cir.exec.go(f, funcs, in_func, inner, st), f, funcs, in_func, other,
        cf.fits.exec(f, funcs, in_func, inner, st, h), t => ht => cf.fits.exec(f, funcs, in_func, other, t, ht))
    case 0n Cr.Cir.Stmt.while{_, _}:
      Unit{}
    case 1n+(+g) Cr.Cir.Stmt.while{+c, +body}:
      cf.fits.if(Cr.Cir.eval.in(in_func, c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st)),
          t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st},
        cf.fits.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st)),
          t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t),
          cf.fits.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st), cf.fits.exec(g, funcs, in_func, body, st, h)),
          t => ht => cf.fits.exec(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t, ht)),
        h)
    case 0n Cr.Cir.Stmt.call{_, _, _, _}:
      Unit{}
    case 1n+(+g) Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}:
      cf.fits.call.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), Cr.Cir.eval.many(in_func, args, st),
        dsts, oom_zero, st, g, funcs, h,
        b => cst => hc => cf.fits.exec(g, funcs, True{}, b, cst, hc))
    case _ Cr.Cir.Stmt.halt{s0}:
      cf.fits.halt.in(in_func, s0, st, h)

# M.input establishes Fits (keeps free == 0, ends with M.make)
# ------------------------------------------------------------

def cf.Keeps(s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.nop{}:
      True{}
    case Cr.Cir.Stmt.set{_, _}:
      True{}
    case Cr.Cir.Stmt.store{_, _, _}:
      True{}
    case Cr.Cir.Stmt.alloc{_}:
      True{}
    case Cr.Cir.Stmt.make{_, _, _, _, _}:
      True{}
    case Cr.Cir.Stmt.emit{_}:
      True{}
    case Cr.Cir.Stmt.seq{a, b}:
      Bool.and(cf.Keeps(a), cf.Keeps(b))
    case Cr.Cir.Stmt.while{_, body}:
      cf.Keeps(body)
    case _:
      False{}

def cf.Fit(s: Cr.Cir.Stmt, +m: Bool) -> Bool:
  match s:
    case Cr.Cir.Stmt.alloc{_}:
      True{}
    case Cr.Cir.Stmt.make{_, _, _, _, _}:
      True{}
    case Cr.Cir.Stmt.emit{_}:
      True{}
    case Cr.Cir.Stmt.seq{a, b}:
      cf.Fit(b, cf.Fit(a, m))
    case _:
      m

def cf.Kept(m: Bool, +st: Cr.Cir.State) -> Data:
  match m:
    case True{}:
      +Sigma<cf.NewCells(st), _ => cf.Fits(st)>
    case False{}:
      cf.NewCells(st)

def cf.KeptOut(m: Bool, o: Cr.Cir.Out) -> Data:
  match o:
    case Cr.Cir.Out.next{st}:
      cf.Kept(m, st)
    case Cr.Cir.Out.br{_, _}:
      Empty
    case Cr.Cir.Out.halt{_, _}:
      Empty
    case _:
      Unit

def cf.kept.new(+m: Bool, -st: Cr.Cir.State, h: cf.Kept(m, st)) -> cf.NewCells(st):
  match m:
    case True{}:
      (a, b) = h
      a
    case False{}:
      h

def cf.kept.both(o: Cr.Cir.Out, hn: cf.KeptOut(False{}, o), hf: cf.FitsOut(o)) -> cf.KeptOut(True{}, o):
  match o:
    case Cr.Cir.Out.next{_}:
      (hn, hf)
    case Cr.Cir.Out.br{_, _}:
      match hn:
    case Cr.Cir.Out.halt{_, _}:
      match hn:
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.kept.set.of(+m: Bool, rs: Maybe<&2, List<&2, U32>>, +st: Cr.Cir.State, h: cf.Kept(m, st)) ->
  cf.KeptOut(m, Cr.Cir.exec.set.of(rs, st)):
  match m rs st:
    case True{} Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h
    case False{} Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h
    case _ None{} _:
      Unit{}

def cf.kept.set(+m: Bool, r: Nat, v: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.Kept(m, st)) ->
  cf.KeptOut(m, Cr.Cir.exec.set(r, v, st)):
  match v st:
    case Some{x} Cr.Cir.State{rg, _, _, _, _, _, _, _, _, _, _}:
      cf.kept.set.of(m, Cr.Cir.regs.set(rg, r, x), st, h)
    case None{} _:
      Unit{}

def cf.kept.store.if(ok: Bool, k: Nat, +i: U32, v: U32, +m: Bool, +st: Cr.Cir.State, h: cf.Kept(m, st)) ->
  cf.KeptOut(m, Cr.Cir.exec.store.if(ok, k, i, v, st)):
  match ok m st:
    case True{} True{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h
    case True{} False{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h
    case False{} _ _:
      Unit{}

def cf.kept.store(+m: Bool, k: Nat, c: Maybe<&2, U32>, v: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.Kept(m, st)) ->
  cf.KeptOut(m, Cr.Cir.exec.store(k, c, v, st)):
  match c v st:
    case Some{+i} Some{x} Cr.Cir.State{_, _, _, +nx, +fi, +im, _, _, _, _, _}:
      cf.kept.store.if(Cr.Cir.is_cell(i, im, fi, nx), k, i, x, m, st, h)
    case Some{_} None{} _:
      Unit{}
    case None{} _ _:
      Unit{}

def cf.new.took(r: Nat, +i: U32, init: Maybe<&2, Cr.Cir.Cell>, +st: Cr.Cir.State, +nx: U32, +pg: U32) ->
  cf.KeptOut(False{}, Cr.Cir.exec.took(r, i, init, st, 0, nx, pg)):
  match init st:
    case Some{val} Cr.Cir.State{rg, cl, _, _, fi, im, _, lm, inp, ou, on}:
      cf.kept.set(False{}, r, Some{i}, Cr.Cir.State{rg, Cr.Cir.Cells.set(cl, i, val), 0, nx, fi, im, pg, lm, inp, ou, on}, {==})
    case None{} Cr.Cir.State{rg, cl, _, _, fi, im, _, lm, inp, ou, on}:
      cf.kept.set(False{}, r, Some{i}, Cr.Cir.State{rg, cl, 0, nx, fi, im, pg, lm, inp, ou, on}, {==})

def cf.new.bump.of(pm: Maybe<&2, U32>, r: Nat, init: Cr.Cir.Cell, +nx: U32, +st: Cr.Cir.State) ->
  cf.KeptOut(False{}, Cr.Cir.exec.bump.of(r, init, nx, st, pm)):
  match pm:
    case Some{p}:
      cf.new.took(r, nx, Some{init}, st, U32.inc(nx), p)
    case None{}:
      Unit{}

def cf.new.bump.if(c: Bool, r: Nat, init: Cr.Cir.Cell, +nx: U32, +pg: U32, lm: U32, +st: Cr.Cir.State) ->
  cf.KeptOut(False{}, Cr.Cir.exec.bump.if(c, r, init, nx, pg, lm, st)):
  match c:
    case True{}:
      cf.new.bump.of(Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lm), r, init, nx, st)
    case False{}:
      Unit{}

def cf.new.bump(ok: Bool, r: Nat, init: Cr.Cir.Cell, +st: Cr.Cir.State) -> cf.KeptOut(False{}, Cr.Cir.exec.bump(ok, r, init, st)):
  match ok st:
    case True{} Cr.Cir.State{_, _, _, +nx, _, _, +pg, lm, _, _, _}:
      cf.new.bump.if(U32.is_lt(nx, 268435456), r, init, nx, pg, lm, st)
    case False{} _:
      Unit{}

def cf.kept.take_zero(+r: Nat, +bump_init: Cr.Cir.Cell, reuse_init: Maybe<&2, Cr.Cir.Cell>,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  cf.KeptOut(True{}, Cr.Cir.exec.take(True{}, r, bump_init, reuse_init, Cr.Cir.State{rg, cl, 0, nx, fi, im, pg, lm, inp, ou, on})):
  +st : Cr.Cir.State = Cr.Cir.State{rg, cl, 0, nx, fi, im, pg, lm, inp, ou, on}
  cf.kept.both(Cr.Cir.exec.bump(Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(nx))), r, bump_init, st),
    cf.new.bump(Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(nx))), r, bump_init, st),
    cf.fits.bump(Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(nx))), r, bump_init, st, {==}))

def cf.kept.alloc(+m: Bool, +r: Nat, +st: Cr.Cir.State, h: cf.Kept(m, st)) -> cf.KeptOut(True{}, Cr.Cir.exec.alloc(r, st)):
  match st:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +hn = cf.kept.new(m, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, h)
      %Equal.sym(U32, fr, 0, hn) : cf.KeptOut(True{}, Cr.Cir.exec.take(U32.is_zero(_), r, Cr.Cir.Cell.zero(), None{}, Cr.Cir.State{rg, cl, _, nx, fi, im, pg, lm, inp, ou, on}))
      cf.kept.take_zero(r, Cr.Cir.Cell.zero(), None{}, rg, cl, nx, fi, im, pg, lm, inp, ou, on)

def cf.kept.make(+m: Bool, +r: Nat, f0: Maybe<&2, U32>, f1: Maybe<&2, U32>, f2: Maybe<&2, U32>, f3: Maybe<&2, U32>,
  +st: Cr.Cir.State, h: cf.Kept(m, st)) -> cf.KeptOut(True{}, Cr.Cir.exec.make(r, f0, f1, f2, f3, st)):
  match f0 f1 f2 f3 st:
    case Some{+v0} Some{+v1} Some{+v2} Some{+v3} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +hn = cf.kept.new(m, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, h)
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
      %Equal.sym(U32, fr, 0, hn) : cf.KeptOut(True{}, Cr.Cir.exec.take(U32.is_zero(_), r, cell, Some{cell}, Cr.Cir.State{rg, cl, _, nx, fi, im, pg, lm, inp, ou, on}))
      cf.kept.take_zero(r, cell, Some{cell}, rg, cl, nx, fi, im, pg, lm, inp, ou, on)
    case Some{_} Some{_} Some{_} None{} _:
      Unit{}
    case Some{_} Some{_} None{} _ _:
      Unit{}
    case Some{_} None{} _ _ _:
      Unit{}
    case None{} _ _ _ _:
      Unit{}

def cf.new.emit.of(pm: Maybe<&2, U32>, x: U32, +st: Cr.Cir.State, h: cf.NewCells(st)) -> cf.KeptOut(False{}, Cr.Cir.exec.emit.of(pm, x, st)):
  match pm st:
    case Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h
    case None{} _:
      Unit{}

def cf.new.emit.if(ok: Bool, +b: U32, x: U32, +st: Cr.Cir.State, h: cf.NewCells(st)) -> cf.KeptOut(False{}, Cr.Cir.exec.emit.if(ok, b, x, st)):
  match ok st:
    case True{} Cr.Cir.State{_, _, _, _, _, _, +pg, lm, _, _, _}:
      cf.new.emit.of(Cr.Cir.room(b, pg, lm), x, st, h)
    case False{} _:
      Unit{}

def cf.new.emit(v: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.NewCells(st)) -> cf.KeptOut(False{}, Cr.Cir.exec.emit(v, st)):
  match v st:
    case Some{x} Cr.Cir.State{_, _, _, +nx, _, _, _, _, _, _, +on}:
      cf.new.emit.if(Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)), U32.add(Cr.Cir.at(nx), on), x, st, h)
    case None{} _:
      Unit{}

def cf.kept.emit.in(+m: Bool, in_func: Bool, +v: Cr.Cir.Expr, +st: Cr.Cir.State, h: cf.Kept(m, st)) ->
  cf.KeptOut(True{}, Cr.Cir.exec.emit.in(in_func, v, st)):
  match in_func:
    case True{}:
      Unit{}
    case False{}:
      +ev = Cr.Cir.eval.in(False{}, v, st)
      cf.kept.both(Cr.Cir.exec.emit(ev, st), cf.new.emit(ev, st, cf.kept.new(m, st, h)), cf.fits.emit(ev, st))

def cf.kept.no_br(-m: Bool, o: Cr.Cir.Out, h: cf.KeptOut(m, o)) -> cf.KeptOut(m, Cr.Cir.exec.no_br(o)):
  match o:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.br{_, _}:
      match h:
    case Cr.Cir.Out.halt{_, _}:
      match h:
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.kept.then(-x: Bool, -y: Bool, o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, ho: cf.KeptOut(x, o),
  hk: @t: Cr.Cir.State -> cf.Kept(x, t) -> cf.KeptOut(y, k(t))) -> cf.KeptOut(y, Cr.Cir.exec.then(o, k)):
  match o:
    case Cr.Cir.Out.next{st}:
      hk(st, ho)
    case Cr.Cir.Out.br{_, _}:
      match ho:
    case Cr.Cir.Out.halt{_, _}:
      match ho:
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.kept.if.of(z: Bool, -x: Bool, -yes: Unit -> Cr.Cir.Out, -no: Unit -> Cr.Cir.Out, hy: cf.KeptOut(x, yes(Unit{})), hn: cf.KeptOut(x, no(Unit{}))) ->
  cf.KeptOut(x, Cr.Cir.exec.if.of(z, yes, no)):
  match z:
    case False{}:
      hy
    case True{}:
      hn

def cf.kept.if(-x: Bool, c: Maybe<&2, U32>, -yes: Unit -> Cr.Cir.Out, -no: Unit -> Cr.Cir.Out, hy: cf.KeptOut(x, yes(Unit{})), hn: cf.KeptOut(x, no(Unit{}))) ->
  cf.KeptOut(x, Cr.Cir.exec.if(c, yes, no)):
  match c:
    case Some{v}:
      cf.kept.if.of(U32.is_zero(v), x, yes, no, hy, hn)
    case None{}:
      Unit{}

def cf.fit.true(s: Cr.Cir.Stmt) -> {cf.Fit(s, True{}) == True{} : Bool}:
  match s:
    case Cr.Cir.Stmt.seq{+a, +b}:
      %Equal.sym(Bool, cf.Fit(a, True{}), True{}, cf.fit.true(a)) : {cf.Fit(b, _) == True{} : Bool}
      cf.fit.true(b)
    case Cr.Cir.Stmt.nop{}:
      {==}
    case Cr.Cir.Stmt.set{_, _}:
      {==}
    case Cr.Cir.Stmt.store{_, _, _}:
      {==}
    case Cr.Cir.Stmt.alloc{_}:
      {==}
    case Cr.Cir.Stmt.make{_, _, _, _, _}:
      {==}
    case Cr.Cir.Stmt.release{_}:
      {==}
    case Cr.Cir.Stmt.emit{_}:
      {==}
    case Cr.Cir.Stmt.if{_, _, _}:
      {==}
    case Cr.Cir.Stmt.br_table{_, _}:
      {==}
    case Cr.Cir.Stmt.arm{_, _, _}:
      {==}
    case Cr.Cir.Stmt.switch_end{_, _}:
      {==}
    case Cr.Cir.Stmt.while{_, _}:
      {==}
    case Cr.Cir.Stmt.call{_, _, _, _}:
      {==}
    case Cr.Cir.Stmt.halt{_}:
      {==}

def cf.kept.weak(s: Cr.Cir.Stmt, +m: Bool, -st: Cr.Cir.State, h: cf.Kept(cf.Fit(s, m), st)) -> cf.Kept(m, st):
  match m:
    case True{}:
      %cf.fit.true(s) : cf.Kept(_, st)
      h
    case False{}:
      cf.kept.new(cf.Fit(s, False{}), st, h)

def cf.keeps.ok(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, s: Cr.Cir.Stmt, +st: Cr.Cir.State, +m: Bool,
  +k: {cf.Keeps(s) == True{} : Bool}, +h: cf.Kept(m, st)) ->
  cf.KeptOut(cf.Fit(s, m), Cr.Cir.exec.go(f, funcs, in_func, s, st)):
  match f s:
    case _ Cr.Cir.Stmt.nop{}:
      h
    case _ Cr.Cir.Stmt.set{r, e}:
      cf.kept.set(m, r, Cr.Cir.eval.in(in_func, e, st), st, h)
    case _ Cr.Cir.Stmt.store{j, c, v}:
      cf.kept.store(m, j, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st, h)
    case _ Cr.Cir.Stmt.alloc{r}:
      cf.kept.alloc(m, r, st, h)
    case _ Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      cf.kept.make(m, r, Cr.Cir.eval.in(in_func, f0, st), Cr.Cir.eval.in(in_func, f1, st),
        Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st, h)
    case _ Cr.Cir.Stmt.release{c}:
      Empty.absurd(cf.KeptOut(m, Cr.Cir.exec.release(Cr.Cir.eval.in(in_func, c, st), st)), N.false_ne_true(k))
    case _ Cr.Cir.Stmt.emit{v}:
      cf.kept.emit.in(m, in_func, v, st, h)
    case _ Cr.Cir.Stmt.seq{+a, +b}:
      cf.kept.then(cf.Fit(a, m), cf.Fit(b, cf.Fit(a, m)), Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, b, t),
        cf.keeps.ok(f, funcs, in_func, a, st, m, K.bool.and_l(cf.Keeps(a), cf.Keeps(b), k), h),
        t => ht => cf.keeps.ok(f, funcs, in_func, b, t, cf.Fit(a, m), K.bool.and_r(cf.Keeps(a), cf.Keeps(b), k), ht))
    case _ Cr.Cir.Stmt.if{c, t, e}:
      Empty.absurd(cf.KeptOut(m, Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
        u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st)))), N.false_ne_true(k))
    case _ Cr.Cir.Stmt.br_table{e, n}:
      Empty.absurd(cf.KeptOut(m, Cr.Cir.exec.br_table(Cr.Cir.eval.in(in_func, e, st), n, st)), N.false_ne_true(k))
    case _ Cr.Cir.Stmt.arm{inner, body, rem}:
      Empty.absurd(cf.KeptOut(m, Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, body, t))),
        N.false_ne_true(k))
    case _ Cr.Cir.Stmt.switch_end{inner, other}:
      Empty.absurd(cf.KeptOut(m, Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, in_func, inner, st), t => Cr.Cir.exec.go(f, funcs, in_func, other, t))),
        N.false_ne_true(k))
    case 0n Cr.Cir.Stmt.while{_, _}:
      Unit{}
    case 1n+(+g) Cr.Cir.Stmt.while{+c, +body}:
      cf.kept.if(m, Cr.Cir.eval.in(in_func, c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st)),
          t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st},
        cf.kept.then(cf.Fit(body, m), m, Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st)),
          t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t),
          cf.kept.no_br(cf.Fit(body, m), Cr.Cir.exec.go(g, funcs, in_func, body, st), cf.keeps.ok(g, funcs, in_func, body, st, m, k, h)),
          t => ht => cf.keeps.ok(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t, m, k, cf.kept.weak(body, m, t, ht))),
        h)
    case 0n Cr.Cir.Stmt.call{_, _, _, _}:
      Unit{}
    case 1n+g Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}:
      Empty.absurd(cf.KeptOut(m, Cr.Cir.exec.call.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)),
        Cr.Cir.eval.many(in_func, args, st), dsts, oom_zero, st, b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst))), N.false_ne_true(k))
    case _ Cr.Cir.Stmt.halt{s0}:
      Empty.absurd(cf.KeptOut(m, Cr.Cir.exec.halt.in(in_func, s0, st)), N.false_ne_true(k))

def cf.input.keeps() -> {cf.Keeps(Mc.M.input()) == True{} : Bool}:
  {==}

def cf.input.fit() -> {cf.Fit(Mc.M.input(), False{}) == True{} : Bool}:
  {==}

def cf.kept.fits(o: Cr.Cir.Out, h: cf.KeptOut(True{}, o)) -> cf.FitsOut(o):
  match o:
    case Cr.Cir.Out.next{_}:
      (a, b) = h
      b
    case Cr.Cir.Out.br{_, _}:
      match h:
    case Cr.Cir.Out.halt{_, _}:
      match h:
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.fits.input(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, h: cf.NewCells(st)) ->
  cf.FitsOut(Cr.Cir.exec.with(f, funcs, Mc.M.input(), st)):
  cf.kept.fits(Cr.Cir.exec.with(f, funcs, Mc.M.input(), st),
    (%cf.input.fit() : cf.KeptOut(_, Cr.Cir.exec.with(f, funcs, Mc.M.input(), st));
     cf.keeps.ok(f, funcs, False{}, Mc.M.input(), st, False{}, cf.input.keeps(), h)))

def cf.fits.seq(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt, +st: Cr.Cir.State,
  ha: cf.FitsOut(Cr.Cir.exec.with(f, funcs, a, st))) ->
  cf.FitsOut(Cr.Cir.exec.with(f, funcs, Cr.Cir.Stmt.seq{a, b}, st)):
  match f:
    case 0n:
      cf.fits.then(Cr.Cir.exec.with(0n, funcs, a, st), t => Cr.Cir.exec.with(0n, funcs, b, t), ha,
        t => ht => cf.fits.exec(0n, funcs, False{}, b, t, ht))
    case 1n+(+g):
      cf.fits.then(Cr.Cir.exec.with(1n+g, funcs, a, st), t => Cr.Cir.exec.with(1n+g, funcs, b, t), ha,
        t => ht => cf.fits.exec(1n+g, funcs, False{}, b, t, ht))

def cf.sel.b(s: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match s:
    case Cr.Cir.Stmt.seq{_, b}:
      b
    case _:
      Cr.Cir.Stmt.nop{}

def cf.fits.code(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, h: cf.NewCells(st)) ->
  cf.FitsOut(Cr.Cir.exec.with(f, funcs, Mc.Mach.code(), st)):
  cf.fits.seq(f, funcs, Mc.M.input(), cf.sel.b(Mc.Mach.code()), st, cf.fits.input(f, funcs, st, h))

def cf.out_halt(o: Cr.Cir.Out, h: cf.FitsOut(o)) -> {Me.Fits.halt(o) == True{} : Bool}:
  match o:
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{_, _, _, +nx, _, _, +pg, _, _, _, +on}}:
      K.bool.or_r(Bool.not(U32.is_eq(s, 0)), Wa.Wasm.fits(pg, Cr.Cir.at(nx), on), cf.fits.wasm(nx, pg, on, h))
    case Cr.Cir.Out.next{_}:
      {==}
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

# Live cells bound (Me.live.le)
# -----------------------------

def lv.len_app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), lv.len_app(A, rest, ys))

def lv.app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{h, z}, List.append(&2, A, rest, []), rest, lv.app_nil(A, rest))

def lv.word_cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, lv.word_cmp_refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, +t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, lv.word_cmp_refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def lv.u32_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, lv.word_cmp_refl(32n, w)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

def lv.or_fl(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.bool.tf({True{} == False{} : Bool}, h)

def lv.or_fr(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def lv.mem_app_f(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +h: {K.Mem(List.append(&2, U32, xs, ys), c) == False{} : Bool}) -> {K.Mem(xs, c) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.bool.or_f(U32.is_eq(x, c), K.Mem(rest, c),
        lv.or_fl(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c), h),
        lv.mem_app_f(rest, ys, c, lv.or_fr(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c), h)))

def lv.nodup_app_l(xs: List<&2, U32>, +ys: List<&2, U32>,
  +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) -> {Hp.V.nodup(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hl = K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), c)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h)
      +hr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), c)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h)
      K.bool.and_i(Bool.not(K.Mem(rest, c)), Hp.V.nodup(rest),
        K.bool.not_f(K.Mem(rest, c), lv.mem_app_f(rest, ys, c, K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), c), hl))),
        lv.nodup_app_l(rest, ys, hr))

def lv.part_nodup(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  h: {Hp.Part.of(r, x, st, L) == True{} : Bool}) -> {Hp.V.nodup(L) == True{} : Bool}:
  match r:
    case Some{+F0}:
      +all = List.append(&2, U32, L, F0)
      +h1 = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), h)
      lv.nodup_app_l(L, F0, K.bool.and_l(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h1))
    case None{}:
      K.bool.ff({Hp.V.nodup(L) == True{} : Bool}, h)

def lv.rem(xs: List<&2, U32>, +c: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{+x, +rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(x, c), rest, Con{x, lv.rem(rest, c)})

def lv.rem.len.if(b: Bool, +x: U32, +rest: List<&2, U32>, +c: U32,
  eb: {U32.is_eq(x, c) == b : Bool},
  h: {Bool.or(b, K.Mem(rest, c)) == True{} : Bool},
  ih: {K.Mem(rest, c) == True{} : Bool} -> {1n+List.length(&2, U32, lv.rem(rest, c)) == List.length(&2, U32, rest) : Nat}) ->
  {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, b, rest, Con{x, lv.rem(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, z => 1n+z, 1n+List.length(&2, U32, lv.rem(rest, c)), List.length(&2, U32, rest), ih(h))

def lv.rem.len(xs: List<&2, U32>, +c: U32, h: {K.Mem(xs, c) == True{} : Bool}) ->
  {1n+List.length(&2, U32, lv.rem(xs, c)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({1n == 0n : Nat}, h)
    case Con{+x, +rest}:
      lv.rem.len.if(U32.is_eq(x, c), x, rest, c, {==}, h, hr => lv.rem.len(rest, c, hr))

def lv.rem.mem.hit(b: Bool, +x: U32, +rest: List<&2, U32>, +c: U32, +y: U32,
  exc: {U32.is_eq(x, c) == True{} : Bool},
  hne: {U32.is_eq(y, c) == False{} : Bool},
  eb: {U32.is_eq(x, y) == b : Bool},
  hm: {Bool.or(b, K.Mem(rest, y)) == True{} : Bool}) -> {K.Mem(rest, y) == True{} : Bool}:
  match b:
    case False{}:
      hm
    case True{}:
      +eyc = Equal.trans(U32, y, x, c, Equal.sym(U32, x, y, SB.U32.eq(x, y, eb)), SB.U32.eq(x, c, exc))
      +et = Equal.trans(Bool, U32.is_eq(y, c), U32.is_eq(c, c), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, c), y, c, eyc), lv.u32_eq_refl(c))
      K.bool.tf2({K.Mem(rest, y) == True{} : Bool}, U32.is_eq(y, c), et, hne)

def lv.rem.mem.miss(b: Bool, +x: U32, +rest: List<&2, U32>, +c: U32, +y: U32,
  hm: {Bool.or(b, K.Mem(rest, y)) == True{} : Bool},
  ih: {K.Mem(rest, y) == True{} : Bool} -> {K.Mem(lv.rem(rest, c), y) == True{} : Bool}) ->
  {Bool.or(b, K.Mem(lv.rem(rest, c), y)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih(hm)

def lv.rem.mem.if(b: Bool, +x: U32, +rest: List<&2, U32>, +c: U32, +y: U32,
  eb: {U32.is_eq(x, c) == b : Bool},
  hne: {U32.is_eq(y, c) == False{} : Bool},
  hm: {K.Mem(Con{x, rest}, y) == True{} : Bool},
  ih: {K.Mem(rest, y) == True{} : Bool} -> {K.Mem(lv.rem(rest, c), y) == True{} : Bool}) ->
  {K.Mem(Bool.pick(List<&2, U32>, b, rest, Con{x, lv.rem(rest, c)}), y) == True{} : Bool}:
  match b:
    case True{}:
      lv.rem.mem.hit(U32.is_eq(x, y), x, rest, c, y, eb, hne, {==}, hm)
    case False{}:
      lv.rem.mem.miss(U32.is_eq(x, y), x, rest, c, y, hm, ih)

def lv.rem.mem(xs: List<&2, U32>, +c: U32, +y: U32, +hne: {U32.is_eq(y, c) == False{} : Bool},
  hm: {K.Mem(xs, y) == True{} : Bool}) -> {K.Mem(lv.rem(xs, c), y) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({False{} == True{} : Bool}, hm)
    case Con{+x, +rest}:
      lv.rem.mem.if(U32.is_eq(x, c), x, rest, c, y, {==}, hne, hm, hr => lv.rem.mem(rest, c, y, hne, hr))

def lv.cov.rem.or(stf: Bool, +hs: List<&2, U32>, +c: U32, +y: U32,
  hne: {U32.is_eq(y, c) == False{} : Bool},
  hor: {Bool.or(stf, K.Mem(hs, y)) == True{} : Bool}) -> {Bool.or(stf, K.Mem(lv.rem(hs, c), y)) == True{} : Bool}:
  match stf:
    case True{}:
      {==}
    case False{}:
      lv.rem.mem(hs, c, y, hne, hor)

def lv.cov.rem(L: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +c: U32,
  +hnot: {K.Mem(L, c) == False{} : Bool},
  +hcov: {Hp.Cov.go(L, m, hs) == True{} : Bool}) -> {Hp.Cov.go(L, m, lv.rem(hs, c)) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      +hyne = lv.or_fl(U32.is_eq(y, c), K.Mem(rest, c), hnot)
      +hrnc = lv.or_fr(U32.is_eq(y, c), K.Mem(rest, c), hnot)
      +b1 = Bool.not(Hp.Fl(m, y, Mc.F.build()))
      +b2 = Hp.Fl(m, y, Mc.F.static()) || K.Mem(hs, y)
      +b3 = Hp.V.st.ok(m, y)
      +b4 = Hp.Cov.go(rest, m, hs)
      +h3 = K.bool.and_l(b1 && b2 && b3, b4, hcov)
      +hcr = K.bool.and_r(b1 && b2 && b3, b4, hcov)
      +h2 = K.bool.and_l(b1 && b2, b3, h3)
      +hst = K.bool.and_r(b1 && b2, b3, h3)
      +hnb = K.bool.and_l(b1, b2, h2)
      +hor = K.bool.and_r(b1, b2, h2)
      +b2n = Hp.Fl(m, y, Mc.F.static()) || K.Mem(lv.rem(hs, c), y)
      +b4n = Hp.Cov.go(rest, m, lv.rem(hs, c))
      K.bool.and_i(b1 && b2n && b3, b4n,
        K.bool.and_i(b1 && b2n, b3,
          K.bool.and_i(b1, b2n, hnb, lv.cov.rem.or(Hp.Fl(m, y, Mc.F.static()), hs, c, y, hyne, hor)), hst),
        lv.cov.rem(rest, m, hs, c, hrnc, hcr))

def lv.pigeon.step(stf: Bool, +c: U32, +rest: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>,
  hnc: {K.Mem(rest, c) == False{} : Bool},
  hndr: {Hp.V.nodup(rest) == True{} : Bool},
  hor: {Bool.or(stf, K.Mem(hs, c)) == True{} : Bool},
  hcr: {Hp.Cov.go(rest, m, hs) == True{} : Bool},
  ih: @+hs2: List<&2, U32> -> {Hp.V.nodup(rest) == True{} : Bool} -> {Hp.Cov.go(rest, m, hs2) == True{} : Bool} ->
    N.Le(List.length(&2, U32, rest), Nat.add(Hp.V.stat(rest, m), List.length(&2, U32, hs2)))) ->
  N.Le(1n+List.length(&2, U32, rest), Nat.add(Nat.add(Bool.pick(Nat, stf, 1n, 0n), Hp.V.stat(rest, m)), List.length(&2, U32, hs))):
  match stf:
    case True{}:
      ih(hs, hndr, hcr)
    case False{}:
      +hs2 = lv.rem(hs, c)
      +h1 = ih(hs2, hndr, lv.cov.rem(rest, m, hs, c, hnc, hcr))
      +e1 = Equal.trans(Nat, 1n+Nat.add(Hp.V.stat(rest, m), List.length(&2, U32, hs2)),
        Nat.add(Hp.V.stat(rest, m), 1n+List.length(&2, U32, hs2)),
        Nat.add(Hp.V.stat(rest, m), List.length(&2, U32, hs)),
        Equal.sym(Nat, Nat.add(Hp.V.stat(rest, m), 1n+List.length(&2, U32, hs2)), 1n+Nat.add(Hp.V.stat(rest, m), List.length(&2, U32, hs2)),
          N.add_succ_r(Hp.V.stat(rest, m), List.length(&2, U32, hs2))),
        Equal.cong(Nat, Nat, z => Nat.add(Hp.V.stat(rest, m), z), 1n+List.length(&2, U32, hs2), List.length(&2, U32, hs), lv.rem.len(hs, c, hor)))
      N.le_rw_r(1n+List.length(&2, U32, rest), 1n+Nat.add(Hp.V.stat(rest, m), List.length(&2, U32, hs2)),
        Nat.add(Hp.V.stat(rest, m), List.length(&2, U32, hs)), e1, h1)

def lv.pigeon(L: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>,
  +hnd: {Hp.V.nodup(L) == True{} : Bool},
  +hcov: {Hp.Cov.go(L, m, hs) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, L), Nat.add(Hp.V.stat(L, m), List.length(&2, U32, hs))):
  match L:
    case Nil{}:
      N.le_zero(List.length(&2, U32, hs))
    case Con{+c, +rest}:
      +hnc = K.bool.not_t(K.Mem(rest, c), K.bool.and_l(Bool.not(K.Mem(rest, c)), Hp.V.nodup(rest), hnd))
      +hndr = K.bool.and_r(Bool.not(K.Mem(rest, c)), Hp.V.nodup(rest), hnd)
      +b1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
      +b2 = Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)
      +b3 = Hp.V.st.ok(m, c)
      +b4 = Hp.Cov.go(rest, m, hs)
      +h3 = K.bool.and_l(b1 && b2 && b3, b4, hcov)
      +hcr = K.bool.and_r(b1 && b2 && b3, b4, hcov)
      +h2 = K.bool.and_l(b1 && b2, b3, h3)
      +hor = K.bool.and_r(b1, b2, h2)
      lv.pigeon.step(Hp.Fl(m, c, Mc.F.static()), c, rest, m, hs, hnc, hndr, hor, hcr,
        hs2 => nd2 => cov2 => lv.pigeon(rest, m, hs2, nd2, cov2))

def lv.stat.if(fr: Bool, +c: U32, +rest: List<&2, U32>, +m: Cr.Cir.Cells, +k: Nat,
  ih: N.Le(Hp.V.stat(rest, m), R.Stat.go(k, m, U32.inc(c)))) ->
  N.Le(Hp.V.stat(Hp.V.live.if(fr, c, rest), m), Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(c)))):
  match fr:
    case True{}:
      +b = Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)
      N.le_trans(Hp.V.stat(rest, m), R.Stat.go(k, m, U32.inc(c)), Nat.add(b, R.Stat.go(k, m, U32.inc(c))), ih,
        N.le_add_l(b, R.Stat.go(k, m, U32.inc(c))))
    case False{}:
      +b = Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)
      N.add_mono(b, b, Hp.V.stat(rest, m), R.Stat.go(k, m, U32.inc(c)), N.le_refl(b), ih)

def lv.stat.go(n: Nat, +c: U32, +F0: List<&2, U32>, +m: Cr.Cir.Cells) ->
  N.Le(Hp.V.stat(Hp.V.live.go(n, c, F0), m), R.Stat.go(n, m, c)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+k):
      lv.stat.if(K.Mem(F0, c), c, Hp.V.live.go(k, U32.inc(c), F0), m, k, lv.stat.go(k, U32.inc(c), F0, m))

def lv.stat.le(+st: Cr.Cir.State) -> N.Le(Hp.V.stat(Hp.V.Live(st), Lg.St.cells(st)), Me.Stat(st)):
  lv.stat.go(Me.Mem.cells(st), Lg.St.first(st), Hp.V.free.or(Hp.V.free(st)), Lg.St.cells(st))

def lv.mb_tm_T(r: Maybe<&2, Bk.Term>) -> Type:
  match r:
    case None{}:
      Unit
    case Some{_}:
      Empty

def lv.mb_tm_ne(-u: Bk.Term, e: {None{} == Some{u} : Maybe<&2, Bk.Term>}) -> Empty:
  %e : lv.mb_tm_T(_)
  Unit{}

def lv.mb_tm_get(r: Maybe<&2, Bk.Term>, d: Bk.Term) -> Bk.Term:
  match r:
    case Some{x}:
      x
    case None{}:
      d

def lv.mb_tm_inj(-a: Bk.Term, -b: Bk.Term, e: {Some{a} == Some{b} : Maybe<&2, Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<&2, Bk.Term>, Bk.Term, z => lv.mb_tm_get(z, a), Some{a}, Some{b}, e)

def lv.vis_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

def lv.vcells.mask_eq_tag(+m: Cr.Cir.Cells, +c: U32, +tag: U32,
  hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  etg: {Hp.Tg(m, c) == tag : U32}) -> {Hp.V.mask(m, c) == Hs.Tbl.mask(tag) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(tag) : U32}
  Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tag, etg)

def lv.vcells.nb(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +u: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, u) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +c1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +c2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(u))
  +c3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), u, False{})
  +c4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +c5 = Hp.V.q.ok(Hp.Qn(m, c), u)
  +c6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, u)
  +c7 = Hp.V.fv.ok(m, c)
  +c8 = Hp.V.st.ok(m, c)
  +h7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h7)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(c1, c2, h2))

def lv.aux.tg(+m: Cr.Cir.Cells, +p: U32, +tg: U32,
  +h: {Hp.V.aux.chk(m, p, tg) == True{} : Bool}) -> {Hp.Tg(m, p) == tg : U32}:
  +c1 = Bool.not(U32.is_zero(p))
  +c2 = U32.is_eq(Hp.Tg(m, p), tg)
  +c3 = Bool.not(Hp.Fl(m, p, Mc.F.build()))
  +c4 = Hp.V.fv.ok(m, p)
  +c5 = Hp.V.st.ok(m, p)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  SB.U32.eq(Hp.Tg(m, p), tg, K.bool.and_r(c1, c2, h2))

def lv.aux.nb(+m: Cr.Cir.Cells, +p: U32, +tg: U32,
  +h: {Hp.V.aux.chk(m, p, tg) == True{} : Bool}) -> {Hp.Fl(m, p, Mc.F.build()) == False{} : Bool}:
  +c1 = Bool.not(U32.is_zero(p))
  +c2 = U32.is_eq(Hp.Tg(m, p), tg)
  +c3 = Bool.not(Hp.Fl(m, p, Mc.F.build()))
  +c4 = Hp.V.fv.ok(m, p)
  +c5 = Hp.V.st.ok(m, p)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  K.bool.not_t(Hp.Fl(m, p, Mc.F.build()), K.bool.and_r(c1 && c2, c3, h3))

def lv.aux.mask_eq(+m: Cr.Cir.Cells, +p: U32, +tg: U32,
  +h: {Hp.V.aux.chk(m, p, tg) == True{} : Bool}) -> {Hp.V.mask(m, p) == Hs.Tbl.mask(tg) : U32}:
  lv.vcells.mask_eq_tag(m, p, tg, lv.aux.nb(m, p, tg, h), lv.aux.tg(m, p, tg, h))

def lv.tag_direct.if(b: Bool, +tg: U32, +t: U32,
  e: {Bool.pick(U32, b, 10, tg) == t : U32},
  hne: {U32.is_eq(10, t) == False{} : Bool}) -> {tg == t : U32}:
  match b:
    case False{}:
      e
    case True{}:
      +bad = {(%Equal.sym(U32, 10, t, e) : {U32.is_eq(10, _) == False{} : Bool}; hne) : {True{} == False{} : Bool}}
      K.bool.tf({tg == t : U32}, bad)

def lv.tag_direct(+tg: U32, +t: U32, e: {Hp.V.tag.of(tg) == t : U32}, hne: {U32.is_eq(10, t) == False{} : Bool}) ->
  {tg == t : U32}:
  lv.tag_direct.if(U32.is_le(19, tg) && U32.is_le(tg, 22), tg, t, e, hne)

def lv.mul3_succ(+s: Nat) -> {Nat.mul(3n, 1n+s) == 3n+Nat.mul(3n, s) : Nat}:
  +e1 = N.add_succ_r(s, 0n)
  +e2 = Equal.trans(Nat, Nat.add(s, 1n+Nat.add(s, 0n)), 1n+Nat.add(s, Nat.add(s, 0n)), 1n+Nat.add(s, Nat.add(s, 0n)),
    N.add_succ_r(s, Nat.add(s, 0n)), {==})
  +e3 = Equal.trans(Nat, Nat.add(1n+s, Nat.add(1n+s, 0n)), 1n+Nat.add(s, 1n+Nat.add(s, 0n)), 2n+Nat.add(s, Nat.add(s, 0n)),
    {==}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(s, 1n+Nat.add(s, 0n)), 1n+Nat.add(s, Nat.add(s, 0n)), e2))
  Equal.trans(Nat, 1n+Nat.add(s, Nat.add(1n+s, Nat.add(1n+s, 0n))), 1n+Nat.add(s, 2n+Nat.add(s, Nat.add(s, 0n))),
    3n+Nat.add(s, Nat.add(s, Nat.add(s, 0n))),
    Equal.cong(Nat, Nat, z => 1n+Nat.add(s, z), Nat.add(1n+s, Nat.add(1n+s, 0n)), 2n+Nat.add(s, Nat.add(s, 0n)), e3),
    Equal.trans(Nat, 1n+Nat.add(s, 2n+Nat.add(s, Nat.add(s, 0n))), 2n+Nat.add(s, 1n+Nat.add(s, Nat.add(s, 0n))),
      3n+Nat.add(s, Nat.add(s, Nat.add(s, 0n))),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(s, 2n+Nat.add(s, Nat.add(s, 0n))), 1n+Nat.add(s, 1n+Nat.add(s, Nat.add(s, 0n))),
        N.add_succ_r(s, 1n+Nat.add(s, Nat.add(s, 0n)))),
      Equal.cong(Nat, Nat, z => 2n+z, Nat.add(s, 1n+Nat.add(s, Nat.add(s, 0n))), 1n+Nat.add(s, Nat.add(s, Nat.add(s, 0n))),
        N.add_succ_r(s, Nat.add(s, Nat.add(s, 0n))))))

def lv.mul3_add(+a: Nat, +b: Nat) -> {Nat.mul(3n, Nat.add(a, b)) == Nat.add(Nat.mul(3n, a), Nat.mul(3n, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.mul(3n, 1n+Nat.add(p, b)), 3n+Nat.mul(3n, Nat.add(p, b)),
        Nat.add(Nat.mul(3n, 1n+p), Nat.mul(3n, b)),
        lv.mul3_succ(Nat.add(p, b)),
        Equal.trans(Nat, 3n+Nat.mul(3n, Nat.add(p, b)), 3n+Nat.add(Nat.mul(3n, p), Nat.mul(3n, b)),
          Nat.add(Nat.mul(3n, 1n+p), Nat.mul(3n, b)),
          Equal.cong(Nat, Nat, z => 3n+z, Nat.mul(3n, Nat.add(p, b)), Nat.add(Nat.mul(3n, p), Nat.mul(3n, b)), lv.mul3_add(p, b)),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(3n, b)), 3n+Nat.mul(3n, p), Nat.mul(3n, 1n+p),
            Equal.sym(Nat, Nat.mul(3n, 1n+p), 3n+Nat.mul(3n, p), lv.mul3_succ(p)))))

def lv.add_1_1(+x: Nat, +y: Nat) -> {2n+Nat.add(x, y) == Nat.add(1n+x, 1n+y) : Nat}:
  Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(x, y), Nat.add(x, 1n+y),
    Equal.sym(Nat, Nat.add(x, 1n+y), 1n+Nat.add(x, y), N.add_succ_r(x, y)))

def lv.bound_leaf(+s: Nat, hs: N.Le(1n, s)) -> N.Le(3n, Nat.mul(3n, s)):
  N.le_rw_l(Nat.mul(3n, 1n), 3n, Nat.mul(3n, s), {==}, N.mul_mono_r(3n, 1n, s, hs))

def lv.bound_1(+c1: Nat, +s1: Nat, h1: N.Le(1n+Nat.double(c1), Nat.mul(3n, s1))) ->
  N.Le(1n+Nat.double(1n+c1), Nat.mul(3n, 1n+s1)):
  N.le_rw_r(3n+Nat.double(c1), 3n+Nat.mul(3n, s1), Nat.mul(3n, 1n+s1),
    Equal.sym(Nat, Nat.mul(3n, 1n+s1), 3n+Nat.mul(3n, s1), lv.mul3_succ(s1)),
    N.le_trans(3n+Nat.double(c1), 2n+Nat.mul(3n, s1), 3n+Nat.mul(3n, s1), h1, N.le_add_l(1n, 2n+Nat.mul(3n, s1))))

def lv.bound_2(+c1: Nat, +c2: Nat, +s1: Nat, +s2: Nat,
  h1: N.Le(1n+Nat.double(c1), Nat.mul(3n, s1)),
  h2: N.Le(1n+Nat.double(c2), Nat.mul(3n, s2))) ->
  N.Le(1n+Nat.double(1n+Nat.add(c1, c2)), Nat.mul(3n, 1n+Nat.add(s1, s2))):
  +eL = Equal.trans(Nat, 3n+Nat.double(Nat.add(c1, c2)), 3n+Nat.add(Nat.double(c1), Nat.double(c2)),
    1n+Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)),
    Equal.cong(Nat, Nat, z => 3n+z, Nat.double(Nat.add(c1, c2)), Nat.add(Nat.double(c1), Nat.double(c2)), N.double_add(c1, c2)),
    Equal.cong(Nat, Nat, z => 1n+z, 2n+Nat.add(Nat.double(c1), Nat.double(c2)), Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)),
      lv.add_1_1(Nat.double(c1), Nat.double(c2))))
  +eR = Equal.trans(Nat, Nat.mul(3n, 1n+Nat.add(s1, s2)), 3n+Nat.mul(3n, Nat.add(s1, s2)),
    3n+Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)),
    lv.mul3_succ(Nat.add(s1, s2)),
    Equal.cong(Nat, Nat, z => 3n+z, Nat.mul(3n, Nat.add(s1, s2)), Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)), lv.mul3_add(s1, s2)))
  +hsum = N.add_mono(1n+Nat.double(c1), Nat.mul(3n, s1), 1n+Nat.double(c2), Nat.mul(3n, s2), h1, h2)
  N.le_rw_l(1n+Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)), 3n+Nat.double(Nat.add(c1, c2)), Nat.mul(3n, 1n+Nat.add(s1, s2)),
    Equal.sym(Nat, 3n+Nat.double(Nat.add(c1, c2)), 1n+Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)), eL),
    N.le_rw_r(1n+Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)), 3n+Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)), Nat.mul(3n, 1n+Nat.add(s1, s2)),
      Equal.sym(Nat, Nat.mul(3n, 1n+Nat.add(s1, s2)), 3n+Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)), eR),
      N.le_trans(1n+Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)), 1n+Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)),
        3n+Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)), hsum, N.le_add_l(2n, 1n+Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2))))))

def lv.bound_mat(+c1: Nat, +c2: Nat, +s1: Nat, +s2: Nat,
  h1: N.Le(1n+Nat.double(c1), Nat.mul(3n, s1)),
  h2: N.Le(1n+Nat.double(c2), Nat.mul(3n, s2))) ->
  N.Le(1n+Nat.double(2n+Nat.add(c1, c2)), Nat.mul(3n, 1n+Nat.add(s1, s2))):
  +eL = Equal.trans(Nat, 5n+Nat.double(Nat.add(c1, c2)), 5n+Nat.add(Nat.double(c1), Nat.double(c2)),
    3n+Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)),
    Equal.cong(Nat, Nat, z => 5n+z, Nat.double(Nat.add(c1, c2)), Nat.add(Nat.double(c1), Nat.double(c2)), N.double_add(c1, c2)),
    Equal.cong(Nat, Nat, z => 3n+z, 2n+Nat.add(Nat.double(c1), Nat.double(c2)), Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)),
      lv.add_1_1(Nat.double(c1), Nat.double(c2))))
  +eR = Equal.trans(Nat, Nat.mul(3n, 1n+Nat.add(s1, s2)), 3n+Nat.mul(3n, Nat.add(s1, s2)),
    3n+Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)),
    lv.mul3_succ(Nat.add(s1, s2)),
    Equal.cong(Nat, Nat, z => 3n+z, Nat.mul(3n, Nat.add(s1, s2)), Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)), lv.mul3_add(s1, s2)))
  +hsum = N.add_mono(1n+Nat.double(c1), Nat.mul(3n, s1), 1n+Nat.double(c2), Nat.mul(3n, s2), h1, h2)
  N.le_rw_l(3n+Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)), 5n+Nat.double(Nat.add(c1, c2)), Nat.mul(3n, 1n+Nat.add(s1, s2)),
    Equal.sym(Nat, 5n+Nat.double(Nat.add(c1, c2)), 3n+Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)), eL),
    N.le_rw_r(3n+Nat.add(1n+Nat.double(c1), 1n+Nat.double(c2)), 3n+Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)), Nat.mul(3n, 1n+Nat.add(s1, s2)),
      Equal.sym(Nat, Nat.mul(3n, 1n+Nat.add(s1, s2)), 3n+Nat.add(Nat.mul(3n, s1), Nat.mul(3n, s2)), eR), hsum))

def lv.add_1_1_1(+x: Nat, +y: Nat, +z: Nat) -> {3n+Nat.add(x, Nat.add(y, z)) == Nat.add(1n+x, Nat.add(1n+y, 1n+z)) : Nat}:
  Equal.trans(Nat, 3n+Nat.add(x, Nat.add(y, z)), 1n+Nat.add(x, 2n+Nat.add(y, z)), Nat.add(1n+x, Nat.add(1n+y, 1n+z)),
    Equal.trans(Nat, 3n+Nat.add(x, Nat.add(y, z)), 2n+Nat.add(x, 1n+Nat.add(y, z)), 1n+Nat.add(x, 2n+Nat.add(y, z)),
      Equal.cong(Nat, Nat, w => 2n+w, 1n+Nat.add(x, Nat.add(y, z)), Nat.add(x, 1n+Nat.add(y, z)),
        Equal.sym(Nat, Nat.add(x, 1n+Nat.add(y, z)), 1n+Nat.add(x, Nat.add(y, z)), N.add_succ_r(x, Nat.add(y, z)))),
      Equal.cong(Nat, Nat, w => 1n+w, 1n+Nat.add(x, 1n+Nat.add(y, z)), Nat.add(x, 2n+Nat.add(y, z)),
        Equal.sym(Nat, Nat.add(x, 2n+Nat.add(y, z)), 1n+Nat.add(x, 1n+Nat.add(y, z)), N.add_succ_r(x, 1n+Nat.add(y, z))))),
    Equal.cong(Nat, Nat, w => 1n+Nat.add(x, w), 2n+Nat.add(y, z), Nat.add(1n+y, 1n+z), lv.add_1_1(y, z)))

def lv.dbl_3(+c1: Nat, +c2: Nat, +c3: Nat) ->
  {Nat.double(Nat.add(c1, Nat.add(c2, c3))) == Nat.add(Nat.double(c1), Nat.add(Nat.double(c2), Nat.double(c3))) : Nat}:
  Equal.trans(Nat, Nat.double(Nat.add(c1, Nat.add(c2, c3))), Nat.add(Nat.double(c1), Nat.double(Nat.add(c2, c3))),
    Nat.add(Nat.double(c1), Nat.add(Nat.double(c2), Nat.double(c3))),
    N.double_add(c1, Nat.add(c2, c3)),
    Equal.cong(Nat, Nat, w => Nat.add(Nat.double(c1), w), Nat.double(Nat.add(c2, c3)), Nat.add(Nat.double(c2), Nat.double(c3)), N.double_add(c2, c3)))

def lv.mul3_1_3(+s1: Nat, +s2: Nat, +s3: Nat) ->
  {Nat.mul(3n, 1n+Nat.add(s1, Nat.add(s2, s3))) == 3n+Nat.add(Nat.mul(3n, s1), Nat.add(Nat.mul(3n, s2), Nat.mul(3n, s3))) : Nat}:
  Equal.trans(Nat, Nat.mul(3n, 1n+Nat.add(s1, Nat.add(s2, s3))), 3n+Nat.mul(3n, Nat.add(s1, Nat.add(s2, s3))),
    3n+Nat.add(Nat.mul(3n, s1), Nat.add(Nat.mul(3n, s2), Nat.mul(3n, s3))),
    lv.mul3_succ(Nat.add(s1, Nat.add(s2, s3))),
    Equal.cong(Nat, Nat, w => 3n+w, Nat.mul(3n, Nat.add(s1, Nat.add(s2, s3))),
      Nat.add(Nat.mul(3n, s1), Nat.add(Nat.mul(3n, s2), Nat.mul(3n, s3))),
      Equal.trans(Nat, Nat.mul(3n, Nat.add(s1, Nat.add(s2, s3))), Nat.add(Nat.mul(3n, s1), Nat.mul(3n, Nat.add(s2, s3))),
        Nat.add(Nat.mul(3n, s1), Nat.add(Nat.mul(3n, s2), Nat.mul(3n, s3))),
        lv.mul3_add(s1, Nat.add(s2, s3)),
        Equal.cong(Nat, Nat, w => Nat.add(Nat.mul(3n, s1), w), Nat.mul(3n, Nat.add(s2, s3)), Nat.add(Nat.mul(3n, s2), Nat.mul(3n, s3)),
          lv.mul3_add(s2, s3)))))

def lv.bound_3(+c1: Nat, +c2: Nat, +c3: Nat, +s1: Nat, +s2: Nat, +s3: Nat,
  h1: N.Le(1n+Nat.double(c1), Nat.mul(3n, s1)),
  h2: N.Le(1n+Nat.double(c2), Nat.mul(3n, s2)),
  h3: N.Le(1n+Nat.double(c3), Nat.mul(3n, s3))) ->
  N.Le(1n+Nat.double(2n+Nat.add(c1, Nat.add(c2, c3))), Nat.mul(3n, 1n+Nat.add(s1, Nat.add(s2, s3)))):
  +eL = Equal.trans(Nat, 5n+Nat.double(Nat.add(c1, Nat.add(c2, c3))),
    5n+Nat.add(Nat.double(c1), Nat.add(Nat.double(c2), Nat.double(c3))),
    2n+Nat.add(1n+Nat.double(c1), Nat.add(1n+Nat.double(c2), 1n+Nat.double(c3))),
    Equal.cong(Nat, Nat, w => 5n+w, Nat.double(Nat.add(c1, Nat.add(c2, c3))),
      Nat.add(Nat.double(c1), Nat.add(Nat.double(c2), Nat.double(c3))), lv.dbl_3(c1, c2, c3)),
    Equal.cong(Nat, Nat, w => 2n+w, 3n+Nat.add(Nat.double(c1), Nat.add(Nat.double(c2), Nat.double(c3))),
      Nat.add(1n+Nat.double(c1), Nat.add(1n+Nat.double(c2), 1n+Nat.double(c3))),
      lv.add_1_1_1(Nat.double(c1), Nat.double(c2), Nat.double(c3))))
  +hsum = N.add_mono(1n+Nat.double(c1), Nat.mul(3n, s1),
    Nat.add(1n+Nat.double(c2), 1n+Nat.double(c3)), Nat.add(Nat.mul(3n, s2), Nat.mul(3n, s3)),
    h1, N.add_mono(1n+Nat.double(c2), Nat.mul(3n, s2), 1n+Nat.double(c3), Nat.mul(3n, s3), h2, h3))
  +R3 = Nat.add(Nat.mul(3n, s1), Nat.add(Nat.mul(3n, s2), Nat.mul(3n, s3)))
  N.le_rw_l(2n+Nat.add(1n+Nat.double(c1), Nat.add(1n+Nat.double(c2), 1n+Nat.double(c3))),
    5n+Nat.double(Nat.add(c1, Nat.add(c2, c3))), Nat.mul(3n, 1n+Nat.add(s1, Nat.add(s2, s3))),
    Equal.sym(Nat, 5n+Nat.double(Nat.add(c1, Nat.add(c2, c3))),
      2n+Nat.add(1n+Nat.double(c1), Nat.add(1n+Nat.double(c2), 1n+Nat.double(c3))), eL),
    N.le_rw_r(2n+Nat.add(1n+Nat.double(c1), Nat.add(1n+Nat.double(c2), 1n+Nat.double(c3))),
      3n+R3, Nat.mul(3n, 1n+Nat.add(s1, Nat.add(s2, s3))),
      Equal.sym(Nat, Nat.mul(3n, 1n+Nat.add(s1, Nat.add(s2, s3))), 3n+R3, lv.mul3_1_3(s1, s2, s3)),
      N.le_trans(2n+Nat.add(1n+Nat.double(c1), Nat.add(1n+Nat.double(c2), 1n+Nat.double(c3))),
        2n+R3, 3n+R3, hsum, N.le_add_l(1n, 2n+R3))))

def lv.bound_frame2(+ct: Nat, +ca: Nat, +cb: Nat, +st: Nat, +sa: Nat, +sb: Nat,
  ht: N.Le(1n+Nat.double(ct), Nat.mul(3n, st)),
  ha: N.Le(1n+Nat.double(ca), Nat.mul(3n, sa)),
  hb: N.Le(1n+Nat.double(cb), Nat.mul(3n, sb))) ->
  N.Le(1n+Nat.double(Nat.add(ct, 1n+Nat.add(ca, cb))), Nat.mul(3n, 1n+Nat.add(st, Nat.add(sa, sb)))):
  +e1 = Equal.trans(Nat, Nat.add(ct, 1n+Nat.add(ca, cb)), 1n+Nat.add(ct, Nat.add(ca, cb)), 1n+Nat.add(ct, Nat.add(ca, cb)),
    N.add_succ_r(ct, Nat.add(ca, cb)), {==})
  +eL = Equal.trans(Nat, 1n+Nat.double(Nat.add(ct, 1n+Nat.add(ca, cb))), 3n+Nat.double(Nat.add(ct, Nat.add(ca, cb))),
    Nat.add(1n+Nat.double(ct), Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb))),
    Equal.cong(Nat, Nat, w => 1n+Nat.double(w), Nat.add(ct, 1n+Nat.add(ca, cb)), 1n+Nat.add(ct, Nat.add(ca, cb)), e1),
    Equal.trans(Nat, 3n+Nat.double(Nat.add(ct, Nat.add(ca, cb))),
      3n+Nat.add(Nat.double(ct), Nat.add(Nat.double(ca), Nat.double(cb))),
      Nat.add(1n+Nat.double(ct), Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb))),
      Equal.cong(Nat, Nat, w => 3n+w, Nat.double(Nat.add(ct, Nat.add(ca, cb))),
        Nat.add(Nat.double(ct), Nat.add(Nat.double(ca), Nat.double(cb))), lv.dbl_3(ct, ca, cb)),
      lv.add_1_1_1(Nat.double(ct), Nat.double(ca), Nat.double(cb))))
  +hsum = N.add_mono(1n+Nat.double(ct), Nat.mul(3n, st),
    Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb)), Nat.add(Nat.mul(3n, sa), Nat.mul(3n, sb)),
    ht, N.add_mono(1n+Nat.double(ca), Nat.mul(3n, sa), 1n+Nat.double(cb), Nat.mul(3n, sb), ha, hb))
  +R3 = Nat.add(Nat.mul(3n, st), Nat.add(Nat.mul(3n, sa), Nat.mul(3n, sb)))
  N.le_rw_l(Nat.add(1n+Nat.double(ct), Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb))),
    1n+Nat.double(Nat.add(ct, 1n+Nat.add(ca, cb))), Nat.mul(3n, 1n+Nat.add(st, Nat.add(sa, sb))),
    Equal.sym(Nat, 1n+Nat.double(Nat.add(ct, 1n+Nat.add(ca, cb))),
      Nat.add(1n+Nat.double(ct), Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb))), eL),
    N.le_rw_r(Nat.add(1n+Nat.double(ct), Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb))),
      3n+R3, Nat.mul(3n, 1n+Nat.add(st, Nat.add(sa, sb))),
      Equal.sym(Nat, Nat.mul(3n, 1n+Nat.add(st, Nat.add(sa, sb))), 3n+R3, lv.mul3_1_3(st, sa, sb)),
      N.le_trans(Nat.add(1n+Nat.double(ct), Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb))),
        R3, 3n+R3, hsum, N.le_add_l(3n, R3))))

def lv.half_dbl(k: Nat, +n: Nat, h: N.Le(Nat.double(k), n)) -> N.Le(k, Me.Half(n)):
  match k:
    case 0n:
      N.le_zero(Me.Half(n))
    case 1n+(+p):
      match n:
        case 0n:
          Empty.absurd(N.Le(1n+p, 0n), h)
        case 1n:
          Empty.absurd(N.Le(1n+p, 0n), h)
        case 2n+(+q):
          lv.half_dbl(p, q, h)

def lv.con_size_ge(+h: Bk.Term, +tl: Bk.Term) ->
  N.Le(1n+Nat.add(Pg.Term.size(h), Pg.Term.size(tl)), Pg.Term.size(Hp.V.con(h, tl))):
  +sh = Pg.Term.size(h)
  +stl = Pg.Term.size(tl)
  +h1 = N.add_mono(sh, sh, stl, 1n+Nat.add(stl, 1n), N.le_refl(sh), N.le_succ(stl, Nat.add(stl, 1n), N.le_add_r(stl, 1n)))
  N.le_trans(1n+Nat.add(sh, stl), 1n+Nat.add(sh, 1n+Nat.add(stl, 1n)), 3n+Nat.add(sh, 1n+Nat.add(stl, 1n)),
    h1, N.le_add_l(2n, 1n+Nat.add(sh, 1n+Nat.add(stl, 1n))))

def lv.kid.ok(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +u: Bk.Term, +a: Bk.Term,
  +e: {Hp.V.tm(1n+f, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>},
  +etg: {Hp.Tg(m, c) == Hp.V.tag(u) : U32},
  hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), Hp.V.bit(k))) == False{} : Bool},
  hd: {Bool.not(U32.is_eq(Hp.V.tag(u), Mc.T.con())) && Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.V.tag(u))) == True{} : Bool},
  ek: {Hp.V.kid(u, k) == Some{a} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{a} : Maybe<&2, Bk.Term>}:
  +hk2 = {(%Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(u), etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hk) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool}}
  +hd2 = {(%Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(u), etg) :
    {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(_)) == True{} : Bool}; hd) :
    {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}}
  Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))),
    Hp.V.kid(u, k), Some{a}, Hp.view.kid(f, x, m, c, d, k, u, e, hk2, hd2), ek)

def lv.vcells.rw_tag(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +u: Bk.Term, +tag: U32,
  +e: {Hp.V.tm(1n+f, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>},
  +etg: {Hp.Tg(m, c) == tag : U32},
  h: N.Le(1n+Nat.double(1n+List.length(&2, U32, Hp.V.app(U32.and(Hs.Tbl.mask(tag), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    Hp.V.app(U32.and(Hs.Tbl.mask(tag), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])))), Nat.mul(3n, Pg.Term.size(u)))) ->
  N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u))):
  +hnb = lv.vcells.nb(x, m, c, d, u, Hp.view.chk(1n+f, x, m, c, d, u, e))
  +emk = lv.vcells.mask_eq_tag(m, c, tag, hnb, etg)
  %Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(tag), emk) :
    N.Le(1n+Nat.double(1n+List.length(&2, U32, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])))), Nat.mul(3n, Pg.Term.size(u)))
  h

def lv.vcells.len1(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +a: Bk.Term,
  h1: N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)))), Nat.mul(3n, Pg.Term.size(a)))) ->
  N.Le(1n+Nat.double(1n+List.length(&2, U32, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), []))), Nat.mul(3n, 1n+Pg.Term.size(a))):
  +xs = Hp.V.cells(f, m, Hp.Fd(2n, m, c))
  %Equal.sym(List<&2, U32>, List.append(&2, U32, xs, []), xs, lv.app_nil(U32, xs)) :
    N.Le(1n+Nat.double(1n+List.length(&2, U32, _)), Nat.mul(3n, 1n+Pg.Term.size(a)))
  lv.bound_1(List.length(&2, U32, xs), Pg.Term.size(a), h1)

def lv.vcells.len2(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +a: Bk.Term, +b: Bk.Term,
  h1: N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)))), Nat.mul(3n, Pg.Term.size(a))),
  h2: N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)))), Nat.mul(3n, Pg.Term.size(b)))) ->
  N.Le(1n+Nat.double(1n+List.length(&2, U32, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])))), Nat.mul(3n, 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))):
  +xs1 = Hp.V.cells(f, m, Hp.Fd(2n, m, c))
  +xs2 = Hp.V.cells(f, m, Hp.Fd(3n, m, c))
  %Equal.sym(List<&2, U32>, List.append(&2, U32, xs2, []), xs2, lv.app_nil(U32, xs2)) :
    N.Le(1n+Nat.double(1n+List.length(&2, U32, List.append(&2, U32, xs1, _))), Nat.mul(3n, 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b))))
  %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, xs1, xs2)), Nat.add(List.length(&2, U32, xs1), List.length(&2, U32, xs2)),
    lv.len_app(U32, xs1, xs2)) : N.Le(1n+Nat.double(1n+_), Nat.mul(3n, 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b))))
  lv.bound_2(List.length(&2, U32, xs1), List.length(&2, U32, xs2), Pg.Term.size(a), Pg.Term.size(b), h1, h2)

def lv.aux_cells_len(+f2: Nat, +m: Cr.Cir.Cells, +p: U32, +tg: U32,
  +hmk: {Hp.V.mask(m, p) == 3 : U32}) ->
  {List.length(&2, U32, Hp.V.cells(1n+f2, m, p)) ==
    1n+Nat.add(List.length(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p))), List.length(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)))) : Nat}:
  +xs1 = Hp.V.cells(f2, m, Hp.Fd(2n, m, p))
  +xs2 = Hp.V.cells(f2, m, Hp.Fd(3n, m, p))
  %Equal.sym(U32, Hp.V.mask(m, p), 3, hmk) :
    {1n+List.length(&2, U32, Hp.V.app(U32.and(_, 1), xs1, Hp.V.app(U32.and(_, 2), xs2, []))) ==
      1n+Nat.add(List.length(&2, U32, xs1), List.length(&2, U32, xs2)) : Nat}
  %Equal.sym(List<&2, U32>, List.append(&2, U32, xs2, []), xs2, lv.app_nil(U32, xs2)) :
    {1n+List.length(&2, U32, List.append(&2, U32, xs1, _)) == 1n+Nat.add(List.length(&2, U32, xs1), List.length(&2, U32, xs2)) : Nat}
  Equal.cong(Nat, Nat, w => 1n+w, List.length(&2, U32, List.append(&2, U32, xs1, xs2)),
    Nat.add(List.length(&2, U32, xs1), List.length(&2, U32, xs2)), lv.len_app(U32, xs1, xs2))

def lv.vcells.mat.of(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term,
  +e: {Hp.V.tm(2n+f2, x, m, c, d) == Some{Bk.Term.Mat{k, a, b}} : Maybe<&2, Bk.Term>},
  +etg: {Hp.Tg(m, c) == 14 : U32},
  aux: Pair({Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Mc.T.pair()) == True{} : Bool},
    Pair({Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Mc.T.pair(), 2n))) == Some{a} : Maybe<&2, Bk.Term>},
      {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Some{b} : Maybe<&2, Bk.Term>})),
  ih1: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Mc.T.pair(), 2n))) == Some{a} : Maybe<&2, Bk.Term>} ->
    N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c))))), Nat.mul(3n, Pg.Term.size(a))),
  ih2: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Some{b} : Maybe<&2, Bk.Term>} ->
    N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c))))), Nat.mul(3n, Pg.Term.size(b)))) ->
  N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(2n+f2, m, c))), Nat.mul(3n, Pg.Term.size(Bk.Term.Mat{k, a, b}))):
  (hchk, r1) = aux
  (ea, eb) = r1
  +u0 = {Bk.Term.Mat{k, a, b} : Bk.Term}
  +p = Hp.Fd(3n, m, c)
  +ep_mk = lv.aux.mask_eq(m, p, Mc.T.pair(), hchk)
  +elen_p = lv.aux_cells_len(f2, m, p, Mc.T.pair(), ep_mk)
  +h1 = ih1(ea)
  +h2 = ih2(eb)
  +xp = Hp.V.cells(1n+f2, m, p)
  +xa = Hp.V.cells(f2, m, Hp.Fd(2n, m, p))
  +xb = Hp.V.cells(f2, m, Hp.Fd(3n, m, p))
  lv.vcells.rw_tag(1n+f2, x, m, c, d, u0, 14, e, etg,
    (%Equal.sym(List<&2, U32>, List.append(&2, U32, xp, []), xp, lv.app_nil(U32, xp)) :
      N.Le(1n+Nat.double(1n+List.length(&2, U32, _)), Nat.mul(3n, Pg.Term.size(u0)));
    %Equal.sym(Nat, List.length(&2, U32, xp), 1n+Nat.add(List.length(&2, U32, xa), List.length(&2, U32, xb)), elen_p) :
      N.Le(1n+Nat.double(1n+_), Nat.mul(3n, Pg.Term.size(u0)));
    lv.bound_mat(List.length(&2, U32, xa), List.length(&2, U32, xb), Pg.Term.size(a), Pg.Term.size(b), h1, h2)))

def lv.vcells.aux3.of(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +u0: Bk.Term, +tag: U32, +atg: U32,
  +a: Bk.Term, +b: Bk.Term, +t3: Bk.Term,
  +e: {Hp.V.tm(2n+f2, x, m, c, d) == Some{u0} : Maybe<&2, Bk.Term>},
  +etg: {Hp.Tg(m, c) == tag : U32},
  +etg_u: {Hp.V.tag(u0) == tag : U32},
  +eatg: {Hp.V.aux.tag(u0) == atg : U32},
  +emk_t: {Hs.Tbl.mask(tag) == 3 : U32},
  +emk_a: {Hs.Tbl.mask(atg) == 3 : U32},
  +hncon: {U32.is_eq(tag, Mc.T.con()) == False{} : Bool},
  +ek2: {Hp.V.kid(u0, 2n) == Some{a} : Maybe<&2, Bk.Term>},
  +ea_u: {Hp.V.aux.a(u0) == Some{b} : Maybe<&2, Bk.Term>},
  +eb_u: {Hp.V.aux.b(u0) == Some{t3} : Maybe<&2, Bk.Term>},
  +esz: {Pg.Term.size(u0) == 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(t3))) : Nat},
  aux: Pair({Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(u0)) == True{} : Bool},
    Pair({Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(u0), 2n))) == Hp.V.aux.a(u0) : Maybe<&2, Bk.Term>},
      {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(u0) : Maybe<&2, Bk.Term>})),
  ih1: {Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Some{a} : Maybe<&2, Bk.Term>} ->
    N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)))), Nat.mul(3n, Pg.Term.size(a))),
  ih2: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(u0), 2n))) == Some{b} : Maybe<&2, Bk.Term>} ->
    N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c))))), Nat.mul(3n, Pg.Term.size(b))),
  ih3: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Some{t3} : Maybe<&2, Bk.Term>} ->
    N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c))))), Nat.mul(3n, Pg.Term.size(t3)))) ->
  N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(2n+f2, m, c))), Nat.mul(3n, Pg.Term.size(u0))):
  (hchk0, r1) = aux
  (eb0, et30) = r1
  +hk2 = {(%Equal.sym(U32, Hs.Tbl.mask(tag), 3, emk_t) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; {==}) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(tag), 1)) == False{} : Bool}}
  +hk2_u = {(%Equal.sym(U32, Hp.V.tag(u0), tag, etg_u) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hk2) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(u0)), Hp.V.bit(2n))) == False{} : Bool}}
  +hd2 = {(%Equal.sym(U32, Hp.V.tag(u0), tag, etg_u) : {Bool.not(U32.is_eq(_, Mc.T.con())) && True{} == True{} : Bool};
    K.bool.and_i(Bool.not(U32.is_eq(tag, Mc.T.con())), True{}, K.bool.not_f(U32.is_eq(tag, Mc.T.con()), hncon), {==})) :
    {Bool.not(U32.is_eq(Hp.V.tag(u0), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.V.tag(u0))) == True{} : Bool}}
  +etg_u2 = Equal.trans(U32, Hp.Tg(m, c), tag, Hp.V.tag(u0), etg, Equal.sym(U32, Hp.V.tag(u0), tag, etg_u))
  +ea2 = lv.kid.ok(1n+f2, x, m, c, d, 2n, u0, a, e, etg_u2, hk2_u, hd2, ek2)
  +p = Hp.Fd(3n, m, c)
  +hchk = {(%eatg : {Hp.V.aux.chk(m, p, _) == True{} : Bool}; hchk0) : {Hp.V.aux.chk(m, p, atg) == True{} : Bool}}
  +eb = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(u0), 2n))),
    Hp.V.aux.a(u0), Some{b}, eb0, ea_u)
  +et3 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d), Hp.V.aux.b(u0), Some{t3}, et30, eb_u)
  +ep_mk = Equal.trans(U32, Hp.V.mask(m, p), Hs.Tbl.mask(atg), 3, lv.aux.mask_eq(m, p, atg, hchk), emk_a)
  +elen_p = lv.aux_cells_len(f2, m, p, atg, ep_mk)
  +h1 = ih1(ea2)
  +h2 = ih2(eb)
  +h3 = ih3(et3)
  +xa = Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c))
  +xp = Hp.V.cells(1n+f2, m, p)
  +xb = Hp.V.cells(f2, m, Hp.Fd(2n, m, p))
  +xc = Hp.V.cells(f2, m, Hp.Fd(3n, m, p))
  +hbnd = lv.bound_3(List.length(&2, U32, xa), List.length(&2, U32, xb), List.length(&2, U32, xc),
    Pg.Term.size(a), Pg.Term.size(b), Pg.Term.size(t3), h1, h2, h3)
  +hlen_app = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, xa, xp)),
    Nat.add(List.length(&2, U32, xa), List.length(&2, U32, xp)),
    1n+Nat.add(List.length(&2, U32, xa), Nat.add(List.length(&2, U32, xb), List.length(&2, U32, xc))),
    lv.len_app(U32, xa, xp),
    Equal.trans(Nat, Nat.add(List.length(&2, U32, xa), List.length(&2, U32, xp)),
      Nat.add(List.length(&2, U32, xa), 1n+Nat.add(List.length(&2, U32, xb), List.length(&2, U32, xc))),
      1n+Nat.add(List.length(&2, U32, xa), Nat.add(List.length(&2, U32, xb), List.length(&2, U32, xc))),
      Equal.cong(Nat, Nat, w => Nat.add(List.length(&2, U32, xa), w), List.length(&2, U32, xp),
        1n+Nat.add(List.length(&2, U32, xb), List.length(&2, U32, xc)), elen_p),
      N.add_succ_r(List.length(&2, U32, xa), Nat.add(List.length(&2, U32, xb), List.length(&2, U32, xc)))))
  lv.vcells.rw_tag(1n+f2, x, m, c, d, u0, tag, e, etg,
    (%Equal.sym(U32, Hs.Tbl.mask(tag), 3, emk_t) :
      N.Le(1n+Nat.double(1n+List.length(&2, U32, Hp.V.app(U32.and(_, 1), xa, Hp.V.app(U32.and(_, 2), xp, [])))), Nat.mul(3n, Pg.Term.size(u0)));
    %Equal.sym(List<&2, U32>, List.append(&2, U32, xp, []), xp, lv.app_nil(U32, xp)) :
      N.Le(1n+Nat.double(1n+List.length(&2, U32, List.append(&2, U32, xa, _))), Nat.mul(3n, Pg.Term.size(u0)));
    %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, xa, xp)),
      1n+Nat.add(List.length(&2, U32, xa), Nat.add(List.length(&2, U32, xb), List.length(&2, U32, xc))), hlen_app) :
      N.Le(1n+Nat.double(1n+_), Nat.mul(3n, Pg.Term.size(u0)));
    %Equal.sym(Nat, Pg.Term.size(u0), 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(t3))), esz) :
      N.Le(1n+Nat.double(2n+Nat.add(List.length(&2, U32, xa), Nat.add(List.length(&2, U32, xb), List.length(&2, U32, xc)))), Nat.mul(3n, _));
    hbnd))

def lv.or_elim(-A: Type, -B: Type, -G: Type, r: Or(A, B), fl: A -> G, fr: B -> G) -> G:
  match r:
    case Inl{a}:
      fl(a)
    case Inr{b}:
      fr(b)

def lv.or_elim_d(-A: Data, -B: Data, -G: Type, r: Or(A, B), fl: @+a: A -> G, fr: @+b: B -> G) -> G:
  match r:
    case Inl{+a}:
      fl(a)
    case Inr{+b}:
      fr(b)

def lv.cmp_step(c: Cmp, +tg: U32, +k: U32, +kn: Nat, ek: {U32.to_nat(k) == kn : Nat},
  r: N.Rel(c, U32.to_nat(tg), U32.to_nat(k)),
  hge: N.Le(kn, U32.to_nat(tg))) ->
  Or({tg == k : U32}, N.Le(1n+kn, U32.to_nat(tg))):
  match c:
    case LT{}:
      +bad = N.le_trans(1n+U32.to_nat(tg), U32.to_nat(k), U32.to_nat(tg), r,
        N.le_rw_l(kn, U32.to_nat(k), U32.to_nat(tg), Equal.sym(Nat, U32.to_nat(k), kn, ek), hge))
      Empty.absurd(Or({tg == k : U32}, N.Le(1n+kn, U32.to_nat(tg))), N.not_succ_le(U32.to_nat(tg), bad))
    case EQ{}:
      Inl{cf.u32_nat_eq(tg, k, r)}
    case GT{}:
      Inr{N.le_rw_l(1n+U32.to_nat(k), 1n+kn, U32.to_nat(tg), Equal.cong(Nat, Nat, w => 1n+w, U32.to_nat(k), kn, ek), r)}

def lv.tup_con.of(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +u0: Bk.Term,
  +e: {Hp.V.tm(1n+f, x, m, c, d) == Some{u0} : Maybe<&2, Bk.Term>},
  +e22: {Hp.Tg(m, c) == 22 : U32},
  vc: &h:Bk.Term -> &tl:Bk.Term ->
    Pair({u0 == Hp.V.con(h, tl) : Bk.Term},
      Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{h} : Maybe<&2, Bk.Term>},
        {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})),
  ih1: @+u2: Bk.Term -> {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{u2} : Maybe<&2, Bk.Term>} ->
    N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)))), Nat.mul(3n, Pg.Term.size(u2))),
  ih2: @+u2: Bk.Term -> {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{u2} : Maybe<&2, Bk.Term>} ->
    N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)))), Nat.mul(3n, Pg.Term.size(u2)))) ->
  N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))):
  (+hd, r1) = vc
  (+tl, r2) = r1
  (eu, r3) = r2
  (eh, etl) = r3
  +hh = ih1(hd, eh)
  +htl = ih2(tl, etl)
  +hcon = lv.vcells.len2(f, m, c, hd, tl, hh, htl)
  +hge = N.mul_mono_r(3n, 1n+Nat.add(Pg.Term.size(hd), Pg.Term.size(tl)), Pg.Term.size(Hp.V.con(hd, tl)),
    lv.con_size_ge(hd, tl))
  +hu = N.le_rw_r(1n+Nat.double(1n+List.length(&2, U32, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])))),
    Nat.mul(3n, Pg.Term.size(Hp.V.con(hd, tl))), Nat.mul(3n, Pg.Term.size(u0)),
    Equal.cong(Bk.Term, Nat, w => Nat.mul(3n, Pg.Term.size(w)), Hp.V.con(hd, tl), u0,
      Equal.sym(Bk.Term, u0, Hp.V.con(hd, tl), eu)),
    N.le_trans(1n+Nat.double(1n+List.length(&2, U32, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])))),
      Nat.mul(3n, 1n+Nat.add(Pg.Term.size(hd), Pg.Term.size(tl))), Nat.mul(3n, Pg.Term.size(Hp.V.con(hd, tl))),
      hcon, hge))
  lv.vcells.rw_tag(f, x, m, c, d, u0, 22, e, e22, hu)

def lv.tup_compact(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +u0: Bk.Term,
  +e: {Hp.V.tm(1n+f, x, m, c, d) == Some{u0} : Maybe<&2, Bk.Term>},
  +hsz: N.Le(1n, Pg.Term.size(u0)),
  +hlo: N.Le(19n, U32.to_nat(Hp.Tg(m, c))),
  +hhi: N.Le(U32.to_nat(Hp.Tg(m, c)), 22n)) ->
  Or(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))), {Hp.Tg(m, c) == 22 : U32}):
  +tg = Hp.Tg(m, c)
  lv.or_elim({tg == 19 : U32}, N.Le(20n, U32.to_nat(tg)),
    Or(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))), {tg == 22 : U32}),
    lv.cmp_step(U32.cmp(tg, 19), tg, 19, 19n, {==}, N.U32.rel(tg, 19), hlo),
    e19 => Inl{lv.vcells.rw_tag(f, x, m, c, d, u0, 19, e, e19, lv.bound_leaf(Pg.Term.size(u0), hsz))},
    h20 => lv.or_elim({tg == 20 : U32}, N.Le(21n, U32.to_nat(tg)),
      Or(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))), {tg == 22 : U32}),
      lv.cmp_step(U32.cmp(tg, 20), tg, 20, 20n, {==}, N.U32.rel(tg, 20), h20),
      e20 => Inl{lv.vcells.rw_tag(f, x, m, c, d, u0, 20, e, e20, lv.bound_leaf(Pg.Term.size(u0), hsz))},
      h21 => lv.or_elim({tg == 21 : U32}, N.Le(22n, U32.to_nat(tg)),
        Or(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))), {tg == 22 : U32}),
        lv.cmp_step(U32.cmp(tg, 21), tg, 21, 21n, {==}, N.U32.rel(tg, 21), h21),
        e21 => Inl{lv.vcells.rw_tag(f, x, m, c, d, u0, 21, e, e21, lv.bound_leaf(Pg.Term.size(u0), hsz))},
        h22 => lv.or_elim({tg == 22 : U32}, N.Le(23n, U32.to_nat(tg)),
          Or(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))), {tg == 22 : U32}),
          lv.cmp_step(U32.cmp(tg, 22), tg, 22, 22n, {==}, N.U32.rel(tg, 22), h22),
          e22 => Inr{e22},
          h23 => Empty.absurd(Or(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))), {tg == 22 : U32}),
            N.not_succ_le(22n, N.le_trans(23n, U32.to_nat(tg), 22n, h23, hhi)))))))

def lv.tup_classify.if(b: Bool, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan, +a: Bk.Term, +b0: Bk.Term,
  +e: {Hp.V.tm(1n+f, x, m, c, d) == Some{Bk.Term.Tup{q, a, b0}} : Maybe<&2, Bk.Term>},
  +eb: {U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22) == b : Bool},
  +etg0: {Bool.pick(U32, b, 10, Hp.Tg(m, c)) == 10 : U32}) ->
  Or(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(Bk.Term.Tup{q, a, b0}))),
    Or({Hp.Tg(m, c) == 10 : U32}, {Hp.Tg(m, c) == 22 : U32})):
  match b:
    case False{}:
      Inr{Inl{etg0}}
    case True{}:
      +u0 = {Bk.Term.Tup{q, a, b0} : Bk.Term}
      +hlo = Z.le.of(19, Hp.Tg(m, c), K.bool.and_l(U32.is_le(19, Hp.Tg(m, c)), U32.is_le(Hp.Tg(m, c), 22), eb))
      +hhi = Z.le.of(Hp.Tg(m, c), 22, K.bool.and_r(U32.is_le(19, Hp.Tg(m, c)), U32.is_le(Hp.Tg(m, c), 22), eb))
      lv.or_elim(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))),
        {Hp.Tg(m, c) == 22 : U32},
        Or(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))),
          Or({Hp.Tg(m, c) == 10 : U32}, {Hp.Tg(m, c) == 22 : U32})),
        lv.tup_compact(f, x, m, c, d, u0, e, N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b0))), hlo, hhi),
        bnd => Inl{bnd},
        e22 => Inr{Inr{e22}})

def lv.vcells.len(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, u: Bk.Term,
  +e: {Hp.V.tm(g, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>}) ->
  N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(g, m, c))), Nat.mul(3n, Pg.Term.size(u))):
  match g u:
    case 0n _:
      Empty.absurd(N.Le(1n, Nat.mul(3n, Pg.Term.size(u))), lv.mb_tm_ne(u, e))
    case 1n+(+f) Bk.Term.Var{+k}:
      +u0 = {Bk.Term.Var{k} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 0, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 0, e, etg, Unit{})
    case 1n+(+f) Bk.Term.Ref{+k}:
      +u0 = {Bk.Term.Ref{k} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 1, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 1, e, etg, Unit{})
    case 1n+(+f) Bk.Term.Ann{+a, +b}:
      +u0 = {Bk.Term.Ann{a, b} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 2, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 2, e, etg, lv.vcells.len2(f, m, c, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg, {==}, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, etg, {==}, {==}, {==}))))
    case 1n+(+f) Bk.Term.Let{+q, +a, +b}:
      +u0 = {Bk.Term.Let{q, a, b} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 3, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 3, e, etg, lv.vcells.len2(f, m, c, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg, {==}, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, etg, {==}, {==}, {==}))))
    case 1n+(+f) Bk.Term.Typ{+a}:
      +u0 = {Bk.Term.Typ{a} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 4, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 4, e, etg, lv.vcells.len1(f, m, c, a,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg, {==}, {==}, {==}))))
    case 1n+(+f) Bk.Term.Min{+a, +b}:
      +u0 = {Bk.Term.Min{a, b} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 5, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 5, e, etg, lv.vcells.len2(f, m, c, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg, {==}, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, etg, {==}, {==}, {==}))))
    case 1n+(+f) Bk.Term.All{+q, +a, +b}:
      +u0 = {Bk.Term.All{q, a, b} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 6, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 6, e, etg, lv.vcells.len2(f, m, c, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg, {==}, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, etg, {==}, {==}, {==}))))
    case 1n+(+f) Bk.Term.Lam{+q, +a}:
      +u0 = {Bk.Term.Lam{q, a} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 7, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 7, e, etg, lv.vcells.len1(f, m, c, a,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg, {==}, {==}, {==}))))
    case 1n+(+f) Bk.Term.App{+q, +a, +b}:
      +u0 = {Bk.Term.App{q, a, b} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 8, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 8, e, etg, lv.vcells.len2(f, m, c, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg, {==}, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, etg, {==}, {==}, {==}))))
    case 1n+(+f) Bk.Term.Sig{+q, +a, +b}:
      +u0 = {Bk.Term.Sig{q, a, b} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 9, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 9, e, etg, lv.vcells.len2(f, m, c, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg, {==}, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, etg, {==}, {==}, {==}))))
    case 1n+(+f) Bk.Term.Tup{+q, +a, +b}:
      +u0 = {Bk.Term.Tup{q, a, b} : Bk.Term}
      lv.or_elim(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))),
        Or({Hp.Tg(m, c) == 10 : U32}, {Hp.Tg(m, c) == 22 : U32}),
        N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))),
        lv.tup_classify.if(U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22), f, x, m, c, d, q, a, b, e, {==},
          Hp.view.tag(1n+f, x, m, c, d, u0, e)),
        bnd => bnd,
        r => lv.or_elim_d({Hp.Tg(m, c) == 10 : U32}, {Hp.Tg(m, c) == 22 : U32},
          N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n+f, m, c))), Nat.mul(3n, Pg.Term.size(u0))), r,
          etg0 => lv.vcells.rw_tag(f, x, m, c, d, u0, 10, e, etg0, lv.vcells.len2(f, m, c, a, b,
            lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg0, {==}, {==}, {==})),
            lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, etg0, {==}, {==}, {==})))),
          e22 => lv.tup_con.of(f, x, m, c, d, u0, e, e22, Hp.view.con(f, x, m, c, d, u0, e, e22),
            u2 => e2 => lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), d, u2, e2),
            u2 => e2 => lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), d, u2, e2))))
    case 1n+(+f) Bk.Term.Prj{+a}:
      +u0 = {Bk.Term.Prj{a} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 11, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 11, e, etg, lv.vcells.len1(f, m, c, a,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, etg, {==}, {==}, {==}))))
    case 1n+(+f) Bk.Term.Enu{+ks}:
      +u0 = {Bk.Term.Enu{ks} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 12, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 12, e, etg, Unit{})
    case 1n+(+f) Bk.Term.Lab{+k}:
      +u0 = {Bk.Term.Lab{k} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 13, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 13, e, etg, Unit{})
    case 1n Bk.Term.Mat{+k, +a, +b}:
      +u0 = {Bk.Term.Mat{k, a, b} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 14, Hp.view.tag(1n, x, m, c, d, u0, e), {==})
      +ha = {(%Equal.sym(U32, Hp.Tg(m, c), 14, etg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      Empty.absurd(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n, m, c))), Nat.mul(3n, Pg.Term.size(u0))),
        Hp.view.aux_deep(x, m, c, d, u0, e, ha))
    case 2n+(+f2) Bk.Term.Mat{+k, +a, +b}:
      +u0 = {Bk.Term.Mat{k, a, b} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 14, Hp.view.tag(2n+f2, x, m, c, d, u0, e), {==})
      +ha = {(%Equal.sym(U32, Hp.Tg(m, c), 14, etg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      lv.vcells.mat.of(f2, x, m, c, d, k, a, b, e, etg, Hp.view.aux(f2, x, m, c, d, u0, e, ha),
        ea => lv.vcells.len(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Mc.T.pair(), 2n)), a, ea),
        eb => lv.vcells.len(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d, b, eb))
    case 1n+(+f) Bk.Term.Efq{}:
      +u0 = {Bk.Term.Efq{} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 15, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 15, e, etg, Unit{})
    case 1n Bk.Term.Eql{+a, +b, +t3}:
      +u0 = {Bk.Term.Eql{a, b, t3} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 16, Hp.view.tag(1n, x, m, c, d, u0, e), {==})
      +ha = {(%Equal.sym(U32, Hp.Tg(m, c), 16, etg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      Empty.absurd(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n, m, c))), Nat.mul(3n, Pg.Term.size(u0))),
        Hp.view.aux_deep(x, m, c, d, u0, e, ha))
    case 2n+(+f2) Bk.Term.Eql{+a, +b, +t3}:
      +u0 = {Bk.Term.Eql{a, b, t3} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 16, Hp.view.tag(2n+f2, x, m, c, d, u0, e), {==})
      +ha = {(%Equal.sym(U32, Hp.Tg(m, c), 16, etg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      lv.vcells.aux3.of(f2, x, m, c, d, u0, 16, Mc.T.pair(), a, b, t3, e, etg, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
        Hp.view.aux(f2, x, m, c, d, u0, e, ha),
        ea => lv.vcells.len(1n+f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, ea),
        eb => lv.vcells.len(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(u0), 2n)), b, eb),
        et => lv.vcells.len(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d, t3, et))
    case 1n+(+f) Bk.Term.Rfl{}:
      +u0 = {Bk.Term.Rfl{} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 17, Hp.view.tag(1n+f, x, m, c, d, u0, e), {==})
      lv.vcells.rw_tag(f, x, m, c, d, u0, 17, e, etg, Unit{})
    case 1n Bk.Term.Rwt{+a, +b, +t3}:
      +u0 = {Bk.Term.Rwt{a, b, t3} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 18, Hp.view.tag(1n, x, m, c, d, u0, e), {==})
      +ha = {(%Equal.sym(U32, Hp.Tg(m, c), 18, etg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      Empty.absurd(N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(1n, m, c))), Nat.mul(3n, Pg.Term.size(u0))),
        Hp.view.aux_deep(x, m, c, d, u0, e, ha))
    case 2n+(+f2) Bk.Term.Rwt{+a, +b, +t3}:
      +u0 = {Bk.Term.Rwt{a, b, t3} : Bk.Term}
      +etg = lv.tag_direct(Hp.Tg(m, c), 18, Hp.view.tag(2n+f2, x, m, c, d, u0, e), {==})
      +ha = {(%Equal.sym(U32, Hp.Tg(m, c), 18, etg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      lv.vcells.aux3.of(f2, x, m, c, d, u0, 18, Mc.T.rwt_pf(), a, b, t3, e, etg, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
        Hp.view.aux(f2, x, m, c, d, u0, e, ha),
        ea => lv.vcells.len(1n+f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, ea),
        eb => lv.vcells.len(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(u0), 2n)), b, eb),
        et => lv.vcells.len(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d, t3, et))

def lv.bool_and_swap(a: Bool, b: Bool, c: Bool) ->
  {Bool.and(Bool.and(a, b), c) == Bool.and(Bool.and(a, c), b) : Bool}:
  match a b c:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def lv.word_and_swap(n: Nat, a: Word(n), b: Word(n), c: Word(n)) ->
  {Word.and(n, Word.and(n, a, b), c) == Word.and(n, Word.and(n, a, c), b) : Word(n)}:
  match n:
    case 0n:
      match a b c:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b c:
        case WCon{+ah, +at} WCon{+bh, +bt} WCon{+ch, +ct}:
          %Equal.sym(Bool, Bool.and(Bool.and(ah, bh), ch), Bool.and(Bool.and(ah, ch), bh), lv.bool_and_swap(ah, bh, ch)) :
            {WCon{_, Word.and(p, Word.and(p, at, bt), ct)} == WCon{Bool.and(Bool.and(ah, ch), bh), Word.and(p, Word.and(p, at, ct), bt)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{Bool.and(Bool.and(ah, ch), bh), z},
            Word.and(p, Word.and(p, at, bt), ct), Word.and(p, Word.and(p, at, ct), bt), lv.word_and_swap(p, at, bt, ct))

def lv.u32_and_swap(a: U32, b: U32, c: U32) -> {U32.and(U32.and(a, b), c) == U32.and(U32.and(a, c), b) : U32}:
  match a b c:
    case U32{+aw} U32{+bw} U32{+cw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, Word.and(32n, aw, bw), cw), Word.and(32n, Word.and(32n, aw, cw), bw),
        lv.word_and_swap(32n, aw, bw, cw))

def lv.u32_and_zero(+a: U32, +b: U32, +c: U32, hz: {U32.and(a, c) == 0 : U32}) -> {U32.and(U32.and(a, b), c) == 0 : U32}:
  Equal.trans(U32, U32.and(U32.and(a, b), c), U32.and(U32.and(a, c), b), 0, lv.u32_and_swap(a, b, c),
    Equal.trans(U32, U32.and(U32.and(a, c), b), U32.and(0, b), 0,
      Equal.cong(U32, U32, z => U32.and(z, b), U32.and(a, c), 0, hz), Hs.mask.zero_and(b)))

def lv.mask_bit_zero.if(bd: Bool, +m: Cr.Cir.Cells, +c: U32, +tag: U32, +bit: U32,
  etg: {Hp.Tg(m, c) == tag : U32}, hz: {U32.and(Hs.Tbl.mask(tag), bit) == 0 : U32}) ->
  {U32.and(Bool.pick(U32, bd, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
    Hs.Tbl.mask(Hp.Tg(m, c))), bit) == 0 : U32}:
  match bd:
    case False{}:
      %Equal.sym(U32, Hp.Tg(m, c), tag, etg) : {U32.and(Hs.Tbl.mask(_), bit) == 0 : U32}
      hz
    case True{}:
      %Equal.sym(U32, Hp.Tg(m, c), tag, etg) :
        {U32.and(U32.and(Hs.Tbl.mask(_), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), bit) == 0 : U32}
      lv.u32_and_zero(Hs.Tbl.mask(tag), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n)), bit, hz)

def lv.mask_bit_zero(+m: Cr.Cir.Cells, +c: U32, +tag: U32, +bit: U32,
  etg: {Hp.Tg(m, c) == tag : U32}, hz: {U32.and(Hs.Tbl.mask(tag), bit) == 0 : U32}) ->
  {U32.and(Hp.V.mask(m, c), bit) == 0 : U32}:
  lv.mask_bit_zero.if(Hp.Fl(m, c, Mc.F.build()), m, c, tag, bit, etg, hz)

def lv.ptrs_len_if(z1: Bool, z2: Bool, +st: Cr.Cir.State, +c: U32) ->
  N.Le(List.length(&2, U32, Hp.V.cells.ptrs(
    Bool.pick(List<&2, U32>, z1, Bool.pick(List<&2, U32>, z2, [], Con{Hp.Fd(3n, Lg.St.cells(st), c), []}),
      Con{Hp.Fd(2n, Lg.St.cells(st), c), Bool.pick(List<&2, U32>, z2, [], Con{Hp.Fd(3n, Lg.St.cells(st), c), []})}), st)),
    Nat.add(List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))),
      List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))))):
  match z1 z2:
    case True{} True{}:
      +xs2 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))
      +xs3 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))
      N.le_zero(Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3)))
    case True{} False{}:
      +xs2 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))
      +xs3 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))
      %Equal.sym(List<&2, U32>, List.append(&2, U32, xs3, []), xs3, lv.app_nil(U32, xs3)) :
        N.Le(List.length(&2, U32, _), Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3)))
      N.le_add_l(List.length(&2, U32, xs2), List.length(&2, U32, xs3))
    case False{} True{}:
      +xs2 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))
      +xs3 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))
      %Equal.sym(List<&2, U32>, List.append(&2, U32, xs2, []), xs2, lv.app_nil(U32, xs2)) :
        N.Le(List.length(&2, U32, _), Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3)))
      N.le_add_r(List.length(&2, U32, xs2), List.length(&2, U32, xs3))
    case False{} False{}:
      +xs2 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))
      +xs3 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))
      %Equal.sym(List<&2, U32>, List.append(&2, U32, xs3, []), xs3, lv.app_nil(U32, xs3)) :
        N.Le(List.length(&2, U32, List.append(&2, U32, xs2, _)), Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3)))
      %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, xs2, xs3)), Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3)),
        lv.len_app(U32, xs2, xs3)) : N.Le(_, Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3)))
      N.le_refl(Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3)))

def lv.ptrs_len_le(+st: Cr.Cir.State, +c: U32) ->
  N.Le(List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st)),
    Nat.add(List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))),
      List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))))):
  +mk = Hp.V.mask(Lg.St.cells(st), c)
  lv.ptrs_len_if(U32.is_zero(U32.and(mk, 1)), U32.is_zero(U32.and(mk, 2)), st, c)

def lv.ptrs_len1_if(z1: Bool, +st: Cr.Cir.State, +c: U32) ->
  N.Le(List.length(&2, U32, Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, z1, [], Con{Hp.Fd(2n, Lg.St.cells(st), c), []}), st)),
    List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)))):
  match z1:
    case True{}:
      +xs2 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))
      N.le_zero(List.length(&2, U32, xs2))
    case False{}:
      +xs2 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))
      %Equal.sym(List<&2, U32>, List.append(&2, U32, xs2, []), xs2, lv.app_nil(U32, xs2)) :
        N.Le(List.length(&2, U32, _), List.length(&2, U32, xs2))
      N.le_refl(List.length(&2, U32, xs2))

def lv.held_len(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  h: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}) ->
  N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c))), Nat.mul(3n, Pg.Term.size(t))):
  +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), h)
  lv.vcells.len(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d, t, lv.vis_some(Hp.V.at(x, st, c, d), t, hvis))

def lv.frame1(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +tag: U32, +d: Nat, +a: Bk.Term,
  +etg: {Hp.Tg(Lg.St.cells(st), c) == tag : U32},
  hz2: {U32.and(Hs.Tbl.mask(tag), 2) == 0 : U32},
  ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), d, a) == True{} : Bool}) ->
  N.Le(1n+Nat.double(List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))), Nat.mul(3n, Pg.Term.size(a))):
  +m = Lg.St.cells(st)
  +mk = Hp.V.mask(m, c)
  +e2 = lv.mask_bit_zero(m, c, tag, 2, etg, hz2)
  +ha2 = lv.held_len(x, st, Hp.Fd(2n, m, c), d, a, ha)
  +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st))
  +CA = List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)))
  +hP = {(%Equal.sym(U32, U32.and(mk, 2), 0, e2) :
    N.Le(List.length(&2, U32, Hp.V.cells.ptrs(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c),
      Hp.V.opt(_, Hp.Fd(3n, m, c), [])), st)), CA);
    lv.ptrs_len1_if(U32.is_zero(U32.and(mk, 1)), st, c)) : N.Le(P, CA)}
  N.le_trans(1n+Nat.double(P), 1n+Nat.double(CA), Nat.mul(3n, Pg.Term.size(a)), N.double_mono(P, CA, hP), ha2)

def lv.frame1_step(+ct: Nat, +P: Nat, +T: Nat, +A0: Nat,
  ht: N.Le(1n+Nat.double(ct), Nat.mul(3n, T)),
  hp: N.Le(1n+Nat.double(P), Nat.mul(3n, A0))) ->
  N.Le(1n+Nat.double(Nat.add(ct, 1n+P)), Nat.mul(3n, 1n+Nat.add(T, A0))):
  N.le_rw_l(1n+Nat.double(1n+Nat.add(ct, P)), 1n+Nat.double(Nat.add(ct, 1n+P)), Nat.mul(3n, 1n+Nat.add(T, A0)),
    Equal.cong(Nat, Nat, w => 1n+Nat.double(w), 1n+Nat.add(ct, P), Nat.add(ct, 1n+P),
      Equal.sym(Nat, Nat.add(ct, 1n+P), 1n+Nat.add(ct, P), N.add_succ_r(ct, P))),
    lv.bound_2(ct, P, T, A0, ht, hp))

def lv.frame1_swap(+ct: Nat, +P: Nat, +T: Nat, +A0: Nat,
  ht: N.Le(1n+Nat.double(ct), Nat.mul(3n, T)),
  hp: N.Le(1n+Nat.double(P), Nat.mul(3n, A0))) ->
  N.Le(1n+Nat.double(Nat.add(ct, 1n+P)), Nat.mul(3n, 1n+Nat.add(A0, T))):
  N.le_rw_r(1n+Nat.double(Nat.add(ct, 1n+P)), Nat.mul(3n, 1n+Nat.add(T, A0)), Nat.mul(3n, 1n+Nat.add(A0, T)),
    Equal.cong(Nat, Nat, w => Nat.mul(3n, 1n+w), Nat.add(T, A0), Nat.add(A0, T), Z.add.comm(T, A0)),
    lv.frame1_step(ct, P, T, A0, ht, hp))

def lv.frame.kind(kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +t: Bk.Term, +ct: Nat,
  +etg: {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(kind) : U32},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool},
  +ht: N.Le(1n+Nat.double(ct), Nat.mul(3n, Pg.Term.size(t)))) ->
  N.Le(1n+Nat.double(Nat.add(ct, 1n+List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st)))),
    Nat.mul(3n, Pg.Term.size(A.AF.plug(A.AF{kind, q, k, a, b}, t)))):
  match kind:
    case A.FK.arg{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      lv.frame1_step(ct, P, Pg.Term.size(t), Pg.Term.size(a), ht, lv.frame1(x, st, c, 32, 0n, a, etg, {==}, ha))
    case A.FK.val{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      lv.frame1_step(ct, P, Pg.Term.size(t), Pg.Term.size(a), ht, lv.frame1(x, st, c, 33, 0n, a, etg, {==}, ha))
    case A.FK.fun{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      lv.frame1_swap(ct, P, Pg.Term.size(t), Pg.Term.size(a), ht, lv.frame1(x, st, c, 34, 0n, a, etg, {==}, ha))
    case A.FK.let{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      lv.frame1_step(ct, P, Pg.Term.size(t), Pg.Term.size(a), ht, lv.frame1(x, st, c, 35, 1n, a, etg, {==}, ha))
    case A.FK.tupb{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      lv.frame1_step(ct, P, Pg.Term.size(t), Pg.Term.size(a), ht, lv.frame1(x, st, c, 36, 0n, a, etg, {==}, ha))
    case A.FK.tupa{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      lv.frame1_swap(ct, P, Pg.Term.size(t), Pg.Term.size(a), ht, lv.frame1(x, st, c, 37, 0n, a, etg, {==}, ha))
    case A.FK.rwt{}:
      +m = Lg.St.cells(st)
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +CA = List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)))
      +CB = List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c)))
      +hp = lv.ptrs_len_le(st, c)
      +hca = lv.held_len(x, st, Hp.Fd(2n, m, c), 2n, a, ha)
      +hcb = lv.held_len(x, st, Hp.Fd(3n, m, c), 0n, b, hb)
      +hstep = N.double_mono(Nat.add(ct, 1n+P), Nat.add(ct, 1n+Nat.add(CA, CB)),
        N.add_mono(ct, ct, 1n+P, 1n+Nat.add(CA, CB), N.le_refl(ct), hp))
      N.le_trans(1n+Nat.double(Nat.add(ct, 1n+P)), 1n+Nat.double(Nat.add(ct, 1n+Nat.add(CA, CB))),
        Nat.mul(3n, 1n+Nat.add(T, Nat.add(A0, Pg.Term.size(b)))), hstep,
        lv.bound_frame2(ct, CA, CB, T, A0, Pg.Term.size(b), ht, hca, hcb))
    case A.FK.minb{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      lv.frame1_step(ct, P, Pg.Term.size(t), Pg.Term.size(a), ht, lv.frame1(x, st, c, 39, 0n, a, etg, {==}, ha))
    case A.FK.mina{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      lv.frame1_swap(ct, P, Pg.Term.size(t), Pg.Term.size(a), ht, lv.frame1(x, st, c, 40, 0n, a, etg, {==}, ha))

def lv.frame.le(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, fr: A.AF, +t: Bk.Term, +ct: Nat,
  +hf: {Hp.V.frame(x, st, c, fr) == True{} : Bool},
  +ht: N.Le(1n+Nat.double(ct), Nat.mul(3n, Pg.Term.size(t)))) ->
  N.Le(1n+Nat.double(Nat.add(ct, 1n+List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st)))),
    Nat.mul(3n, Pg.Term.size(A.AF.plug(fr, t)))):
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +m = Lg.St.cells(st)
      +c0 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
      +c1 = U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind))
      +c2 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q))
      +c3 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k)
      +c4 = Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a)
      +c5 = Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b)
      +h4 = K.bool.and_l(c0 && c1 && c2 && c3 && c4, c5, hf)
      +hb = K.bool.and_r(c0 && c1 && c2 && c3 && c4, c5, hf)
      +ha = K.bool.and_r(c0 && c1 && c2 && c3, c4, h4)
      +h3 = K.bool.and_l(c0 && c1 && c2 && c3, c4, h4)
      +h2 = K.bool.and_l(c0 && c1 && c2, c3, h3)
      +h1 = K.bool.and_l(c0 && c1, c2, h2)
      +etg = SB.U32.eq(Hp.Tg(m, c), A.FK.tag(kind), K.bool.and_r(c0, c1, h1))
      lv.frame.kind(kind, q, k, a, b, x, st, c, t, ct, etg, ha, hb, ht)

def lv.frs.le(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +t: Bk.Term, +ct: Nat,
  +hfrs: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +ht: N.Le(1n+Nat.double(ct), Nat.mul(3n, Pg.Term.size(t)))) ->
  N.Le(1n+Nat.double(Nat.add(ct, List.length(&2, U32, Hp.Frs.cells(fs, st, c)))),
    Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, t)))):
  match fs:
    case Nil{}:
      N.le_rw_l(1n+Nat.double(ct), 1n+Nat.double(Nat.add(ct, 0n)), Nat.mul(3n, Pg.Term.size(t)),
        Equal.cong(Nat, Nat, w => 1n+Nat.double(w), ct, Nat.add(ct, 0n), Equal.sym(Nat, Nat.add(ct, 0n), ct, N.add_zero(ct))), ht)
    case Con{+fr, +rest}:
      +m = Lg.St.cells(st)
      +c1 = Hp.V.own(x, st, c)
      +c2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +c3 = Hp.V.frame(x, st, c, fr)
      +c4 = Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c))
      +h3 = K.bool.and_l(c1 && c2 && c3, c4, hfrs)
      +hrest = K.bool.and_r(c1 && c2 && c3, c4, hfrs)
      +hf = K.bool.and_r(c1 && c2, c3, h3)
      +ps = Hp.V.cells.ptrs(Hp.Ptrs(m, c), st)
      +rs = Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))
      +P = List.length(&2, U32, ps)
      +R0 = List.length(&2, U32, rs)
      +e1 = Equal.trans(Nat, Nat.add(ct, 1n+List.length(&2, U32, List.append(&2, U32, ps, rs))),
        Nat.add(ct, 1n+Nat.add(P, R0)), Nat.add(Nat.add(ct, 1n+P), R0),
        Equal.cong(Nat, Nat, z => Nat.add(ct, 1n+z), List.length(&2, U32, List.append(&2, U32, ps, rs)), Nat.add(P, R0), lv.len_app(U32, ps, rs)),
        Equal.sym(Nat, Nat.add(Nat.add(ct, 1n+P), R0), Nat.add(ct, 1n+Nat.add(P, R0)), N.add_assoc(ct, 1n+P, R0)))
      N.le_rw_l(1n+Nat.double(Nat.add(Nat.add(ct, 1n+P), R0)),
        1n+Nat.double(Nat.add(ct, 1n+List.length(&2, U32, List.append(&2, U32, ps, rs)))),
        Nat.mul(3n, Pg.Term.size(A.AF.plugs(rest, A.AF.plug(fr, t)))),
        Equal.cong(Nat, Nat, w => 1n+Nat.double(w), Nat.add(Nat.add(ct, 1n+P), R0),
          Nat.add(ct, 1n+List.length(&2, U32, List.append(&2, U32, ps, rs))),
          Equal.sym(Nat, Nat.add(ct, 1n+List.length(&2, U32, List.append(&2, U32, ps, rs))), Nat.add(Nat.add(ct, 1n+P), R0), e1)),
        lv.frs.le(rest, x, st, Hp.Fd(1n, m, c), A.AF.plug(fr, t), Nat.add(ct, 1n+P), hrest, lv.frame.le(x, st, c, fr, t, ct, hf, ht)))

def lv.live.of(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +hh: {Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), Me.Half(Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, t)))))):
  +L = Hp.V.Live(st)
  +rs = {[Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}] : List<&2, Hp.Rt>}
  +m = Lg.St.cells(st)
  +c1 = Hp.Room(x, st, L)
  +c2 = Hp.Cnt(m, L, rs)
  +c3 = Hp.Clo(x, st, L)
  +c4 = Hp.Rts(rs, x, st)
  +c5 = Hp.Frs(fs, x, st)
  +c6 = Hp.Chs([], x, st)
  +c7 = Hp.Cov(x, st, L, rs, fs, [])
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +hcov = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +hfrs0 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)
  +hfrs = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())),
    Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs0)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +hrts = K.bool.and_r(c1 && c2 && c3, c4, h4)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +hrm = K.bool.and_l(c1, c2, h2)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hnd = lv.part_nodup(Hp.V.free(st), x, st, L, hpart)
  +hs = Hp.V.held(st, rs, fs, [])
  +hcg = K.bool.and_l(Hp.Cov.go(L, m, hs), Hp.V.all.in(hs, x, st, L),
    K.bool.and_l(Hp.Cov.go(L, m, hs) && Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  +hpig = lv.pigeon(L, m, hs, hnd, hcg)
  +cf = Lg.St.reg(st, Mc.R.focus())
  +r1 = Hp.V.own(x, st, cf) || Hp.V.img(x, m, cf)
  +r2 = Cr.Cir.is_cell(cf, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +r3 = Hp.V.held.at(x, st, cf, 0n, t)
  +hheld_f = K.bool.and_r(r1 && r2, r3, K.bool.and_l(r1 && r2 && r3, True{}, hrts))
  +hfoc = lv.held_len(x, st, cf, 0n, t, hheld_f)
  +fc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, cf)
  +frc = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
  +ehs = Equal.trans(Nat, List.length(&2, U32, hs),
    List.length(&2, U32, List.append(&2, U32, fc, frc)),
    Nat.add(List.length(&2, U32, fc), List.length(&2, U32, frc)),
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), hs, List.append(&2, U32, fc, frc),
      Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, fc, []), List.append(&2, U32, frc, [])),
        List.append(&2, U32, fc, List.append(&2, U32, frc, [])), List.append(&2, U32, fc, frc),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.append(&2, U32, frc, [])),
          List.append(&2, U32, fc, []), fc, lv.app_nil(U32, fc)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, fc, z),
          List.append(&2, U32, frc, []), frc, lv.app_nil(U32, frc)))),
    lv.len_app(U32, fc, frc))
  +hhs_2 = N.le_rw_l(1n+Nat.double(Nat.add(List.length(&2, U32, fc), List.length(&2, U32, frc))),
    1n+Nat.double(List.length(&2, U32, hs)), Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, t))),
    Equal.cong(Nat, Nat, w => 1n+Nat.double(w), Nat.add(List.length(&2, U32, fc), List.length(&2, U32, frc)),
      List.length(&2, U32, hs), Equal.sym(Nat, List.length(&2, U32, hs), Nat.add(List.length(&2, U32, fc), List.length(&2, U32, frc)), ehs)),
    lv.frs.le(fs, x, st, Lg.St.reg(st, Mc.R.sp()), t, List.length(&2, U32, fc), hfrs, hfoc))
  +hhs = lv.half_dbl(List.length(&2, U32, hs), Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, t))),
    N.weaken(Nat.double(List.length(&2, U32, hs)), Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, t))), hhs_2))
  N.le_trans(List.length(&2, U32, L), Nat.add(Hp.V.stat(L, m), List.length(&2, U32, hs)),
    Nat.add(Me.Stat(st), Me.Half(Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, t))))), hpig,
    N.add_mono(Hp.V.stat(L, m), Me.Stat(st), List.length(&2, U32, hs), Me.Half(Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, t)))), lv.stat.le(st), hhs))

# Memory bounds (memory_bound.bend at 4ebef88, adapted for 3 S and 20 |i| <= S)
# -----------------------------------------------------------------------------

def mb.max_l(+a: Nat, +b: Nat) -> N.Le(a, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      mb.max_l(p, q)

def mb.max_r(+a: Nat, +b: Nat) -> N.Le(b, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_refl(b)
    case 1n+p 0n:
      N.le_zero(1n+p)
    case 1n+p 1n+q:
      mb.max_r(p, q)

def mb.max.le(+a: Nat, +b: Nat, +c: Nat, ha: N.Le(a, c), hb: N.Le(b, c)) -> N.Le(Nat.max(a, b), c):
  match a b c:
    case 0n _ _:
      hb
    case 1n+p 0n _:
      ha
    case 1n+p 1n+q 0n:
      Empty.absurd(N.Le(Nat.max(1n+p, 1n+q), 0n), ha)
    case 1n+p 1n+q 1n+r:
      mb.max.le(p, q, r, ha, hb)

def mb.sub_le(+x: Nat, +y: Nat) -> N.Le(x, Nat.add(y, Nat.sub(x, y))):
  match x y:
    case 0n _:
      N.le_zero(Nat.add(y, Nat.sub(0n, y)))
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      mb.sub_le(p, q)

def mb.sub_add(+n: Nat, +j: Nat, h: N.Le(j, n)) -> {Nat.add(j, Nat.sub(n, j)) == n : Nat}:
  match n j:
    case 0n 0n:
      {==}
    case 1n+q 0n:
      {==}
    case 0n 1n+p:
      Empty.absurd({Nat.add(1n+p, Nat.sub(0n, 1n+p)) == 0n : Nat}, h)
    case 1n+q 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, Nat.sub(q, p)), q, mb.sub_add(q, p, h))

def mb.sub0(q: Nat) -> {Nat.sub(q, 0n) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      {==}

def mb.tget(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def mb.tsome.inj(-a: Bk.Term, -b: Bk.Term, e: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, x => mb.tget(x, a), Some{a}, Some{b}, e)

def mb.IsNone(m: Maybe<Bk.Term>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def mb.tsome.ne(-u: Bk.Term, e: {None{} == Some{u} : Maybe<Bk.Term>}) -> Empty:
  %e : mb.IsNone(_)
  Unit{}

def mb.OIsNone(m: Maybe<&2, List<&2, Word(8n)>>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def mb.osome.ne(-o: List<&2, Word(8n)>, e: {None{} == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  %e : mb.OIsNone(_)
  Unit{}

def mb.add_one(+x: Nat) -> {Nat.add(x, 1n) == 1n+x : Nat}:
  Equal.trans(Nat, Nat.add(x, 1n), 1n+Nat.add(x, 0n), 1n+x, N.add_succ_r(x, 0n),
    Equal.cong(Nat, Nat, y => 1n+y, Nat.add(x, 0n), x, N.add_zero(x)))

def mb.mul_succ_r(+a: Nat, +b: Nat) -> {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(b, Nat.mul(p, 1n+b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
        Equal.trans(Nat, Nat.add(b, Nat.mul(p, 1n+b)), Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
          Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), mb.mul_succ_r(p, b)),
          N.add_swap(b, p, Nat.mul(p, b))))

def mb.Tri(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+p:
      3n+mb.Tri(p)

def mb.tri_add(+a: Nat, +b: Nat) -> {mb.Tri(Nat.add(a, b)) == Nat.add(mb.Tri(a), mb.Tri(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 3n+x, mb.Tri(Nat.add(p, b)), Nat.add(mb.Tri(p), mb.Tri(b)), mb.tri_add(p, b))

def mb.mul_add(+a: Nat, +x: Nat, +y: Nat) -> {Nat.mul(a, Nat.add(x, y)) == Nat.add(Nat.mul(a, x), Nat.mul(a, y)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      +px = Nat.mul(p, x)
      +py = Nat.mul(p, y)
      Equal.trans(Nat, Nat.add(Nat.add(x, y), Nat.mul(p, Nat.add(x, y))), Nat.add(Nat.add(x, y), Nat.add(px, py)), Nat.add(Nat.add(x, px), Nat.add(y, py)),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(x, y), z), Nat.mul(p, Nat.add(x, y)), Nat.add(px, py), mb.mul_add(p, x, y)),
        Equal.trans(Nat, Nat.add(Nat.add(x, y), Nat.add(px, py)), Nat.add(x, Nat.add(px, Nat.add(y, py))), Nat.add(Nat.add(x, px), Nat.add(y, py)),
          Equal.trans(Nat, Nat.add(Nat.add(x, y), Nat.add(px, py)), Nat.add(x, Nat.add(y, Nat.add(px, py))), Nat.add(x, Nat.add(px, Nat.add(y, py))),
            N.add_assoc(x, y, Nat.add(px, py)),
            Equal.cong(Nat, Nat, z => Nat.add(x, z), Nat.add(y, Nat.add(px, py)), Nat.add(px, Nat.add(y, py)), N.add_swap(y, px, py))),
          Equal.sym(Nat, Nat.add(Nat.add(x, px), Nat.add(y, py)), Nat.add(x, Nat.add(px, Nat.add(y, py))), N.add_assoc(x, px, Nat.add(y, py)))))

def mb.mul_add_l(x: Nat, +y: Nat, +c: Nat) -> {Nat.mul(Nat.add(x, y), c) == Nat.add(Nat.mul(x, c), Nat.mul(y, c)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, Nat.add(c, Nat.mul(Nat.add(q, y), c)), Nat.add(c, Nat.add(Nat.mul(q, c), Nat.mul(y, c))), Nat.add(Nat.add(c, Nat.mul(q, c)), Nat.mul(y, c)),
        Equal.cong(Nat, Nat, z => Nat.add(c, z), Nat.mul(Nat.add(q, y), c), Nat.add(Nat.mul(q, c), Nat.mul(y, c)), mb.mul_add_l(q, y, c)),
        Equal.sym(Nat, Nat.add(Nat.add(c, Nat.mul(q, c)), Nat.mul(y, c)), Nat.add(c, Nat.add(Nat.mul(q, c), Nat.mul(y, c))), N.add_assoc(c, Nat.mul(q, c), Nat.mul(y, c))))

def mb.mul_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.mul(Nat.mul(a, b), c) == Nat.mul(a, Nat.mul(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.mul(Nat.add(b, Nat.mul(p, b)), c), Nat.add(Nat.mul(b, c), Nat.mul(Nat.mul(p, b), c)), Nat.add(Nat.mul(b, c), Nat.mul(p, Nat.mul(b, c))),
        mb.mul_add_l(b, Nat.mul(p, b), c),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(b, c), z), Nat.mul(Nat.mul(p, b), c), Nat.mul(p, Nat.mul(b, c)), mb.mul_assoc(p, b, c)))

def mb.D_plus(k: Nat, +a: Nat, +b: Nat) -> {Nat.add(N.D(k, a), N.D(k, b)) == N.D(k, Nat.add(a, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, Nat.add(Nat.double(N.D(q, a)), Nat.double(N.D(q, b))), Nat.double(Nat.add(N.D(q, a), N.D(q, b))), Nat.double(N.D(q, Nat.add(a, b))),
        Equal.sym(Nat, Nat.double(Nat.add(N.D(q, a), N.D(q, b))), Nat.add(Nat.double(N.D(q, a)), Nat.double(N.D(q, b))), N.double_add(N.D(q, a), N.D(q, b))),
        Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(N.D(q, a), N.D(q, b)), N.D(q, Nat.add(a, b)), mb.D_plus(q, a, b)))

def mb.mul3(+x: Nat) -> {Nat.mul(3n, x) == mb.Tri(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, Nat.mul(3n, 1n+p), Nat.add(3n, Nat.mul(3n, p)), 3n+mb.Tri(p), mb.mul_succ_r(3n, p),
        Equal.cong(Nat, Nat, y => Nat.add(3n, y), Nat.mul(3n, p), mb.Tri(p), mb.mul3(p)))

def mb.half_mono(a: Nat, b: Nat, h: N.Le(a, b)) -> N.Le(Me.Half(a), Me.Half(b)):
  match a b:
    case 0n _:
      N.le_zero(Me.Half(b))
    case 1n _:
      N.le_zero(Me.Half(b))
    case 2n+p 0n:
      Empty.absurd(N.Le(1n+Me.Half(p), 0n), h)
    case 2n+p 1n:
      Empty.absurd(N.Le(1n+Me.Half(p), 0n), h)
    case 2n+p 2n+q:
      mb.half_mono(p, q, h)

def mb.half_le(+a: Nat) -> N.Le(Me.Half(a), a):
  match a:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n+p:
      N.le_succ(Me.Half(p), p, mb.half_le(p))

def mb.half_2le(+a: Nat) -> N.Le(Nat.mul(2n, Me.Half(a)), a):
  match a:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n+p:
      +hp = Me.Half(p)
      N.le_rw_l(2n+Nat.mul(2n, hp), Nat.mul(2n, 1n+hp), 2n+p,
        Equal.sym(Nat, Nat.mul(2n, 1n+hp), 2n+Nat.mul(2n, hp), mb.mul_succ_r(2n, hp)), mb.half_2le(p))

def mb.half_16le(+S0: Nat) -> N.Le(Nat.mul(16n, Me.Half(S0)), Nat.mul(8n, S0)):
  +H = Me.Half(S0)
  N.le_rw_l(Nat.mul(8n, Nat.mul(2n, H)), Nat.mul(16n, H), Nat.mul(8n, S0),
    Equal.sym(Nat, Nat.mul(Nat.mul(8n, 2n), H), Nat.mul(8n, Nat.mul(2n, H)), mb.mul_assoc(8n, 2n, H)),
    N.mul_mono_r(8n, Nat.mul(2n, H), S0, mb.half_2le(S0)))

def mb.le_D4(+a: Nat) -> N.Le(a, N.D(4n, a)):
  N.le_rw_r(a, Nat.mul(16n, a), N.D(4n, a), N.mul_D(4n, a), N.le_add_r(a, Nat.mul(15n, a)))

def mb.le_mul2_1(+x: Nat, +y: Nat, h: N.Le(x, Nat.mul(2n, y))) -> N.Le(1n+x, Nat.mul(2n, 1n+y)):
  N.le_rw_r(1n+x, 2n+Nat.mul(2n, y), Nat.mul(2n, 1n+y),
    Equal.sym(Nat, Nat.mul(2n, 1n+y), 2n+Nat.mul(2n, y), mb.mul_succ_r(2n, y)),
    N.le_succ(x, Nat.mul(2n, y), h))

def mb.le_mul2_2(+x: Nat, +y: Nat, h: N.Le(x, Nat.mul(2n, y))) -> N.Le(2n+x, Nat.mul(2n, 1n+y)):
  N.le_rw_r(2n+x, 2n+Nat.mul(2n, y), Nat.mul(2n, 1n+y),
    Equal.sym(Nat, Nat.mul(2n, 1n+y), 2n+Nat.mul(2n, y), mb.mul_succ_r(2n, y)), h)

def mb.Room(+ds: List<&2, Bk.Def>, +X: Nat, +C: Nat, +S0: Nat) -> Nat:
  Nat.add(Nat.mul(16n, Nat.add(X, Me.Peak(ds, C, S0))), S0)

# The terms of the run

def mb.largest.self(+n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term) ->
  N.Le(Pg.Term.size(t), Pg.Program.largest.go(n, ds, t)):
  match n:
    case 0n:
      N.le_refl(Pg.Term.size(t))
    case 1n+m:
      mb.max_l(Pg.Term.size(t), Pg.Program.largest.next(El.Eval.step(ds, t), u => Pg.Program.largest.go(m, ds, u)))

def mb.largest.next(+j: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  es: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  N.Le(Pg.Program.largest.go(j, ds, u), Pg.Program.largest.go(1n+j, ds, t)):
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, es) :
    N.Le(Pg.Program.largest.go(j, ds, u), Nat.max(Pg.Term.size(t), Pg.Program.largest.next(_, x => Pg.Program.largest.go(j, ds, x))))
  mb.max_r(Pg.Term.size(t), Pg.Program.largest.go(j, ds, u))

def mb.step.le(r: Maybe<Bk.Term>, +j: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +er: {El.Eval.step(ds, t) == r : Maybe<Bk.Term>}) ->
  N.Le(Me.StepSize.of(El.Eval.step(ds, t)), Pg.Program.largest.go(1n+j, ds, t)):
  match r:
    case None{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, er) : N.Le(Me.StepSize.of(_), Pg.Program.largest.go(1n+j, ds, t))
      N.le_zero(Pg.Program.largest.go(1n+j, ds, t))
    case Some{+u}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, er) : N.Le(Me.StepSize.of(_), Pg.Program.largest.go(1n+j, ds, t))
      N.le_trans(Pg.Term.size(u), Pg.Program.largest.go(j, ds, u), Pg.Program.largest.go(1n+j, ds, t), mb.largest.self(j, ds, u),
        mb.largest.next(j, ds, t, u, er))

def mb.val.le(b: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -o: List<&2, Word(8n)>, eb: {El.Eval.vals(ds, t, False{}) == b : Bool},
  e: {Pg.Program.result.if(b, t) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> N.Le(Me.StepSize.of(El.Eval.step(ds, t)), Pg.Term.size(t)):
  match b:
    case True{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, evf.ev.stops(ds, t, eb)) : N.Le(Me.StepSize.of(_), Pg.Term.size(t))
      N.le_zero(Pg.Term.size(t))
    case False{}:
      Empty.absurd(N.Le(Me.StepSize.of(El.Eval.step(ds, t)), Pg.Term.size(t)), mb.osome.ne(o, e))

def mb.largest.step(+n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +o: List<&2, Word(8n)>,
  e: {Pg.Program.result(ds, El.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  N.Le(Me.StepSize.of(El.Eval.step(ds, t)), Pg.Program.largest.go(n, ds, t)):
  match n:
    case 0n:
      mb.val.le(El.Eval.vals(ds, t, False{}), ds, t, o, {==}, e)
    case 1n+m:
      mb.step.le(El.Eval.step(ds, t), m, ds, t, {==})

def mb.run.none(j: Nat, +ds: List<&2, Bk.Def>) -> {El.Eval.run(j, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match j:
    case 0n:
      {==}
    case 1n+q:
      {==}

def mb.rest.of(s: Maybe<Bk.Term>, +j: Nat, +r: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  +es: {El.Eval.step(ds, t) == s : Maybe<Bk.Term>},
  e: {El.Eval.run(j, ds, s) == Some{u} : Maybe<Bk.Term>},
  ih: @t1: Bk.Term -> {El.Eval.steps(j, ds, t1) == Some{u} : Maybe<Bk.Term>} ->
    N.Le(Pg.Program.largest.go(r, ds, u), Pg.Program.largest.go(Nat.add(j, r), ds, t1))) ->
  N.Le(Pg.Program.largest.go(r, ds, u), Pg.Program.largest.go(1n+Nat.add(j, r), ds, t)):
  match s:
    case None{}:
      Empty.absurd(N.Le(Pg.Program.largest.go(r, ds, u), Pg.Program.largest.go(1n+Nat.add(j, r), ds, t)),
        mb.tsome.ne(u, Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(j, ds, None{}), Some{u},
          Equal.sym(Maybe<Bk.Term>, El.Eval.run(j, ds, None{}), None{}, mb.run.none(j, ds)), e)))
    case Some{+t1}:
      N.le_trans(Pg.Program.largest.go(r, ds, u), Pg.Program.largest.go(Nat.add(j, r), ds, t1), Pg.Program.largest.go(1n+Nat.add(j, r), ds, t),
        ih(t1, e), mb.largest.next(Nat.add(j, r), ds, t, t1, es))

def mb.largest.rest(j: Nat, +r: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  e: {El.Eval.steps(j, ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  N.Le(Pg.Program.largest.go(r, ds, u), Pg.Program.largest.go(Nat.add(j, r), ds, t)):
  match j:
    case 0n:
      %mb.tsome.inj(t, u, e) : N.Le(Pg.Program.largest.go(r, ds, _), Pg.Program.largest.go(Nat.add(0n, r), ds, t))
      N.le_refl(Pg.Program.largest.go(r, ds, t))
    case 1n+(+q):
      mb.rest.of(El.Eval.step(ds, t), q, r, ds, t, u, {==}, e, t1 => e1 => mb.largest.rest(q, r, ds, t1, u, e1))

def mb.largest.eq(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  {Pg.Program.largest(p, i, n) == Pg.Program.largest.go(n, ds, Pg.Program.start(i)) : Nat}:
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, rd) :
    {Pg.Program.largest.of(_, i, n) == Pg.Program.largest.go(n, ds, Pg.Program.start(i)) : Nat}
  {==}

def mb.largest.ge(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +u: Bk.Term,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  hj: N.Le(j, n),
  e: {El.Eval.steps(j, ds, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>}) ->
  N.Le(Pg.Term.size(u), Pg.Program.largest(p, i, n)):
  +t = Pg.Program.start(i)
  +r = Nat.sub(n, j)
  +h1 = N.le_trans(Pg.Term.size(u), Pg.Program.largest.go(r, ds, u), Pg.Program.largest.go(Nat.add(j, r), ds, t),
    mb.largest.self(r, ds, u), mb.largest.rest(j, r, ds, t, u, e))
  +h2 = N.le_rw_r(Pg.Term.size(u), Pg.Program.largest.go(Nat.add(j, r), ds, t), Pg.Program.largest.go(n, ds, t),
    Equal.cong(Nat, Nat, x => Pg.Program.largest.go(x, ds, t), Nat.add(j, r), n, mb.sub_add(n, j, hj)), h1)
  N.le_rw_r(Pg.Term.size(u), Pg.Program.largest.go(n, ds, t), Pg.Program.largest(p, i, n),
    Equal.sym(Nat, Pg.Program.largest(p, i, n), Pg.Program.largest.go(n, ds, t), mb.largest.eq(p, ds, i, n, rd)), h2)

def mb.split.of(s: Maybe<Bk.Term>, +j: Nat, +r: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term,
  e: {El.Eval.run(j, ds, s) == Some{u} : Maybe<Bk.Term>},
  ih: @t1: Bk.Term -> {El.Eval.steps(j, ds, t1) == Some{u} : Maybe<Bk.Term>} ->
    {El.Eval.steps(Nat.add(j, r), ds, t1) == El.Eval.steps(r, ds, u) : Maybe<Bk.Term>}) ->
  {El.Eval.run(Nat.add(j, r), ds, s) == El.Eval.steps(r, ds, u) : Maybe<Bk.Term>}:
  match s:
    case None{}:
      Empty.absurd({El.Eval.run(Nat.add(j, r), ds, None{}) == El.Eval.steps(r, ds, u) : Maybe<Bk.Term>},
        mb.tsome.ne(u, Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(j, ds, None{}), Some{u},
          Equal.sym(Maybe<Bk.Term>, El.Eval.run(j, ds, None{}), None{}, mb.run.none(j, ds)), e)))
    case Some{+t1}:
      ih(t1, e)

def mb.steps.split(j: Nat, +r: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  e: {El.Eval.steps(j, ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(Nat.add(j, r), ds, t) == El.Eval.steps(r, ds, u) : Maybe<Bk.Term>}:
  match j:
    case 0n:
      %mb.tsome.inj(t, u, e) : {El.Eval.steps(Nat.add(0n, r), ds, t) == El.Eval.steps(r, ds, _) : Maybe<Bk.Term>}
      {==}
    case 1n+(+q):
      mb.split.of(El.Eval.step(ds, t), q, r, ds, u, e, t1 => e1 => mb.steps.split(q, r, ds, t1, u, e1))

def mb.largest.ge.step(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +u: Bk.Term,
  +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  hj: N.Le(j, n),
  +e: {El.Eval.steps(j, ds, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>},
  er: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  N.Le(Me.StepSize.of(El.Eval.step(ds, u)), Pg.Program.largest(p, i, n)):
  +t = Pg.Program.start(i)
  +r = Nat.sub(n, j)
  +en = mb.sub_add(n, j, hj)
  +er1 = {(%Equal.sym(Nat, Nat.add(j, r), n, en) : {Pg.Program.result(ds, El.Eval.steps(_, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; er) :
    {Pg.Program.result(ds, El.Eval.steps(Nat.add(j, r), ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}
  +er2 = {(%mb.steps.split(j, r, ds, t, u, e) : {Pg.Program.result(ds, _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; er1) :
    {Pg.Program.result(ds, El.Eval.steps(r, ds, u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}
  +h1 = N.le_trans(Me.StepSize.of(El.Eval.step(ds, u)), Pg.Program.largest.go(r, ds, u), Pg.Program.largest.go(Nat.add(j, r), ds, t),
    mb.largest.step(r, ds, u, o, er2), mb.largest.rest(j, r, ds, t, u, e))
  +h2 = N.le_rw_r(Me.StepSize.of(El.Eval.step(ds, u)), Pg.Program.largest.go(Nat.add(j, r), ds, t), Pg.Program.largest.go(n, ds, t),
    Equal.cong(Nat, Nat, x => Pg.Program.largest.go(x, ds, t), Nat.add(j, r), n, en), h1)
  N.le_rw_r(Me.StepSize.of(El.Eval.step(ds, u)), Pg.Program.largest.go(n, ds, t), Pg.Program.largest(p, i, n),
    Equal.sym(Nat, Pg.Program.largest(p, i, n), Pg.Program.largest.go(n, ds, t), mb.largest.eq(p, ds, i, n, rd)), h2)

# Canonical steps to Eval steps

def mb.tm_is_some(r: Maybe<Bk.Term>, +t: Bk.Term, h: {C.Tm.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<Bk.Term>}, h)

def mb.canon_opt_some(r: Maybe<Bk.Term>, +t: Bk.Term, er: {C.Canon.opt(r) == Some{t} : Maybe<Bk.Term>}) ->
  &u:Bk.Term -> {r == Some{u} : Maybe<Bk.Term>} & {t == C.Canon.term(u, 0n) : Bk.Term}:
  match r:
    case None{}:
      Empty.absurd(&u:Bk.Term -> {None{} == Some{u} : Maybe<Bk.Term>} & {t == C.Canon.term(u, 0n) : Bk.Term}, mb.tsome.ne(t, er))
    case Some{+u}:
      Tuple{u, ({==}, Equal.sym(Bk.Term, C.Canon.term(u, 0n), t, mb.tsome.inj(C.Canon.term(u, 0n), t, er)))}

def mb.csteps_eval(+j: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +t: Bk.Term,
  ht: {C.Tm.is(C.CSteps(j, ds, Some{Pg.Program.start(i)}), t) == True{} : Bool}) ->
  &u:Bk.Term -> {El.Eval.steps(j, ds, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>} & {t == C.Canon.term(u, 0n) : Bk.Term}:
  +t0 = Pg.Program.start(i)
  +e0 = C.term.is_eq_ok(C.Canon.term(t0, 0n), t0, C.canon.start(i))
  +e1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(j, ds, Some{t0}), C.CSteps(j, ds, Some{C.Canon.term(t0, 0n)}),
    C.Canon.opt(El.Eval.steps(j, ds, t0)),
    Equal.cong(Bk.Term, Maybe<Bk.Term>, z => C.CSteps(j, ds, Some{z}), t0, C.Canon.term(t0, 0n), Equal.sym(Bk.Term, C.Canon.term(t0, 0n), t0, e0)),
    C.canon.steps(j, ds, t0))
  +e2 = mb.tm_is_some(C.CSteps(j, ds, Some{t0}), t, ht)
  +e3 = Equal.trans(Maybe<Bk.Term>, C.Canon.opt(El.Eval.steps(j, ds, t0)), C.CSteps(j, ds, Some{t0}), Some{t},
    Equal.sym(Maybe<Bk.Term>, C.CSteps(j, ds, Some{t0}), C.Canon.opt(El.Eval.steps(j, ds, t0)), e1), e2)
  mb.canon_opt_some(El.Eval.steps(j, ds, t0), t, e3)

def mb.stepsize_canon(r: Maybe<Bk.Term>) -> {Me.StepSize.of(C.Canon.opt(r)) == Me.StepSize.of(r) : Nat}:
  match r:
    case None{}:
      {==}
    case Some{+v}:
      C.canon.size(v, 0n)

def mb.canon_term_sizes.of(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +j: Nat,
  +o: List<&2, Word(8n)>, +t: Bk.Term,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hj: {Nat.is_le(j, n) == True{} : Bool},
  w: &u:Bk.Term -> {El.Eval.steps(j, ds, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>} & {t == C.Canon.term(u, 0n) : Bk.Term}) ->
  S.P2(N.Le(Pg.Term.size(t), Pg.Program.largest(p, i, n)), N.Le(Me.StepSize(ds, t), Pg.Program.largest(p, i, n))):
  (+u, (+eu, +et)) = w
  +S0 = Pg.Program.largest(p, i, n)
  +hjn = N.toLe(j, n, hj)
  +et_sz = Equal.trans(Nat, Pg.Term.size(t), Pg.Term.size(C.Canon.term(u, 0n)), Pg.Term.size(u),
    Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t, C.Canon.term(u, 0n), et), C.canon.size(u, 0n))
  +ht_le = N.le_rw_l(Pg.Term.size(u), Pg.Term.size(t), S0, Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(u), et_sz),
    mb.largest.ge(p, ds, i, j, n, u, rd, hjn, eu))
  +est_eq = Equal.trans(Nat, Me.StepSize(ds, t), Me.StepSize(ds, C.Canon.term(u, 0n)), Me.StepSize.of(El.Eval.step(ds, u)),
    Equal.cong(Bk.Term, Nat, z => Me.StepSize(ds, z), t, C.Canon.term(u, 0n), et),
    Equal.trans(Nat, Me.StepSize.of(C.CStep(ds, C.Canon.term(u, 0n))), Me.StepSize.of(C.CStep(ds, u)), Me.StepSize.of(El.Eval.step(ds, u)),
      Equal.cong(Maybe<Bk.Term>, Nat, z => Me.StepSize.of(z), C.CStep(ds, C.Canon.term(u, 0n)), C.CStep(ds, u), C.canon.step(ds, u)),
      mb.stepsize_canon(El.Eval.step(ds, u))))
  +hu_le = N.le_rw_l(Me.StepSize.of(El.Eval.step(ds, u)), Me.StepSize(ds, t), S0,
    Equal.sym(Nat, Me.StepSize(ds, t), Me.StepSize.of(El.Eval.step(ds, u)), est_eq),
    mb.largest.ge.step(p, ds, i, j, n, u, o, rd, hjn, eu, he))
  Tuple{ht_le, hu_le}

def mb.canon_term_sizes(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +j: Nat,
  +o: List<&2, Word(8n)>, +t: Bk.Term,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hj: {Nat.is_le(j, n) == True{} : Bool},
  +ht: {C.Tm.is(C.CSteps(j, ds, Some{Pg.Program.start(i)}), t) == True{} : Bool}) ->
  S.P2(N.Le(Pg.Term.size(t), Pg.Program.largest(p, i, n)), N.Le(Me.StepSize(ds, t), Pg.Program.largest(p, i, n))):
  mb.canon_term_sizes.of(p, ds, i, n, j, o, t, rd, he, hj, mb.csteps_eval(j, ds, i, t, ht))

# The input's size

def mb.bit.size(b: Bool) -> {Pg.Term.size(Pg.Program.bit(b)) == 3n : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def mb.word.size(n: Nat, w: Word(n)) -> {Pg.Term.size(Pg.Program.word(n, w)) == 3n+Nat.mul(8n, n) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          +W = Pg.Term.size(Pg.Program.word(p, t))
          %Equal.sym(Nat, Pg.Term.size(Pg.Program.bit(b)), 3n, mb.bit.size(b)) :
            {3n+Nat.add(_, 1n+Nat.add(W, 1n)) == 3n+Nat.mul(8n, 1n+p) : Nat}
          Equal.trans(Nat, 7n+Nat.add(W, 1n), 8n+W, 3n+Nat.mul(8n, 1n+p),
            Equal.cong(Nat, Nat, x => 7n+x, Nat.add(W, 1n), 1n+W, mb.add_one(W)),
            Equal.trans(Nat, 8n+W, 11n+Nat.mul(8n, p), 3n+Nat.mul(8n, 1n+p),
              Equal.cong(Nat, Nat, x => 8n+x, W, 3n+Nat.mul(8n, p), mb.word.size(p, t)),
              Equal.sym(Nat, 3n+Nat.mul(8n, 1n+p), 11n+Nat.mul(8n, p),
                Equal.cong(Nat, Nat, x => 3n+x, Nat.mul(8n, 1n+p), Nat.add(8n, Nat.mul(8n, p)), mb.mul_succ_r(8n, p)))))

def mb.bytes.size(i: List<&2, Word(8n)>) -> {Pg.Term.size(Pg.Program.bytes(i)) == 3n+Nat.mul(72n, List.length(&2, Word(8n), i)) : Nat}:
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +B = Pg.Term.size(Pg.Program.bytes(rest))
      +l = List.length(&2, Word(8n), rest)
      %Equal.sym(Nat, Pg.Term.size(Pg.Program.word(8n, b)), 3n+Nat.mul(8n, 8n), mb.word.size(8n, b)) :
        {3n+Nat.add(_, 1n+Nat.add(B, 1n)) == 3n+Nat.mul(72n, 1n+l) : Nat}
      Equal.trans(Nat, 71n+Nat.add(B, 1n), 72n+B, 3n+Nat.mul(72n, 1n+l),
        Equal.cong(Nat, Nat, x => 71n+x, Nat.add(B, 1n), 1n+B, mb.add_one(B)),
        Equal.trans(Nat, 72n+B, 75n+Nat.mul(72n, l), 3n+Nat.mul(72n, 1n+l),
          Equal.cong(Nat, Nat, x => 72n+x, B, 3n+Nat.mul(72n, l), mb.bytes.size(rest)),
          Equal.sym(Nat, 3n+Nat.mul(72n, 1n+l), 75n+Nat.mul(72n, l),
            Equal.cong(Nat, Nat, x => 3n+x, Nat.mul(72n, 1n+l), Nat.add(72n, Nat.mul(72n, l)), mb.mul_succ_r(72n, l)))))

def mb.start.size(+i: List<&2, Word(8n)>) ->
  {Pg.Term.size(Pg.Program.start(i)) == 5n+Nat.mul(72n, List.length(&2, Word(8n), i)) : Nat}:
  Equal.cong(Nat, Nat, x => 2n+x, Pg.Term.size(Pg.Program.bytes(i)), 3n+Nat.mul(72n, List.length(&2, Word(8n), i)), mb.bytes.size(i))

def mb.start.le(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  N.Le(5n+Nat.mul(72n, List.length(&2, Word(8n), i)), Pg.Program.largest(p, i, n)):
  +t = Pg.Program.start(i)
  +h = N.le_rw_l(Pg.Term.size(t), 5n+Nat.mul(72n, List.length(&2, Word(8n), i)), Pg.Program.largest.go(n, ds, t), mb.start.size(i),
    mb.largest.self(n, ds, t))
  N.le_rw_r(5n+Nat.mul(72n, List.length(&2, Word(8n), i)), Pg.Program.largest.go(n, ds, t), Pg.Program.largest(p, i, n),
    Equal.sym(Nat, Pg.Program.largest(p, i, n), Pg.Program.largest.go(n, ds, t), mb.largest.eq(p, ds, i, n, rd)), h)

def mb.input.le(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  N.Le(List.length(&2, Word(8n), i), Pg.Program.largest(p, i, n)):
  +I0 = List.length(&2, Word(8n), i)
  N.le_trans(I0, 5n+Nat.mul(72n, I0), Pg.Program.largest(p, i, n),
    N.le_trans(I0, Nat.mul(72n, I0), 5n+Nat.mul(72n, I0), N.le_add_r(I0, Nat.mul(71n, I0)), N.le_add_l(5n, Nat.mul(72n, I0))),
    mb.start.le(p, ds, i, n, rd))

def mb.input16.le(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  N.Le(Nat.mul(16n, List.length(&2, Word(8n), i)), Pg.Program.largest(p, i, n)):
  +I0 = List.length(&2, Word(8n), i)
  N.le_trans(Nat.mul(16n, I0), 5n+Nat.mul(72n, I0), Pg.Program.largest(p, i, n),
    N.le_trans(Nat.mul(16n, I0), Nat.mul(72n, I0), 5n+Nat.mul(72n, I0), N.mul_mono_l(16n, 72n, I0, Unit{}), N.le_add_l(5n, Nat.mul(72n, I0))),
    mb.start.le(p, ds, i, n, rd))

# The book

def mb.nsz.two(+A0: Nat, +B0: Nat, +X: Nat, +Y: Nat, +n: Nat, ex: {X == Nat.add(A0, Y) : Nat}, ey: {Y == Nat.add(B0, n) : Nat}) ->
  {1n+X == 1n+Nat.add(Nat.add(A0, B0), n) : Nat}:
  Equal.cong(Nat, Nat, x => 1n+x, X, Nat.add(Nat.add(A0, B0), n),
    Equal.trans(Nat, X, Nat.add(A0, Y), Nat.add(Nat.add(A0, B0), n), ex,
      Equal.trans(Nat, Nat.add(A0, Y), Nat.add(A0, Nat.add(B0, n)), Nat.add(Nat.add(A0, B0), n),
        Equal.cong(Nat, Nat, x => Nat.add(A0, x), Y, Nat.add(B0, n), ey),
        Equal.sym(Nat, Nat.add(Nat.add(A0, B0), n), Nat.add(A0, Nat.add(B0, n)), N.add_assoc(A0, B0, n)))))

def mb.nsz.three(+A0: Nat, +B0: Nat, +E: Nat, +X: Nat, +Y: Nat, +Z0: Nat, +n: Nat, ex: {X == Nat.add(A0, Y) : Nat},
  ey: {Y == Nat.add(B0, Z0) : Nat}, ez: {Z0 == Nat.add(E, n) : Nat}) ->
  {1n+X == 1n+Nat.add(Nat.add(A0, Nat.add(B0, E)), n) : Nat}:
  Equal.cong(Nat, Nat, x => 1n+x, X, Nat.add(Nat.add(A0, Nat.add(B0, E)), n),
    Equal.trans(Nat, X, Nat.add(A0, Y), Nat.add(Nat.add(A0, Nat.add(B0, E)), n), ex,
      Equal.trans(Nat, Nat.add(A0, Y), Nat.add(A0, Nat.add(Nat.add(B0, E), n)), Nat.add(Nat.add(A0, Nat.add(B0, E)), n),
        Equal.cong(Nat, Nat, x => Nat.add(A0, x), Y, Nat.add(Nat.add(B0, E), n),
          Equal.trans(Nat, Y, Nat.add(B0, Z0), Nat.add(Nat.add(B0, E), n), ey,
            Equal.trans(Nat, Nat.add(B0, Z0), Nat.add(B0, Nat.add(E, n)), Nat.add(Nat.add(B0, E), n),
              Equal.cong(Nat, Nat, x => Nat.add(B0, x), Z0, Nat.add(E, n), ez),
              Equal.sym(Nat, Nat.add(Nat.add(B0, E), n), Nat.add(B0, Nat.add(E, n)), N.add_assoc(B0, E, n))))),
        Equal.sym(Nat, Nat.add(Nat.add(A0, Nat.add(B0, E)), n), Nat.add(A0, Nat.add(Nat.add(B0, E), n)), N.add_assoc(A0, Nat.add(B0, E), n)))))

def mb.size.nsz(t: Bk.Term, +n: Nat) -> {PG.Nsz(t, n) == Nat.add(Pg.Term.size(t), n) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      mb.nsz.two(Pg.Term.size(x), Pg.Term.size(T), PG.Nsz(x, PG.Nsz(T, n)), PG.Nsz(T, n), n, mb.size.nsz(x, PG.Nsz(T, n)), mb.size.nsz(T, n))
    case Bk.Term.Let{_, +v, +f}:
      mb.nsz.two(Pg.Term.size(v), Pg.Term.size(f), PG.Nsz(v, PG.Nsz(f, n)), PG.Nsz(f, n), n, mb.size.nsz(v, PG.Nsz(f, n)), mb.size.nsz(f, n))
    case Bk.Term.Typ{+q}:
      Equal.cong(Nat, Nat, x => 1n+x, PG.Nsz(q, n), Nat.add(Pg.Term.size(q), n), mb.size.nsz(q, n))
    case Bk.Term.Min{+a, +b}:
      mb.nsz.two(Pg.Term.size(a), Pg.Term.size(b), PG.Nsz(a, PG.Nsz(b, n)), PG.Nsz(b, n), n, mb.size.nsz(a, PG.Nsz(b, n)), mb.size.nsz(b, n))
    case Bk.Term.All{_, +A0, +B0}:
      mb.nsz.two(Pg.Term.size(A0), Pg.Term.size(B0), PG.Nsz(A0, PG.Nsz(B0, n)), PG.Nsz(B0, n), n, mb.size.nsz(A0, PG.Nsz(B0, n)), mb.size.nsz(B0, n))
    case Bk.Term.Lam{_, +f}:
      Equal.cong(Nat, Nat, x => 1n+x, PG.Nsz(f, n), Nat.add(Pg.Term.size(f), n), mb.size.nsz(f, n))
    case Bk.Term.App{_, +f, +x}:
      mb.nsz.two(Pg.Term.size(f), Pg.Term.size(x), PG.Nsz(f, PG.Nsz(x, n)), PG.Nsz(x, n), n, mb.size.nsz(f, PG.Nsz(x, n)), mb.size.nsz(x, n))
    case Bk.Term.Sig{_, +A0, +B0}:
      mb.nsz.two(Pg.Term.size(A0), Pg.Term.size(B0), PG.Nsz(A0, PG.Nsz(B0, n)), PG.Nsz(B0, n), n, mb.size.nsz(A0, PG.Nsz(B0, n)), mb.size.nsz(B0, n))
    case Bk.Term.Tup{_, +a, +b}:
      mb.nsz.two(Pg.Term.size(a), Pg.Term.size(b), PG.Nsz(a, PG.Nsz(b, n)), PG.Nsz(b, n), n, mb.size.nsz(a, PG.Nsz(b, n)), mb.size.nsz(b, n))
    case Bk.Term.Prj{+h}:
      Equal.cong(Nat, Nat, x => 1n+x, PG.Nsz(h, n), Nat.add(Pg.Term.size(h), n), mb.size.nsz(h, n))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      mb.nsz.two(Pg.Term.size(h), Pg.Term.size(m), PG.Nsz(h, PG.Nsz(m, n)), PG.Nsz(m, n), n, mb.size.nsz(h, PG.Nsz(m, n)), mb.size.nsz(m, n))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      mb.nsz.three(Pg.Term.size(a), Pg.Term.size(b), Pg.Term.size(T), PG.Nsz(a, PG.Nsz(b, PG.Nsz(T, n))), PG.Nsz(b, PG.Nsz(T, n)),
        PG.Nsz(T, n), n, mb.size.nsz(a, PG.Nsz(b, PG.Nsz(T, n))), mb.size.nsz(b, PG.Nsz(T, n)), mb.size.nsz(T, n))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      mb.nsz.three(Pg.Term.size(e), Pg.Term.size(P), Pg.Term.size(f), PG.Nsz(e, PG.Nsz(P, PG.Nsz(f, n))), PG.Nsz(P, PG.Nsz(f, n)),
        PG.Nsz(f, n), n, mb.size.nsz(e, PG.Nsz(P, PG.Nsz(f, n))), mb.size.nsz(P, PG.Nsz(f, n)), mb.size.nsz(f, n))

def mb.ft.k(+A0: Nat, +X: Nat, +k: Nat, h: N.Le(A0, X)) -> N.Le(3n+A0, Pg.Form.size.ctor(k, X)):
  N.le_trans(A0, X, Nat.add(k, X), h, N.le_add_l(k, X))

def mb.ft.two(+A0: Nat, +B0: Nat, +X: Nat, +Y: Nat, +E: Nat, ha: N.Le(A0, X), hb: N.Le(B0, Y)) ->
  N.Le(Nat.add(A0, B0), Nat.add(E, Nat.add(X, Y))):
  N.le_trans(Nat.add(A0, B0), Nat.add(X, Y), Nat.add(E, Nat.add(X, Y)), N.add_mono(A0, X, B0, Y, ha, hb), N.le_add_l(E, Nat.add(X, Y)))

def mb.ft.ge(t: Bk.Term) -> N.Le(mb.Tri(Pg.Term.size(t)), Pg.Form.size.term(t)):
  match t:
    case Bk.Term.Var{_}:
      Unit{}
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Nat, mb.Tri(Nat.add(Pg.Term.size(x), Pg.Term.size(T))), Nat.add(mb.Tri(Pg.Term.size(x)), mb.Tri(Pg.Term.size(T))), mb.tri_add(Pg.Term.size(x), Pg.Term.size(T))) :
        N.Le(3n+_, Pg.Form.size.ctor(2n, Nat.add(Pg.Form.size.term(x), Pg.Form.size.term(T))))
      mb.ft.k(Nat.add(mb.Tri(Pg.Term.size(x)), mb.Tri(Pg.Term.size(T))), Nat.add(Pg.Form.size.term(x), Pg.Form.size.term(T)), 2n,
        N.add_mono(mb.Tri(Pg.Term.size(x)), Pg.Form.size.term(x), mb.Tri(Pg.Term.size(T)), Pg.Form.size.term(T), mb.ft.ge(x), mb.ft.ge(T)))
    case Bk.Term.Let{_, +v, +f}:
      %Equal.sym(Nat, mb.Tri(Nat.add(Pg.Term.size(v), Pg.Term.size(f))), Nat.add(mb.Tri(Pg.Term.size(v)), mb.Tri(Pg.Term.size(f))), mb.tri_add(Pg.Term.size(v), Pg.Term.size(f))) :
        N.Le(3n+_, Pg.Form.size.ctor(3n, 3n+Nat.add(Pg.Form.size.term(v), Pg.Form.size.term(f))))
      mb.ft.k(Nat.add(mb.Tri(Pg.Term.size(v)), mb.Tri(Pg.Term.size(f))), 3n+Nat.add(Pg.Form.size.term(v), Pg.Form.size.term(f)), 3n,
        mb.ft.two(mb.Tri(Pg.Term.size(v)), mb.Tri(Pg.Term.size(f)), Pg.Form.size.term(v), Pg.Form.size.term(f), 3n, mb.ft.ge(v), mb.ft.ge(f)))
    case Bk.Term.Typ{+q}:
      mb.ft.k(mb.Tri(Pg.Term.size(q)), Pg.Form.size.term(q), 1n, mb.ft.ge(q))
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Nat, mb.Tri(Nat.add(Pg.Term.size(a), Pg.Term.size(b))), Nat.add(mb.Tri(Pg.Term.size(a)), mb.Tri(Pg.Term.size(b))), mb.tri_add(Pg.Term.size(a), Pg.Term.size(b))) :
        N.Le(3n+_, Pg.Form.size.ctor(2n, Nat.add(Pg.Form.size.term(a), Pg.Form.size.term(b))))
      mb.ft.k(Nat.add(mb.Tri(Pg.Term.size(a)), mb.Tri(Pg.Term.size(b))), Nat.add(Pg.Form.size.term(a), Pg.Form.size.term(b)), 2n,
        N.add_mono(mb.Tri(Pg.Term.size(a)), Pg.Form.size.term(a), mb.Tri(Pg.Term.size(b)), Pg.Form.size.term(b), mb.ft.ge(a), mb.ft.ge(b)))
    case Bk.Term.All{_, +A0, +B0}:
      %Equal.sym(Nat, mb.Tri(Nat.add(Pg.Term.size(A0), Pg.Term.size(B0))), Nat.add(mb.Tri(Pg.Term.size(A0)), mb.Tri(Pg.Term.size(B0))), mb.tri_add(Pg.Term.size(A0), Pg.Term.size(B0))) :
        N.Le(3n+_, Pg.Form.size.ctor(3n, 3n+Nat.add(Pg.Form.size.term(A0), Pg.Form.size.term(B0))))
      mb.ft.k(Nat.add(mb.Tri(Pg.Term.size(A0)), mb.Tri(Pg.Term.size(B0))), 3n+Nat.add(Pg.Form.size.term(A0), Pg.Form.size.term(B0)), 3n,
        mb.ft.two(mb.Tri(Pg.Term.size(A0)), mb.Tri(Pg.Term.size(B0)), Pg.Form.size.term(A0), Pg.Form.size.term(B0), 3n, mb.ft.ge(A0), mb.ft.ge(B0)))
    case Bk.Term.Lam{_, +f}:
      mb.ft.k(mb.Tri(Pg.Term.size(f)), 3n+Pg.Form.size.term(f), 2n,
        N.le_trans(mb.Tri(Pg.Term.size(f)), Pg.Form.size.term(f), 3n+Pg.Form.size.term(f), mb.ft.ge(f), N.le_add_l(3n, Pg.Form.size.term(f))))
    case Bk.Term.App{_, +f, +x}:
      %Equal.sym(Nat, mb.Tri(Nat.add(Pg.Term.size(f), Pg.Term.size(x))), Nat.add(mb.Tri(Pg.Term.size(f)), mb.Tri(Pg.Term.size(x))), mb.tri_add(Pg.Term.size(f), Pg.Term.size(x))) :
        N.Le(3n+_, Pg.Form.size.ctor(3n, 3n+Nat.add(Pg.Form.size.term(f), Pg.Form.size.term(x))))
      mb.ft.k(Nat.add(mb.Tri(Pg.Term.size(f)), mb.Tri(Pg.Term.size(x))), 3n+Nat.add(Pg.Form.size.term(f), Pg.Form.size.term(x)), 3n,
        mb.ft.two(mb.Tri(Pg.Term.size(f)), mb.Tri(Pg.Term.size(x)), Pg.Form.size.term(f), Pg.Form.size.term(x), 3n, mb.ft.ge(f), mb.ft.ge(x)))
    case Bk.Term.Sig{_, +A0, +B0}:
      %Equal.sym(Nat, mb.Tri(Nat.add(Pg.Term.size(A0), Pg.Term.size(B0))), Nat.add(mb.Tri(Pg.Term.size(A0)), mb.Tri(Pg.Term.size(B0))), mb.tri_add(Pg.Term.size(A0), Pg.Term.size(B0))) :
        N.Le(3n+_, Pg.Form.size.ctor(3n, 3n+Nat.add(Pg.Form.size.term(A0), Pg.Form.size.term(B0))))
      mb.ft.k(Nat.add(mb.Tri(Pg.Term.size(A0)), mb.Tri(Pg.Term.size(B0))), 3n+Nat.add(Pg.Form.size.term(A0), Pg.Form.size.term(B0)), 3n,
        mb.ft.two(mb.Tri(Pg.Term.size(A0)), mb.Tri(Pg.Term.size(B0)), Pg.Form.size.term(A0), Pg.Form.size.term(B0), 3n, mb.ft.ge(A0), mb.ft.ge(B0)))
    case Bk.Term.Tup{_, +a, +b}:
      %Equal.sym(Nat, mb.Tri(Nat.add(Pg.Term.size(a), Pg.Term.size(b))), Nat.add(mb.Tri(Pg.Term.size(a)), mb.Tri(Pg.Term.size(b))), mb.tri_add(Pg.Term.size(a), Pg.Term.size(b))) :
        N.Le(3n+_, Pg.Form.size.ctor(3n, 3n+Nat.add(Pg.Form.size.term(a), Pg.Form.size.term(b))))
      mb.ft.k(Nat.add(mb.Tri(Pg.Term.size(a)), mb.Tri(Pg.Term.size(b))), 3n+Nat.add(Pg.Form.size.term(a), Pg.Form.size.term(b)), 3n,
        mb.ft.two(mb.Tri(Pg.Term.size(a)), mb.Tri(Pg.Term.size(b)), Pg.Form.size.term(a), Pg.Form.size.term(b), 3n, mb.ft.ge(a), mb.ft.ge(b)))
    case Bk.Term.Prj{+h}:
      mb.ft.k(mb.Tri(Pg.Term.size(h)), Pg.Form.size.term(h), 1n, mb.ft.ge(h))
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Lab{_}:
      Unit{}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Nat, mb.Tri(Nat.add(Pg.Term.size(h), Pg.Term.size(m))), Nat.add(mb.Tri(Pg.Term.size(h)), mb.Tri(Pg.Term.size(m))), mb.tri_add(Pg.Term.size(h), Pg.Term.size(m))) :
        N.Le(3n+_, Pg.Form.size.ctor(3n, Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(h), Pg.Form.size.term(m)))))
      mb.ft.k(Nat.add(mb.Tri(Pg.Term.size(h)), mb.Tri(Pg.Term.size(m))), Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(h), Pg.Form.size.term(m))), 3n,
        mb.ft.two(mb.Tri(Pg.Term.size(h)), mb.Tri(Pg.Term.size(m)), Pg.Form.size.term(h), Pg.Form.size.term(m), Pg.Form.size.name(k), mb.ft.ge(h), mb.ft.ge(m)))
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{+a, +b, +T}:
      +sa = Pg.Term.size(a)
      +sb = Pg.Term.size(b)
      +sT = Pg.Term.size(T)
      %Equal.sym(Nat, mb.Tri(Nat.add(sa, Nat.add(sb, sT))), Nat.add(mb.Tri(sa), mb.Tri(Nat.add(sb, sT))), mb.tri_add(sa, Nat.add(sb, sT))) :
        N.Le(3n+_, Pg.Form.size.ctor(3n, Nat.add(Pg.Form.size.term(a), Nat.add(Pg.Form.size.term(b), Pg.Form.size.term(T)))))
      %Equal.sym(Nat, mb.Tri(Nat.add(sb, sT)), Nat.add(mb.Tri(sb), mb.Tri(sT)), mb.tri_add(sb, sT)) :
        N.Le(3n+Nat.add(mb.Tri(sa), _), Pg.Form.size.ctor(3n, Nat.add(Pg.Form.size.term(a), Nat.add(Pg.Form.size.term(b), Pg.Form.size.term(T)))))
      mb.ft.k(Nat.add(mb.Tri(sa), Nat.add(mb.Tri(sb), mb.Tri(sT))), Nat.add(Pg.Form.size.term(a), Nat.add(Pg.Form.size.term(b), Pg.Form.size.term(T))), 3n,
        N.add_mono(mb.Tri(sa), Pg.Form.size.term(a), Nat.add(mb.Tri(sb), mb.Tri(sT)), Nat.add(Pg.Form.size.term(b), Pg.Form.size.term(T)), mb.ft.ge(a),
          N.add_mono(mb.Tri(sb), Pg.Form.size.term(b), mb.Tri(sT), Pg.Form.size.term(T), mb.ft.ge(b), mb.ft.ge(T))))
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{+e, +P, +f}:
      +se = Pg.Term.size(e)
      +sP = Pg.Term.size(P)
      +sf = Pg.Term.size(f)
      %Equal.sym(Nat, mb.Tri(Nat.add(se, Nat.add(sP, sf))), Nat.add(mb.Tri(se), mb.Tri(Nat.add(sP, sf))), mb.tri_add(se, Nat.add(sP, sf))) :
        N.Le(3n+_, Pg.Form.size.ctor(3n, Nat.add(Pg.Form.size.term(e), Nat.add(Pg.Form.size.term(P), Pg.Form.size.term(f)))))
      %Equal.sym(Nat, mb.Tri(Nat.add(sP, sf)), Nat.add(mb.Tri(sP), mb.Tri(sf)), mb.tri_add(sP, sf)) :
        N.Le(3n+Nat.add(mb.Tri(se), _), Pg.Form.size.ctor(3n, Nat.add(Pg.Form.size.term(e), Nat.add(Pg.Form.size.term(P), Pg.Form.size.term(f)))))
      mb.ft.k(Nat.add(mb.Tri(se), Nat.add(mb.Tri(sP), mb.Tri(sf))), Nat.add(Pg.Form.size.term(e), Nat.add(Pg.Form.size.term(P), Pg.Form.size.term(f))), 3n,
        N.add_mono(mb.Tri(se), Pg.Form.size.term(e), Nat.add(mb.Tri(sP), mb.Tri(sf)), Nat.add(Pg.Form.size.term(P), Pg.Form.size.term(f)), mb.ft.ge(e),
          N.add_mono(mb.Tri(sP), Pg.Form.size.term(P), mb.Tri(sf), Pg.Form.size.term(f), mb.ft.ge(P), mb.ft.ge(f))))

def mb.csz_le_2nsz(t: Bk.Term, +a: Nat, +b: Nat, h: N.Le(a, Nat.mul(2n, b))) ->
  N.Le(PG.Csz(t, a), Nat.mul(2n, PG.Nsz(t, b))):
  match t:
    case Bk.Term.Var{_}:
      mb.le_mul2_1(a, b, h)
    case Bk.Term.Ref{_}:
      mb.le_mul2_1(a, b, h)
    case Bk.Term.Ann{+x, +T}:
      mb.le_mul2_1(PG.Csz(x, PG.Csz(T, a)), PG.Nsz(x, PG.Nsz(T, b)),
        mb.csz_le_2nsz(x, PG.Csz(T, a), PG.Nsz(T, b), mb.csz_le_2nsz(T, a, b, h)))
    case Bk.Term.Let{_, +v, +f}:
      mb.le_mul2_1(PG.Csz(v, PG.Csz(f, a)), PG.Nsz(v, PG.Nsz(f, b)),
        mb.csz_le_2nsz(v, PG.Csz(f, a), PG.Nsz(f, b), mb.csz_le_2nsz(f, a, b, h)))
    case Bk.Term.Typ{+q}:
      mb.le_mul2_1(PG.Csz(q, a), PG.Nsz(q, b), mb.csz_le_2nsz(q, a, b, h))
    case Bk.Term.Min{+x, +y}:
      mb.le_mul2_1(PG.Csz(x, PG.Csz(y, a)), PG.Nsz(x, PG.Nsz(y, b)),
        mb.csz_le_2nsz(x, PG.Csz(y, a), PG.Nsz(y, b), mb.csz_le_2nsz(y, a, b, h)))
    case Bk.Term.All{_, +A0, +B0}:
      mb.le_mul2_1(PG.Csz(A0, PG.Csz(B0, a)), PG.Nsz(A0, PG.Nsz(B0, b)),
        mb.csz_le_2nsz(A0, PG.Csz(B0, a), PG.Nsz(B0, b), mb.csz_le_2nsz(B0, a, b, h)))
    case Bk.Term.Lam{_, +f}:
      mb.le_mul2_1(PG.Csz(f, a), PG.Nsz(f, b), mb.csz_le_2nsz(f, a, b, h))
    case Bk.Term.App{_, +f, +x}:
      mb.le_mul2_1(PG.Csz(f, PG.Csz(x, a)), PG.Nsz(f, PG.Nsz(x, b)),
        mb.csz_le_2nsz(f, PG.Csz(x, a), PG.Nsz(x, b), mb.csz_le_2nsz(x, a, b, h)))
    case Bk.Term.Sig{_, +A0, +B0}:
      mb.le_mul2_1(PG.Csz(A0, PG.Csz(B0, a)), PG.Nsz(A0, PG.Nsz(B0, b)),
        mb.csz_le_2nsz(A0, PG.Csz(B0, a), PG.Nsz(B0, b), mb.csz_le_2nsz(B0, a, b, h)))
    case Bk.Term.Tup{_, +x, +y}:
      mb.le_mul2_1(PG.Csz(x, PG.Csz(y, a)), PG.Nsz(x, PG.Nsz(y, b)),
        mb.csz_le_2nsz(x, PG.Csz(y, a), PG.Nsz(y, b), mb.csz_le_2nsz(y, a, b, h)))
    case Bk.Term.Prj{+g}:
      mb.le_mul2_1(PG.Csz(g, a), PG.Nsz(g, b), mb.csz_le_2nsz(g, a, b, h))
    case Bk.Term.Enu{_}:
      mb.le_mul2_1(a, b, h)
    case Bk.Term.Lab{_}:
      mb.le_mul2_1(a, b, h)
    case Bk.Term.Mat{_, +g, +m}:
      mb.le_mul2_2(PG.Csz(g, PG.Csz(m, a)), PG.Nsz(g, PG.Nsz(m, b)),
        mb.csz_le_2nsz(g, PG.Csz(m, a), PG.Nsz(m, b), mb.csz_le_2nsz(m, a, b, h)))
    case Bk.Term.Efq{}:
      mb.le_mul2_1(a, b, h)
    case Bk.Term.Eql{+x, +y, +T}:
      mb.le_mul2_2(PG.Csz(x, PG.Csz(y, PG.Csz(T, a))), PG.Nsz(x, PG.Nsz(y, PG.Nsz(T, b))),
        mb.csz_le_2nsz(x, PG.Csz(y, PG.Csz(T, a)), PG.Nsz(y, PG.Nsz(T, b)),
          mb.csz_le_2nsz(y, PG.Csz(T, a), PG.Nsz(T, b), mb.csz_le_2nsz(T, a, b, h))))
    case Bk.Term.Rfl{}:
      mb.le_mul2_1(a, b, h)
    case Bk.Term.Rwt{+e, +P, +f}:
      mb.le_mul2_2(PG.Csz(e, PG.Csz(P, PG.Csz(f, a))), PG.Nsz(e, PG.Nsz(P, PG.Nsz(f, b))),
        mb.csz_le_2nsz(e, PG.Csz(P, PG.Csz(f, a)), PG.Nsz(P, PG.Nsz(f, b)),
          mb.csz_le_2nsz(P, PG.Csz(f, a), PG.Nsz(f, b), mb.csz_le_2nsz(f, a, b, h))))

def mb.cl_le_2bl(ds: List<&2, Bk.Def>, +a: Nat, +b: Nat, h: N.Le(a, Nat.mul(2n, b))) ->
  N.Le(PG.Cl(ds, a), Nat.mul(2n, PG.Bl(ds, b))):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      mb.csz_le_2nsz(v, PG.Cl(rest, a), PG.Bl(rest, b), mb.cl_le_2bl(rest, a, b, h))

def mb.k.le(+ds: List<&2, Bk.Def>, +k: U32,
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}) ->
  N.Le(U32.to_nat(k), Nat.add(307n, Nat.mul(2n, PG.Bl(ds, 0n)))):
  +cells = Mc.Img.cells(ds)
  %Equal.sym(U32, k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), ek) : N.Le(U32.to_nat(_), Nat.add(307n, Nat.mul(2n, PG.Bl(ds, 0n))))
  N.le_trans(U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), List.length(&2, Cr.Cir.Cell, cells),
    Nat.add(307n, Nat.mul(2n, PG.Bl(ds, 0n))), PG.enc_len_le(cells),
    N.le_trans(List.length(&2, Cr.Cir.Cell, cells), Nat.add(307n, PG.Cl(ds, 0n)), Nat.add(307n, Nat.mul(2n, PG.Bl(ds, 0n))),
      PG.cells_len(ds),
      N.add_mono(307n, 307n, PG.Cl(ds, 0n), Nat.mul(2n, PG.Bl(ds, 0n)), N.le_refl(307n), mb.cl_le_2bl(ds, 0n, 0n, Unit{}))))

def mb.big.go(ds: List<&2, Bk.Def>, +a: Nat) -> N.Le(Me.Defs.big(ds), PG.Bl(ds, a)):
  match ds:
    case Nil{}:
      N.le_zero(a)
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +sv = Pg.Term.size(v)
      +b = PG.Bl(rest, a)
      N.le_rw_r(Nat.max(sv, Me.Defs.big(rest)), Nat.add(sv, b), PG.Nsz(v, b), Equal.sym(Nat, PG.Nsz(v, b), Nat.add(sv, b), mb.size.nsz(v, b)),
        mb.max.le(sv, Me.Defs.big(rest), Nat.add(sv, b), N.le_add_r(sv, b),
          N.le_trans(Me.Defs.big(rest), b, Nat.add(sv, b), mb.big.go(rest, a), N.le_add_l(sv, b))))

def mb.big.le(+ds: List<&2, Bk.Def>) -> N.Le(Me.Defs.big(ds), PG.Bl(ds, 0n)):
  mb.big.go(ds, 0n)

def mb.w.go(ds: List<&2, Bk.Def>, +a: Nat) -> N.Le(mb.Tri(PG.Bl(ds, a)), Nat.add(Pg.Form.size.defs(ds), mb.Tri(a))):
  match ds:
    case Nil{}:
      N.le_add_l(3n, mb.Tri(a))
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      +b = PG.Bl(rest, a)
      +fv = Pg.Form.size.term(v)
      +fr = Pg.Form.size.defs(rest)
      +X = Pg.Form.size.ctor(4n, 3n+Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(T), fv)))
      +hX = N.le_trans(fv, Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(T), fv)), X,
        N.le_trans(fv, Nat.add(Pg.Form.size.term(T), fv), Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(T), fv)),
          N.le_add_l(Pg.Form.size.term(T), fv), N.le_add_l(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(T), fv))),
        N.le_add_l(10n, Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(T), fv))))
      +e1 = Equal.trans(Nat, mb.Tri(PG.Nsz(v, b)), mb.Tri(Nat.add(Pg.Term.size(v), b)), Nat.add(mb.Tri(Pg.Term.size(v)), mb.Tri(b)),
        Equal.cong(Nat, Nat, x => mb.Tri(x), PG.Nsz(v, b), Nat.add(Pg.Term.size(v), b), mb.size.nsz(v, b)), mb.tri_add(Pg.Term.size(v), b))
      +h1 = N.add_mono(mb.Tri(Pg.Term.size(v)), X, mb.Tri(b), Nat.add(fr, mb.Tri(a)), N.le_trans(mb.Tri(Pg.Term.size(v)), fv, X, mb.ft.ge(v), hX), mb.w.go(rest, a))
      +h2 = N.le_rw_r(Nat.add(mb.Tri(Pg.Term.size(v)), mb.Tri(b)), Nat.add(X, Nat.add(fr, mb.Tri(a))), Nat.add(Nat.add(X, fr), mb.Tri(a)),
        Equal.sym(Nat, Nat.add(Nat.add(X, fr), mb.Tri(a)), Nat.add(X, Nat.add(fr, mb.Tri(a))), N.add_assoc(X, fr, mb.Tri(a))), h1)
      N.le_rw_l(Nat.add(mb.Tri(Pg.Term.size(v)), mb.Tri(b)), mb.Tri(PG.Nsz(v, b)), Nat.add(5n+Nat.add(X, fr), mb.Tri(a)),
        Equal.sym(Nat, mb.Tri(PG.Nsz(v, b)), Nat.add(mb.Tri(Pg.Term.size(v)), mb.Tri(b)), e1),
        N.le_trans(Nat.add(mb.Tri(Pg.Term.size(v)), mb.Tri(b)), Nat.add(Nat.add(X, fr), mb.Tri(a)), Nat.add(5n+Nat.add(X, fr), mb.Tri(a)), h2,
          N.le_add_l(5n, Nat.add(Nat.add(X, fr), mb.Tri(a)))))

def mb.w.le(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  N.Le(Nat.mul(3n, PG.Bl(ds, 0n)), Pg.Program.size(p)):
  +b = PG.Bl(ds, 0n)
  +f = Pg.Form.size.defs(ds)
  +h = N.le_rw_r(mb.Tri(b), Nat.add(f, mb.Tri(0n)), f, N.add_zero(f), mb.w.go(ds, 0n))
  N.le_rw_r(Nat.mul(3n, b), f, Pg.Program.size(p), N.size.eq(p, ds, rd),
    N.le_rw_l(mb.Tri(b), Nat.mul(3n, b), f, Equal.sym(Nat, Nat.mul(3n, b), mb.Tri(b), mb.mul3(b)), h))

# The first cell

def mb.len.con(b: Bool, +rest: List<&2, Word(8n)>, +n: U32, +len: U32,
  e: {Wa.Wasm.length32.if(b, u => Wa.Wasm.length32.go(rest, U32.inc(n))) == Some{len} : Maybe<&2, U32>},
  ih: {Wa.Wasm.length32.go(rest, U32.inc(n)) == Some{len} : Maybe<&2, U32>} ->
    N.Le(U32.to_nat(len), Nat.add(U32.to_nat(U32.inc(n)), List.length(&2, Word(8n), rest)))) ->
  N.Le(U32.to_nat(len), Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest))):
  match b:
    case True{}:
      Empty.absurd(N.Le(U32.to_nat(len), Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest))), cf.none_some(len, e))
    case False{}:
      +l = List.length(&2, Word(8n), rest)
      %Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n+l), 1n+Nat.add(U32.to_nat(n), l), N.add_succ_r(U32.to_nat(n), l)) : N.Le(U32.to_nat(len), _)
      N.le_trans(U32.to_nat(len), Nat.add(U32.to_nat(U32.inc(n)), l), 1n+Nat.add(U32.to_nat(n), l), ih(e),
        N.add_mono(U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), l, l, N.U32.inc_le(n), N.le_refl(l)))

def mb.len.go(xs: List<&2, Word(8n)>, +n: U32, +len: U32, e: {Wa.Wasm.length32.go(xs, n) == Some{len} : Maybe<&2, U32>}) ->
  N.Le(U32.to_nat(len), Nat.add(U32.to_nat(n), List.length(&2, Word(8n), xs))):
  match xs:
    case Nil{}:
      +enl = cf.some_inj(n, len, e)
      %enl : N.Le(U32.to_nat(_), Nat.add(U32.to_nat(n), 0n))
      N.le_add_r(U32.to_nat(n), 0n)
    case Con{_, +rest}:
      mb.len.con(U32.is_eq(n, 4294967295), rest, n, len, e, e2 => mb.len.go(rest, U32.inc(n), len, e2))

def mb.len.le(+i: List<&2, Word(8n)>, +len: U32,
  el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>}) ->
  N.Le(U32.to_nat(len), List.length(&2, Word(8n), i)):
  +l = List.length(&2, Word(8n), i)
  N.le_rw_r(U32.to_nat(len), Nat.add(U32.to_nat(0), l), l, N.zero_add(l), mb.len.go(i, 0, len, el))

def mb.wadd.le(+n: Nat, +a: Word(n), +b: Word(n)) ->
  N.Le(Word.to_nat(n, Word.add(n, a, b)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))):
  +X = Word.to_nat(n, Word.adc(n, a, b, False{}, False{}))
  +Dc = N.D(n, Z.H.bn(Z.H.cout(n, a, b, False{})))
  N.le_rw_r(X, Nat.add(X, Dc), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), Z.H.adc(n, a, b, False{}), N.le_add_r(X, Dc))

def mb.add.le(+a: U32, +b: U32) -> N.Le(U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b))):
  match a b:
    case U32{+x} U32{+y}:
      mb.wadd.le(32n, x, y)

def mb.shl.le(+n: Nat, +w: Word(n)) -> N.Le(Word.to_nat(n, Word.shl(n, w)), Nat.double(Word.to_nat(n, w))):
  +X = Word.to_nat(n, Word.shl.put(n, False{}, w))
  +Dc = N.D(n, Z.H.bn(cf.pout(n, False{}, w)))
  %Equal.sym(Word(n), Word.shl(n, w), Word.shl.put(n, False{}, w), cf.shl_eq_put(n, w)) :
    N.Le(Word.to_nat(n, _), Nat.double(Word.to_nat(n, w)))
  N.le_rw_r(X, Nat.add(X, Dc), Nat.double(Word.to_nat(n, w)), cf.shl_put(n, False{}, w), N.le_add_r(X, Dc))

def mb.u32_shl_le(s: U32) -> N.Le(U32.to_nat(U32.shl(s)), Nat.double(U32.to_nat(s))):
  match s:
    case U32{+sw}:
      mb.shl.le(32n, sw)

def mb.shln.le(j: Nat, +u: U32) -> N.Le(U32.to_nat(U32.shln(u, j)), N.D(j, U32.to_nat(u))):
  match j:
    case 0n:
      N.le_refl(U32.to_nat(u))
    case 1n+(+q):
      +s = U32.shln(u, q)
      N.le_trans(U32.to_nat(U32.shl(s)), Nat.double(U32.to_nat(s)), Nat.double(N.D(q, U32.to_nat(u))),
        mb.u32_shl_le(s), N.double_mono(U32.to_nat(s), N.D(q, U32.to_nat(u)), mb.shln.le(q, u)))

def mb.at.le(+c: U32) -> N.Le(U32.to_nat(Cr.Cir.at(c)), N.D(4n, U32.to_nat(c))):
  mb.shln.le(4n, c)

def mb.rel_nge(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_ge(c) == False{} : Bool}) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      r
    case EQ{}:
      K.bool.tf(N.Le(1n+x, y), e)
    case GT{}:
      K.bool.tf(N.Le(1n+x, y), e)

def mb.first.le.t(+k: U32, +first: U32, +L: Nat, ef: {first == U32.inc(k) : U32}) ->
  N.Le(U32.to_nat(first), 1n+Nat.add(U32.to_nat(k), L)):
  %Equal.sym(U32, first, U32.inc(k), ef) : N.Le(U32.to_nat(_), 1n+Nat.add(U32.to_nat(k), L))
  N.le_trans(U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), 1n+Nat.add(U32.to_nat(k), L), N.U32.inc_le(k), N.le_add_r(U32.to_nat(k), L))

def mb.first.le.f(+k: U32, +E: U32, +first: U32, +L: Nat,
  hE: N.Le(U32.to_nat(E), Nat.add(N.D(4n, 1n+U32.to_nat(k)), L)),
  eb: {U32.is_ge(Cr.Cir.at(U32.inc(k)), E) == False{} : Bool},
  ef: {first == U32.inc(U32.shrn(U32.sub(E, 1), 4n)) : U32}) -> N.Le(U32.to_nat(first), 1n+Nat.add(U32.to_nat(k), L)):
  +K0 = U32.to_nat(k)
  +A0 = Cr.Cir.at(U32.inc(k))
  +En = U32.to_nat(E)
  +hlt = mb.rel_nge(U32.cmp(A0, E), U32.to_nat(A0), En, N.U32.rel(A0, E), eb)
  +hE2 = N.le_trans(1n, 1n+U32.to_nat(A0), En, N.le_zero(U32.to_nat(A0)), hlt)
  +X = U32.sub(E, 1)
  +eX = Z.dec.nat(E, hE2)
  +D0 = U32.shrn(X, 4n)
  +Q0 = U32.to_nat(D0)
  +h3 = N.le_rw_r(1n+N.D(4n, Q0), 1n+U32.to_nat(X), En, eX, Z.shrn.le(4n, X))
  +M = Nat.add(1n+K0, L)
  +h5 = N.le_rw_r(Nat.add(N.D(4n, 1n+K0), L), Nat.add(N.D(4n, 1n+K0), N.D(4n, L)), N.D(4n, M),
    mb.D_plus(4n, 1n+K0, L),
    N.add_mono(N.D(4n, 1n+K0), N.D(4n, 1n+K0), L, N.D(4n, L), N.le_refl(N.D(4n, 1n+K0)), mb.le_D4(L)))
  +hQ = Z.dlt(4n, Q0, M, N.le_trans(1n+N.D(4n, Q0), En, N.D(4n, M), h3, N.le_trans(En, Nat.add(N.D(4n, 1n+K0), L), N.D(4n, M), hE, h5)))
  %Equal.sym(U32, first, U32.inc(D0), ef) : N.Le(U32.to_nat(_), 1n+Nat.add(K0, L))
  N.le_trans(U32.to_nat(U32.inc(D0)), 1n+Q0, 1n+Nat.add(K0, L), N.U32.inc_le(D0), hQ)

def mb.first.of(b: Bool, +k: U32, +E: U32, +first: U32, +L: Nat,
  hE: N.Le(U32.to_nat(E), Nat.add(N.D(4n, 1n+U32.to_nat(k)), L)),
  eb: {U32.is_ge(Cr.Cir.at(U32.inc(k)), E) == b : Bool},
  ef: {first == Bool.pick(U32, b, U32.inc(k), U32.inc(U32.shrn(U32.sub(E, 1), 4n))) : U32}) ->
  N.Le(U32.to_nat(first), 1n+Nat.add(U32.to_nat(k), L)):
  match b:
    case True{}:
      mb.first.le.t(k, first, L, ef)
    case False{}:
      mb.first.le.f(k, E, first, L, hE, eb, ef)

def mb.first.le(+i: List<&2, Word(8n)>, +k: U32, +len: U32, +first: U32,
  el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>},
  ef: {first == Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)) : U32}) ->
  N.Le(U32.to_nat(first), 1n+Nat.add(U32.to_nat(k), List.length(&2, Word(8n), i))):
  +K0 = U32.to_nat(k)
  +L = List.length(&2, Word(8n), i)
  +E = U32.add(Cr.Cir.input.at(k), len)
  +ha = N.le_trans(U32.to_nat(Cr.Cir.at(U32.inc(k))), N.D(4n, U32.to_nat(U32.inc(k))), N.D(4n, 1n+K0), mb.at.le(U32.inc(k)),
    me.D_mono(4n, U32.to_nat(U32.inc(k)), 1n+K0, N.U32.inc_le(k)))
  +hE = N.le_trans(U32.to_nat(E), Nat.add(U32.to_nat(Cr.Cir.input.at(k)), U32.to_nat(len)), Nat.add(N.D(4n, 1n+K0), L),
    mb.add.le(Cr.Cir.input.at(k), len),
    N.add_mono(U32.to_nat(Cr.Cir.at(U32.inc(k))), N.D(4n, 1n+K0), U32.to_nat(len), L, ha, mb.len.le(i, len, el)))
  mb.first.of(U32.is_ge(Cr.Cir.at(U32.inc(k)), E), k, E, first, L, hE, {==}, ef)

# Peak and Room

def mb.peak.ge(+ds: List<&2, Bk.Def>, +C: Nat, +S0: Nat, +a: Nat, h: N.Le(a, Nat.add(C, Nat.mul(3n, S0)))) -> N.Le(a, Me.Peak(ds, C, S0)):
  +L4 = Nat.mul(4n, Me.Defs.big(ds))
  +S3 = Nat.mul(3n, S0)
  +SH = Nat.add(S3, Me.Half(S0))
  +hs = N.le_trans(S3, SH, Nat.add(16n, Nat.add(SH, L4)), N.le_add_r(S3, Me.Half(S0)),
    N.le_trans(SH, Nat.add(SH, L4), Nat.add(16n, Nat.add(SH, L4)), N.le_add_r(SH, L4), N.le_add_l(16n, Nat.add(SH, L4))))
  N.le_trans(a, Nat.add(C, S3), Me.Peak(ds, C, S0), h, N.add_mono(C, C, S3, Nat.add(16n, Nat.add(SH, L4)), N.le_refl(C), hs))

def mb.need.peak(+ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +s: A.AS, +C: Nat, +S0: Nat,
  hst: N.Le(Me.Stat(st), C),
  ht: N.Le(Pg.Term.size(A.AS.term(s)), S0),
  hu: N.Le(Me.StepSize(ds, A.AS.term(s)), S0)) ->
  N.Le(Me.Need(ds, st, s), Me.Peak(ds, C, S0)):
  +t = A.AS.term(s)
  +M = Nat.max(Pg.Term.size(t), Me.StepSize(ds, t))
  +hM = mb.max.le(Pg.Term.size(t), Me.StepSize(ds, t), S0, ht, hu)
  +L4 = Nat.mul(4n, Me.Defs.big(ds))
  +MH = Nat.add(Nat.mul(3n, M), Me.Half(M))
  +SH = Nat.add(Nat.mul(3n, S0), Me.Half(S0))
  N.add_mono(Me.Stat(st), C, Nat.add(16n, Nat.add(MH, L4)),
    Nat.add(16n, Nat.add(SH, L4)), hst,
    N.add_mono(16n, 16n, Nat.add(MH, L4), Nat.add(SH, L4), N.le_refl(16n),
      N.add_mono(MH, SH, L4, L4,
        N.add_mono(Nat.mul(3n, M), Nat.mul(3n, S0), Me.Half(M), Me.Half(S0), N.mul_mono_r(3n, M, S0, hM), mb.half_mono(M, S0, hM)),
        N.le_refl(L4))))

def mb.budget.room(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +st: Cr.Cir.State, +s: A.AS, +X: Nat, +C: Nat, +S0: Nat,
  +hf0: N.Le(U32.to_nat(first), X),
  +hfi: {Lg.St.first(st) == first : U32},
  hst: N.Le(Me.Stat(st), C),
  +ht: N.Le(Pg.Term.size(A.AS.term(s)), S0),
  hu: N.Le(Me.StepSize(ds, A.AS.term(s)), S0),
  hm: N.Le(Me.Mem.cells(st), Me.Peak(ds, C, S0))) ->
  N.Le(Me.Budget(I.Cx.of(ds, k, first), st, s), mb.Room(ds, X, C, S0)):
  +FI = U32.to_nat(first)
  +FIs = U32.to_nat(Lg.St.first(st))
  +NX = U32.to_nat(Lg.St.next(st))
  +P = Me.Peak(ds, C, S0)
  +T = Pg.Term.size(A.AS.term(s))
  +Q0 = Nat.add(X, P)
  +nd = Me.Need(ds, st, s)
  +h1 = N.add_mono(Nat.mul(16n, Nat.add(FI, nd)), Nat.mul(16n, Q0), T, S0,
    N.mul_mono_r(16n, Nat.add(FI, nd), Q0, N.add_mono(FI, X, nd, P, hf0, mb.need.peak(ds, st, s, C, S0, hst, ht, hu))), ht)
  +hfi_x = N.le_rw_l(FI, FIs, X, Equal.cong(U32, Nat, z => U32.to_nat(z), first, Lg.St.first(st), Equal.sym(U32, Lg.St.first(st), first, hfi)), hf0)
  +hn = N.le_trans(NX, Nat.add(FIs, Me.Mem.cells(st)), Q0, mb.sub_le(NX, FIs), N.add_mono(FIs, X, Me.Mem.cells(st), P, hfi_x, hm))
  +h2 = N.add_mono(Nat.mul(16n, NX), Nat.mul(16n, Q0), T, S0, N.mul_mono_r(16n, NX, Q0, hn), ht)
  mb.max.le(Nat.add(Nat.mul(16n, Nat.add(FI, nd)), T), Nat.add(Nat.mul(16n, NX), T), mb.Room(ds, X, C, S0), h1, h2)

# Room <= F

def mb.pow.le() -> N.Le(N.D(17n, 1n), 16777216n):
  Unit{}

def mb.peak.le(+ds: List<&2, Bk.Def>, +C: Nat, +S0: Nat, +W: Nat, h: N.Le(Me.Defs.big(ds), W)) ->
  N.Le(Me.Peak(ds, C, S0), Nat.add(C, Nat.add(16n, Nat.add(Nat.add(Nat.mul(3n, S0), Me.Half(S0)), Nat.mul(4n, W))))):
  +SH = Nat.add(Nat.mul(3n, S0), Me.Half(S0))
  +L4 = Nat.mul(4n, Me.Defs.big(ds))
  +W4 = Nat.mul(4n, W)
  N.add_mono(C, C, Nat.add(16n, Nat.add(SH, L4)), Nat.add(16n, Nat.add(SH, W4)), N.le_refl(C),
    N.add_mono(16n, 16n, Nat.add(SH, L4), Nat.add(SH, W4), N.le_refl(16n),
      N.add_mono(SH, SH, L4, W4, N.le_refl(SH), N.mul_mono_r(4n, Me.Defs.big(ds), W, h))))

def mb.room.top(+K0: Nat, +I0: Nat, +W: Nat, +ds: List<&2, Bk.Def>, +C: Nat, +S0: Nat,
  hK: N.Le(K0, Nat.add(307n, Nat.mul(2n, W))), hL: N.Le(Me.Defs.big(ds), W)) ->
  N.Le(Nat.add(1n+Nat.add(K0, I0), Me.Peak(ds, C, S0)),
    Nat.add(Nat.add(324n, C), Nat.add(Nat.mul(6n, W), Nat.add(I0, Nat.add(Nat.mul(3n, S0), Me.Half(S0)))))):
  +SH = Nat.add(Nat.mul(3n, S0), Me.Half(S0))
  +W2 = Nat.mul(2n, W)
  +W4 = Nat.mul(4n, W)
  +W6 = Nat.mul(6n, W)
  +WI = Nat.add(W2, I0)
  +ISH = Nat.add(I0, SH)
  +R0 = Nat.add(SH, W4)
  +X1 = {1n+Nat.add(Nat.add(307n, W2), I0) : Nat}
  +P1 = Nat.add(C, Nat.add(16n, R0))
  +hX = N.add_mono(K0, Nat.add(307n, W2), I0, I0, hK, N.le_refl(I0))
  +h1 = N.add_mono(1n+Nat.add(K0, I0), X1, Me.Peak(ds, C, S0), P1, hX, mb.peak.le(ds, C, S0, W, hL))
  +eIR = Equal.sym(Nat, Nat.add(ISH, W4), Nat.add(I0, R0), N.add_assoc(I0, SH, W4))
  +e6 = Equal.sym(Nat, W6, Nat.add(W2, W4), mb.mul_add_l(2n, 4n, W))
  +e4 = Equal.trans(Nat, Nat.add(WI, R0), Nat.add(W2, Nat.add(I0, R0)), Nat.add(W6, ISH), N.add_assoc(W2, I0, R0),
    Equal.trans(Nat, Nat.add(W2, Nat.add(I0, R0)), Nat.add(W2, Nat.add(ISH, W4)), Nat.add(W6, ISH),
      Equal.cong(Nat, Nat, x => Nat.add(W2, x), Nat.add(I0, R0), Nat.add(ISH, W4), eIR),
      Equal.trans(Nat, Nat.add(W2, Nat.add(ISH, W4)), Nat.add(ISH, Nat.add(W2, W4)), Nat.add(W6, ISH),
        N.add_swap(W2, ISH, W4),
        Equal.trans(Nat, Nat.add(ISH, Nat.add(W2, W4)), Nat.add(ISH, W6), Nat.add(W6, ISH),
          Equal.cong(Nat, Nat, x => Nat.add(ISH, x), Nat.add(W2, W4), W6, e6),
          Z.add.comm(ISH, W6)))))
  +eq = Equal.trans(Nat, Nat.add(WI, P1), Nat.add(C, Nat.add(WI, Nat.add(16n, R0))), Nat.add(16n, Nat.add(C, Nat.add(W6, ISH))),
    N.add_swap(WI, C, Nat.add(16n, R0)),
    Equal.trans(Nat, Nat.add(C, Nat.add(WI, Nat.add(16n, R0))), Nat.add(C, Nat.add(16n, Nat.add(WI, R0))), Nat.add(16n, Nat.add(C, Nat.add(W6, ISH))),
      Equal.cong(Nat, Nat, x => Nat.add(C, x), Nat.add(WI, Nat.add(16n, R0)), Nat.add(16n, Nat.add(WI, R0)), N.add_swap(WI, 16n, R0)),
      Equal.trans(Nat, Nat.add(C, Nat.add(16n, Nat.add(WI, R0))), Nat.add(16n, Nat.add(C, Nat.add(WI, R0))), Nat.add(16n, Nat.add(C, Nat.add(W6, ISH))),
        N.add_swap(C, 16n, Nat.add(WI, R0)),
        Equal.cong(Nat, Nat, x => Nat.add(16n, Nat.add(C, x)), Nat.add(WI, R0), Nat.add(W6, ISH), e4))))
  +eT = {Equal.cong(Nat, Nat, x => 308n+x, Nat.add(WI, P1), Nat.add(16n, Nat.add(C, Nat.add(W6, ISH))), eq) :
    {Nat.add(X1, P1) == Nat.add(Nat.add(324n, C), Nat.add(W6, ISH)) : Nat}}
  N.le_rw_r(Nat.add(1n+Nat.add(K0, I0), Me.Peak(ds, C, S0)), Nat.add(X1, P1), Nat.add(Nat.add(324n, C), Nat.add(W6, ISH)), eT, h1)

def mb.top.need(+C: Nat, +W: Nat, +I0: Nat, +S0: Nat, +z: Nat, +G: Nat,
  hC: N.Le(C, N.D(11n, 3n)), hW: N.Le(Nat.mul(3n, W), z), hI: N.Le(Nat.mul(16n, I0), S0), hG: N.Le(N.D(17n, 1n), G)) ->
  N.Le(Nat.add(Nat.mul(16n, Nat.add(Nat.add(324n, C), Nat.add(Nat.mul(6n, W), Nat.add(I0, Nat.add(Nat.mul(3n, S0), Me.Half(S0)))))), S0),
    Nat.add(Nat.mul(64n, Nat.add(z, S0)), G)):
  +A0 = Nat.add(324n, C)
  +W6 = Nat.mul(6n, W)
  +S3 = Nat.mul(3n, S0)
  +HS = Me.Half(S0)
  +SH = Nat.add(S3, HS)
  +ISH = Nat.add(I0, SH)
  +Aa = Nat.mul(16n, A0)
  +Bw = Nat.mul(16n, W6)
  +Di = Nat.mul(16n, I0)
  +Cs = Nat.mul(16n, S3)
  +Ch = Nat.mul(16n, HS)
  +Z64 = Nat.mul(64n, z)
  +S64 = Nat.mul(64n, S0)
  +hc0 = N.add_mono(324n, N.D(11n, 1n), C, N.D(11n, 3n), Unit{}, hC)
  +e13 = Equal.trans(Nat, Nat.add(N.D(11n, 1n), N.D(11n, 3n)), N.D(11n, Nat.add(1n, 3n)), N.D(13n, 1n), mb.D_plus(11n, 1n, 3n),
    Equal.trans(Nat, N.D(11n, Nat.add(1n, 3n)), N.D(11n, N.D(2n, 1n)), N.D(13n, 1n),
      Equal.cong(Nat, Nat, x => N.D(11n, x), Nat.add(1n, 3n), N.D(2n, 1n), {==}), N.D_add(11n, 2n, 13n, 1n, {==})))
  +hc1 = N.le_rw_r(A0, Nat.add(N.D(11n, 1n), N.D(11n, 3n)), N.D(13n, 1n), e13, hc0)
  +hc2 = N.mul_mono_r(16n, A0, N.D(13n, 1n), hc1)
  +e17 = Equal.trans(Nat, Nat.mul(N.D(4n, 1n), N.D(13n, 1n)), N.D(4n, N.D(13n, 1n)), N.D(17n, 1n), N.mul_D(4n, N.D(13n, 1n)),
    N.D_add(4n, 13n, 17n, 1n, {==}))
  +hA = N.le_trans(Aa, N.D(17n, 1n), G, N.le_rw_r(Aa, Nat.mul(16n, N.D(13n, 1n)), N.D(17n, 1n), e17, hc2), hG)
  +hB = N.le_trans(Bw, Nat.mul(64n, Nat.mul(3n, W)), Z64,
    N.le_rw_l(Nat.mul(Nat.mul(16n, 6n), W), Bw, Nat.mul(64n, Nat.mul(3n, W)), mb.mul_assoc(16n, 6n, W),
      N.le_rw_r(Nat.mul(Nat.mul(16n, 6n), W), Nat.mul(Nat.mul(64n, 3n), W), Nat.mul(64n, Nat.mul(3n, W)), mb.mul_assoc(64n, 3n, W),
        N.mul_mono_l(Nat.mul(16n, 6n), Nat.mul(64n, 3n), W, Unit{}))),
    N.mul_mono_r(64n, Nat.mul(3n, W), z, hW))
  +hCs = N.le_rw_l(Nat.mul(Nat.mul(16n, 3n), S0), Cs, Nat.mul(48n, S0), mb.mul_assoc(16n, 3n, S0), N.le_refl(Nat.mul(48n, S0)))
  +hChS = N.le_rw_r(Nat.add(Ch, S0), Nat.add(Nat.mul(8n, S0), S0), Nat.mul(9n, S0),
    Z.add.comm(Nat.mul(8n, S0), S0), N.add_mono(Ch, Nat.mul(8n, S0), S0, S0, mb.half_16le(S0), N.le_refl(S0)))
  +h57 = N.le_rw_r(Nat.add(Cs, Nat.add(Ch, S0)), Nat.add(Nat.mul(48n, S0), Nat.mul(9n, S0)), Nat.mul(57n, S0),
    Equal.sym(Nat, Nat.mul(57n, S0), Nat.add(Nat.mul(48n, S0), Nat.mul(9n, S0)), mb.mul_add_l(48n, 9n, S0)),
    N.add_mono(Cs, Nat.mul(48n, S0), Nat.add(Ch, S0), Nat.mul(9n, S0), hCs, hChS))
  +hS = N.le_trans(Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0))), Nat.add(S0, Nat.mul(57n, S0)), S64,
    N.add_mono(Di, S0, Nat.add(Cs, Nat.add(Ch, S0)), Nat.mul(57n, S0), hI, h57),
    N.mul_mono_l(58n, 64n, S0, Unit{}))
  +e0 = Equal.trans(Nat, Nat.mul(16n, ISH), Nat.add(Di, Nat.mul(16n, SH)), Nat.add(Di, Nat.add(Cs, Ch)),
    mb.mul_add(16n, I0, SH),
    Equal.cong(Nat, Nat, x => Nat.add(Di, x), Nat.mul(16n, SH), Nat.add(Cs, Ch), mb.mul_add(16n, S3, HS)))
  +e1 = Equal.trans(Nat, Nat.mul(16n, Nat.add(A0, Nat.add(W6, ISH))), Nat.add(Aa, Nat.mul(16n, Nat.add(W6, ISH))),
    Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch)))),
    mb.mul_add(16n, A0, Nat.add(W6, ISH)),
    Equal.cong(Nat, Nat, x => Nat.add(Aa, x), Nat.mul(16n, Nat.add(W6, ISH)), Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch))),
      Equal.trans(Nat, Nat.mul(16n, Nat.add(W6, ISH)), Nat.add(Bw, Nat.mul(16n, ISH)), Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch))),
        mb.mul_add(16n, W6, ISH),
        Equal.cong(Nat, Nat, x => Nat.add(Bw, x), Nat.mul(16n, ISH), Nat.add(Di, Nat.add(Cs, Ch)), e0))))
  +e2 = Equal.trans(Nat, Nat.add(Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch)))), S0),
    Nat.add(Aa, Nat.add(Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch))), S0)),
    Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0))))),
    N.add_assoc(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch))), S0),
    Equal.cong(Nat, Nat, x => Nat.add(Aa, x), Nat.add(Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch))), S0),
      Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0)))),
      Equal.trans(Nat, Nat.add(Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch))), S0),
        Nat.add(Bw, Nat.add(Nat.add(Di, Nat.add(Cs, Ch)), S0)),
        Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0)))),
        N.add_assoc(Bw, Nat.add(Di, Nat.add(Cs, Ch)), S0),
        Equal.cong(Nat, Nat, x => Nat.add(Bw, x), Nat.add(Nat.add(Di, Nat.add(Cs, Ch)), S0),
          Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0))),
          Equal.trans(Nat, Nat.add(Nat.add(Di, Nat.add(Cs, Ch)), S0),
            Nat.add(Di, Nat.add(Nat.add(Cs, Ch), S0)),
            Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0))),
            N.add_assoc(Di, Nat.add(Cs, Ch), S0),
            Equal.cong(Nat, Nat, x => Nat.add(Di, x), Nat.add(Nat.add(Cs, Ch), S0), Nat.add(Cs, Nat.add(Ch, S0)),
              N.add_assoc(Cs, Ch, S0)))))))
  +e3 = Equal.trans(Nat, Nat.add(Nat.mul(16n, Nat.add(A0, Nat.add(W6, ISH))), S0),
    Nat.add(Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch)))), S0),
    Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0))))),
    Equal.cong(Nat, Nat, x => Nat.add(x, S0), Nat.mul(16n, Nat.add(A0, Nat.add(W6, ISH))),
      Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Ch)))), e1), e2)
  +eF = Equal.trans(Nat, Nat.add(G, Nat.add(Z64, S64)), Nat.add(G, Nat.mul(64n, Nat.add(z, S0))), Nat.add(Nat.mul(64n, Nat.add(z, S0)), G),
    Equal.cong(Nat, Nat, x => Nat.add(G, x), Nat.add(Z64, S64), Nat.mul(64n, Nat.add(z, S0)),
      Equal.sym(Nat, Nat.mul(64n, Nat.add(z, S0)), Nat.add(Z64, S64), mb.mul_add(64n, z, S0))),
    Z.add.comm(G, Nat.mul(64n, Nat.add(z, S0))))
  +h = N.add_mono(Aa, G, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0)))), Nat.add(Z64, S64), hA,
    N.add_mono(Bw, Z64, Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0))), S64, hB, hS))
  N.le_rw_l(Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0))))),
    Nat.add(Nat.mul(16n, Nat.add(A0, Nat.add(W6, ISH))), S0), Nat.add(Nat.mul(64n, Nat.add(z, S0)), G),
    Equal.sym(Nat, Nat.add(Nat.mul(16n, Nat.add(A0, Nat.add(W6, ISH))), S0),
      Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0))))), e3),
    N.le_rw_r(Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, Nat.add(Ch, S0))))),
      Nat.add(G, Nat.add(Z64, S64)), Nat.add(Nat.mul(64n, Nat.add(z, S0)), G), eF, h))

def mb.room.le(+ds: List<&2, Bk.Def>, +X: Nat, +C: Nat, +S0: Nat, +T: Nat, h: N.Le(Nat.add(X, Me.Peak(ds, C, S0)), T)) ->
  N.Le(mb.Room(ds, X, C, S0), Nat.add(Nat.mul(16n, T), S0)):
  N.add_mono(Nat.mul(16n, Nat.add(X, Me.Peak(ds, C, S0))), Nat.mul(16n, T), S0, S0,
    N.mul_mono_r(16n, Nat.add(X, Me.Peak(ds, C, S0)), T, h), N.le_refl(S0))

def mb.room.ge(+ds: List<&2, Bk.Def>, +X: Nat, +C: Nat, +S0: Nat, +a: Nat, +b: Nat, ha: N.Le(a, Nat.add(X, Me.Peak(ds, C, S0))), hb: N.Le(b, S0)) ->
  N.Le(Nat.add(Nat.mul(16n, a), b), mb.Room(ds, X, C, S0)):
  N.add_mono(Nat.mul(16n, a), Nat.mul(16n, Nat.add(X, Me.Peak(ds, C, S0))), b, S0,
    N.mul_mono_r(16n, a, Nat.add(X, Me.Peak(ds, C, S0)), ha), hb)

def mb.cells.room(+ds: List<&2, Bk.Def>, +X: Nat, +C: Nat, +S0: Nat, +fi: U32, +y: Nat,
  h: N.Le(Nat.add(U32.to_nat(fi), y), Nat.add(X, Me.Peak(ds, C, S0)))) ->
  N.Le(I.Cells.bytes(fi, y), mb.Room(ds, X, C, S0)):
  +A0 = Nat.mul(16n, Nat.add(X, Me.Peak(ds, C, S0)))
  N.le_trans(I.Cells.bytes(fi, y), A0, mb.Room(ds, X, C, S0),
    N.mul_mono_r(16n, Nat.add(U32.to_nat(fi), y), Nat.add(X, Me.Peak(ds, C, S0)), h), N.le_add_r(A0, S0))

def mb.need.eq(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat) ->
  {Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size(p), Pg.Program.largest(p, i, n))), 16777216n) == Pg.Program.need(p, i, n) : Nat}:
  {==}

def mb.room.need(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +k: U32, +C: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  hC: N.Le(C, N.D(11n, 3n))) ->
  N.Le(mb.Room(ds, 1n+Nat.add(U32.to_nat(k), List.length(&2, Word(8n), i)), C, Pg.Program.largest(p, i, n)), Pg.Program.need(p, i, n)):
  +K0 = U32.to_nat(k)
  +I0 = List.length(&2, Word(8n), i)
  +W = PG.Bl(ds, 0n)
  +S0 = Pg.Program.largest(p, i, n)
  +T0 = Nat.add(Nat.add(324n, C), Nat.add(Nat.mul(6n, W), Nat.add(I0, Nat.add(Nat.mul(3n, S0), Me.Half(S0)))))
  +B = Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size(p), S0)), 16777216n)
  +ht = mb.room.top(K0, I0, W, ds, C, S0, mb.k.le(ds, k, ek), mb.big.le(ds))
  N.le_trans(mb.Room(ds, 1n+Nat.add(K0, I0), C, S0), Nat.add(Nat.mul(16n, T0), S0), Pg.Program.need(p, i, n),
    mb.room.le(ds, 1n+Nat.add(K0, I0), C, S0, T0, ht),
    N.le_rw_r(Nat.add(Nat.mul(16n, T0), S0), B, Pg.Program.need(p, i, n), mb.need.eq(p, i, n),
      mb.top.need(C, W, I0, S0, Pg.Program.size(p), 16777216n, hC, mb.w.le(p, ds, rd), mb.input16.le(p, ds, i, n, rd), mb.pow.le())))

# Extracting Start and MInv facts

def mb.mb_some(r: Maybe<&2, U32>, +v: U32, h: {I.Mb.is(r, v) == True{} : Bool}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, SB.U32.eq(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

def mb.start.k(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32,
  +first: U32, +hs: {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32}:
  +c1 = U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
  +c2 = U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m)
  +c3 = U32.is_eq(lim, Wa.Wasm.min(m, 65536))
  +c4 = I.Mb.is(Wa.Wasm.length32(i), len)
  +c5 = I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg)
  +c6 = U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)))
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, hs)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  SB.U32.eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), K.bool.and_l(c1, c2, h2))

def mb.start.len(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32,
  +first: U32, +hs: {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>}:
  +c1 = U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
  +c2 = U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m)
  +c3 = U32.is_eq(lim, Wa.Wasm.min(m, 65536))
  +c4 = I.Mb.is(Wa.Wasm.length32(i), len)
  +c5 = I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg)
  +c6 = U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)))
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, hs)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  mb.mb_some(Wa.Wasm.length32(i), len, K.bool.and_r(c1 && c2 && c3, c4, h4))

def mb.start.first(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32,
  +first: U32, +hs: {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {first == Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)) : U32}:
  +c1 = U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
  +c2 = U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m)
  +c3 = U32.is_eq(lim, Wa.Wasm.min(m, 65536))
  +c4 = I.Mb.is(Wa.Wasm.length32(i), len)
  +c5 = I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg)
  +c6 = U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)))
  SB.U32.eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)), K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, hs))

def mb.h.room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +c1 = Hp.Room(x, st, L)
  +c2 = Hp.Cnt(m, L, rs)
  +c3 = Hp.Clo(x, st, L)
  +c4 = Hp.Rts(rs, x, st)
  +c5 = Hp.Frs(fs, x, st)
  +c6 = Hp.Chs(chs, x, st)
  +c7 = Hp.Cov(x, st, L, rs, fs, chs)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  K.bool.and_l(c1, c2, h2)

def mb.fix.first(+x: Hp.Cx, +st: Cr.Cir.State, hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Lg.St.first(st) == Hp.Cx.fi(x) : U32}:
  +c1 = Hp.ImgOK(x, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h9 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf)
  +h8 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h9)
  +h7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h8)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h7)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), SB.U32.eq(Hp.Cx.fi(x), Lg.St.first(st), K.bool.and_r(c1 && c2, c3, h3)))

def mb.minv.room(+x: Hp.Cx, +st: Cr.Cir.State, s: A.AS, iv: {R.MInv(x, st, s) == True{} : Bool}) ->
  {Hp.Room(x, st, Hp.V.Live(st)) == True{} : Bool}:
  match s:
    case A.AS{+ret, +t, +fs}:
      +hh = K.bool.and_r(R.MInv.mode(st, ret), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []), iv)
      mb.h.room(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, [], hh)

def mb.le_6144(+C: Nat, hC: {Nat.is_le(C, 6144n) == True{} : Bool}) -> N.Le(C, N.D(11n, 3n)):
  N.toLe(C, N.D(11n, 3n), hC)

# Input memory (Me.input.mem)
# ---------------------------

def im.out_not_done(o: Cr.Cir.Out) -> Type:
  match o:
    case Cr.Cir.Out.next{_}:
      Unit
    case _:
      Empty

def im.next_ne_nd(-st: Cr.Cir.State, e: {Cr.Cir.Out.next{st} == Cr.Cir.Out.not_done{} : Cr.Cir.Out}) -> Empty:
  %e : im.out_not_done(_)
  Unit{}

def im.tot_next.of(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st0: Cr.Cir.State, +b: Nat,
  -Q0: Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type, +st: Cr.Cir.State,
  e: {Cr.Cir.exec.with(f, funcs, s, st0) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  any: Or({Cr.Cir.exec.with(f, funcs, s, st0) == Cr.Cir.Out.not_done{} : Cr.Cir.Out},
    Lg.Ok(Cr.Cir.exec.with(f, funcs, s, st0), Lg.Lim(st0), b, Q0, H0))) -> Q0(st):
  match any:
    case Inl{end}:
      +bad = Equal.trans(Cr.Cir.Out, Cr.Cir.Out.next{st}, Cr.Cir.exec.with(f, funcs, s, st0), Cr.Cir.Out.not_done{},
        Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(f, funcs, s, st0), Cr.Cir.Out.next{st}, e), end)
      Empty.absurd(Q0(st), im.next_ne_nd(st, bad))
    case Inr{ok}:
      (%e : Lg.Ok(_, Lg.Lim(st0), b, Q0, H0); ok)

def im.tot_next(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st0: Cr.Cir.State, +b: Nat,
  -Q0: Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type, +st: Cr.Cir.State,
  tot: Lg.Tot.with(funcs, s, st0, b, Q0, H0),
  e: {Cr.Cir.exec.with(f, funcs, s, st0) == Cr.Cir.Out.next{st} : Cr.Cir.Out}) -> Q0(st):
  im.tot_next.of(f, funcs, s, st0, b, Q0, H0, st, e, Lg.tot.any.go(funcs, False{}, s, st0, b, Q0, H0, tot, f))

def im.free_nil(n: Nat, +m: Cr.Cir.Cells, +c: U32, hz: {U32.is_zero(c) == True{} : Bool}) ->
  {Hp.Free.list(n, m, c) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{[]} : Maybe<&2, List<&2, U32>>}
      {==}
    case 1n+k:
      %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{[]} : Maybe<&2, List<&2, U32>>}
      {==}

def im.part_len_eq(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  hpart: {Hp.Part(x, st, L) == True{} : Bool},
  hfix: {Hp.Fix(x, st) == True{} : Bool},
  hz: {U32.is_zero(Lg.St.free(st)) == True{} : Bool}) ->
  {List.length(&2, U32, L) == Me.Mem.cells(st) : Nat}:
  +efree = im.free_nil(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.free(st), hz)
  +hp0 = {(%efree : {Hp.Part.of(_, x, st, L) == True{} : Bool}; hpart) :
    {Hp.Part.of(Some{[]}, x, st, L) == True{} : Bool}}
  +all = List.append(&2, U32, L, [])
  +heq = K.bool.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
    Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp0)
  +e1 = K.nat.is_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), heq)
  +e2 = Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), L, all, Equal.sym(List<&2, U32>, all, L, lv.app_nil(U32, L))), e1)
  +efi = mb.fix.first(x, st, hfix)
  Equal.trans(Nat, List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), Me.Mem.cells(st),
    e2, Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(z)), Hp.Cx.fi(x), Lg.St.first(st),
      Equal.sym(U32, Lg.St.first(st), Hp.Cx.fi(x), efi)))

def im.mode0_free(st: Cr.Cir.State, hz: {U32.is_zero(Lg.St.free(st)) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.free(R.Mode0(st))) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      hz

def im.stat_zero_le(+k: Nat, hz: {Nat.is_eq(k, 0n) == True{} : Bool}) -> {Nat.is_le(k, 6144n) == True{} : Bool}:
  %Equal.sym(Nat, k, 0n, K.nat.is_eq_ok(k, 0n, hz)) : {Nat.is_le(_, 6144n) == True{} : Bool}
  {==}

# Start room (Me.start.ok)
# ------------------------

def so.lit_MAX() -> {4294967295 == U32{N.ones(32n, 32n)} : U32}:
  {==}

def so.val_MAX() -> {1n+U32.to_nat(4294967295) == N.D(32n, 1n) : Nat}:
  %Equal.sym(U32, 4294967295, U32{N.ones(32n, 32n)}, so.lit_MAX()) : {1n+U32.to_nat(_) == N.D(32n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.ones(32n, 32n)}), Word.to_nat(32n, N.ones(32n, 32n)), N.u32_to_nat(N.ones(32n, 32n))) :
    {1n+_ == N.D(32n, 1n) : Nat}
  N.ones_val(32n, 32n, Unit{})

def so.z4(w: Word(28n)) -> Word(32n):
  WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}

def so.lit_4294967280() -> {4294967280 == U32{so.z4(N.ones(28n, 28n))} : U32}:
  {==}

def so.z4_val(w: Word(28n)) -> {Nat.add(16n, Word.to_nat(32n, so.z4(w))) == N.D(4n, 1n+Word.to_nat(28n, w)) : Nat}:
  {==}

def so.lit_4294967280_add() -> {Nat.add(16n, U32.to_nat(4294967280)) == Z.H.W(32n) : Nat}:
  +w = so.z4(N.ones(28n, 28n))
  %Equal.sym(U32, 4294967280, U32{w}, so.lit_4294967280()) : {Nat.add(16n, U32.to_nat(_)) == Z.H.W(32n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{w}), Word.to_nat(32n, w), N.u32_to_nat(w)) : {Nat.add(16n, _) == Z.H.W(32n) : Nat}
  Equal.trans(Nat, Nat.add(16n, Word.to_nat(32n, w)), N.D(4n, 1n+Word.to_nat(28n, N.ones(28n, 28n))), Z.H.W(32n),
    so.z4_val(N.ones(28n, 28n)),
    Equal.trans(Nat, N.D(4n, 1n+Word.to_nat(28n, N.ones(28n, 28n))), N.D(4n, N.D(28n, 1n)), Z.H.W(32n),
      Equal.cong(Nat, Nat, z => N.D(4n, z), 1n+Word.to_nat(28n, N.ones(28n, 28n)), N.D(28n, 1n), N.ones_val(28n, 28n, Unit{})),
      Equal.trans(Nat, N.D(4n, N.D(28n, 1n)), N.D(32n, 1n), Z.H.W(32n),
        N.D_add(4n, 28n, 32n, 1n, {==}), Z.d32.w(Z.H.W(32n), {==}))))

def so.le_to.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, r, h)))

def so.le_to(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  so.le_to.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def so.ngt_to.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(x, y)) -> {Cmp.is_gt(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({True{} == False{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, r, h)))

def so.ngt_to(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_gt(a, b) == False{} : Bool}:
  so.ngt_to.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def so.ne_max.if(b: Bool, +n: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  eb: {U32.is_eq(n, 4294967295) == b : Bool}, h: N.Le(2n+U32.to_nat(n), W)) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +en = Equal.cong(U32, Nat, z => U32.to_nat(z), n, 4294967295, SB.U32.eq(n, 4294967295, eb))
      +ew = Equal.trans(Nat, 1n+U32.to_nat(n), 1n+U32.to_nat(4294967295), W,
        Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(n), U32.to_nat(4294967295), en),
        Equal.trans(Nat, 1n+U32.to_nat(4294967295), N.D(32n, 1n), W, so.val_MAX(),
          Z.d32.w(W, hW)))
      Empty.absurd({True{} == False{} : Bool}, N.not_succ_le(W, N.le_rw_l(2n+U32.to_nat(n), 1n+W, W,
        Equal.cong(Nat, Nat, z => 1n+z, 1n+U32.to_nat(n), W, ew), h)))

def so.len.step(+rest: List<&2, Word(8n)>, +n: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  einc: {U32.to_nat(U32.inc(n)) == 1n+U32.to_nat(n) : Nat},
  ef: {U32.is_eq(n, 4294967295) == False{} : Bool},
  ih: &len:U32 -> {Wa.Wasm.length32.go(rest, U32.inc(n)) == Some{len} : Maybe<&2, U32>} &
    {U32.to_nat(len) == Nat.add(U32.to_nat(U32.inc(n)), List.length(&2, Word(8n), rest)) : Nat}) ->
  &len:U32 -> {Wa.Wasm.length32.if(U32.is_eq(n, 4294967295), u => Wa.Wasm.length32.go(rest, U32.inc(n))) == Some{len} : Maybe<&2, U32>} &
    {U32.to_nat(len) == Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)) : Nat}:
  (+len, (+eg, +el)) = ih
  +eg2 = {(%Equal.sym(Bool, U32.is_eq(n, 4294967295), False{}, ef) :
    {Wa.Wasm.length32.if(_, u => Wa.Wasm.length32.go(rest, U32.inc(n))) == Some{len} : Maybe<&2, U32>}; eg) :
    {Wa.Wasm.length32.if(U32.is_eq(n, 4294967295), u => Wa.Wasm.length32.go(rest, U32.inc(n))) == Some{len} : Maybe<&2, U32>}}
  +el2 = Equal.trans(Nat, U32.to_nat(len), Nat.add(U32.to_nat(U32.inc(n)), List.length(&2, Word(8n), rest)),
    Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)), el,
    Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(n)), List.length(&2, Word(8n), rest)),
      1n+Nat.add(U32.to_nat(n), List.length(&2, Word(8n), rest)),
      Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)),
      Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Word(8n), rest)), U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc),
      Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)), 1n+Nat.add(U32.to_nat(n), List.length(&2, Word(8n), rest)),
        N.add_succ_r(U32.to_nat(n), List.length(&2, Word(8n), rest)))))
  Tuple{len, (eg2, el2)}

def so.length32.go(xs: List<&2, Word(8n)>, +n: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  h: N.Le(1n+Nat.add(U32.to_nat(n), List.length(&2, Word(8n), xs)), W)) ->
  &len:U32 -> {Wa.Wasm.length32.go(xs, n) == Some{len} : Maybe<&2, U32>} & {U32.to_nat(len) == Nat.add(U32.to_nat(n), List.length(&2, Word(8n), xs)) : Nat}:
  match xs:
    case Nil{}:
      Tuple{n, ({==}, Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), N.add_zero(U32.to_nat(n))))}
    case Con{_, +rest}:
      +l = List.length(&2, Word(8n), rest)
      +h1 = N.le_rw_l(1n+Nat.add(U32.to_nat(n), 1n+l), 2n+Nat.add(U32.to_nat(n), l), W,
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(n), 1n+l), 1n+Nat.add(U32.to_nat(n), l), N.add_succ_r(U32.to_nat(n), l)), h)
      +h2n = N.le_trans(2n+U32.to_nat(n), 2n+Nat.add(U32.to_nat(n), l), W, N.le_add_r(U32.to_nat(n), l), h1)
      +einc = cf.inc_nat(n, W, hW, h2n)
      +ef = so.ne_max.if(U32.is_eq(n, 4294967295), n, W, hW, {==}, h2n)
      +hrec = N.le_rw_l(2n+Nat.add(U32.to_nat(n), l), 1n+Nat.add(U32.to_nat(U32.inc(n)), l), W,
        Equal.cong(Nat, Nat, z => 1n+Nat.add(z, l), 1n+U32.to_nat(n), U32.to_nat(U32.inc(n)), Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc)), h1)
      so.len.step(rest, n, W, hW, einc, ef, so.length32.go(rest, U32.inc(n), W, hW, hrec))

def so.pages.le(+b: U32, +lim: U32, h1: N.Le(1n, U32.to_nat(b)), hb: N.Le(U32.to_nat(b), N.D(16n, U32.to_nat(lim)))) ->
  N.Le(U32.to_nat(Cr.Cir.pages(b)), U32.to_nat(lim)):
  +d = U32.sub(b, 1)
  +sh = U32.shrn(d, 16n)
  +ed = Z.dec.nat(b, h1)
  +hsh = N.le_trans(1n+N.D(16n, U32.to_nat(sh)), 1n+U32.to_nat(d), N.D(16n, U32.to_nat(lim)), Z.shrn.le(16n, d),
    N.le_rw_l(U32.to_nat(b), 1n+U32.to_nat(d), N.D(16n, U32.to_nat(lim)), Equal.sym(Nat, 1n+U32.to_nat(d), U32.to_nat(b), ed), hb))
  +hlt = Z.dlt(16n, U32.to_nat(sh), U32.to_nat(lim), hsh)
  N.le_trans(U32.to_nat(U32.inc(sh)), 1n+U32.to_nat(sh), U32.to_nat(lim), N.U32.inc_le(sh), hlt)

def so.start.need(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +k: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}) ->
  N.Le(Nat.add(Nat.mul(16n, 2n+U32.to_nat(k)), List.length(&2, Word(8n), i)), Pg.Program.need(p, i, n)):
  +K0 = U32.to_nat(k)
  +I0 = List.length(&2, Word(8n), i)
  +S0 = Pg.Program.largest(p, i, n)
  +P0 = Me.Peak(ds, 0n, S0)
  +Z0 = Nat.add(Nat.add(K0, I0), P0)
  +h1 = N.le_rw_l(Nat.add(K0, 1n), 1n+K0, Z0, mb.add_one(K0), N.add_mono(K0, Nat.add(K0, I0), 1n, P0, N.le_add_r(K0, I0), Unit{}))
  N.le_trans(Nat.add(Nat.mul(16n, 2n+K0), I0), mb.Room(ds, 1n+Nat.add(K0, I0), 0n, S0), Pg.Program.need(p, i, n),
    mb.room.ge(ds, 1n+Nat.add(K0, I0), 0n, S0, 2n+K0, I0, h1, mb.input.le(p, ds, i, n, rd)),
    mb.room.need(p, ds, i, n, k, 0n, rd, ek, N.le_zero(N.D(11n, 3n))))

def so.grow.pg(en: Bool, +p0: U32, +nd: U32) -> {Me.Start.pg(Cr.Cir.alloc.grow(en, True{}, p0, nd)) == True{} : Bool}:
  match en:
    case True{}:
      {==}
    case False{}:
      {==}

def so.start.of(+k: U32, +i: List<&2, Word(8n)>, +m: U32,
  +hlim: N.Le(Nat.add(16n+N.D(4n, 1n+U32.to_nat(k)), List.length(&2, Word(8n), i)), N.D(16n, U32.to_nat(Wa.Wasm.min(m, 65536)))),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +C429: Nat, +eC429: {U32.to_nat(4294967280) == C429 : Nat}, +hC429: {Nat.add(16n, C429) == W : Nat},
  w: &len:U32 -> {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>} & {U32.to_nat(len) == Nat.add(U32.to_nat(0), List.length(&2, Word(8n), i)) : Nat}) ->
  {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    Me.Start.len(Wa.Wasm.length32(i), k, Cr.Cir.pages(Cr.Cir.input.at(k)), Wa.Wasm.min(m, 65536)) == True{} : Bool}:
  (+len, (+elen, +elen_n0)) = w
  +K0 = U32.to_nat(k)
  +I0 = List.length(&2, Word(8n), i)
  +lim = Wa.Wasm.min(m, 65536)
  +a = Cr.Cir.input.at(k)
  +p0 = Cr.Cir.pages(a)
  +L = N.D(16n, U32.to_nat(lim))
  +hLW = N.le_rw_r(L, N.D(16n, G), W, hG, me.D_mono(16n, U32.to_nat(lim), G, cf.min.le(m, G, eG)))
  +hWW = N.le_trans(Nat.add(16n+N.D(4n, 1n+K0), I0), L, W, hlim, hLW)
  +h429 = N.le_rw_r(Nat.add(16n+N.D(4n, 1n+K0), I0), W, Nat.add(16n, C429), Equal.sym(Nat, Nat.add(16n, C429), W, hC429), hWW)
  +hsum_cap = {h429 : N.Le(Nat.add(N.D(4n, 1n+K0), I0), C429)}
  +h1k_d4 = N.le_trans(1n+N.D(4n, 1n+K0), Nat.add(16n+N.D(4n, 1n+K0), I0), W,
    N.le_trans(1n+N.D(4n, 1n+K0), 16n+N.D(4n, 1n+K0), Nat.add(16n+N.D(4n, 1n+K0), I0),
      N.le_add_l(15n, 1n+N.D(4n, 1n+K0)), N.le_add_r(16n+N.D(4n, 1n+K0), I0)), hWW)
  +hkW = N.le_trans(2n+K0, 1n+N.D(4n, 1n+K0), W, mb.le_D4(1n+K0), h1k_d4)
  +einc = cf.inc_nat(k, W, hW, hkW)
  +hinc_d4 = N.le_rw_l(1n+N.D(4n, 1n+K0), 1n+N.D(4n, U32.to_nat(U32.inc(k))), W,
    Equal.cong(Nat, Nat, z => 1n+N.D(4n, z), 1n+K0, U32.to_nat(U32.inc(k)), Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+K0, einc)), h1k_d4)
  +ea = Equal.trans(Nat, U32.to_nat(a), N.D(4n, U32.to_nat(U32.inc(k))), N.D(4n, 1n+K0),
    cf.at.nat(U32.inc(k), W, hW, hinc_d4),
    Equal.cong(Nat, Nat, z => N.D(4n, z), U32.to_nat(U32.inc(k)), 1n+K0, einc))
  +ha1 = N.le_rw_r(1n, N.D(4n, 1n+K0), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), N.D(4n, 1n+K0), ea),
    N.le_trans(1n, 1n+K0, N.D(4n, 1n+K0), N.le_zero(K0), mb.le_D4(1n+K0)))
  +haL = N.le_rw_l(N.D(4n, 1n+K0), U32.to_nat(a), L, Equal.sym(Nat, U32.to_nat(a), N.D(4n, 1n+K0), ea),
    N.le_trans(N.D(4n, 1n+K0), Nat.add(16n+N.D(4n, 1n+K0), I0), L,
      N.le_trans(N.D(4n, 1n+K0), 16n+N.D(4n, 1n+K0), Nat.add(16n+N.D(4n, 1n+K0), I0),
        N.le_add_l(16n, N.D(4n, 1n+K0)), N.le_add_r(16n+N.D(4n, 1n+K0), I0)), hlim))
  +hp0_m = so.le_to(p0, m, N.le_trans(U32.to_nat(p0), U32.to_nat(lim), U32.to_nat(m), so.pages.le(a, lim, ha1, haL), cf.min.le_p(m)))
  +elen_n = Equal.trans(Nat, U32.to_nat(len), Nat.add(U32.to_nat(0), I0), I0, elen_n0, N.zero_add(I0))
  +esum = Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(len)), Nat.add(N.D(4n, 1n+K0), U32.to_nat(len)), Nat.add(N.D(4n, 1n+K0), I0),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(len)), U32.to_nat(a), N.D(4n, 1n+K0), ea),
    Equal.cong(Nat, Nat, z => Nat.add(N.D(4n, 1n+K0), z), U32.to_nat(len), I0, elen_n))
  +hsumW = N.le_rw_l(1n+Nat.add(N.D(4n, 1n+K0), I0), 1n+Nat.add(U32.to_nat(a), U32.to_nat(len)), W,
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(N.D(4n, 1n+K0), I0), Nat.add(U32.to_nat(a), U32.to_nat(len)),
      Equal.sym(Nat, Nat.add(U32.to_nat(a), U32.to_nat(len)), Nat.add(N.D(4n, 1n+K0), I0), esum)),
    N.le_trans(1n+Nat.add(N.D(4n, 1n+K0), I0), Nat.add(16n+N.D(4n, 1n+K0), I0), W,
      N.le_add_l(15n, 1n+Nat.add(N.D(4n, 1n+K0), I0)), hWW))
  +end = U32.add(a, len)
  +eend = Z.u32.add_ex(a, len, W, hW, hsumW)
  +hge_a = N.le_rw_r(U32.to_nat(a), Nat.add(U32.to_nat(a), U32.to_nat(len)), U32.to_nat(end),
    Equal.sym(Nat, U32.to_nat(end), Nat.add(U32.to_nat(a), U32.to_nat(len)), eend), N.le_add_r(U32.to_nat(a), U32.to_nat(len)))
  +c_nlt = Z.nlt.of(end, a, hge_a)
  +eend_ki = Equal.trans(Nat, U32.to_nat(end), Nat.add(U32.to_nat(a), U32.to_nat(len)), Nat.add(N.D(4n, 1n+K0), I0), eend, esum)
  +hend_cap = N.le_rw_r(U32.to_nat(end), C429, U32.to_nat(4294967280), Equal.sym(Nat, U32.to_nat(4294967280), C429, eC429),
    N.le_rw_l(Nat.add(N.D(4n, 1n+K0), I0), U32.to_nat(end), C429,
      Equal.sym(Nat, U32.to_nat(end), Nat.add(N.D(4n, 1n+K0), I0), eend_ki), hsum_cap))
  +c_ngt = so.ngt_to(end, 4294967280, hend_cap)
  +hend1 = N.le_trans(1n, U32.to_nat(a), U32.to_nat(end), ha1, hge_a)
  +hendL = N.le_rw_l(Nat.add(N.D(4n, 1n+K0), I0), U32.to_nat(end), L,
    Equal.sym(Nat, U32.to_nat(end), Nat.add(N.D(4n, 1n+K0), I0), eend_ki),
    N.le_trans(Nat.add(N.D(4n, 1n+K0), I0), Nat.add(16n+N.D(4n, 1n+K0), I0), L, N.le_add_l(16n, Nat.add(N.D(4n, 1n+K0), I0)), hlim))
  +hnd_lim = so.le_to(Cr.Cir.pages(end), lim, so.pages.le(end, lim, hend1, hendL))
  +hpg = {(%Equal.sym(Bool, U32.is_lt(end, a), False{}, c_nlt) : {Me.Start.pg(Cr.Cir.alloc.end(Bool.or(_, U32.is_gt(end, 4294967280)), end, p0, lim)) == True{} : Bool};
    %Equal.sym(Bool, U32.is_gt(end, 4294967280), False{}, c_ngt) : {Me.Start.pg(Cr.Cir.alloc.end(_, end, p0, lim)) == True{} : Bool};
    %Equal.sym(Bool, U32.is_le(Cr.Cir.pages(end), lim), True{}, hnd_lim) :
      {Me.Start.pg(Cr.Cir.alloc.grow(U32.is_le(Cr.Cir.pages(end), p0), _, p0, Cr.Cir.pages(end))) == True{} : Bool};
    so.grow.pg(U32.is_le(Cr.Cir.pages(end), p0), p0, Cr.Cir.pages(end))) :
    {Me.Start.pg(Cr.Cir.alloc.pages(k, len, p0, lim)) == True{} : Bool}}
  +hlen = {(%Equal.sym(Maybe<&2, U32>, Wa.Wasm.length32(i), Some{len}, elen) :
    {Me.Start.len(_, k, p0, lim) == True{} : Bool}; hpg) :
    {Me.Start.len(Wa.Wasm.length32(i), k, p0, lim) == True{} : Bool}}
  K.bool.and_i(U32.is_le(p0, m), Me.Start.len(Wa.Wasm.length32(i), k, p0, lim), hp0_m, hlen)

def so.start.go(+k: U32, +i: List<&2, Word(8n)>, +m: U32,
  +hlim: N.Le(Nat.add(16n+N.D(4n, 1n+U32.to_nat(k)), List.length(&2, Word(8n), i)), N.D(16n, U32.to_nat(Wa.Wasm.min(m, 65536)))),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +C429: Nat, +eC429: {U32.to_nat(4294967280) == C429 : Nat}, +hC429: {Nat.add(16n, C429) == W : Nat}) ->
  {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    Me.Start.len(Wa.Wasm.length32(i), k, Cr.Cir.pages(Cr.Cir.input.at(k)), Wa.Wasm.min(m, 65536)) == True{} : Bool}:
  +K0 = U32.to_nat(k)
  +I0 = List.length(&2, Word(8n), i)
  +lim = Wa.Wasm.min(m, 65536)
  +L = N.D(16n, U32.to_nat(lim))
  +hLW = N.le_rw_r(L, N.D(16n, G), W, hG, me.D_mono(16n, U32.to_nat(lim), G, cf.min.le(m, G, eG)))
  +hIW = N.le_trans(1n+Nat.add(U32.to_nat(0), I0), Nat.add(16n+N.D(4n, 1n+K0), I0), W,
    N.le_rw_l(1n+I0, 1n+Nat.add(U32.to_nat(0), I0), Nat.add(16n+N.D(4n, 1n+K0), I0),
      Equal.cong(Nat, Nat, z => 1n+z, I0, Nat.add(U32.to_nat(0), I0), Equal.sym(Nat, Nat.add(U32.to_nat(0), I0), I0, N.zero_add(I0))),
      N.le_add_l(15n+N.D(4n, 1n+K0), I0)),
    N.le_trans(Nat.add(16n+N.D(4n, 1n+K0), I0), L, W, hlim, hLW))
  so.start.of(k, i, m, hlim, W, hW, G, eG, hG, C429, eC429, hC429, so.length32.go(i, 0, W, hW, hIW))

# at an abstract x and cells, so no conversion counts the image's cells
def so.mul16(+x: Nat) -> {Nat.mul(16n, 2n+x) == 16n+N.D(4n, 1n+x) : Nat}:
  Equal.trans(Nat, Nat.mul(16n, 2n+x), N.D(4n, 2n+x), 16n+N.D(4n, 1n+x), N.mul_D(4n, 2n+x), {==})

def so.ok.unf(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32) ->
  {(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m) &&
    Me.Start.len(Wa.Wasm.length32(i), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))),
      Wa.Wasm.min(m, 65536))) == Me.Start.ok(cells, i, m) : Bool}:
  {==}

def so.start.ok(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}) ->
  {Me.Start.ok(Mc.Img.cells(ds), i, m) == True{} : Bool}:
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))
  +K0 = U32.to_nat(k)
  +I0 = List.length(&2, Word(8n), i)
  +lim = Wa.Wasm.min(m, 65536)
  +L0 = N.D(16n, U32.to_nat(Wa.Wasm.min(lim, 65536)))
  +L = N.D(16n, U32.to_nat(lim))
  +hsn = so.start.need(p, ds, i, n, k, rd, {==})
  +hmem = N.le_trans(Pg.Program.need(p, i, n), Pg.Program.memory(m), L,
    N.toLe(Pg.Program.need(p, i, n), Pg.Program.memory(m), big),
    N.le_trans(Pg.Program.memory(m), L0, L, me.memory.le(m, lim, {==}), me.D_mono(16n, U32.to_nat(Wa.Wasm.min(lim, 65536)), U32.to_nat(lim), cf.min.le_p(lim))))
  +h1 = N.le_trans(Nat.add(Nat.mul(16n, 2n+K0), I0), Pg.Program.need(p, i, n), L, hsn, hmem)
  +e16 = so.mul16(K0)
  +hlim = N.le_rw_l(Nat.add(Nat.mul(16n, 2n+K0), I0), Nat.add(16n+N.D(4n, 1n+K0), I0), L,
    Equal.cong(Nat, Nat, z => Nat.add(z, I0), Nat.mul(16n, 2n+K0), 16n+N.D(4n, 1n+K0), e16), h1)
  %so.ok.unf(Mc.Img.cells(ds), i, m) : {_ == True{} : Bool}
  so.start.go(k, i, m, hlim, Z.H.W(32n), {==}, U32.to_nat(65536), {==}, cf.w32(), U32.to_nat(4294967280), {==}, so.lit_4294967280_add())

def me.need.peak.of(+ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +s: A.AS, +C: Nat, +S0: Nat,
  hst: N.Le(Me.Stat(st), C),
  sz: S.P2(N.Le(Pg.Term.size(A.AS.term(s)), S0), N.Le(Me.StepSize(ds, A.AS.term(s)), S0))) ->
  {Nat.is_le(Me.Need(ds, st, s), Me.Peak(ds, C, S0)) == True{} : Bool}:
  (ht_le, hu_le) = sz
  me.fromT(Nat.is_le(Me.Need(ds, st, s), Me.Peak(ds, C, S0)), mb.need.peak(ds, st, s, C, S0, hst, ht_le, hu_le))

def me.budget.need.of(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32,
  +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat, +C: Nat, +st: Cr.Cir.State, +s: A.AS,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hs: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  iv: {R.MInv(I.Cx.of(ds, k, first), st, s) == True{} : Bool},
  hC: {Nat.is_le(C, 6144n) == True{} : Bool},
  hst: {Nat.is_le(Me.Stat(st), C) == True{} : Bool},
  hm: {Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, C, Pg.Program.largest(p, i, n))) == True{} : Bool},
  sz: S.P2(N.Le(Pg.Term.size(A.AS.term(s)), Pg.Program.largest(p, i, n)), N.Le(Me.StepSize(ds, A.AS.term(s)), Pg.Program.largest(p, i, n)))) ->
  {Nat.is_le(Me.Budget(I.Cx.of(ds, k, first), st, s), Pg.Program.need(p, i, n)) == True{} : Bool}:
  (ht_le, hu_le) = sz
  +ek = mb.start.k(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs)
  +el = mb.start.len(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs)
  +ef = mb.start.first(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs)
  +x = I.Cx.of(ds, k, first)
  +hrm = mb.minv.room(x, st, s, iv)
  +hfi = mb.fix.first(x, st, K.bool.and_r(Hp.Part(x, st, Hp.V.Live(st)), Hp.Fix(x, st), hrm))
  +X = {1n+Nat.add(U32.to_nat(k), List.length(&2, Word(8n), i)) : Nat}
  +S0 = Pg.Program.largest(p, i, n)
  +hbr = mb.budget.room(ds, k, first, st, s, X, C, S0, mb.first.le(i, k, len, first, el, ef), hfi,
    N.toLe(Me.Stat(st), C, hst), ht_le, hu_le, N.toLe(Me.Mem.cells(st), Me.Peak(ds, C, S0), hm))
  me.fromT(Nat.is_le(Me.Budget(x, st, s), Pg.Program.need(p, i, n)),
    N.le_trans(Me.Budget(x, st, s), mb.Room(ds, X, C, S0), Pg.Program.need(p, i, n), hbr,
      mb.room.need(p, ds, i, n, k, C, rd, ek, mb.le_6144(C, hC))))

# Laws
# ----

def Me.eval.stops(ds, t, h):
  evf.ev.stops(ds, t, h)

def Me.live.le(x, st, s, iv):
  match s:
    case A.AS{+ret, +t, +fs}:
      +hh = K.bool.and_r(R.MInv.mode(st, ret), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []), iv)
      me.fromT(Nat.is_le(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), Me.Half(Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, t)))))),
        lv.live.of(x, st, t, fs, hh))

def im.input_mem.of(+funcs: List<&2, Cr.Cir.Func>, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +f: Nat, +st: Cr.Cir.State,
  e: {Cr.Cir.exec.with(f, funcs, Mc.M.input(), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  hspec: Lg.Tot.with(funcs, Mc.M.input(), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), R.Input.budget(first, i),
    st2 => {R.MInv(I.Cx.of(ds, k, first), R.Mode0(st2), A.AS{False{}, Pg.Program.start(i), []}) &&
      Nat.is_eq(R.Stat(R.Mode0(st2)), 0n) && U32.is_zero(Lg.St.free(st2)) == True{} : Bool},
    Lg.No)) ->
  {Nat.is_le(Me.Stat(R.Mode0(st)), 6144n) &&
    Nat.is_le(Me.Mem.cells(R.Mode0(st)), Me.Peak(ds, Me.Stat(R.Mode0(st)), Pg.Program.largest(p, i, n))) == True{} : Bool}:
  +st0 = I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
  +x = I.Cx.of(ds, k, first)
  +s0 = {A.AS{False{}, Pg.Program.start(i), []} : A.AS}
  +st1 = R.Mode0(st)
  +hq = im.tot_next(f, funcs, Mc.M.input(), st0, R.Input.budget(first, i),
    st2 => {R.MInv(x, R.Mode0(st2), s0) && Nat.is_eq(R.Stat(R.Mode0(st2)), 0n) && U32.is_zero(Lg.St.free(st2)) == True{} : Bool},
    Lg.No, st, hspec, e)
  +c1 = R.MInv(x, st1, s0)
  +c2 = Nat.is_eq(R.Stat(st1), 0n)
  +c3 = U32.is_zero(Lg.St.free(st))
  +h12 = K.bool.and_l(c1 && c2, c3, hq)
  +hfree = K.bool.and_r(c1 && c2, c3, hq)
  +hinv = K.bool.and_l(c1, c2, h12)
  +hstat0 = K.bool.and_r(c1, c2, h12)
  +hstat = im.stat_zero_le(R.Stat(st1), hstat0)
  +hrm = mb.minv.room(x, st1, s0, hinv)
  +hpart = K.bool.and_l(Hp.Part(x, st1, Hp.V.Live(st1)), Hp.Fix(x, st1), hrm)
  +hfix = K.bool.and_r(Hp.Part(x, st1, Hp.V.Live(st1)), Hp.Fix(x, st1), hrm)
  +hz1 = im.mode0_free(st, hfree)
  +elen = im.part_len_eq(x, st1, Hp.V.Live(st1), hpart, hfix, hz1)
  +hh1 = K.bool.and_r(R.MInv.mode(st1, False{}), Hp.H(x, st1, Hp.V.Live(st1), [Hp.Rt{Lg.St.reg(st1, Mc.R.focus()), 0n, Pg.Program.start(i)}], [], []), hinv)
  +hlive = lv.live.of(x, st1, Pg.Program.start(i), [], hh1)
  +S0 = Pg.Program.largest(p, i, n)
  +hs0 = N.le_rw_r(Pg.Term.size(Pg.Program.start(i)), Pg.Program.largest.go(n, ds, Pg.Program.start(i)), S0,
    Equal.sym(Nat, S0, Pg.Program.largest.go(n, ds, Pg.Program.start(i)), mb.largest.eq(p, ds, i, n, rd)),
    mb.largest.self(n, ds, Pg.Program.start(i)))
  +h3s = N.le_trans(Me.Half(Nat.mul(3n, Pg.Term.size(Pg.Program.start(i)))), Nat.mul(3n, Pg.Term.size(Pg.Program.start(i))), Nat.mul(3n, S0),
    mb.half_le(Nat.mul(3n, Pg.Term.size(Pg.Program.start(i)))), N.mul_mono_r(3n, Pg.Term.size(Pg.Program.start(i)), S0, hs0))
  +hmem_le = mb.peak.ge(ds, Me.Stat(st1), S0, Me.Mem.cells(st1),
    N.le_trans(Me.Mem.cells(st1), Nat.add(Me.Stat(st1), Me.Half(Nat.mul(3n, Pg.Term.size(Pg.Program.start(i))))), Nat.add(Me.Stat(st1), Nat.mul(3n, S0)),
      N.le_rw_l(List.length(&2, U32, Hp.V.Live(st1)), Me.Mem.cells(st1), Nat.add(Me.Stat(st1), Me.Half(Nat.mul(3n, Pg.Term.size(Pg.Program.start(i))))), elen, hlive),
      N.add_mono(Me.Stat(st1), Me.Stat(st1), Me.Half(Nat.mul(3n, Pg.Term.size(Pg.Program.start(i)))), Nat.mul(3n, S0), N.le_refl(Me.Stat(st1)), h3s)))
  K.bool.and_i(Nat.is_le(Me.Stat(st1), 6144n), Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, Me.Stat(st1), S0)),
    hstat, me.fromT(Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, Me.Stat(st1), S0)), hmem_le))

def Me.input.mem.with(funcs, p, ds, i, m, k, len, pg, lim, first, n, rd, small, s, f, st, e):
  im.input_mem.of(funcs, p, ds, i, m, k, len, pg, lim, first, n, rd, f, st, e,
    R.input.spec(funcs, p, ds, i, m, k, len, pg, lim, first, rd, small, s))

def Me.input.mem(p, ds, i, m, k, len, pg, lim, first, n, rd, small, s, f, st, e):
  im.input_mem.of([], p, ds, i, m, k, len, pg, lim, first, n, rd, f, st, e,
    R.input.spec([], p, ds, i, m, k, len, pg, lim, first, rd, small, s))

def Me.need.peak(p, ds, i, n, j, o, C, st, s, rd, he, hj, ht, hst):
  me.need.peak.of(ds, st, s, C, Pg.Program.largest(p, i, n), N.toLe(Me.Stat(st), C, hst),
    mb.canon_term_sizes(p, ds, i, n, j, o, A.AS.term(s), rd, he, hj, ht))

def Me.budget.need(p, ds, i, m, k, len, pg, lim, first, n, j, o, C, st, s, rd, hs, he, hj, ht, iv, hC, hst, hm):
  me.budget.need.of(p, ds, i, m, k, len, pg, lim, first, n, C, st, s, rd, hs, iv, hC, hst, hm,
    mb.canon_term_sizes(p, ds, i, n, j, o, A.AS.term(s), rd, he, hj, ht))

def Me.input.need(p, ds, i, m, k, len, pg, lim, first, n, rd, hs):
  +ek = mb.start.k(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs)
  +el = mb.start.len(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs)
  +ef = mb.start.first(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs)
  +I0 = List.length(&2, Word(8n), i)
  +X = {1n+Nat.add(U32.to_nat(k), I0) : Nat}
  +S0 = Pg.Program.largest(p, i, n)
  +Y = {1n+I0 : Nat}
  +hY = N.le_trans(Y, S0, Nat.mul(3n, S0),
    N.le_trans(Y, 5n+Nat.mul(72n, I0), S0,
      N.add_mono(1n, 5n, I0, Nat.mul(72n, I0), Unit{}, N.le_add_r(I0, Nat.mul(71n, I0))),
      mb.start.le(p, ds, i, n, rd)),
    N.le_add_r(S0, Nat.mul(2n, S0)))
  +h = N.add_mono(U32.to_nat(first), X, Y, Me.Peak(ds, 0n, S0), mb.first.le(i, k, len, first, el, ef), mb.peak.ge(ds, 0n, S0, Y, hY))
  me.fromT(Nat.is_le(R.Input.budget(first, i), Pg.Program.need(p, i, n)),
    N.le_trans(I.Cells.bytes(first, Y), mb.Room(ds, X, 0n, S0), Pg.Program.need(p, i, n),
      mb.cells.room(ds, X, 0n, S0, first, Y, h),
      mb.room.need(p, ds, i, n, k, 0n, rd, ek, N.le_zero(N.D(11n, 3n)))))

def Me.need.lim(p, ds, i, m, k, len, pg, lim, first, n, hs, big):
  me.fromT(Nat.is_le(Pg.Program.need(p, i, n), Lg.Lim(I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i))),
    N.le_trans(Pg.Program.need(p, i, n), Pg.Program.memory(m), N.D(16n, U32.to_nat(Wa.Wasm.min(lim, 65536))),
      N.toLe(Pg.Program.need(p, i, n), Pg.Program.memory(m), big),
      me.memory.le(m, lim, me.start.lim(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs))))

def Me.start.ok(p, ds, i, m, n, rd, big):
  so.start.ok(p, ds, i, m, n, rd, big)

def Me.code.fits.with(n, funcs, cells, first, k, pg, lim, i):
  +st0 = I.St0(Mc.Mach.regs(), cells, first, k, pg, lim, i)
  cf.out_halt(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), st0), cf.fits.code(n, funcs, st0, {==}))

def Me.code.fits(n, cells, first, k, pg, lim, i):
  Me.code.fits.with(n, [], cells, first, k, pg, lim, i)
