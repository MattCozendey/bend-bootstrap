# compiler: layer B8, the proofs of memory/spec.bend
# =================================================
#
# One def per law of memory/spec.bend. A body that is ?TODO is open. The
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
import ../../Cir/halt.bend as PH
import ../../Cir/module_valid.bend as V
import ../../Cir/module_round_trip.bend as MR
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_write_frame.bend as F
import ../../Cir/simulation_alloc_emit.bend as AE
import ../../Cir/simulation_first_cell_division.bend as DIV
import ../header/spec.bend as Hs
import ../header/impl.bend as HsP
# TEMP: disabled while heap/view.bend is mid-edit
# import ../heap/view.bend as HpV
# import ../routines/input.bend as RI

def Hp.view.chk(g, x, m, c, d, t, e):
  ?TODO

def Hp.view.tag(g, x, m, c, d, t, e):
  ?TODO

def Hp.view.kid(g, x, m, c, d, k, t, e, hk):
  ?TODO

def R.input.spec(p, ds, i, m, k, len, pg, lim, first, rd, small, s):
  ?TODO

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

# Output fits at halt 0 (cir_fits.bend at 4ebef88, ported for R.free)
# -------------------------------------------------------------------

def cf.Mem.bytes(+p: U32) -> Nat:
  N.D(16n, U32.to_nat(Wa.Wasm.min(p, 65536)))

def cf.Fits.of(+nx: U32, +pg: U32, +on: U32) -> Data:
  N.Le(Nat.add(PH.H.t20(U32.to_nat(nx)), U32.to_nat(on)), cf.Mem.bytes(pg))

def cf.Fits(st: Cr.Cir.State) -> Data:
  match st:
    case Cr.Cir.State{_, _, nx, _, _, pg, _, _, _, on}:
      cf.Fits.of(nx, pg, on)

def cf.FitsOut(o: Cr.Cir.Out) -> Data:
  match o:
    case Cr.Cir.Out.next{st}:
      cf.Fits(st)
    case Cr.Cir.Out.halt{_, st}:
      cf.Fits(st)
    case _:
      Unit

def cf.NewCells(st: Cr.Cir.State) -> Data:
  match st:
    case Cr.Cir.State{rg, _, _, _, _, _, _, _, _, _}:
      {List.get(&2, U32, rg, Mc.R.free()) == Some{0} : Maybe<&2, U32>}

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
      N.weaken(U32.to_nat(65536), U32.to_nat(p), AE.nle.u32(p, 65536, e))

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
  N.le_rw_l(N.D(16n, y), cf.Mem.bytes(p), W, cf.mem.eq(p), N.le_rw_r(N.D(16n, y), N.D(16n, G), W, hG, MR.D_mono(16n, y, G, cf.min.le(p, G, eG))))

def cf.mem.le_p(+p: U32) -> N.Le(cf.Mem.bytes(p), N.D(16n, U32.to_nat(p))):
  +y = U32.to_nat(Wa.Wasm.min(p, 65536))
  N.le_rw_l(N.D(16n, y), cf.Mem.bytes(p), N.D(16n, U32.to_nat(p)), cf.mem.eq(p), MR.D_mono(16n, y, U32.to_nat(p), cf.min.le_p(p)))

def cf.mem.ge(+p: U32, +x: Nat, h: N.Le(x, U32.to_nat(Wa.Wasm.min(p, 65536)))) -> N.Le(N.D(16n, x), cf.Mem.bytes(p)):
  +y = U32.to_nat(Wa.Wasm.min(p, 65536))
  N.le_rw_r(N.D(16n, x), N.D(16n, y), cf.Mem.bytes(p), cf.mem.eq(p), MR.D_mono(16n, x, y, h))

def cf.hw.d(+n: Nat) -> {PH.H.W(n) == N.D(n, PH.H.bn(True{})) : Nat}:
  {==}

def cf.w32() -> {N.D(16n, U32.to_nat(65536)) == PH.H.W(32n) : Nat}:
  %Equal.sym(Nat, U32.to_nat(65536), N.D(16n, 1n), N.val_65536()) : {N.D(16n, _) == PH.H.W(32n) : Nat}
  %Equal.sym(Nat, N.D(16n, N.D(16n, 1n)), N.D(32n, 1n), N.D_add(16n, 16n, 32n, 1n, {==})) : {_ == PH.H.W(32n) : Nat}
  Equal.trans(Nat, N.D(32n, 1n), N.D(32n, PH.H.bn(True{})), PH.H.W(32n), Equal.cong(Nat, Nat, z => N.D(32n, z), 1n, PH.H.bn(True{}), {==}),
    Equal.sym(Nat, PH.H.W(32n), N.D(32n, PH.H.bn(True{})), cf.hw.d(32n)))

def cf.u32.lt(+x: U32, +W: Nat, +hW: {W == PH.H.W(32n) : Nat}) -> N.Le(1n+U32.to_nat(x), W):
  match x:
    case U32{+w}:
      N.le_rw_r(1n+Word.to_nat(32n, w), PH.H.W(32n), W, Equal.sym(Nat, W, PH.H.W(32n), hW), PH.H.bound(32n, w))

def cf.p.w(+P: Nat, +hP: {Nat.add(PH.H.W(4n), PH.H.t20(P)) == PH.H.W(32n) : Nat}, +W: Nat, +hW: {W == PH.H.W(32n) : Nat}) ->
  N.Le(2n+P, W):
  N.le_rw_r(2n+P, PH.H.W(32n), W, Equal.sym(Nat, W, PH.H.W(32n), hW),
    N.le_rw_r(2n+P, Nat.add(PH.H.W(4n), PH.H.t20(P)), PH.H.W(32n), hP,
      N.le_trans(2n+P, 2n+PH.H.t20(P), Nat.add(PH.H.W(4n), PH.H.t20(P)), PH.H.le_t20(P), N.le_add_l(14n, PH.H.t20(P)))))

def cf.room.need(i: Bool, g: Bool, +p0: U32, +nd: U32, -p: U32, ei: {U32.is_le(nd, p0) == i : Bool},
  e: {Cr.Cir.room.if(i, g, p0, nd) == Some{p} : Maybe<&2, U32>}) -> N.Le(U32.to_nat(nd), U32.to_nat(p)):
  match i g:
    case True{} _:
      %Q.some.inj(p0, p, e) : N.Le(U32.to_nat(nd), U32.to_nat(_))
      Z.le.of(nd, p0, ei)
    case False{} True{}:
      %Q.some.inj(nd, p, e) : N.Le(U32.to_nat(nd), U32.to_nat(_))
      N.le_refl(U32.to_nat(nd))
    case False{} False{}:
      Empty.absurd(N.Le(U32.to_nat(nd), U32.to_nat(p)), Q.none.some(p, e))

def cf.room.le(+b: U32, +p0: U32, +lim: U32, +p: U32, e: {Cr.Cir.room(b, p0, lim) == Some{p} : Maybe<&2, U32>},
  +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P: Nat, +hP: {Nat.add(PH.H.W(4n), PH.H.t20(P)) == PH.H.W(32n) : Nat}) -> N.Le(1n+U32.to_nat(b), cf.Mem.bytes(p)):
  +B = U32.to_nat(b)
  +sh = U32.shrn(b, 16n)
  +SH = U32.to_nat(sh)
  +nd = U32.inc(sh)
  +hB = cf.u32.lt(b, W, hW)
  +hsh = V.shrn.le(16n, b)
  +en = F.inc.nat(sh, W, hW, AE.s2w(SH, B, W, hsh, hB, F.w16(P, hP, W, hW)))
  +e1 = Equal.sym(Nat, U32.to_nat(nd), 1n+SH, en)
  +h65 = V.dlt(16n, SH, G, N.le_rw_r(1n+N.D(16n, SH), W, N.D(16n, G), Equal.sym(Nat, N.D(16n, G), W, hG),
    N.le_trans(1n+N.D(16n, SH), 1n+B, W, hsh, hB)))
  +hp = cf.room.need(U32.is_le(nd, p0), U32.is_le(nd, lim), p0, nd, p, {==}, e)
  +hm = cf.min.ge(p, U32.to_nat(nd), G, eG, hp, N.le_rw_l(1n+SH, U32.to_nat(nd), G, e1, h65))
  +hup = {(%e1 : N.Le(1n+B, N.D(16n, _)); AE.shrn.up(16n, b)) : N.Le(1n+B, N.D(16n, U32.to_nat(nd)))}
  N.le_trans(1n+B, N.D(16n, U32.to_nat(nd)), cf.Mem.bytes(p), hup, cf.mem.ge(p, U32.to_nat(nd), hm))

def cf.le.split.up(+p: Nat, +q: Nat, r: Either<&2, &2, N.Le(1n+p, q), {p == q : Nat}>) ->
  Either<&2, &2, N.Le(2n+p, 1n+q), {1n+p == 1n+q : Nat}>:
  match r:
    case Inl{x}:
      Inl{x}
    case Inr{e}:
      Inr{Equal.cong(Nat, Nat, z => 1n+z, p, q, e)}

def cf.le.split(+a: Nat, +b: Nat, h: N.Le(a, b)) -> Either<&2, &2, N.Le(1n+a, b), {a == b : Nat}>:
  match a b:
    case 0n 0n:
      Inr{{==}}
    case 0n 1n+q:
      Inl{N.le_zero(q)}
    case 1n+p 0n:
      Empty.absurd(Either<&2, &2, N.Le(2n+p, 0n), {1n+p == 0n : Nat}>, h)
    case 1n+p 1n+q:
      cf.le.split.up(p, q, cf.le.split(p, q, h))

def cf.zero.rel(c: Cmp, -x: Nat, r: N.Rel(c, x, U32.to_nat(0)), e: {x == 0n : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, r)
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, (%e : N.Le(1n+U32.to_nat(0), _); r))

def cf.zero.to(+a: U32, e: {U32.to_nat(a) == 0n : Nat}) -> {U32.is_zero(a) == True{} : Bool}:
  cf.zero.rel(U32.cmp(a, 0), U32.to_nat(a), N.U32.rel(a, 0), e)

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
      +c3 = Z.lt.to(sh, p, V.dlt(16n, U32.to_nat(sh), U32.to_nat(p),
        N.le_trans(1n+N.D(16n, U32.to_nat(sh)), 1n+U32.to_nat(d), N.D(16n, U32.to_nat(p)), V.shrn.le(16n, d), hd)))
      %Equal.sym(Bool, U32.is_zero(E), False{}, ez) : {Bool.or(_, U32.is_lt(sh, p)) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(sh, p), True{}, c3) : {Bool.or(False{}, _) == True{} : Bool}
      {==}

def cf.wasm.fits.lt(+p: U32, +a: U32, +l: U32, +h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(l)), cf.Mem.bytes(p)),
  +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, hS: N.Le(1n+Nat.add(U32.to_nat(a), U32.to_nat(l)), W)) ->
  {Wa.Wasm.fits(p, a, l) == True{} : Bool}:
  +E = U32.add(a, l)
  +S0 = Nat.add(U32.to_nat(a), U32.to_nat(l))
  +eE = Z.u32.add_ex(a, l, W, hW, hS)
  +c1 = Z.nlt.of(E, a, N.le_rw_r(U32.to_nat(a), S0, U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), S0, eE), N.le_add_r(U32.to_nat(a), U32.to_nat(l))))
  %Equal.sym(Bool, U32.is_lt(E, a), False{}, c1) : {Wa.Wasm.fits.end(_, p, E) == True{} : Bool}
  cf.fits.end.lt(U32.is_zero(E), p, E, {==}, N.le_rw_l(S0, U32.to_nat(E), cf.Mem.bytes(p), Equal.sym(Nat, U32.to_nat(E), S0, eE), h))

def cf.add.w0(V0: Nat, +W: Nat, e: {Nat.add(V0, W) == W : Nat}) -> {V0 == 0n : Nat}:
  match V0:
    case 0n:
      {==}
    case 1n+q:
      Empty.absurd({1n+q == 0n : Nat}, N.not_succ_le(W, N.le_rw_r(1n+W, 1n+Nat.add(q, W), W, e, N.le_add_l(q, W))))

def cf.add.top.go(o: Bool, +V0: Nat, -X: Nat, +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, e: {Nat.add(V0, N.D(32n, PH.H.bn(o))) == X : Nat},
  eS: {X == W : Nat}, hV: N.Le(1n+V0, W)) -> {V0 == 0n : Nat}:
  match o:
    case False{}:
      +eV = Equal.trans(Nat, V0, Nat.add(V0, N.D(32n, 0n)), W, PH.H.noc.z(32n, V0), Equal.trans(Nat, Nat.add(V0, N.D(32n, 0n)), X, W, e, eS))
      Empty.absurd({V0 == 0n : Nat}, N.not_succ_le(V0, N.le_rw_r(1n+V0, W, V0, Equal.sym(Nat, V0, W, eV), hV)))
    case True{}:
      cf.add.w0(V0, W, Equal.trans(Nat, Nat.add(V0, W), X, W,
        Equal.trans(Nat, Nat.add(V0, W), Nat.add(V0, N.D(32n, PH.H.bn(True{}))), X,
          Equal.cong(Nat, Nat, z => Nat.add(V0, z), W, N.D(32n, PH.H.bn(True{})), Equal.trans(Nat, W, PH.H.W(32n), N.D(32n, PH.H.bn(True{})), hW, cf.hw.d(32n))),
          e), eS))

def cf.add.top(+a: U32, +l: U32, +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, eS: {Nat.add(U32.to_nat(a), U32.to_nat(l)) == W : Nat}) ->
  {U32.to_nat(U32.add(a, l)) == 0n : Nat}:
  match a l:
    case U32{+aw} U32{+lw}:
      cf.add.top.go(PH.H.cout(32n, aw, lw, False{}), Word.to_nat(32n, Word.add(32n, aw, lw)), Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, lw)),
        W, hW, PH.H.adc(32n, aw, lw, False{}), eS, cf.u32.lt(U32{Word.add(32n, aw, lw)}, W, hW))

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
        MR.D_mono(16n, 1n+PG0, G, N.le_rw_r(1n+PG0, U32.to_nat(65536), G, eG, AE.nle.u32(65536, p, e))))
      +hw = N.le_trans(1n+W, 1n+N.D(16n, PG0), N.D(16n, G), N.le_trans(W, cf.Mem.bytes(p), N.D(16n, PG0), h, cf.mem.le_p(p)), hp)
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(W, N.le_rw_r(1n+W, N.D(16n, G), W, hG, hw)))

def cf.wasm.fits.top(+p: U32, +a: U32, +l: U32, +h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(l)), cf.Mem.bytes(p)),
  +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eS: {Nat.add(U32.to_nat(a), U32.to_nat(l)) == W : Nat}) -> {Wa.Wasm.fits(p, a, l) == True{} : Bool}:
  +E = U32.add(a, l)
  +e0 = cf.add.top(a, l, W, hW, eS)
  +ha = cf.top.pos(U32.to_nat(a), U32.to_nat(l), W, eS, cf.u32.lt(l, W, hW))
  +c1 = Z.lt.to(E, a, N.le_rw_l(1n, 1n+U32.to_nat(E), U32.to_nat(a),
    Equal.cong(Nat, Nat, z => 1n+z, 0n, U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), 0n, e0)), ha))
  %Equal.sym(Bool, U32.is_lt(E, a), True{}, c1) : {Wa.Wasm.fits.end(_, p, E) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(E), True{}, cf.zero.to(E, e0)) : {Bool.and(_, U32.is_le(65536, p)) == True{} : Bool}
  cf.full.if(U32.is_le(65536, p), p, {==}, W, G, eG, hG, N.le_rw_l(Nat.add(U32.to_nat(a), U32.to_nat(l)), W, cf.Mem.bytes(p), eS, h))

def cf.wasm.fits.cases(+p: U32, +a: U32, +l: U32, +h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(l)), cf.Mem.bytes(p)),
  +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  s: Either<&2, &2, N.Le(1n+Nat.add(U32.to_nat(a), U32.to_nat(l)), W), {Nat.add(U32.to_nat(a), U32.to_nat(l)) == W : Nat}>) ->
  {Wa.Wasm.fits(p, a, l) == True{} : Bool}:
  match s:
    case Inl{hS}:
      cf.wasm.fits.lt(p, a, l, h, W, hW, hS)
    case Inr{eS}:
      cf.wasm.fits.top(p, a, l, h, W, hW, G, eG, hG, eS)

def cf.wasm.fits.of(+p: U32, +a: U32, +l: U32, +h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(l)), cf.Mem.bytes(p)),
  +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat}) ->
  {Wa.Wasm.fits(p, a, l) == True{} : Bool}:
  +S0 = Nat.add(U32.to_nat(a), U32.to_nat(l))
  cf.wasm.fits.cases(p, a, l, h, W, hW, G, eG, hG, cf.le.split(S0, W, N.le_trans(S0, cf.Mem.bytes(p), W, h, cf.mem.le(p, W, G, eG, hG))))

def cf.fits.nx(+nx: U32, +pg: U32, +on: U32, h: cf.Fits.of(nx, pg, on), +W: Nat, +hW: {W == PH.H.W(32n) : Nat},
  +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P: Nat, +hP: {Nat.add(PH.H.W(4n), PH.H.t20(P)) == PH.H.W(32n) : Nat}) -> N.Le(U32.to_nat(nx), P):
  +T = PH.H.t20(U32.to_nat(nx))
  +h1 = N.le_trans(T, cf.Mem.bytes(pg), W, N.le_trans(T, Nat.add(T, U32.to_nat(on)), cf.Mem.bytes(pg), N.le_add_r(T, U32.to_nat(on)), h),
    cf.mem.le(pg, W, G, eG, hG))
  +h2 = N.le_rw_r(T, W, Nat.add(PH.H.W(4n), PH.H.t20(P)), Equal.trans(Nat, W, PH.H.W(32n), Nat.add(PH.H.W(4n), PH.H.t20(P)), hW,
    Equal.sym(Nat, Nat.add(PH.H.W(4n), PH.H.t20(P)), PH.H.W(32n), hP)), h1)
  PH.H.t20_lt(U32.to_nat(nx), 1n+P, N.le_trans(1n+T, 1n+Nat.add(PH.H.W(4n), PH.H.t20(P)), PH.H.t20(1n+P), h2, N.le_add_l(3n, PH.H.t20(P))))

def cf.fits.wasm(+nx: U32, +pg: U32, +on: U32, +h: cf.Fits.of(nx, pg, on)) ->
  {Wa.Wasm.fits(pg, Cr.Cir.at(nx), on) == True{} : Bool}:
  +W = PH.H.W(32n)
  +G = U32.to_nat(65536)
  +P = PH.H.pat(7n)
  +T = PH.H.t20(U32.to_nat(nx))
  +A0 = U32.to_nat(Cr.Cir.at(nx))
  +ea = F.at.nat(nx, P, PH.H.hP(), cf.fits.nx(nx, pg, on, h, W, {==}, G, {==}, cf.w32(), P, PH.H.hP()))
  cf.wasm.fits.of(pg, Cr.Cir.at(nx), on, N.le_rw_l(Nat.add(T, U32.to_nat(on)), Nat.add(A0, U32.to_nat(on)), cf.Mem.bytes(pg),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(on)), T, A0, Equal.sym(Nat, A0, T, ea)), h), W, {==}, G, {==}, cf.w32())

def cf.lit.P1() -> {214748365 == U32.inc(214748364) : U32}:
  {==}

def cf.lit.P1.nat(+P: Nat, +hP: {Nat.add(PH.H.W(4n), PH.H.t20(P)) == PH.H.W(32n) : Nat}, +W: Nat, +hW: {W == PH.H.W(32n) : Nat}) ->
  {U32.to_nat(214748365) == 1n+P : Nat}:
  +eP = AE.lit.P(P, hP)
  +h2 = N.le_rw_l(2n+P, 2n+U32.to_nat(214748364), W,
    Equal.cong(Nat, Nat, z => 2n+z, P, U32.to_nat(214748364), Equal.sym(Nat, U32.to_nat(214748364), P, eP)), cf.p.w(P, hP, W, hW))
  %Equal.sym(U32, 214748365, U32.inc(214748364), cf.lit.P1()) : {U32.to_nat(_) == 1n+P : Nat}
  Equal.trans(Nat, U32.to_nat(U32.inc(214748364)), 1n+U32.to_nat(214748364), 1n+P, F.inc.nat(214748364, W, hW, h2),
    Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(214748364), P, eP))

def cf.zero.nat(+a: U32, e: {U32.is_zero(a) == True{} : Bool}) -> {U32.to_nat(a) == 0n : Nat}:
  N.rel_eq(U32.cmp(a, 0), U32.to_nat(a), U32.to_nat(0), N.U32.rel(a, 0), N.toT(U32.is_zero(a), e))

def cf.ge.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_ge(c) == True{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(y, x), N.false_ne_true(e))
    case EQ{}:
      %r : N.Le(_, x)
      N.le_refl(x)
    case GT{}:
      N.weaken(y, x, r)

def cf.ge.le(+a: U32, +b: U32, e: {U32.is_ge(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  cf.ge.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def cf.nowrap.go(c: Bool, +V0: Nat, +A0: Nat, +B0: Nat, +W: Nat, +hW: {W == PH.H.W(32n) : Nat},
  e: {Nat.add(V0, N.D(32n, PH.H.bn(c))) == Nat.add(A0, B0) : Nat}, h: N.Le(B0, V0), hA: N.Le(1n+A0, W)) ->
  {V0 == Nat.add(A0, B0) : Nat}:
  match c:
    case False{}:
      Equal.trans(Nat, V0, Nat.add(V0, N.D(32n, 0n)), Nat.add(A0, B0), PH.H.noc.z(32n, V0), e)
    case True{}:
      +e2 = Equal.trans(Nat, Nat.add(V0, W), Nat.add(V0, N.D(32n, PH.H.bn(True{}))), Nat.add(A0, B0),
        Equal.cong(Nat, Nat, z => Nat.add(V0, z), W, N.D(32n, PH.H.bn(True{})), Equal.trans(Nat, W, PH.H.W(32n), N.D(32n, PH.H.bn(True{})), hW, cf.hw.d(32n))), e)
      +l1 = N.le_rw_r(Nat.add(B0, W), Nat.add(V0, W), Nat.add(A0, B0), e2, N.add_mono(B0, V0, W, W, h, N.le_refl(W)))
      +l2 = N.le_rw_r(1n+Nat.add(A0, B0), Nat.add(W, B0), Nat.add(B0, W), Z.add.comm(W, B0), N.add_mono(1n+A0, W, B0, B0, hA, N.le_refl(B0)))
      Empty.absurd({V0 == Nat.add(A0, B0) : Nat}, N.not_succ_le(Nat.add(A0, B0), N.le_trans(1n+Nat.add(A0, B0), Nat.add(B0, W), Nat.add(A0, B0), l2, l1)))

def cf.add.nowrap(+x: U32, +y: U32, h: N.Le(U32.to_nat(y), U32.to_nat(U32.add(x, y))), +W: Nat, +hW: {W == PH.H.W(32n) : Nat}) ->
  {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  match x y:
    case U32{+xw} U32{+yw}:
      cf.nowrap.go(PH.H.cout(32n, xw, yw, False{}), Word.to_nat(32n, Word.add(32n, xw, yw)), Word.to_nat(32n, xw), Word.to_nat(32n, yw),
        W, hW, PH.H.adc(32n, xw, yw, False{}), h, cf.u32.lt(U32{xw}, W, hW))

def cf.alloc.room(+nx: U32, +pg: U32, +lm: U32, +on: U32, +p: U32,
  ez: {U32.is_zero(on) == True{} : Bool}, el: {U32.is_lt(nx, 214748364) == True{} : Bool},
  e: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), 19), pg, lm) == Some{p} : Maybe<&2, U32>},
  +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P: Nat, +hP: {Nat.add(PH.H.W(4n), PH.H.t20(P)) == PH.H.W(32n) : Nat}) -> cf.Fits.of(U32.inc(nx), p, on):
  +X = U32.to_nat(nx)
  +T = PH.H.t20(X)
  +b = U32.add(Cr.Cir.at(nx), 19)
  +hnx = N.le_rw_r(1n+X, U32.to_nat(214748364), P, AE.lit.P(P, hP), Z.lt.of(nx, 214748364, el))
  +h20 = N.le_rw_l(1n+U32.to_nat(b), 20n+T, cf.Mem.bytes(p),
    Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(b), 19n+T, AE.room.b(nx, P, hP, W, hW, hnx)), cf.room.le(b, pg, lm, p, e, W, hW, G, eG, hG, P, hP))
  +einc = F.inc.nat(nx, W, hW, N.le_trans(2n+X, 1n+P, W, hnx, N.weaken(1n+P, W, cf.p.w(P, hP, W, hW))))
  +e1 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+X, einc) : {Nat.add(PH.H.t20(_), U32.to_nat(on)) == 20n+T : Nat};
      %Equal.sym(Nat, U32.to_nat(on), 0n, cf.zero.nat(on, ez)) : {Nat.add(PH.H.t20(1n+X), _) == 20n+T : Nat};
      N.add_zero(PH.H.t20(1n+X))) : {Nat.add(PH.H.t20(U32.to_nat(U32.inc(nx))), U32.to_nat(on)) == 20n+T : Nat}}
  N.le_rw_l(20n+T, Nat.add(PH.H.t20(U32.to_nat(U32.inc(nx))), U32.to_nat(on)), cf.Mem.bytes(p),
    Equal.sym(Nat, Nat.add(PH.H.t20(U32.to_nat(U32.inc(nx))), U32.to_nat(on)), 20n+T, e1), h20)

def cf.emit.room(+nx: U32, +on: U32, +pg: U32, +lm: U32, +p: U32,
  +ok: {Bool.and(U32.is_lt(nx, 214748365), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)) == True{} : Bool},
  e: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), on), pg, lm) == Some{p} : Maybe<&2, U32>},
  +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P: Nat, +hP: {Nat.add(PH.H.W(4n), PH.H.t20(P)) == PH.H.W(32n) : Nat}) -> cf.Fits.of(nx, p, U32.inc(on)):
  +X = U32.to_nat(nx)
  +ON = U32.to_nat(on)
  +T = PH.H.t20(X)
  +a = Cr.Cir.at(nx)
  +b = U32.add(a, on)
  +hnx = N.le_rw_r(1n+X, U32.to_nat(214748365), 1n+P, cf.lit.P1.nat(P, hP, W, hW),
    Z.lt.of(nx, 214748365, PH.H.and_l(U32.is_lt(nx, 214748365), U32.is_ge(b, on), ok)))
  +ea = F.at.nat(nx, P, hP, hnx)
  +eb = cf.add.nowrap(a, on, cf.ge.le(b, on, PH.H.and_r(U32.is_lt(nx, 214748365), U32.is_ge(b, on), ok)), W, hW)
  +e3 = Equal.trans(Nat, Nat.add(T, ON), Nat.add(U32.to_nat(a), ON), U32.to_nat(b),
    Equal.cong(Nat, Nat, z => Nat.add(z, ON), T, U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), T, ea)),
    Equal.sym(Nat, U32.to_nat(b), Nat.add(U32.to_nat(a), ON), eb))
  +e2 = Equal.trans(Nat, Nat.add(T, 1n+ON), 1n+Nat.add(T, ON), 1n+U32.to_nat(b), N.add_succ_r(T, ON),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(T, ON), U32.to_nat(b), e3))
  +hs = N.add_mono(T, T, U32.to_nat(U32.inc(on)), 1n+ON, N.le_refl(T), N.U32.inc_le(on))
  N.le_trans(Nat.add(T, U32.to_nat(U32.inc(on))), 1n+U32.to_nat(b), cf.Mem.bytes(p),
    N.le_rw_r(Nat.add(T, U32.to_nat(U32.inc(on))), Nat.add(T, 1n+ON), 1n+U32.to_nat(b), e2, hs),
    cf.room.le(b, pg, lm, p, e, W, hW, G, eG, hG, P, hP))

def cf.fits.set.of(rs: Maybe<&2, List<&2, U32>>, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.set.of(rs, st)):
  match rs st:
    case Some{x} Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      h
    case None{} _:
      Unit{}

def cf.fits.set(r: Nat, v: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.set(r, v, st)):
  match v st:
    case Some{x} Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      cf.fits.set.of(Cr.Cir.regs.set(rg, r, x), st, h)
    case None{} _:
      Unit{}

def cf.fits.store.if(ok: Bool, k: Nat, +i: U32, v: U32, +st: Cr.Cir.State, h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec.store.if(ok, k, i, v, st)):
  match ok st:
    case True{} Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      h
    case False{} _:
      Unit{}

def cf.fits.store(k: Nat, c: Maybe<&2, U32>, v: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.Fits(st)) ->
  cf.FitsOut(Cr.Cir.exec.store(k, c, v, st)):
  match c v st:
    case Some{+i} Some{x} Cr.Cir.State{rg, cl, +nx, +fi, +im, pg, lm, inp, ou, on}:
      cf.fits.store.if(Cr.Cir.is_cell(i, im, fi, nx), k, i, x, st, h)
    case Some{i} None{} _:
      Unit{}
    case None{} _ _:
      Unit{}

def cf.fits.bump.of(pm: Maybe<&2, U32>, r: Nat, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, ez: {U32.is_zero(on) == True{} : Bool},
  el: {U32.is_lt(nx, 214748364) == True{} : Bool}, e: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), 19), pg, lm) == pm : Maybe<&2, U32>}) ->
  cf.FitsOut(Cr.Cir.exec.bump.of(r, nx, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}, pm)):
  match pm:
    case Some{+p}:
      cf.fits.set(r, Some{nx}, Cr.Cir.State{rg, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), U32.inc(nx), fi, im, p, lm, inp, ou, on},
        cf.alloc.room(nx, pg, lm, on, p, ez, el, e, PH.H.W(32n), {==}, U32.to_nat(65536), {==}, cf.w32(), PH.H.pat(7n), PH.H.hP()))
    case None{}:
      Unit{}

def cf.fits.bump.if(c: Bool, r: Nat, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, ez: {U32.is_zero(on) == True{} : Bool},
  el: {U32.is_lt(nx, 214748364) == c : Bool}) ->
  cf.FitsOut(Cr.Cir.exec.bump.if(c, r, nx, pg, lm, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})):
  match c:
    case True{}:
      cf.fits.bump.of(Cr.Cir.room(U32.add(Cr.Cir.at(nx), 19), pg, lm), r, rg, cl, nx, fi, im, pg, lm, inp, ou, on, ez, el, {==})
    case False{}:
      Unit{}

def cf.fits.alloc.if(z: Bool, r: Nat, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, ez: {U32.is_zero(on) == z : Bool}) ->
  cf.FitsOut(Cr.Cir.exec.alloc.if(z, r, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})):
  match z:
    case True{}:
      cf.fits.bump.if(U32.is_lt(nx, 214748364), r, rg, cl, nx, fi, im, pg, lm, inp, ou, on, ez, {==})
    case False{}:
      Unit{}

def cf.fits.alloc(r: Nat, +st: Cr.Cir.State) -> cf.FitsOut(Cr.Cir.exec.alloc(r, st)):
  match st:
    case Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      cf.fits.alloc.if(U32.is_zero(on), r, rg, cl, nx, fi, im, pg, lm, inp, ou, on, {==})

def cf.fits.emit.of(pm: Maybe<&2, U32>, x: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  ok: {Bool.and(U32.is_lt(nx, 214748365), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)) == True{} : Bool},
  e: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), on), pg, lm) == pm : Maybe<&2, U32>}) ->
  cf.FitsOut(Cr.Cir.exec.emit.of(pm, x, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})):
  match pm:
    case Some{+p}:
      cf.emit.room(nx, on, pg, lm, p, ok, e, PH.H.W(32n), {==}, U32.to_nat(65536), {==}, cf.w32(), PH.H.pat(7n), PH.H.hP())
    case None{}:
      Unit{}

def cf.fits.emit.if(c: Bool, x: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  ok: {Bool.and(U32.is_lt(nx, 214748365), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)) == c : Bool}) ->
  cf.FitsOut(Cr.Cir.exec.emit.if(c, U32.add(Cr.Cir.at(nx), on), x, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})):
  match c:
    case True{}:
      cf.fits.emit.of(Cr.Cir.room(U32.add(Cr.Cir.at(nx), on), pg, lm), x, rg, cl, nx, fi, im, pg, lm, inp, ou, on, ok, {==})
    case False{}:
      Unit{}

def cf.fits.emit(v: Maybe<&2, U32>, +st: Cr.Cir.State) -> cf.FitsOut(Cr.Cir.exec.emit(v, st)):
  match v st:
    case Some{x} Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      cf.fits.emit.if(Bool.and(U32.is_lt(nx, 214748365), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)), x, rg, cl, nx, fi, im, pg, lm, inp, ou, on, {==})
    case None{} _:
      Unit{}

def cf.fits.then(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, ho: cf.FitsOut(o), hk: @t: Cr.Cir.State -> cf.Fits(t) -> cf.FitsOut(k(t))) ->
  cf.FitsOut(Cr.Cir.exec.then(o, k)):
  match o:
    case Cr.Cir.Out.next{st}:
      hk(st, ho)
    case Cr.Cir.Out.halt{s, st}:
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

def cf.fits.exec(+f: Nat, s: Cr.Cir.Stmt, +st: Cr.Cir.State, +h: cf.Fits(st)) -> cf.FitsOut(Cr.Cir.exec(f, s, st)):
  match f s:
    case _ Cr.Cir.Stmt.nop{}:
      h
    case _ Cr.Cir.Stmt.set{r, e}:
      cf.fits.set(r, Cr.Cir.eval(e, st), st, h)
    case _ Cr.Cir.Stmt.store{k, c, v}:
      cf.fits.store(k, Cr.Cir.eval(c, st), Cr.Cir.eval(v, st), st, h)
    case _ Cr.Cir.Stmt.alloc{r}:
      cf.fits.alloc(r, st)
    case _ Cr.Cir.Stmt.emit{v}:
      cf.fits.emit(Cr.Cir.eval(v, st), st)
    case _ Cr.Cir.Stmt.seq{+a, +b}:
      cf.fits.then(Cr.Cir.exec(f, a, st), t => Cr.Cir.exec(f, b, t), cf.fits.exec(f, a, st, h), t => ht => cf.fits.exec(f, b, t, ht))
    case _ Cr.Cir.Stmt.if{c, +t, +e}:
      cf.fits.if(Cr.Cir.eval(c, st), u => Cr.Cir.exec(f, t, st), u => Cr.Cir.exec(f, e, st), cf.fits.exec(f, t, st, h), cf.fits.exec(f, e, st, h))
    case 0n Cr.Cir.Stmt.while{_, _}:
      Unit{}
    case 1n+g Cr.Cir.Stmt.while{+c, +body}:
      cf.fits.if(Cr.Cir.eval(c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec(g, body, st), t => Cr.Cir.exec(g, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st},
        cf.fits.then(Cr.Cir.exec(g, body, st), t => Cr.Cir.exec(g, Cr.Cir.Stmt.while{c, body}, t), cf.fits.exec(g, body, st, h),
          t => ht => cf.fits.exec(g, Cr.Cir.Stmt.while{c, body}, t, ht)),
        h)
    case _ Cr.Cir.Stmt.halt{_}:
      h

def cf.Pz.op(o: Wa.Wasm.Op, a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Bool:
  match a b:
    case Cr.Cir.Expr.get{r} Cr.Cir.Expr.const{n}:
      Bool.and(Nat.is_eq(r, Mc.R.free()), U32.is_zero(Wa.Wasm.op(o, 0, n)))
    case _ _:
      False{}

def cf.Pz(c: Cr.Cir.Expr) -> Bool:
  match c:
    case Cr.Cir.Expr.op{o, a, b}:
      cf.Pz.op(o, a, b)
    case _:
      False{}

def cf.Keeps(s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.set{r, _}:
      Bool.not(Nat.is_eq(r, Mc.R.free()))
    case Cr.Cir.Stmt.alloc{r}:
      Bool.not(Nat.is_eq(r, Mc.R.free()))
    case Cr.Cir.Stmt.seq{a, b}:
      Bool.and(cf.Keeps(a), cf.Keeps(b))
    case Cr.Cir.Stmt.if{c, t, e}:
      Bool.and(Bool.or(cf.Pz(c), cf.Keeps(t)), cf.Keeps(e))
    case Cr.Cir.Stmt.while{_, body}:
      cf.Keeps(body)
    case Cr.Cir.Stmt.halt{_}:
      False{}
    case _:
      True{}

def cf.Fit(s: Cr.Cir.Stmt, +m: Bool) -> Bool:
  match s:
    case Cr.Cir.Stmt.alloc{_}:
      True{}
    case Cr.Cir.Stmt.emit{_}:
      True{}
    case Cr.Cir.Stmt.seq{a, b}:
      cf.Fit(b, cf.Fit(a, m))
    case Cr.Cir.Stmt.if{c, t, e}:
      Bool.and(Bool.or(cf.Pz(c), cf.Fit(t, m)), cf.Fit(e, m))
    case _:
      m

def cf.Kept(m: Bool, +st: Cr.Cir.State) -> Data:
  match m:
    case True{}:
      S.P2(cf.NewCells(st), cf.Fits(st))
    case False{}:
      cf.NewCells(st)

def cf.KeptOut(m: Bool, o: Cr.Cir.Out) -> Data:
  match o:
    case Cr.Cir.Out.next{st}:
      cf.Kept(m, st)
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

def cf.kept.and_l(+x: Bool, +y: Bool, -st: Cr.Cir.State, h: cf.Kept(x, st)) -> cf.Kept(Bool.and(x, y), st):
  match x y:
    case True{} True{}:
      h
    case True{} False{}:
      cf.kept.new(True{}, st, h)
    case False{} _:
      h

def cf.kept.and_r(+x: Bool, +y: Bool, -st: Cr.Cir.State, h: cf.Kept(y, st)) -> cf.Kept(Bool.and(x, y), st):
  match x:
    case True{}:
      h
    case False{}:
      cf.kept.new(y, st, h)

def cf.kept.out_l(+x: Bool, +y: Bool, o: Cr.Cir.Out, h: cf.KeptOut(x, o)) -> cf.KeptOut(Bool.and(x, y), o):
  match o:
    case Cr.Cir.Out.next{st}:
      cf.kept.and_l(x, y, st, h)
    case Cr.Cir.Out.halt{s, st}:
      match h:
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.kept.out_r(+x: Bool, +y: Bool, o: Cr.Cir.Out, h: cf.KeptOut(y, o)) -> cf.KeptOut(Bool.and(x, y), o):
  match o:
    case Cr.Cir.Out.next{st}:
      cf.kept.and_r(x, y, st, h)
    case Cr.Cir.Out.halt{s, st}:
      match h:
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.kept.both(o: Cr.Cir.Out, hn: cf.KeptOut(False{}, o), hf: cf.FitsOut(o)) -> cf.KeptOut(True{}, o):
  match o:
    case Cr.Cir.Out.next{st}:
      (hn, hf)
    case Cr.Cir.Out.halt{s, st}:
      match hn:
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.kept.regs(+m: Bool, -rg: List<&2, U32>, +rs: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32,
  +lm: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  en: {List.get(&2, U32, rs, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  h: cf.Kept(m, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})) -> cf.Kept(m, Cr.Cir.State{rs, cl, nx, fi, im, pg, lm, inp, ou, on}):
  match m:
    case True{}:
      (a, b) = h
      (en, b)
    case False{}:
      en

def cf.set.other(+rg: List<&2, U32>, +r: Nat, +x: U32, hlt: {Nat.is_lt(r, List.length(&2, U32, rg)) == True{} : Bool},
  hr: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  h0: {List.get(&2, U32, rg, Mc.R.free()) == Some{0} : Maybe<&2, U32>}) ->
  {List.get(&2, U32, List.set(&2, U32, rg, r, x), Mc.R.free()) == Some{0} : Maybe<&2, U32>}:
  +e1 = K.list.get_set(U32, rg, r, x, Mc.R.free(), hlt)
  %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, rg, r, x), Mc.R.free()),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, Mc.R.free()), Some{x}, List.get(&2, U32, rg, Mc.R.free())), e1) :
    {_ == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Bool, Nat.is_eq(r, Mc.R.free()), False{}, hr) :
    {Bool.pick(Maybe<&2, U32>, _, Some{x}, List.get(&2, U32, rg, Mc.R.free())) == Some{0} : Maybe<&2, U32>}
  h0

def cf.kept.set.if(b: Bool, +m: Bool, +r: Nat, +x: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32,
  +lm: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, eb: {Nat.is_lt(r, List.length(&2, U32, rg)) == b : Bool},
  hr: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +h: cf.Kept(m, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})) ->
  cf.KeptOut(m, Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(b, rg, r, x), Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})):
  match b:
    case True{}:
      cf.kept.regs(m, rg, List.set(&2, U32, rg, r, x), cl, nx, fi, im, pg, lm, inp, ou, on,
        cf.set.other(rg, r, x, eb, hr, cf.kept.new(m, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}, h)), h)
    case False{}:
      Unit{}

def cf.kept.set(+m: Bool, +r: Nat, v: Maybe<&2, U32>, +st: Cr.Cir.State, hr: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +h: cf.Kept(m, st)) -> cf.KeptOut(m, Cr.Cir.exec.set(r, v, st)):
  match v st:
    case Some{x} Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      cf.kept.set.if(Nat.is_lt(r, List.length(&2, U32, rg)), m, r, x, rg, cl, nx, fi, im, pg, lm, inp, ou, on, {==}, hr, h)
    case None{} _:
      Unit{}

def cf.kept.cells(+m: Bool, +rg: List<&2, U32>, -cl: Cr.Cir.Cells, -c2: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32,
  +lm: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  h: cf.Kept(m, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})) -> cf.Kept(m, Cr.Cir.State{rg, c2, nx, fi, im, pg, lm, inp, ou, on}):
  match m:
    case True{}:
      (a, b) = h
      (a, b)
    case False{}:
      h

def cf.kept.store.if(ok: Bool, k: Nat, +i: U32, v: U32, +m: Bool, +st: Cr.Cir.State, h: cf.Kept(m, st)) ->
  cf.KeptOut(m, Cr.Cir.exec.store.if(ok, k, i, v, st)):
  match ok st:
    case True{} Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      cf.kept.cells(m, rg, cl, Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), v)), nx, fi, im, pg, lm, inp, ou, on, h)
    case False{} _:
      Unit{}

def cf.kept.store(+m: Bool, k: Nat, c: Maybe<&2, U32>, v: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.Kept(m, st)) ->
  cf.KeptOut(m, Cr.Cir.exec.store(k, c, v, st)):
  match c v st:
    case Some{+i} Some{x} Cr.Cir.State{rg, cl, +nx, +fi, +im, pg, lm, inp, ou, on}:
      cf.kept.store.if(Cr.Cir.is_cell(i, im, fi, nx), k, i, x, m, st, h)
    case Some{i} None{} _:
      Unit{}
    case None{} _ _:
      Unit{}

def cf.new.bump.of(pm: Maybe<&2, U32>, +r: Nat, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, hr: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +h: cf.NewCells(Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})) ->
  cf.KeptOut(False{}, Cr.Cir.exec.bump.of(r, nx, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}, pm)):
  match pm:
    case Some{p}:
      cf.kept.set(False{}, r, Some{nx}, Cr.Cir.State{rg, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), U32.inc(nx), fi, im, p, lm, inp, ou, on}, hr, h)
    case None{}:
      Unit{}

def cf.new.bump.if(c: Bool, +r: Nat, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, hr: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +h: cf.NewCells(Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})) ->
  cf.KeptOut(False{}, Cr.Cir.exec.bump.if(c, r, nx, pg, lm, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})):
  match c:
    case True{}:
      cf.new.bump.of(Cr.Cir.room(U32.add(Cr.Cir.at(nx), 19), pg, lm), r, rg, cl, nx, fi, im, pg, lm, inp, ou, on, hr, h)
    case False{}:
      Unit{}

def cf.new.alloc.if(z: Bool, +r: Nat, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, hr: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +h: cf.NewCells(Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})) ->
  cf.KeptOut(False{}, Cr.Cir.exec.alloc.if(z, r, Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on})):
  match z:
    case True{}:
      cf.new.bump.if(U32.is_lt(nx, 214748364), r, rg, cl, nx, fi, im, pg, lm, inp, ou, on, hr, h)
    case False{}:
      Unit{}

def cf.new.alloc(+r: Nat, +st: Cr.Cir.State, hr: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool}, +h: cf.NewCells(st)) ->
  cf.KeptOut(False{}, Cr.Cir.exec.alloc(r, st)):
  match st:
    case Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      cf.new.alloc.if(U32.is_zero(on), r, rg, cl, nx, fi, im, pg, lm, inp, ou, on, hr, h)

def cf.new.emit.of(pm: Maybe<&2, U32>, x: U32, +st: Cr.Cir.State, h: cf.NewCells(st)) -> cf.KeptOut(False{}, Cr.Cir.exec.emit.of(pm, x, st)):
  match pm st:
    case Some{p} Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      h
    case None{} _:
      Unit{}

def cf.new.emit.if(ok: Bool, +b: U32, x: U32, +st: Cr.Cir.State, h: cf.NewCells(st)) -> cf.KeptOut(False{}, Cr.Cir.exec.emit.if(ok, b, x, st)):
  match ok st:
    case True{} Cr.Cir.State{rg, cl, nx, fi, im, +pg, lm, inp, ou, on}:
      cf.new.emit.of(Cr.Cir.room(b, pg, lm), x, st, h)
    case False{} _:
      Unit{}

def cf.new.emit(v: Maybe<&2, U32>, +st: Cr.Cir.State, h: cf.NewCells(st)) -> cf.KeptOut(False{}, Cr.Cir.exec.emit(v, st)):
  match v st:
    case Some{x} Cr.Cir.State{rg, cl, +nx, fi, im, pg, lm, inp, ou, +on}:
      cf.new.emit.if(Bool.and(U32.is_lt(nx, 214748365), U32.is_ge(U32.add(Cr.Cir.at(nx), on), on)), U32.add(Cr.Cir.at(nx), on), x, st, h)
    case None{} _:
      Unit{}

def cf.kept.alloc(+m: Bool, +r: Nat, +st: Cr.Cir.State, hr: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool}, +h: cf.Kept(m, st)) ->
  cf.KeptOut(True{}, Cr.Cir.exec.alloc(r, st)):
  cf.kept.both(Cr.Cir.exec.alloc(r, st), cf.new.alloc(r, st, hr, cf.kept.new(m, st, h)), cf.fits.alloc(r, st))

def cf.kept.emit(+m: Bool, +v: Maybe<&2, U32>, +st: Cr.Cir.State, +h: cf.Kept(m, st)) -> cf.KeptOut(True{}, Cr.Cir.exec.emit(v, st)):
  cf.kept.both(Cr.Cir.exec.emit(v, st), cf.new.emit(v, st, cf.kept.new(m, st, h)), cf.fits.emit(v, st))

def cf.kept.then(-x: Bool, -y: Bool, o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, ho: cf.KeptOut(x, o),
  hk: @t: Cr.Cir.State -> cf.Kept(x, t) -> cf.KeptOut(y, k(t))) -> cf.KeptOut(y, Cr.Cir.exec.then(o, k)):
  match o:
    case Cr.Cir.Out.next{st}:
      hk(st, ho)
    case Cr.Cir.Out.halt{s, st}:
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

def cf.Zero(v: Maybe<&2, U32>) -> Data:
  match v:
    case Some{x}:
      {U32.is_zero(x) == True{} : Bool}
    case None{}:
      Empty

def cf.kept.if.z(c: Maybe<&2, U32>, -x: Bool, -yes: Unit -> Cr.Cir.Out, -no: Unit -> Cr.Cir.Out, z: cf.Zero(c), hn: cf.KeptOut(x, no(Unit{}))) ->
  cf.KeptOut(x, Cr.Cir.exec.if(c, yes, no)):
  match c:
    case Some{v}:
      %Equal.sym(Bool, U32.is_zero(v), True{}, z) : cf.KeptOut(x, Cr.Cir.exec.if.of(_, yes, no))
      hn
    case None{}:
      match z:

def cf.pz.of(+o: Wa.Wasm.Op, +r: Nat, +n: U32, +st: Cr.Cir.State, +h: cf.NewCells(st),
  er: {Nat.is_eq(r, Mc.R.free()) == True{} : Bool}, ez: {U32.is_zero(Wa.Wasm.op(o, 0, n)) == True{} : Bool}) ->
  cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.get{r}, Cr.Cir.Expr.const{n}}, st)):
  match st:
    case Cr.Cir.State{rg, cl, nx, fi, im, pg, lm, inp, ou, on}:
      %Equal.sym(Nat, r, Mc.R.free(), K.nat.is_eq_ok(r, Mc.R.free(), er)) : cf.Zero(Cr.Cir.eval.op(o, List.get(&2, U32, rg, _), Some{n}))
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, rg, Mc.R.free()), Some{0}, h) : cf.Zero(Cr.Cir.eval.op(o, _, Some{n}))
      ez

def cf.pz.get(+o: Wa.Wasm.Op, +r: Nat, b: Cr.Cir.Expr, +st: Cr.Cir.State, +h: cf.NewCells(st),
  +e: {cf.Pz.op(o, Cr.Cir.Expr.get{r}, b) == True{} : Bool}) -> cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.get{r}, b}, st)):
  match b:
    case Cr.Cir.Expr.const{+n}:
      cf.pz.of(o, r, n, st, h, PH.H.and_l(Nat.is_eq(r, Mc.R.free()), U32.is_zero(Wa.Wasm.op(o, 0, n)), e),
        PH.H.and_r(Nat.is_eq(r, Mc.R.free()), U32.is_zero(Wa.Wasm.op(o, 0, n)), e))
    case Cr.Cir.Expr.get{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.get{r}, Cr.Cir.Expr.get{x0}}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.op{x0, x1, x2}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.get{r}, Cr.Cir.Expr.op{x0, x1, x2}}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.eqz{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.get{r}, Cr.Cir.Expr.eqz{x0}}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.field{x0, x1}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.get{r}, Cr.Cir.Expr.field{x0, x1}}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.byte{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.get{r}, Cr.Cir.Expr.byte{x0}}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.size{}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.get{r}, Cr.Cir.Expr.size{}}, st)), N.false_ne_true(e))

def cf.pz.op(+o: Wa.Wasm.Op, a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +h: cf.NewCells(st),
  +e: {cf.Pz.op(o, a, b) == True{} : Bool}) -> cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, a, b}, st)):
  match a:
    case Cr.Cir.Expr.get{+r}:
      cf.pz.get(o, r, b, st, h, e)
    case Cr.Cir.Expr.const{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.const{x0}, b}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.op{x0, x1, x2}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.op{x0, x1, x2}, b}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.eqz{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.eqz{x0}, b}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.field{x0, x1}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.field{x0, x1}, b}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.byte{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.byte{x0}, b}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.size{}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.op{o, Cr.Cir.Expr.size{}, b}, st)), N.false_ne_true(e))

def cf.pz.zero(c: Cr.Cir.Expr, +st: Cr.Cir.State, +h: cf.NewCells(st), +e: {cf.Pz(c) == True{} : Bool}) -> cf.Zero(Cr.Cir.eval(c, st)):
  match c:
    case Cr.Cir.Expr.op{+o, +a, +b}:
      cf.pz.op(o, a, b, st, h, e)
    case Cr.Cir.Expr.const{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.const{x0}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.get{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.get{x0}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.eqz{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.eqz{x0}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.field{x0, x1}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.field{x0, x1}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.byte{x0}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.byte{x0}, st)), N.false_ne_true(e))
    case Cr.Cir.Expr.size{}:
      Empty.absurd(cf.Zero(Cr.Cir.eval(Cr.Cir.Expr.size{}, st)), N.false_ne_true(e))

def cf.keeps.if(z: Bool, +c: Cr.Cir.Expr, +st: Cr.Cir.State, yes: Unit -> Cr.Cir.Out, no: Unit -> Cr.Cir.Out,
  +kt: Bool, +ke: Bool, +tt: Bool, +te: Bool, ez: {cf.Pz(c) == z : Bool}, h: cf.NewCells(st),
  +k: {Bool.and(Bool.or(z, kt), ke) == True{} : Bool},
  iy: {kt == True{} : Bool} -> cf.KeptOut(tt, yes(Unit{})), ino: {ke == True{} : Bool} -> cf.KeptOut(te, no(Unit{}))) ->
  cf.KeptOut(Bool.and(Bool.or(z, tt), te), Cr.Cir.exec.if(Cr.Cir.eval(c, st), yes, no)):
  match z:
    case True{}:
      cf.kept.if.z(Cr.Cir.eval(c, st), te, yes, no, cf.pz.zero(c, st, h, ez), ino(k))
    case False{}:
      cf.kept.if(Bool.and(tt, te), Cr.Cir.eval(c, st), yes, no,
        cf.kept.out_l(tt, te, yes(Unit{}), iy(PH.H.and_l(kt, ke, k))), cf.kept.out_r(tt, te, no(Unit{}), ino(PH.H.and_r(kt, ke, k))))

def cf.fit.true(s: Cr.Cir.Stmt) -> {cf.Fit(s, True{}) == True{} : Bool}:
  match s:
    case Cr.Cir.Stmt.seq{+a, +b}:
      %Equal.sym(Bool, cf.Fit(a, True{}), True{}, cf.fit.true(a)) : {cf.Fit(b, _) == True{} : Bool}
      cf.fit.true(b)
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      %Equal.sym(Bool, cf.Fit(t, True{}), True{}, cf.fit.true(t)) : {Bool.and(Bool.or(cf.Pz(c), _), cf.Fit(e, True{})) == True{} : Bool}
      %Equal.sym(Bool, cf.Fit(e, True{}), True{}, cf.fit.true(e)) : {Bool.and(Bool.or(cf.Pz(c), True{}), _) == True{} : Bool}
      %Equal.sym(Bool, Bool.or(cf.Pz(c), True{}), True{}, Z.or.true(cf.Pz(c))) : {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case Cr.Cir.Stmt.nop{}:
      {==}
    case Cr.Cir.Stmt.set{_, _}:
      {==}
    case Cr.Cir.Stmt.store{_, _, _}:
      {==}
    case Cr.Cir.Stmt.alloc{_}:
      {==}
    case Cr.Cir.Stmt.emit{_}:
      {==}
    case Cr.Cir.Stmt.while{_, _}:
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

def cf.keeps.ok(+f: Nat, s: Cr.Cir.Stmt, +st: Cr.Cir.State, +m: Bool, +k: {cf.Keeps(s) == True{} : Bool}, +h: cf.Kept(m, st)) ->
  cf.KeptOut(cf.Fit(s, m), Cr.Cir.exec(f, s, st)):
  match f s:
    case _ Cr.Cir.Stmt.nop{}:
      h
    case _ Cr.Cir.Stmt.set{+r, e}:
      cf.kept.set(m, r, Cr.Cir.eval(e, st), st, Z.not.t(Nat.is_eq(r, Mc.R.free()), k), h)
    case _ Cr.Cir.Stmt.store{j, c, v}:
      cf.kept.store(m, j, Cr.Cir.eval(c, st), Cr.Cir.eval(v, st), st, h)
    case _ Cr.Cir.Stmt.alloc{+r}:
      cf.kept.alloc(m, r, st, Z.not.t(Nat.is_eq(r, Mc.R.free()), k), h)
    case _ Cr.Cir.Stmt.emit{v}:
      cf.kept.emit(m, Cr.Cir.eval(v, st), st, h)
    case _ Cr.Cir.Stmt.seq{+a, +b}:
      cf.kept.then(cf.Fit(a, m), cf.Fit(b, cf.Fit(a, m)), Cr.Cir.exec(f, a, st), t => Cr.Cir.exec(f, b, t),
        cf.keeps.ok(f, a, st, m, PH.H.and_l(cf.Keeps(a), cf.Keeps(b), k), h),
        t => ht => cf.keeps.ok(f, b, t, cf.Fit(a, m), PH.H.and_r(cf.Keeps(a), cf.Keeps(b), k), ht))
    case _ Cr.Cir.Stmt.if{+c, +t, +e}:
      cf.keeps.if(cf.Pz(c), c, st, u => Cr.Cir.exec(f, t, st), u => Cr.Cir.exec(f, e, st), cf.Keeps(t), cf.Keeps(e), cf.Fit(t, m), cf.Fit(e, m),
        {==}, cf.kept.new(m, st, h), k, kt => cf.keeps.ok(f, t, st, m, kt, h), ke => cf.keeps.ok(f, e, st, m, ke, h))
    case 0n Cr.Cir.Stmt.while{_, _}:
      Unit{}
    case 1n+g Cr.Cir.Stmt.while{+c, +body}:
      cf.kept.if(m, Cr.Cir.eval(c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec(g, body, st), t => Cr.Cir.exec(g, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st},
        cf.kept.then(cf.Fit(body, m), m, Cr.Cir.exec(g, body, st), t => Cr.Cir.exec(g, Cr.Cir.Stmt.while{c, body}, t),
          cf.keeps.ok(g, body, st, m, k, h),
          t => ht => cf.keeps.ok(g, Cr.Cir.Stmt.while{c, body}, t, m, k, cf.kept.weak(body, m, t, ht))),
        h)
    case _ Cr.Cir.Stmt.halt{_}:
      N.false_ne_true(k)

def cf.input.keeps() -> {cf.Keeps(Mc.M.input()) == True{} : Bool}:
  {==}

def cf.input.fit() -> {cf.Fit(Mc.M.input(), False{}) == True{} : Bool}:
  {==}

def cf.kept.fits(o: Cr.Cir.Out, h: cf.KeptOut(True{}, o)) -> cf.FitsOut(o):
  match o:
    case Cr.Cir.Out.next{st}:
      (a, b) = h
      b
    case Cr.Cir.Out.halt{s, st}:
      match h:
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cf.fits.input(+f: Nat, +st: Cr.Cir.State, h: cf.NewCells(st)) -> cf.FitsOut(Cr.Cir.exec(f, Mc.M.input(), st)):
  cf.kept.fits(Cr.Cir.exec(f, Mc.M.input(), st),
    (%cf.input.fit() : cf.KeptOut(_, Cr.Cir.exec(f, Mc.M.input(), st)); cf.keeps.ok(f, Mc.M.input(), st, False{}, cf.input.keeps(), h)))

def cf.fits.seq(+f: Nat, +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt, +st: Cr.Cir.State, ha: cf.FitsOut(Cr.Cir.exec(f, a, st))) ->
  cf.FitsOut(Cr.Cir.exec(f, Cr.Cir.Stmt.seq{a, b}, st)):
  match f:
    case 0n:
      cf.fits.then(Cr.Cir.exec(0n, a, st), t => Cr.Cir.exec(0n, b, t), ha, t => ht => cf.fits.exec(0n, b, t, ht))
    case 1n+g:
      cf.fits.then(Cr.Cir.exec(1n+g, a, st), t => Cr.Cir.exec(1n+g, b, t), ha, t => ht => cf.fits.exec(1n+g, b, t, ht))

def cf.sel.b(s: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match s:
    case Cr.Cir.Stmt.seq{_, b}:
      b
    case _:
      Cr.Cir.Stmt.nop{}

def cf.fits.code(+f: Nat, +st: Cr.Cir.State, h: cf.NewCells(st)) -> cf.FitsOut(Cr.Cir.exec(f, Mc.Mach.code(), st)):
  cf.fits.seq(f, Mc.M.input(), cf.sel.b(Mc.Mach.code()), st, cf.fits.input(f, st, h))

def cf.out_halt(o: Cr.Cir.Out, h: cf.FitsOut(o)) -> {Me.Fits.halt(o) == True{} : Bool}:
  match o:
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{_, _, +nx, _, _, +pg, _, _, _, +on}}:
      K.bool.or_r(Bool.not(U32.is_eq(s, 0)), Wa.Wasm.fits(pg, Cr.Cir.at(nx), on), cf.fits.wasm(nx, pg, on, h))
    case Cr.Cir.Out.next{_}:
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

def lv.vcells.mask_eq(+m: Cr.Cir.Cells, +c: U32, +u: Bk.Term,
  hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  etg: {Hp.Tg(m, c) == Hp.V.tag(u) : U32}) -> {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.V.tag(u)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.V.tag(u)) : U32}
  Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Hp.V.tag(u), etg)

def lv.kid.ok(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +u: Bk.Term, +a: Bk.Term,
  +e: {Hp.V.tm(1n+f, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>},
  hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), Hp.V.bit(k))) == False{} : Bool},
  ek: {Hp.V.kid(u, k) == Some{a} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{a} : Maybe<&2, Bk.Term>}:
  +etg = Hp.view.tag(1n+f, x, m, c, d, u, e)
  +hk2 = {(%Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(u), etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hk) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool}}
  Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))),
    Hp.V.kid(u, k), Some{a}, Hp.view.kid(f, x, m, c, d, k, u, e, hk2), ek)

def lv.vcells.len1(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +a: Bk.Term,
  e2: {List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c))) == Pg.Term.size(a) : Nat}) ->
  {1n+List.length(&2, U32, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), [])) == 1n+Pg.Term.size(a) : Nat}:
  %Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), []), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    lv.app_nil(U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)))) : {1n+List.length(&2, U32, _) == 1n+Pg.Term.size(a) : Nat}
  Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c))), Pg.Term.size(a), e2)

def lv.vcells.len2(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +k1: Nat, +k2: Nat, +a: Bk.Term, +b: Bk.Term,
  e1: {List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(k1, m, c))) == Pg.Term.size(a) : Nat},
  e2: {List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(k2, m, c))) == Pg.Term.size(b) : Nat}) ->
  {1n+List.length(&2, U32, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(k1, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(k2, m, c)), []))) ==
    1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)) : Nat}:
  +xs1 = Hp.V.cells(f, m, Hp.Fd(k1, m, c))
  +xs2 = Hp.V.cells(f, m, Hp.Fd(k2, m, c))
  %Equal.sym(List<&2, U32>, List.append(&2, U32, xs2, []), xs2, lv.app_nil(U32, xs2)) :
    {1n+List.length(&2, U32, List.append(&2, U32, xs1, _)) == 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, xs1, xs2)), Nat.add(List.length(&2, U32, xs1), List.length(&2, U32, xs2)),
    lv.len_app(U32, xs1, xs2)) : {1n+_ == 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, xs1), Pg.Term.size(a), e1) : {1n+Nat.add(_, List.length(&2, U32, xs2)) == 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, xs2), Pg.Term.size(b), e2) : {1n+Nat.add(Pg.Term.size(a), _) == 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)) : Nat}
  {==}

def lv.vcells.len3(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +a: Bk.Term, +b: Bk.Term, +t3: Bk.Term,
  e1: {List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c))) == Pg.Term.size(a) : Nat},
  e2: {List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c))) == Pg.Term.size(b) : Nat},
  e3: {List.length(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c))) == Pg.Term.size(t3) : Nat}) ->
  {1n+List.length(&2, U32, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
    List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))) == 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(t3))) : Nat}:
  +xs1 = Hp.V.cells(f, m, Hp.Fd(2n, m, c))
  +xs2 = Hp.V.cells(f, m, Hp.Fd(3n, m, c))
  +xs3 = Hp.V.cells(f, m, Hp.Fd(4n, m, c))
  %Equal.sym(List<&2, U32>, List.append(&2, U32, xs3, []), xs3, lv.app_nil(U32, xs3)) :
    {1n+List.length(&2, U32, List.append(&2, U32, xs1, List.append(&2, U32, xs2, _))) == 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(t3))) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, xs1, List.append(&2, U32, xs2, xs3))),
    Nat.add(List.length(&2, U32, xs1), List.length(&2, U32, List.append(&2, U32, xs2, xs3))),
    lv.len_app(U32, xs1, List.append(&2, U32, xs2, xs3))) : {1n+_ == 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(t3))) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, xs2, xs3)), Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3)),
    lv.len_app(U32, xs2, xs3)) : {1n+Nat.add(List.length(&2, U32, xs1), _) == 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(t3))) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, xs1), Pg.Term.size(a), e1) : {1n+Nat.add(_, Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3))) == 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(t3))) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, xs2), Pg.Term.size(b), e2) : {1n+Nat.add(Pg.Term.size(a), Nat.add(_, List.length(&2, U32, xs3))) == 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(t3))) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, xs3), Pg.Term.size(t3), e3) : {1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), _)) == 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(t3))) : Nat}
  {==}

def lv.vcells.nb(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +u: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, u) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +c1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +c2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(u))
  +c3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), u, False{})
  +c4 = Hp.V.q.ok(Hp.Qn(m, c), u)
  +c5 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, u)
  +c6 = Hp.V.fv.ok(m, c)
  +c7 = Hp.V.st.ok(m, c)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(c1, c2, h2))

def lv.vcells.rw(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +u: Bk.Term,
  +e: {Hp.V.tm(1n+f, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>},
  h: {1n+List.length(&2, U32, Hp.V.app(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    Hp.V.app(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
      Hp.V.app(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))) == Pg.Term.size(u) : Nat}) ->
  {List.length(&2, U32, Hp.V.cells(1n+f, m, c)) == Pg.Term.size(u) : Nat}:
  +etg = Hp.view.tag(1n+f, x, m, c, d, u, e)
  +hnb = lv.vcells.nb(x, m, c, d, u, Hp.view.chk(1n+f, x, m, c, d, u, e))
  +emk = lv.vcells.mask_eq(m, c, u, hnb, etg)
  %Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.V.tag(u)), emk) :
    {1n+List.length(&2, U32, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))) == Pg.Term.size(u) : Nat}
  h

def lv.vcells.len(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, u: Bk.Term,
  +e: {Hp.V.tm(g, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {List.length(&2, U32, Hp.V.cells(g, m, c)) == Pg.Term.size(u) : Nat}:
  match g u:
    case 0n _:
      Empty.absurd({0n == Pg.Term.size(u) : Nat}, lv.mb_tm_ne(u, e))
    case 1n+(+f) Bk.Term.Var{+k}:
      lv.vcells.rw(f, x, m, c, d, Bk.Term.Var{k}, e, {==})
    case 1n+(+f) Bk.Term.Ref{+k}:
      lv.vcells.rw(f, x, m, c, d, Bk.Term.Ref{k}, e, {==})
    case 1n+(+f) Bk.Term.Ann{+a, +b}:
      +u0 = {Bk.Term.Ann{a, b} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len2(f, m, c, 2n, 3n, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Let{+q, +a, +b}:
      +u0 = {Bk.Term.Let{q, a, b} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len2(f, m, c, 2n, 3n, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Typ{+a}:
      +u0 = {Bk.Term.Typ{a} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len1(f, m, c, a,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Min{+a, +b}:
      +u0 = {Bk.Term.Min{a, b} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len2(f, m, c, 2n, 3n, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.All{+q, +a, +b}:
      +u0 = {Bk.Term.All{q, a, b} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len2(f, m, c, 2n, 3n, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Lam{+q, +a}:
      +u0 = {Bk.Term.Lam{q, a} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len1(f, m, c, a,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.App{+q, +a, +b}:
      +u0 = {Bk.Term.App{q, a, b} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len2(f, m, c, 2n, 3n, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Sig{+q, +a, +b}:
      +u0 = {Bk.Term.Sig{q, a, b} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len2(f, m, c, 2n, 3n, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Tup{+q, +a, +b}:
      +u0 = {Bk.Term.Tup{q, a, b} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len2(f, m, c, 2n, 3n, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Prj{+a}:
      +u0 = {Bk.Term.Prj{a} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len1(f, m, c, a,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Enu{+ks}:
      lv.vcells.rw(f, x, m, c, d, Bk.Term.Enu{ks}, e, {==})
    case 1n+(+f) Bk.Term.Lab{+k}:
      lv.vcells.rw(f, x, m, c, d, Bk.Term.Lab{k}, e, {==})
    case 1n+(+f) Bk.Term.Mat{+k, +a, +b}:
      +u0 = {Bk.Term.Mat{k, a, b} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len2(f, m, c, 3n, 4n, a, b,
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), a, lv.kid.ok(f, x, m, c, d, 3n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), b, lv.kid.ok(f, x, m, c, d, 4n, u0, b, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Efq{}:
      lv.vcells.rw(f, x, m, c, d, Bk.Term.Efq{}, e, {==})
    case 1n+(+f) Bk.Term.Eql{+a, +b, +t3}:
      +u0 = {Bk.Term.Eql{a, b, t3} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len3(f, m, c, a, b, t3,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), t3, lv.kid.ok(f, x, m, c, d, 4n, u0, t3, e, {==}, {==}))))
    case 1n+(+f) Bk.Term.Rfl{}:
      lv.vcells.rw(f, x, m, c, d, Bk.Term.Rfl{}, e, {==})
    case 1n+(+f) Bk.Term.Rwt{+a, +b, +t3}:
      +u0 = {Bk.Term.Rwt{a, b, t3} : Bk.Term}
      lv.vcells.rw(f, x, m, c, d, u0, e, lv.vcells.len3(f, m, c, a, b, t3,
        lv.vcells.len(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, lv.kid.ok(f, x, m, c, d, 2n, u0, a, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b, lv.kid.ok(f, x, m, c, d, 3n, u0, b, e, {==}, {==})),
        lv.vcells.len(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), t3, lv.kid.ok(f, x, m, c, d, 4n, u0, t3, e, {==}, {==}))))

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
  {U32.and(Bool.pick(U32, bd, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))),
    Hs.Tbl.mask(Hp.Tg(m, c))), bit) == 0 : U32}:
  match bd:
    case False{}:
      %Equal.sym(U32, Hp.Tg(m, c), tag, etg) : {U32.and(Hs.Tbl.mask(_), bit) == 0 : U32}
      hz
    case True{}:
      %Equal.sym(U32, Hp.Tg(m, c), tag, etg) :
        {U32.and(U32.and(Hs.Tbl.mask(_), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))), bit) == 0 : U32}
      lv.u32_and_zero(Hs.Tbl.mask(tag), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n)), bit, hz)

def lv.mask_bit_zero(+m: Cr.Cir.Cells, +c: U32, +tag: U32, +bit: U32,
  etg: {Hp.Tg(m, c) == tag : U32}, hz: {U32.and(Hs.Tbl.mask(tag), bit) == 0 : U32}) ->
  {U32.and(Hp.V.mask(m, c), bit) == 0 : U32}:
  lv.mask_bit_zero.if(Hp.Fl(m, c, Mc.F.build()), m, c, tag, bit, etg, hz)

def lv.ptrs_len_if(z1: Bool, z2: Bool, +st: Cr.Cir.State, +c: U32, +s2: Nat, +s3: Nat,
  +h2: N.Le(List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))), s2),
  +h3: N.Le(List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), s3)) ->
  N.Le(List.length(&2, U32, Hp.V.cells.ptrs(
    Bool.pick(List<&2, U32>, z1, Bool.pick(List<&2, U32>, z2, [], Con{Hp.Fd(3n, Lg.St.cells(st), c), []}),
      Con{Hp.Fd(2n, Lg.St.cells(st), c), Bool.pick(List<&2, U32>, z2, [], Con{Hp.Fd(3n, Lg.St.cells(st), c), []})}), st)),
    Nat.add(s2, s3)):
  match z1 z2:
    case True{} True{}:
      N.le_zero(Nat.add(s2, s3))
    case True{} False{}:
      +xs3 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))
      %Equal.sym(List<&2, U32>, List.append(&2, U32, xs3, []), xs3, lv.app_nil(U32, xs3)) :
        N.Le(List.length(&2, U32, _), Nat.add(s2, s3))
      N.le_trans(List.length(&2, U32, xs3), s3, Nat.add(s2, s3), h3, N.le_add_l(s2, s3))
    case False{} True{}:
      +xs2 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))
      %Equal.sym(List<&2, U32>, List.append(&2, U32, xs2, []), xs2, lv.app_nil(U32, xs2)) :
        N.Le(List.length(&2, U32, _), Nat.add(s2, s3))
      N.le_trans(List.length(&2, U32, xs2), s2, Nat.add(s2, s3), h2, N.le_add_r(s2, s3))
    case False{} False{}:
      +xs2 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))
      +xs3 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))
      %Equal.sym(List<&2, U32>, List.append(&2, U32, xs3, []), xs3, lv.app_nil(U32, xs3)) :
        N.Le(List.length(&2, U32, List.append(&2, U32, xs2, _)), Nat.add(s2, s3))
      %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, xs2, xs3)), Nat.add(List.length(&2, U32, xs2), List.length(&2, U32, xs3)),
        lv.len_app(U32, xs2, xs3)) : N.Le(_, Nat.add(s2, s3))
      N.add_mono(List.length(&2, U32, xs2), s2, List.length(&2, U32, xs3), s3, h2, h3)

def lv.ptrs_len_le(+st: Cr.Cir.State, +c: U32, +s2: Nat, +s3: Nat,
  +h2: N.Le(List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))), s2),
  +h3: N.Le(List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), s3),
  h4: {U32.and(Hp.V.mask(Lg.St.cells(st), c), 4) == 0 : U32}) ->
  N.Le(List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st)), Nat.add(s2, s3)):
  +m = Lg.St.cells(st)
  +mk = Hp.V.mask(m, c)
  %Equal.sym(U32, U32.and(mk, 4), 0, h4) :
    N.Le(List.length(&2, U32, Hp.V.cells.ptrs(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c),
      Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(_, Hp.Fd(4n, m, c), []))), st)), Nat.add(s2, s3))
  lv.ptrs_len_if(U32.is_zero(U32.and(mk, 1)), U32.is_zero(U32.and(mk, 2)), st, c, s2, s3, h2, h3)

def lv.ptrs_len1_if(z1: Bool, +st: Cr.Cir.State, +c: U32, +s2: Nat,
  +h2: N.Le(List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))), s2)) ->
  N.Le(List.length(&2, U32, Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, z1, [], Con{Hp.Fd(2n, Lg.St.cells(st), c), []}), st)), s2):
  match z1:
    case True{}:
      N.le_zero(s2)
    case False{}:
      +xs2 = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))
      %Equal.sym(List<&2, U32>, List.append(&2, U32, xs2, []), xs2, lv.app_nil(U32, xs2)) :
        N.Le(List.length(&2, U32, _), s2)
      h2

def lv.held_len(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  h: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}) ->
  {List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c)) == Pg.Term.size(t) : Nat}:
  +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), h)
  lv.vcells.len(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d, t, lv.vis_some(Hp.V.at(x, st, c, d), t, hvis))

def lv.frame1(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +tag: U32, +d: Nat, +a: Bk.Term,
  +etg: {Hp.Tg(Lg.St.cells(st), c) == tag : U32},
  hz2: {U32.and(Hs.Tbl.mask(tag), 2) == 0 : U32},
  hz4: {U32.and(Hs.Tbl.mask(tag), 4) == 0 : U32},
  ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), d, a) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st)), Pg.Term.size(a)):
  +m = Lg.St.cells(st)
  +mk = Hp.V.mask(m, c)
  +e2 = lv.mask_bit_zero(m, c, tag, 2, etg, hz2)
  +e4 = lv.mask_bit_zero(m, c, tag, 4, etg, hz4)
  +ea = lv.held_len(x, st, Hp.Fd(2n, m, c), d, a, ha)
  +h2 = N.le_rw_l(Pg.Term.size(a), List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c))), Pg.Term.size(a),
    Equal.sym(Nat, List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c))), Pg.Term.size(a), ea),
    N.le_refl(Pg.Term.size(a)))
  %Equal.sym(U32, U32.and(mk, 4), 0, e4) :
    N.Le(List.length(&2, U32, Hp.V.cells.ptrs(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c),
      Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(_, Hp.Fd(4n, m, c), []))), st)), Pg.Term.size(a))
  %Equal.sym(U32, U32.and(mk, 2), 0, e2) :
    N.Le(List.length(&2, U32, Hp.V.cells.ptrs(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c),
      Hp.V.opt(_, Hp.Fd(3n, m, c), [])), st)), Pg.Term.size(a))
  lv.ptrs_len1_if(U32.is_zero(U32.and(mk, 1)), st, c, Pg.Term.size(a), h2)

def lv.frame.kind(kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  etg: {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(kind) : U32},
  ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), Hp.V.FK.depth(kind), a) == True{} : Bool},
  hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool}) ->
  N.Le(Nat.add(Pg.Term.size(t), 1n+List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))),
    Pg.Term.size(A.AF.plug(A.AF{kind, q, k, a, b}, t))):
  match kind:
    case A.FK.arg{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +hp = lv.frame1(x, st, c, 32, 0n, a, etg, {==}, {==}, ha)
      N.le_rw_l(1n+Nat.add(T, P), Nat.add(T, 1n+P), 1n+Nat.add(T, A0), Equal.sym(Nat, Nat.add(T, 1n+P), 1n+Nat.add(T, P), N.add_succ_r(T, P)),
        N.add_mono(T, T, P, A0, N.le_refl(T), hp))
    case A.FK.val{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +hp = lv.frame1(x, st, c, 33, 0n, a, etg, {==}, {==}, ha)
      N.le_rw_l(1n+Nat.add(T, P), Nat.add(T, 1n+P), 1n+Nat.add(T, A0), Equal.sym(Nat, Nat.add(T, 1n+P), 1n+Nat.add(T, P), N.add_succ_r(T, P)),
        N.add_mono(T, T, P, A0, N.le_refl(T), hp))
    case A.FK.fun{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +hp = lv.frame1(x, st, c, 34, 0n, a, etg, {==}, {==}, ha)
      N.le_rw_l(1n+Nat.add(T, P), Nat.add(T, 1n+P), 1n+Nat.add(A0, T), Equal.sym(Nat, Nat.add(T, 1n+P), 1n+Nat.add(T, P), N.add_succ_r(T, P)),
        N.le_rw_r(Nat.add(T, P), Nat.add(T, A0), Nat.add(A0, T), Z.add.comm(T, A0), N.add_mono(T, T, P, A0, N.le_refl(T), hp)))
    case A.FK.let{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +hp = lv.frame1(x, st, c, 35, 1n, a, etg, {==}, {==}, ha)
      N.le_rw_l(1n+Nat.add(T, P), Nat.add(T, 1n+P), 1n+Nat.add(T, A0), Equal.sym(Nat, Nat.add(T, 1n+P), 1n+Nat.add(T, P), N.add_succ_r(T, P)),
        N.add_mono(T, T, P, A0, N.le_refl(T), hp))
    case A.FK.tupb{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +hp = lv.frame1(x, st, c, 36, 0n, a, etg, {==}, {==}, ha)
      N.le_rw_l(1n+Nat.add(T, P), Nat.add(T, 1n+P), 1n+Nat.add(T, A0), Equal.sym(Nat, Nat.add(T, 1n+P), 1n+Nat.add(T, P), N.add_succ_r(T, P)),
        N.add_mono(T, T, P, A0, N.le_refl(T), hp))
    case A.FK.tupa{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +hp = lv.frame1(x, st, c, 37, 0n, a, etg, {==}, {==}, ha)
      N.le_rw_l(1n+Nat.add(T, P), Nat.add(T, 1n+P), 1n+Nat.add(A0, T), Equal.sym(Nat, Nat.add(T, 1n+P), 1n+Nat.add(T, P), N.add_succ_r(T, P)),
        N.le_rw_r(Nat.add(T, P), Nat.add(T, A0), Nat.add(A0, T), Z.add.comm(T, A0), N.add_mono(T, T, P, A0, N.le_refl(T), hp)))
    case A.FK.rwt{}:
      +m = Lg.St.cells(st)
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +B0 = Pg.Term.size(b)
      +e4 = lv.mask_bit_zero(m, c, 38, 4, etg, {==})
      +ea = lv.held_len(x, st, Hp.Fd(2n, m, c), 2n, a, ha)
      +eb = lv.held_len(x, st, Hp.Fd(3n, m, c), 0n, b, hb)
      +hp = lv.ptrs_len_le(st, c, A0, B0,
        N.le_rw_l(A0, List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c))), A0,
          Equal.sym(Nat, List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c))), A0, ea), N.le_refl(A0)),
        N.le_rw_l(B0, List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c))), B0,
          Equal.sym(Nat, List.length(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c))), B0, eb), N.le_refl(B0)),
        e4)
      N.le_rw_l(1n+Nat.add(T, P), Nat.add(T, 1n+P), 1n+Nat.add(T, Nat.add(A0, B0)),
        Equal.sym(Nat, Nat.add(T, 1n+P), 1n+Nat.add(T, P), N.add_succ_r(T, P)),
        N.add_mono(T, T, P, Nat.add(A0, B0), N.le_refl(T), hp))
    case A.FK.minb{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +hp = lv.frame1(x, st, c, 39, 0n, a, etg, {==}, {==}, ha)
      N.le_rw_l(1n+Nat.add(T, P), Nat.add(T, 1n+P), 1n+Nat.add(T, A0), Equal.sym(Nat, Nat.add(T, 1n+P), 1n+Nat.add(T, P), N.add_succ_r(T, P)),
        N.add_mono(T, T, P, A0, N.le_refl(T), hp))
    case A.FK.mina{}:
      +P = List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))
      +T = Pg.Term.size(t)
      +A0 = Pg.Term.size(a)
      +hp = lv.frame1(x, st, c, 40, 0n, a, etg, {==}, {==}, ha)
      N.le_rw_l(1n+Nat.add(T, P), Nat.add(T, 1n+P), 1n+Nat.add(A0, T), Equal.sym(Nat, Nat.add(T, 1n+P), 1n+Nat.add(T, P), N.add_succ_r(T, P)),
        N.le_rw_r(Nat.add(T, P), Nat.add(T, A0), Nat.add(A0, T), Z.add.comm(T, A0), N.add_mono(T, T, P, A0, N.le_refl(T), hp)))

def lv.frame.le(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, fr: A.AF, +t: Bk.Term,
  +hf: {Hp.V.frame(x, st, c, fr) == True{} : Bool}) ->
  N.Le(Nat.add(Pg.Term.size(t), 1n+List.length(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st))), Pg.Term.size(A.AF.plug(fr, t))):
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
      lv.frame.kind(kind, q, k, a, b, x, st, c, t, etg, ha, hb)

def lv.frs.le(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +hfrs: {Hp.Frs.go(fs, x, st, c) == True{} : Bool}) ->
  N.Le(Nat.add(Pg.Term.size(t), List.length(&2, U32, Hp.Frs.cells(fs, st, c))), Pg.Term.size(A.AF.plugs(fs, t))):
  match fs:
    case Nil{}:
      N.le_rw_l(Pg.Term.size(t), Nat.add(Pg.Term.size(t), 0n), Pg.Term.size(t), Equal.sym(Nat, Nat.add(Pg.Term.size(t), 0n), Pg.Term.size(t), N.add_zero(Pg.Term.size(t))),
        N.le_refl(Pg.Term.size(t)))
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
      +T = Pg.Term.size(t)
      +P = List.length(&2, U32, ps)
      +R0 = List.length(&2, U32, rs)
      +e1 = Equal.trans(Nat, Nat.add(T, 1n+List.length(&2, U32, List.append(&2, U32, ps, rs))),
        Nat.add(T, 1n+Nat.add(P, R0)), Nat.add(Nat.add(T, 1n+P), R0),
        Equal.cong(Nat, Nat, z => Nat.add(T, 1n+z), List.length(&2, U32, List.append(&2, U32, ps, rs)), Nat.add(P, R0), lv.len_app(U32, ps, rs)),
        Equal.sym(Nat, Nat.add(Nat.add(T, 1n+P), R0), Nat.add(T, 1n+Nat.add(P, R0)), N.add_assoc(T, 1n+P, R0)))
      +hstep = N.add_mono(Nat.add(T, 1n+P), Pg.Term.size(A.AF.plug(fr, t)), R0, R0, lv.frame.le(x, st, c, fr, t, hf), N.le_refl(R0))
      N.le_rw_l(Nat.add(Nat.add(T, 1n+P), R0), Nat.add(T, 1n+List.length(&2, U32, List.append(&2, U32, ps, rs))), Pg.Term.size(A.AF.plugs(rest, A.AF.plug(fr, t))),
        Equal.sym(Nat, Nat.add(T, 1n+List.length(&2, U32, List.append(&2, U32, ps, rs))), Nat.add(Nat.add(T, 1n+P), R0), e1),
        N.le_trans(Nat.add(Nat.add(T, 1n+P), R0), Nat.add(Pg.Term.size(A.AF.plug(fr, t)), R0), Pg.Term.size(A.AF.plugs(rest, A.AF.plug(fr, t))),
          hstep, lv.frs.le(rest, x, st, Hp.Fd(1n, m, c), A.AF.plug(fr, t), hrest)))

def lv.live.of(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +hh: {Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), Pg.Term.size(A.AF.plugs(fs, t)))):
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
  +efoc = lv.held_len(x, st, cf, 0n, t, hheld_f)
  +fc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, cf)
  +frc = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
  +ehs = Equal.trans(Nat, List.length(&2, U32, hs),
    List.length(&2, U32, List.append(&2, U32, fc, frc)),
    Nat.add(Pg.Term.size(t), List.length(&2, U32, frc)),
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), hs, List.append(&2, U32, fc, frc),
      Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, fc, []), List.append(&2, U32, frc, [])),
        List.append(&2, U32, fc, List.append(&2, U32, frc, [])), List.append(&2, U32, fc, frc),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.append(&2, U32, frc, [])),
          List.append(&2, U32, fc, []), fc, lv.app_nil(U32, fc)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, fc, z),
          List.append(&2, U32, frc, []), frc, lv.app_nil(U32, frc)))),
    Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, fc, frc)),
      Nat.add(List.length(&2, U32, fc), List.length(&2, U32, frc)),
      Nat.add(Pg.Term.size(t), List.length(&2, U32, frc)),
      lv.len_app(U32, fc, frc),
      Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, frc)), List.length(&2, U32, fc), Pg.Term.size(t), efoc)))
  +hhs = N.le_rw_l(Nat.add(Pg.Term.size(t), List.length(&2, U32, frc)), List.length(&2, U32, hs), Pg.Term.size(A.AF.plugs(fs, t)),
    Equal.sym(Nat, List.length(&2, U32, hs), Nat.add(Pg.Term.size(t), List.length(&2, U32, frc)), ehs),
    lv.frs.le(fs, x, st, Lg.St.reg(st, Mc.R.sp()), t, hfrs))
  N.le_trans(List.length(&2, U32, L), Nat.add(Hp.V.stat(L, m), List.length(&2, U32, hs)),
    Nat.add(Me.Stat(st), Pg.Term.size(A.AF.plugs(fs, t))), hpig,
    N.add_mono(Hp.V.stat(L, m), Me.Stat(st), List.length(&2, U32, hs), Pg.Term.size(A.AF.plugs(fs, t)), lv.stat.le(st), hhs))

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

def mb.mul20_t20(q: Nat) -> {Nat.mul(q, 20n) == PH.H.t20(q) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 20n+z, Nat.mul(p, 20n), PH.H.t20(p), mb.mul20_t20(p))

def mb.Room(+ds: List<&2, Bk.Def>, +X: Nat, +C: Nat, +S0: Nat) -> Nat:
  Nat.add(Nat.mul(20n, Nat.add(X, Me.Peak(ds, C, S0))), S0)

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

def mb.input20.le(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  N.Le(Nat.mul(20n, List.length(&2, Word(8n), i)), Pg.Program.largest(p, i, n)):
  +I0 = List.length(&2, Word(8n), i)
  N.le_trans(Nat.mul(20n, I0), 5n+Nat.mul(72n, I0), Pg.Program.largest(p, i, n),
    N.le_trans(Nat.mul(20n, I0), Nat.mul(72n, I0), 5n+Nat.mul(72n, I0), N.mul_mono_l(20n, 72n, I0, Unit{}), N.le_add_l(5n, Nat.mul(72n, I0))),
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

def mb.k.le(+ds: List<&2, Bk.Def>, +k: U32,
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}) ->
  N.Le(U32.to_nat(k), Nat.add(290n, PG.Bl(ds, 0n))):
  +cells = Mc.Img.cells(ds)
  %Equal.sym(U32, k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), ek) : N.Le(U32.to_nat(_), Nat.add(290n, PG.Bl(ds, 0n)))
  N.le_rw_r(U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), List.length(&2, Cr.Cir.Cell, cells), Nat.add(290n, PG.Bl(ds, 0n)),
    PG.cells_len(ds), PG.enc_len_le(cells))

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
      Empty.absurd(N.Le(U32.to_nat(len), Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest))), Q.none.some(len, e))
    case False{}:
      +l = List.length(&2, Word(8n), rest)
      %Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n+l), 1n+Nat.add(U32.to_nat(n), l), N.add_succ_r(U32.to_nat(n), l)) : N.Le(U32.to_nat(len), _)
      N.le_trans(U32.to_nat(len), Nat.add(U32.to_nat(U32.inc(n)), l), 1n+Nat.add(U32.to_nat(n), l), ih(e),
        N.add_mono(U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), l, l, N.U32.inc_le(n), N.le_refl(l)))

def mb.len.go(xs: List<&2, Word(8n)>, +n: U32, +len: U32, e: {Wa.Wasm.length32.go(xs, n) == Some{len} : Maybe<&2, U32>}) ->
  N.Le(U32.to_nat(len), Nat.add(U32.to_nat(n), List.length(&2, Word(8n), xs))):
  match xs:
    case Nil{}:
      +enl = Q.some.inj(n, len, e)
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
  +Dc = N.D(n, PH.H.bn(PH.H.cout(n, a, b, False{})))
  N.le_rw_r(X, Nat.add(X, Dc), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), PH.H.adc(n, a, b, False{}), N.le_add_r(X, Dc))

def mb.add.le(+a: U32, +b: U32) -> N.Le(U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b))):
  match a b:
    case U32{+x} U32{+y}:
      mb.wadd.le(32n, x, y)

def mb.shl.le(+n: Nat, +w: Word(n)) -> N.Le(Word.to_nat(n, Word.shl(n, w)), Nat.double(Word.to_nat(n, w))):
  +X = Word.to_nat(n, Word.shl(n, w))
  +Dc = N.D(n, PH.H.bn(PH.H.sout(n, w)))
  N.le_rw_r(X, Nat.add(X, Dc), Nat.double(Word.to_nat(n, w)), PH.H.shl(n, w), N.le_add_r(X, Dc))

def mb.shlj.le(j: Nat, +n: Nat, +w: Word(n)) -> N.Le(Word.to_nat(n, PH.H.shlj(j, n, w)), N.D(j, Word.to_nat(n, w))):
  match j:
    case 0n:
      N.le_refl(Word.to_nat(n, w))
    case 1n+(+q):
      +s = PH.H.shlj(q, n, w)
      N.le_trans(Word.to_nat(n, Word.shl(n, s)), Nat.double(Word.to_nat(n, s)), Nat.double(N.D(q, Word.to_nat(n, w))), mb.shl.le(n, s),
        N.double_mono(Word.to_nat(n, s), N.D(q, Word.to_nat(n, w)), mb.shlj.le(q, n, w)))

def mb.at.le(+c: U32) -> N.Le(U32.to_nat(Cr.Cir.at(c)), PH.H.t20(U32.to_nat(c))):
  match c:
    case U32{+w}:
      +X = Word.to_nat(32n, w)
      +s4 = PH.H.shlj(4n, 32n, w)
      +s2 = PH.H.shlj(2n, 32n, w)
      N.le_rw_r(Word.to_nat(32n, Word.add(32n, s4, s2)), Nat.add(N.D(4n, X), N.D(2n, X)), PH.H.t20(X), PH.H.t20_shifts(X),
        N.le_trans(Word.to_nat(32n, Word.add(32n, s4, s2)), Nat.add(Word.to_nat(32n, s4), Word.to_nat(32n, s2)), Nat.add(N.D(4n, X), N.D(2n, X)),
          mb.wadd.le(32n, s4, s2),
          N.add_mono(Word.to_nat(32n, s4), N.D(4n, X), Word.to_nat(32n, s2), N.D(2n, X), mb.shlj.le(4n, 32n, w), mb.shlj.le(2n, 32n, w))))

def mb.t20_add(+a: Nat, +b: Nat) -> {PH.H.t20(Nat.add(a, b)) == Nat.add(PH.H.t20(a), PH.H.t20(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 20n+x, PH.H.t20(Nat.add(p, b)), Nat.add(PH.H.t20(p), PH.H.t20(b)), mb.t20_add(p, b))

def mb.sub1.le(+e: Nat, h: N.Le(1n, e)) -> N.Le(1n+Nat.sub(e, 1n), e):
  match e:
    case 0n:
      Empty.absurd(N.Le(1n+Nat.sub(0n, 1n), 0n), h)
    case 1n+(+q):
      %Equal.sym(Nat, Nat.sub(q, 0n), q, mb.sub0(q)) : N.Le(_, q)
      N.le_refl(q)

def mb.div20_lo.of(+xw: Word(32n),
  dmr: S.P2({Nat.add(Nat.mul(Word.to_nat(32n, DIV.dq(32n, U32.divmod.go(32n, xw, 20))), U32.to_nat(20)),
    U32.to_nat(DIV.dr(32n, U32.divmod.go(32n, xw, 20)))) == Word.to_nat(32n, xw) : Nat},
    N.Le(1n+U32.to_nat(DIV.dr(32n, U32.divmod.go(32n, xw, 20))), U32.to_nat(20)))) ->
  N.Le(PH.H.t20(U32.to_nat(U32.div(U32{xw}, 20))), Word.to_nat(32n, xw)):
  (+eq, +lt) = dmr
  +qw = DIV.dq(32n, U32.divmod.go(32n, xw, 20))
  +Q0 = Word.to_nat(32n, qw)
  +R0 = U32.to_nat(DIV.dr(32n, U32.divmod.go(32n, xw, 20)))
  +ed = Equal.trans(Nat, U32.to_nat(U32.div(U32{xw}, 20)), U32.to_nat(U32{qw}), Q0,
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.div.fin(U32.divmod.go(32n, xw, 20)), U32{qw}, DIV.div.dq(U32.divmod.go(32n, xw, 20))),
    N.u32_to_nat(qw))
  %Equal.sym(Nat, U32.to_nat(U32.div(U32{xw}, 20)), Q0, ed) : N.Le(PH.H.t20(_), Word.to_nat(32n, xw))
  N.le_rw_r(PH.H.t20(Q0), Nat.add(Nat.mul(Q0, 20n), R0), Word.to_nat(32n, xw), eq,
    N.le_rw_l(Nat.mul(Q0, 20n), PH.H.t20(Q0), Nat.add(Nat.mul(Q0, 20n), R0), mb.mul20_t20(Q0), N.le_add_r(Nat.mul(Q0, 20n), R0)))

def mb.div20_lo(+X: U32) -> N.Le(PH.H.t20(U32.to_nat(U32.div(X, 20))), U32.to_nat(X)):
  match X:
    case U32{+xw}:
      mb.div20_lo.of(xw,
        DIV.dm(32n, xw, 20, N.D(32n, 1n), Equal.cong(Nat, Nat, z => N.D(32n, z), PH.H.bn(True{}), 1n, {==}),
          N.D(31n, 1n), Equal.sym(Nat, N.D(32n, 1n), Nat.double(N.D(31n, 1n)), DIV.dsucc(31n, 1n)), Unit{}, Unit{}))

def mb.first.le.t(+k: U32, +first: U32, +L: Nat, ef: {first == U32.inc(k) : U32}) ->
  N.Le(U32.to_nat(first), 1n+Nat.add(U32.to_nat(k), L)):
  %Equal.sym(U32, first, U32.inc(k), ef) : N.Le(U32.to_nat(_), 1n+Nat.add(U32.to_nat(k), L))
  N.le_trans(U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), 1n+Nat.add(U32.to_nat(k), L), N.U32.inc_le(k), N.le_add_r(U32.to_nat(k), L))

def mb.first.le.f(+k: U32, +E: U32, +first: U32, +L: Nat,
  hE: N.Le(U32.to_nat(E), Nat.add(PH.H.t20(1n+U32.to_nat(k)), L)),
  eb: {U32.is_ge(Cr.Cir.at(U32.inc(k)), E) == False{} : Bool},
  ef: {first == U32.inc(U32.div(U32.sub(E, 1), 20)) : U32}) -> N.Le(U32.to_nat(first), 1n+Nat.add(U32.to_nat(k), L)):
  +K0 = U32.to_nat(k)
  +A0 = Cr.Cir.at(U32.inc(k))
  +En = U32.to_nat(E)
  +hlt = PH.H.rel_nge(U32.cmp(A0, E), U32.to_nat(A0), En, N.U32.rel(A0, E), eb)
  +hE1 = N.le_trans(U32.to_nat(1), 1n+U32.to_nat(A0), En, N.le_zero(U32.to_nat(A0)), hlt)
  +hE2 = N.le_trans(1n, 1n+U32.to_nat(A0), En, N.le_zero(U32.to_nat(A0)), hlt)
  +X = U32.sub(E, 1)
  +eX = DIV.sub.nat(E, 1, hE1)
  +D0 = U32.div(X, 20)
  +Q0 = U32.to_nat(D0)
  +lo = mb.div20_lo(X)
  +h1 = N.le_rw_r(PH.H.t20(Q0), U32.to_nat(X), Nat.sub(En, 1n), eX, lo)
  +h3 = N.le_trans(1n+PH.H.t20(Q0), 1n+Nat.sub(En, 1n), En, h1, mb.sub1.le(En, hE2))
  +M = Nat.add(1n+K0, L)
  +h5 = N.le_rw_r(Nat.add(PH.H.t20(1n+K0), L), Nat.add(PH.H.t20(1n+K0), PH.H.t20(L)), PH.H.t20(M),
    Equal.sym(Nat, PH.H.t20(M), Nat.add(PH.H.t20(1n+K0), PH.H.t20(L)), mb.t20_add(1n+K0, L)),
    N.add_mono(PH.H.t20(1n+K0), PH.H.t20(1n+K0), L, PH.H.t20(L), N.le_refl(PH.H.t20(1n+K0)), PH.H.le_t20(L)))
  +hQ = PH.H.t20_lt(Q0, M, N.le_trans(1n+PH.H.t20(Q0), En, PH.H.t20(M), h3, N.le_trans(En, Nat.add(PH.H.t20(1n+K0), L), PH.H.t20(M), hE, h5)))
  %Equal.sym(U32, first, U32.inc(D0), ef) : N.Le(U32.to_nat(_), 1n+Nat.add(K0, L))
  N.le_trans(U32.to_nat(U32.inc(D0)), 1n+Q0, 1n+Nat.add(K0, L), N.U32.inc_le(D0), hQ)

def mb.first.of(b: Bool, +k: U32, +E: U32, +first: U32, +L: Nat,
  hE: N.Le(U32.to_nat(E), Nat.add(PH.H.t20(1n+U32.to_nat(k)), L)),
  eb: {U32.is_ge(Cr.Cir.at(U32.inc(k)), E) == b : Bool},
  ef: {first == Bool.pick(U32, b, U32.inc(k), U32.inc(U32.div(U32.sub(E, 1), 20))) : U32}) ->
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
  +ha = N.le_trans(U32.to_nat(Cr.Cir.at(U32.inc(k))), PH.H.t20(U32.to_nat(U32.inc(k))), PH.H.t20(1n+K0), mb.at.le(U32.inc(k)),
    PH.H.t20_mono(U32.to_nat(U32.inc(k)), 1n+K0, N.U32.inc_le(k)))
  +hE = N.le_trans(U32.to_nat(E), Nat.add(U32.to_nat(Cr.Cir.input.at(k)), U32.to_nat(len)), Nat.add(PH.H.t20(1n+K0), L),
    mb.add.le(Cr.Cir.input.at(k), len),
    N.add_mono(U32.to_nat(Cr.Cir.at(U32.inc(k))), PH.H.t20(1n+K0), U32.to_nat(len), L, ha, mb.len.le(i, len, el)))
  mb.first.of(U32.is_ge(Cr.Cir.at(U32.inc(k)), E), k, E, first, L, hE, {==}, ef)

# Peak and Room

def mb.peak.ge(+ds: List<&2, Bk.Def>, +C: Nat, +S0: Nat, +a: Nat, h: N.Le(a, Nat.add(C, S0))) -> N.Le(a, Me.Peak(ds, C, S0)):
  +L3 = Nat.mul(3n, Me.Defs.big(ds))
  +S3 = Nat.mul(3n, S0)
  +hs = N.le_trans(S0, S3, Nat.add(16n, Nat.add(S3, L3)), N.le_add_r(S0, Nat.mul(2n, S0)),
    N.le_trans(S3, Nat.add(S3, L3), Nat.add(16n, Nat.add(S3, L3)), N.le_add_r(S3, L3), N.le_add_l(16n, Nat.add(S3, L3))))
  N.le_trans(a, Nat.add(C, S0), Me.Peak(ds, C, S0), h, N.add_mono(C, C, S0, Nat.add(16n, Nat.add(S3, L3)), N.le_refl(C), hs))

def mb.need.peak(+ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +s: A.AS, +C: Nat, +S0: Nat,
  hst: N.Le(Me.Stat(st), C),
  ht: N.Le(Pg.Term.size(A.AS.term(s)), S0),
  hu: N.Le(Me.StepSize(ds, A.AS.term(s)), S0)) ->
  N.Le(Me.Need(ds, st, s), Me.Peak(ds, C, S0)):
  +t = A.AS.term(s)
  +M = Nat.max(Pg.Term.size(t), Me.StepSize(ds, t))
  +L3 = Nat.mul(3n, Me.Defs.big(ds))
  N.add_mono(Me.Stat(st), C, Nat.add(16n, Nat.add(Nat.mul(3n, M), L3)),
    Nat.add(16n, Nat.add(Nat.mul(3n, S0), L3)), hst,
    N.add_mono(16n, 16n, Nat.add(Nat.mul(3n, M), L3), Nat.add(Nat.mul(3n, S0), L3), N.le_refl(16n),
      N.add_mono(Nat.mul(3n, M), Nat.mul(3n, S0), L3, L3, N.mul_mono_r(3n, M, S0, mb.max.le(Pg.Term.size(t), Me.StepSize(ds, t), S0, ht, hu)),
        N.le_refl(L3))))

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
  +h1 = N.add_mono(Nat.mul(20n, Nat.add(FI, nd)), Nat.mul(20n, Q0), T, S0,
    N.mul_mono_r(20n, Nat.add(FI, nd), Q0, N.add_mono(FI, X, nd, P, hf0, mb.need.peak(ds, st, s, C, S0, hst, ht, hu))), ht)
  +hfi_x = N.le_rw_l(FI, FIs, X, Equal.cong(U32, Nat, z => U32.to_nat(z), first, Lg.St.first(st), Equal.sym(U32, Lg.St.first(st), first, hfi)), hf0)
  +hn = N.le_trans(NX, Nat.add(FIs, Me.Mem.cells(st)), Q0, mb.sub_le(NX, FIs), N.add_mono(FIs, X, Me.Mem.cells(st), P, hfi_x, hm))
  +h2 = N.add_mono(Nat.mul(20n, NX), Nat.mul(20n, Q0), T, S0, N.mul_mono_r(20n, NX, Q0, hn), ht)
  mb.max.le(Nat.add(Nat.mul(20n, Nat.add(FI, nd)), T), Nat.add(Nat.mul(20n, NX), T), mb.Room(ds, X, C, S0), h1, h2)

# Room <= F

def mb.pow.le() -> N.Le(N.D(18n, 1n), 16777216n):
  Unit{}

def mb.peak.le(+ds: List<&2, Bk.Def>, +C: Nat, +S0: Nat, +W: Nat, h: N.Le(Me.Defs.big(ds), W)) ->
  N.Le(Me.Peak(ds, C, S0), Nat.add(C, Nat.add(16n, Nat.add(Nat.mul(3n, S0), Nat.mul(3n, W))))):
  +S3 = Nat.mul(3n, S0)
  +L3 = Nat.mul(3n, Me.Defs.big(ds))
  +W3 = Nat.mul(3n, W)
  N.add_mono(C, C, Nat.add(16n, Nat.add(S3, L3)), Nat.add(16n, Nat.add(S3, W3)), N.le_refl(C),
    N.add_mono(16n, 16n, Nat.add(S3, L3), Nat.add(S3, W3), N.le_refl(16n),
      N.add_mono(S3, S3, L3, W3, N.le_refl(S3), N.mul_mono_r(3n, Me.Defs.big(ds), W, h))))

def mb.room.top(+K0: Nat, +I0: Nat, +W: Nat, +ds: List<&2, Bk.Def>, +C: Nat, +S0: Nat,
  hK: N.Le(K0, Nat.add(290n, W)), hL: N.Le(Me.Defs.big(ds), W)) ->
  N.Le(Nat.add(1n+Nat.add(K0, I0), Me.Peak(ds, C, S0)), Nat.add(Nat.add(307n, C), Nat.add(Nat.mul(4n, W), Nat.add(I0, Nat.mul(3n, S0))))):
  +S3 = Nat.mul(3n, S0)
  +W3 = Nat.mul(3n, W)
  +W4 = Nat.mul(4n, W)
  +WI = Nat.add(W, I0)
  +IS3 = Nat.add(I0, S3)
  +R0 = Nat.add(S3, W3)
  +X1 = {1n+Nat.add(Nat.add(290n, W), I0) : Nat}
  +P1 = Nat.add(C, Nat.add(16n, R0))
  +hX = N.add_mono(K0, Nat.add(290n, W), I0, I0, hK, N.le_refl(I0))
  +h1 = N.add_mono(1n+Nat.add(K0, I0), X1, Me.Peak(ds, C, S0), P1, hX, mb.peak.le(ds, C, S0, W, hL))
  +eIR = Equal.sym(Nat, Nat.add(IS3, W3), Nat.add(I0, R0), N.add_assoc(I0, S3, W3))
  +e4 = Equal.trans(Nat, Nat.add(WI, R0), Nat.add(W, Nat.add(I0, R0)), Nat.add(W4, IS3), N.add_assoc(W, I0, R0),
    Equal.trans(Nat, Nat.add(W, Nat.add(I0, R0)), Nat.add(W, Nat.add(IS3, W3)), Nat.add(W4, IS3),
      Equal.cong(Nat, Nat, x => Nat.add(W, x), Nat.add(I0, R0), Nat.add(IS3, W3), eIR),
      Equal.trans(Nat, Nat.add(W, Nat.add(IS3, W3)), Nat.add(IS3, W4), Nat.add(W4, IS3), N.add_swap(W, IS3, W3), Z.add.comm(IS3, W4))))
  +eq = Equal.trans(Nat, Nat.add(WI, P1), Nat.add(C, Nat.add(WI, Nat.add(16n, R0))), Nat.add(16n, Nat.add(C, Nat.add(W4, IS3))),
    N.add_swap(WI, C, Nat.add(16n, R0)),
    Equal.trans(Nat, Nat.add(C, Nat.add(WI, Nat.add(16n, R0))), Nat.add(C, Nat.add(16n, Nat.add(WI, R0))), Nat.add(16n, Nat.add(C, Nat.add(W4, IS3))),
      Equal.cong(Nat, Nat, x => Nat.add(C, x), Nat.add(WI, Nat.add(16n, R0)), Nat.add(16n, Nat.add(WI, R0)), N.add_swap(WI, 16n, R0)),
      Equal.trans(Nat, Nat.add(C, Nat.add(16n, Nat.add(WI, R0))), Nat.add(16n, Nat.add(C, Nat.add(WI, R0))), Nat.add(16n, Nat.add(C, Nat.add(W4, IS3))),
        N.add_swap(C, 16n, Nat.add(WI, R0)),
        Equal.cong(Nat, Nat, x => Nat.add(16n, Nat.add(C, x)), Nat.add(WI, R0), Nat.add(W4, IS3), e4))))
  +eT = {Equal.cong(Nat, Nat, x => 291n+x, Nat.add(WI, P1), Nat.add(16n, Nat.add(C, Nat.add(W4, IS3))), eq) :
    {Nat.add(X1, P1) == Nat.add(Nat.add(307n, C), Nat.add(W4, IS3)) : Nat}}
  N.le_rw_r(Nat.add(1n+Nat.add(K0, I0), Me.Peak(ds, C, S0)), Nat.add(X1, P1), Nat.add(Nat.add(307n, C), Nat.add(W4, IS3)), eT, h1)

def mb.top.need(+C: Nat, +W: Nat, +I0: Nat, +S0: Nat, +z: Nat, +G: Nat,
  hC: N.Le(C, N.D(11n, 3n)), hW: N.Le(Nat.mul(3n, W), z), hI: N.Le(Nat.mul(20n, I0), S0), hG: N.Le(N.D(18n, 1n), G)) ->
  N.Le(Nat.add(Nat.mul(20n, Nat.add(Nat.add(307n, C), Nat.add(Nat.mul(4n, W), Nat.add(I0, Nat.mul(3n, S0))))), S0),
    Nat.add(Nat.mul(64n, Nat.add(z, S0)), G)):
  +A0 = Nat.add(307n, C)
  +W4 = Nat.mul(4n, W)
  +S3 = Nat.mul(3n, S0)
  +IS3 = Nat.add(I0, S3)
  +Aa = Nat.mul(20n, A0)
  +Bw = Nat.mul(20n, W4)
  +Di = Nat.mul(20n, I0)
  +Cs = Nat.mul(20n, S3)
  +Z64 = Nat.mul(64n, z)
  +S64 = Nat.mul(64n, S0)
  +hc0 = N.add_mono(307n, N.D(11n, 1n), C, N.D(11n, 3n), Unit{}, hC)
  +e13 = Equal.trans(Nat, Nat.add(N.D(11n, 1n), N.D(11n, 3n)), N.D(11n, Nat.add(1n, 3n)), N.D(13n, 1n), mb.D_plus(11n, 1n, 3n),
    Equal.trans(Nat, N.D(11n, Nat.add(1n, 3n)), N.D(11n, N.D(2n, 1n)), N.D(13n, 1n),
      Equal.cong(Nat, Nat, x => N.D(11n, x), Nat.add(1n, 3n), N.D(2n, 1n), {==}), N.D_add(11n, 2n, 13n, 1n, {==})))
  +hc1 = N.le_rw_r(A0, Nat.add(N.D(11n, 1n), N.D(11n, 3n)), N.D(13n, 1n), e13, hc0)
  +hc2 = N.le_trans(Aa, Nat.mul(20n, N.D(13n, 1n)), Nat.mul(N.D(5n, 1n), N.D(13n, 1n)), N.mul_mono_r(20n, A0, N.D(13n, 1n), hc1),
    N.mul_mono_l(20n, N.D(5n, 1n), N.D(13n, 1n), Unit{}))
  +e18 = Equal.trans(Nat, Nat.mul(N.D(5n, 1n), N.D(13n, 1n)), N.D(5n, N.D(13n, 1n)), N.D(18n, 1n), N.mul_D(5n, N.D(13n, 1n)),
    N.D_add(5n, 13n, 18n, 1n, {==}))
  +hA = N.le_trans(Aa, N.D(18n, 1n), G, N.le_rw_r(Aa, Nat.mul(N.D(5n, 1n), N.D(13n, 1n)), N.D(18n, 1n), e18, hc2), hG)
  +hB = N.le_trans(Bw, Nat.mul(64n, Nat.mul(3n, W)), Z64,
    N.le_rw_l(Nat.mul(Nat.mul(20n, 4n), W), Bw, Nat.mul(64n, Nat.mul(3n, W)), mb.mul_assoc(20n, 4n, W),
      N.le_rw_r(Nat.mul(Nat.mul(20n, 4n), W), Nat.mul(Nat.mul(64n, 3n), W), Nat.mul(64n, Nat.mul(3n, W)), mb.mul_assoc(64n, 3n, W),
        N.mul_mono_l(Nat.mul(20n, 4n), Nat.mul(64n, 3n), W, Unit{}))),
    N.mul_mono_r(64n, Nat.mul(3n, W), z, hW))
  +M60 = Nat.mul(Nat.mul(20n, 3n), S0)
  +eCs = Equal.trans(Nat, Nat.add(S0, M60), Nat.add(M60, S0), Nat.add(Cs, S0), Z.add.comm(S0, M60),
    Equal.cong(Nat, Nat, x => Nat.add(x, S0), M60, Cs, mb.mul_assoc(20n, 3n, S0)))
  +hCs = N.le_rw_l(Nat.add(S0, M60), Nat.add(Cs, S0), Nat.mul(61n, S0), eCs, N.le_refl(Nat.mul(61n, S0)))
  +hS = N.le_trans(Nat.add(Di, Nat.add(Cs, S0)), Nat.add(S0, Nat.mul(61n, S0)), S64,
    N.add_mono(Di, S0, Nat.add(Cs, S0), Nat.mul(61n, S0), hI, hCs), N.mul_mono_l(62n, 64n, S0, Unit{}))
  +e1 = Equal.trans(Nat, Nat.mul(20n, Nat.add(A0, Nat.add(W4, IS3))), Nat.add(Aa, Nat.mul(20n, Nat.add(W4, IS3))),
    Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Cs))),
    mb.mul_add(20n, A0, Nat.add(W4, IS3)),
    Equal.cong(Nat, Nat, x => Nat.add(Aa, x), Nat.mul(20n, Nat.add(W4, IS3)), Nat.add(Bw, Nat.add(Di, Cs)),
      Equal.trans(Nat, Nat.mul(20n, Nat.add(W4, IS3)), Nat.add(Bw, Nat.mul(20n, IS3)), Nat.add(Bw, Nat.add(Di, Cs)),
        mb.mul_add(20n, W4, IS3),
        Equal.cong(Nat, Nat, x => Nat.add(Bw, x), Nat.mul(20n, IS3), Nat.add(Di, Cs), mb.mul_add(20n, I0, S3)))))
  +e2 = Equal.trans(Nat, Nat.add(Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Cs))), S0),
    Nat.add(Aa, Nat.add(Nat.add(Bw, Nat.add(Di, Cs)), S0)),
    Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, S0)))),
    N.add_assoc(Aa, Nat.add(Bw, Nat.add(Di, Cs)), S0),
    Equal.cong(Nat, Nat, x => Nat.add(Aa, x), Nat.add(Nat.add(Bw, Nat.add(Di, Cs)), S0), Nat.add(Bw, Nat.add(Di, Nat.add(Cs, S0))),
      Equal.trans(Nat, Nat.add(Nat.add(Bw, Nat.add(Di, Cs)), S0), Nat.add(Bw, Nat.add(Nat.add(Di, Cs), S0)), Nat.add(Bw, Nat.add(Di, Nat.add(Cs, S0))),
        N.add_assoc(Bw, Nat.add(Di, Cs), S0),
        Equal.cong(Nat, Nat, x => Nat.add(Bw, x), Nat.add(Nat.add(Di, Cs), S0), Nat.add(Di, Nat.add(Cs, S0)), N.add_assoc(Di, Cs, S0)))))
  +e3 = Equal.trans(Nat, Nat.add(Nat.mul(20n, Nat.add(A0, Nat.add(W4, IS3))), S0),
    Nat.add(Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Cs))), S0),
    Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, S0)))),
    Equal.cong(Nat, Nat, x => Nat.add(x, S0), Nat.mul(20n, Nat.add(A0, Nat.add(W4, IS3))), Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Cs))), e1), e2)
  +eF = Equal.trans(Nat, Nat.add(G, Nat.add(Z64, S64)), Nat.add(G, Nat.mul(64n, Nat.add(z, S0))), Nat.add(Nat.mul(64n, Nat.add(z, S0)), G),
    Equal.cong(Nat, Nat, x => Nat.add(G, x), Nat.add(Z64, S64), Nat.mul(64n, Nat.add(z, S0)),
      Equal.sym(Nat, Nat.mul(64n, Nat.add(z, S0)), Nat.add(Z64, S64), mb.mul_add(64n, z, S0))),
    Z.add.comm(G, Nat.mul(64n, Nat.add(z, S0))))
  +h = N.add_mono(Aa, G, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, S0))), Nat.add(Z64, S64), hA,
    N.add_mono(Bw, Z64, Nat.add(Di, Nat.add(Cs, S0)), S64, hB, hS))
  N.le_rw_l(Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, S0)))),
    Nat.add(Nat.mul(20n, Nat.add(A0, Nat.add(W4, IS3))), S0), Nat.add(Nat.mul(64n, Nat.add(z, S0)), G),
    Equal.sym(Nat, Nat.add(Nat.mul(20n, Nat.add(A0, Nat.add(W4, IS3))), S0), Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, S0)))), e3),
    N.le_rw_r(Nat.add(Aa, Nat.add(Bw, Nat.add(Di, Nat.add(Cs, S0)))), Nat.add(G, Nat.add(Z64, S64)), Nat.add(Nat.mul(64n, Nat.add(z, S0)), G), eF, h))

def mb.room.le(+ds: List<&2, Bk.Def>, +X: Nat, +C: Nat, +S0: Nat, +T: Nat, h: N.Le(Nat.add(X, Me.Peak(ds, C, S0)), T)) ->
  N.Le(mb.Room(ds, X, C, S0), Nat.add(Nat.mul(20n, T), S0)):
  N.add_mono(Nat.mul(20n, Nat.add(X, Me.Peak(ds, C, S0))), Nat.mul(20n, T), S0, S0,
    N.mul_mono_r(20n, Nat.add(X, Me.Peak(ds, C, S0)), T, h), N.le_refl(S0))

def mb.room.ge(+ds: List<&2, Bk.Def>, +X: Nat, +C: Nat, +S0: Nat, +a: Nat, +b: Nat, ha: N.Le(a, Nat.add(X, Me.Peak(ds, C, S0))), hb: N.Le(b, S0)) ->
  N.Le(Nat.add(Nat.mul(20n, a), b), mb.Room(ds, X, C, S0)):
  N.add_mono(Nat.mul(20n, a), Nat.mul(20n, Nat.add(X, Me.Peak(ds, C, S0))), b, S0,
    N.mul_mono_r(20n, a, Nat.add(X, Me.Peak(ds, C, S0)), ha), hb)

def mb.cells.room(+ds: List<&2, Bk.Def>, +X: Nat, +C: Nat, +S0: Nat, +fi: U32, +y: Nat,
  h: N.Le(Nat.add(U32.to_nat(fi), y), Nat.add(X, Me.Peak(ds, C, S0)))) ->
  N.Le(I.Cells.bytes(fi, y), mb.Room(ds, X, C, S0)):
  +A0 = Nat.mul(20n, Nat.add(X, Me.Peak(ds, C, S0)))
  N.le_trans(I.Cells.bytes(fi, y), A0, mb.Room(ds, X, C, S0),
    N.mul_mono_r(20n, Nat.add(U32.to_nat(fi), y), Nat.add(X, Me.Peak(ds, C, S0)), h), N.le_add_r(A0, S0))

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
  +T0 = Nat.add(Nat.add(307n, C), Nat.add(Nat.mul(4n, W), Nat.add(I0, Nat.mul(3n, S0))))
  +B = Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size(p), S0)), 16777216n)
  +ht = mb.room.top(K0, I0, W, ds, C, S0, mb.k.le(ds, k, ek), mb.big.le(ds))
  N.le_trans(mb.Room(ds, 1n+Nat.add(K0, I0), C, S0), Nat.add(Nat.mul(20n, T0), S0), Pg.Program.need(p, i, n),
    mb.room.le(ds, 1n+Nat.add(K0, I0), C, S0, T0, ht),
    N.le_rw_r(Nat.add(Nat.mul(20n, T0), S0), B, Pg.Program.need(p, i, n), mb.need.eq(p, i, n),
      mb.top.need(C, W, I0, S0, Pg.Program.size(p), 16777216n, hC, mb.w.le(p, ds, rd), mb.input20.le(p, ds, i, n, rd), mb.pow.le())))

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
  +c6 = U32.is_le(Lg.St.next(st), 214748364)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h9 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf)
  +h8 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h9)
  +h7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h8)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h7)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), SB.U32.eq(Hp.Cx.fi(x), Lg.St.first(st), K.bool.and_r(c1 && c2, c3, h3)))

def mb.fix.nregs(+x: Hp.Cx, +st: Cr.Cir.State, hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  +c1 = Hp.ImgOK(x, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 214748364)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h9 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf)
  +h8 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h9)
  +h7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h8)
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, h7))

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

def im.tot_next.of(+f: Nat, +s: Cr.Cir.Stmt, +st0: Cr.Cir.State, +b: Nat, -Q0: Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +st: Cr.Cir.State, e: {Cr.Cir.exec(f, s, st0) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  any: Or({Cr.Cir.exec(f, s, st0) == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(Cr.Cir.exec(f, s, st0), Lg.Lim(st0), b, Q0, H0))) -> Q0(st):
  match any:
    case Inl{end}:
      +bad = Equal.trans(Cr.Cir.Out, Cr.Cir.Out.next{st}, Cr.Cir.exec(f, s, st0), Cr.Cir.Out.not_done{},
        Equal.sym(Cr.Cir.Out, Cr.Cir.exec(f, s, st0), Cr.Cir.Out.next{st}, e), end)
      Empty.absurd(Q0(st), im.next_ne_nd(st, bad))
    case Inr{ok}:
      (%e : Lg.Ok(_, Lg.Lim(st0), b, Q0, H0); ok)

def im.tot_next(+f: Nat, +s: Cr.Cir.Stmt, +st0: Cr.Cir.State, +b: Nat, -Q0: Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +st: Cr.Cir.State, tot: Lg.Tot(s, st0, b, Q0, H0), e: {Cr.Cir.exec(f, s, st0) == Cr.Cir.Out.next{st} : Cr.Cir.Out}) -> Q0(st):
  im.tot_next.of(f, s, st0, b, Q0, H0, st, e, Lg.tot.any(s, st0, b, Q0, H0, tot, f))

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
  hz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool}) ->
  {List.length(&2, U32, L) == Me.Mem.cells(st) : Nat}:
  +efree = im.free_nil(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, Mc.R.free()), hz)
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

def im.mode0_free(+x: Hp.Cx, +st: Cr.Cir.State, hfix: {Hp.Fix(x, R.Mode0(st)) == True{} : Bool},
  hz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.reg(R.Mode0(st), Mc.R.free())) == True{} : Bool}:
  +enr = Equal.trans(Nat, Lg.St.nregs(st), Lg.St.nregs(R.Mode0(st)), Mc.Mach.regs(),
    Equal.sym(Nat, Lg.St.nregs(R.Mode0(st)), Lg.St.nregs(st), Lg.nregs.set(st, Mc.R.mode(), 0)),
    mb.fix.nregs(x, R.Mode0(st), hfix))
  +hlt = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr) : {Nat.is_lt(Mc.R.mode(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st)) == True{} : Bool}}
  +ereg = Lg.reg.set(st, Mc.R.mode(), 0, Mc.R.free(), hlt)
  +est = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(R.Mode0(st), Mc.R.free()), Lg.Reg(st, Mc.R.free()), ereg)
  %Equal.sym(U32, Lg.St.reg(R.Mode0(st), Mc.R.free()), Lg.St.reg(st, Mc.R.free()), est) : {U32.is_zero(_) == True{} : Bool}
  hz

# Start room (Me.start.ok)
# ------------------------

def so.mul_zero(a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      so.mul_zero(p)

def so.mul20_t20(x: Nat) -> {Nat.mul(20n, x) == PH.H.t20(x) : Nat}:
  match x:
    case 0n:
      so.mul_zero(20n)
    case 1n+(+q):
      Equal.trans(Nat, Nat.mul(20n, 1n+q), 20n+Nat.mul(20n, q), 20n+PH.H.t20(q),
        mb.mul_succ_r(20n, q), Equal.cong(Nat, Nat, z => 20n+z, Nat.mul(20n, q), PH.H.t20(q), so.mul20_t20(q)))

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

def so.lit_4294967280(+P: Nat, +hP: {Nat.add(PH.H.W(4n), PH.H.t20(P)) == PH.H.W(32n) : Nat}) ->
  {U32.to_nat(4294967280) == PH.H.t20(P) : Nat}:
  +fw = PH.H.fwc(32n, 4n)
  +e1 = Equal.trans(Nat, U32.to_nat(4294967280), U32.to_nat(U32{fw}), Word.to_nat(32n, fw),
    Equal.cong(U32, Nat, z => U32.to_nat(z), 4294967280, U32{fw}, PH.H.lit_fw()), N.u32_to_nat(fw))
  +e2 = PH.H.lcancel(PH.H.W(4n), Word.to_nat(32n, fw), PH.H.t20(P),
    Equal.trans(Nat, Nat.add(PH.H.W(4n), Word.to_nat(32n, fw)), PH.H.W(32n), Nat.add(PH.H.W(4n), PH.H.t20(P)),
      PH.H.fwc_val(32n, 4n, Unit{}), Equal.sym(Nat, Nat.add(PH.H.W(4n), PH.H.t20(P)), PH.H.W(32n), hP)))
  Equal.trans(Nat, U32.to_nat(4294967280), Word.to_nat(32n, fw), PH.H.t20(P), e1, e2)

def so.ne_max.if(b: Bool, +n: U32, +W: Nat, +hW: {W == PH.H.W(32n) : Nat},
  eb: {U32.is_eq(n, 4294967295) == b : Bool}, h: N.Le(2n+U32.to_nat(n), W)) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +en = Equal.cong(U32, Nat, z => U32.to_nat(z), n, 4294967295, SB.U32.eq(n, 4294967295, eb))
      +ew = Equal.trans(Nat, 1n+U32.to_nat(n), 1n+U32.to_nat(4294967295), W,
        Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(n), U32.to_nat(4294967295), en),
        Equal.trans(Nat, 1n+U32.to_nat(4294967295), N.D(32n, 1n), W, MR.val_MAX(),
          Equal.trans(Nat, N.D(32n, 1n), PH.H.W(32n), W,
            Equal.trans(Nat, N.D(32n, 1n), N.D(32n, PH.H.bn(True{})), PH.H.W(32n),
              Equal.cong(Nat, Nat, z => N.D(32n, z), 1n, PH.H.bn(True{}), {==}),
              Equal.sym(Nat, PH.H.W(32n), N.D(32n, PH.H.bn(True{})), cf.hw.d(32n))),
            Equal.sym(Nat, W, PH.H.W(32n), hW))))
      Empty.absurd({True{} == False{} : Bool}, N.not_succ_le(W, N.le_rw_l(2n+U32.to_nat(n), 1n+W, W,
        Equal.cong(Nat, Nat, z => 1n+z, 1n+U32.to_nat(n), W, ew), h)))

def so.len.step(+rest: List<&2, Word(8n)>, +n: U32, +W: Nat, +hW: {W == PH.H.W(32n) : Nat},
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

def so.length32.go(xs: List<&2, Word(8n)>, +n: U32, +W: Nat, +hW: {W == PH.H.W(32n) : Nat},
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
      +einc = F.inc.nat(n, W, hW, h2n)
      +ef = so.ne_max.if(U32.is_eq(n, 4294967295), n, W, hW, {==}, h2n)
      +hrec = N.le_rw_l(2n+Nat.add(U32.to_nat(n), l), 1n+Nat.add(U32.to_nat(U32.inc(n)), l), W,
        Equal.cong(Nat, Nat, z => 1n+Nat.add(z, l), 1n+U32.to_nat(n), U32.to_nat(U32.inc(n)), Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc)), h1)
      so.len.step(rest, n, W, hW, einc, ef, so.length32.go(rest, U32.inc(n), W, hW, hrec))

def so.pages.le(+b: U32, +lim: U32, h1: N.Le(1n, U32.to_nat(b)), hb: N.Le(U32.to_nat(b), N.D(16n, U32.to_nat(lim)))) ->
  N.Le(U32.to_nat(Cr.Cir.pages(b)), U32.to_nat(lim)):
  +d = U32.sub(b, 1)
  +sh = U32.shrn(d, 16n)
  +ed = Z.dec.nat(b, h1)
  +hsh = N.le_trans(1n+N.D(16n, U32.to_nat(sh)), 1n+U32.to_nat(d), N.D(16n, U32.to_nat(lim)), V.shrn.le(16n, d),
    N.le_rw_l(U32.to_nat(b), 1n+U32.to_nat(d), N.D(16n, U32.to_nat(lim)), Equal.sym(Nat, 1n+U32.to_nat(d), U32.to_nat(b), ed), hb))
  +hlt = V.dlt(16n, U32.to_nat(sh), U32.to_nat(lim), hsh)
  N.le_trans(U32.to_nat(U32.inc(sh)), 1n+U32.to_nat(sh), U32.to_nat(lim), N.U32.inc_le(sh), hlt)

def so.start.need(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +k: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}) ->
  N.Le(Nat.add(Nat.mul(20n, 2n+U32.to_nat(k)), List.length(&2, Word(8n), i)), Pg.Program.need(p, i, n)):
  +K0 = U32.to_nat(k)
  +I0 = List.length(&2, Word(8n), i)
  +S0 = Pg.Program.largest(p, i, n)
  +P0 = Me.Peak(ds, 0n, S0)
  +Z0 = Nat.add(Nat.add(K0, I0), P0)
  +h1 = N.le_rw_l(Nat.add(K0, 1n), 1n+K0, Z0, mb.add_one(K0), N.add_mono(K0, Nat.add(K0, I0), 1n, P0, N.le_add_r(K0, I0), Unit{}))
  N.le_trans(Nat.add(Nat.mul(20n, 2n+K0), I0), mb.Room(ds, 1n+Nat.add(K0, I0), 0n, S0), Pg.Program.need(p, i, n),
    mb.room.ge(ds, 1n+Nat.add(K0, I0), 0n, S0, 2n+K0, I0, h1, mb.input.le(p, ds, i, n, rd)),
    mb.room.need(p, ds, i, n, k, 0n, rd, ek, N.le_zero(N.D(11n, 3n))))

def so.grow.pg(en: Bool, +p0: U32, +nd: U32) -> {Me.Start.pg(Cr.Cir.alloc.grow(en, True{}, p0, nd)) == True{} : Bool}:
  match en:
    case True{}:
      {==}
    case False{}:
      {==}

def zzz.probe() -> Empty:
  Unit{}

def so.start.of(+k: U32, +i: List<&2, Word(8n)>, +m: U32,
  +hlim: N.Le(Nat.add(20n+PH.H.t20(1n+U32.to_nat(k)), List.length(&2, Word(8n), i)), N.D(16n, U32.to_nat(Wa.Wasm.min(m, 65536)))),
  +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P: Nat, +hP: {Nat.add(PH.H.W(4n), PH.H.t20(P)) == PH.H.W(32n) : Nat},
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
  +hWW = N.le_trans(Nat.add(20n+PH.H.t20(1n+K0), I0), L, W, hlim, hLW)
  +hWP = N.le_rw_r(Nat.add(20n+PH.H.t20(1n+K0), I0), W, Nat.add(PH.H.W(4n), PH.H.t20(P)),
    Equal.trans(Nat, W, PH.H.W(32n), Nat.add(PH.H.W(4n), PH.H.t20(P)), hW,
      Equal.sym(Nat, Nat.add(PH.H.W(4n), PH.H.t20(P)), PH.H.W(32n), hP)), hWW)
  +h4P = {hWP : N.Le(4n+Nat.add(PH.H.t20(1n+K0), I0), PH.H.t20(P))}
  +htk = N.le_trans(1n+PH.H.t20(1n+K0), 4n+Nat.add(PH.H.t20(1n+K0), I0), PH.H.t20(P),
    N.le_trans(1n+PH.H.t20(1n+K0), 1n+Nat.add(PH.H.t20(1n+K0), I0), 4n+Nat.add(PH.H.t20(1n+K0), I0),
      N.le_add_r(PH.H.t20(1n+K0), I0), N.le_add_l(3n, 1n+Nat.add(PH.H.t20(1n+K0), I0))), h4P)
  +hK1P = N.weaken(1n+K0, P, PH.H.t20_lt(1n+K0, P, htk))
  +hkW = N.le_trans(2n+K0, 1n+P, W, hK1P, N.weaken(1n+P, W, cf.p.w(P, hP, W, hW)))
  +einc = F.inc.nat(k, W, hW, hkW)
  +ea = Equal.trans(Nat, U32.to_nat(a), PH.H.t20(U32.to_nat(U32.inc(k))), PH.H.t20(1n+K0),
    F.at.nat(U32.inc(k), P, hP, N.le_rw_l(1n+K0, U32.to_nat(U32.inc(k)), P, Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+K0, einc), hK1P)),
    Equal.cong(Nat, Nat, z => PH.H.t20(z), U32.to_nat(U32.inc(k)), 1n+K0, einc))
  +ha1 = N.le_rw_r(1n, PH.H.t20(1n+K0), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), PH.H.t20(1n+K0), ea), N.le_zero(19n+PH.H.t20(K0)))
  +haL = N.le_rw_l(PH.H.t20(1n+K0), U32.to_nat(a), L, Equal.sym(Nat, U32.to_nat(a), PH.H.t20(1n+K0), ea),
    N.le_trans(PH.H.t20(1n+K0), Nat.add(20n+PH.H.t20(1n+K0), I0), L,
      N.le_trans(PH.H.t20(1n+K0), 20n+PH.H.t20(1n+K0), Nat.add(20n+PH.H.t20(1n+K0), I0),
        N.le_add_l(20n, PH.H.t20(1n+K0)), N.le_add_r(20n+PH.H.t20(1n+K0), I0)), hlim))
  +hp0_m = so.le_to(p0, m, N.le_trans(U32.to_nat(p0), U32.to_nat(lim), U32.to_nat(m), so.pages.le(a, lim, ha1, haL), cf.min.le_p(m)))
  +elen_n = Equal.trans(Nat, U32.to_nat(len), Nat.add(U32.to_nat(0), I0), I0, elen_n0, N.zero_add(I0))
  +esum = Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(len)), Nat.add(PH.H.t20(1n+K0), U32.to_nat(len)), Nat.add(PH.H.t20(1n+K0), I0),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(len)), U32.to_nat(a), PH.H.t20(1n+K0), ea),
    Equal.cong(Nat, Nat, z => Nat.add(PH.H.t20(1n+K0), z), U32.to_nat(len), I0, elen_n))
  +hsumP = N.le_rw_l(Nat.add(PH.H.t20(1n+K0), I0), Nat.add(U32.to_nat(a), U32.to_nat(len)), PH.H.t20(P),
    Equal.sym(Nat, Nat.add(U32.to_nat(a), U32.to_nat(len)), Nat.add(PH.H.t20(1n+K0), I0), esum),
    N.le_trans(Nat.add(PH.H.t20(1n+K0), I0), 4n+Nat.add(PH.H.t20(1n+K0), I0), PH.H.t20(P), N.le_add_l(4n, Nat.add(PH.H.t20(1n+K0), I0)), h4P))
  +hsumW = N.le_trans(1n+Nat.add(U32.to_nat(a), U32.to_nat(len)), 1n+PH.H.t20(P), W, hsumP,
    N.le_rw_r(1n+PH.H.t20(P), Nat.add(PH.H.W(4n), PH.H.t20(P)), W,
      Equal.trans(Nat, Nat.add(PH.H.W(4n), PH.H.t20(P)), PH.H.W(32n), W, hP, Equal.sym(Nat, W, PH.H.W(32n), hW)),
      N.le_add_l(15n, 1n+PH.H.t20(P))))
  +end = U32.add(a, len)
  +eend = Z.u32.add_ex(a, len, W, hW, hsumW)
  +hge_a = N.le_rw_r(U32.to_nat(a), Nat.add(U32.to_nat(a), U32.to_nat(len)), U32.to_nat(end),
    Equal.sym(Nat, U32.to_nat(end), Nat.add(U32.to_nat(a), U32.to_nat(len)), eend), N.le_add_r(U32.to_nat(a), U32.to_nat(len)))
  +c_nlt = Z.nlt.of(end, a, hge_a)
  +hendP = N.le_rw_l(Nat.add(U32.to_nat(a), U32.to_nat(len)), U32.to_nat(end), PH.H.t20(P),
    Equal.sym(Nat, U32.to_nat(end), Nat.add(U32.to_nat(a), U32.to_nat(len)), eend), hsumP)
  +c_ngt = so.ngt_to(end, 4294967280, N.le_rw_r(U32.to_nat(end), PH.H.t20(P), U32.to_nat(4294967280),
    Equal.sym(Nat, U32.to_nat(4294967280), PH.H.t20(P), so.lit_4294967280(P, hP)), hendP))
  +hend1 = N.le_trans(1n, U32.to_nat(a), U32.to_nat(end), ha1, hge_a)
  +eend_ki = Equal.trans(Nat, U32.to_nat(end), Nat.add(U32.to_nat(a), U32.to_nat(len)), Nat.add(PH.H.t20(1n+K0), I0), eend, esum)
  +hendL = N.le_rw_l(Nat.add(PH.H.t20(1n+K0), I0), U32.to_nat(end), L,
    Equal.sym(Nat, U32.to_nat(end), Nat.add(PH.H.t20(1n+K0), I0), eend_ki),
    N.le_trans(Nat.add(PH.H.t20(1n+K0), I0), Nat.add(20n+PH.H.t20(1n+K0), I0), L, N.le_add_l(20n, Nat.add(PH.H.t20(1n+K0), I0)), hlim))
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
  +hlim: N.Le(Nat.add(20n+PH.H.t20(1n+U32.to_nat(k)), List.length(&2, Word(8n), i)), N.D(16n, U32.to_nat(Wa.Wasm.min(m, 65536)))),
  +W: Nat, +hW: {W == PH.H.W(32n) : Nat}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +P: Nat, +hP: {Nat.add(PH.H.W(4n), PH.H.t20(P)) == PH.H.W(32n) : Nat}) ->
  {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    Me.Start.len(Wa.Wasm.length32(i), k, Cr.Cir.pages(Cr.Cir.input.at(k)), Wa.Wasm.min(m, 65536)) == True{} : Bool}:
  +K0 = U32.to_nat(k)
  +I0 = List.length(&2, Word(8n), i)
  +lim = Wa.Wasm.min(m, 65536)
  +L = N.D(16n, U32.to_nat(lim))
  +hLW = N.le_rw_r(L, N.D(16n, G), W, hG, me.D_mono(16n, U32.to_nat(lim), G, cf.min.le(m, G, eG)))
  +hIW = N.le_trans(1n+Nat.add(U32.to_nat(0), I0), Nat.add(20n+PH.H.t20(1n+K0), I0), W,
    N.le_rw_l(1n+I0, 1n+Nat.add(U32.to_nat(0), I0), Nat.add(20n+PH.H.t20(1n+K0), I0),
      Equal.cong(Nat, Nat, z => 1n+z, I0, Nat.add(U32.to_nat(0), I0), Equal.sym(Nat, Nat.add(U32.to_nat(0), I0), I0, N.zero_add(I0))),
      N.le_add_l(19n+PH.H.t20(1n+K0), 1n+I0)),
    N.le_trans(Nat.add(20n+PH.H.t20(1n+K0), I0), L, W, hlim, hLW))
  so.start.of(k, i, m, hlim, W, hW, G, eG, hG, P, hP, so.length32.go(i, 0, W, hW, hIW))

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
  +h1 = N.le_trans(Nat.add(Nat.mul(20n, 2n+K0), I0), Pg.Program.need(p, i, n), L, hsn, hmem)
  +hlim = N.le_rw_l(Nat.add(Nat.mul(20n, 2n+K0), I0), Nat.add(20n+PH.H.t20(1n+K0), I0), L,
    Equal.cong(Nat, Nat, z => Nat.add(z, I0), Nat.mul(20n, 2n+K0), 20n+PH.H.t20(1n+K0), so.mul20_t20(2n+K0)), h1)
  so.start.go(k, i, m, hlim, PH.H.W(32n), {==}, U32.to_nat(65536), {==}, cf.w32(), PH.H.pat(7n), PH.H.hP())

def me.need.peak.of(+ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +s: A.AS, +C: Nat, +S0: Nat,
  hst: N.Le(Me.Stat(st), C),
  sz: S.P2(N.Le(Pg.Term.size(A.AS.term(s)), S0), N.Le(Me.StepSize(ds, A.AS.term(s)), S0))) ->
  {Nat.is_le(Me.Need(ds, st, s), Me.Peak(ds, C, S0)) == True{} : Bool}:
  (ht_le, hu_le) = sz
  me.fromT(Nat.is_le(Me.Need(ds, st, s), Me.Peak(ds, C, S0)), mb.need.peak(ds, st, s, C, S0, hst, ht_le, hu_le))

def me.budget.need.of(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32,
  +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat, +C: Nat, +st: Cr.Cir.State, +s: A.AS,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  hs: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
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
      me.fromT(Nat.is_le(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), Pg.Term.size(A.AF.plugs(fs, t)))),
        lv.live.of(x, st, t, fs, hh))

def Me.input.mem(p, ds, i, m, k, len, pg, lim, first, n, rd, small, s, f, st, e):
  +st0 = I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
  +x = I.Cx.of(ds, k, first)
  +s0 = {A.AS{False{}, Pg.Program.start(i), []} : A.AS}
  +st1 = R.Mode0(st)
  +hq = im.tot_next(f, Mc.M.input(), st0, R.Input.budget(first, i),
    st2 => {R.MInv(x, R.Mode0(st2), s0) && Nat.is_le(R.Stat(R.Mode0(st2)), 6144n) && U32.is_zero(Lg.St.reg(st2, Mc.R.free())) == True{} : Bool},
    Lg.No, st, R.input.spec(p, ds, i, m, k, len, pg, lim, first, rd, small, s), e)
  +c1 = R.MInv(x, st1, s0)
  +c2 = Nat.is_le(R.Stat(st1), 6144n)
  +c3 = U32.is_zero(Lg.St.reg(st, Mc.R.free()))
  +h12 = K.bool.and_l(c1 && c2, c3, hq)
  +hfree = K.bool.and_r(c1 && c2, c3, hq)
  +hinv = K.bool.and_l(c1, c2, h12)
  +hstat = K.bool.and_r(c1, c2, h12)
  +hrm = mb.minv.room(x, st1, s0, hinv)
  +hpart = K.bool.and_l(Hp.Part(x, st1, Hp.V.Live(st1)), Hp.Fix(x, st1), hrm)
  +hfix = K.bool.and_r(Hp.Part(x, st1, Hp.V.Live(st1)), Hp.Fix(x, st1), hrm)
  +hz1 = im.mode0_free(x, st, hfix, hfree)
  +elen = im.part_len_eq(x, st1, Hp.V.Live(st1), hpart, hfix, hz1)
  +hlive = N.toLe(List.length(&2, U32, Hp.V.Live(st1)), Nat.add(Me.Stat(st1), Pg.Term.size(Pg.Program.start(i))),
    Me.live.le(x, st1, s0, hinv))
  +S0 = Pg.Program.largest(p, i, n)
  +hs0 = N.le_rw_r(Pg.Term.size(Pg.Program.start(i)), Pg.Program.largest.go(n, ds, Pg.Program.start(i)), S0,
    Equal.sym(Nat, S0, Pg.Program.largest.go(n, ds, Pg.Program.start(i)), mb.largest.eq(p, ds, i, n, rd)),
    mb.largest.self(n, ds, Pg.Program.start(i)))
  +hmem_le = mb.peak.ge(ds, Me.Stat(st1), S0, Me.Mem.cells(st1),
    N.le_trans(Me.Mem.cells(st1), Nat.add(Me.Stat(st1), Pg.Term.size(Pg.Program.start(i))), Nat.add(Me.Stat(st1), S0),
      N.le_rw_l(List.length(&2, U32, Hp.V.Live(st1)), Me.Mem.cells(st1), Nat.add(Me.Stat(st1), Pg.Term.size(Pg.Program.start(i))), elen, hlive),
      N.add_mono(Me.Stat(st1), Me.Stat(st1), Pg.Term.size(Pg.Program.start(i)), S0, N.le_refl(Me.Stat(st1)), hs0)))
  K.bool.and_i(Nat.is_le(Me.Stat(st1), 6144n), Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, Me.Stat(st1), S0)),
    hstat, me.fromT(Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, Me.Stat(st1), S0)), hmem_le))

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
  +Y = {1n+Nat.mul(27n, I0) : Nat}
  +hY = N.le_trans(Y, 5n+Nat.mul(72n, I0), S0,
    N.add_mono(1n, 5n, Nat.mul(27n, I0), Nat.mul(72n, I0), Unit{}, N.mul_mono_l(27n, 72n, I0, Unit{})),
    mb.start.le(p, ds, i, n, rd))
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

def Me.code.fits(n, cells, first, k, pg, lim, i):
  +st0 = I.St0(Mc.Mach.regs(), cells, first, k, pg, lim, i)
  cf.out_halt(Cr.Cir.exec(n, Mc.Mach.code(), st0), cf.fits.code(n, st0, {==}))
