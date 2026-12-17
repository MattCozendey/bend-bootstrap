# compiler: helpers of cr.dpre (call_redex.bend): the dispatch block's incs,
# its set of wt and its two decs, at the level of the heap invariant

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as SB
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ../routines/spec.bend as R
import ../memory/spec.bend as Me
import ./spec.bend as Mv
import ./ev.bend as MvE
import ../logic/impl.bend as LgP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../routines/dec.bend as RD
import ./ret.bend as Ret
import ./call.bend as MvC

def cd.file() -> Unit:
  Unit{}

# Section: roots
# --------------

def cd.app1(pre: List<&2, Hp.Rt>, +b: Hp.Rt, +ys: List<&2, Hp.Rt>) ->
  {List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), ys) == List.append(&2, Hp.Rt, pre, Con{b, ys}) : List<&2, Hp.Rt>}:
  match pre:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{p, z},
        List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, rest, [b]), ys), List.append(&2, Hp.Rt, rest, Con{b, ys}),
        cd.app1(rest, b, ys))

# the head root a moves to the end of the roots
def cd.rot(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +pre: List<&2, Hp.Rt>, +a: Hp.Rt, rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, List.append(&2, Hp.Rt, pre, Con{a, rs}), fs, chs) == True{} : Bool}) ->
  {Hp.H(x, st, L, List.append(&2, Hp.Rt, pre, List.append(&2, Hp.Rt, rs, [a])), fs, chs) == True{} : Bool}:
  match rs:
    case Nil{}:
      h
    case Con{+b, +rest}:
      +h1 = Hp.h.rts_swap(x, st, L, pre, a, b, rest, fs, chs, h)
      +h2 = {(%Equal.sym(List<&2, Hp.Rt>, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), Con{a, rest}),
          List.append(&2, Hp.Rt, pre, Con{b, Con{a, rest}}), cd.app1(pre, b, Con{a, rest})) :
          {Hp.H(x, st, L, _, fs, chs) == True{} : Bool}; h1) :
        {Hp.H(x, st, L, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), Con{a, rest}), fs, chs) == True{} : Bool}}
      +h3 = cd.rot(x, st, L, List.append(&2, Hp.Rt, pre, [b]), a, rest, fs, chs, h2)
      %cd.app1(pre, b, List.append(&2, Hp.Rt, rest, [a])) : {Hp.H(x, st, L, _, fs, chs) == True{} : Bool}
      h3

# Section: the state after the incs
# ---------------------------------

# s0 after the incs of the dispatch registers 0 to i-1 (their cells at s0)
def cd.st(+s0: Cr.Cir.State, i: Nat) -> Cr.Cir.State:
  match i:
    case 0n:
      s0
    case 1n+j:
      MvE.ev.inc_st(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j)))

def cd.st_reg(+s0: Cr.Cir.State, i: Nat, +r: Nat) -> {Lg.Reg(cd.st(s0, i), r) == Lg.Reg(s0, r) : Maybe<&2, U32>}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(Maybe<&2, U32>, Lg.Reg(cd.st(s0, 1n+j), r), Lg.Reg(cd.st(s0, j), r), Lg.Reg(s0, r),
        MvE.ev.inc_reg(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j)), r), cd.st_reg(s0, j, r))

def cd.st_next(+s0: Cr.Cir.State, i: Nat) -> {Lg.St.next(cd.st(s0, i)) == Lg.St.next(s0) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(U32, Lg.St.next(cd.st(s0, 1n+j)), Lg.St.next(cd.st(s0, j)), Lg.St.next(s0),
        MvE.ev.inc_next(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j))), cd.st_next(s0, j))

def cd.st_first(+s0: Cr.Cir.State, i: Nat) -> {Lg.St.first(cd.st(s0, i)) == Lg.St.first(s0) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(U32, Lg.St.first(cd.st(s0, 1n+j)), Lg.St.first(cd.st(s0, j)), Lg.St.first(s0),
        MvE.ev.inc_first(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j))), cd.st_first(s0, j))

def cd.st_fd2(+s0: Cr.Cir.State, i: Nat, +p: U32) ->
  {Hp.Fd(2n, Lg.St.cells(cd.st(s0, i)), p) == Hp.Fd(2n, Lg.St.cells(s0), p) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(cd.st(s0, 1n+j)), p), Hp.Fd(2n, Lg.St.cells(cd.st(s0, j)), p), Hp.Fd(2n, Lg.St.cells(s0), p),
        MvE.ev.inc_fd2(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j)), p), cd.st_fd2(s0, j, p))

def cd.st_fd3(+s0: Cr.Cir.State, i: Nat, +p: U32) ->
  {Hp.Fd(3n, Lg.St.cells(cd.st(s0, i)), p) == Hp.Fd(3n, Lg.St.cells(s0), p) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(cd.st(s0, 1n+j)), p), Hp.Fd(3n, Lg.St.cells(cd.st(s0, j)), p), Hp.Fd(3n, Lg.St.cells(s0), p),
        MvE.ev.inc_fd3(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j)), p), cd.st_fd3(s0, j, p))

# c held (at depth 0) stays held through the incs
def cd.st_keep(+x: Hp.Cx, +s0: Cr.Cir.State, i: Nat, +L: List<&2, U32>, +p: U32, +u: Bk.Term,
  +h: {Hp.V.Held(x, s0, L, p, 0n, u) && Hp.V.rc(U32.to_nat(Lg.St.next(s0)), Lg.St.cells(s0), p, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s0)), Lg.St.cells(s0), p), x, s0, L) == True{} : Bool}) ->
  {Hp.V.Held(x, cd.st(s0, i), L, p, 0n, u) && Hp.V.rc(U32.to_nat(Lg.St.next(cd.st(s0, i))), Lg.St.cells(cd.st(s0, i)), p, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(cd.st(s0, i))), Lg.St.cells(cd.st(s0, i)), p), x, cd.st(s0, i), L) == True{} : Bool}:
  match i:
    case 0n:
      h
    case 1n+j:
      MvE.ev.inc_keep_held_rc(x, cd.st(s0, j), L, Lg.St.reg(s0, Mv.Disp.reg(j)), p, 0n, u, cd.st_keep(x, s0, j, L, p, u, h))

# an inc of a zero register changes nothing
def cd.inc_z(+st: Cr.Cir.State, +c: U32, +ez: {U32.is_zero(c) == True{} : Bool}) -> {MvE.ev.inc_st(st, c) == st : Cr.Cir.State}:
  %Equal.sym(Bool, U32.is_zero(c), True{}, ez) :
    {Bool.pick(Cr.Cir.State, _ || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), st,
      Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) == st : Cr.Cir.State}
  {==}

def cd.exec_inc_z(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +ez: {U32.is_zero(c) == True{} : Bool}) ->
  {Cr.Cir.exec.go(0n, funcs, False{}, Mc.M.inc(r), st) == Cr.Cir.Out.next{MvE.ev.inc_st(st, c)} : Cr.Cir.Out}:
  +ene = MvE.ev.eval_op(Cr.Cir.Op.ne{}, Mc.M.g(r), Mc.M.c(0), st, c, 0, hr, {==})
  +ez2 = Equal.trans(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(c, 0))), U32.is_zero(c), True{}, MvE.ev.zero_ne0(c), ez)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), st), Some{Bool.to_u32(U32.is_ne(c, 0))}, ene) :
    {Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(0n, funcs, False{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
      u => Cr.Cir.Out.next{st})) == Cr.Cir.Out.next{MvE.ev.inc_st(st, c)} : Cr.Cir.Out}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(c, 0))), True{}, ez2) :
    {Cr.Cir.exec.no_br(Cr.Cir.exec.if.of(_, u => Cr.Cir.exec.go(0n, funcs, False{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
      u => Cr.Cir.Out.next{st})) == Cr.Cir.Out.next{MvE.ev.inc_st(st, c)} : Cr.Cir.Out}
  %Equal.sym(Cr.Cir.State, MvE.ev.inc_st(st, c), st, cd.inc_z(st, c, ez)) : {Cr.Cir.Out.next{st} == Cr.Cir.Out.next{_} : Cr.Cir.Out}
  {==}

# an inc, of a cell or of a zero register
def cd.tot_seq_inc(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +rest: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {U32.is_zero(c) || Lg.St.is_cell(st, c) == True{} : Bool},
  next: Lg.Tot.with(funcs, rest, MvE.ev.inc_st(st, c), b, Q, H)) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Mc.M.inc(r), rest}, st, b, Q, H):
  +ex = K.bool.case(U32.is_zero(c),
    {Cr.Cir.exec.go(0n, funcs, False{}, Mc.M.inc(r), st) == Cr.Cir.Out.next{MvE.ev.inc_st(st, c)} : Cr.Cir.Out},
    +hz => cd.exec_inc_z(funcs, r, st, c, hr, hz),
    +hnz => MvE.ev.exec_inc(funcs, r, st, c, hr,
      MvE.ev.or_elim(U32.is_zero(c), Lg.St.is_cell(st, c), {Lg.St.is_cell(st, c) == True{} : Bool}, hc,
        +hz2 => K.bool.tf2({Lg.St.is_cell(st, c) == True{} : Bool}, U32.is_zero(c), hz2, hnz),
        +hcl => hcl)))
  t1 = {(0n, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(0n, funcs, False{}, Mc.M.inc(r), st), Cr.Cir.Out.next{MvE.ev.inc_st(st, c)},
    ex) : Lg.Ok(_, Lg.Lim(st), b, u => Lg.Tot.with(funcs, rest, u, b, Q, H), H); next)) :
    Lg.Tot.with(funcs, Mc.M.inc(r), st, b, u => Lg.Tot.with(funcs, rest, u, b, Q, H), H)}
  Lg.tot.seq.go(funcs, False{}, Mc.M.inc(r), rest, st, b, Q, H, t1)
