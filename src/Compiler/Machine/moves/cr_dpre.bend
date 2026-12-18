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
def cd.rot(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +pre: List<&2, Hp.Rt>, +a: Hp.Rt,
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
      +h3 = cd.rot(rest, x, st, L, List.append(&2, Hp.Rt, pre, [b]), a, fs, chs, h2)
      %cd.app1(pre, b, List.append(&2, Hp.Rt, rest, [a])) : {Hp.H(x, st, L, _, fs, chs) == True{} : Bool}
      h3

# Section: the state after the incs
# ---------------------------------

# s0 after the incs of the dispatch registers 0 to i-1 (their cells at s0)
def cd.st(+s0: Cr.Cir.State, +i: Nat) -> Cr.Cir.State:
  match i:
    case 0n:
      s0
    case 1n+j:
      MvE.ev.inc_st(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j)))

def cd.st_reg(+s0: Cr.Cir.State, +i: Nat, +r: Nat) -> {Lg.Reg(cd.st(s0, i), r) == Lg.Reg(s0, r) : Maybe<&2, U32>}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(Maybe<&2, U32>, Lg.Reg(cd.st(s0, 1n+j), r), Lg.Reg(cd.st(s0, j), r), Lg.Reg(s0, r),
        MvE.ev.inc_reg(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j)), r), cd.st_reg(s0, j, r))

def cd.st_next(+s0: Cr.Cir.State, +i: Nat) -> {Lg.St.next(cd.st(s0, i)) == Lg.St.next(s0) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(U32, Lg.St.next(cd.st(s0, 1n+j)), Lg.St.next(cd.st(s0, j)), Lg.St.next(s0),
        MvE.ev.inc_next(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j))), cd.st_next(s0, j))

def cd.st_first(+s0: Cr.Cir.State, +i: Nat) -> {Lg.St.first(cd.st(s0, i)) == Lg.St.first(s0) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(U32, Lg.St.first(cd.st(s0, 1n+j)), Lg.St.first(cd.st(s0, j)), Lg.St.first(s0),
        MvE.ev.inc_first(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j))), cd.st_first(s0, j))

def cd.st_fd2(+s0: Cr.Cir.State, +i: Nat, +p: U32) ->
  {Hp.Fd(2n, Lg.St.cells(cd.st(s0, i)), p) == Hp.Fd(2n, Lg.St.cells(s0), p) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(cd.st(s0, 1n+j)), p), Hp.Fd(2n, Lg.St.cells(cd.st(s0, j)), p), Hp.Fd(2n, Lg.St.cells(s0), p),
        MvE.ev.inc_fd2(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j)), p), cd.st_fd2(s0, j, p))

def cd.st_fd3(+s0: Cr.Cir.State, +i: Nat, +p: U32) ->
  {Hp.Fd(3n, Lg.St.cells(cd.st(s0, i)), p) == Hp.Fd(3n, Lg.St.cells(s0), p) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(cd.st(s0, 1n+j)), p), Hp.Fd(3n, Lg.St.cells(cd.st(s0, j)), p), Hp.Fd(3n, Lg.St.cells(s0), p),
        MvE.ev.inc_fd3(cd.st(s0, j), Lg.St.reg(s0, Mv.Disp.reg(j)), p), cd.st_fd3(s0, j, p))

# c held (at depth 0) stays held through the incs
def cd.st_keep(+x: Hp.Cx, +s0: Cr.Cir.State, +i: Nat, +L: List<&2, U32>, +p: U32, +u: Bk.Term,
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

# Section: the head Ref cell
# --------------------------

def cd.ref_in(inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {inside == True{} : Bool}:
  match inside r:
    case True{} _:
      {==}
    case False{} _:
      HpV.view.maybe.absurd(Bk.Term, {False{} == True{} : Bool}, t, e)

def cd.build_ref(+tg: U32, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  -r2: Nat -> Maybe<&2, Bk.Term>, -r3: Nat -> Maybe<&2, Bk.Term>,
  -r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +k: List<&2, Word(8n)>, +etg: {tg == 1 : U32},
  +e: {Hp.V.build(U32.to_nat(tg), x, m, c, d, q, r2, r3, r3p) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}:
  +e1 = {(%etg : {Hp.V.build(U32.to_nat(_), x, m, c, d, q, r2, r3, r3p) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; e) :
    {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}}
  cd.ref_in(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), Bk.Term.Ref{k}, e1)

# a cell that reads as a Ref is a cell of the image
def cd.ref_le_im(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +h: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}:
  match g:
    case 0n:
      HpV.view.maybe.absurd(Bk.Term, {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}, Bk.Term.Ref{k}, h)
    case 1n:
      +etg = MvC.cl.vtag_of_ne10(Hp.Tg(m, c), 1, Hp.view.tag(1n, x, m, c, 0n, Bk.Term.Ref{k}, h), {==})
      +r = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e2 => None{}, e3 => None{}, tg => d1 => d2 => kk => None{})
      cd.build_ref(Hp.Tg(m, c), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e2 => None{}, e3 => None{}, tg => d1 => d2 => kk => None{}, k, etg,
        HpV.view.keep.build(U32.is_zero(c), r, x, m, c, 0n, Bk.Term.Ref{k}, h))
    case 2n+f2:
      +etg = MvC.cl.vtag_of_ne10(Hp.Tg(m, c), 1, Hp.view.tag(2n+f2, x, m, c, 0n, Bk.Term.Ref{k}, h), {==})
      +p = Hp.Fd(3n, m, c)
      +r = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e2),
        e3 => Hp.V.tm(1n+f2, x, m, p, e3),
        tg => d1 => d2 => kk => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), kk))
      cd.build_ref(Hp.Tg(m, c), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e2),
        e3 => Hp.V.tm(1n+f2, x, m, p, e3),
        tg => d1 => d2 => kk => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), kk),
        k, etg, HpV.view.keep.build(U32.is_zero(c), r, x, m, c, 0n, Bk.Term.Ref{k}, h))

# a held cell that reads as a Ref is a STATIC cell of the image
def cd.img_of_ref(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +k: List<&2, Word(8n)>,
  +hH: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool},
  +hat: {Hp.V.at(x, st, c, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}:
  +hfix = MvC.cl.h_fix(x, st, L, rs, fs, chs, hH)
  MvE.ev.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}, hin,
    +hm =>
      +hown = MvE.ev.all_own_mem(L, x, st, c, MvE.ev.part_all_own_of(Hp.V.free(st), x, st, L, MvE.ev.h_part(x, st, L, rs, fs, chs, hH)), hm)
      +hgt = RD.dec.fix_own_gt_im(x, st, c, hfix, hown)
      +hle = cd.ref_le_im(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, k, hat)
      +hll = MvC.cl.u32_lt_le(Hp.Cx.im(x), c, Hp.Cx.im(x), hgt, hle)
      K.bool.tf2({Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}, U32.is_eq(Hp.Cx.im(x), Hp.Cx.im(x)),
        MvC.cl.u32_eq_refl(Hp.Cx.im(x)), MvC.cl.u32_ne_of_lt(Hp.Cx.im(x), Hp.Cx.im(x), hll)),
    +hi => hi)

# Section: the image keeps field 3 of its cells
# ---------------------------------------------

def cd.tbl_at(+n: Nat, +start: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree.tbl(n, start, m, m2) == True{} : Bool},
  +hle: N.Le(U32.to_nat(start), U32.to_nat(c)),
  +hlt: N.Le(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), n))) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  match n:
    case 0n:
      +h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c), hlt,
        N.le_rw_l(U32.to_nat(start), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c),
          Equal.sym(Nat, Nat.add(U32.to_nat(start), 0n), U32.to_nat(start), N.add_zero(U32.to_nat(start))), hle))
      Empty.absurd({Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}, N.not_succ_le(U32.to_nat(c), h1))
    case 1n+j:
      +A1 = U32.is_eq(Hp.Fd(1n, m2, start), Hp.Fd(1n, m, start)) && U32.is_eq(Hp.Fd(2n, m2, start), Hp.Fd(2n, m, start))
      +A3 = U32.is_eq(Hp.Fd(3n, m2, start), Hp.Fd(3n, m, start))
      +hs = K.bool.and_r(A1, A3, K.bool.and_l(A1 && A3, I.ImgOK.agree.tbl(j, U32.inc(start), m, m2), ha))
      +hr = K.bool.and_r(A1 && A3, I.ImgOK.agree.tbl(j, U32.inc(start), m, m2), ha)
      K.bool.case(U32.is_eq(start, c), {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32},
        heq => (
          %Ret.rt.u.u32_eq_ok(start, c, heq) : {Hp.Fd(3n, m2, _) == Hp.Fd(3n, m, _) : U32}
          MvC.cl.u32_eq_ok(Hp.Fd(3n, m2, start), Hp.Fd(3n, m, start), hs)),
        hne => (
          +hne_n = K.bool.case(Nat.is_eq(U32.to_nat(start), U32.to_nat(c)), {Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool},
            ht => (
              +eu = Ret.rt.u.u32_eq_of_nat_eq(start, c, K.nat.is_eq_ok(U32.to_nat(start), U32.to_nat(c), ht))
              K.bool.tf2({Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool}, U32.is_eq(start, c),
                (%eu : {U32.is_eq(start, _) == True{} : Bool}; Ret.rt.u.u32_eq_refl(start)), hne)),
            hf => hf)
          +hst_lt = Ret.rt.u.nat_le_succ_of_lt(U32.to_nat(start), U32.to_nat(c),
            Ret.rt.u.nat_lt_of_le_ne(U32.to_nat(start), U32.to_nat(c), Ret.rt.u.fromT(Nat.is_le(U32.to_nat(start), U32.to_nat(c)), hle), hne_n))
          +einc = Ret.rt.u.u32_inc_nat_lt(start, c, hst_lt)
          +hle2 = N.le_rw_l(1n+U32.to_nat(start), U32.to_nat(U32.inc(start)), U32.to_nat(c),
            Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc), hst_lt)
          +hlt2 = N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 1n+j), Nat.add(U32.to_nat(U32.inc(start)), j),
            Equal.trans(Nat, Nat.add(U32.to_nat(start), 1n+j), 1n+Nat.add(U32.to_nat(start), j), Nat.add(U32.to_nat(U32.inc(start)), j),
              N.add_succ_r(U32.to_nat(start), j),
              Equal.cong(Nat, Nat, z => Nat.add(z, j), 1n+U32.to_nat(start), U32.to_nat(U32.inc(start)),
                Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc))), hlt)
          cd.tbl_at(j, U32.inc(start), m, m2, c, hr, hle2, hlt2)))

# a cell 1 to im keeps its field 3 where the image agrees
def cd.agree_f3(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  +h307_n = Z.le.of(307, Hp.Cx.im(x), h307)
  +P1 = I.ImgOK.agree.go(282n, 1, m, m2)
  +P2 = I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2)
  +P3 = I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2)
  +hbody = Ret.rt.u.or_elim(U32.is_lt(Hp.Cx.im(x), 307), P1 && P2 && P3, {P1 && P2 && P3 == True{} : Bool}, I.ImgOK.agree.unf(x, m, m2, ha),
    hlt => Empty.absurd({P1 && P2 && P3 == True{} : Bool},
      N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), 307n, U32.to_nat(Hp.Cx.im(x)),
        Z.lt.of(Hp.Cx.im(x), 307, hlt), h307_n))),
    hr => hr)
  +hg1 = K.bool.and_l(P1, P2, K.bool.and_l(P1 && P2, P3, hbody))
  +hg2 = K.bool.and_r(P1, P2, K.bool.and_l(P1 && P2, P3, hbody))
  +hg3 = K.bool.and_r(P1 && P2, P3, hbody)
  K.bool.case(U32.is_le(c, 282), {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32},
    +hlo => HpV.agree.same.f3(m, m2, c,
      Ret.rt.u.imgok_agree_go_at(282n, 1, m, m2, c, hg1, Z.nz.of(c, hnz), Z.le.of(c, 282, hlo))),
    +hnlo => K.bool.case(U32.is_le(c, 307), {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32},
      +htb => cd.tbl_at(25n, Mc.I.table(), m, m2, c, hg2, HpC.cnt.u32.not_le_gt(c, 282, hnlo), Z.le.of(c, 307, htb)),
      +hhi =>
        +h1 = HpC.cnt.u32.not_le_gt(c, 307, hhi)
        +h2 = Z.le.of(c, Hp.Cx.im(x), hle)
        +esum = Equal.trans(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
          1n+Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)),
          {==},
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), U32.to_nat(Hp.Cx.im(x)),
            Equal.trans(Nat, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
              Nat.add(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), 307n), U32.to_nat(Hp.Cx.im(x)),
              Z.add.comm(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), Z.sub.add(U32.to_nat(Hp.Cx.im(x)), 307n, h307_n))))
        +hlt = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x)), Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
          Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)), esum), h2)
        HpV.agree.same.f3(m, m2, c, Ret.rt.u.imgok_agree_go_at(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2, c, hg3, h1, hlt))))

# Section: one inc of the dispatch block, on the heap
# ---------------------------------------------------

# an inc of a held cell: it becomes the last root
def cd.inc_held(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +rest: Cr.Cir.Stmt, +u: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +x: Hp.Cx, +L: List<&2, U32>, +P: List<&2, Hp.Rt>, +rx: Hp.Rt, +ry: Hp.Rt, +fs: List<&2, A.AF>,
  +c: U32, +t: Bk.Term, +S: Nat,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +hs: {Hp.H(x, u, L, Con{rx, Con{ry, P}}, fs, []) && Nat.is_le(R.Stat(u), S) == True{} : Bool},
  +hn: {Hp.V.Held(x, u, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(u)), Lg.St.cells(u), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(u)), Lg.St.cells(u), c), x, u, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, Con{rx, Con{ry, P}}), 64n) == True{} : Bool},
  k: @+hH: {Hp.H(x, MvE.ev.inc_st(u, c), L, Con{rx, Con{ry, List.append(&2, Hp.Rt, P, [Hp.Rt{c, 0n, t}])}}, fs, []) &&
    Nat.is_le(R.Stat(MvE.ev.inc_st(u, c)), S) == True{} : Bool} -> Lg.Tot.with(funcs, rest, MvE.ev.inc_st(u, c), b, Q, H)) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Mc.M.inc(r), rest}, u, b, Q, H):
  +rs = {Con{rx, Con{ry, P}} : List<&2, Hp.Rt>}
  +u2 = MvE.ev.inc_st(u, c)
  +hH = K.bool.and_l(Hp.H(x, u, L, rs, fs, []), Nat.is_le(R.Stat(u), S), hs)
  +hS = K.bool.and_r(Hp.H(x, u, L, rs, fs, []), Nat.is_le(R.Stat(u), S), hs)
  +he = MvE.ev.inc_exact(x, u, L, rs, fs, [], r, c, 0n, t, hH, hr, hn, hb)
  +h1 = K.bool.and_l(Hp.H(x, u2, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, []), Nat.is_le(R.Stat(u2), R.Stat(u)), he)
  +hst = K.bool.and_r(Hp.H(x, u2, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, []), Nat.is_le(R.Stat(u2), R.Stat(u)), he)
  +h2 = cd.rot(rs, x, u2, L, [], Hp.Rt{c, 0n, t}, fs, [], h1)
  +hin = K.bool.and_l(Hp.V.in(x, u, L, c), Hp.V.is(Hp.V.at(x, u, c, 0n), t),
    K.bool.and_l(Hp.V.Held(x, u, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(u)), Lg.St.cells(u), c, 0n),
      K.bool.and_l(Hp.V.Held(x, u, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(u)), Lg.St.cells(u), c, 0n),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(u)), Lg.St.cells(u), c), x, u, L), hn)))
  +hcell = MvE.ev.in_is_cell(x, u, L, rs, fs, [], c, hH, hin)
  cd.tot_seq_inc(funcs, r, rest, u, b, Q, H, c, hr, K.bool.or_r(U32.is_zero(c), Lg.St.is_cell(u, c), hcell),
    k(K.bool.and_i(Hp.H(x, u2, L, Con{rx, Con{ry, List.append(&2, Hp.Rt, P, [Hp.Rt{c, 0n, t}])}}, fs, []), Nat.is_le(R.Stat(u2), S),
      h2, MvC.cl.le_trans(R.Stat(u2), R.Stat(u), S, hst, hS))))

# an inc of a zero register
def cd.inc_zero(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +rest: Cr.Cir.Stmt, +u: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +x: Hp.Cx, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +c: U32, +S: Nat,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +ez: {U32.is_zero(c) == True{} : Bool},
  +hs: {Hp.H(x, u, L, rs, fs, []) && Nat.is_le(R.Stat(u), S) == True{} : Bool},
  k: @+hH: {Hp.H(x, MvE.ev.inc_st(u, c), L, rs, fs, []) && Nat.is_le(R.Stat(MvE.ev.inc_st(u, c)), S) == True{} : Bool} ->
    Lg.Tot.with(funcs, rest, MvE.ev.inc_st(u, c), b, Q, H)) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Mc.M.inc(r), rest}, u, b, Q, H):
  +hs2 = {(%Equal.sym(Cr.Cir.State, MvE.ev.inc_st(u, c), u, cd.inc_z(u, c, ez)) :
    {Hp.H(x, _, L, rs, fs, []) && Nat.is_le(R.Stat(_), S) == True{} : Bool}; hs) :
    {Hp.H(x, MvE.ev.inc_st(u, c), L, rs, fs, []) && Nat.is_le(R.Stat(MvE.ev.inc_st(u, c)), S) == True{} : Bool}}
  cd.tot_seq_inc(funcs, r, rest, u, b, Q, H, c, hr, K.bool.or_l(U32.is_zero(c), Lg.St.is_cell(u, c), ez), k(hs2))

# the arguments' roots at one state, at another with the same dispatch registers
def cd.dreg_eq(+i: Nat, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +e0: {Lg.St.reg(s2, Mc.R.cs()) == Lg.St.reg(s1, Mc.R.cs()) : U32},
  +e1: {Lg.St.reg(s2, Mc.R.csrc()) == Lg.St.reg(s1, Mc.R.csrc()) : U32},
  +e2: {Lg.St.reg(s2, Mc.R.cnew()) == Lg.St.reg(s1, Mc.R.cnew()) : U32},
  +e3: {Lg.St.reg(s2, Mc.R.cj()) == Lg.St.reg(s1, Mc.R.cj()) : U32}) ->
  {Lg.St.reg(s2, Mv.Disp.reg(i)) == Lg.St.reg(s1, Mv.Disp.reg(i)) : U32}:
  match i:
    case 0n:
      e0
    case 1n:
      e1
    case 2n:
      e2
    case 3n+_:
      e3

def cd.rts_eq(ys: List<&2, A.Ag>, +i: Nat, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +e0: {Lg.St.reg(s2, Mc.R.cs()) == Lg.St.reg(s1, Mc.R.cs()) : U32},
  +e1: {Lg.St.reg(s2, Mc.R.csrc()) == Lg.St.reg(s1, Mc.R.csrc()) : U32},
  +e2: {Lg.St.reg(s2, Mc.R.cnew()) == Lg.St.reg(s1, Mc.R.cnew()) : U32},
  +e3: {Lg.St.reg(s2, Mc.R.cj()) == Lg.St.reg(s1, Mc.R.cj()) : U32}) ->
  {Mv.Disp.rts(s2, ys, i) == Mv.Disp.rts(s1, ys, i) : List<&2, Hp.Rt>}:
  match ys:
    case Nil{}:
      {==}
    case Con{A.Ag{_, _, +t}, rest}:
      +er = cd.dreg_eq(i, s1, s2, e0, e1, e2, e3)
      +et = cd.rts_eq(rest, 1n+i, s1, s2, e0, e1, e2, e3)
      %Equal.sym(U32, Lg.St.reg(s2, Mv.Disp.reg(i)), Lg.St.reg(s1, Mv.Disp.reg(i)), er) : {Con{Hp.Rt{_, 0n, t}, Mv.Disp.rts(s2, rest, 1n+i)} == Con{Hp.Rt{Lg.St.reg(s1, Mv.Disp.reg(i)), 0n, t}, Mv.Disp.rts(s1, rest, 1n+i)} : List<&2, Hp.Rt>}
      %Equal.sym(List<&2, Hp.Rt>, Mv.Disp.rts(s2, rest, 1n+i), Mv.Disp.rts(s1, rest, 1n+i), et) : {Con{Hp.Rt{Lg.St.reg(s1, Mv.Disp.reg(i)), 0n, t}, _} == Con{Hp.Rt{Lg.St.reg(s1, Mv.Disp.reg(i)), 0n, t}, Mv.Disp.rts(s1, rest, 1n+i)} : List<&2, Hp.Rt>}
      {==}

# the post of R.dec.spec, as one Bool
def cd.DP(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>) -> Bool:
  Hp.H(x, st2, L2, rs, fs, []) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2))

def cd.dp(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>) -> Cr.Cir.State -> Type:
  st2 => &L2:List<&2, U32> -> {cd.DP(x, st, st2, L, L2, rs, fs) == True{} : Bool}

def cd.dp_H(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +h: {cd.DP(x, st, st2, L, L2, rs, fs) == True{} : Bool}) ->
  {Hp.H(x, st2, L2, rs, fs, []) == True{} : Bool}:
  +p1 = Hp.H(x, st2, L2, rs, fs, [])
  +p2 = R.Kept(st, st2, L2, [])
  +p3 = R.Shrunk(L2, L)
  +p4 = U32.is_eq(Lg.St.next(st2), Lg.St.next(st))
  +p5 = Nat.is_le(R.Stat(st2), R.Stat(st))
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), h)
  K.bool.and_l(p1, p2, K.bool.and_l(p1 && p2, p3, K.bool.and_l(p1 && p2 && p3, p4, K.bool.and_l(p1 && p2 && p3 && p4, p5, h5))))

def cd.dp_same(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +h: {cd.DP(x, st, st2, L, L2, rs, fs) == True{} : Bool}) ->
  {R.Same(st, st2, []) == True{} : Bool}:
  +p1 = Hp.H(x, st2, L2, rs, fs, [])
  +p2 = R.Kept(st, st2, L2, [])
  +p3 = R.Shrunk(L2, L)
  +p4 = U32.is_eq(Lg.St.next(st2), Lg.St.next(st))
  +p5 = Nat.is_le(R.Stat(st2), R.Stat(st))
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), h)
  +h2 = K.bool.and_l(p1 && p2, p3, K.bool.and_l(p1 && p2 && p3, p4, K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)))
  K.bool.and_r(Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, []), K.bool.and_r(p1, p2, h2))

def cd.dp_len(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +h: {cd.DP(x, st, st2, L, L2, rs, fs) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) == True{} : Bool}:
  +p1 = Hp.H(x, st2, L2, rs, fs, [])
  +p2 = R.Kept(st, st2, L2, [])
  +p3 = R.Shrunk(L2, L)
  +p4 = U32.is_eq(Lg.St.next(st2), Lg.St.next(st))
  +p5 = Nat.is_le(R.Stat(st2), R.Stat(st))
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), h)
  +h3 = K.bool.and_l(p1 && p2 && p3, p4, K.bool.and_l(p1 && p2 && p3 && p4, p5, h5))
  K.bool.and_r(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), K.bool.and_r(p1 && p2, p3, h3))

def cd.dp_next(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +h: {cd.DP(x, st, st2, L, L2, rs, fs) == True{} : Bool}) ->
  {Lg.St.next(st2) == Lg.St.next(st) : U32}:
  +p1 = Hp.H(x, st2, L2, rs, fs, [])
  +p2 = R.Kept(st, st2, L2, [])
  +p3 = R.Shrunk(L2, L)
  +p4 = U32.is_eq(Lg.St.next(st2), Lg.St.next(st))
  +p5 = Nat.is_le(R.Stat(st2), R.Stat(st))
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), h)
  MvC.cl.u32_eq_ok(Lg.St.next(st2), Lg.St.next(st), K.bool.and_r(p1 && p2 && p3, p4, K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)))

def cd.dp_stat(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +h: {cd.DP(x, st, st2, L, L2, rs, fs) == True{} : Bool}) ->
  {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool}:
  +p1 = Hp.H(x, st2, L2, rs, fs, [])
  +p2 = R.Kept(st, st2, L2, [])
  +p3 = R.Shrunk(L2, L)
  +p4 = U32.is_eq(Lg.St.next(st2), Lg.St.next(st))
  +p5 = Nat.is_le(R.Stat(st2), R.Stat(st))
  K.bool.and_r(p1 && p2 && p3 && p4, p5,
    K.bool.and_l(p1 && p2 && p3 && p4 && p5, I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), h))

def cd.dp_img(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +h: {cd.DP(x, st, st2, L, L2, rs, fs) == True{} : Bool}) ->
  {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}:
  +p1 = Hp.H(x, st2, L2, rs, fs, [])
  +p2 = R.Kept(st, st2, L2, [])
  +p3 = R.Shrunk(L2, L)
  +p4 = U32.is_eq(Lg.St.next(st2), Lg.St.next(st))
  +p5 = Nat.is_le(R.Stat(st2), R.Stat(st))
  K.bool.and_r(p1 && p2 && p3 && p4 && p5, I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), h)

# a register r, not wt, from the state after the incs (cd.st(s, 4n)) to
# u6 (after the set of wt and a dec), then to u7 (a second dec)
def cd.rg6(+s: Cr.Cir.State, +u6: Cr.Cir.State, +v: U32, +r: Nat,
  +lt: {Nat.is_lt(Mc.R.wt(), Lg.St.nregs(cd.st(s, 4n))) == True{} : Bool},
  +hs6: {R.Same(Lg.St.set(cd.st(s, 4n), Mc.R.wt(), v), u6, []) == True{} : Bool},
  +hne: {Nat.is_eq(Mc.R.wt(), r) == False{} : Bool}) ->
  {Lg.Reg(u6, r) == Lg.Reg(s, r) : Maybe<&2, U32>}:
  +u4 = cd.st(s, 4n)
  +u5 = Lg.St.set(u4, Mc.R.wt(), v)
  Equal.trans(Maybe<&2, U32>, Lg.Reg(u6, r), Lg.Reg(u5, r), Lg.Reg(s, r), MvC.cl.same_reg(u5, u6, [], r, hs6, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(u5, r), Lg.Reg(u4, r), Lg.Reg(s, r), MvC.cl.reg_set_ne(u4, Mc.R.wt(), v, r, lt, hne),
      cd.st_reg(s, 4n, r)))

def cd.rg(+s: Cr.Cir.State, +u6: Cr.Cir.State, +u7: Cr.Cir.State, +v: U32, +r: Nat,
  +lt: {Nat.is_lt(Mc.R.wt(), Lg.St.nregs(cd.st(s, 4n))) == True{} : Bool},
  +hs6: {R.Same(Lg.St.set(cd.st(s, 4n), Mc.R.wt(), v), u6, []) == True{} : Bool},
  +hs7: {R.Same(u6, u7, []) == True{} : Bool},
  +hne: {Nat.is_eq(Mc.R.wt(), r) == False{} : Bool}) ->
  {Lg.Reg(u7, r) == Lg.Reg(s, r) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(u7, r), Lg.Reg(u6, r), Lg.Reg(s, r), MvC.cl.same_reg(u6, u7, [], r, hs7, {==}),
    cd.rg6(s, u6, v, r, lt, hs6, hne))

def cd.srg(+s: Cr.Cir.State, +u6: Cr.Cir.State, +u7: Cr.Cir.State, +v: U32, +r: Nat,
  +lt: {Nat.is_lt(Mc.R.wt(), Lg.St.nregs(cd.st(s, 4n))) == True{} : Bool},
  +hs6: {R.Same(Lg.St.set(cd.st(s, 4n), Mc.R.wt(), v), u6, []) == True{} : Bool},
  +hs7: {R.Same(u6, u7, []) == True{} : Bool},
  +hne: {Nat.is_eq(Mc.R.wt(), r) == False{} : Bool}) ->
  {Lg.St.reg(u7, r) == Lg.St.reg(s, r) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(u7, r), Lg.Reg(s, r),
    cd.rg(s, u6, u7, v, r, lt, hs6, hs7, hne))

def cd.first_end(+s: Cr.Cir.State, +u6: Cr.Cir.State, +u7: Cr.Cir.State, +v: U32,
  +hs6: {R.Same(Lg.St.set(cd.st(s, 4n), Mc.R.wt(), v), u6, []) == True{} : Bool},
  +hs7: {R.Same(u6, u7, []) == True{} : Bool}) ->
  {Lg.St.first(u7) == Lg.St.first(s) : U32}:
  +u4 = cd.st(s, 4n)
  +u5 = Lg.St.set(u4, Mc.R.wt(), v)
  Equal.trans(U32, Lg.St.first(u7), Lg.St.first(u6), Lg.St.first(s), MvC.cl.same_first(u6, u7, [], hs7),
    Equal.trans(U32, Lg.St.first(u6), Lg.St.first(u5), Lg.St.first(s), MvC.cl.same_first(u5, u6, [], hs6),
      Equal.trans(U32, Lg.St.first(u5), Lg.St.first(u4), Lg.St.first(s), MvC.cl.st_first_set(u4, Mc.R.wt(), v),
        cd.st_first(s, 4n))))

def cd.next_end(+s: Cr.Cir.State, +u6: Cr.Cir.State, +u7: Cr.Cir.State, +v: U32,
  +e6: {Lg.St.next(u6) == Lg.St.next(Lg.St.set(cd.st(s, 4n), Mc.R.wt(), v)) : U32},
  +e7: {Lg.St.next(u7) == Lg.St.next(u6) : U32}) ->
  {Lg.St.next(u7) == Lg.St.next(s) : U32}:
  +u4 = cd.st(s, 4n)
  +u5 = Lg.St.set(u4, Mc.R.wt(), v)
  Equal.trans(U32, Lg.St.next(u7), Lg.St.next(u6), Lg.St.next(s), e7,
    Equal.trans(U32, Lg.St.next(u6), Lg.St.next(u5), Lg.St.next(s), e6,
      Equal.trans(U32, Lg.St.next(u5), Lg.St.next(u4), Lg.St.next(s), Lg.next.set(u4, Mc.R.wt(), v),
        cd.st_next(s, 4n))))

def cd.stat_end(+s: Cr.Cir.State, +u6: Cr.Cir.State, +u7: Cr.Cir.State, +v: U32, +S: Nat,
  +h4: {Nat.is_le(R.Stat(cd.st(s, 4n)), S) == True{} : Bool},
  +h6: {Nat.is_le(R.Stat(u6), R.Stat(Lg.St.set(cd.st(s, 4n), Mc.R.wt(), v))) == True{} : Bool},
  +h7: {Nat.is_le(R.Stat(u7), R.Stat(u6)) == True{} : Bool}) ->
  {Nat.is_le(R.Stat(u7), S) == True{} : Bool}:
  +u4 = cd.st(s, 4n)
  +u5 = Lg.St.set(u4, Mc.R.wt(), v)
  +h6b = {(%MvC.cl.st_stat_set(u4, Mc.R.wt(), v) : {Nat.is_le(R.Stat(u6), _) == True{} : Bool}; h6) :
    {Nat.is_le(R.Stat(u6), R.Stat(u4)) == True{} : Bool}}
  MvC.cl.le_trans(R.Stat(u7), R.Stat(u6), S, h7, MvC.cl.le_trans(R.Stat(u6), R.Stat(u4), S, h6b, h4))

def cd.fd3_end(+x: Hp.Cx, +s: Cr.Cir.State, +u6: Cr.Cir.State, +u7: Cr.Cir.State, +v: U32, +c: U32,
  +ha6: {I.ImgOK.agree(x, Lg.St.cells(Lg.St.set(cd.st(s, 4n), Mc.R.wt(), v)), Lg.St.cells(u6)) == True{} : Bool},
  +ha7: {I.ImgOK.agree(x, Lg.St.cells(u6), Lg.St.cells(u7)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}) ->
  {Hp.Fd(3n, Lg.St.cells(u7), c) == Hp.Fd(3n, Lg.St.cells(s), c) : U32}:
  +u4 = cd.st(s, 4n)
  +u5 = Lg.St.set(u4, Mc.R.wt(), v)
  Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(u7), c), Hp.Fd(3n, Lg.St.cells(u6), c), Hp.Fd(3n, Lg.St.cells(s), c),
    cd.agree_f3(x, Lg.St.cells(u6), Lg.St.cells(u7), c, ha7, h307, hnz, hle),
    Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(u6), c), Hp.Fd(3n, Lg.St.cells(u5), c), Hp.Fd(3n, Lg.St.cells(s), c),
      cd.agree_f3(x, Lg.St.cells(u5), Lg.St.cells(u6), c, ha6, h307, hnz, hle),
      Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(u5), c), Hp.Fd(3n, Lg.St.cells(u4), c), Hp.Fd(3n, Lg.St.cells(s), c),
        Equal.cong(Cr.Cir.Cells, U32, m => Hp.Fd(3n, m, c), Lg.St.cells(u5), Lg.St.cells(u4), Lg.cells.set(u4, Mc.R.wt(), v)),
        cd.st_fd3(s, 4n, c))))

def cd.u32_eq_of(+a: U32, +b: U32, +e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %e : {U32.is_eq(a, _) == True{} : Bool}
  MvC.cl.u32_eq_refl(a)

# Disp.at, with the meta cell's field 3 given by an equal one
def cd.at_build(+x: Hp.Cx, +sd: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>,
  +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +cm: U32, +cm0: U32, +ecm: {cm0 == cm : U32},
  +hH: {Hp.H(x, sd, L, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, []) == True{} : Bool},
  +ht1: {Lg.St.reg(sd, Mc.R.t1()) == Mv.Disp.id(cm0) : U32},
  +hne: {U32.is_ne(Mv.Disp.id(cm0), 0) == True{} : Bool},
  +har: {U32.is_eq(Mv.Disp.cd(g, 1), Mv.Disp.ar(cm0)) == True{} : Bool},
  +hqm: {U32.is_eq(Mv.Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), Mv.Disp.qm(cm0)) == True{} : Bool},
  +hlen: {Nat.is_le(List.length(&2, A.Ag, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])), 4n) == True{} : Bool}) ->
  {Mv.Disp.at(x, sd, L, fs, q, g, a, cm) == True{} : Bool}:
  %ecm : {Mv.Disp.at(x, sd, L, fs, q, g, a, _) == True{} : Bool}
  +ys = A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])
  +p1 = Hp.H(x, sd, L, Mv.Disp.rts(sd, ys, 0n), fs, [])
  +p2 = U32.is_eq(Lg.St.reg(sd, Mc.R.t1()), Mv.Disp.id(cm0))
  +p3 = U32.is_ne(Mv.Disp.id(cm0), 0)
  +p4 = U32.is_eq(Mv.Disp.cd(g, 1), Mv.Disp.ar(cm0))
  +p5 = U32.is_eq(Mv.Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), Mv.Disp.qm(cm0))
  +p6 = Nat.is_le(List.length(&2, A.Ag, ys), 4n)
  K.bool.and_i(p1 && p2 && p3 && p4 && p5, p6,
    K.bool.and_i(p1 && p2 && p3 && p4, p5,
      K.bool.and_i(p1 && p2 && p3, p4,
        K.bool.and_i(p1 && p2, p3,
          K.bool.and_i(p1, p2, hH, cd.u32_eq_of(Lg.St.reg(sd, Mc.R.t1()), Mv.Disp.id(cm0), ht1)),
          hne), har), hqm), hlen)
