import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Ss
import ../../Solver/spec.bend as Sv
import ../../Compiler/Prims/proofs/kit.bend as Np
import ../rewrites.bend as Rw
import ./typed_data.bend as TD
import ./run_live.bend as RL
import ./run_type.bend as RT
import ./run_type_gen.bend as RG
import ./run_type_conv.bend as RC
import ./run_value_form.bend as VF
import ./run_rewrite.bend as RW
import ./swap_walk.bend as SW
import ./swap_back.bend as SB
import ./swap_run.bend as SN
import ./swap_rule.bend as SR
import ./meta_conv.bend as MC
import ./quans.bend as QN
import ./swap_program.bend as SG

# What a session gives, with swapped calls
# ========================================

# Pairs that convert
# ------------------

# the value w converts with the pair of a and b, at the type T: it is a pair, of the same types
type Two<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -w: Bk.Term, -T: Bk.Term> is Data:
  Two{d: Bk.Term, e: Bk.Term, D: Bk.Term, B: Bk.Term, ew: {w == Bk.Term.Tup{Bk.Quan.Q1{}, d, e} : Bk.Term}, vd: {Ev.Eval.vals(ds, d, False{}) == True{} : Bool}, ve: {Ev.Eval.vals(ds, e, False{}) == True{} : Bool}, cd: TD.ConvD<ds, d, a>, ce: TD.ConvD<ds, e, b>, pa: TD.TypedD<ds, Nil{}, a, D>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, pd: TD.TypedD<ds, Nil{}, d, D>, pe: TD.TypedD<ds, Nil{}, e, Ev.Term.inst(B, a)>, cT: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, D, B}>}

def two.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -r: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +w: Bk.Term, +T: Bk.Term, +d: Bk.Term, +e: Bk.Term, +D: Bk.Term, +B: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, D>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, cT: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, D, B}>, +vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +ew: {w == Bk.Term.Tup{r, d, e} : Bk.Term}, x: RW.Parts<ds, d, e, D, B>, y: RW.SameTup<ds, r, d, e, Bk.Quan.Q1{}, a, b>) -> Two<ds, a, b, w, T>:
  match x y:
    case RW.Parts{pd, pe} RW.SameTup{+eq, +cd, ce}:
      +e1 = {(%eq : {w == Bk.Term.Tup{_, d, e} : Bk.Term}; ew) : {w == Bk.Term.Tup{Bk.Quan.Q1{}, d, e} : Bk.Term}}
      +v1 = {(%e1 : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; vw) : {Ev.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, d, e}, False{}) == True{} : Bool}}
      Two{d, e, D, B, e1, K.and.l(Ev.Eval.vals(ds, d, False{}), Ev.Eval.vals(ds, e, False{}), v1), K.and.r(Ev.Eval.vals(ds, d, False{}), Ev.Eval.vals(ds, e, False{}), v1), cd, ce, pa, pb, pd,
        RW.at_conv(ds, e, Ev.Term.inst(B, d), Ev.Term.inst(B, a), pe, RT.conv_inst(ds, B, d, a, cd)), cT}

def two.is(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +a: Bk.Term, +b: Bk.Term, +w: Bk.Term, +T: Bk.Term, +D: Bk.Term, +B: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, D>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, +cT: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, D, B}>, pw: TD.TypedD<ds, Nil{}, w, T>, +vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, c: TD.ConvD<ds, w, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}>, y: VF.IsTup<w>) -> Two<ds, a, b, w, T>:
  match y:
    case VF.IsTup{+r, +d, +e, +ew}:
      two.of(ds, book, live, r, a, b, w, T, d, e, D, B, pa, pb, cT, vw, ew,
        RW.parts(ds, r, d, e, T, Bk.Quan.Q1{}, D, B, cT, RW.tup_at(ds, T, r, d, e, RG.gen(ds, Nil{}, Bk.Term.Tup{r, d, e}, T, (%ew : TD.TypedD<ds, Nil{}, _, T>; pw), T, {==}))),
        RW.same_tup(ds, r, d, e, Bk.Quan.Q1{}, a, b, (%ew : TD.ConvD<ds, _, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}>; c)))

def two.at(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +a: Bk.Term, +b: Bk.Term, +w: Bk.Term, +T: Bk.Term, +pw: TD.TypedD<ds, Nil{}, w, T>, +vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, c: TD.ConvD<ds, w, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}>, y: RW.TupAt<ds, Bk.Quan.Q1{}, a, b, T>) -> Two<ds, a, b, w, T>:
  match y:
    case RW.TupAt{+D, +B, pa, pb, +cT}:
      two.is(ds, book, live, a, b, w, T, D, B, pa, pb, cT, pw, vw, c, VF.is_tup(ds, book, live, w, Bk.Quan.Q1{}, D, B, RW.at_conv(ds, w, T, Bk.Term.Sig{Bk.Quan.Q1{}, D, B}, pw, cT), vw))

def two(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +a: Bk.Term, +b: Bk.Term, +w: Bk.Term, +T: Bk.Term, pv: TD.TypedD<ds, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, T>, +pw: TD.TypedD<ds, Nil{}, w, T>, +vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, c: TD.ConvD<ds, w, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}>) -> Two<ds, a, b, w, T>:
  two.at(ds, book, live, a, b, w, T, pw, vw, c, RW.tup_at(ds, T, Bk.Quan.Q1{}, a, b, RG.gen(ds, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, T, pv, T, {==})))

# Requests that convert
# ---------------------

# the type T of a turn that asks: its request has the type R, and it hands on an H
type Asked<-ds: List<&2, Bk.Def>, -T: Bk.Term, -rq: Bk.Term, -H: Bk.Term> is Data:
  Asked{A: Bk.Term, B: Bk.Term, R: Bk.Term, C: Bk.Term, E: Bk.Term, pd: TD.TypedD<ds, Nil{}, Bk.Term.Lab{Ss.Session.name.do()}, A>, cT: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, cB: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{Ss.Session.name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, R, C}>, cC: TD.ConvD<ds, Ev.Term.inst(C, rq), Bk.Term.Sig{Bk.Quan.Q1{}, H, E}>}

# the value w converts with the turn that asks for rq and hands on k: it asks too
type Asks<-ds: List<&2, Bk.Def>, -T: Bk.Term, -rq: Bk.Term, -k: Bk.Term, -w: Bk.Term> is Data:
  Asks{rq2: Bk.Term, k2: Bk.Term, R: Bk.Term, H: Bk.Term, ew: {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, k2, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, cr: TD.ConvD<ds, rq2, rq>, pr: TD.TypedD<ds, Nil{}, rq, R>, pr2: TD.TypedD<ds, Nil{}, rq2, R>, vr2: {Ev.Eval.vals(ds, rq2, False{}) == True{} : Bool}, ck: TD.ConvD<ds, k2, k>, pk: TD.TypedD<ds, Nil{}, k, H>, pk2: TD.TypedD<ds, Nil{}, k2, H>, t: Asked<ds, T, rq, H>}

def join(-w: Bk.Term, -w1: Bk.Term, -w2: Bk.Term, -d: Bk.Term, +r: Bk.Term, +k: Bk.Term, -u: Bk.Term, e1: {w == Bk.Term.Tup{Bk.Quan.Q1{}, d, w1} : Bk.Term}, ed: {d == Bk.Term.Lab{Ss.Session.name.do()} : Bk.Term}, e2: {w1 == Bk.Term.Tup{Bk.Quan.Q1{}, r, w2} : Bk.Term}, e3: {w2 == Bk.Term.Tup{Bk.Quan.Q1{}, k, u} : Bk.Term}, eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}) -> {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  %eu : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Tup{Bk.Quan.Q1{}, k, _}}} : Bk.Term}
  %e3 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, _}} : Bk.Term}
  %e2 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, _} : Bk.Term}
  %ed : {w == Bk.Term.Tup{Bk.Quan.Q1{}, _, w1} : Bk.Term}
  e1

def asks.third(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -T: Bk.Term, -rq: Bk.Term, +k: Bk.Term, -w: Bk.Term, +d: Bk.Term, -w1: Bk.Term, +A: Bk.Term, +B: Bk.Term, e1: {w == Bk.Term.Tup{Bk.Quan.Q1{}, d, w1} : Bk.Term}, ed: {d == Bk.Term.Lab{Ss.Session.name.do()} : Bk.Term}, pd: TD.TypedD<ds, Nil{}, Bk.Term.Lab{Ss.Session.name.do()}, A>, cT: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>,
    +rq2: Bk.Term, -w2: Bk.Term, +R: Bk.Term, +C: Bk.Term, e2: {w1 == Bk.Term.Tup{Bk.Quan.Q1{}, rq2, w2} : Bk.Term}, vr2: {Ev.Eval.vals(ds, rq2, False{}) == True{} : Bool}, cr: TD.ConvD<ds, rq2, rq>, pr: TD.TypedD<ds, Nil{}, rq, R>, pr2: TD.TypedD<ds, Nil{}, rq2, R>, cB: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{Ss.Session.name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, R, C}>, x: Two<ds, k, Bk.Term.Lab{Pg.Program.name.unit()}, w2, Ev.Term.inst(C, rq)>) -> Asks<ds, T, rq, k, w>:
  match x:
    case Two{+k2, +u, +H, +E, e3, _, vu, ck, cu, pk, pu, pk2, pu2, cC}:
      Asks{rq2, k2, R, H, join(w, w1, w2, d, rq2, k2, u, e1, ed, e2, e3, RW.canon(Bk.Term.Lab{Pg.Program.name.unit()}, ds, book, live, {==})(u, Ev.Term.inst(E, k), pu, pu2, vu, cu)), cr, pr, pr2, vr2, ck, pk, pk2, Asked{A, B, R, C, E, pd, cT, cB, cC}}

def asks.second(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -T: Bk.Term, +rq: Bk.Term, +k: Bk.Term, -w: Bk.Term, +d: Bk.Term, -w1: Bk.Term, +A: Bk.Term, +B: Bk.Term, e1: {w == Bk.Term.Tup{Bk.Quan.Q1{}, d, w1} : Bk.Term}, ed: {d == Bk.Term.Lab{Ss.Session.name.do()} : Bk.Term}, pd: TD.TypedD<ds, Nil{}, Bk.Term.Lab{Ss.Session.name.do()}, A>, cT: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, x: Two<ds, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}, w1, Ev.Term.inst(B, Bk.Term.Lab{Ss.Session.name.do()})>) -> Asks<ds, T, rq, k, w>:
  match x:
    case Two{+rq2, +w2, +R, +C, e2, vr2, ve, cr, ce, pr, pb, pr2, pe, cB}:
      asks.third(ds, book, live, T, rq, k, w, d, w1, A, B, e1, ed, pd, cT, rq2, w2, R, C, e2, vr2, cr, pr, pr2, cB, two(ds, book, live, k, Bk.Term.Lab{Pg.Program.name.unit()}, w2, Ev.Term.inst(C, rq), pb, pe, ve, ce))

def asks.first(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -T: Bk.Term, +rq: Bk.Term, +k: Bk.Term, -w: Bk.Term, x: Two<ds, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}, w, T>) -> Asks<ds, T, rq, k, w>:
  match x:
    case Two{+d, +w1, +A, +B, e1, vd, ve, cd, ce, +pa, pb, pd, pe, cT}:
      asks.second(ds, book, live, T, rq, k, w, d, w1, A, B, e1, RW.canon(Bk.Term.Lab{Ss.Session.name.do()}, ds, book, live, {==})(d, A, pa, pd, vd, cd), pa, cT, two(ds, book, live, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}, w1, Ev.Term.inst(B, Bk.Term.Lab{Ss.Session.name.do()}), pb, pe, ve, ce))

def asks(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rq: Bk.Term, +k: Bk.Term, +w: Bk.Term, +T: Bk.Term, pv: TD.TypedD<ds, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}}, T>, +pw: TD.TypedD<ds, Nil{}, w, T>, +vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, c: TD.ConvD<ds, w, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}}>) -> Asks<ds, T, rq, k, w>:
  asks.first(ds, book, live, T, rq, k, w, two(ds, book, live, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}, w, T, pv, pw, vw, c))

# Requests with swapped calls
# ---------------------------

type DoTo<-rs: List<&2, Sw.Rule>, -rq: Bk.Term, -k: Bk.Term, -u: Bk.Term> is Data:
  DoTo{rq2: Bk.Term, k2: Bk.Term, e: {u == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, k2, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, sr: Sw.Swap<rs, rq, rq2>, sk: Sw.Swap<rs, k, k2>}

def do_to.third(-rs: List<&2, Sw.Rule>, -rq: Bk.Term, -k: Bk.Term, -w: Bk.Term, +d: Bk.Term, -w1: Bk.Term, e1: {w == Bk.Term.Tup{Bk.Quan.Q1{}, d, w1} : Bk.Term}, ed: {d == Bk.Term.Lab{Ss.Session.name.do()} : Bk.Term}, +rq2: Bk.Term, -w2: Bk.Term, e2: {w1 == Bk.Term.Tup{Bk.Quan.Q1{}, rq2, w2} : Bk.Term}, sr: Sw.Swap<rs, rq, rq2>, x: SB.Paired<rs, Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}, w2>) -> DoTo<rs, rq, k, w>:
  match x:
    case SB.Paired{+k2, +u, e3, sk, su}:
      DoTo{rq2, k2, join(w, w1, w2, d, rq2, k2, u, e1, ed, e2, e3, SB.lab(rs, Bk.Term.Lab{Pg.Program.name.unit()}, u, su, Pg.Program.name.unit(), {==})), sr, sk}

def do_to.second(-rs: List<&2, Sw.Rule>, -rq: Bk.Term, +k: Bk.Term, -w: Bk.Term, +d: Bk.Term, -w1: Bk.Term, e1: {w == Bk.Term.Tup{Bk.Quan.Q1{}, d, w1} : Bk.Term}, ed: {d == Bk.Term.Lab{Ss.Session.name.do()} : Bk.Term}, x: SB.Paired<rs, Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}, w1>) -> DoTo<rs, rq, k, w>:
  match x:
    case SB.Paired{+rq2, +w2, e2, sr, s2}:
      do_to.third(rs, rq, k, w, d, w1, e1, ed, rq2, w2, e2, sr, SB.tup(rs, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}, w2, s2, Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}, {==}))

def do_to.first(-rs: List<&2, Sw.Rule>, +rq: Bk.Term, +k: Bk.Term, -w: Bk.Term, x: SB.Paired<rs, Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}, w>) -> DoTo<rs, rq, k, w>:
  match x:
    case SB.Paired{+d, +w1, e1, sd, s1}:
      do_to.second(rs, rq, k, w, d, w1, e1, SB.lab(rs, Bk.Term.Lab{Ss.Session.name.do()}, d, sd, Ss.Session.name.do(), {==}), SB.tup(rs, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}, w1, s1, Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}, {==}))

def do_to(-rs: List<&2, Sw.Rule>, +rq: Bk.Term, +k: Bk.Term, -w: Bk.Term, s: Sw.Swap<rs, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}}, w>) -> DoTo<rs, rq, k, w>:
  do_to.first(rs, rq, k, w, SB.tup(rs, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}}, w, s, Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}, {==}))

type DoOf<-rs: List<&2, Sw.Rule>, -rq2: Bk.Term, -k2: Bk.Term, -y: Bk.Term> is Data:
  DoOf{rq: Bk.Term, k: Bk.Term, e: {y == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, r: SW.Seen(rs, rq2, rq), sk: Sw.Swap<rs, k, k2>}

def do_of(-rs: List<&2, Sw.Rule>, -rq2: Bk.Term, -k2: Bk.Term, -y: Bk.Term, r: SW.Seen(rs, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, k2, Bk.Term.Lab{Pg.Program.name.unit()}}}}, y)) -> DoOf<rs, rq2, k2, y>:
  (+d, a1) = r
  (+w1, a2) = a1
  (e1, a3) = a2
  (_, a4) = a3
  (ed, a5) = a4
  (_, b0) = a5
  (+rq, b1) = b0
  (+w2, b2) = b1
  (e2, b3) = b2
  (_, b4) = b3
  (rr, b5) = b4
  (_, c0) = b5
  (+k, c1) = c0
  (+u, c2) = c1
  (e3, c3) = c2
  (sk, c4) = c3
  (_, c5) = c4
  (_, eu) = c5
  DoOf{rq, k, join(y, w1, w2, d, rq, k, u, e1, ed, e2, e3, eu), rr, sk}

# What a turn does
# ----------------

def step_out(s: Maybe<&2, Ss.Session.Step>) -> List<&2, Word(8n)>:
  match s:
    case Some{Ss.Session.Step.halt{x}}:
      x
    case Some{Ss.Session.Step.do{x, _}}:
      x
    case None{}:
      Nil{}

def step_k(s: Maybe<&2, Ss.Session.Step>) -> Bk.Term:
  match s:
    case Some{Ss.Session.Step.do{_, k}}:
      k
    case Some{Ss.Session.Step.halt{_}}:
      Bk.Term.Rfl{}
    case None{}:
      Bk.Term.Rfl{}

def step_kind(s: Maybe<&2, Ss.Session.Step>) -> Nat:
  match s:
    case None{}:
      0n
    case Some{Ss.Session.Step.halt{_}}:
      1n
    case Some{Ss.Session.Step.do{_, _}}:
      2n

def steps_apart(-J: Type, -a: Maybe<&2, Ss.Session.Step>, -b: Maybe<&2, Ss.Session.Step>, h: {a == b : Maybe<&2, Ss.Session.Step>}, r: {Nat.is_eq(step_kind(a), step_kind(b)) == False{} : Bool}, s: {Nat.is_eq(step_kind(b), step_kind(b)) == True{} : Bool}) -> J:
  K.ft(J, Equal.trans(Bool, True{}, Nat.is_eq(step_kind(b), step_kind(b)), False{}, Equal.sym(Bool, Nat.is_eq(step_kind(b), step_kind(b)), True{}, s), (%h : {Nat.is_eq(step_kind(_), step_kind(b)) == False{} : Bool}; r)))

# v asks for req and hands on k
type IsDo<-v: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term> is Data:
  IsDo{rq: Bk.Term, e: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, b: {Pg.Program.unbytes(rq) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}}

def is_do.names(+j: List<&2, Word(8n)>, +u: List<&2, Word(8n)>, +rq: Bk.Term, +k: Bk.Term, ej: {Sd.Name.is_eq(j, Ss.Session.name.do()) == True{} : Bool}, eu: {Sd.Name.is_eq(u, Pg.Program.name.unit()) == True{} : Bool}) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{u}}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  %Np.name.eq(j, Ss.Session.name.do(), ej) : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{u}}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
  %Np.name.eq(u, Pg.Program.name.unit(), eu) : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{u}}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{_}}}} : Bk.Term}
  {==}

def is_do.of(ok: Bool, m: Maybe<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, +u: List<&2, Word(8n)>, +rq: Bk.Term, +c: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term, eo: {Bool.and(Sd.Name.is_eq(j, Ss.Session.name.do()), Sd.Name.is_eq(u, Pg.Program.name.unit())) == ok : Bool}, em: {Pg.Program.unbytes(rq) == m : Maybe<&2, List<&2, Word(8n)>>}, h: {Ss.Session.unstep.from_do(Ss.Session.unstep.do(ok, m, c)) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}) -> IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Lab{u}}}}, req, k>:
  match ok m:
    case True{} Some{+bs}:
      +o1 = eo
      +h1 = h
      %Equal.cong(Maybe<&2, Ss.Session.Step>, Bk.Term, s => step_k(s), Some{Ss.Session.Step.do{bs, c}}, Some{Ss.Session.Step.do{req, k}}, h1) : IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Lab{u}}}}, req, _>
      IsDo{rq, is_do.names(j, u, rq, c, K.and.l(Sd.Name.is_eq(j, Ss.Session.name.do()), Sd.Name.is_eq(u, Pg.Program.name.unit()), o1), K.and.r(Sd.Name.is_eq(j, Ss.Session.name.do()), Sd.Name.is_eq(u, Pg.Program.name.unit()), o1)),
        (%Equal.cong(Maybe<&2, Ss.Session.Step>, List<&2, Word(8n)>, s => step_out(s), Some{Ss.Session.Step.do{bs, c}}, Some{Ss.Session.Step.do{req, k}}, h1) : {Pg.Program.unbytes(rq) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; em)}
    case True{} None{}:
      steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Lab{u}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case False{} _:
      steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Lab{u}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})

def is_do(t: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term, h: {Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(t)) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}) -> IsDo<t, req, k>:
  match t:
    case Bk.Term.Var{+ya1}:
      steps_apart(IsDo<Bk.Term.Var{ya1}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Ref{+ya2}:
      steps_apart(IsDo<Bk.Term.Ref{ya2}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Ann{+ya3, +yb3}:
      steps_apart(IsDo<Bk.Term.Ann{ya3, yb3}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Let{+ya4, +yb4, +yc4}:
      steps_apart(IsDo<Bk.Term.Let{ya4, yb4, yc4}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Typ{+ya5}:
      steps_apart(IsDo<Bk.Term.Typ{ya5}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Min{+ya6, +yb6}:
      steps_apart(IsDo<Bk.Term.Min{ya6, yb6}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.All{+ya7, +yb7, +yc7}:
      steps_apart(IsDo<Bk.Term.All{ya7, yb7, yc7}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Lam{+ya8, +yb8}:
      steps_apart(IsDo<Bk.Term.Lam{ya8, yb8}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.App{+ya9, +yb9, +yc9}:
      steps_apart(IsDo<Bk.Term.App{ya9, yb9, yc9}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Sig{+ya10, +yb10, +yc10}:
      steps_apart(IsDo<Bk.Term.Sig{ya10, yb10, yc10}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Tup{+q11, +a11, +b11}:
      match q11:
        case Bk.Quan.Q0{}:
          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q0{}, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
        case Bk.Quan.Q1{}:
          match a11:
            case Bk.Term.Var{+ya12}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{ya12}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Ref{+ya13}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{ya13}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Ann{+ya14, +yb14}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{ya14, yb14}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Let{+ya15, +yb15, +yc15}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{ya15, yb15, yc15}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Typ{+ya16}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{ya16}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Min{+ya17, +yb17}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{ya17, yb17}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.All{+ya18, +yb18, +yc18}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{ya18, yb18, yc18}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Lam{+ya19, +yb19}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{ya19, yb19}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.App{+ya20, +yb20, +yc20}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{ya20, yb20, yc20}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Sig{+ya21, +yb21, +yc21}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{ya21, yb21, yc21}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Tup{+ya22, +yb22, +yc22}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{ya22, yb22, yc22}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Prj{+ya23}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{ya23}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Enu{+ya24}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{ya24}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Lab{+k25}:
              match b11:
                case Bk.Term.Var{+ya26}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Var{ya26}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Ref{+ya27}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Ref{ya27}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Ann{+ya28, +yb28}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Ann{ya28, yb28}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Let{+ya29, +yb29, +yc29}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Let{ya29, yb29, yc29}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Typ{+ya30}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Typ{ya30}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Min{+ya31, +yb31}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Min{ya31, yb31}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.All{+ya32, +yb32, +yc32}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.All{ya32, yb32, yc32}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Lam{+ya33, +yb33}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Lam{ya33, yb33}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.App{+ya34, +yb34, +yc34}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.App{ya34, yb34, yc34}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Sig{+ya35, +yb35, +yc35}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Sig{ya35, yb35, yc35}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Tup{+q36, +a36, +b36}:
                  match q36:
                    case Bk.Quan.Q0{}:
                      steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q0{}, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                    case Bk.Quan.Q1{}:
                      match b36:
                        case Bk.Term.Var{+ya37}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Var{ya37}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Ref{+ya38}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Ref{ya38}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Ann{+ya39, +yb39}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Ann{ya39, yb39}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Let{+ya40, +yb40, +yc40}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Let{ya40, yb40, yc40}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Typ{+ya41}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Typ{ya41}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Min{+ya42, +yb42}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Min{ya42, yb42}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.All{+ya43, +yb43, +yc43}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.All{ya43, yb43, yc43}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Lam{+ya44, +yb44}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Lam{ya44, yb44}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.App{+ya45, +yb45, +yc45}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.App{ya45, yb45, yc45}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Sig{+ya46, +yb46, +yc46}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Sig{ya46, yb46, yc46}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Tup{+q47, +a47, +b47}:
                          match q47:
                            case Bk.Quan.Q0{}:
                              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q0{}, a47, b47}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                            case Bk.Quan.Q1{}:
                              match b47:
                                case Bk.Term.Var{+ya48}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Var{ya48}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Ref{+ya49}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Ref{ya49}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Ann{+ya50, +yb50}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Ann{ya50, yb50}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Let{+ya51, +yb51, +yc51}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Let{ya51, yb51, yc51}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Typ{+ya52}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Typ{ya52}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Min{+ya53, +yb53}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Min{ya53, yb53}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.All{+ya54, +yb54, +yc54}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.All{ya54, yb54, yc54}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Lam{+ya55, +yb55}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Lam{ya55, yb55}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.App{+ya56, +yb56, +yc56}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.App{ya56, yb56, yc56}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Sig{+ya57, +yb57, +yc57}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Sig{ya57, yb57, yc57}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Tup{+ya58, +yb58, +yc58}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Tup{ya58, yb58, yc58}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Prj{+ya59}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Prj{ya59}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Enu{+ya60}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Enu{ya60}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Lab{+k61}:
                                  is_do.of(Sd.Name.is_eq(k25, Ss.Session.name.do()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), Pg.Program.unbytes(a36), k25, k61, a36, a47, req, k, {==}, {==}, h)
                                case Bk.Term.Mat{+ya62, +yb62, +yc62}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Mat{ya62, yb62, yc62}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Efq{}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Efq{}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Eql{+ya64, +yb64, +yc64}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Eql{ya64, yb64, yc64}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Rfl{}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Rfl{}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Rwt{+ya66, +yb66, +yc66}:
                                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Rwt{ya66, yb66, yc66}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                            case Bk.Quan.Q2{}:
                              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q2{}, a47, b47}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Prj{+ya67}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Prj{ya67}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Enu{+ya68}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Enu{ya68}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Lab{+ya69}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Lab{ya69}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Mat{+ya70, +yb70, +yc70}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Mat{ya70, yb70, yc70}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Efq{}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Efq{}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Eql{+ya72, +yb72, +yc72}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Eql{ya72, yb72, yc72}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Rfl{}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Rfl{}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Rwt{+ya74, +yb74, +yc74}:
                          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Rwt{ya74, yb74, yc74}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                    case Bk.Quan.Q2{}:
                      steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q2{}, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Prj{+ya75}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Prj{ya75}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Enu{+ya76}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Enu{ya76}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Lab{+ya77}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Lab{ya77}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Mat{+ya78, +yb78, +yc78}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Mat{ya78, yb78, yc78}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Efq{}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Efq{}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Eql{+ya80, +yb80, +yc80}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Eql{ya80, yb80, yc80}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Rfl{}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Rfl{}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Rwt{+ya82, +yb82, +yc82}:
                  steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Rwt{ya82, yb82, yc82}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Mat{+ya83, +yb83, +yc83}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{ya83, yb83, yc83}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Efq{}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Eql{+ya85, +yb85, +yc85}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{ya85, yb85, yc85}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Rfl{}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Rwt{+ya87, +yb87, +yc87}:
              steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{ya87, yb87, yc87}, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
        case Bk.Quan.Q2{}:
          steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q2{}, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Prj{+ya88}:
      steps_apart(IsDo<Bk.Term.Prj{ya88}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Enu{+ya89}:
      steps_apart(IsDo<Bk.Term.Enu{ya89}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Lab{+ya90}:
      steps_apart(IsDo<Bk.Term.Lab{ya90}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Mat{+ya91, +yb91, +yc91}:
      steps_apart(IsDo<Bk.Term.Mat{ya91, yb91, yc91}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Efq{}:
      steps_apart(IsDo<Bk.Term.Efq{}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Eql{+ya93, +yb93, +yc93}:
      steps_apart(IsDo<Bk.Term.Eql{ya93, yb93, yc93}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Rfl{}:
      steps_apart(IsDo<Bk.Term.Rfl{}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Rwt{+ya95, +yb95, +yc95}:
      steps_apart(IsDo<Bk.Term.Rwt{ya95, yb95, yc95}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})

# Session.unstep, read back
def do.of(m: Maybe<&2, List<&2, Word(8n)>>, +v: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term, h: {Ss.Session.unstep.or_do(m, v) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}) -> IsDo<v, req, k>:
  match m:
    case Some{+x}:
      steps_apart(IsDo<v, req, k>, Some{Ss.Session.Step.halt{x}}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case None{}:
      is_do(v, req, k, h)

def halt.none(d: Maybe<&2, Ss.Session.DoPayload>, -J: Type, -x: List<&2, Word(8n)>, h: {Ss.Session.unstep.from_do(d) == Some{Ss.Session.Step.halt{x}} : Maybe<&2, Ss.Session.Step>}) -> J:
  match d:
    case None{}:
      steps_apart(J, None{}, Some{Ss.Session.Step.halt{x}}, h, {==}, {==})
    case Some{Ss.Session.DoPayload.mk{+b, +k}}:
      steps_apart(J, Some{Ss.Session.Step.do{b, k}}, Some{Ss.Session.Step.halt{x}}, h, {==}, {==})

def halt.of(m: Maybe<&2, List<&2, Word(8n)>>, +v: Bk.Term, -x: List<&2, Word(8n)>, h: {Ss.Session.unstep.or_do(m, v) == Some{Ss.Session.Step.halt{x}} : Maybe<&2, Ss.Session.Step>}) -> {m == Some{x} : Maybe<&2, List<&2, Word(8n)>>}:
  match m:
    case Some{+y}:
      %Equal.cong(Maybe<&2, Ss.Session.Step>, List<&2, Word(8n)>, s => step_out(s), Some{Ss.Session.Step.halt{y}}, Some{Ss.Session.Step.halt{x}}, h) : {Some{y} == Some{_} : Maybe<&2, List<&2, Word(8n)>>}
      {==}
    case None{}:
      halt.none(Ss.Session.unstep.as_do(v), {None{} == Some{x} : Maybe<&2, List<&2, Word(8n)>>}, x, h)

def halt.to(+v: Bk.Term, -x: List<&2, Word(8n)>, b: {Pg.Program.unbytes(v) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> {Ss.Session.unstep(v) == Some{Ss.Session.Step.halt{x}} : Maybe<&2, Ss.Session.Step>}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v), Some{x}, b) : {Ss.Session.unstep.or_do(_, v) == Some{Ss.Session.Step.halt{x}} : Maybe<&2, Ss.Session.Step>}
  {==}

def do.to(-v: Bk.Term, +rq: Bk.Term, +k: Bk.Term, -req: List<&2, Word(8n)>, e: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, b: {Pg.Program.unbytes(rq) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}) -> {Ss.Session.unstep(v) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}:
  %Equal.sym(Bk.Term, v, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}}, e) : {Ss.Session.unstep(_) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(rq), Some{req}, b) : {Ss.Session.unstep.from_do(Ss.Session.unstep.do(True{}, _, k)) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}
  {==}

# Both turns
# ----------

def good_b(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +g: {RL.Term.good(Bk.Term.Tup{q, a, b}, ds) == True{} : Bool}) -> {RL.Term.good(b, ds) == True{} : Bool}:
  RL.good.of(b, ds, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Bk.Term.Tup{q, a, b}, ds, g)), K.and.r(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), RL.good.a(Bk.Term.Tup{q, a, b}, ds, g)))

def good_a(+a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +g: {RL.Term.good(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ds) == True{} : Bool}) -> {RL.Term.good(a, ds) == True{} : Bool}:
  RL.good.of(a, ds, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ds, g)), K.and.l(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), RL.good.a(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ds, g)))

def good_k(+ds: List<&2, Bk.Def>, -v: Bk.Term, +rq: Bk.Term, +k: Bk.Term, e: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, g: {RL.Term.good(v, ds) == True{} : Bool}) -> {RL.Term.good(k, ds) == True{} : Bool}:
  +g1 = {(%e : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}}, ds) == True{} : Bool}}
  good_a(k, Bk.Term.Lab{Pg.Program.name.unit()}, ds, good_b(Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}, ds, good_b(Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}, ds, g1)))

# what the turns hand on: k in ds, k2 in es, and s is k2 before the swaps
type On<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -k: Bk.Term, -k2: Bk.Term> is Data:
  On{s: Bk.Term, rq: Bk.Term, H: Bk.Term, t: Asked<ds, T, rq, H>, c: TD.ConvD<ds, k, s>, pk: TD.TypedD<ds, Nil{}, k, H>, ps: TD.TypedD<ds, Nil{}, s, H>, gk: {RL.Term.good(k, ds) == True{} : Bool}, gs: {RL.Term.good(s, ds) == True{} : Bool}, g2: {RL.Term.good(k2, es) == True{} : Bool}, w: Sw.Swap<rs, s, k2>}

# the turns stop alike
type Alike<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -a: Ss.Session.Step, -b: Ss.Session.Step> is Data:
  Alike.halt{x: List<&2, Word(8n)>, ea: {a == Ss.Session.Step.halt{x} : Ss.Session.Step}, eb: {b == Ss.Session.Step.halt{x} : Ss.Session.Step}}
  Alike.ask{req: List<&2, Word(8n)>, k: Bk.Term, k2: Bk.Term, ea: {a == Ss.Session.Step.do{req, k} : Ss.Session.Step}, eb: {b == Ss.Session.Step.do{req, k2} : Ss.Session.Step}, on: On<ds, rs, es, T, k, k2>}

type To<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -a: Ss.Session.Step, -u: Bk.Term> is Data:
  To{b: Ss.Session.Step, e: {Ss.Session.unstep(u) == Some{b} : Maybe<&2, Ss.Session.Step>}, x: Alike<ds, rs, es, T, a, b>}

type Of<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -v: Bk.Term, -b: Ss.Session.Step> is Data:
  Of{a: Ss.Session.Step, e: {Ss.Session.unstep(v) == Some{a} : Maybe<&2, Ss.Session.Step>}, x: Alike<ds, rs, es, T, a, b>}

# v is the value in ds, u the value in es, and z is u before the swaps
def swap_as(-rs: List<&2, Sw.Rule>, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term, e: {a == b : Bk.Term}, w: Sw.Swap<rs, a, u>) -> Sw.Swap<rs, b, u>:
  %e : Sw.Swap<rs, _, u>
  w

def bytes_as(-a: Bk.Term, -b: Bk.Term, -x: List<&2, Word(8n)>, e: {a == b : Bk.Term}, h: {Pg.Program.unbytes(a) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.unbytes(b) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}:
  %e : {Pg.Program.unbytes(_) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}
  h

def to.halt(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, +x: List<&2, Word(8n)>, +b: {Pg.Program.unbytes(v) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> To<ds, rs, es, T, Ss.Session.Step.halt{x}, u>:
  +pl = {SG.is_bytes(v, x, b) : {Sv.Term.is_plain(v) == True{} : Bool}}
  +ez = {RW.canon(v, ds, book, live, pl)(z, T, pv, pz, vz, c) : {z == v : Bk.Term}}
  +eu = {SN.plain_to(rs, v, u, swap_as(rs, z, v, u, ez, w), pl) : {u == v : Bk.Term}}
  To{Ss.Session.Step.halt{x}, halt.to(u, x, bytes_as(v, u, x, Equal.sym(Bk.Term, u, v, eu), b)), Alike.halt{x, {==}, {==}}}

def to.ask(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, +req: List<&2, Word(8n)>, +k: Bk.Term, +rq: Bk.Term, +ev: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, +b: {Pg.Program.unbytes(rq) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}, -rq1: Bk.Term, +k1: Bk.Term, +H: Bk.Term, ek: {RL.Term.good(k1, ds) == True{} : Bool}, er: {rq1 == rq : Bk.Term}, ck: TD.ConvD<ds, k1, k>, pk: TD.TypedD<ds, Nil{}, k, H>, pk1: TD.TypedD<ds, Nil{}, k1, H>, t: Asked<ds, T, rq, H>, y: DoTo<rs, rq1, k1, u>) -> To<ds, rs, es, T, Ss.Session.Step.do{req, k}, u>:
  match y:
    case DoTo{+rq2, +k2, +eu, sr, sk}:
      +e2 = {SN.plain_to(rs, rq, rq2, swap_as(rs, rq1, rq, rq2, er, sr), SG.is_bytes(rq, req, b)) : {rq2 == rq : Bk.Term}}
      To{Ss.Session.Step.do{req, k2}, do.to(u, rq2, k2, req, eu, bytes_as(rq, rq2, req, Equal.sym(Bk.Term, rq2, rq, e2), b)),
        Alike.ask{req, k, k2, {==}, {==}, On{k1, rq, H, t, TD.ConvD.sym(ds, k1, k, ck), pk, pk1, good_k(ds, v, rq, k, ev, gv), ek, good_k(es, u, rq2, k2, eu, g2), sk}}}

def to.asks(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, +req: List<&2, Word(8n)>, +k: Bk.Term, +rq: Bk.Term, +ev: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, +b: {Pg.Program.unbytes(rq) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}, y: Asks<ds, T, rq, k, z>) -> To<ds, rs, es, T, Ss.Session.Step.do{req, k}, u>:
  match y:
    case Asks{+rq1, +k1, +R, +H, +ez, cr, pr, pr1, vr, ck, pk, pk1, t}:
      to.ask(ds, book, live, rs, es, T, v, u, z, pv, gv, vv, c, pz, gz, vz, w, r, g2, req, k, rq, ev, b, rq1, k1, H, good_k(ds, z, rq1, k1, ez, gz), RW.canon(rq, ds, book, live, SG.is_bytes(rq, req, b))(rq1, R, pr, pr1, vr, cr), ck, pk, pk1, t,
        do_to(rs, rq1, k1, u, swap_as(rs, z, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq1, Bk.Term.Tup{Bk.Quan.Q1{}, k1, Bk.Term.Lab{Pg.Program.name.unit()}}}}, u, ez, w)))

def to.do(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, +req: List<&2, Word(8n)>, +k: Bk.Term, y: IsDo<v, req, k>) -> To<ds, rs, es, T, Ss.Session.Step.do{req, k}, u>:
  match y:
    case IsDo{+rq, +ev, +b}:
      to.asks(ds, book, live, rs, es, T, v, u, z, pv, gv, vv, c, pz, gz, vz, w, r, g2, req, k, rq, ev, b, asks(ds, book, live, rq, k, z, T, (%ev : TD.TypedD<ds, Nil{}, _, T>; pv), pz, vz, (%ev : TD.ConvD<ds, z, _>; c)))

# the turn in ds gives the one in es
def to(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, a: Ss.Session.Step, h: {Ss.Session.unstep(v) == Some{a} : Maybe<&2, Ss.Session.Step>}) -> To<ds, rs, es, T, a, u>:
  match a:
    case Ss.Session.Step.halt{+x}:
      to.halt(ds, book, live, rs, es, T, v, u, z, pv, gv, vv, c, pz, gz, vz, w, r, g2, x, halt.of(Pg.Program.unbytes(v), v, x, h))
    case Ss.Session.Step.do{+req, +k}:
      to.do(ds, book, live, rs, es, T, v, u, z, pv, gv, vv, c, pz, gz, vz, w, r, g2, req, k, do.of(Pg.Program.unbytes(v), v, req, k, h))

def of.halt(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, +x: List<&2, Word(8n)>, +b: {Pg.Program.unbytes(u) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> Of<ds, rs, es, T, v, Ss.Session.Step.halt{x}>:
  +pl = {SG.is_bytes(u, x, b) : {Sv.Term.is_plain(u) == True{} : Bool}}
  +ez = {SN.plain_of(rs, u, z, r, pl) : {z == u : Bk.Term}}
  +ev = {RW.canon(u, ds, book, live, pl)(v, T, (%ez : TD.TypedD<ds, Nil{}, _, T>; pz), pv, vv, TD.ConvD.sym(ds, u, v, (%ez : TD.ConvD<ds, _, v>; c))) : {v == u : Bk.Term}}
  Of{Ss.Session.Step.halt{x}, halt.to(v, x, bytes_as(u, v, x, Equal.sym(Bk.Term, v, u, ev), b)), Alike.halt{x, {==}, {==}}}

def of.asks(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, +req: List<&2, Word(8n)>, +k2: Bk.Term, +rq2: Bk.Term, +eu: {u == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, k2, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, +b: {Pg.Program.unbytes(rq2) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}, +rq1: Bk.Term, +k1: Bk.Term, +ez: {z == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq1, Bk.Term.Tup{Bk.Quan.Q1{}, k1, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, +e1: {rq1 == rq2 : Bk.Term}, sk: Sw.Swap<rs, k1, k2>, y: Asks<ds, T, rq1, k1, v>) -> Of<ds, rs, es, T, v, Ss.Session.Step.do{req, k2}>:
  match y:
    case Asks{+rq, +k, +R, +H, +ev, cr, pr, prq, vr, ck, pk1, pk, t}:
      +b1 = {bytes_as(rq2, rq1, req, Equal.sym(Bk.Term, rq1, rq2, e1), b) : {Pg.Program.unbytes(rq1) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}}
      +er = {RW.canon(rq1, ds, book, live, SG.is_bytes(rq1, req, b1))(rq, R, pr, prq, vr, cr) : {rq == rq1 : Bk.Term}}
      Of{Ss.Session.Step.do{req, k}, do.to(v, rq, k, req, ev, bytes_as(rq1, rq, req, Equal.sym(Bk.Term, rq, rq1, er), b1)),
        Alike.ask{req, k, k2, {==}, {==}, On{k1, rq1, H, t, ck, pk, pk1, good_k(ds, v, rq, k, ev, gv), good_k(ds, z, rq1, k1, ez, gz), good_k(es, u, rq2, k2, eu, g2), sk}}}

def of.ask(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, +req: List<&2, Word(8n)>, +k2: Bk.Term, +rq2: Bk.Term, +eu: {u == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, k2, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, +b: {Pg.Program.unbytes(rq2) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}, y: DoOf<rs, rq2, k2, z>) -> Of<ds, rs, es, T, v, Ss.Session.Step.do{req, k2}>:
  match y:
    case DoOf{+rq1, +k1, +ez, r1, sk}:
      of.asks(ds, book, live, rs, es, T, v, u, z, pv, gv, vv, c, pz, gz, vz, w, r, g2, req, k2, rq2, eu, b, rq1, k1, ez, SN.plain_of(rs, rq2, rq1, r1, SG.is_bytes(rq2, req, b)), sk,
        asks(ds, book, live, rq1, k1, v, T, (%ez : TD.TypedD<ds, Nil{}, _, T>; pz), pv, vv, TD.ConvD.sym(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq1, Bk.Term.Tup{Bk.Quan.Q1{}, k1, Bk.Term.Lab{Pg.Program.name.unit()}}}}, v, (%ez : TD.ConvD<ds, _, v>; c))))

def of.do(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, +req: List<&2, Word(8n)>, +k2: Bk.Term, y: IsDo<u, req, k2>) -> Of<ds, rs, es, T, v, Ss.Session.Step.do{req, k2}>:
  match y:
    case IsDo{+rq2, +eu, +b}:
      of.ask(ds, book, live, rs, es, T, v, u, z, pv, gv, vv, c, pz, gz, vz, w, r, g2, req, k2, rq2, eu, b, do_of(rs, rq2, k2, z, (%eu : SW.Seen(rs, _, z); r)))

# the turn in es gives the one in ds
def of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +z: Bk.Term, +pv: TD.TypedD<ds, Nil{}, v, T>, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, +c: TD.ConvD<ds, z, v>, +pz: TD.TypedD<ds, Nil{}, z, T>, +gz: {RL.Term.good(z, ds) == True{} : Bool}, +vz: {Ev.Eval.vals(ds, z, False{}) == True{} : Bool}, +w: Sw.Swap<rs, z, u>, +r: SW.Seen(rs, u, z), +g2: {RL.Term.good(u, es) == True{} : Bool}, a: Ss.Session.Step, h: {Ss.Session.unstep(u) == Some{a} : Maybe<&2, Ss.Session.Step>}) -> Of<ds, rs, es, T, v, a>:
  match a:
    case Ss.Session.Step.halt{+x}:
      of.halt(ds, book, live, rs, es, T, v, u, z, pv, gv, vv, c, pz, gz, vz, w, r, g2, x, halt.of(Pg.Program.unbytes(u), u, x, h))
    case Ss.Session.Step.do{+req, +k}:
      of.do(ds, book, live, rs, es, T, v, u, z, pv, gv, vv, c, pz, gz, vz, w, r, g2, req, k, do.of(Pg.Program.unbytes(u), u, req, k, h))

# The bytes of an answer
# ----------------------

def word_closed(n: Nat, w: Word(n)) -> {Th.Term.is_closed(Pg.Program.word(n, w), 0n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{True{}, +t}:
          K.and.i(Th.Term.is_closed(Pg.Program.word(p, t), 0n), True{}, word_closed(p, t), {==})
        case WCon{False{}, +t}:
          K.and.i(Th.Term.is_closed(Pg.Program.word(p, t), 0n), True{}, word_closed(p, t), {==})

def bytes_closed(i: List<&2, Word(8n)>) -> {Th.Term.is_closed(Pg.Program.bytes(i), 0n) == True{} : Bool}:
  match i:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Th.Term.is_closed(Pg.Program.word(8n, x), 0n), Bool.and(Th.Term.is_closed(Pg.Program.bytes(rest), 0n), True{}), word_closed(8n, x), K.and.i(Th.Term.is_closed(Pg.Program.bytes(rest), 0n), True{}, bytes_closed(rest), {==}))

def word_alive(n: Nat, w: Word(n), +ds: List<&2, Bk.Def>) -> {A.Term.alive(Pg.Program.word(n, w), ds, Nil{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{True{}, +t}:
          K.and.i(A.Term.alive(Pg.Program.word(p, t), ds, Nil{}), True{}, word_alive(p, t, ds), {==})
        case WCon{False{}, +t}:
          K.and.i(A.Term.alive(Pg.Program.word(p, t), ds, Nil{}), True{}, word_alive(p, t, ds), {==})

def bytes_alive(i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>) -> {A.Term.alive(Pg.Program.bytes(i), ds, Nil{}) == True{} : Bool}:
  match i:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(A.Term.alive(Pg.Program.word(8n, x), ds, Nil{}), Bool.and(A.Term.alive(Pg.Program.bytes(rest), ds, Nil{}), True{}), word_alive(8n, x, ds), K.and.i(A.Term.alive(Pg.Program.bytes(rest), ds, Nil{}), True{}, bytes_alive(rest, ds), {==}))

def when_true(q: Bk.Quan, -b: Bool, h: {b == True{} : Bool}) -> {A.Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

# k takes the answer r
def on_good(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +k: Bk.Term, +r: List<&2, Word(8n)>, g: {RL.Term.good(k, ds) == True{} : Bool}) -> {Cl.Term.is_live(ds, Bk.Term.App{p, k, Pg.Program.bytes(r)}) == True{} : Bool}:
  RL.good.live(ds, Bk.Term.App{p, k, Pg.Program.bytes(r)}, RL.good.app(p, k, Pg.Program.bytes(r), ds, g, bytes_closed(r), when_true(p, A.Term.alive(Pg.Program.bytes(r), ds, Nil{}), bytes_alive(r, ds))))

# The next turn
# -------------

def Lab.k(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Lab{k}:
      k
    case _:
      Nil{}

def fst(-ds: List<&2, Bk.Def>, -A0: Bk.Term, -B0: Bk.Term, -A1: Bk.Term, -B1: Bk.Term, x: RC.SameSig<ds, Bk.Quan.Q1{}, A0, B0, Bk.Quan.Q1{}, A1, B1>) -> TD.ConvD<ds, A0, A1>:
  match x:
    case RC.SameSig{_, c, _}:
      c

def snd(-ds: List<&2, Bk.Def>, -A0: Bk.Term, -B0: Bk.Term, -A1: Bk.Term, -B1: Bk.Term, x: RC.SameSig<ds, Bk.Quan.Q1{}, A0, B0, Bk.Quan.Q1{}, A1, B1>) -> TD.ConvD<ds, B0, B1>:
  match x:
    case RC.SameSig{_, _, c}:
      c

type More<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -U: Bk.Term, -k: Bk.Term, -k2: Bk.Term, -r: List<&2, Word(8n)>> is Data:
  More{p: Bk.Quan, lives: {Ev.Quan.live(p) == True{} : Bool}, same: Sw.Same<ds, rs, es, U, Bk.Term.App{p, k, Pg.Program.bytes(r)}, Bk.Term.App{p, k2, Pg.Program.bytes(r)}>}

def more.all(-rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, +T: Bk.Term, +r: List<&2, Word(8n)>, +U: Bk.Term, +p: Bk.Quan, +X: Bk.Term, +k: Bk.Term, +k2: Bk.Term, +s: Bk.Term, +lives: {Ev.Quan.live(p) == True{} : Bool}, +kU: {Th.Term.is_closed(U, 0n) == True{} : Bool}, +pr: TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), X>, c: TD.ConvD<ds, k, s>, pk: TD.TypedD<ds, Nil{}, k, Bk.Term.All{p, X, U}>, ps: TD.TypedD<ds, Nil{}, s, Bk.Term.All{p, X, U}>, gk: {RL.Term.good(k, ds) == True{} : Bool}, gs: {RL.Term.good(s, ds) == True{} : Bool}, g2: {RL.Term.good(k2, es) == True{} : Bool}, w: Sw.Swap<rs, s, k2>, +es1: List<&2, Bk.Def>, +ee: {es == es1 : List<&2, Bk.Def>}) -> More<ds, rs, es, U, k, k2, r>:
  +eU = {MS.closed_any(U, Con{Pg.Program.bytes(r), Nil{}}, 0n, kU) : {U == Ev.Term.inst(U, Pg.Program.bytes(r)) : Bk.Term}}
  More{p, lives, Sw.Same{Bk.Term.App{p, s, Pg.Program.bytes(r)}, TD.ConvD.of(ds, Bk.Term.App{p, k, Pg.Program.bytes(r)}, Bk.Term.App{p, s, Pg.Program.bytes(r)}, MC.conv_app(ds, p, k, Pg.Program.bytes(r), s, Pg.Program.bytes(r), TD.ConvD.th(ds, k, s, c), TD.ConvD.th(ds, Pg.Program.bytes(r), Pg.Program.bytes(r), TD.ConvD.refl(ds, Pg.Program.bytes(r))))),
    TD.TypedD.app{p, k, Pg.Program.bytes(r), X, U, pk, pr, {==}, eU}, TD.TypedD.app{p, s, Pg.Program.bytes(r), X, U, ps, pr, {==}, eU},
    on_good(ds, p, k, r, gk), on_good(ds, p, s, r, gs), (%Equal.sym(List<&2, Bk.Def>, es, es1, ee) : {Cl.Term.is_live(_, Bk.Term.App{p, k2, Pg.Program.bytes(r)}) == True{} : Bool}; on_good(es1, p, k2, r, (%ee : {RL.Term.good(k2, _) == True{} : Bool}; g2))),
    Sw.Swap.app{p, s, k2, Pg.Program.bytes(r), Pg.Program.bytes(r), w, SG.refl(rs, Pg.Program.bytes(r)), {==}, {==}}}}

# the type of what the turn hands on
def hand(+ds: List<&2, Bk.Def>, +rq: Bk.Term, +C: Bk.Term, +C1: Bk.Term, +H: Bk.Term, +E: Bk.Term, +E1: Bk.Term, +p: Bk.Quan, +X: Bk.Term, +U: Bk.Term, +kX: {Th.Term.is_closed(X, 0n) == True{} : Bool}, +kU: {Th.Term.is_closed(U, 0n) == True{} : Bool}, cC: TD.ConvD<ds, Ev.Term.inst(C, rq), Bk.Term.Sig{Bk.Quan.Q1{}, H, E}>, cD: TD.ConvD<ds, C1, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, X, U}, E1}>, c: TD.ConvD<ds, C, C1>) -> TD.ConvD<ds, H, Bk.Term.All{p, X, U}>:
  fst(ds, H, E, Bk.Term.All{p, X, U}, Ev.Term.subst(E1, Con{rq, Nil{}}, 1n), RC.same_sig(ds, Bk.Quan.Q1{}, H, E, Bk.Quan.Q1{}, Bk.Term.All{p, X, U}, Ev.Term.subst(E1, Con{rq, Nil{}}, 1n),
    (%Equal.sym(Bk.Term, X, Ev.Term.subst(X, Con{rq, Nil{}}, 0n), MS.closed_any(X, Con{rq, Nil{}}, 0n, kX)) : TD.ConvD<ds, Bk.Term.Sig{Bk.Quan.Q1{}, H, E}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, _, U}, Ev.Term.subst(E1, Con{rq, Nil{}}, 1n)}>;
      %Equal.sym(Bk.Term, U, Ev.Term.subst(U, Con{rq, Nil{}}, 1n), MS.closed_any(U, Con{rq, Nil{}}, 1n, kU)) : TD.ConvD<ds, Bk.Term.Sig{Bk.Quan.Q1{}, H, E}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, Ev.Term.subst(X, Con{rq, Nil{}}, 0n), _}, Ev.Term.subst(E1, Con{rq, Nil{}}, 1n)}>;
      RC.conv(ds, Bk.Term.Sig{Bk.Quan.Q1{}, H, E}, Ev.Term.inst(C, rq), Ev.Term.inst(Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, X, U}, E1}, rq), TD.ConvD.sym(ds, Ev.Term.inst(C, rq), Bk.Term.Sig{Bk.Quan.Q1{}, H, E}, cC),
        RC.conv(ds, Ev.Term.inst(C, rq), Ev.Term.inst(C1, rq), Ev.Term.inst(Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, X, U}, E1}, rq), TD.ConvD.subst(ds, C, C1, c, Con{rq, Nil{}}, 0n), TD.ConvD.subst(ds, C1, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, X, U}, E1}, cD, Con{rq, Nil{}}, 0n))))))

def more.asks(+ds: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +r: List<&2, Word(8n)>, +U: Bk.Term, +k: Bk.Term, +k2: Bk.Term, on: On<ds, rs, es, T, k, k2>, +A1: Bk.Term, +B1: Bk.Term, +R1: Bk.Term, +C1: Bk.Term, +p: Bk.Quan, +X: Bk.Term, +E1: Bk.Term, +cT1: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A1, B1}>, +cB1: TD.ConvD<ds, Ev.Term.inst(B1, Bk.Term.Lab{Ss.Session.name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, R1, C1}>, +cC1: TD.ConvD<ds, C1, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, X, U}, E1}>, +lives: {Ev.Quan.live(p) == True{} : Bool}, +kX: {Th.Term.is_closed(X, 0n) == True{} : Bool}, +kU: {Th.Term.is_closed(U, 0n) == True{} : Bool}, +pr: TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), X>) -> More<ds, rs, es, U, k, k2, r>:
  match on:
    case On{+s, +rq, +H, t, c, pk, ps, gk, gs, g2, w}:
      match t:
        case Asked{+A0, +B0, +R0, +C0, +E0, _, +cT0, +cB0, +cC0}:
          +cH = {hand(ds, rq, C0, C1, H, E0, E1, p, X, U, kX, kU, cC0, cC1, snd(ds, R0, C0, R1, C1, RC.same_sig(ds, Bk.Quan.Q1{}, R0, C0, Bk.Quan.Q1{}, R1, C1,
            RC.conv(ds, Bk.Term.Sig{Bk.Quan.Q1{}, R0, C0}, Ev.Term.inst(B0, Bk.Term.Lab{Ss.Session.name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, R1, C1}, TD.ConvD.sym(ds, Ev.Term.inst(B0, Bk.Term.Lab{Ss.Session.name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, R0, C0}, cB0),
              RC.conv(ds, Ev.Term.inst(B0, Bk.Term.Lab{Ss.Session.name.do()}), Ev.Term.inst(B1, Bk.Term.Lab{Ss.Session.name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, R1, C1}, TD.ConvD.subst(ds, B0, B1, snd(ds, A0, B0, A1, B1, RC.same_sig(ds, Bk.Quan.Q1{}, A0, B0, Bk.Quan.Q1{}, A1, B1, RC.conv(ds, Bk.Term.Sig{Bk.Quan.Q1{}, A0, B0}, T, Bk.Term.Sig{Bk.Quan.Q1{}, A1, B1}, TD.ConvD.sym(ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A0, B0}, cT0), cT1))), Con{Bk.Term.Lab{Ss.Session.name.do()}, Nil{}}, 0n), cB1))))) : TD.ConvD<ds, H, Bk.Term.All{p, X, U}>}
          more.all(rs, ds, es, T, r, U, p, X, k, k2, s, lives, kU, pr, c, RW.at_conv(ds, k, H, Bk.Term.All{p, X, U}, pk, cH), RW.at_conv(ds, s, H, Bk.Term.All{p, X, U}, ps, cH), gk, gs, g2, w, es, {==})

def has_do.is(-G: Type, +ks: List<&2, List<&2, Word(8n)>>, no: {Th.Names.has(ks, Ss.Session.name.do()) == False{} : Bool}, x: VF.IsLab<Bk.Term.Lab{Ss.Session.name.do()}, ks>) -> G:
  match x:
    case VF.IsLab{+j, h, e}:
      K.ft(G, Equal.trans(Bool, True{}, Th.Names.has(ks, Ss.Session.name.do()), False{}, Equal.sym(Bool, Th.Names.has(ks, Ss.Session.name.do()), True{}, (%Equal.cong(Bk.Term, List<&2, Word(8n)>, s => Lab.k(s), Bk.Term.Lab{j}, Bk.Term.Lab{Ss.Session.name.do()}, Equal.sym(Bk.Term, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Lab{j}, e)) : {Th.Names.has(ks, _) == True{} : Bool}; h)), no))

def more.halts(-G: Type, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +T: Bk.Term, -rq: Bk.Term, -H: Bk.Term, t: Asked<ds, T, rq, H>, +ks: List<&2, List<&2, Word(8n)>>, +B1: Bk.Term, cT1: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{ks}, B1}>, no: {Th.Names.has(ks, Ss.Session.name.do()) == False{} : Bool}) -> G:
  match t:
    case Asked{+A0, +B0, +R0, +C0, +E0, pd, +cT0, _, _}:
      has_do.is(G, ks, no, VF.is_lab(ds, book, live, Bk.Term.Lab{Ss.Session.name.do()}, ks, RW.at_conv(ds, Bk.Term.Lab{Ss.Session.name.do()}, A0, Bk.Term.Enu{ks}, pd, fst(ds, A0, B0, Bk.Term.Enu{ks}, B1, RC.same_sig(ds, Bk.Quan.Q1{}, A0, B0, Bk.Quan.Q1{}, Bk.Term.Enu{ks}, B1, RC.conv(ds, Bk.Term.Sig{Bk.Quan.Q1{}, A0, B0}, T, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{ks}, B1}, TD.ConvD.sym(ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A0, B0}, cT0), cT1)))), {==}))

def on_asked(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -k: Bk.Term, -k2: Bk.Term, on: On<ds, rs, es, T, k, k2>) -> Sigma<&2, &2, Bk.Term, rq => Sigma<&2, &2, Bk.Term, H => Asked<ds, T, rq, H>>>:
  match on:
    case On{rq0, rq, H, t, _, _, _, _, _, _, _}:
      (rq, (H, t))

def more.no(-G: Type, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +T: Bk.Term, y: Sigma<&2, &2, Bk.Term, rq => Sigma<&2, &2, Bk.Term, H => Asked<ds, T, rq, H>>>, +ks: List<&2, List<&2, Word(8n)>>, +B1: Bk.Term, cT1: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{ks}, B1}>, no: {Th.Names.has(ks, Ss.Session.name.do()) == False{} : Bool}) -> G:
  match y:
    case (+rq, z):
      match z:
        case (+H, t):
          more.halts(G, ds, book, live, T, rq, H, t, ks, B1, cT1, no)

# the next turns stand for each other
def more(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +T: Bk.Term, +r: List<&2, Word(8n)>, +U: Bk.Term, +k: Bk.Term, +k2: Bk.Term, on: On<ds, rs, es, T, k, k2>, x: Sw.Turn<ds, T, r, U>) -> More<ds, rs, es, U, k, k2, r>:
  match x:
    case Sw.Turn.asks{+A1, +B1, +R1, +C1, +p, +X, +E1, +cT, +cB, +cC, +lives, +kX, +kU, +pr}:
      more.asks(ds, rs, es, T, r, U, k, k2, on, A1, B1, R1, C1, p, X, E1, cT, cB, cC, lives, kX, kU, pr)
    case Sw.Turn.halts{+ks, +B1, cT, no}:
      more.no(More<ds, rs, es, U, k, k2, r>, ds, book, live, T, on_asked(ds, rs, es, T, k, k2, on), ks, B1, cT, no)

# Traces
# ------

# the turns of ds from t give the trace tr
def Turns.Give(-ds: List<&2, Bk.Def>, -as: List<&2, List<&2, Word(8n)>>, -t: Bk.Term, -tr: Ss.Session.Trace) -> Type:
  Sigma<Nat, n => Sigma<List<&2, Nat>, ns => {Ss.Session.gives.turn(ds, as, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, t)), ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}>>

def none_tr(-G: Type, -tr: Ss.Session.Trace, h: {None{} == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> G:
  K.ft(G, (%h : {K.Maybe.is(Ss.Session.Trace, _) == False{} : Bool}; {==}))

def turn_none(as: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -ns: List<&2, Nat>) -> {Ss.Session.gives.turn(ds, as, None{}, ns) == None{} : Maybe<&2, Ss.Session.Trace>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def turn_halt(as: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -x: List<&2, Word(8n)>, -ns: List<&2, Nat>) -> {Ss.Session.gives.turn(ds, as, Some{Ss.Session.Step.halt{x}}, ns) == Some{Ss.Session.Trace.halt{Nil{}, x}} : Maybe<&2, Ss.Session.Trace>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the run that a turn starts with ends at the value v, which gives the step s
type Stop<-ds: List<&2, Bk.Def>, -as: List<&2, List<&2, Word(8n)>>, -t: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace> is Data:
  Stop{n: Nat, v: Bk.Term, s: Ss.Session.Step, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{s} : Maybe<&2, Ss.Session.Step>}, h: {Ss.Session.gives.turn(ds, as, Some{s}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}}

def stop.s(m: Maybe<&2, Ss.Session.Step>, +ds: List<&2, Bk.Def>, +as: List<&2, List<&2, Word(8n)>>, -t: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, +n: Nat, +v: Bk.Term, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == m : Maybe<&2, Ss.Session.Step>}, h: {Ss.Session.gives.turn(ds, as, m, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Stop<ds, as, t, ns, tr>:
  match m:
    case None{}:
      none_tr(Stop<ds, as, t, ns, tr>, tr, (%turn_none(as, ds, ns) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h))
    case Some{+s}:
      Stop{n, v, s, e, vv, eu, h}

def stop.v(b: Bool, +ds: List<&2, Bk.Def>, +as: List<&2, List<&2, Word(8n)>>, -t: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, +n: Nat, +v: Bk.Term, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, eb: {Ev.Eval.vals(ds, v, False{}) == b : Bool}, h: {Ss.Session.gives.turn(ds, as, Ss.Session.step_of.if(b, v), ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Stop<ds, as, t, ns, tr>:
  match b:
    case True{}:
      stop.s(Ss.Session.unstep(v), ds, as, t, ns, tr, n, v, e, eb, {==}, h)
    case False{}:
      none_tr(Stop<ds, as, t, ns, tr>, tr, (%turn_none(as, ds, ns) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h))

def stop.r(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +as: List<&2, List<&2, Word(8n)>>, -t: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, +n: Nat, e: {Ev.Eval.steps(n, ds, t) == m : Maybe<Bk.Term>}, h: {Ss.Session.gives.turn(ds, as, Ss.Session.step_of(ds, m), ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Stop<ds, as, t, ns, tr>:
  match m:
    case None{}:
      none_tr(Stop<ds, as, t, ns, tr>, tr, (%turn_none(as, ds, ns) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h))
    case Some{+v}:
      stop.v(Ev.Eval.vals(ds, v, False{}), ds, as, t, ns, tr, n, v, e, {==}, h)

# and back: a turn from the end of its run
def turn_from(+ds: List<&2, Bk.Def>, -as: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, +n: Nat, +v: Bk.Term, -s: Ss.Session.Step, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{s} : Maybe<&2, Ss.Session.Step>}, h: {Ss.Session.gives.turn(ds, as, Some{s}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> {Ss.Session.gives.turn(ds, as, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, t)), ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}:
  %Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(n, ds, t), Some{v}, e) : {Ss.Session.gives.turn(ds, as, Ss.Session.step_of(ds, _), ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}
  %Equal.sym(Bool, Ev.Eval.vals(ds, v, False{}), True{}, vv) : {Ss.Session.gives.turn(ds, as, Ss.Session.step_of.if(_, v), ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}
  %Equal.sym(Maybe<&2, Ss.Session.Step>, Ss.Session.unstep(v), Some{s}, eu) : {Ss.Session.gives.turn(ds, as, _, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}
  h

# the trace of a turn that asks is that of the next turns, with its request in front
type Tail<-req: List<&2, Word(8n)>, -tr: Ss.Session.Trace, -m: Maybe<&2, Ss.Session.Trace>> is Data:
  Tail{t0: Ss.Session.Trace, em: {m == Some{t0} : Maybe<&2, Ss.Session.Trace>}, e: {Ss.Session.trace.cons(req, Some{t0}) == Some{tr} : Maybe<&2, Ss.Session.Trace>}}

def tail(m: Maybe<&2, Ss.Session.Trace>, -req: List<&2, Word(8n)>, -tr: Ss.Session.Trace, h: {Ss.Session.trace.cons(req, m) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Tail<req, tr, m>:
  match m:
    case None{}:
      none_tr(Tail<req, tr, None{}>, tr, h)
    case Some{+t0}:
      Tail{t0, {==}, h}

# a term that is t but for live quantities gives the same trace
def give_as(+ds: List<&2, Bk.Def>, +as: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, +u: Bk.Term, -tr: Ss.Session.Trace, e: {QN.nrm(t) == QN.nrm(u) : Bk.Term}, x: Turns.Give(ds, as, t, tr)) -> Turns.Give(ds, as, u, tr):
  match x:
    case (+n, y):
      match y:
        case (+ns, h):
          (n, (ns, (%QN.traces(as, ds, ns, n, t, u, e) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h)))

# One turn after another
# ----------------------

# es has the same step at the end of its run
type forth.Met<-rs: List<&2, Sw.Rule>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -T: Bk.Term, -t2: Bk.Term, -a: Ss.Session.Step> is Data:
  forth.Met{n: Nat, v: Bk.Term, b: Ss.Session.Step, e: {Ev.Eval.steps(n, es, t2) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(es, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, x: Alike<ds, rs, es, T, a, b>}

def forth.met.to(-rs: List<&2, Sw.Rule>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -T: Bk.Term, -t2: Bk.Term, -a: Ss.Session.Step, +n: Nat, +u: Bk.Term, e: {Ev.Eval.steps(n, es, t2) == Some{u} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(es, u, False{}) == True{} : Bool}, y: To<ds, rs, es, T, a, u>) -> forth.Met<rs, ds, es, T, t2, a>:
  match y:
    case To{+b, eb, x}:
      forth.Met{n, u, b, e, vv, eb, x}

def forth.met.of(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +v: Bk.Term, +a: Ss.Session.Step, +gv: {RL.Term.good(v, ds) == True{} : Bool}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{a} : Maybe<&2, Ss.Session.Step>}, r: RW.Ran<ds, t, v, T>, x: SN.Both<ds, rs, es, T, t, t2>) -> forth.Met<rs, ds, es, T, t2, a>:
  match r x:
    case RW.Ran{+cv, +pv} SN.Both{+n, +u, +e, SN.Met{+z, +c, +pz, +gz, +vz, +w, +sn, +g2, +v2}}:
      forth.met.to(rs, ds, es, T, t2, a, n, u, e, v2, to(ds, SN.book_typed(ds, rs, es, book), SN.book_live(ds, rs, es, book), rs, es, T, v, u, z, pv, gv, vv, RC.conv(ds, z, t, v, TD.ConvD.sym(ds, t, z, c), cv), pz, gz, vz, w, sn, g2, a, eu))

def forth.met(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +n: Nat, +v: Bk.Term, +a: Ss.Session.Step, +e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, +vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{a} : Maybe<&2, Ss.Session.Step>}) -> forth.Met<rs, ds, es, T, t2, a>:
  forth.met.of(rs, ds, es, book, T, t, t2, same, v, a, SN.good(n, ds, SN.book_live(ds, rs, es, book), t, RL.live.good(ds, t, SN.slow_live(ds, rs, es, T, t, t2, same)), v, e), vv, eu, SN.same_ran(ds, rs, es, book, T, t, t2, same, v, n, e), SN.both(ds, rs, es, book, T, t, t2, same))

def forth.halt(+as: List<&2, List<&2, Word(8n)>>, -rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +t2: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, -a: Ss.Session.Step, +b: Ss.Session.Step, +n: Nat, +v: Bk.Term, e: {Ev.Eval.steps(n, es, t2) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(es, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, +x: List<&2, Word(8n)>, +ea: {a == Ss.Session.Step.halt{x} : Ss.Session.Step}, +eb: {b == Ss.Session.Step.halt{x} : Ss.Session.Step}, h: {Ss.Session.gives.turn(ds, as, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Turns.Give(es, as, t2, tr):
  (n, (Nil{}, turn_from(es, as, t2, Nil{}, tr, n, v, b, e, vv, eu,
    (%Equal.sym(Ss.Session.Step, b, Ss.Session.Step.halt{x}, eb) : {Ss.Session.gives.turn(es, as, Some{_}, Nil{}) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      %Equal.sym(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.turn(es, as, Some{Ss.Session.Step.halt{x}}, Nil{}), Some{Ss.Session.Trace.halt{Nil{}, x}}, turn_halt(as, es, x, Nil{})) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      %turn_halt(as, ds, x, ns) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      %ea : {Ss.Session.gives.turn(ds, as, Some{_}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      h))))

def forth.yield(-rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +t2: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, +n: Nat, +v: Bk.Term, +b: Ss.Session.Step, e: {Ev.Eval.steps(n, es, t2) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(es, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, -a: Ss.Session.Step, +req: List<&2, Word(8n)>, +k: Bk.Term, +k2: Bk.Term, +ea: {a == Ss.Session.Step.do{req, k} : Ss.Session.Step}, +eb: {b == Ss.Session.Step.do{req, k2} : Ss.Session.Step}, h: {Ss.Session.gives.turn(ds, Nil{}, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Turns.Give(es, Nil{}, t2, tr):
  (n, (Nil{}, turn_from(es, Nil{}, t2, Nil{}, tr, n, v, b, e, vv, eu,
    (%Equal.sym(Ss.Session.Step, b, Ss.Session.Step.do{req, k2}, eb) : {Ss.Session.gives.turn(es, Nil{}, Some{_}, Nil{}) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      (%ea : {Ss.Session.gives.turn(ds, Nil{}, Some{_}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h)))))

def forth.nil.at(-rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, -T: Bk.Term, +t2: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, +a: Ss.Session.Step, +h: {Ss.Session.gives.turn(ds, Nil{}, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}, x: forth.Met<rs, ds, es, T, t2, a>) -> Turns.Give(es, Nil{}, t2, tr):
  match x:
    case forth.Met{+n, +v, +b, +e, +vv, +eu, Alike.halt{+x1, +e1, +e2}}:
      forth.halt(Nil{}, rs, ds, es, t2, ns, tr, a, b, n, v, e, vv, eu, x1, e1, e2, h)
    case forth.Met{+n, +v, +b, +e, +vv, +eu, Alike.ask{+req, +k, +k2, +e1, +e2, _}}:
      forth.yield(rs, ds, es, t2, ns, tr, n, v, b, e, vv, eu, a, req, k, k2, e1, e2, h)

def forth.nil(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, x: Stop<ds, Nil{}, t, ns, tr>) -> Turns.Give(es, Nil{}, t2, tr):
  match x:
    case Stop{+n, +v, +a, +e, +vv, +eu, +h}:
      forth.nil.at(rs, ds, es, T, t2, ns, tr, a, h, forth.met(rs, ds, es, book, T, t, t2, same, n, v, a, e, vv, eu))

# the turns after the first one
def forth.next(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +U: Bk.Term, +turns: Sw.Turns.Typed(ds, rest, U), +k: Bk.Term, +k2: Bk.Term, +t0: Ss.Session.Trace, x: Turns.Give(ds, rest, Ss.Session.resume(k, r), t0), y: More<ds, rs, es, U, k, k2, r>, rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(ds, rest, t, tr) -> Turns.Give(es, rest, t2, tr)) -> Turns.Give(es, rest, Ss.Session.resume(k2, r), t0):
  match y:
    case More{+p, +lives, +same}:
      give_as(es, rest, Bk.Term.App{p, k2, Pg.Program.bytes(r)}, Ss.Session.resume(k2, r), t0, QN.apps(p, k2, Pg.Program.bytes(r), lives),
        rec(U, Bk.Term.App{p, k, Pg.Program.bytes(r)}, Bk.Term.App{p, k2, Pg.Program.bytes(r)}, same, turns, t0, give_as(ds, rest, Ss.Session.resume(k, r), Bk.Term.App{p, k, Pg.Program.bytes(r)}, t0, Equal.sym(Bk.Term, QN.nrm(Bk.Term.App{p, k, Pg.Program.bytes(r)}), QN.nrm(Ss.Session.resume(k, r)), QN.apps(p, k, Pg.Program.bytes(r), lives)), x)))

def forth.front(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t2: Bk.Term, -tr: Ss.Session.Trace, +req: List<&2, Word(8n)>, +k2: Bk.Term, +t0: Ss.Session.Trace, +n: Nat, +v: Bk.Term, +b: Ss.Session.Step, e: {Ev.Eval.steps(n, es, t2) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(es, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, eb: {b == Ss.Session.Step.do{req, k2} : Ss.Session.Step}, et: {Ss.Session.trace.cons(req, Some{t0}) == Some{tr} : Maybe<&2, Ss.Session.Trace>}, x: Turns.Give(es, rest, Ss.Session.resume(k2, r), t0)) -> Turns.Give(es, Con{r, rest}, t2, tr):
  match x:
    case (+n1, y):
      match y:
        case (+ns1, h):
          (n, (Con{n1, ns1}, turn_from(es, Con{r, rest}, t2, Con{n1, ns1}, tr, n, v, b, e, vv, eu,
            (%Equal.sym(Ss.Session.Step, b, Ss.Session.Step.do{req, k2}, eb) : {Ss.Session.gives.turn(es, Con{r, rest}, Some{_}, Con{n1, ns1}) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
              %Equal.sym(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.turn(es, rest, Ss.Session.step_of(es, Ev.Eval.steps(n1, es, Ss.Session.resume(k2, r))), ns1), Some{t0}, h) : {Ss.Session.trace.cons(req, _) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
              et))))

def forth.asks.tail(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t2: Bk.Term, -tr: Ss.Session.Trace, +U: Bk.Term, +turns: Sw.Turns.Typed(ds, rest, U), +n: Nat, +v: Bk.Term, +b: Ss.Session.Step, e: {Ev.Eval.steps(n, es, t2) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(es, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, +req: List<&2, Word(8n)>, +k: Bk.Term, +k2: Bk.Term, eb: {b == Ss.Session.Step.do{req, k2} : Ss.Session.Step}, y: More<ds, rs, es, U, k, k2, r>, rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(ds, rest, t, tr) -> Turns.Give(es, rest, t2, tr), +n0: Nat, +ns0: List<&2, Nat>, x: Tail<req, tr, Ss.Session.gives.turn(ds, rest, Ss.Session.step_of(ds, Ev.Eval.steps(n0, ds, Ss.Session.resume(k, r))), ns0)>) -> Turns.Give(es, Con{r, rest}, t2, tr):
  match x:
    case Tail{+t0, em, et}:
      forth.front(rs, ds, es, r, rest, t2, tr, req, k2, t0, n, v, b, e, vv, eu, eb, et, forth.next(rs, ds, es, r, rest, U, turns, k, k2, t0, (n0, (ns0, em)), y, rec))

def forth.asks(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +es: List<&2, Bk.Def>, +T: Bk.Term, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t2: Bk.Term, -tr: Ss.Session.Trace, +U: Bk.Term, x: Sw.Turn<ds, T, r, U>, +turns: Sw.Turns.Typed(ds, rest, U), +n: Nat, +v: Bk.Term, +b: Ss.Session.Step, e: {Ev.Eval.steps(n, es, t2) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(es, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, +req: List<&2, Word(8n)>, +k: Bk.Term, +k2: Bk.Term, eb: {b == Ss.Session.Step.do{req, k2} : Ss.Session.Step}, on: On<ds, rs, es, T, k, k2>, rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(ds, rest, t, tr) -> Turns.Give(es, rest, t2, tr), ns: List<&2, Nat>, h: {Ss.Session.gives.turn(ds, Con{r, rest}, Some{Ss.Session.Step.do{req, k}}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Turns.Give(es, Con{r, rest}, t2, tr):
  match ns:
    case Nil{}:
      none_tr(Turns.Give(es, Con{r, rest}, t2, tr), tr, h)
    case Con{+n0, +ns0}:
      forth.asks.tail(rs, ds, es, r, rest, t2, tr, U, turns, n, v, b, e, vv, eu, req, k, k2, eb, more(ds, book, live, rs, es, T, r, U, k, k2, on, x), rec, n0, ns0, tail(Ss.Session.gives.turn(ds, rest, Ss.Session.step_of(ds, Ev.Eval.steps(n0, ds, Ss.Session.resume(k, r))), ns0), req, tr, h))

def forth.con.at(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +es: List<&2, Bk.Def>, +T: Bk.Term, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t2: Bk.Term, +ns: List<&2, Nat>, -tr: Ss.Session.Trace, +U: Bk.Term, x: Sw.Turn<ds, T, r, U>, +turns: Sw.Turns.Typed(ds, rest, U), rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(ds, rest, t, tr) -> Turns.Give(es, rest, t2, tr), +a: Ss.Session.Step, h: {Ss.Session.gives.turn(ds, Con{r, rest}, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}, y: forth.Met<rs, ds, es, T, t2, a>) -> Turns.Give(es, Con{r, rest}, t2, tr):
  match y:
    case forth.Met{+n, +v, +b, +e, +vv, +eu, Alike.halt{+x1, +e1, +e2}}:
      forth.halt(Con{r, rest}, rs, ds, es, t2, ns, tr, a, b, n, v, e, vv, eu, x1, e1, e2, h)
    case forth.Met{+n, +v, +b, +e, +vv, +eu, Alike.ask{+req, +k, +k2, +e1, +e2, on}}:
      forth.asks(rs, ds, book, live, es, T, r, rest, t2, tr, U, x, turns, n, v, b, e, vv, eu, req, k, k2, e2, on, rec, ns, (%e1 : {Ss.Session.gives.turn(ds, Con{r, rest}, Some{_}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h))

def forth.con.turns(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, -tr: Ss.Session.Trace, turns: Sw.Turns.Typed(ds, Con{r, rest}, T), rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(ds, rest, t, tr) -> Turns.Give(es, rest, t2, tr), +a: Ss.Session.Step, h: {Ss.Session.gives.turn(ds, Con{r, rest}, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}, y: forth.Met<rs, ds, es, T, t2, a>) -> Turns.Give(es, Con{r, rest}, t2, tr):
  match turns:
    case (+U, z):
      match z:
        case (+x, +more1):
          forth.con.at(rs, ds, SN.book_typed(ds, rs, es, book), SN.book_live(ds, rs, es, book), es, T, r, rest, t2, ns, tr, U, x, more1, rec, a, h, y)

def forth.con(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, -tr: Ss.Session.Trace, +turns: Sw.Turns.Typed(ds, Con{r, rest}, T), rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(ds, rest, t, tr) -> Turns.Give(es, rest, t2, tr), x: Stop<ds, Con{r, rest}, t, ns, tr>) -> Turns.Give(es, Con{r, rest}, t2, tr):
  match x:
    case Stop{+n, +v, +a, +e, +vv, +eu, +h}:
      forth.con.turns(rs, ds, es, book, T, t, t2, same, r, rest, ns, tr, turns, rec, a, h, forth.met(rs, ds, es, book, T, t, t2, same, n, v, a, e, vv, eu))

def forth.nil.run(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, -tr: Ss.Session.Trace, x: Turns.Give(ds, Nil{}, t, tr)) -> Turns.Give(es, Nil{}, t2, tr):
  match x:
    case (+n, y):
      match y:
        case (+ns, h):
          forth.nil(rs, ds, es, book, T, t, t2, same, ns, tr, stop.r(Ev.Eval.steps(n, ds, t), ds, Nil{}, t, ns, tr, n, {==}, h))

def forth.con.run(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, +turns: Sw.Turns.Typed(ds, Con{r, rest}, T), rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(ds, rest, t, tr) -> Turns.Give(es, rest, t2, tr), x: Turns.Give(ds, Con{r, rest}, t, tr)) -> Turns.Give(es, Con{r, rest}, t2, tr):
  match x:
    case (+n, y):
      match y:
        case (+ns, h):
          forth.con(rs, ds, es, book, T, t, t2, same, r, rest, ns, tr, turns, rec, stop.r(Ev.Eval.steps(n, ds, t), ds, Con{r, rest}, t, ns, tr, n, {==}, h))

# the traces of ds are traces of es
def forth(as: List<&2, List<&2, Word(8n)>>, +rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +turns: Sw.Turns.Typed(ds, as, T), +tr: Ss.Session.Trace, x: Turns.Give(ds, as, t, tr)) -> Turns.Give(es, as, t2, tr):
  match as:
    case Nil{}:
      forth.nil.run(rs, ds, es, book, T, t, t2, same, tr, x)
    case Con{+r, +rest}:
      forth.con.run(rs, ds, es, book, T, t, t2, same, r, rest, tr, turns, (T1 => u => u2 => sm => tu => t0 => y => forth(rest, rs, ds, es, book, T1, u, u2, sm, tu, t0, y)), x)

# ds has the same step at the end of its run
type back.Met<-rs: List<&2, Sw.Rule>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -T: Bk.Term, -t: Bk.Term, -a: Ss.Session.Step> is Data:
  back.Met{n: Nat, v: Bk.Term, b: Ss.Session.Step, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, x: Alike<ds, rs, es, T, b, a>}

def back.met.of(-rs: List<&2, Sw.Rule>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -T: Bk.Term, -t: Bk.Term, -a: Ss.Session.Step, +n: Nat, +v: Bk.Term, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, y: Of<ds, rs, es, T, v, a>) -> back.Met<rs, ds, es, T, t, a>:
  match y:
    case Of{+b, eb, x}:
      back.Met{n, v, b, e, vv, eb, x}

def back.met.at(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +u: Bk.Term, +a: Ss.Session.Step, eu: {Ss.Session.unstep(u) == Some{a} : Maybe<&2, Ss.Session.Step>}, x: SN.Met<ds, rs, es, T, t, u>, y: RW.Ended<ds, t, T>) -> back.Met<rs, ds, es, T, t, a>:
  match x y:
    case SN.Met{+z, +c, +pz, +gz, +vz, +w, +sn, +g2, _} RW.Ended{+n, +v, +e, +cv, +pv, +vv}:
      back.met.of(rs, ds, es, T, t, a, n, v, e, vv, of(ds, SN.book_typed(ds, rs, es, book), SN.book_live(ds, rs, es, book), rs, es, T, v, u, z, pv,
        SN.good(n, ds, SN.book_live(ds, rs, es, book), t, RL.live.good(ds, t, SN.slow_live(ds, rs, es, T, t, t2, same)), v, e), vv, RC.conv(ds, z, t, v, TD.ConvD.sym(ds, t, z, c), cv), pz, gz, vz, w, sn, g2, a, eu))

def back.run(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +n: Nat, +u: Bk.Term, e: {Ev.Eval.steps(n, es, t2) == Some{u} : Maybe<Bk.Term>}, +vu: {Ev.Eval.vals(es, u, False{}) == True{} : Bool}, bk: Sw.Swapped<ds, rs, es>) -> SN.Met<ds, rs, es, T, t, u>:
  match bk:
    case Sw.Swapped{+typed, +live, +short, +hold, +defs, +live2, _}:
      SN.met(ds, typed, live, short, rs, hold, es, defs, SR.rules_closed(ds, rs, hold), live2, T, t, t2, u, same, n, e, (s => w => p => g => c => vu))

def back.met(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +n: Nat, +u: Bk.Term, +a: Ss.Session.Step, +e: {Ev.Eval.steps(n, es, t2) == Some{u} : Maybe<Bk.Term>}, +vu: {Ev.Eval.vals(es, u, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(u) == Some{a} : Maybe<&2, Ss.Session.Step>}) -> back.Met<rs, ds, es, T, t, a>:
  back.met.at(rs, ds, es, book, T, t, t2, same, u, a, eu, back.run(rs, ds, es, book, T, t, t2, same, n, u, e, vu, book), SN.ended(ds, rs, es, book, T, t, t2, same))

def back.halt(+as: List<&2, List<&2, Word(8n)>>, -rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +t: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, -a: Ss.Session.Step, +b: Ss.Session.Step, +n: Nat, +v: Bk.Term, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, +x: List<&2, Word(8n)>, +ea: {a == Ss.Session.Step.halt{x} : Ss.Session.Step}, +eb: {b == Ss.Session.Step.halt{x} : Ss.Session.Step}, h: {Ss.Session.gives.turn(es, as, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Turns.Give(ds, as, t, tr):
  (n, (Nil{}, turn_from(ds, as, t, Nil{}, tr, n, v, b, e, vv, eu,
    (%Equal.sym(Ss.Session.Step, b, Ss.Session.Step.halt{x}, eb) : {Ss.Session.gives.turn(ds, as, Some{_}, Nil{}) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      %Equal.sym(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.turn(ds, as, Some{Ss.Session.Step.halt{x}}, Nil{}), Some{Ss.Session.Trace.halt{Nil{}, x}}, turn_halt(as, ds, x, Nil{})) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      %turn_halt(as, es, x, ns) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      %ea : {Ss.Session.gives.turn(es, as, Some{_}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      h))))

def back.yield(-rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +t: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, +n: Nat, +v: Bk.Term, +b: Ss.Session.Step, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, -a: Ss.Session.Step, +req: List<&2, Word(8n)>, +k2: Bk.Term, +k: Bk.Term, +ea: {a == Ss.Session.Step.do{req, k2} : Ss.Session.Step}, +eb: {b == Ss.Session.Step.do{req, k} : Ss.Session.Step}, h: {Ss.Session.gives.turn(es, Nil{}, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Turns.Give(ds, Nil{}, t, tr):
  (n, (Nil{}, turn_from(ds, Nil{}, t, Nil{}, tr, n, v, b, e, vv, eu,
    (%Equal.sym(Ss.Session.Step, b, Ss.Session.Step.do{req, k}, eb) : {Ss.Session.gives.turn(ds, Nil{}, Some{_}, Nil{}) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
      (%ea : {Ss.Session.gives.turn(es, Nil{}, Some{_}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h)))))

def back.nil.at(-rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, -T: Bk.Term, +t: Bk.Term, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, +a: Ss.Session.Step, +h: {Ss.Session.gives.turn(es, Nil{}, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}, x: back.Met<rs, ds, es, T, t, a>) -> Turns.Give(ds, Nil{}, t, tr):
  match x:
    case back.Met{+n, +v, +b, +e, +vv, +eu, Alike.halt{+x1, +e1, +e2}}:
      back.halt(Nil{}, rs, ds, es, t, ns, tr, a, b, n, v, e, vv, eu, x1, e2, e1, h)
    case back.Met{+n, +v, +b, +e, +vv, +eu, Alike.ask{+req, +k, +k2, +e1, +e2, _}}:
      back.yield(rs, ds, es, t, ns, tr, n, v, b, e, vv, eu, a, req, k2, k, e2, e1, h)

def back.nil(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, -ns: List<&2, Nat>, -tr: Ss.Session.Trace, x: Stop<es, Nil{}, t2, ns, tr>) -> Turns.Give(ds, Nil{}, t, tr):
  match x:
    case Stop{+n, +v, +a, +e, +vv, +eu, +h}:
      back.nil.at(rs, ds, es, T, t, ns, tr, a, h, back.met(rs, ds, es, book, T, t, t2, same, n, v, a, e, vv, eu))

# the turns after the first one
def back.next(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +U: Bk.Term, +turns: Sw.Turns.Typed(ds, rest, U), +k: Bk.Term, +k2: Bk.Term, +t0: Ss.Session.Trace, x: Turns.Give(es, rest, Ss.Session.resume(k2, r), t0), y: More<ds, rs, es, U, k, k2, r>, rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(es, rest, t2, tr) -> Turns.Give(ds, rest, t, tr)) -> Turns.Give(ds, rest, Ss.Session.resume(k, r), t0):
  match y:
    case More{+p, +lives, +same}:
      give_as(ds, rest, Bk.Term.App{p, k, Pg.Program.bytes(r)}, Ss.Session.resume(k, r), t0, QN.apps(p, k, Pg.Program.bytes(r), lives),
        rec(U, Bk.Term.App{p, k, Pg.Program.bytes(r)}, Bk.Term.App{p, k2, Pg.Program.bytes(r)}, same, turns, t0, give_as(es, rest, Ss.Session.resume(k2, r), Bk.Term.App{p, k2, Pg.Program.bytes(r)}, t0, Equal.sym(Bk.Term, QN.nrm(Bk.Term.App{p, k2, Pg.Program.bytes(r)}), QN.nrm(Ss.Session.resume(k2, r)), QN.apps(p, k2, Pg.Program.bytes(r), lives)), x)))

def back.front(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, -tr: Ss.Session.Trace, +req: List<&2, Word(8n)>, +k: Bk.Term, +t0: Ss.Session.Trace, +n: Nat, +v: Bk.Term, +b: Ss.Session.Step, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, eb: {b == Ss.Session.Step.do{req, k} : Ss.Session.Step}, et: {Ss.Session.trace.cons(req, Some{t0}) == Some{tr} : Maybe<&2, Ss.Session.Trace>}, x: Turns.Give(ds, rest, Ss.Session.resume(k, r), t0)) -> Turns.Give(ds, Con{r, rest}, t, tr):
  match x:
    case (+n1, y):
      match y:
        case (+ns1, h):
          (n, (Con{n1, ns1}, turn_from(ds, Con{r, rest}, t, Con{n1, ns1}, tr, n, v, b, e, vv, eu,
            (%Equal.sym(Ss.Session.Step, b, Ss.Session.Step.do{req, k}, eb) : {Ss.Session.gives.turn(ds, Con{r, rest}, Some{_}, Con{n1, ns1}) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
              %Equal.sym(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.turn(ds, rest, Ss.Session.step_of(ds, Ev.Eval.steps(n1, ds, Ss.Session.resume(k, r))), ns1), Some{t0}, h) : {Ss.Session.trace.cons(req, _) == Some{tr} : Maybe<&2, Ss.Session.Trace>};
              et))))

def back.asks.tail(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, -tr: Ss.Session.Trace, +U: Bk.Term, +turns: Sw.Turns.Typed(ds, rest, U), +n: Nat, +v: Bk.Term, +b: Ss.Session.Step, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, +req: List<&2, Word(8n)>, +k: Bk.Term, +k2: Bk.Term, eb: {b == Ss.Session.Step.do{req, k} : Ss.Session.Step}, y: More<ds, rs, es, U, k, k2, r>, rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(es, rest, t2, tr) -> Turns.Give(ds, rest, t, tr), +n0: Nat, +ns0: List<&2, Nat>, x: Tail<req, tr, Ss.Session.gives.turn(es, rest, Ss.Session.step_of(es, Ev.Eval.steps(n0, es, Ss.Session.resume(k2, r))), ns0)>) -> Turns.Give(ds, Con{r, rest}, t, tr):
  match x:
    case Tail{+t0, em, et}:
      back.front(rs, ds, es, r, rest, t, tr, req, k, t0, n, v, b, e, vv, eu, eb, et, back.next(rs, ds, es, r, rest, U, turns, k, k2, t0, (n0, (ns0, em)), y, rec))

def back.asks(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +es: List<&2, Bk.Def>, +T: Bk.Term, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, -tr: Ss.Session.Trace, +U: Bk.Term, x: Sw.Turn<ds, T, r, U>, +turns: Sw.Turns.Typed(ds, rest, U), +n: Nat, +v: Bk.Term, +b: Ss.Session.Step, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, vv: {Ev.Eval.vals(ds, v, False{}) == True{} : Bool}, eu: {Ss.Session.unstep(v) == Some{b} : Maybe<&2, Ss.Session.Step>}, +req: List<&2, Word(8n)>, +k: Bk.Term, +k2: Bk.Term, eb: {b == Ss.Session.Step.do{req, k} : Ss.Session.Step}, on: On<ds, rs, es, T, k, k2>, rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(es, rest, t2, tr) -> Turns.Give(ds, rest, t, tr), ns: List<&2, Nat>, h: {Ss.Session.gives.turn(es, Con{r, rest}, Some{Ss.Session.Step.do{req, k2}}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Turns.Give(ds, Con{r, rest}, t, tr):
  match ns:
    case Nil{}:
      none_tr(Turns.Give(ds, Con{r, rest}, t, tr), tr, h)
    case Con{+n0, +ns0}:
      back.asks.tail(rs, ds, es, r, rest, t, tr, U, turns, n, v, b, e, vv, eu, req, k, k2, eb, more(ds, book, live, rs, es, T, r, U, k, k2, on, x), rec, n0, ns0, tail(Ss.Session.gives.turn(es, rest, Ss.Session.step_of(es, Ev.Eval.steps(n0, es, Ss.Session.resume(k2, r))), ns0), req, tr, h))

def back.con.at(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +es: List<&2, Bk.Def>, +T: Bk.Term, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, +ns: List<&2, Nat>, -tr: Ss.Session.Trace, +U: Bk.Term, x: Sw.Turn<ds, T, r, U>, +turns: Sw.Turns.Typed(ds, rest, U), rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(es, rest, t2, tr) -> Turns.Give(ds, rest, t, tr), +a: Ss.Session.Step, h: {Ss.Session.gives.turn(es, Con{r, rest}, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}, y: back.Met<rs, ds, es, T, t, a>) -> Turns.Give(ds, Con{r, rest}, t, tr):
  match y:
    case back.Met{+n, +v, +b, +e, +vv, +eu, Alike.halt{+x1, +e1, +e2}}:
      back.halt(Con{r, rest}, rs, ds, es, t, ns, tr, a, b, n, v, e, vv, eu, x1, e2, e1, h)
    case back.Met{+n, +v, +b, +e, +vv, +eu, Alike.ask{+req, +k, +k2, +e1, +e2, on}}:
      back.asks(rs, ds, book, live, es, T, r, rest, t, tr, U, x, turns, n, v, b, e, vv, eu, req, k, k2, e1, on, rec, ns, (%e2 : {Ss.Session.gives.turn(es, Con{r, rest}, Some{_}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h))

def back.con.turns(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, -tr: Ss.Session.Trace, turns: Sw.Turns.Typed(ds, Con{r, rest}, T), rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(es, rest, t2, tr) -> Turns.Give(ds, rest, t, tr), +a: Ss.Session.Step, h: {Ss.Session.gives.turn(es, Con{r, rest}, Some{a}, ns) == Some{tr} : Maybe<&2, Ss.Session.Trace>}, y: back.Met<rs, ds, es, T, t, a>) -> Turns.Give(ds, Con{r, rest}, t, tr):
  match turns:
    case (+U, z):
      match z:
        case (+x, +more1):
          back.con.at(rs, ds, SN.book_typed(ds, rs, es, book), SN.book_live(ds, rs, es, book), es, T, r, rest, t, ns, tr, U, x, more1, rec, a, h, y)

def back.con(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, -tr: Ss.Session.Trace, +turns: Sw.Turns.Typed(ds, Con{r, rest}, T), rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(es, rest, t2, tr) -> Turns.Give(ds, rest, t, tr), x: Stop<es, Con{r, rest}, t2, ns, tr>) -> Turns.Give(ds, Con{r, rest}, t, tr):
  match x:
    case Stop{+n, +v, +a, +e, +vv, +eu, +h}:
      back.con.turns(rs, ds, es, book, T, t, t2, same, r, rest, ns, tr, turns, rec, a, h, back.met(rs, ds, es, book, T, t, t2, same, n, v, a, e, vv, eu))

def back.nil.run(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, -tr: Ss.Session.Trace, x: Turns.Give(es, Nil{}, t2, tr)) -> Turns.Give(ds, Nil{}, t, tr):
  match x:
    case (+n, y):
      match y:
        case (+ns, h):
          back.nil(rs, ds, es, book, T, t, t2, same, ns, tr, stop.r(Ev.Eval.steps(n, es, t2), es, Nil{}, t2, ns, tr, n, {==}, h))

def back.con.run(+rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, +turns: Sw.Turns.Typed(ds, Con{r, rest}, T), rec: @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Sw.Same<ds, rs, es, T, t, t2> -> @+turns: Sw.Turns.Typed(ds, rest, T) -> @+tr: Ss.Session.Trace -> Turns.Give(es, rest, t2, tr) -> Turns.Give(ds, rest, t, tr), x: Turns.Give(es, Con{r, rest}, t2, tr)) -> Turns.Give(ds, Con{r, rest}, t, tr):
  match x:
    case (+n, y):
      match y:
        case (+ns, h):
          back.con(rs, ds, es, book, T, t, t2, same, r, rest, ns, tr, turns, rec, stop.r(Ev.Eval.steps(n, es, t2), es, Con{r, rest}, t2, ns, tr, n, {==}, h))

# the traces of es are traces of ds
def back(as: List<&2, List<&2, Word(8n)>>, +rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +turns: Sw.Turns.Typed(ds, as, T), +tr: Ss.Session.Trace, x: Turns.Give(es, as, t2, tr)) -> Turns.Give(ds, as, t, tr):
  match as:
    case Nil{}:
      back.nil.run(rs, ds, es, book, T, t, t2, same, tr, x)
    case Con{+r, +rest}:
      back.con.run(rs, ds, es, book, T, t, t2, same, r, rest, tr, turns, (T1 => u => u2 => sm => tu => t0 => y => back(rest, rs, ds, es, book, T1, u, u2, sm, tu, t0, y)), x)

# Claim.same_session
# ------------------

def give_of(ns: List<&2, Nat>, -ds: List<&2, Bk.Def>, -i: List<&2, Word(8n)>, -as: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, h: {Ss.Session.gives.of(Some{ds}, ns, i, as) == Some{tr} : Maybe<&2, Ss.Session.Trace>}) -> Turns.Give(ds, as, Pg.Program.start(i), tr):
  match ns:
    case Nil{}:
      none_tr(Turns.Give(ds, as, Pg.Program.start(i), tr), tr, h)
    case Con{+n, +rest}:
      (n, (rest, h))

def of_give(-ds: List<&2, Bk.Def>, -i: List<&2, Word(8n)>, -as: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, x: Turns.Give(ds, as, Pg.Program.start(i), tr)) -> Sw.Traces(ds, i, as, tr):
  match x:
    case (+n, y):
      match y:
        case (+ns, h):
          (Con{n, ns}, h)

def give_at(-ds: List<&2, Bk.Def>, -i: List<&2, Word(8n)>, -as: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, x: Sw.Traces(ds, i, as, tr)) -> Turns.Give(ds, as, Pg.Program.start(i), tr):
  match x:
    case (+ns, h):
      give_of(ns, ds, i, as, tr, h)

def same_session() -> Sw.Claim.same_session():
  +ds => +rs => +es => +book => +q => +lives => +i => +as => +T => +typed => +turns => +live => +live2 => +tr =>
    +t = {Sw.Main.at(q, i) : Bk.Term}
    +z = {Pg.Program.start(i) : Bk.Term}
    +e = {SG.start_nrm(q, i, lives) : {QN.nrm(t) == QN.nrm(z) : Bk.Term}}
    +d = {Equal.sym(Bk.Term, QN.nrm(t), QN.nrm(z), e) : {QN.nrm(z) == QN.nrm(t) : Bk.Term}}
    +s = {SG.same(ds, rs, es, T, t, typed, SG.start_live(q, i, ds, lives, live), SG.start_live(q, i, es, lives, live2)) : Sw.Same<ds, rs, es, T, t, t>}
    ((h => of_give(es, i, as, tr, give_as(es, as, t, z, tr, e, forth(as, rs, ds, es, book, T, t, t, s, turns, tr, give_as(ds, as, z, t, tr, d, give_at(ds, i, as, tr, h)))))),
     (h => of_give(ds, i, as, tr, give_as(ds, as, t, z, tr, e, back(as, rs, ds, es, book, T, t, t, s, turns, tr, give_as(es, as, z, t, tr, d, give_at(es, i, as, tr, h)))))))
