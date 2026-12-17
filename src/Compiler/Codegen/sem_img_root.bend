# compiler: an image cell that reads as a closed value is a static root (SS view)
#
# sir.img.root: the statement of sem_expr_main2's sx2.img.root (sir.Closed is a copy of sx2.Closed),
# proven here without sem_expr_main*, so that expr, tree and the ops files can all import it.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Cir/simulation_numbers.bend as Z
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/header/spec.bend as Hs
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/heap/view.bend as HpV
import ../Machine/routines/walk.bend as WK
import ./impl.bend as Cg
import ./sem_spec.bend as SS

# Closed values (copy of sx2.Closed)
# ----------------------------------

def sir.Closed(v: Bk.Term) -> Bool:
  match v:
    case Bk.Term.Ref{_}:
      True{}
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Enu{_}:
      True{}
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      False{}
    case Bk.Term.Tup{_, a, b}:
      Cg.Cg.is_closed_val(a) && Cg.Cg.is_closed_val(b)
    case _:
      False{}

def sir.closed.of_cv(v: Bk.Term, +h: {Cg.Cg.is_closed_val(v) == True{} : Bool}) -> {sir.Closed(v) == True{} : Bool}:
  match v:
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      h
    case Bk.Term.Let{_, _, _}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Min{_, _}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Lam{_, _}:
      h
    case Bk.Term.App{_, _, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Tup{q, _, _}:
      match q:
        case Bk.Quan.Q0{}:
          h
        case Bk.Quan.Q1{}:
          h
        case Bk.Quan.Q2{}:
          h
    case Bk.Term.Prj{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Mat{_, _, _}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{_, _, _}:
      h

# SS.V.keep helpers (copies of view.keep.*)
# -----------------------------------------

def sir.keep.ok(zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.keep(zero, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  Pair({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})):
  match zero r:
    case False{} Some{+u}:
      K.bool.case(SS.V.chk(x, meta, m, c, d, u),
        Pair({False{} == False{} : Bool}, Pair({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})),
        ht =>
          +es = {(%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) :
            {Some{u} == Some{t} : Maybe<&2, Bk.Term>}}
          +ut = HpV.view.maybe.inj(Bk.Term, u, t, es)
          Tuple{{==}, Tuple{es, (%ut : {SS.V.chk(x, meta, m, c, d, _) == True{} : Bool}; ht)}},
        hf =>
          HpV.view.maybe.absurd(Bk.Term,
            Pair({False{} == False{} : Bool}, Pair({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})), t,
            (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case False{} None{}:
      HpV.view.maybe.absurd(Bk.Term,
        Pair({False{} == False{} : Bool}, Pair({None{} == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})), t, e)
    case True{} _:
      HpV.view.maybe.absurd(Bk.Term,
        Pair({True{} == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})), t, e)

def sir.keep.zero(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.keep(zero, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {zero == False{} : Bool}:
  Pair.fst({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}),
    sir.keep.ok(zero, r, x, meta, m, c, d, t, e))

def sir.keep.build(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.keep(zero, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  Pair.fst({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool},
    Pair.snd({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}),
      sir.keep.ok(zero, r, x, meta, m, c, d, t, e)))

def sir.keep.chk(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.keep(zero, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}:
  Pair.snd({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool},
    Pair.snd({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}),
      sir.keep.ok(zero, r, x, meta, m, c, d, t, e)))

def sir.keep.of(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hz: {zero == False{} : Bool}, +hr: {r == Some{t} : Maybe<&2, Bk.Term>}, +hc: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) ->
  {SS.V.keep(zero, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, zero, False{}, hz) : {SS.V.keep(_, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, hr) : {SS.V.keep(False{}, _, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, SS.V.chk(x, meta, m, c, d, t), True{}, hc) : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

# SS.V.tm more gas (copy of Hp.view.more)
# ---------------------------------------

def sir.more(+g: Nat, +h: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.tm(g, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {SS.V.tm(Nat.add(g, h), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      HpV.view.maybe.absurd(Bk.Term, {SS.V.tm(Nat.add(0n, h), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case 1n:
      match h:
        case 0n:
          e
        case 1n+hp:
          +p = Hp.Fd(3n, m, c)
          +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{})
          +sb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e2 => SS.V.tm(1n+hp, x, meta, m, Hp.Fd(2n, m, c), e2),
            e3 => SS.V.tm(1n+hp, x, meta, m, p, e3),
            tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(hp, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(hp, x, meta, m, Hp.Fd(3n, m, p), d2), fn))
          +hz = sir.keep.zero(U32.is_zero(c), rb, x, meta, m, c, d, t, e)
          +eb = sir.keep.build(U32.is_zero(c), rb, x, meta, m, c, d, t, e)
          +hc = sir.keep.chk(U32.is_zero(c), rb, x, meta, m, c, d, t, e)
          +esb = HpV.view.build.mono(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{},
            e2 => SS.V.tm(1n+hp, x, meta, m, Hp.Fd(2n, m, c), e2),
            e3 => SS.V.tm(1n+hp, x, meta, m, p, e3),
            tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(hp, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(hp, x, meta, m, Hp.Fd(3n, m, p), d2), fn), t,
            e2 => a => er => HpV.view.maybe.absurd(Bk.Term, {SS.V.tm(1n+hp, x, meta, m, Hp.Fd(2n, m, c), e2) == Some{a} : Maybe<&2, Bk.Term>}, a, er),
            e3 => a => er => HpV.view.maybe.absurd(Bk.Term, {SS.V.tm(1n+hp, x, meta, m, p, e3) == Some{a} : Maybe<&2, Bk.Term>}, a, er),
            tg => d1 => d2 => fn => res => er =>
              HpV.view.maybe.absurd(Bk.Term, {Hp.V.aux(m, p, tg, SS.V.tm(hp, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(hp, x, meta, m, Hp.Fd(3n, m, p), d2), fn) == Some{res} : Maybe<&2, Bk.Term>}, res, er),
            eb)
          sir.keep.of(U32.is_zero(c), sb, x, meta, m, c, d, t, hz, esb, hc)
    case 2n+f2:
      +p = Hp.Fd(3n, m, c)
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e2),
        e3 => SS.V.tm(1n+f2, x, meta, m, p, e3),
        tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn))
      +sb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+Nat.add(f2, h), x, meta, m, Hp.Fd(2n, m, c), e2),
        e3 => SS.V.tm(1n+Nat.add(f2, h), x, meta, m, p, e3),
        tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(Nat.add(f2, h), x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(Nat.add(f2, h), x, meta, m, Hp.Fd(3n, m, p), d2), fn))
      +hz = sir.keep.zero(U32.is_zero(c), rb, x, meta, m, c, d, t, e)
      +eb = sir.keep.build(U32.is_zero(c), rb, x, meta, m, c, d, t, e)
      +hc = sir.keep.chk(U32.is_zero(c), rb, x, meta, m, c, d, t, e)
      +esb = HpV.view.build.mono(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e2),
        e3 => SS.V.tm(1n+f2, x, meta, m, p, e3),
        tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn),
        e2 => SS.V.tm(1n+Nat.add(f2, h), x, meta, m, Hp.Fd(2n, m, c), e2),
        e3 => SS.V.tm(1n+Nat.add(f2, h), x, meta, m, p, e3),
        tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(Nat.add(f2, h), x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(Nat.add(f2, h), x, meta, m, Hp.Fd(3n, m, p), d2), fn), t,
        e2 => a => er => sir.more(1n+f2, h, x, meta, m, Hp.Fd(2n, m, c), e2, a, er),
        e3 => a => er => sir.more(1n+f2, h, x, meta, m, p, e3, a, er),
        tg => d1 => d2 => fn => res => er =>
          HpV.view.aux.mono(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2),
            SS.V.tm(Nat.add(f2, h), x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(Nat.add(f2, h), x, meta, m, Hp.Fd(3n, m, p), d2), fn, res,
            a => er1 => sir.more(f2, h, x, meta, m, Hp.Fd(2n, m, p), d1, a, er1),
            b => er2 => sir.more(f2, h, x, meta, m, Hp.Fd(3n, m, p), d2, b, er2), er),
        eb)
      sir.keep.of(U32.is_zero(c), sb, x, meta, m, c, d, t, hz, esb, hc)

# Node analysis of a closed value's cell
# --------------------------------------

def sir.not_t(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def sir.t2(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}:
      a
    case _:
      t

def sir.t3(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}:
      b
    case _:
      t

def sir.tup.kids(r2: Maybe<&2, Bk.Term>, r3: Maybe<&2, Bk.Term>, +q2: Bk.Quan, +q0: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +e: {Hp.V.mk2(u => w => Bk.Term.Tup{q2, u, w}, r2, r3) == Some{Bk.Term.Tup{q0, a, b}} : Maybe<&2, Bk.Term>},
  -G: Type, k: @+ea: {r2 == Some{a} : Maybe<&2, Bk.Term>} -> @+eb: {r3 == Some{b} : Maybe<&2, Bk.Term>} -> G) -> G:
  match r2 r3:
    case Some{+a2} Some{+b2}:
      +ei = HpV.view.maybe.inj(Bk.Term, Bk.Term.Tup{q2, a2, b2}, Bk.Term.Tup{q0, a, b}, e)
      k(Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{sir.t2(z)}, Bk.Term.Tup{q2, a2, b2}, Bk.Term.Tup{q0, a, b}, ei),
        Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{sir.t3(z)}, Bk.Term.Tup{q2, a2, b2}, Bk.Term.Tup{q0, a, b}, ei))
    case Some{_} None{}:
      HpV.view.maybe.absurd(Bk.Term, G, Bk.Term.Tup{q0, a, b}, e)
    case None{} _:
      HpV.view.maybe.absurd(Bk.Term, G, Bk.Term.Tup{q0, a, b}, e)

def sir.tup.cl(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +h: {sir.Closed(Bk.Term.Tup{q, a, b}) == True{} : Bool},
  -G: Type, k: @+ha: {sir.Closed(a) == True{} : Bool} -> @+hb: {sir.Closed(b) == True{} : Bool} -> G) -> G:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff(G, h)
    case Bk.Quan.Q1{}:
      k(sir.closed.of_cv(a, K.bool.and_l(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h)),
        sir.closed.of_cv(b, K.bool.and_r(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h)))
    case Bk.Quan.Q2{}:
      k(sir.closed.of_cv(a, K.bool.and_l(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h)),
        sir.closed.of_cv(b, K.bool.and_r(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h)))

# a leaf cell: tag tg != 0, no counted pointers
def sir.leaf(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +etg: {Hp.Tg(m, c) == tg : U32},
  +emask: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hso: {Hp.V.st.ok(m, c) == True{} : Bool},
  +hnz0: {U32.is_zero(tg) == False{} : Bool},
  +hz10: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 1)) == True{} : Bool},
  +hz20: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 2)) == True{} : Bool},
  -G: Type,
  kL: @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
      @+hz1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == True{} : Bool} ->
      @+hz2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == True{} : Bool} ->
      @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G) -> G:
  +etgs = Equal.sym(U32, Hp.Tg(m, c), tg, etg)
  +emks = Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emask)
  +hnz = {(%etgs : {U32.is_zero(_) == False{} : Bool}; hnz0) : {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}}
  +hz1 = {(%emks : {U32.is_zero(U32.and(_, 1)) == True{} : Bool}; %etgs : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == True{} : Bool}; hz10) :
    {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == True{} : Bool}}
  +hz2 = {(%emks : {U32.is_zero(U32.and(_, 2)) == True{} : Bool}; %etgs : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == True{} : Bool}; hz20) :
    {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == True{} : Bool}}
  kL(hnz, hz1, hz2, hso)

# a pair cell (Tup or con): tag tg != 0, both fields counted, no binders
def sir.kk(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +etg: {Hp.Tg(m, c) == tg : U32},
  +emask: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hso: {Hp.V.st.ok(m, c) == True{} : Bool},
  +hnz0: {U32.is_zero(tg) == False{} : Bool},
  +hk10: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 1)) == False{} : Bool},
  +hk20: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 2)) == False{} : Bool},
  +hb20: {Hs.Tbl.bind(tg, 2n) == 0n : Nat},
  +hb30: {Hs.Tbl.bind(tg, 3n) == 0n : Nat},
  ra: Maybe<&2, Bk.Term>, rb: Maybe<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term,
  +ea: {ra == Some{a} : Maybe<&2, Bk.Term>}, +eb: {rb == Some{b} : Maybe<&2, Bk.Term>},
  +hca: {sir.Closed(a) == True{} : Bool}, +hcb: {sir.Closed(b) == True{} : Bool},
  -G: Type,
  kK: @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
      @+hk1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool} ->
      @+hk2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool} ->
      @+hb2: {Hs.Tbl.bind(Hp.Tg(m, c), 2n) == 0n : Nat} ->
      @+hb3: {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat} ->
      @+a: Bk.Term -> @+b: Bk.Term ->
      @+ea: {ra == Some{a} : Maybe<&2, Bk.Term>} ->
      @+eb: {rb == Some{b} : Maybe<&2, Bk.Term>} ->
      @+hca: {sir.Closed(a) == True{} : Bool} -> @+hcb: {sir.Closed(b) == True{} : Bool} ->
      @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G) -> G:
  +etgs = Equal.sym(U32, Hp.Tg(m, c), tg, etg)
  +emks = Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emask)
  +hnz = {(%etgs : {U32.is_zero(_) == False{} : Bool}; hnz0) : {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}}
  +hk1 = {(%emks : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; %etgs : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hk10) :
    {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool}}
  +hk2 = {(%emks : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; %etgs : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk20) :
    {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool}}
  +hb2 = {(%etgs : {Hs.Tbl.bind(_, 2n) == 0n : Nat}; hb20) : {Hs.Tbl.bind(Hp.Tg(m, c), 2n) == 0n : Nat}}
  +hb3 = {(%etgs : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; hb30) : {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat}}
  kK(hnz, hk1, hk2, hb2, hb3, a, b, ea, eb, hca, hcb, hso)

def sir.con(+m: Cr.Cir.Cells, +c: U32, +q0: Bk.Quan, +a: Bk.Term, +b: Bk.Term, ra: Maybe<&2, Bk.Term>, rb: Maybe<&2, Bk.Term>,
  p: &h:Bk.Term -> &tl:Bk.Term -> Pair({Bk.Term.Tup{q0, a, b} == Hp.V.con(h, tl) : Bk.Term},
    Pair({ra == Some{h} : Maybe<&2, Bk.Term>}, {rb == Some{tl} : Maybe<&2, Bk.Term>})),
  +hcl: {sir.Closed(Bk.Term.Tup{q0, a, b}) == True{} : Bool},
  +e22: {Hp.Tg(m, c) == 22 : U32},
  +emask: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hso: {Hp.V.st.ok(m, c) == True{} : Bool},
  -G: Type,
  kK: @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
      @+hk1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool} ->
      @+hk2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool} ->
      @+hb2: {Hs.Tbl.bind(Hp.Tg(m, c), 2n) == 0n : Nat} ->
      @+hb3: {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat} ->
      @+a: Bk.Term -> @+b: Bk.Term ->
      @+ea: {ra == Some{a} : Maybe<&2, Bk.Term>} ->
      @+eb: {rb == Some{b} : Maybe<&2, Bk.Term>} ->
      @+hca: {sir.Closed(a) == True{} : Bool} -> @+hcb: {sir.Closed(b) == True{} : Bool} ->
      @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G) -> G:
  match p:
    case Tuple{+h, p1}:
      match p1:
        case Tuple{+tl, p2}:
          WK.wk.pair_t_elim({Bk.Term.Tup{q0, a, b} == Hp.V.con(h, tl) : Bk.Term},
            Pair({ra == Some{h} : Maybe<&2, Bk.Term>}, {rb == Some{tl} : Maybe<&2, Bk.Term>}), G, p2,
            ec => p3 => WK.wk.pair_elim({ra == Some{h} : Maybe<&2, Bk.Term>}, {rb == Some{tl} : Maybe<&2, Bk.Term>}, G, p3,
              eh => etl => (
                  +hc2 = {(%ec : {sir.Closed(_) == True{} : Bool}; hcl) :
                    {Cg.Cg.is_closed_val(h) && (Cg.Cg.is_closed_val(tl) && True{}) == True{} : Bool}}
                  +hh = K.bool.and_l(Cg.Cg.is_closed_val(h), Cg.Cg.is_closed_val(tl) && True{}, hc2)
                  +htl = K.bool.and_l(Cg.Cg.is_closed_val(tl), True{},
                    K.bool.and_r(Cg.Cg.is_closed_val(h), Cg.Cg.is_closed_val(tl) && True{}, hc2))
                  sir.kk(m, c, 22, e22, emask, hso, {==}, {==}, {==}, {==}, {==}, ra, rb, h, tl, eh, etl,
                    sir.closed.of_cv(h, hh), sir.closed.of_cv(tl, htl), G, kK))))

# the continuations of the node analysis
def sir.KL(+m: Cr.Cir.Cells, +c: U32, -G: Type) -> Type:
  @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
    @+hz1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == True{} : Bool} ->
    @+hz2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == True{} : Bool} ->
    @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G

def sir.KK(+m: Cr.Cir.Cells, +c: U32, +ra: Maybe<&2, Bk.Term>, +rb: Maybe<&2, Bk.Term>, -G: Type) -> Type:
  @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
    @+hk1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool} ->
    @+hk2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool} ->
    @+hb2: {Hs.Tbl.bind(Hp.Tg(m, c), 2n) == 0n : Nat} ->
    @+hb3: {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat} ->
    @+a: Bk.Term -> @+b: Bk.Term ->
    @+ea: {ra == Some{a} : Maybe<&2, Bk.Term>} ->
    @+eb: {rb == Some{b} : Maybe<&2, Bk.Term>} ->
    @+hca: {sir.Closed(a) == True{} : Bool} -> @+hcb: {sir.Closed(b) == True{} : Bool} ->
    @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G

def sir.nb.t(t: Bk.Term, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32,
  -r2: Nat -> Maybe<&2, Bk.Term>, -r3: Nat -> Maybe<&2, Bk.Term>,
  -r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +r20: Maybe<&2, Bk.Term>, +r30: Maybe<&2, Bk.Term>,
  +e20: {r2(0n) == r20 : Maybe<&2, Bk.Term>}, +e30: {r3(0n) == r30 : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p) == Some{t} : Maybe<&2, Bk.Term>},
  +hcl: {sir.Closed(t) == True{} : Bool},
  +etag: {Hp.V.tag.of(Hp.Tg(m, c)) == Hp.V.tag(t) : U32},
  +emask: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hso: {Hp.V.st.ok(m, c) == True{} : Bool},
  -G: Type,
  kL: @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
      @+hz1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == True{} : Bool} ->
      @+hz2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == True{} : Bool} ->
      @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G,
  kK: @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
      @+hk1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool} ->
      @+hk2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool} ->
      @+hb2: {Hs.Tbl.bind(Hp.Tg(m, c), 2n) == 0n : Nat} ->
      @+hb3: {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat} ->
      @+a: Bk.Term -> @+b: Bk.Term ->
      @+ea: {r20 == Some{a} : Maybe<&2, Bk.Term>} ->
      @+eb: {r30 == Some{b} : Maybe<&2, Bk.Term>} ->
      @+hca: {sir.Closed(a) == True{} : Bool} -> @+hcb: {sir.Closed(b) == True{} : Bool} ->
      @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G) -> G:
  match t:
    case Bk.Term.Ref{_}:
      sir.leaf(m, c, 1, WK.wk.v_tag_of_eq(Hp.Tg(m, c), 1, {==}, etag), emask, hso, {==}, {==}, {==}, G, kL)
    case Bk.Term.Lab{_}:
      sir.leaf(m, c, 13, WK.wk.v_tag_of_eq(Hp.Tg(m, c), 13, {==}, etag), emask, hso, {==}, {==}, {==}, G, kL)
    case Bk.Term.Rfl{}:
      sir.leaf(m, c, 17, WK.wk.v_tag_of_eq(Hp.Tg(m, c), 17, {==}, etag), emask, hso, {==}, {==}, {==}, G, kL)
    case Bk.Term.Enu{_}:
      sir.leaf(m, c, 12, WK.wk.v_tag_of_eq(Hp.Tg(m, c), 12, {==}, etag), emask, hso, {==}, {==}, {==}, G, kL)
    case Bk.Term.Tup{+q0, +a, +b}:
      +tg = Hp.Tg(m, c)
      +q = Hp.V.quan(Hp.Qn(m, c))
      K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), sir.KL(m, c, G) -> sir.KK(m, c, r20, r30, G) -> G,
        hin => kl => kk => K.bool.case(U32.is_eq(tg, 22), sir.KL(m, c, G) -> sir.KK(m, c, r20, r30, G) -> G,
          h22 => kl2 => kk2 => (
            +e22 = WK.wk.u32_eq_ok(tg, 22, h22)
            +eb22 = {(%e30 : {Hp.V.mk2(h => tl => Hp.V.con(h, tl), r20, _) == Some{Bk.Term.Tup{q0, a, b}} : Maybe<&2, Bk.Term>};
                %e20 : {Hp.V.mk2(h => tl => Hp.V.con(h, tl), _, r3(0n)) == Some{Bk.Term.Tup{q0, a, b}} : Maybe<&2, Bk.Term>};
                %e22 : {Hp.V.build(U32.to_nat(_), x, m, c, 0n, q, r2, r3, r3p) == Some{Bk.Term.Tup{q0, a, b}} : Maybe<&2, Bk.Term>}; eb) :
              {Hp.V.mk2(h => tl => Hp.V.con(h, tl), r20, r30) == Some{Bk.Term.Tup{q0, a, b}} : Maybe<&2, Bk.Term>}}
            sir.con(m, c, q0, a, b, r20, r30, HpV.view.con.mk2(r20, r30, Bk.Term.Tup{q0, a, b}, eb22),
              hcl, e22, emask, hso, G, kk2)),
          hn22 => kl2 => kk2 => K.bool.case(U32.is_eq(tg, 19), sir.KL(m, c, G) -> G,
            h19 => kl3 => sir.leaf(m, c, 19, WK.wk.u32_eq_ok(tg, 19, h19), emask, hso, {==}, {==}, {==}, G, kl3),
            hn19 => kl3 => K.bool.case(U32.is_eq(tg, 20), sir.KL(m, c, G) -> G,
              h20 => kl4 => sir.leaf(m, c, 20, WK.wk.u32_eq_ok(tg, 20, h20), emask, hso, {==}, {==}, {==}, G, kl4),
              hn20 => kl4 => K.bool.case(U32.is_eq(tg, 21), sir.KL(m, c, G) -> G,
                h21 => kl5 => sir.leaf(m, c, 21, WK.wk.u32_eq_ok(tg, 21, h21), emask, hso, {==}, {==}, {==}, G, kl5),
                hn21 => kl5 => Empty.absurd(G, WK.wk.u32_not_19_22(tg, hin, hn19, hn20, hn21, hn22)))(kl4))(kl3))(kl2))(kl, kk),
        hout => kl => kk => (
          +e10 = {(%hout : {Bool.pick(U32, _, 10, tg) == 10 : U32}; etag) : {tg == 10 : U32}}
          +eb10 = {(%e30 : {Hp.V.mk2(u => w => Bk.Term.Tup{q, u, w}, r20, _) == Some{Bk.Term.Tup{q0, a, b}} : Maybe<&2, Bk.Term>};
              %e20 : {Hp.V.mk2(u => w => Bk.Term.Tup{q, u, w}, _, r3(0n)) == Some{Bk.Term.Tup{q0, a, b}} : Maybe<&2, Bk.Term>};
              %e10 : {Hp.V.build(U32.to_nat(_), x, m, c, 0n, q, r2, r3, r3p) == Some{Bk.Term.Tup{q0, a, b}} : Maybe<&2, Bk.Term>}; eb) :
            {Hp.V.mk2(u => w => Bk.Term.Tup{q, u, w}, r20, r30) == Some{Bk.Term.Tup{q0, a, b}} : Maybe<&2, Bk.Term>}}
          sir.tup.kids(r20, r30, q, q0, a, b, eb10, G, ea => eb3 =>
            sir.tup.cl(q0, a, b, hcl, G, hca => hcb =>
              sir.kk(m, c, 10, e10, emask, hso, {==}, {==}, {==}, {==}, {==}, r20, r30, a, b, ea, eb3, hca, hcb, G, kk)))))(kL, kK)
    case Bk.Term.Var{_}:
      K.bool.ff(G, hcl)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(G, hcl)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(G, hcl)
    case Bk.Term.Typ{_}:
      K.bool.ff(G, hcl)
    case Bk.Term.Min{_, _}:
      K.bool.ff(G, hcl)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(G, hcl)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(G, hcl)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(G, hcl)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(G, hcl)
    case Bk.Term.Prj{_}:
      K.bool.ff(G, hcl)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(G, hcl)
    case Bk.Term.Efq{}:
      K.bool.ff(G, hcl)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(G, hcl)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(G, hcl)

def sir.nb(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  -r2: Nat -> Maybe<&2, Bk.Term>, -r3: Nat -> Maybe<&2, Bk.Term>,
  -r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +r20: Maybe<&2, Bk.Term>, +r30: Maybe<&2, Bk.Term>,
  +e20: {r2(0n) == r20 : Maybe<&2, Bk.Term>}, +e30: {r3(0n) == r30 : Maybe<&2, Bk.Term>},
  +etag: {Hp.V.tag.of(Hp.Tg(m, c)) == Hp.V.tag(t) : U32},
  +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p) == Some{t} : Maybe<&2, Bk.Term>},
  +hc: {SS.V.chk(x, meta, m, c, 0n, t) == True{} : Bool},
  +hcl: {sir.Closed(t) == True{} : Bool},
  -G: Type,
  kL: @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
      @+hz1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == True{} : Bool} ->
      @+hz2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == True{} : Bool} ->
      @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G,
  kK: @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
      @+hk1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool} ->
      @+hk2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool} ->
      @+hb2: {Hs.Tbl.bind(Hp.Tg(m, c), 2n) == 0n : Nat} ->
      @+hb3: {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat} ->
      @+a: Bk.Term -> @+b: Bk.Term ->
      @+ea: {r20 == Some{a} : Maybe<&2, Bk.Term>} ->
      @+eb: {r30 == Some{b} : Maybe<&2, Bk.Term>} ->
      @+hca: {sir.Closed(a) == True{} : Bool} -> @+hcb: {sir.Closed(b) == True{} : Bool} ->
      @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G) -> G:
  +c1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +c2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +c3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +c4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +c5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +c6 = SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, t)
  +c7 = Hp.V.fv.ok(m, c)
  +c8 = Hp.V.st.ok(m, c)
  +hso = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, hc)
  +h7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, hc)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h7)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +h1 = K.bool.and_l(c1, c2, h2)
  +hnb = sir.not_t(Hp.Fl(m, c, Mc.F.build()), h1)
  +emask = HpV.view.mask.no_build(m, c, hnb)
  sir.nb.t(t, x, m, c, r2, r3, r3p, r20, r30, e20, e30, eb, hcl, etag, emask, hso, G, kL, kK)

def sir.node(+f: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +e: {SS.V.tm(1n+f, x, meta, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hcl: {sir.Closed(t) == True{} : Bool},
  -G: Type,
  kL: @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
      @+hz1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == True{} : Bool} ->
      @+hz2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == True{} : Bool} ->
      @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G,
  kK: @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} ->
      @+hk1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool} ->
      @+hk2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool} ->
      @+hb2: {Hs.Tbl.bind(Hp.Tg(m, c), 2n) == 0n : Nat} ->
      @+hb3: {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat} ->
      @+a: Bk.Term -> @+b: Bk.Term ->
      @+ea: {SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, c), 0n) == Some{a} : Maybe<&2, Bk.Term>} ->
      @+eb: {SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, c), 0n) == Some{b} : Maybe<&2, Bk.Term>} ->
      @+hca: {sir.Closed(a) == True{} : Bool} -> @+hcb: {sir.Closed(b) == True{} : Bool} ->
      @+hso: {Hp.V.st.ok(m, c) == True{} : Bool} -> G) -> G:
  match f:
    case 0n:
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{})
      +eb = sir.keep.build(U32.is_zero(c), rb, x, meta, m, c, 0n, t, e)
      +hc = sir.keep.chk(U32.is_zero(c), rb, x, meta, m, c, 0n, t, e)
      +etag = HpV.view.build.tag(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{},
        tg => d1 => d2 => fn => res => er =>
          HpV.view.maybe.absurd(Bk.Term, (&a:Bk.Term -> &b:Bk.Term -> {fn(a, b) == Some{res} : Maybe<&2, Bk.Term>}), res, er),
        t, {==}, eb)
      sir.nb(x, meta, m, c, t, e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{}, None{}, None{}, {==}, {==}, etag,
        eb, hc, hcl, G, kL, kK)
    case 1n+(+f2):
      +p = Hp.Fd(3n, m, c)
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e2),
        e3 => SS.V.tm(1n+f2, x, meta, m, p, e3),
        tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn))
      +eb = sir.keep.build(U32.is_zero(c), rb, x, meta, m, c, 0n, t, e)
      +hc = sir.keep.chk(U32.is_zero(c), rb, x, meta, m, c, 0n, t, e)
      +etag = HpV.view.build.tag(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e2),
        e3 => SS.V.tm(1n+f2, x, meta, m, p, e3),
        tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn),
        tg => d1 => d2 => fn => res => er =>
          HpV.view.aux.pair(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn, res, er),
        t, {==}, eb)
      sir.nb(x, meta, m, c, t,
        e2 => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e2),
        e3 => SS.V.tm(1n+f2, x, meta, m, p, e3),
        tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn),
        SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), 0n), SS.V.tm(1n+f2, x, meta, m, p, 0n), {==}, {==}, etag,
        eb, hc, hcl, G, kL, kK)

# rc, cells and STATIC of a closed value's read
# ---------------------------------------------

def sir.rc.l(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hz1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == True{} : Bool},
  +hz2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == True{} : Bool}) ->
  {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hp.V.mask(m, c), 1)), True{}, hz1) :
    {(_ || Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      (U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) || Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hp.V.mask(m, c), 2)), True{}, hz2) :
    {(True{} || Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      (_ || Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
  {==}

def sir.rc.k(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hk1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool},
  +hk2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool},
  +h2: {Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool},
  +h3: {Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}) ->
  {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hp.V.mask(m, c), 1)), False{}, hk1) :
    {(_ || Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      (U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) || Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hp.V.mask(m, c), 2)), False{}, hk2) :
    {Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) &&
      (_ || Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
  K.bool.and_i(Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
    Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), h2, h3)

def sir.rc(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +e: {SS.V.tm(g, x, meta, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hcl: {sir.Closed(t) == True{} : Bool}) ->
  {Hp.V.rc(g, m, c, 0n) == True{} : Bool}:
  match g:
    case 0n:
      HpV.view.maybe.absurd(Bk.Term, {Hp.V.rc(0n, m, c, 0n) == True{} : Bool}, t, e)
    case 1n+(+f):
      sir.node(f, x, meta, m, c, t, e, hcl, {Hp.V.rc(1n+f, m, c, 0n) == True{} : Bool},
        hnz => hz1 => hz2 => hso => sir.rc.l(f, m, c, 0n, hnz, hz1, hz2),
        hnz => hk1 => hk2 => hb2 => hb3 => a => b => ea => eb => hca => hcb => hso =>
          sir.rc.k(f, m, c, 0n, hnz, hk1, hk2,
            (%Equal.sym(Nat, Hs.Tbl.bind(Hp.Tg(m, c), 2n), 0n, hb2) : {Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(0n, _)) == True{} : Bool};
              sir.rc(f, x, meta, m, Hp.Fd(2n, m, c), a, ea, hca)),
            (%Equal.sym(Nat, Hs.Tbl.bind(Hp.Tg(m, c), 3n), 0n, hb3) : {Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(0n, _)) == True{} : Bool};
              sir.rc(f, x, meta, m, Hp.Fd(3n, m, c), b, eb, hcb))))

def sir.cells.l(+k: Nat, +m: Cr.Cir.Cells, +c: U32,
  +hz1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == True{} : Bool},
  +hz2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == True{} : Bool}) ->
  {Hp.V.cells(1n+k, m, c) == Con{c, Nil{}} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_zero(U32.and(Hp.V.mask(m, c), 1)), True{}, hz1) :
    {Con{c, Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(k, m, Hp.Fd(3n, m, c)), []),
      List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(k, m, Hp.Fd(3n, m, c)), [])))} ==
      Con{c, Nil{}} : List<&2, U32>}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hp.V.mask(m, c), 2)), True{}, hz2) :
    {Con{c, Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(3n, m, c)), []))} == Con{c, Nil{}} : List<&2, U32>}
  {==}

def sir.cells.k(+k: Nat, +m: Cr.Cir.Cells, +c: U32,
  +hk1: {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool},
  +hk2: {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool}) ->
  {Hp.V.cells(1n+k, m, c) ==
    Con{c, List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_zero(U32.and(Hp.V.mask(m, c), 1)), False{}, hk1) :
    {Con{c, Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(k, m, Hp.Fd(3n, m, c)), []),
      List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(k, m, Hp.Fd(3n, m, c)), [])))} ==
      Con{c, List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hp.V.mask(m, c), 2)), False{}, hk2) :
    {Con{c, List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(2n, m, c)), Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(3n, m, c)), [])))} ==
      Con{c, List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(k, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}
  {==}

def sir.cells(+g: Nat, +h: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +e: {SS.V.tm(g, x, meta, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hcl: {sir.Closed(t) == True{} : Bool}) ->
  {Hp.V.cells(Nat.add(g, h), m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      HpV.view.maybe.absurd(Bk.Term, {Hp.V.cells(Nat.add(0n, h), m, c) == Hp.V.cells(0n, m, c) : List<&2, U32>}, t, e)
    case 1n+(+f):
      sir.node(f, x, meta, m, c, t, e, hcl, {Hp.V.cells(Nat.add(1n+f, h), m, c) == Hp.V.cells(1n+f, m, c) : List<&2, U32>},
        hnz => hz1 => hz2 => hso =>
          Equal.trans(List<&2, U32>, Hp.V.cells(1n+Nat.add(f, h), m, c), Con{c, Nil{}}, Hp.V.cells(1n+f, m, c),
            sir.cells.l(Nat.add(f, h), m, c, hz1, hz2),
            Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, c), Con{c, Nil{}}, sir.cells.l(f, m, c, hz1, hz2))),
        hnz => hk1 => hk2 => hb2 => hb3 => a => b => ea => eb => hca => hcb => hso => (
          +fh = Nat.add(f, h)
          +ih2 = sir.cells(f, h, x, meta, m, Hp.Fd(2n, m, c), a, ea, hca)
          +ih3 = sir.cells(f, h, x, meta, m, Hp.Fd(3n, m, c), b, eb, hcb)
          +emid = {(%Equal.sym(List<&2, U32>, Hp.V.cells(fh, m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), ih2) :
              {Con{c, List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(fh, m, Hp.Fd(3n, m, c)), []))} ==
                Con{c, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>};
            %Equal.sym(List<&2, U32>, Hp.V.cells(fh, m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), ih3) :
              {Con{c, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, _, []))} ==
                Con{c, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>};
            {==}) :
            {Con{c, List.append(&2, U32, Hp.V.cells(fh, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(fh, m, Hp.Fd(3n, m, c)), []))} ==
              Con{c, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}}
          Equal.trans(List<&2, U32>, Hp.V.cells(1n+fh, m, c),
            Con{c, List.append(&2, U32, Hp.V.cells(fh, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(fh, m, Hp.Fd(3n, m, c)), []))},
            Hp.V.cells(1n+f, m, c),
            sir.cells.k(fh, m, c, hk1, hk2),
            Equal.trans(List<&2, U32>,
              Con{c, List.append(&2, U32, Hp.V.cells(fh, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(fh, m, Hp.Fd(3n, m, c)), []))},
              Con{c, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))},
              Hp.V.cells(1n+f, m, c), emid,
              Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, c),
                Con{c, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))},
                sir.cells.k(f, m, c, hk1, hk2))))))

def sir.static.app(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells,
  +hx: {Hp.V.all.static(xs, m) == True{} : Bool}, +hy: {Hp.V.all.static(ys, m) == True{} : Bool}) ->
  {Hp.V.all.static(List.append(&2, U32, xs, ys), m) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+x0, +rest}:
      K.bool.and_i(Hp.Fl(m, x0, Mc.F.static()), Hp.V.all.static(List.append(&2, U32, rest, ys), m),
        K.bool.and_l(Hp.Fl(m, x0, Mc.F.static()), Hp.V.all.static(rest, m), hx),
        sir.static.app(rest, ys, m, K.bool.and_r(Hp.Fl(m, x0, Mc.F.static()), Hp.V.all.static(rest, m), hx), hy))

def sir.st(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +e: {SS.V.tm(g, x, meta, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hcl: {sir.Closed(t) == True{} : Bool},
  +hs: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.V.cells(g, m, c), m) == True{} : Bool}:
  match g:
    case 0n:
      HpV.view.maybe.absurd(Bk.Term, {Hp.V.all.static(Hp.V.cells(0n, m, c), m) == True{} : Bool}, t, e)
    case 1n+(+f):
      sir.node(f, x, meta, m, c, t, e, hcl, {Hp.V.all.static(Hp.V.cells(1n+f, m, c), m) == True{} : Bool},
        hnz => hz1 => hz2 => hso => (
          %Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, c), Con{c, Nil{}}, sir.cells.l(f, m, c, hz1, hz2)) :
            {Hp.V.all.static(_, m) == True{} : Bool}
          K.bool.and_i(Hp.Fl(m, c, Mc.F.static()), True{}, hs, {==})),
        hnz => hk1 => hk2 => hb2 => hb3 => a => b => ea => eb => hca => hcb => hso => (
          +hso2 = {(%hs : {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m, c), m) &&
              (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}; hso) :
            {Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))) == True{} : Bool}}
          +hptr = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m),
            Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), hso2)
          +hp2 = {(%hk2 : {Hp.V.all.static(Con{Hp.Fd(2n, m, c), Bool.pick(List<&2, U32>, _, [], Con{Hp.Fd(3n, m, c), []})}, m) == True{} : Bool};
              %hk1 : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m, c), []),
                Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m, c), [])}), m) == True{} : Bool};
              hptr) :
            {Hp.V.all.static(Con{Hp.Fd(2n, m, c), Con{Hp.Fd(3n, m, c), []}}, m) == True{} : Bool}}
          +hs2 = K.bool.and_l(Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()), Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) && True{}, hp2)
          +hs3 = K.bool.and_l(Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()), True{},
            K.bool.and_r(Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()), Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) && True{}, hp2))
          +ih2 = sir.st(f, x, meta, m, Hp.Fd(2n, m, c), a, ea, hca, hs2)
          +ih3 = sir.st(f, x, meta, m, Hp.Fd(3n, m, c), b, eb, hcb, hs3)
          %Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, c),
            Con{c, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))},
            sir.cells.k(f, m, c, hk1, hk2)) : {Hp.V.all.static(_, m) == True{} : Bool}
          K.bool.and_i(Hp.Fl(m, c, Mc.F.static()),
            Hp.V.all.static(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), m),
            hs,
            sir.static.app(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), m, ih2,
              sir.static.app(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], m, ih3, {==})))))

# The bridge
# ----------

# BRIDGE: an image cell that reads as a closed term (SS.ImgOK.at, from the context) is a static root
def sir.img.root(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +v: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), c, v) == True{} : Bool},
  +hcl: {sir.Closed(v) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  +M = Lg.St.cells(st)
  +im = Hp.Cx.im(x)
  +nim = U32.to_nat(im)
  +nnx = U32.to_nat(Lg.St.next(st))
  +p1 = SS.Room(x, meta, nregs, st, L)
  +p2 = Hp.Cnt(M, L, rs)
  +p3 = Hp.Clo(x, st, L)
  +p4 = SS.Rts(rs, x, meta, st)
  +p5 = SS.Frs(fs, x, meta, st, sp)
  +p6 = SS.Chs([], x, meta, st)
  +p7 = SS.Cov(x, st, L, rs, sp, fs, [])
  +hroom = K.bool.and_l(p1, p2, K.bool.and_l(p1 && p2, p3, K.bool.and_l(p1 && p2 && p3, p4,
    K.bool.and_l(p1 && p2 && p3 && p4, p5, K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6,
      K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, hh))))))
  +hfix = K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), hroom)
  +f1 = SS.ImgOK(x, meta, M)
  +f2 = U32.is_eq(im, Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(im, Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +hf5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7,
    K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9,
      K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix)))))
  +hfi_nx = K.bool.and_r(f1 && f2 && f3 && f4, f5, hf5)
  +hf4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, hf5)
  +him_fi = K.bool.and_r(f1 && f2 && f3, f4, hf4)
  +hf1 = K.bool.and_l(f1, f2, K.bool.and_l(f1 && f2, f3, K.bool.and_l(f1 && f2 && f3, f4, hf4)))
  +i1 = U32.is_le(307, im)
  +i2 = SS.ImgOK.fixed(nim, x, meta, M)
  +i3 = Hp.ImgOK.bytes(256n, 0, M)
  +i4 = Hp.ImgOK.table(Mc.Img.table([]), M, Mc.I.table())
  +i5 = SS.ImgOK.bodies(Hp.Cx.ds(x), nim, x, meta, M, Mc.I.book())
  +h307 = K.bool.and_l(i1, i2, K.bool.and_l(i1 && i2, i3, K.bool.and_l(i1 && i2 && i3, i4,
    K.bool.and_l(i1 && i2 && i3 && i4, i5, hf1))))
  +a1 = Hp.Fl(M, c, Mc.F.static())
  +a2 = Hp.V.is(SS.V.tm(nim, x, meta, M, c, 0n), v)
  +a3 = Hp.ImgOK.within(Hp.V.cells(nim, M, c), x)
  +hst = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, hat))
  +hvis0 = K.bool.and_r(a1, a2, K.bool.and_l(a1 && a2, a3, hat))
  +hwi0 = K.bool.and_r(a1 && a2, a3, hat)
  +etm0 = WK.wk.v_is_some(SS.V.tm(nim, x, meta, M, c, 0n), v, hvis0)
  +hle = N.le_trans(nim, U32.to_nat(Hp.Cx.fi(x)), nnx,
    N.le_trans(nim, 1n+nim, U32.to_nat(Hp.Cx.fi(x)), N.le_succ(nim, nim, N.le_refl(nim)), Z.lt.of(im, Hp.Cx.fi(x), him_fi)),
    Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), hfi_nx))
  +dn = Nat.sub(nnx, nim)
  +esum = Equal.trans(Nat, Nat.add(nim, dn), Nat.add(dn, nim), nnx, Z.add.comm(nim, dn), Z.sub.add(nnx, nim, hle))
  +esums = Equal.sym(Nat, Nat.add(nim, dn), nnx, esum)
  +etm = Equal.trans(Maybe<&2, Bk.Term>, SS.V.tm(nnx, x, meta, M, c, 0n), SS.V.tm(Nat.add(nim, dn), x, meta, M, c, 0n), Some{v},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => SS.V.tm(z, x, meta, M, c, 0n), nnx, Nat.add(nim, dn), esums),
    sir.more(nim, dn, x, meta, M, c, 0n, v, etm0))
  +hrc = sir.rc(nnx, x, meta, M, c, v, etm, hcl)
  +ecells = Equal.trans(List<&2, U32>, Hp.V.cells(nnx, M, c), Hp.V.cells(Nat.add(nim, dn), M, c), Hp.V.cells(nim, M, c),
    Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, M, c), nnx, Nat.add(nim, dn), esums),
    sir.cells(nim, dn, x, meta, M, c, v, etm0, hcl))
  +hwi = {(%Equal.sym(List<&2, U32>, Hp.V.cells(nnx, M, c), Hp.V.cells(nim, M, c), ecells) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi0) :
    {Hp.ImgOK.within(Hp.V.cells(nnx, M, c), x) == True{} : Bool}}
  +hall_st = sir.st(nnx, x, meta, M, c, v, etm, hcl, hst)
  +hall_in = WK.wk.img_within_all_in(Hp.V.cells(nnx, M, c), x, st, L, h307, hwi, hall_st)
  hn1_pos = WK.wk.nat_case_pos(nim, &f:Nat -> {nim == 1n+f : Nat},
    ez => Empty.absurd(&f:Nat -> {nim == 1n+f : Nat}, WK.wk.none_some(Bk.Term, v,
      {(%ez : {SS.V.tm(_, x, meta, M, c, 0n) == Some{v} : Maybe<&2, Bk.Term>}; etm0) : {None{} == Some{v} : Maybe<&2, Bk.Term>}})),
    f => ef => (f, ef))
  +hc_in = WK.wk.img_keep_head_in(x, nim, M, c, hwi0, hn1_pos)
  +himg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, im), Hp.Fl(M, c, Mc.F.static()), WK.wk.img_in_nz_le(x, c, h307, hc_in), hst)
  +hheld = K.bool.and_i(Hp.V.is(SS.V.at(x, meta, st, c, 0n), v), Hp.V.rc(nnx, M, c, 0n), WK.wk.v_is_of(SS.V.at(x, meta, st, c, 0n), v, etm), hrc)
  K.bool.and_i(Hp.V.img(x, M, c) && SS.V.held.at(x, meta, st, c, 0n, v), Hp.V.all.in(Hp.V.cells(nnx, M, c), x, st, L),
    K.bool.and_i(Hp.V.img(x, M, c), SS.V.held.at(x, meta, st, c, 0n, v), himg, hheld), hall_in)
