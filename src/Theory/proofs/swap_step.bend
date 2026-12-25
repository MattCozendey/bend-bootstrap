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
import ../../Compiler/Prims/proofs/kit.bend as Np
import ../ends.bend as En
import ./typed_data.bend as TD
import ./run_type_gen.bend as RG
import ./run_live_steps.bend as St
import ./run_live.bend as RL
import ./swap_subst.bend as SS
import ./swap_rule.bend as SR
import ./swap_moves.bend as SM
import ./swap_walk.bend as SW
import ./swap_vals.bend as SV

# A step of the swapped term is moves of the term
# ===============================================

# The types of the parts
# ----------------------

def Sub(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, t: Bk.Term) -> Data:
  match t:
    case Bk.Term.Var{+z0}:
      Unit
    case Bk.Term.Ref{+z0}:
      Unit
    case Bk.Term.Ann{+z0, +z1}:
      Unit
    case Bk.Term.Let{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, V => K.P2(TD.TypedD<ds, G, z1, V>, TD.TypedD.data(ds, G, z0, V))>
    case Bk.Term.Typ{+z0}:
      Unit
    case Bk.Term.Min{+z0, +z1}:
      K.P2(TD.TypedD<ds, G, z0, Bk.Term.Enu{Th.Names.quans()}>, TD.TypedD<ds, G, z1, Bk.Term.Enu{Th.Names.quans()}>)
    case Bk.Term.All{+z0, +z1, +z2}:
      Unit
    case Bk.Term.Lam{+z0, +z1}:
      Unit
    case Bk.Term.App{+z0, +z1, +z2}:
      Unit
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Unit
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Unit
    case Bk.Term.Prj{+z0}:
      Unit
    case Bk.Term.Enu{+z0}:
      Unit
    case Bk.Term.Lab{+z0}:
      Unit
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Unit
    case Bk.Term.Efq{}:
      Unit
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Unit
    case Bk.Term.Rfl{}:
      Unit
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, a => Sigma<&2, &2, Bk.Term, b => Sigma<&2, &2, Bk.Term, V => TD.TypedD<ds, G, z0, Bk.Term.Eql{a, b, V}>>>>

def sub(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>) -> Sub(ds, G, t):
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.ref{+k, +n, +D, +v, +o, +eg, +ec, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.lett{+q, +v, +V, +f, +pv, +pd, +pf, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Sub(ds, G, _)
      (V, (pv, pd))
    case TD.TypedD.typ{+q, +pq, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Typ{q}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Sub(ds, G, _)
      (pa, pb)
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.All{q, A, B}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.lam{+q, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A, B}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +P, +el, +ph, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.enu{+ks, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Enu{ks}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +P, +el, +ek, +ph, +pm, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.efq{+q, +P, +el, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, A}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : Sub(ds, G, _)
      Unit{}
    case TD.TypedD.rwt{+e, +P, +f, +a, +b, +A, +pe, +pP, +pt, +pf, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : Sub(ds, G, _)
      (a, (b, (A, pe)))
    case TD.TypedD.conv{+U, +p1, +c}:
      sub(ds, G, t, U, p1)

# Open terms
# ----------

type OpenApp<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, -q: Bk.Quan, -f2: Bk.Term, -x2: Bk.Term> is Data:
  OpenApp{f: Bk.Term, x: Bk.Term, D: Bk.Term, E: Bk.Term, m: SM.Moves<ds, s, Bk.Term.App{q, f, x}>, g: {RL.Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}, pf: TD.TypedD<ds, Nil{}, f, Bk.Term.All{q, D, E}>, px: TD.TypedD<ds, Nil{}, x, D>, gf: {RL.Term.good(f, ds) == True{} : Bool}, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, ax: {A.Quan.when(q, A.Term.alive(x, ds, Nil{})) == True{} : Bool}, sf: Sw.Swap<rs, f, f2>, sx: Sw.Swap<rs, x, x2>}

def opened_app(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +f2: Bk.Term, +x2: Bk.Term, -T: Bk.Term, m: SM.Moves<ds, s, Bk.Term.App{q, f, x}>, +g: {RL.Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}, sf: Sw.Swap<rs, f, f2>, sx: Sw.Swap<rs, x, x2>, y: RG.Typed<ds, Nil{}, Bk.Term.App{q, f, x}, T>) -> OpenApp<ds, rs, s, q, f2, x2>:
  match y:
    case RG.Typed{_, RG.GenApp{+D, +E, pf, px, _}, _}:
      OpenApp{f, x, D, E, m, g, pf, px, RL.good.of(f, ds, K.and.l(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), RL.good.c(Bk.Term.App{q, f, x}, ds, g)), K.and.l(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), RL.good.a(Bk.Term.App{q, f, x}, ds, g))), K.and.r(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), RL.good.c(Bk.Term.App{q, f, x}, ds, g)), K.and.r(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), RL.good.a(Bk.Term.App{q, f, x}, ds, g)), sf, sx}

def open_app(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +s: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, +q: Bk.Quan, +f2: Bk.Term, +x2: Bk.Term, y: SM.Pushed<ds, rs, s, Bk.Term.App{q, f2, x2}>) -> OpenApp<ds, rs, s, q, f2, x2>:
  match y:
    case SM.Pushed{+s2, +m, +g, h}:
      (+f, h0) = h
      (+x, h1) = h0
      (+eq, h2) = h1
      (sf, sx) = h2
      +m1 = {(%eq : SM.Moves<ds, s, _>; m) : SM.Moves<ds, s, Bk.Term.App{q, f, x}>}
      +g1 = {(%eq : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}}
      opened_app(ds, rs, s, q, f, x, f2, x2, T, m1, g1, sf, sx, RG.gen(ds, Nil{}, Bk.Term.App{q, f, x}, T, SM.moves_type(ds, book, s, Bk.Term.App{q, f, x}, m1, T, p), T, {==}))

type OpenTup<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, -q: Bk.Quan, -a2: Bk.Term, -b2: Bk.Term> is Data:
  OpenTup{a: Bk.Term, b: Bk.Term, D: Bk.Term, E: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Tup{q, a, b}>, g: {RL.Term.good(Bk.Term.Tup{q, a, b}, ds) == True{} : Bool}, pa: TD.TypedD<ds, Nil{}, a, D>, pb: TD.TypedD<ds, Nil{}, b, E>, ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}, aa: {A.Quan.when(q, A.Term.alive(a, ds, Nil{})) == True{} : Bool}, gb: {RL.Term.good(b, ds) == True{} : Bool}, sa: Sw.Swap<rs, a, a2>, sb: Sw.Swap<rs, b, b2>}

def opened_tup(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, -T: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Tup{q, a, b}>, +g: {RL.Term.good(Bk.Term.Tup{q, a, b}, ds) == True{} : Bool}, sa: Sw.Swap<rs, a, a2>, sb: Sw.Swap<rs, b, b2>, y: RG.Typed<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>) -> OpenTup<ds, rs, s, q, a2, b2>:
  match y:
    case RG.Typed{_, RG.GenTup{+D, +E, pa, pb, _}, _}:
      OpenTup{a, b, D, Ev.Term.inst(E, a), m, g, pa, pb, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Bk.Term.Tup{q, a, b}, ds, g)), K.and.l(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), RL.good.a(Bk.Term.Tup{q, a, b}, ds, g)), RL.good.of(b, ds, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Bk.Term.Tup{q, a, b}, ds, g)), K.and.r(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), RL.good.a(Bk.Term.Tup{q, a, b}, ds, g))), sa, sb}

def open_tup(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +s: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, +q: Bk.Quan, +a2: Bk.Term, +b2: Bk.Term, y: SM.Pushed<ds, rs, s, Bk.Term.Tup{q, a2, b2}>) -> OpenTup<ds, rs, s, q, a2, b2>:
  match y:
    case SM.Pushed{+s2, +m, +g, h}:
      (+a, h0) = h
      (+b, h1) = h0
      (+eq, h2) = h1
      (sa, sb) = h2
      +m1 = {(%eq : SM.Moves<ds, s, _>; m) : SM.Moves<ds, s, Bk.Term.Tup{q, a, b}>}
      +g1 = {(%eq : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Tup{q, a, b}, ds) == True{} : Bool}}
      opened_tup(ds, rs, s, q, a, b, a2, b2, T, m1, g1, sa, sb, RG.gen(ds, Nil{}, Bk.Term.Tup{q, a, b}, T, SM.moves_type(ds, book, s, Bk.Term.Tup{q, a, b}, m1, T, p), T, {==}))

type OpenLet<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, -q: Bk.Quan, -v2: Bk.Term, -f2: Bk.Term> is Data:
  OpenLet{v: Bk.Term, f: Bk.Term, D: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Let{q, v, f}>, g: {RL.Term.good(Bk.Term.Let{q, v, f}, ds) == True{} : Bool}, pv: TD.TypedD<ds, Nil{}, v, D>, pd: TD.TypedD.data(ds, Nil{}, q, D), cv: {Th.Term.is_closed(v, 0n) == True{} : Bool}, av: {A.Quan.when(q, A.Term.alive(v, ds, Nil{})) == True{} : Bool}, cf: {Th.Term.is_closed(f, 1n) == True{} : Bool}, uf: {Lv.Quan.allows(q, Lv.Term.uses(f, 0n)) == True{} : Bool}, af: {A.Term.alive(f, ds, Con{True{}, Nil{}}) == True{} : Bool}, sv: Sw.Swap<rs, v, v2>, sf: Sw.Swap<rs, f, f2>}

def opened_let(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +v2: Bk.Term, +f2: Bk.Term, -T: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Let{q, v, f}>, +g: {RL.Term.good(Bk.Term.Let{q, v, f}, ds) == True{} : Bool}, sv: Sw.Swap<rs, v, v2>, sf: Sw.Swap<rs, f, f2>, y: Sub(ds, Nil{}, Bk.Term.Let{q, v, f})) -> OpenLet<ds, rs, s, q, v2, f2>:
  (+D, y1) = y
  (pv, pd) = y1
  OpenLet{v, f, D, m, g, pv, pd, K.and.l(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), RL.good.c(Bk.Term.Let{q, v, f}, ds, g)), K.and.l(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), RL.good.a(Bk.Term.Let{q, v, f}, ds, g))), K.and.r(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), RL.good.c(Bk.Term.Let{q, v, f}, ds, g)), K.and.l(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), RL.good.a(Bk.Term.Let{q, v, f}, ds, g)), K.and.r(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), RL.good.a(Bk.Term.Let{q, v, f}, ds, g))), sv, sf}

def open_let(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +s: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, +q: Bk.Quan, +v2: Bk.Term, +f2: Bk.Term, y: SM.Pushed<ds, rs, s, Bk.Term.Let{q, v2, f2}>) -> OpenLet<ds, rs, s, q, v2, f2>:
  match y:
    case SM.Pushed{+s2, +m, +g, h}:
      (+v, h0) = h
      (+f, h1) = h0
      (+eq, h2) = h1
      (sv, sf) = h2
      +m1 = {(%eq : SM.Moves<ds, s, _>; m) : SM.Moves<ds, s, Bk.Term.Let{q, v, f}>}
      +g1 = {(%eq : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Let{q, v, f}, ds) == True{} : Bool}}
      opened_let(ds, rs, s, q, v, f, v2, f2, T, m1, g1, sv, sf, sub(ds, Nil{}, Bk.Term.Let{q, v, f}, T, SM.moves_type(ds, book, s, Bk.Term.Let{q, v, f}, m1, T, p)))

type OpenMin<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, -a2: Bk.Term, -b2: Bk.Term> is Data:
  OpenMin{a: Bk.Term, b: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Min{a, b}>, g: {RL.Term.good(Bk.Term.Min{a, b}, ds) == True{} : Bool}, pa: TD.TypedD<ds, Nil{}, a, Bk.Term.Enu{Th.Names.quans()}>, pb: TD.TypedD<ds, Nil{}, b, Bk.Term.Enu{Th.Names.quans()}>, ga: {RL.Term.good(a, ds) == True{} : Bool}, gb: {RL.Term.good(b, ds) == True{} : Bool}, sa: Sw.Swap<rs, a, a2>, sb: Sw.Swap<rs, b, b2>}

def opened_min(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, -T: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Min{a, b}>, +g: {RL.Term.good(Bk.Term.Min{a, b}, ds) == True{} : Bool}, sa: Sw.Swap<rs, a, a2>, sb: Sw.Swap<rs, b, b2>, y: Sub(ds, Nil{}, Bk.Term.Min{a, b})) -> OpenMin<ds, rs, s, a2, b2>:
  (pa, pb) = y
  OpenMin{a, b, m, g, pa, pb, RL.good.of(a, ds, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Bk.Term.Min{a, b}, ds, g)), K.and.l(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), RL.good.a(Bk.Term.Min{a, b}, ds, g))), RL.good.of(b, ds, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Bk.Term.Min{a, b}, ds, g)), K.and.r(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), RL.good.a(Bk.Term.Min{a, b}, ds, g))), sa, sb}

def open_min(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +s: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, +a2: Bk.Term, +b2: Bk.Term, y: SM.Pushed<ds, rs, s, Bk.Term.Min{a2, b2}>) -> OpenMin<ds, rs, s, a2, b2>:
  match y:
    case SM.Pushed{+s2, +m, +g, h}:
      (+a, h0) = h
      (+b, h1) = h0
      (+eq, h2) = h1
      (sa, sb) = h2
      +m1 = {(%eq : SM.Moves<ds, s, _>; m) : SM.Moves<ds, s, Bk.Term.Min{a, b}>}
      +g1 = {(%eq : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Min{a, b}, ds) == True{} : Bool}}
      opened_min(ds, rs, s, a, b, a2, b2, T, m1, g1, sa, sb, sub(ds, Nil{}, Bk.Term.Min{a, b}, T, SM.moves_type(ds, book, s, Bk.Term.Min{a, b}, m1, T, p)))

type OpenRwt<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, -e2: Bk.Term, -f2: Bk.Term> is Data:
  OpenRwt{e: Bk.Term, P: Bk.Term, f: Bk.Term, a0: Bk.Term, b0: Bk.Term, D: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Rwt{e, P, f}>, g: {RL.Term.good(Bk.Term.Rwt{e, P, f}, ds) == True{} : Bool}, pe: TD.TypedD<ds, Nil{}, e, Bk.Term.Eql{a0, b0, D}>, ge: {RL.Term.good(e, ds) == True{} : Bool}, cP: {Th.Term.is_closed(P, 2n) == True{} : Bool}, gf: {RL.Term.good(f, ds) == True{} : Bool}, se: Sw.Swap<rs, e, e2>, sf: Sw.Swap<rs, f, f2>}

def opened_rwt(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, +e2: Bk.Term, +f2: Bk.Term, -T: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Rwt{e, P, f}>, +g: {RL.Term.good(Bk.Term.Rwt{e, P, f}, ds) == True{} : Bool}, se: Sw.Swap<rs, e, e2>, sf: Sw.Swap<rs, f, f2>, y: Sub(ds, Nil{}, Bk.Term.Rwt{e, P, f})) -> OpenRwt<ds, rs, s, e2, f2>:
  (+a0, y1) = y
  (+b0, y2) = y1
  (+D, pe) = y2
  OpenRwt{e, P, f, a0, b0, D, m, g, pe, RL.good.of(e, ds, K.and.l(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n), K.and.l(Bool.and(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), RL.good.c(Bk.Term.Rwt{e, P, f}, ds, g))), K.and.l(A.Term.alive(e, ds, Nil{}), A.Term.alive(f, ds, Nil{}), RL.good.a(Bk.Term.Rwt{e, P, f}, ds, g))), K.and.r(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n), K.and.l(Bool.and(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), RL.good.c(Bk.Term.Rwt{e, P, f}, ds, g))), RL.good.of(f, ds, K.and.r(Bool.and(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), RL.good.c(Bk.Term.Rwt{e, P, f}, ds, g)), K.and.r(A.Term.alive(e, ds, Nil{}), A.Term.alive(f, ds, Nil{}), RL.good.a(Bk.Term.Rwt{e, P, f}, ds, g))), se, sf}

def open_rwt(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +s: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, +e2: Bk.Term, +f2: Bk.Term, -P2: Bk.Term, y: SM.Pushed<ds, rs, s, Bk.Term.Rwt{e2, P2, f2}>) -> OpenRwt<ds, rs, s, e2, f2>:
  match y:
    case SM.Pushed{+s2, +m, +g, h}:
      (+e, h0) = h
      (+P, h1) = h0
      (+f, h2) = h1
      (+eq, h3) = h2
      (se, sf) = h3
      +m1 = {(%eq : SM.Moves<ds, s, _>; m) : SM.Moves<ds, s, Bk.Term.Rwt{e, P, f}>}
      +g1 = {(%eq : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Rwt{e, P, f}, ds) == True{} : Bool}}
      opened_rwt(ds, rs, s, e, P, f, e2, f2, T, m1, g1, se, sf, sub(ds, Nil{}, Bk.Term.Rwt{e, P, f}, T, SM.moves_type(ds, book, s, Bk.Term.Rwt{e, P, f}, m1, T, p)))

# Stepped terms
# -------------

# s moves to s2, which goes to u
type Stepped<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, -u: Bk.Term> is Data:
  Stepped{s2: Bk.Term, m: SM.Moves<ds, s, s2>, g: {RL.Term.good(s2, ds) == True{} : Bool}, w: Sw.Swap<rs, s2, u>}

def after(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +s1: Bk.Term, -u: Bk.Term, m: SM.Moves<ds, s, s1>, x: Stepped<ds, rs, s1, u>) -> Stepped<ds, rs, s, u>:
  match x:
    case Stepped{+s2, m1, g, w}:
      Stepped{s2, SM.then(ds, s, s1, s2, m, m1), g, w}

def fire(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +s: Bk.Term, +s1: Bk.Term, -u: Bk.Term, +g: {RL.Term.good(s, ds) == True{} : Bool}, +st: St.Step<ds, s, s1>, w: Sw.Swap<rs, s1, u>) -> Stepped<ds, rs, s, u>:
  Stepped{s1, SM.one(ds, live, s, s1, st), RL.step.keeps(ds, live, s, s1, st, s, {==}, g), w}

def when_true(q: Bk.Quan, -b: Bool, h: {Ev.Quan.live(q) == True{} : Bool}, w: {A.Quan.when(q, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({b == True{} : Bool}, h)
    case Bk.Quan.Q1{}:
      w
    case Bk.Quan.Q2{}:
      w

def good_live(+ds: List<&2, Bk.Def>, q: Bk.Quan, +x: Bk.Term, h: {Ev.Quan.live(q) == True{} : Bool}, c: {Th.Term.is_closed(x, 0n) == True{} : Bool}, a: {A.Quan.when(q, A.Term.alive(x, ds, Nil{})) == True{} : Bool}) -> {RL.Term.good(x, ds) == True{} : Bool}:
  RL.good.of(x, ds, c, when_true(q, A.Term.alive(x, ds, Nil{}), h, a))

# Steps in a part
# ---------------

def in_fun.with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +z2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.App{q, f, x}>, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, +ax: {A.Quan.when(q, A.Term.alive(x, ds, Nil{})) == True{} : Bool}, sx: Sw.Swap<rs, x, x2>, xx: Stepped<ds, rs, f, z2>) -> Stepped<ds, rs, s, Bk.Term.App{q, z2, x2}>:
  match xx:
    case Stepped{+y, my, +gy, sy}:
      Stepped{Bk.Term.App{q, y, x}, SM.then(ds, s, Bk.Term.App{q, f, x}, Bk.Term.App{q, y, x}, m, SM.moves_fun(ds, q, x, f, y, my, cx)), RL.good.app(q, y, x, ds, gy, cx, ax), Sw.Swap.app{q, y, z2, x, x2, sy, sx, {==}, {==}}}

def in_fun(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +f2: Bk.Term, +x2: Bk.Term, +z2: Bk.Term, w: OpenApp<ds, rs, s, q, f2, x2>, rec: @+t: Bk.Term -> @+T: Bk.Term -> @w: Sw.Swap<rs, t, f2> -> @+p: TD.TypedD<ds, Nil{}, t, T> -> @+g: {RL.Term.good(t, ds) == True{} : Bool} -> Stepped<ds, rs, t, z2>) -> Stepped<ds, rs, s, Bk.Term.App{q, z2, x2}>:
  match w:
    case OpenApp{+f, +x, +D, +E, m, _, +pf, +px, +gf, +cx, +ax, sf, sx}:
      in_fun.with(ds, rs, s, q, f, x, x2, z2, m, cx, ax, sx, rec(f, Bk.Term.All{q, D, E}, sf, pf, gf))

def in_arg.with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +f2: Bk.Term, +z2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.App{q, f, x}>, +gf: {RL.Term.good(f, ds) == True{} : Bool}, sf: Sw.Swap<rs, f, f2>, xx: Stepped<ds, rs, x, z2>) -> Stepped<ds, rs, s, Bk.Term.App{q, f2, z2}>:
  match xx:
    case Stepped{+y, my, +gy, sy}:
      Stepped{Bk.Term.App{q, f, y}, SM.then(ds, s, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, y}, m, SM.moves_arg(ds, q, f, x, y, my, RL.good.c(f, ds, gf))), RL.good.app(q, f, y, ds, gf, RL.good.c(y, ds, gy), SV.when_in(q, A.Term.alive(y, ds, Nil{}), RL.good.a(y, ds, gy))), Sw.Swap.app{q, f, f2, y, z2, sf, sy, {==}, {==}}}

def in_arg(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +f2: Bk.Term, +x2: Bk.Term, +z2: Bk.Term, hq: {Ev.Quan.live(q) == True{} : Bool}, w: OpenApp<ds, rs, s, q, f2, x2>, rec: @+t: Bk.Term -> @+T: Bk.Term -> @w: Sw.Swap<rs, t, x2> -> @+p: TD.TypedD<ds, Nil{}, t, T> -> @+g: {RL.Term.good(t, ds) == True{} : Bool} -> Stepped<ds, rs, t, z2>) -> Stepped<ds, rs, s, Bk.Term.App{q, f2, z2}>:
  match w:
    case OpenApp{+f, +x, +D, +E, m, _, +pf, +px, +gf, +cx, +ax, sf, sx}:
      in_arg.with(ds, rs, s, q, f, x, f2, z2, m, gf, sf, rec(x, D, sx, px, good_live(ds, q, x, hq, cx, ax)))

def in_fst.with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +z2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Tup{q, a, b}>, +gb: {RL.Term.good(b, ds) == True{} : Bool}, sb: Sw.Swap<rs, b, b2>, xx: Stepped<ds, rs, a, z2>) -> Stepped<ds, rs, s, Bk.Term.Tup{q, z2, b2}>:
  match xx:
    case Stepped{+y, my, +gy, sy}:
      Stepped{Bk.Term.Tup{q, y, b}, SM.then(ds, s, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, y, b}, m, SM.moves_fst(ds, q, b, a, y, my, RL.good.c(b, ds, gb))), RL.good.of(Bk.Term.Tup{q, y, b}, ds, K.and.i(Th.Term.is_closed(y, 0n), Th.Term.is_closed(b, 0n), RL.good.c(y, ds, gy), RL.good.c(b, ds, gb)), K.and.i(A.Quan.when(q, A.Term.alive(y, ds, Nil{})), A.Term.alive(b, ds, Nil{}), SV.when_in(q, A.Term.alive(y, ds, Nil{}), RL.good.a(y, ds, gy)), RL.good.a(b, ds, gb))), Sw.Swap.tup{q, y, z2, b, b2, sy, sb, {==}, {==}}}

def in_fst(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +a2: Bk.Term, +b2: Bk.Term, +z2: Bk.Term, hq: {Ev.Quan.live(q) == True{} : Bool}, w: OpenTup<ds, rs, s, q, a2, b2>, rec: @+t: Bk.Term -> @+T: Bk.Term -> @w: Sw.Swap<rs, t, a2> -> @+p: TD.TypedD<ds, Nil{}, t, T> -> @+g: {RL.Term.good(t, ds) == True{} : Bool} -> Stepped<ds, rs, t, z2>) -> Stepped<ds, rs, s, Bk.Term.Tup{q, z2, b2}>:
  match w:
    case OpenTup{+a, +b, +D, +E, m, _, +pa, +pb, +ca, +aa, +gb, sa, sb}:
      in_fst.with(ds, rs, s, q, a, b, b2, z2, m, gb, sb, rec(a, D, sa, pa, good_live(ds, q, a, hq, ca, aa)))

def in_snd.with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +z2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Tup{q, a, b}>, +ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}, +aa: {A.Quan.when(q, A.Term.alive(a, ds, Nil{})) == True{} : Bool}, sa: Sw.Swap<rs, a, a2>, xx: Stepped<ds, rs, b, z2>) -> Stepped<ds, rs, s, Bk.Term.Tup{q, a2, z2}>:
  match xx:
    case Stepped{+y, my, +gy, sy}:
      Stepped{Bk.Term.Tup{q, a, y}, SM.then(ds, s, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a, y}, m, SM.moves_snd(ds, q, a, b, y, my, ca)), RL.good.of(Bk.Term.Tup{q, a, y}, ds, K.and.i(Th.Term.is_closed(a, 0n), Th.Term.is_closed(y, 0n), ca, RL.good.c(y, ds, gy)), K.and.i(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(y, ds, Nil{}), aa, RL.good.a(y, ds, gy))), Sw.Swap.tup{q, a, a2, y, z2, sa, sy, {==}, {==}}}

def in_snd(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +a2: Bk.Term, +b2: Bk.Term, +z2: Bk.Term, w: OpenTup<ds, rs, s, q, a2, b2>, rec: @+t: Bk.Term -> @+T: Bk.Term -> @w: Sw.Swap<rs, t, b2> -> @+p: TD.TypedD<ds, Nil{}, t, T> -> @+g: {RL.Term.good(t, ds) == True{} : Bool} -> Stepped<ds, rs, t, z2>) -> Stepped<ds, rs, s, Bk.Term.Tup{q, a2, z2}>:
  match w:
    case OpenTup{+a, +b, +D, +E, m, _, +pa, +pb, +ca, +aa, +gb, sa, sb}:
      in_snd.with(ds, rs, s, q, a, b, a2, z2, m, ca, aa, sa, rec(b, E, sb, pb, gb))

def in_minl.with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +a: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +z2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Min{a, b}>, +gb: {RL.Term.good(b, ds) == True{} : Bool}, sb: Sw.Swap<rs, b, b2>, xx: Stepped<ds, rs, a, z2>) -> Stepped<ds, rs, s, Bk.Term.Min{z2, b2}>:
  match xx:
    case Stepped{+y, my, +gy, sy}:
      Stepped{Bk.Term.Min{y, b}, SM.then(ds, s, Bk.Term.Min{a, b}, Bk.Term.Min{y, b}, m, SM.moves_minl(ds, b, a, y, my, RL.good.c(b, ds, gb))), RL.good.of(Bk.Term.Min{y, b}, ds, K.and.i(Th.Term.is_closed(y, 0n), Th.Term.is_closed(b, 0n), RL.good.c(y, ds, gy), RL.good.c(b, ds, gb)), K.and.i(A.Term.alive(y, ds, Nil{}), A.Term.alive(b, ds, Nil{}), RL.good.a(y, ds, gy), RL.good.a(b, ds, gb))), Sw.Swap.min{y, z2, b, b2, sy, sb, {==}, {==}}}

def in_minl(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +z2: Bk.Term, w: OpenMin<ds, rs, s, a2, b2>, rec: @+t: Bk.Term -> @+T: Bk.Term -> @w: Sw.Swap<rs, t, a2> -> @+p: TD.TypedD<ds, Nil{}, t, T> -> @+g: {RL.Term.good(t, ds) == True{} : Bool} -> Stepped<ds, rs, t, z2>) -> Stepped<ds, rs, s, Bk.Term.Min{z2, b2}>:
  match w:
    case OpenMin{+a, +b, m, _, +pa, +pb, +ga, +gb, sa, sb}:
      in_minl.with(ds, rs, s, a, b, b2, z2, m, gb, sb, rec(a, Bk.Term.Enu{Th.Names.quans()}, sa, pa, ga))

def in_minr.with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +z2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Min{a, b}>, +ga: {RL.Term.good(a, ds) == True{} : Bool}, sa: Sw.Swap<rs, a, a2>, xx: Stepped<ds, rs, b, z2>) -> Stepped<ds, rs, s, Bk.Term.Min{a2, z2}>:
  match xx:
    case Stepped{+y, my, +gy, sy}:
      Stepped{Bk.Term.Min{a, y}, SM.then(ds, s, Bk.Term.Min{a, b}, Bk.Term.Min{a, y}, m, SM.moves_minr(ds, a, b, y, my, RL.good.c(a, ds, ga))), RL.good.of(Bk.Term.Min{a, y}, ds, K.and.i(Th.Term.is_closed(a, 0n), Th.Term.is_closed(y, 0n), RL.good.c(a, ds, ga), RL.good.c(y, ds, gy)), K.and.i(A.Term.alive(a, ds, Nil{}), A.Term.alive(y, ds, Nil{}), RL.good.a(a, ds, ga), RL.good.a(y, ds, gy))), Sw.Swap.min{a, a2, y, z2, sa, sy, {==}, {==}}}

def in_minr(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +z2: Bk.Term, w: OpenMin<ds, rs, s, a2, b2>, rec: @+t: Bk.Term -> @+T: Bk.Term -> @w: Sw.Swap<rs, t, b2> -> @+p: TD.TypedD<ds, Nil{}, t, T> -> @+g: {RL.Term.good(t, ds) == True{} : Bool} -> Stepped<ds, rs, t, z2>) -> Stepped<ds, rs, s, Bk.Term.Min{a2, z2}>:
  match w:
    case OpenMin{+a, +b, m, _, +pa, +pb, +ga, +gb, sa, sb}:
      in_minr.with(ds, rs, s, a, b, a2, z2, m, ga, sa, rec(b, Bk.Term.Enu{Th.Names.quans()}, sb, pb, gb))

def in_let.with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +z2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Let{q, v, f}>, +cf: {Th.Term.is_closed(f, 1n) == True{} : Bool}, +uf: {Lv.Quan.allows(q, Lv.Term.uses(f, 0n)) == True{} : Bool}, +af: {A.Term.alive(f, ds, Con{True{}, Nil{}}) == True{} : Bool}, sf: Sw.Swap<rs, f, f2>, xx: Stepped<ds, rs, v, z2>) -> Stepped<ds, rs, s, Bk.Term.Let{q, z2, f2}>:
  match xx:
    case Stepped{+y, my, +gy, sy}:
      Stepped{Bk.Term.Let{q, y, f}, SM.then(ds, s, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, y, f}, m, SM.moves_lett(ds, q, f, v, y, my, cf)), RL.good.of(Bk.Term.Let{q, y, f}, ds, K.and.i(Th.Term.is_closed(y, 0n), Th.Term.is_closed(f, 1n), RL.good.c(y, ds, gy), cf), K.and.i(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(y, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), uf, K.and.i(A.Quan.when(q, A.Term.alive(y, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), SV.when_in(q, A.Term.alive(y, ds, Nil{}), RL.good.a(y, ds, gy)), af))), Sw.Swap.lett{q, y, z2, f, f2, sy, sf, {==}, {==}}}

def in_let(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +v2: Bk.Term, +f2: Bk.Term, +z2: Bk.Term, hq: {Ev.Quan.live(q) == True{} : Bool}, w: OpenLet<ds, rs, s, q, v2, f2>, rec: @+t: Bk.Term -> @+T: Bk.Term -> @w: Sw.Swap<rs, t, v2> -> @+p: TD.TypedD<ds, Nil{}, t, T> -> @+g: {RL.Term.good(t, ds) == True{} : Bool} -> Stepped<ds, rs, t, z2>) -> Stepped<ds, rs, s, Bk.Term.Let{q, z2, f2}>:
  match w:
    case OpenLet{+v, +f, +D, m, _, +pv, _, +cv, +av, +cf, +uf, +af, sv, sf}:
      in_let.with(ds, rs, s, q, v, f, f2, z2, m, cf, uf, af, sf, rec(v, D, sv, pv, good_live(ds, q, v, hq, cv, av)))

def in_rwt.with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +z2: Bk.Term, +P2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Rwt{e, P, f}>, +cP: {Th.Term.is_closed(P, 2n) == True{} : Bool}, +gf: {RL.Term.good(f, ds) == True{} : Bool}, sf: Sw.Swap<rs, f, f2>, xx: Stepped<ds, rs, e, z2>) -> Stepped<ds, rs, s, Bk.Term.Rwt{z2, P2, f2}>:
  match xx:
    case Stepped{+y, my, +gy, sy}:
      Stepped{Bk.Term.Rwt{y, P, f}, SM.then(ds, s, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{y, P, f}, m, SM.moves_rwt(ds, P, f, e, y, my, cP, RL.good.c(f, ds, gf))), RL.good.of(Bk.Term.Rwt{y, P, f}, ds, K.and.i(Bool.and(Th.Term.is_closed(y, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), K.and.i(Th.Term.is_closed(y, 0n), Th.Term.is_closed(P, 2n), RL.good.c(y, ds, gy), cP), RL.good.c(f, ds, gf)), K.and.i(A.Term.alive(y, ds, Nil{}), A.Term.alive(f, ds, Nil{}), RL.good.a(y, ds, gy), RL.good.a(f, ds, gf))), Sw.Swap.rwt{y, z2, P, P2, f, f2, sy, sf, {==}, {==}}}

def in_rwt(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +e2: Bk.Term, +f2: Bk.Term, +z2: Bk.Term, +P2: Bk.Term, w: OpenRwt<ds, rs, s, e2, f2>, rec: @+t: Bk.Term -> @+T: Bk.Term -> @w: Sw.Swap<rs, t, e2> -> @+p: TD.TypedD<ds, Nil{}, t, T> -> @+g: {RL.Term.good(t, ds) == True{} : Bool} -> Stepped<ds, rs, t, z2>) -> Stepped<ds, rs, s, Bk.Term.Rwt{z2, P2, f2}>:
  match w:
    case OpenRwt{+e, +P, +f, +a0, +b0, +D, m, _, +pe, +ge, +cP, +gf, se, sf}:
      in_rwt.with(ds, rs, s, e, P, f, f2, z2, P2, m, cP, gf, sf, rec(e, Bk.Term.Eql{a0, b0, D}, se, pe, ge))

# Redexes
# -------

# s moves to a call of f, in the form of f2, on y, a value where x2 is one
type Fired<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, -q: Bk.Quan, -f2: Bk.Term, -x2: Bk.Term> is Data:
  Fired{f: Bk.Term, y: Bk.Term, m: SM.Moves<ds, s, Bk.Term.App{q, f, y}>, g: {RL.Term.good(Bk.Term.App{q, f, y}, ds) == True{} : Bool}, hf: SM.Front(rs, f, f2), c: {Th.Term.is_closed(y, 0n) == True{} : Bool}, v: {A.Quan.when(q, Ev.Eval.vals(ds, y, False{})) == True{} : Bool}, sy: Sw.Swap<rs, y, x2>, r: SW.When(q, SW.Seen(rs, x2, y))}

def ready.with(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +f: Bk.Term, -f2: Bk.Term, +x: Bk.Term, -x2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.App{q, f, x}>, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, h: SM.Pushed<ds, rs, f, f2>, k: SV.Kept<ds, rs, q, x, x2>) -> Fired<ds, rs, s, q, f2, x2>:
  match h k:
    case SM.Pushed{+z, mz, +gz, hz} SV.Kept{+y, my, +c, +a, sy, v, r}:
      Fired{z, y, SM.then(ds, s, Bk.Term.App{q, f, x}, Bk.Term.App{q, z, y}, m, SM.then(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, z, x}, Bk.Term.App{q, z, y}, SM.moves_fun(ds, q, x, f, z, mz, cx), SM.moves_arg(ds, q, z, x, y, my, RL.good.c(z, ds, gz)))),
        RL.good.app(q, z, y, ds, gz, c, a), hz, c, v, sy, r}

def ready(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +q: Bk.Quan, +f2: Bk.Term, +x2: Bk.Term, +c2: {Th.Term.is_closed(x2, 0n) == True{} : Bool}, +v2: {A.Quan.when(q, Ev.Eval.vals(es, x2, False{})) == True{} : Bool}, w: OpenApp<ds, rs, s, q, f2, x2>) -> Fired<ds, rs, s, q, f2, x2>:
  match w:
    case OpenApp{+f, +x, +D, +E, m, _, +pf, +px, +gf, +cx, +ax, +sf, +sx}:
      ready.with(ds, rs, s, q, f, f2, x, x2, m, cx, SM.push(ds, book, live, short, rs, hold, f, f2, sf, f, {==}, Bk.Term.All{q, D, E}, pf, gf),
        SV.part(q, ds, rs, es, x, x2, D, px, cx, ax, sx, v2, (p1 => g1 => v1 => SV.settle(ds, book, live, short, rs, hold, es, defs, rc, x, x2, sx, x, {==}, x2, {==}, False{}, D, p1, g1, c2, v1))))

def beta(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +f2: Bk.Term, +x2: Bk.Term, +hb: {Ev.Quan.binds(p, q, x2) == True{} : Bool}, +c2: {Th.Term.is_closed(x2, 0n) == True{} : Bool}, w: Fired<ds, rs, s, q, Bk.Term.Lam{p, f2}, x2>) -> Stepped<ds, rs, s, Ev.Term.inst(f2, x2)>:
  match w:
    case Fired{+z, +y, m, +g, hf, +c, +v, +sy, +r}:
      (+f, h1) = hf
      (+ez, +sf) = h1
      +m1 = {(%ez : SM.Moves<ds, s, Bk.Term.App{q, _, y}>; m) : SM.Moves<ds, s, Bk.Term.App{q, Bk.Term.Lam{p, f}, y}>}
      +g1 = {(%ez : {RL.Term.good(Bk.Term.App{q, _, y}, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.App{q, Bk.Term.Lam{p, f}, y}, ds) == True{} : Bool}}
      after(ds, rs, s, Bk.Term.App{q, Bk.Term.Lam{p, f}, y}, Ev.Term.inst(f2, x2), m1, fire(ds, live, rs, Bk.Term.App{q, Bk.Term.Lam{p, f}, y}, Ev.Term.inst(f, y), Ev.Term.inst(f2, x2), g1, St.Step.beta{p, f, q, y, v, SW.binds_same(rs, p, q, y, x2, r, hb), {==}, {==}}, SS.swap.subst(rs, f, f2, sf, Con{y, Nil{}}, Con{x2, Nil{}}, 0n, (sy, (c, (c2, Unit{}))), rc)))

def split.with(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +q: Bk.Quan, +h: Bk.Term, +h2: Bk.Term, +r0: Bk.Quan, +y: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +hq: {Ev.Quan.live(q) == True{} : Bool}, m: SM.Moves<ds, s, Bk.Term.App{q, Bk.Term.Prj{h}, y}>, +g: {RL.Term.good(Bk.Term.App{q, Bk.Term.Prj{h}, y}, ds) == True{} : Bool}, +v: {Ev.Eval.vals(ds, y, False{}) == True{} : Bool}, sh: Sw.Swap<rs, h, h2>, r: SW.Seen(rs, Bk.Term.Tup{r0, a2, b2}, y)) -> Stepped<ds, rs, s, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r0, q), h2, a2}, b2}>:
  (+a, r1) = r
  (+b, r2) = r1
  (+ey, r3) = r2
  (sa, r4) = r3
  (_, r5) = r4
  (sb, _) = r5
  after(ds, rs, s, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r0, a, b}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r0, q), h2, a2}, b2}, (%ey : SM.Moves<ds, s, Bk.Term.App{q, Bk.Term.Prj{h}, _}>; m), fire(ds, live, rs, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r0, a, b}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r0, q), h, a}, b}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r0, q), h2, a2}, b2}, (%ey : {RL.Term.good(Bk.Term.App{q, Bk.Term.Prj{h}, _}, ds) == True{} : Bool}; g), St.Step.split{h, q, r0, a, b, (%ey : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v), hq, {==}, {==}}, Sw.Swap.app{q, Bk.Term.App{Ev.Quan.fld(r0, q), h, a}, Bk.Term.App{Ev.Quan.fld(r0, q), h2, a2}, b, b2, Sw.Swap.app{Ev.Quan.fld(r0, q), h, h2, a, a2, sh, sa, {==}, {==}}, sb, {==}, {==}}))

def split(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +q: Bk.Quan, +h2: Bk.Term, +r0: Bk.Quan, +a2: Bk.Term, +b2: Bk.Term, +hq: {Ev.Quan.live(q) == True{} : Bool}, w: Fired<ds, rs, s, q, Bk.Term.Prj{h2}, Bk.Term.Tup{r0, a2, b2}>) -> Stepped<ds, rs, s, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r0, q), h2, a2}, b2}>:
  match w:
    case Fired{+z, +y, m, +g, hf, +c, +v, +sy, +r}:
      (+h, h1) = hf
      (+ez, +sh) = h1
      split.with(ds, live, rs, s, q, h, h2, r0, y, a2, b2, hq, (%ez : SM.Moves<ds, s, Bk.Term.App{q, _, y}>; m), (%ez : {RL.Term.good(Bk.Term.App{q, _, y}, ds) == True{} : Bool}; g), when_true(q, Ev.Eval.vals(ds, y, False{}), hq, v), sh, SW.when_live(q, SW.Seen(rs, Bk.Term.Tup{r0, a2, b2}, y), hq, r))

def hit(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +q: Bk.Quan, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, +hq: {Ev.Quan.live(q) == True{} : Bool}, w: Fired<ds, rs, s, q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{k}>) -> Stepped<ds, rs, s, h2>:
  match w:
    case Fired{+z, +y, m, +g, hf, +c, +v, +sy, +r}:
      (+h, h1) = hf
      (+m0, h3) = h1
      (+ez, h4) = h3
      (sh, sm) = h4
      +ey = {SW.when_live(q, SW.Seen(rs, Bk.Term.Lab{k}, y), hq, r) : {y == Bk.Term.Lab{k} : Bk.Term}}
      +m1 = {(%ey : SM.Moves<ds, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, _}>; %ez : SM.Moves<ds, s, Bk.Term.App{q, _, y}>; m) : SM.Moves<ds, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, Bk.Term.Lab{k}}>}
      +g1 = {(%ey : {RL.Term.good(Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, _}, ds) == True{} : Bool}; %ez : {RL.Term.good(Bk.Term.App{q, _, y}, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, Bk.Term.Lab{k}}, ds) == True{} : Bool}}
      after(ds, rs, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, Bk.Term.Lab{k}}, h2, m1, fire(ds, live, rs, Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, Bk.Term.Lab{k}}, h, h2, g1, St.Step.hit{k, h, m0, q, hq, {==}, {==}}, sh))

def miss(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +q: Bk.Quan, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, +j: List<&2, Word(8n)>, +hj: {Sd.Name.is_eq(j, k) == False{} : Bool}, +hq: {Ev.Quan.live(q) == True{} : Bool}, w: Fired<ds, rs, s, q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}>) -> Stepped<ds, rs, s, Bk.Term.App{q, m2, Bk.Term.Lab{j}}>:
  match w:
    case Fired{+z, +y, m, +g, hf, +c, +v, +sy, +r}:
      (+h, h1) = hf
      (+m0, h3) = h1
      (+ez, h4) = h3
      (sh, sm) = h4
      +ey = {SW.when_live(q, SW.Seen(rs, Bk.Term.Lab{j}, y), hq, r) : {y == Bk.Term.Lab{j} : Bk.Term}}
      +m1 = {(%ey : SM.Moves<ds, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, _}>; %ez : SM.Moves<ds, s, Bk.Term.App{q, _, y}>; m) : SM.Moves<ds, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, Bk.Term.Lab{j}}>}
      +g1 = {(%ey : {RL.Term.good(Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, _}, ds) == True{} : Bool}; %ez : {RL.Term.good(Bk.Term.App{q, _, y}, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, Bk.Term.Lab{j}}, ds) == True{} : Bool}}
      after(ds, rs, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, Bk.Term.Lab{j}}, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, m1, fire(ds, live, rs, Bk.Term.App{q, Bk.Term.Mat{k, h, m0}, Bk.Term.Lab{j}}, Bk.Term.App{q, m0, Bk.Term.Lab{j}}, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, g1, St.Step.miss{k, h, m0, q, j, hj, hq, {==}, {==}}, Sw.Swap.app{q, m0, m2, Bk.Term.Lab{j}, Bk.Term.Lab{j}, sm, Sw.Swap.lab{j, {==}, {==}}, {==}, {==}}))

def unlet.with(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Let{q, v, f}>, +c2: {Th.Term.is_closed(v2, 0n) == True{} : Bool}, +hf: {Ev.Quan.fits(q, v2) == True{} : Bool}, +cf: {Th.Term.is_closed(f, 1n) == True{} : Bool}, +uf: {Lv.Quan.allows(q, Lv.Term.uses(f, 0n)) == True{} : Bool}, +af: {A.Term.alive(f, ds, Con{True{}, Nil{}}) == True{} : Bool}, sf: Sw.Swap<rs, f, f2>, k: SV.Kept<ds, rs, q, v, v2>) -> Stepped<ds, rs, s, Ev.Term.inst(f2, v2)>:
  match k:
    case SV.Kept{+y, my, +c, +a, sy, vy, +r}:
      after(ds, rs, s, Bk.Term.Let{q, y, f}, Ev.Term.inst(f2, v2), SM.then(ds, s, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, y, f}, m, SM.moves_lett(ds, q, f, v, y, my, cf)),
        fire(ds, live, rs, Bk.Term.Let{q, y, f}, Ev.Term.inst(f, y), Ev.Term.inst(f2, v2), RL.good.of(Bk.Term.Let{q, y, f}, ds, K.and.i(Th.Term.is_closed(y, 0n), Th.Term.is_closed(f, 1n), c, cf), K.and.i(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(y, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), uf, K.and.i(A.Quan.when(q, A.Term.alive(y, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), a, af))), St.Step.unlet{q, y, f, vy, SW.fits_same(rs, q, y, v2, r, hf), {==}, {==}}, SS.swap.subst(rs, f, f2, sf, Con{y, Nil{}}, Con{v2, Nil{}}, 0n, (sy, (c, (c2, Unit{}))), rc)))

def unlet(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +q: Bk.Quan, +v2: Bk.Term, +f2: Bk.Term, +c2: {Th.Term.is_closed(v2, 0n) == True{} : Bool}, +vv: {A.Quan.when(q, Ev.Eval.vals(es, v2, False{})) == True{} : Bool}, +hf: {Ev.Quan.fits(q, v2) == True{} : Bool}, w: OpenLet<ds, rs, s, q, v2, f2>) -> Stepped<ds, rs, s, Ev.Term.inst(f2, v2)>:
  match w:
    case OpenLet{+v, +f, +D, m, _, +pv, _, +cv, +av, +cf, +uf, +af, +sv, sf}:
      unlet.with(ds, live, rs, rc, s, q, v, v2, f, f2, m, c2, hf, cf, uf, af, sf,
        SV.part(q, ds, rs, es, v, v2, D, pv, cv, av, sv, vv, (p1 => g1 => v1 => SV.settle(ds, book, live, short, rs, hold, es, defs, rc, v, v2, sv, v, {==}, v2, {==}, False{}, D, p1, g1, c2, v1))))

# a cast by {==} is its body
def cast.with(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, -f2: Bk.Term, m: SM.Moves<ds, s, Bk.Term.Rwt{e, P, f}>, +cP: {Th.Term.is_closed(P, 2n) == True{} : Bool}, +gf: {RL.Term.good(f, ds) == True{} : Bool}, sf: Sw.Swap<rs, f, f2>, y: SM.Pushed<ds, rs, e, Bk.Term.Rfl{}>) -> Stepped<ds, rs, s, f2>:
  match y:
    case SM.Pushed{+z, my, _, ez}:
      after(ds, rs, s, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, f2, SM.then(ds, s, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, m, SM.moves_rwt(ds, P, f, e, Bk.Term.Rfl{}, (%ez : SM.Moves<ds, e, _>; my), cP, RL.good.c(f, ds, gf))),
        fire(ds, live, rs, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, f, f2, RL.good.of(Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, ds, K.and.i(Bool.and(Th.Term.is_closed(Bk.Term.Rfl{}, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), K.and.i(Th.Term.is_closed(Bk.Term.Rfl{}, 0n), Th.Term.is_closed(P, 2n), {==}, cP), RL.good.c(f, ds, gf)), K.and.i(A.Term.alive(Bk.Term.Rfl{}, ds, Nil{}), A.Term.alive(f, ds, Nil{}), {==}, RL.good.a(f, ds, gf))), St.Step.cast{P, f, {==}, {==}}, sf))

def cast(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), -s: Bk.Term, -f2: Bk.Term, w: OpenRwt<ds, rs, s, Bk.Term.Rfl{}, f2>) -> Stepped<ds, rs, s, f2>:
  match w:
    case OpenRwt{+e, +P, +f, +a0, +b0, +D, m, _, +pe, +ge, +cP, +gf, se, sf}:
      cast.with(ds, live, rs, s, e, P, f, f2, m, cP, gf, sf, SM.push(ds, book, live, short, rs, hold, e, Bk.Term.Rfl{}, se, e, {==}, Bk.Term.Eql{a0, b0, D}, pe, ge))

# the smaller one of two quantities
def meet.with(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, -s: Bk.Term, +a: Bk.Term, +b: Bk.Term, +i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +p: Bk.Quan, +q: Bk.Quan, +hi: {Ev.Quan.read(i) == Some{p} : Maybe<Bk.Quan>}, +hj: {Ev.Quan.read(j) == Some{q} : Maybe<Bk.Quan>}, m: SM.Moves<ds, s, Bk.Term.Min{a, b}>, +gb: {RL.Term.good(b, ds) == True{} : Bool}, y: SM.Pushed<ds, rs, a, Bk.Term.Lab{i}>, z: SM.Pushed<ds, rs, b, Bk.Term.Lab{j}>) -> Stepped<ds, rs, s, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}>:
  match y z:
    case SM.Pushed{+a1, ma, _, ea} SM.Pushed{+b1, mb, _, eb}:
      after(ds, rs, s, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))},
        SM.then(ds, s, Bk.Term.Min{a, b}, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, m, SM.then(ds, Bk.Term.Min{a, b}, Bk.Term.Min{Bk.Term.Lab{i}, b}, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, SM.moves_minl(ds, b, a, Bk.Term.Lab{i}, (%ea : SM.Moves<ds, a, _>; ma), RL.good.c(b, ds, gb)), SM.moves_minr(ds, Bk.Term.Lab{i}, b, Bk.Term.Lab{j}, (%eb : SM.Moves<ds, b, _>; mb), {==}))),
        fire(ds, live, rs, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, {==}, St.Step.meet{i, j, p, q, hi, hj, {==}, {==}}, Sw.Swap.lab{Ev.Quan.name(Ev.Quan.min(p, q)), {==}, {==}}))

def meet(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), -s: Bk.Term, +i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +p: Bk.Quan, +q: Bk.Quan, +hi: {Ev.Quan.read(i) == Some{p} : Maybe<Bk.Quan>}, +hj: {Ev.Quan.read(j) == Some{q} : Maybe<Bk.Quan>}, w: OpenMin<ds, rs, s, Bk.Term.Lab{i}, Bk.Term.Lab{j}>) -> Stepped<ds, rs, s, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}>:
  match w:
    case OpenMin{+a, +b, m, _, +pa, +pb, +ga, +gb, sa, sb}:
      meet.with(ds, live, rs, s, a, b, i, j, p, q, hi, hj, m, gb, SM.push(ds, book, live, short, rs, hold, a, Bk.Term.Lab{i}, sa, a, {==}, Bk.Term.Enu{Th.Names.quans()}, pa, ga), SM.push(ds, book, live, short, rs, hold, b, Bk.Term.Lab{j}, sb, b, {==}, Bk.Term.Enu{Th.Names.quans()}, pb, gb))

def ann(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +s: Bk.Term, -x2: Bk.Term, -T2: Bk.Term, y: SM.Pushed<ds, rs, s, Bk.Term.Ann{x2, T2}>) -> Stepped<ds, rs, s, x2>:
  match y:
    case SM.Pushed{+z, m, +g, h}:
      (+x, h1) = h
      (+T, h2) = h1
      (+ez, sx) = h2
      after(ds, rs, s, Bk.Term.Ann{x, T}, x2, (%ez : SM.Moves<ds, s, _>; m), fire(ds, live, rs, Bk.Term.Ann{x, T}, x, x2, (%ez : {RL.Term.good(_, ds) == True{} : Bool}; g), St.Step.ann{x, T, {==}, {==}}, sx))

# Calls
# -----

# (the other way of St.walk_rel)
def walk_eq(-t: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, Ev.Arg>, -u: Bk.Term, w: St.Walk<t, e, xs, u>, +t1: Bk.Term, +e1: List<&2, Bk.Term>, +x1: List<&2, Ev.Arg>, +st: {t1 == t : Bk.Term}, +se: {e1 == e : List<&2, Bk.Term>}, +sx: {x1 == xs : List<&2, Ev.Arg>}) -> {Ev.Eval.walk(t, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}:
  match w:
    case St.Walk.lam{+p, +f, +q, +x, +rest, +hb, w, +et, +ex}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{p, f}, et) : {Ev.Eval.walk(_, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, x}, rest}, ex) : {Ev.Eval.walk(Bk.Term.Lam{p, f}, e, _) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, Ev.Quan.binds(p, q, x), True{}, hb) : {Ev.Eval.walk.if(_, Ev.Eval.walk(f, Con{x, e}, rest)) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      walk_eq(f, Con{x, e}, rest, u, w, f, Con{x, e1}, rest, {==}, (%se : {Con{x, e1} == Con{x, _} : List<&2, Bk.Term>}; {==}), {==})
    case St.Walk.prj{+h, +q, +r, +a, +b, +rest, +hq, w, +et, +ex}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : {Ev.Eval.walk(_, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, ex) : {Ev.Eval.walk(Bk.Term.Prj{h}, e, _) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, Ev.Quan.live(q), True{}, hq) : {Ev.Eval.walk.if(_, Ev.Eval.walk(h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      walk_eq(h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u, w, h, e1, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, {==}, se, {==})
    case St.Walk.hit{+k, +h, +m, +q, +rest, +hq, w, +et, +ex}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : {Ev.Eval.walk(_, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, ex) : {Ev.Eval.walk(Bk.Term.Mat{k, h, m}, e, _) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, Ev.Quan.live(q), True{}, hq) : {Ev.Eval.walk.if(_, Ev.Eval.walk.pick(Sd.Name.is_eq(k, k), Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}))) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Ev.Eval.walk.pick(_, Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      walk_eq(h, e, rest, u, w, h, e1, rest, {==}, se, {==})
    case St.Walk.miss{+k, +h, +m, +q, +j, +rest, +hj, +hq, w, +et, +ex}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : {Ev.Eval.walk(_, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, ex) : {Ev.Eval.walk(Bk.Term.Mat{k, h, m}, e, _) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, Ev.Quan.live(q), True{}, hq) : {Ev.Eval.walk.if(_, Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}))) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, hj) : {Ev.Eval.walk.pick(_, Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      walk_eq(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u, w, m, e1, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, {==}, se, {==})
    case St.Walk.app{+q, +f, +v, +hn, w, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, Bk.Term.Var{v}}, et) : {Ev.Eval.walk(_, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, Ev.Term.takes(Ev.Term.head(f)), True{}, hn) : {Ev.Eval.walk.app(_, Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}), Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n))) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      walk_eq(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}, u, w, f, e1, Con{Ev.Arg{q, Ev.Env.sub(e1, v)}, x1}, {==}, se, (%se : {Con{Ev.Arg{q, Ev.Env.sub(e1, v)}, x1} == Con{Ev.Arg{q, Ev.Env.sub(_, v)}, xs} : List<&2, Ev.Arg>}; %sx : {Con{Ev.Arg{q, Ev.Env.sub(e1, v)}, x1} == Con{Ev.Arg{q, Ev.Env.sub(e1, v)}, _} : List<&2, Ev.Arg>}; {==}))
    case St.Walk.done{+hn, +eu}:
      %st : {Ev.Eval.walk(_, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %se : {Ev.Eval.walk(t1, _, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %sx : {Ev.Eval.walk(t1, e1, _) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bk.Term, u, Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n)), eu) : {Ev.Eval.walk(t1, e1, x1) == Some{Some{_}} : Maybe<Maybe<Bk.Term>>}
      %st : {Ev.Eval.walk(t1, e1, x1) == Some{Some{Ev.Term.spine(xs, Ev.Term.subst(_, e, 0n))}} : Maybe<Maybe<Bk.Term>>}
      %se : {Ev.Eval.walk(t1, e1, x1) == Some{Some{Ev.Term.spine(xs, Ev.Term.subst(t1, _, 0n))}} : Maybe<Maybe<Bk.Term>>}
      %sx : {Ev.Eval.walk(t1, e1, x1) == Some{Some{Ev.Term.spine(_, Ev.Term.subst(t1, e1, 0n))}} : Maybe<Maybe<Bk.Term>>}
      SW.leaf_walk(t1, e1, x1, (%Equal.sym(Bk.Term, t1, t, st) : {Lv.Term.node(_) == False{} : Bool}; hn))

def call_eq(+ds: List<&2, Bk.Def>, +t: Bk.Term, -u: Bk.Term, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, hh: {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term}, hd: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, w: St.Walk<v, Nil{}, Ev.Term.args(t, Nil{}), u>) -> {Ev.Eval.callWalk(ds, t) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(Bk.Term, Ev.Term.head(t), Bk.Term.Ref{k}, hh) : {Ev.Eval.callWalk.head(ds, _, Ev.Term.args(t, Nil{})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
  %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{Bk.Def{n, T, v, o}}, hd) : {Ev.Eval.callWalk.def(_, Ev.Term.args(t, Nil{})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
  walk_eq(v, Nil{}, Ev.Term.args(t, Nil{}), u, w, v, Nil{}, Ev.Term.args(t, Nil{}), {==}, {==}, {==})

def some_inj(-a: Bk.Term, -b: Bk.Term, h: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {b == a : Bk.Term}:
  %h : {St.step_of(_, a) == a : Bk.Term}
  {==}

# the call of ds goes to its leaf, which goes to that of es
def call.leaf(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +s: Bk.Term, -u: Bk.Term, +g: {RL.Term.good(s, ds) == True{} : Bool}, +v: {Ev.Eval.vals(ds, s, True{}) == True{} : Bool}, x: SW.Walked<rs, Ev.Eval.callWalk(ds, s), Some{u}>) -> Stepped<ds, rs, s, u>:
  match x:
    case SW.Walked.more{_, er}:
      St.no_step(Stepped<ds, rs, s, u>, u, Equal.sym(Maybe<Bk.Term>, Some{u}, None{}, er))
    case SW.Walked.leaf{+u1, +u2, +e, er, +w}:
      fire(ds, live, rs, s, u1, u, g, St.step_rel.called(ds, s, u1, (v, e)), (%some_inj(u, u2, er) : Sw.Swap<rs, u1, _>; w))

def call.with(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), -s: Bk.Term, +t: Bk.Term, -u: Bk.Term, h: {Ev.Eval.callWalk(es, t) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, x: SV.Settled<ds, rs, s, t, True{}>) -> Stepped<ds, rs, s, u>:
  match x:
    case SV.Settled{+s2, m, +g, w, +v, SV.Called{+k, +ys, +ys2, +e1, +e2, ar}}:
      after(ds, rs, s, s2, u, m, call.leaf(ds, live, rs, s2, u, g, v,
        (%Equal.sym(Bk.Term, s2, Ev.Term.spine(ys, Bk.Term.Ref{k}), e1) : SW.Walked<rs, Ev.Eval.callWalk(ds, _), Some{u}>;
          SV.call_same(ds, rs, rc, es, k, ys, ys2, Some{u}, SV.body(ds, live, rs, es, defs, k, SV.alive_head(ys, Bk.Term.Ref{k}, ds, (%e1 : {A.Term.alive(_, ds, Nil{}) == True{} : Bool}; RL.good.a(s2, ds, g)))), ar,
            (%e2 : {Ev.Eval.callWalk(es, _) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}; h)))))

# Steps
# -----

# where the swapped term takes a step, the term moves to one that goes to the new term
def step(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, -t0: Bk.Term, -u: Bk.Term, x: St.Step<es, t0, u>, +t: Bk.Term, +e1: {t == t0 : Bk.Term}, +s: Bk.Term, +T: Bk.Term, +w: Sw.Swap<rs, s, t>, +p: TD.TypedD<ds, Nil{}, s, T>, +g: {RL.Term.good(s, ds) == True{} : Bool}, +ct: {Th.Term.is_closed(t, 0n) == True{} : Bool}) -> Stepped<ds, rs, s, u>:
  match x:
    case St.Step.ann{+x, +T2, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Ann{x, T2}, e1, et) : {t == Bk.Term.Ann{x, T2} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Ann{x, T2}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Ann{x, T2}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, x, eu) : Stepped<ds, rs, s, _>
      ann(ds, book, live, short, rs, hold, s, x, T2, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Ann{x, T2}, w1, s, {==}, T, p, g))
    case St.Step.app_f{+q, +f, +h, +x, st, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f, x}, e1, et) : {t == Bk.Term.App{q, f, x} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.App{q, f, x}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.App{q, f, x}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, h, x}, eu) : Stepped<ds, rs, s, _>
      in_fun(ds, rs, s, q, f, x, h, open_app(ds, book, live, short, rs, hold, s, T, p, q, f, x, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.App{q, f, x}, w1, s, {==}, T, p, g)), (s1 => T1 => w2 => p1 => g1 => step(ds, book, live, short, rs, hold, es, defs, rc, f, h, st, f, {==}, s1, T1, w2, p1, g1, K.and.l(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), c1))))
    case St.Step.app_x{+q, +f, +x, +y, _, +hq, st, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f, x}, e1, et) : {t == Bk.Term.App{q, f, x} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.App{q, f, x}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.App{q, f, x}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f, y}, eu) : Stepped<ds, rs, s, _>
      in_arg(ds, rs, s, q, f, x, y, hq, open_app(ds, book, live, short, rs, hold, s, T, p, q, f, x, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.App{q, f, x}, w1, s, {==}, T, p, g)), (s1 => T1 => w2 => p1 => g1 => step(ds, book, live, short, rs, hold, es, defs, rc, x, y, st, x, {==}, s1, T1, w2, p1, g1, K.and.r(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), c1))))
    case St.Step.beta{+p0, +f, +q, +x, +vx, +hb, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}, e1, et) : {t == Bk.Term.App{q, Bk.Term.Lam{p0, f}, x} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, x), eu) : Stepped<ds, rs, s, _>
      beta(ds, live, rs, rc, s, q, p0, f, x, hb, K.and.r(Th.Term.is_closed(Bk.Term.Lam{p0, f}, 0n), Th.Term.is_closed(x, 0n), c1), ready(ds, book, live, short, rs, hold, es, defs, rc, s, q, Bk.Term.Lam{p0, f}, x, K.and.r(Th.Term.is_closed(Bk.Term.Lam{p0, f}, 0n), Th.Term.is_closed(x, 0n), c1), vx, open_app(ds, book, live, short, rs, hold, s, T, p, q, Bk.Term.Lam{p0, f}, x, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}, w1, s, {==}, T, p, g))))
    case St.Step.split{+h, +q, +r0, +a, +b, +vx, +hq, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r0, a, b}}, e1, et) : {t == Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r0, a, b}} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r0, a, b}}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r0, a, b}}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r0, q), h, a}, b}, eu) : Stepped<ds, rs, s, _>
      split(ds, live, rs, rc, s, q, h, r0, a, b, hq, ready(ds, book, live, short, rs, hold, es, defs, rc, s, q, Bk.Term.Prj{h}, Bk.Term.Tup{r0, a, b}, K.and.r(Th.Term.is_closed(Bk.Term.Prj{h}, 0n), Th.Term.is_closed(Bk.Term.Tup{r0, a, b}, 0n), c1), SV.when_in(q, Ev.Eval.vals(es, Bk.Term.Tup{r0, a, b}, False{}), vx), open_app(ds, book, live, short, rs, hold, s, T, p, q, Bk.Term.Prj{h}, Bk.Term.Tup{r0, a, b}, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r0, a, b}}, w1, s, {==}, T, p, g))))
    case St.Step.hit{+k, +h, +m, +q, +hq, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, e1, et) : {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, h, eu) : Stepped<ds, rs, s, _>
      hit(ds, live, rs, rc, s, q, k, h, m, hq, ready(ds, book, live, short, rs, hold, es, defs, rc, s, q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}, K.and.r(Th.Term.is_closed(Bk.Term.Mat{k, h, m}, 0n), Th.Term.is_closed(Bk.Term.Lab{k}, 0n), c1), SV.when_in(q, True{}, {==}), open_app(ds, book, live, short, rs, hold, s, T, p, q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, w1, s, {==}, T, p, g))))
    case St.Step.miss{+k, +h, +m, +q, +j, +hj, +hq, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, e1, et) : {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m, Bk.Term.Lab{j}}, eu) : Stepped<ds, rs, s, _>
      miss(ds, live, rs, rc, s, q, k, h, m, j, hj, hq, ready(ds, book, live, short, rs, hold, es, defs, rc, s, q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}, K.and.r(Th.Term.is_closed(Bk.Term.Mat{k, h, m}, 0n), Th.Term.is_closed(Bk.Term.Lab{j}, 0n), c1), SV.when_in(q, True{}, {==}), open_app(ds, book, live, short, rs, hold, s, T, p, q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, w1, s, {==}, T, p, g))))
    case St.Step.call{+k, +n, +T0, +v, +o, +hh, +hd, +va, +wk}:
      call.with(ds, live, rs, rc, es, defs, s, t, u,
        call_eq(es, t, u, k, n, T0, v, o, (%Equal.sym(Bk.Term, t, t0, e1) : {Ev.Term.head(_) == Bk.Term.Ref{k} : Bk.Term}; hh), hd, (%Equal.sym(Bk.Term, t, t0, e1) : St.Walk<v, Nil{}, Ev.Term.args(_, Nil{}), u>; wk)),
        SV.settle(ds, book, live, short, rs, hold, es, defs, rc, s, t, w, s, {==}, t, {==}, True{}, T, p, g, ct, (%Equal.sym(Bk.Term, t, t0, e1) : {Ev.Eval.vals(es, _, True{}) == True{} : Bool}; va)))
    case St.Step.let_v{+q, +v, +y, +f, +hq, st, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Let{q, v, f}, e1, et) : {t == Bk.Term.Let{q, v, f} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Let{q, v, f}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Let{q, v, f}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, y, f}, eu) : Stepped<ds, rs, s, _>
      in_let(ds, rs, s, q, v, f, y, hq, open_let(ds, book, live, short, rs, hold, s, T, p, q, v, f, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Let{q, v, f}, w1, s, {==}, T, p, g)), (s1 => T1 => w2 => p1 => g1 => step(ds, book, live, short, rs, hold, es, defs, rc, v, y, st, v, {==}, s1, T1, w2, p1, g1, K.and.l(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), c1))))
    case St.Step.unlet{+q, +v, +f, +vv, +hf, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Let{q, v, f}, e1, et) : {t == Bk.Term.Let{q, v, f} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Let{q, v, f}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Let{q, v, f}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, v), eu) : Stepped<ds, rs, s, _>
      unlet(ds, book, live, short, rs, hold, es, defs, rc, s, q, v, f, K.and.l(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), c1), vv, hf, open_let(ds, book, live, short, rs, hold, s, T, p, q, v, f, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Let{q, v, f}, w1, s, {==}, T, p, g)))
    case St.Step.tup_a{+q, +a, +y, +b, +hq, st, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Tup{q, a, b}, e1, et) : {t == Bk.Term.Tup{q, a, b} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Tup{q, a, b}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Tup{q, a, b}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, y, b}, eu) : Stepped<ds, rs, s, _>
      in_fst(ds, rs, s, q, a, b, y, hq, open_tup(ds, book, live, short, rs, hold, s, T, p, q, a, b, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Tup{q, a, b}, w1, s, {==}, T, p, g)), (s1 => T1 => w2 => p1 => g1 => step(ds, book, live, short, rs, hold, es, defs, rc, a, y, st, a, {==}, s1, T1, w2, p1, g1, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), c1))))
    case St.Step.tup_b{+q, +a, +b, +y, _, st, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Tup{q, a, b}, e1, et) : {t == Bk.Term.Tup{q, a, b} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Tup{q, a, b}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Tup{q, a, b}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a, y}, eu) : Stepped<ds, rs, s, _>
      in_snd(ds, rs, s, q, a, b, y, open_tup(ds, book, live, short, rs, hold, s, T, p, q, a, b, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Tup{q, a, b}, w1, s, {==}, T, p, g)), (s1 => T1 => w2 => p1 => g1 => step(ds, book, live, short, rs, hold, es, defs, rc, b, y, st, b, {==}, s1, T1, w2, p1, g1, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), c1))))
    case St.Step.rwt{+e, +y, +P, +f, st, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Rwt{e, P, f}, e1, et) : {t == Bk.Term.Rwt{e, P, f} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Rwt{e, P, f}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Rwt{e, P, f}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{y, P, f}, eu) : Stepped<ds, rs, s, _>
      in_rwt(ds, rs, s, e, f, y, P, open_rwt(ds, book, live, short, rs, hold, s, T, p, e, f, P, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Rwt{e, P, f}, w1, s, {==}, T, p, g)), (s1 => T1 => w2 => p1 => g1 => step(ds, book, live, short, rs, hold, es, defs, rc, e, y, st, e, {==}, s1, T1, w2, p1, g1, K.and.l(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n), K.and.l(Bool.and(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), c1)))))
    case St.Step.cast{+P, +f, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, e1, et) : {t == Bk.Term.Rwt{Bk.Term.Rfl{}, P, f} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, f, eu) : Stepped<ds, rs, s, _>
      cast(ds, book, live, short, rs, hold, s, f, open_rwt(ds, book, live, short, rs, hold, s, T, p, Bk.Term.Rfl{}, f, P, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, w1, s, {==}, T, p, g)))
    case St.Step.min_a{+a, +y, +b, st, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Min{a, b}, e1, et) : {t == Bk.Term.Min{a, b} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Min{a, b}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Min{a, b}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Min{y, b}, eu) : Stepped<ds, rs, s, _>
      in_minl(ds, rs, s, a, b, y, open_min(ds, book, live, short, rs, hold, s, T, p, a, b, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Min{a, b}, w1, s, {==}, T, p, g)), (s1 => T1 => w2 => p1 => g1 => step(ds, book, live, short, rs, hold, es, defs, rc, a, y, st, a, {==}, s1, T1, w2, p1, g1, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), c1))))
    case St.Step.min_b{+a, +b, +y, _, st, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Min{a, b}, e1, et) : {t == Bk.Term.Min{a, b} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Min{a, b}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Min{a, b}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a, y}, eu) : Stepped<ds, rs, s, _>
      in_minr(ds, rs, s, a, b, y, open_min(ds, book, live, short, rs, hold, s, T, p, a, b, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Min{a, b}, w1, s, {==}, T, p, g)), (s1 => T1 => w2 => p1 => g1 => step(ds, book, live, short, rs, hold, es, defs, rc, b, y, st, b, {==}, s1, T1, w2, p1, g1, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), c1))))
    case St.Step.meet{+i, +j, +p0, +q, +hi, +hj, +et, +eu}:
      +tf = {Equal.trans(Bk.Term, t, t0, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, e1, et) : {t == Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}} : Bk.Term}}
      +w1 = {(%tf : Sw.Swap<rs, s, _>; w) : Sw.Swap<rs, s, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}>}
      +c1 = {(%tf : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ct) : {Th.Term.is_closed(Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, 0n) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p0, q))}, eu) : Stepped<ds, rs, s, _>
      meet(ds, book, live, short, rs, hold, s, i, j, p0, q, hi, hj, open_min(ds, book, live, short, rs, hold, s, T, p, Bk.Term.Lab{i}, Bk.Term.Lab{j}, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, w1, s, {==}, T, p, g)))
