# compiler: the tree theorem, case prj_cell, the nat switch (helper treeG3n)
# ==========================================================================
#
# tg3n.nat: the hole tg3.nat of sem_tree_g3.bend (same statement).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/routines/prims.bend as RP
import ../Machine/routines/nth.bend as RN
import ../Cir/simulation_numbers.bend as Z
import ../Cir/simulation_first_cell_division.bend as SFC
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_expr_main2.bend as SX2
import ./sem_prims.bend as SP
import ./sem_vm.bend as VM
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VMK
import ./sem_tree_bail.bend as STB
import ./sem_tree_makeapp.bend as SMA
import ./sem_tree_main.bend as STM
import ./sem_tree_g1a.bend as TG1A
import ./sem_tree_g2.bend as TG2
import ./sem_tree_g5s.bend as SG
import ./sem_tree_g3.bend as G3


# =============================================================================
# 1. Small facts
# =============================================================================

def tg3n.some_t(m: Maybe<&2, Bk.Term>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def tg3n.unsome(m: Maybe<&2, Bk.Term>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Efq{}
    case Some{t}:
      t

def tg3n.ns(-G: Type, +h: Bk.Term, +e: {None{} == Some{h} : Maybe<&2, Bk.Term>}) -> G:
  K.bool.ff(G, Equal.cong(Maybe<&2, Bk.Term>, Bool, z => tg3n.some_t(z), None{}, Some{h}, e))

def tg3n.ss(+a: Bk.Term, +b: Bk.Term, +e: {Some{a} == Some{b} : Maybe<&2, Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<&2, Bk.Term>, Bk.Term, z => tg3n.unsome(z), Some{a}, Some{b}, e)

def tg3n.name_sym(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool}:
  K.bool.case(Sd.Name.is_eq(a, b), {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool},
    +ht =>
      +e = CP.canon.name.is_eq.ok(a, b, ht)
      (%e : {Sd.Name.is_eq(a, _) == Sd.Name.is_eq(_, a) : Bool}; {==}),
    +hf =>
      K.bool.case(Sd.Name.is_eq(b, a), {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool},
        +ht2 =>
          +e2 = CP.canon.name.is_eq.ok(b, a, ht2)
          (%Equal.sym(List<&2, Word(8n)>, b, a, e2) : {Sd.Name.is_eq(a, _) == Sd.Name.is_eq(_, a) : Bool}; {==}),
        +hf2 => Equal.trans(Bool, Sd.Name.is_eq(a, b), False{}, Sd.Name.is_eq(b, a), hf,
          Equal.sym(Bool, Sd.Name.is_eq(b, a), False{}, hf2))))

def tg3n.mp(a: Bool, +b: Bool, +h: {Bool.or(Bool.not(a), b) == True{} : Bool}, +ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.bool.ff({b == True{} : Bool}, ha)

def tg3n.imp_trans(a: Bool, b: Bool, c: Bool, +h1: {Bool.or(Bool.not(a), b) == True{} : Bool}, +h2: {Bool.or(Bool.not(b), c) == True{} : Bool}) -> {Bool.or(Bool.not(a), c) == True{} : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      K.bool.ff({Bool.or(Bool.not(True{}), False{}) == True{} : Bool}, h2)
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      K.bool.ff({Bool.or(Bool.not(True{}), False{}) == True{} : Bool}, h1)
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def tg3n.imp_lv(live: Bool, fa: Bool, ft: Bool, a: Bool, b: Bool, +h1: {Bool.or(Bool.not(fa), ft) == True{} : Bool}, +h2: {Bool.or(Bool.not(a), b) == True{} : Bool}) -> {Bool.or(Bool.not((live || Bool.not(ft)) && a), (live || Bool.not(fa)) && b) == True{} : Bool}:
  match live fa ft a b:
    case True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      K.bool.ff({Bool.or(Bool.not((True{} || Bool.not(True{})) && True{}), (True{} || Bool.not(True{})) && False{}) == True{} : Bool}, h2)
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      K.bool.ff({Bool.or(Bool.not((True{} || Bool.not(False{})) && True{}), (True{} || Bool.not(True{})) && False{}) == True{} : Bool}, h1)
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      K.bool.ff({Bool.or(Bool.not((True{} || Bool.not(True{})) && True{}), (True{} || Bool.not(False{})) && False{}) == True{} : Bool}, h2)
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      K.bool.ff({Bool.or(Bool.not((True{} || Bool.not(False{})) && True{}), (True{} || Bool.not(False{})) && False{}) == True{} : Bool}, h2)
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      K.bool.ff({Bool.or(Bool.not((False{} || Bool.not(False{})) && True{}), (False{} || Bool.not(True{})) && True{}) == True{} : Bool}, h1)
    case False{} True{} False{} True{} False{}:
      K.bool.ff({Bool.or(Bool.not((False{} || Bool.not(False{})) && True{}), (False{} || Bool.not(True{})) && False{}) == True{} : Bool}, h1)
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      K.bool.ff({Bool.or(Bool.not((False{} || Bool.not(False{})) && True{}), (False{} || Bool.not(False{})) && False{}) == True{} : Bool}, h2)
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

# =============================================================================
# 2. Walk steps
# =============================================================================

def tg3n.U(+q: Bk.Quan, n: Nat, ys: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match n:
    case 0n:
      ys
    case 1n+p:
      Con{El.Arg{q, Bk.Term.Lab{Pg.Program.name.unit()}}, tg3n.U(q, p, ys)}

# the walk of the nat match on n (k units pushed so far): arm n, or the rest on n - |arms|
def tg3n.NW(a2: List<&2, Bk.Term>, n: Nat, +R: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +k: Nat, +ys: List<&2, El.Arg>) -> Maybe<Maybe<Bk.Term>>:
  match a2:
    case Nil{}:
      El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, k, ys)})
    case Con{a, rest}:
      match n:
        case 0n:
          El.Eval.walk(a, e, ys)
        case 1n+p:
          tg3n.NW(rest, p, R, e, q, 1n+k, ys)

def tg3n.mat_hit(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +j: List<&2, Word(8n)>, +q: Bk.Quan, +e: List<&2, Bk.Term>,
  +rest: List<&2, El.Arg>, +hl: {El.Quan.live(q) == True{} : Bool}, +hk: {Sd.Name.is_eq(j, k) == True{} : Bool}) ->
  {El.Eval.walk(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}) == El.Eval.walk(h, e, rest) : Maybe<Maybe<Bk.Term>>}:
  (%Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {El.Eval.walk.if(_, El.Eval.walk.pick(Sd.Name.is_eq(j, k), El.Eval.walk(h, e, rest),
      El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}))) == El.Eval.walk(h, e, rest) : Maybe<Maybe<Bk.Term>>};
    (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, hk) :
      {El.Eval.walk.pick(_, El.Eval.walk(h, e, rest),
        El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})) == El.Eval.walk(h, e, rest) : Maybe<Maybe<Bk.Term>>}; {==}))

def tg3n.mat_miss(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +j: List<&2, Word(8n)>, +q: Bk.Quan, +e: List<&2, Bk.Term>,
  +rest: List<&2, El.Arg>, +hl: {El.Quan.live(q) == True{} : Bool}, +hk: {Sd.Name.is_eq(j, k) == False{} : Bool}) ->
  {El.Eval.walk(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}) ==
    El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}) : Maybe<Maybe<Bk.Term>>}:
  (%Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {El.Eval.walk.if(_, El.Eval.walk.pick(Sd.Name.is_eq(j, k), El.Eval.walk(h, e, rest),
      El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}))) == El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}) : Maybe<Maybe<Bk.Term>>};
    (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, hk) :
      {El.Eval.walk.pick(_, El.Eval.walk(h, e, rest),
        El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})) == El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}) : Maybe<Maybe<Bk.Term>>}; {==}))

def tg3n.prj_tup(+h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +e: List<&2, Bk.Term>,
  +rest: List<&2, El.Arg>, +hl: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Bk.Term.Prj{h}, e, Con{El.Arg{q, Bk.Term.Tup{r, a, b}}, rest}) ==
    El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}) : Maybe<Maybe<Bk.Term>>}:
  (%Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {El.Eval.walk.if(_, El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}})) ==
      El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}) : Maybe<Maybe<Bk.Term>>}; {==})


def tg3n.find_walk(t: Bk.Term, +name: List<&2, Word(8n)>, +h: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +ys: List<&2, El.Arg>,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hf: {Cg.Cg.nat_find_mat(t, name) == Some{h} : Maybe<&2, Bk.Term>}) -> {El.Eval.walk(t, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}:
  match t:
    case Bk.Term.Mat{+k, +h0, +m}:
      K.bool.case(Sd.Name.is_eq(k, name), {El.Eval.walk(Bk.Term.Mat{k, h0, m}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>},
        +ht =>
          +eh = tg3n.ss(h0, h, (%ht : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{h} : Maybe<&2, Bk.Term>}; hf))
          +hk : {Sd.Name.is_eq(name, k) == True{} : Bool} = Equal.trans(Bool, Sd.Name.is_eq(name, k), Sd.Name.is_eq(k, name), True{}, tg3n.name_sym(name, k), ht)
          Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Mat{k, h0, m}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}), El.Eval.walk(h0, e, ys), El.Eval.walk(h, e, ys),
            tg3n.mat_hit(k, h0, m, name, q, e, ys, hl, hk),
            Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk(z, e, ys), h0, h, eh)),
        +hf2 =>
          +hk : {Sd.Name.is_eq(name, k) == False{} : Bool} = Equal.trans(Bool, Sd.Name.is_eq(name, k), Sd.Name.is_eq(k, name), False{}, tg3n.name_sym(name, k), hf2)
          Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Mat{k, h0, m}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}),
            El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}), El.Eval.walk(h, e, ys),
            tg3n.mat_miss(k, h0, m, name, q, e, ys, hl, hk),
            tg3n.find_walk(m, name, h, e, q, ys, hl, (%hf2 : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{h} : Maybe<&2, Bk.Term>}; hf))))
    case Bk.Term.Var{+z0}:
      tg3n.ns({El.Eval.walk(Bk.Term.Var{z0}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Ref{+z0}:
      tg3n.ns({El.Eval.walk(Bk.Term.Ref{z0}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Ann{+z0, +z1}:
      tg3n.ns({El.Eval.walk(Bk.Term.Ann{z0, z1}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Let{+z0, +z1, +z2}:
      tg3n.ns({El.Eval.walk(Bk.Term.Let{z0, z1, z2}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Typ{+z0}:
      tg3n.ns({El.Eval.walk(Bk.Term.Typ{z0}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Min{+z0, +z1}:
      tg3n.ns({El.Eval.walk(Bk.Term.Min{z0, z1}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.All{+z0, +z1, +z2}:
      tg3n.ns({El.Eval.walk(Bk.Term.All{z0, z1, z2}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Lam{+z0, +z1}:
      tg3n.ns({El.Eval.walk(Bk.Term.Lam{z0, z1}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.App{+z0, +z1, +z2}:
      tg3n.ns({El.Eval.walk(Bk.Term.App{z0, z1, z2}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      tg3n.ns({El.Eval.walk(Bk.Term.Sig{z0, z1, z2}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      tg3n.ns({El.Eval.walk(Bk.Term.Tup{z0, z1, z2}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Prj{+z0}:
      tg3n.ns({El.Eval.walk(Bk.Term.Prj{z0}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Enu{+z0}:
      tg3n.ns({El.Eval.walk(Bk.Term.Enu{z0}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Lab{+z0}:
      tg3n.ns({El.Eval.walk(Bk.Term.Lab{z0}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Efq{}:
      tg3n.ns({El.Eval.walk(Bk.Term.Efq{}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      tg3n.ns({El.Eval.walk(Bk.Term.Eql{z0, z1, z2}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Rfl{}:
      tg3n.ns({El.Eval.walk(Bk.Term.Rfl{}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      tg3n.ns({El.Eval.walk(Bk.Term.Rwt{z0, z1, z2}, e, Con{El.Arg{q, Bk.Term.Lab{name}}, ys}) == El.Eval.walk(h, e, ys) : Maybe<Maybe<Bk.Term>>}, h, hf)


# =============================================================================
# 3. Subterms
# =============================================================================

type tg3n.Sub<+a: Bk.Term, +t: Bk.Term> is Data:
  tg3n.Sub{
    hf: @+d:Nat -> {Bool.or(Bool.not(Cg.Cg.free_in(a, d)), Cg.Cg.free_in(t, d)) == True{} : Bool},
    hn: @+ks:List<&2, List<&2, Word(8n)>> -> {Bool.or(Bool.not(STM.stm.NamesOk(ks, t)), STM.stm.NamesOk(ks, a)) == True{} : Bool},
    hz: {Nat.is_le(Pg.Term.size(a), Pg.Term.size(t)) == True{} : Bool}}

def tg3n.sub_refl(+t: Bk.Term) -> tg3n.Sub<t, t>:
  tg3n.Sub{+d => TG2.tg2.imp_or_self(Cg.Cg.free_in(t, d)),
   +ks => TG2.tg2.imp_or_self(STM.stm.NamesOk(ks, t)), SE.se.nat_le_refl(Pg.Term.size(t))}

def tg3n.sub_trans(+a: Bk.Term, +b: Bk.Term, +t: Bk.Term, +h1: tg3n.Sub<a, b>, +h2: tg3n.Sub<b, t>) -> tg3n.Sub<a, t>:
  match h1:
    case tg3n.Sub{f1, n1, z1}:
      match h2:
        case tg3n.Sub{f2, n2, z2}:
          tg3n.Sub{+d => tg3n.imp_trans(Cg.Cg.free_in(a, d), Cg.Cg.free_in(b, d), Cg.Cg.free_in(t, d), f1(d), f2(d)),
           +ks => tg3n.imp_trans(STM.stm.NamesOk(ks, t), STM.stm.NamesOk(ks, b), STM.stm.NamesOk(ks, a), n2(ks), n1(ks)),
           SE.se.nat_le_trans(Pg.Term.size(a), Pg.Term.size(b), Pg.Term.size(t), z1, z2)}

def tg3n.sub_prj(+h: Bk.Term) -> tg3n.Sub<h, Bk.Term.Prj{h}>:
  tg3n.Sub{+d => TG2.tg2.imp_or_self(Cg.Cg.free_in(h, d)),
   +ks => TG2.tg2.imp_or_self(STM.stm.NamesOk(ks, h)),
   SE.se.nat_le_succ_r(Pg.Term.size(h), Pg.Term.size(h), SE.se.nat_le_refl(Pg.Term.size(h)))}

def tg3n.sub_mh(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term) -> tg3n.Sub<h, Bk.Term.Mat{k, h, m}>:
  tg3n.Sub{+d => TG2.tg2.imp_or_l(Cg.Cg.free_in(h, d), Cg.Cg.free_in(m, d)),
   +ks => TG2.tg2.imp_and3_2(SE.LabOk(ks, k), STM.stm.NamesOk(ks, h), STM.stm.NamesOk(ks, m)),
   SE.se.nat_le_succ_r(Pg.Term.size(h), Nat.add(Pg.Term.size(h), Pg.Term.size(m)), SE.se.nat_le_add_r(Pg.Term.size(h), Pg.Term.size(m)))}

def tg3n.sub_mm(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term) -> tg3n.Sub<m, Bk.Term.Mat{k, h, m}>:
  tg3n.Sub{+d => TG2.tg2.imp_or_r(Cg.Cg.free_in(h, d), Cg.Cg.free_in(m, d)),
   +ks => TG2.tg2.imp_and3_3(SE.LabOk(ks, k), STM.stm.NamesOk(ks, h), STM.stm.NamesOk(ks, m)),
   SE.se.nat_le_succ_r(Pg.Term.size(m), Nat.add(Pg.Term.size(h), Pg.Term.size(m)), SE.se.nat_le_add_l(Pg.Term.size(h), Pg.Term.size(m)))}

def tg3n.AllSub(a2: List<&2, Bk.Term>, +t: Bk.Term) -> Type:
  match a2:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      tg3n.Sub<a, t> & tg3n.AllSub(rest, t)

def tg3n.allsub_trans(a2: List<&2, Bk.Term>, +b: Bk.Term, +t: Bk.Term, h: tg3n.AllSub(a2, b), +hb: tg3n.Sub<b, t>) -> tg3n.AllSub(a2, t):
  match a2:
    case Nil{}:
      Unit{}
    case Con{+a, rest}:
      (h1, h2) = h
      (tg3n.sub_trans(a, b, t, h1, hb), tg3n.allsub_trans(rest, b, t, h2, hb))

def tg3n.find_sub(t: Bk.Term, +name: List<&2, Word(8n)>, +h: Bk.Term,
  +hf: {Cg.Cg.nat_find_mat(t, name) == Some{h} : Maybe<&2, Bk.Term>}) -> tg3n.Sub<h, t>:
  match t:
    case Bk.Term.Mat{+k, +h0, +m}:
      K.bool.case(Sd.Name.is_eq(k, name), tg3n.Sub<h, Bk.Term.Mat{k, h0, m}>,
        +ht =>
          +eh = tg3n.ss(h0, h, (%ht : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{h} : Maybe<&2, Bk.Term>}; hf))
          (%eh : tg3n.Sub<_, Bk.Term.Mat{k, h0, m}>; tg3n.sub_mh(k, h0, m)),
        +hf2 =>
          tg3n.sub_trans(h, m, Bk.Term.Mat{k, h0, m},
            tg3n.find_sub(m, name, h, (%hf2 : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{h} : Maybe<&2, Bk.Term>}; hf)), tg3n.sub_mm(k, h0, m)))
    case Bk.Term.Var{+z0}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Var{z0}>, h, hf)
    case Bk.Term.Ref{+z0}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Ref{z0}>, h, hf)
    case Bk.Term.Ann{+z0, +z1}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Ann{z0, z1}>, h, hf)
    case Bk.Term.Let{+z0, +z1, +z2}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Let{z0, z1, z2}>, h, hf)
    case Bk.Term.Typ{+z0}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Typ{z0}>, h, hf)
    case Bk.Term.Min{+z0, +z1}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Min{z0, z1}>, h, hf)
    case Bk.Term.All{+z0, +z1, +z2}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.All{z0, z1, z2}>, h, hf)
    case Bk.Term.Lam{+z0, +z1}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Lam{z0, z1}>, h, hf)
    case Bk.Term.App{+z0, +z1, +z2}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.App{z0, z1, z2}>, h, hf)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Sig{z0, z1, z2}>, h, hf)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Tup{z0, z1, z2}>, h, hf)
    case Bk.Term.Prj{+z0}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Prj{z0}>, h, hf)
    case Bk.Term.Enu{+z0}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Enu{z0}>, h, hf)
    case Bk.Term.Lab{+z0}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Lab{z0}>, h, hf)
    case Bk.Term.Efq{}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Efq{}>, h, hf)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Eql{z0, z1, z2}>, h, hf)
    case Bk.Term.Rfl{}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Rfl{}>, h, hf)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      tg3n.ns(tg3n.Sub<h, Bk.Term.Rwt{z0, z1, z2}>, h, hf)


def tg3n.strip_walk(n: Nat, h: Bk.Term, +a: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +ys: List<&2, El.Arg>,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hs: {Cg.Cg.strip_units(n, h) == Some{a} : Maybe<&2, Bk.Term>}) -> {El.Eval.walk(h, e, tg3n.U(q, n, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}:
  match n:
    case 0n:
      Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk(z, e, ys), h, a, tg3n.ss(h, a, hs))
    case 1n++p:
      match h:
        case Bk.Term.Mat{+k, +h1, mm}:
          match mm:
            case Bk.Term.Efq{}:
              K.bool.case(Sd.Name.is_eq(k, Pg.Program.name.unit()), {El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Efq{}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>},
                +ht =>
                  +hk : {Sd.Name.is_eq(Pg.Program.name.unit(), k) == True{} : Bool} =
                    Equal.trans(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), k), Sd.Name.is_eq(k, Pg.Program.name.unit()), True{},
                      tg3n.name_sym(Pg.Program.name.unit(), k), ht)
                  Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Efq{}}, e, tg3n.U(q, 1n+p, ys)),
                    El.Eval.walk(h1, e, tg3n.U(q, p, ys)), El.Eval.walk(a, e, ys),
                    tg3n.mat_hit(k, h1, Bk.Term.Efq{}, Pg.Program.name.unit(), q, e, tg3n.U(q, p, ys), hl, hk),
                    tg3n.strip_walk(p, h1, a, e, q, ys, hl, (%ht : {Mc.Img.maybe_if(Bk.Term, _, u => Cg.Cg.strip_units(p, h1), u => None{}) == Some{a} : Maybe<&2, Bk.Term>}; hs))),
                +hf =>
                  tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Efq{}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, (%hf : {Mc.Img.maybe_if(Bk.Term, _, u => Cg.Cg.strip_units(p, h1), u => None{}) == Some{a} : Maybe<&2, Bk.Term>}; hs)))
            case Bk.Term.Var{+w0}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Var{w0}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Ref{+w0}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Ref{w0}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Ann{+w0, +w1}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Ann{w0, w1}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Let{+w0, +w1, +w2}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Let{w0, w1, w2}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Typ{+w0}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Typ{w0}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Min{+w0, +w1}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Min{w0, w1}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.All{+w0, +w1, +w2}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.All{w0, w1, w2}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Lam{+w0, +w1}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Lam{w0, w1}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.App{+w0, +w1, +w2}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.App{w0, w1, w2}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Sig{+w0, +w1, +w2}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Sig{w0, w1, w2}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Tup{+w0, +w1, +w2}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Tup{w0, w1, w2}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Prj{+w0}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Prj{w0}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Enu{+w0}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Enu{w0}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Lab{+w0}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Lab{w0}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Mat{+w0, +w1, +w2}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Mat{w0, w1, w2}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Eql{+w0, +w1, +w2}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Eql{w0, w1, w2}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Rfl{}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Rfl{}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
            case Bk.Term.Rwt{+w0, +w1, +w2}:
              tg3n.ns({El.Eval.walk(Bk.Term.Mat{k, h1, Bk.Term.Rwt{w0, w1, w2}}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Var{+z0}:
          tg3n.ns({El.Eval.walk(Bk.Term.Var{z0}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Ref{+z0}:
          tg3n.ns({El.Eval.walk(Bk.Term.Ref{z0}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Ann{+z0, +z1}:
          tg3n.ns({El.Eval.walk(Bk.Term.Ann{z0, z1}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Let{+z0, +z1, +z2}:
          tg3n.ns({El.Eval.walk(Bk.Term.Let{z0, z1, z2}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Typ{+z0}:
          tg3n.ns({El.Eval.walk(Bk.Term.Typ{z0}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Min{+z0, +z1}:
          tg3n.ns({El.Eval.walk(Bk.Term.Min{z0, z1}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.All{+z0, +z1, +z2}:
          tg3n.ns({El.Eval.walk(Bk.Term.All{z0, z1, z2}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Lam{+z0, +z1}:
          tg3n.ns({El.Eval.walk(Bk.Term.Lam{z0, z1}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.App{+z0, +z1, +z2}:
          tg3n.ns({El.Eval.walk(Bk.Term.App{z0, z1, z2}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Sig{+z0, +z1, +z2}:
          tg3n.ns({El.Eval.walk(Bk.Term.Sig{z0, z1, z2}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Tup{+z0, +z1, +z2}:
          tg3n.ns({El.Eval.walk(Bk.Term.Tup{z0, z1, z2}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Prj{+z0}:
          tg3n.ns({El.Eval.walk(Bk.Term.Prj{z0}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Enu{+z0}:
          tg3n.ns({El.Eval.walk(Bk.Term.Enu{z0}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Lab{+z0}:
          tg3n.ns({El.Eval.walk(Bk.Term.Lab{z0}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Efq{}:
          tg3n.ns({El.Eval.walk(Bk.Term.Efq{}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Eql{+z0, +z1, +z2}:
          tg3n.ns({El.Eval.walk(Bk.Term.Eql{z0, z1, z2}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Rfl{}:
          tg3n.ns({El.Eval.walk(Bk.Term.Rfl{}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)
        case Bk.Term.Rwt{+z0, +z1, +z2}:
          tg3n.ns({El.Eval.walk(Bk.Term.Rwt{z0, z1, z2}, e, tg3n.U(q, 1n+p, ys)) == El.Eval.walk(a, e, ys) : Maybe<Maybe<Bk.Term>>}, a, hs)

def tg3n.strip_sub(n: Nat, +h: Bk.Term, +a: Bk.Term,
  +hs: {Cg.Cg.strip_units(n, h) == Some{a} : Maybe<&2, Bk.Term>}) -> tg3n.Sub<a, h>:
  match n:
    case 0n:
      (%tg3n.ss(h, a, hs) : tg3n.Sub<_, h>; tg3n.sub_refl(h))
    case 1n++p:
      match h:
        case Bk.Term.Mat{+k, +h1, mm}:
          match mm:
            case Bk.Term.Efq{}:
              K.bool.case(Sd.Name.is_eq(k, Pg.Program.name.unit()), tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Efq{}}>,
                +ht =>
                  tg3n.sub_trans(a, h1, Bk.Term.Mat{k, h1, Bk.Term.Efq{}},
                    tg3n.strip_sub(p, h1, a, (%ht : {Mc.Img.maybe_if(Bk.Term, _, u => Cg.Cg.strip_units(p, h1), u => None{}) == Some{a} : Maybe<&2, Bk.Term>}; hs)),
                    tg3n.sub_mh(k, h1, Bk.Term.Efq{})),
                +hf =>
                  tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Efq{}}>, a, (%hf : {Mc.Img.maybe_if(Bk.Term, _, u => Cg.Cg.strip_units(p, h1), u => None{}) == Some{a} : Maybe<&2, Bk.Term>}; hs)))
            case Bk.Term.Var{+w0}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Var{w0}}>, a, hs)
            case Bk.Term.Ref{+w0}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Ref{w0}}>, a, hs)
            case Bk.Term.Ann{+w0, +w1}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Ann{w0, w1}}>, a, hs)
            case Bk.Term.Let{+w0, +w1, +w2}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Let{w0, w1, w2}}>, a, hs)
            case Bk.Term.Typ{+w0}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Typ{w0}}>, a, hs)
            case Bk.Term.Min{+w0, +w1}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Min{w0, w1}}>, a, hs)
            case Bk.Term.All{+w0, +w1, +w2}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.All{w0, w1, w2}}>, a, hs)
            case Bk.Term.Lam{+w0, +w1}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Lam{w0, w1}}>, a, hs)
            case Bk.Term.App{+w0, +w1, +w2}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.App{w0, w1, w2}}>, a, hs)
            case Bk.Term.Sig{+w0, +w1, +w2}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Sig{w0, w1, w2}}>, a, hs)
            case Bk.Term.Tup{+w0, +w1, +w2}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Tup{w0, w1, w2}}>, a, hs)
            case Bk.Term.Prj{+w0}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Prj{w0}}>, a, hs)
            case Bk.Term.Enu{+w0}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Enu{w0}}>, a, hs)
            case Bk.Term.Lab{+w0}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Lab{w0}}>, a, hs)
            case Bk.Term.Mat{+w0, +w1, +w2}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Mat{w0, w1, w2}}>, a, hs)
            case Bk.Term.Eql{+w0, +w1, +w2}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Eql{w0, w1, w2}}>, a, hs)
            case Bk.Term.Rfl{}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Rfl{}}>, a, hs)
            case Bk.Term.Rwt{+w0, +w1, +w2}:
              tg3n.ns(tg3n.Sub<a, Bk.Term.Mat{k, h1, Bk.Term.Rwt{w0, w1, w2}}>, a, hs)
        case Bk.Term.Var{+z0}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Var{z0}>, a, hs)
        case Bk.Term.Ref{+z0}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Ref{z0}>, a, hs)
        case Bk.Term.Ann{+z0, +z1}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Ann{z0, z1}>, a, hs)
        case Bk.Term.Let{+z0, +z1, +z2}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Let{z0, z1, z2}>, a, hs)
        case Bk.Term.Typ{+z0}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Typ{z0}>, a, hs)
        case Bk.Term.Min{+z0, +z1}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Min{z0, z1}>, a, hs)
        case Bk.Term.All{+z0, +z1, +z2}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.All{z0, z1, z2}>, a, hs)
        case Bk.Term.Lam{+z0, +z1}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Lam{z0, z1}>, a, hs)
        case Bk.Term.App{+z0, +z1, +z2}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.App{z0, z1, z2}>, a, hs)
        case Bk.Term.Sig{+z0, +z1, +z2}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Sig{z0, z1, z2}>, a, hs)
        case Bk.Term.Tup{+z0, +z1, +z2}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Tup{z0, z1, z2}>, a, hs)
        case Bk.Term.Prj{+z0}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Prj{z0}>, a, hs)
        case Bk.Term.Enu{+z0}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Enu{z0}>, a, hs)
        case Bk.Term.Lab{+z0}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Lab{z0}>, a, hs)
        case Bk.Term.Efq{}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Efq{}>, a, hs)
        case Bk.Term.Eql{+z0, +z1, +z2}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Eql{z0, z1, z2}>, a, hs)
        case Bk.Term.Rfl{}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Rfl{}>, a, hs)
        case Bk.Term.Rwt{+z0, +z1, +z2}:
          tg3n.ns(tg3n.Sub<a, Bk.Term.Rwt{z0, z1, z2}>, a, hs)

# =============================================================================
# 9. The nat switch
# =============================================================================

def tg3n.nat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +nm: Cg.Cg.NatMatch,
  +hm: {Cg.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{}) == Some{nm} : Maybe<&2, Cg.Cg.NatMatch>}
) -> G3.tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, body, Some{nm}):
  ?TODO
