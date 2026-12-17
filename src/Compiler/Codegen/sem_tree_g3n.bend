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
def tg3n.b_aac(a: Bool, c: Bool, ) -> {Bool.or(Bool.not(a || (a || c)), a || c) == True{} : Bool}:
  match a c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}
def tg3n.b_andl(a: Bool, c: Bool, ) -> {Bool.or(Bool.not(a && c), a) == True{} : Bool}:
  match a c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}
def tg3n.b_mh(a: Bool, b: Bool, c: Bool, d: Bool, ) -> {Bool.or(Bool.not((a && b) || ((a || c) && (b || d))), a || c) == True{} : Bool}:
  match a b c d:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}
def tg3n.b_mm(a: Bool, b: Bool, c: Bool, d: Bool, ) -> {Bool.or(Bool.not((a && b) || ((a || c) && (b || d))), b || d) == True{} : Bool}:
  match a b c d:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

# =============================================================================
# 3b. Ef and Sg along the nat match
# =============================================================================

def tg3n.P(+b: Bool, +t: Bk.Term, +n: Nat, +ps: List<&2, El.Arg>) -> Bool:
  Bool.pick(Bool, b, SG.tg5.Ef(t, n), SG.tg5.Sg(t, n, ps))

def tg3n.pp_prj(b: Bool, +body: Bk.Term, +X: Nat, +ps: List<&2, El.Arg>) -> {Bool.or(Bool.not(tg3n.P(b, Bk.Term.Prj{body}, 1n+X, ps)), tg3n.P(b, body, 2n+X, ps)) == True{} : Bool}:
  match b:
    case True{}:
      TG2.tg2.imp_or_self(SG.tg5.Ef(body, 2n+X))
    case False{}:
      tg3n.b_aac(SG.tg5.Ef(body, 2n+X), SG.tg5.Sg1(body, 2n+X, ps))

def tg3n.pp_mh(b: Bool, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Nat, +ps: List<&2, El.Arg>) ->
  {Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h, m}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}:
  match b:
    case True{}:
      tg3n.b_andl(SG.tg5.Ef(h, s), SG.tg5.Ef(m, 1n+s))
    case False{}:
      tg3n.b_mh(SG.tg5.Ef(h, s), SG.tg5.Ef(m, 1n+s), SG.tg5.Sg1(h, s, ps), SG.tg5.Sg1(m, 1n+s, ps))

def tg3n.pp_mm(b: Bool, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Nat, +ps: List<&2, El.Arg>) ->
  {Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h, m}, 1n+s, ps)), tg3n.P(b, m, 1n+s, ps)) == True{} : Bool}:
  match b:
    case True{}:
      TG2.tg2.imp_and_r(SG.tg5.Ef(h, s), SG.tg5.Ef(m, 1n+s))
    case False{}:
      tg3n.b_mm(SG.tg5.Ef(h, s), SG.tg5.Ef(m, 1n+s), SG.tg5.Sg1(h, s, ps), SG.tg5.Sg1(m, 1n+s, ps))

def tg3n.find_p(t: Bk.Term, +name: List<&2, Word(8n)>, +h: Bk.Term,
  +hf: {Cg.Cg.nat_find_mat(t, name) == Some{h} : Maybe<&2, Bk.Term>}, +b: Bool, +s: Nat, +ps: List<&2, El.Arg>) ->
  {Bool.or(Bool.not(tg3n.P(b, t, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}:
  match t:
    case Bk.Term.Mat{+k, +h0, +m}:
      K.bool.case(Sd.Name.is_eq(k, name), {Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h0, m}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool},
        +ht =>
          +eh = tg3n.ss(h0, h, (%ht : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{h} : Maybe<&2, Bk.Term>}; hf))
          (%eh : {Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h0, m}, 1n+s, ps)), tg3n.P(b, _, s, ps)) == True{} : Bool}; tg3n.pp_mh(b, k, h0, m, s, ps)),
        +hf2 =>
          tg3n.imp_trans(tg3n.P(b, Bk.Term.Mat{k, h0, m}, 1n+s, ps), tg3n.P(b, m, 1n+s, ps), tg3n.P(b, h, s, ps),
            tg3n.pp_mm(b, k, h0, m, s, ps),
            tg3n.find_p(m, name, h, (%hf2 : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{h} : Maybe<&2, Bk.Term>}; hf), b, s, ps)))
    case Bk.Term.Var{+z0}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Var{z0}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Ref{+z0}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Ref{z0}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Ann{+z0, +z1}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Ann{z0, z1}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Let{+z0, +z1, +z2}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Let{z0, z1, z2}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Typ{+z0}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Typ{z0}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Min{+z0, +z1}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Min{z0, z1}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.All{+z0, +z1, +z2}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.All{z0, z1, z2}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Lam{+z0, +z1}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Lam{z0, z1}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.App{+z0, +z1, +z2}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.App{z0, z1, z2}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Sig{z0, z1, z2}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Tup{z0, z1, z2}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Prj{+z0}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Prj{z0}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Enu{+z0}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Enu{z0}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Lab{+z0}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Lab{z0}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Efq{}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Efq{}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Eql{z0, z1, z2}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Rfl{}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Rfl{}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Rwt{z0, z1, z2}, 1n+s, ps)), tg3n.P(b, h, s, ps)) == True{} : Bool}, h, hf)


def tg3n.strip_p(n: Nat, +h: Bk.Term, +a: Bk.Term,
  +hs: {Cg.Cg.strip_units(n, h) == Some{a} : Maybe<&2, Bk.Term>}, +b: Bool, +s: Nat, +ps: List<&2, El.Arg>) ->
  {Bool.or(Bool.not(tg3n.P(b, h, Nat.add(n, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}:
  match n:
    case 0n:
      (%tg3n.ss(h, a, hs) : {Bool.or(Bool.not(tg3n.P(b, h, s, ps)), tg3n.P(b, _, s, ps)) == True{} : Bool}; TG2.tg2.imp_or_self(tg3n.P(b, h, s, ps)))
    case 1n++p:
      match h:
        case Bk.Term.Mat{+k, +h1, mm}:
          match mm:
            case Bk.Term.Efq{}:
              K.bool.case(Sd.Name.is_eq(k, Pg.Program.name.unit()), {Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Efq{}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool},
                +ht =>
                  tg3n.imp_trans(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Efq{}}, 1n+Nat.add(p, s), ps), tg3n.P(b, h1, Nat.add(p, s), ps), tg3n.P(b, a, s, ps),
                    tg3n.pp_mh(b, k, h1, Bk.Term.Efq{}, Nat.add(p, s), ps),
                    tg3n.strip_p(p, h1, a, (%ht : {Mc.Img.maybe_if(Bk.Term, _, u => Cg.Cg.strip_units(p, h1), u => None{}) == Some{a} : Maybe<&2, Bk.Term>}; hs), b, s, ps)),
                +hf =>
                  tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Efq{}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, (%hf : {Mc.Img.maybe_if(Bk.Term, _, u => Cg.Cg.strip_units(p, h1), u => None{}) == Some{a} : Maybe<&2, Bk.Term>}; hs)))
            case Bk.Term.Var{+w0}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Var{w0}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Ref{+w0}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Ref{w0}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Ann{+w0, +w1}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Ann{w0, w1}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Let{+w0, +w1, +w2}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Let{w0, w1, w2}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Typ{+w0}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Typ{w0}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Min{+w0, +w1}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Min{w0, w1}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.All{+w0, +w1, +w2}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.All{w0, w1, w2}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Lam{+w0, +w1}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Lam{w0, w1}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.App{+w0, +w1, +w2}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.App{w0, w1, w2}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Sig{+w0, +w1, +w2}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Sig{w0, w1, w2}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Tup{+w0, +w1, +w2}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Tup{w0, w1, w2}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Prj{+w0}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Prj{w0}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Enu{+w0}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Enu{w0}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Lab{+w0}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Lab{w0}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Mat{+w0, +w1, +w2}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Mat{w0, w1, w2}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Eql{+w0, +w1, +w2}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Eql{w0, w1, w2}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Rfl{}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Rfl{}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
            case Bk.Term.Rwt{+w0, +w1, +w2}:
              tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Mat{k, h1, Bk.Term.Rwt{w0, w1, w2}}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Var{+z0}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Var{z0}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Ref{+z0}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Ref{z0}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Ann{+z0, +z1}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Ann{z0, z1}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Let{+z0, +z1, +z2}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Let{z0, z1, z2}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Typ{+z0}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Typ{z0}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Min{+z0, +z1}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Min{z0, z1}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.All{+z0, +z1, +z2}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.All{z0, z1, z2}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Lam{+z0, +z1}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Lam{z0, z1}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.App{+z0, +z1, +z2}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.App{z0, z1, z2}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Sig{+z0, +z1, +z2}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Sig{z0, z1, z2}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Tup{+z0, +z1, +z2}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Tup{z0, z1, z2}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Prj{+z0}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Prj{z0}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Enu{+z0}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Enu{z0}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Lab{+z0}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Lab{z0}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Efq{}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Efq{}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Eql{+z0, +z1, +z2}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Eql{z0, z1, z2}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Rfl{}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Rfl{}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)
        case Bk.Term.Rwt{+z0, +z1, +z2}:
          tg3n.ns({Bool.or(Bool.not(tg3n.P(b, Bk.Term.Rwt{z0, z1, z2}, 1n+Nat.add(p, s), ps)), tg3n.P(b, a, s, ps)) == True{} : Bool}, a, hs)

def tg3n.AllI(+b: Bool, a2: List<&2, Bk.Term>, +t: Bk.Term, +n: Nat, +s: Nat, +ps: List<&2, El.Arg>) -> Type:
  match a2:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      {Bool.or(Bool.not(tg3n.P(b, t, n, ps)), tg3n.P(b, a, s, ps)) == True{} : Bool} & tg3n.AllI(b, rest, t, n, s, ps)

def tg3n.alli_trans(+b: Bool, a2: List<&2, Bk.Term>, +t: Bk.Term, +u: Bk.Term, +n: Nat, +m: Nat, +s: Nat, +ps: List<&2, El.Arg>,
  +hl: {Bool.or(Bool.not(tg3n.P(b, u, m, ps)), tg3n.P(b, t, n, ps)) == True{} : Bool}, h: tg3n.AllI(b, a2, t, n, s, ps)) -> tg3n.AllI(b, a2, u, m, s, ps):
  match a2:
    case Nil{}:
      Unit{}
    case Con{+a, rest}:
      (+h1, h2) = h
      (tg3n.imp_trans(tg3n.P(b, u, m, ps), tg3n.P(b, t, n, ps), tg3n.P(b, a, s, ps), hl, h1), tg3n.alli_trans(b, rest, t, u, n, m, s, ps, hl, h2))

# =============================================================================
# 4. peel_nat
# =============================================================================

def tg3n.Push(acc: List<&2, Bk.Term>, a2: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match a2:
    case Nil{}:
      acc
    case Con{a, rest}:
      tg3n.Push(Con{a, acc}, rest)

# what peel_nat(lim, t, depth, acc) == Some{NatMatch{A, R, c}} says: the arms a2 found at t,
# their walks, and their subterm facts
type tg3n.PO<+t: Bk.Term, +depth: Nat, +acc: List<&2, Bk.Term>, +A: List<&2, Bk.Term>, +R: Bk.Term, +c: U32> is Data:
  tg3n.PO{a2: List<&2, Bk.Term>,
    ha: {A == List.reverse(&2, Bk.Term, tg3n.Push(acc, a2)) : List<&2, Bk.Term>},
    hc: {c == U32.from_nat(Nat.add(List.length(&2, Bk.Term, a2), depth)) : U32},
    hs: tg3n.AllSub(a2, t),
    hr: tg3n.Sub<R, t>,
    hP: @+b:Bool -> @+s:Nat -> @+ps:List<&2, El.Arg> ->
      tg3n.AllI(b, a2, t, 1n+Nat.add(depth, s), s, ps) &
      {Bool.or(Bool.not(tg3n.P(b, t, 1n+Nat.add(depth, s), ps)), tg3n.P(b, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, a2), depth), s), ps)) == True{} : Bool},
    hw: @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} ->
      {El.Eval.walk(t, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, depth, ys)}) == tg3n.NW(a2, n, R, e, q, depth, ys) : Maybe<Maybe<Bk.Term>>}}

def tg3n.nm_some(m: Maybe<&2, Cg.Cg.NatMatch>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def tg3n.nm_a(m: Maybe<&2, Cg.Cg.NatMatch>) -> List<&2, Bk.Term>:
  match m:
    case None{}:
      Nil{}
    case Some{Cg.Cg.NatMatch{a, _, _}}:
      a

def tg3n.nm_r(m: Maybe<&2, Cg.Cg.NatMatch>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Efq{}
    case Some{Cg.Cg.NatMatch{_, r, _}}:
      r

def tg3n.nm_c(m: Maybe<&2, Cg.Cg.NatMatch>) -> U32:
  match m:
    case None{}:
      0
    case Some{Cg.Cg.NatMatch{_, _, c}}:
      c

def tg3n.nsm(-G: Type, +nm: Cg.Cg.NatMatch, +e: {None{} == Some{nm} : Maybe<&2, Cg.Cg.NatMatch>}) -> G:
  K.bool.ff(G, Equal.cong(Maybe<&2, Cg.Cg.NatMatch>, Bool, z => tg3n.nm_some(z), None{}, Some{nm}, e))

def tg3n.po_mk0(+t: Bk.Term, +depth: Nat, +acc: List<&2, Bk.Term>, +A: List<&2, Bk.Term>, +R: Bk.Term, +c: U32,
  +hp: {Some{Cg.Cg.NatMatch{List.reverse(&2, Bk.Term, acc), t, U32.from_nat(depth)}} == Some{Cg.Cg.NatMatch{A, R, c}} : Maybe<&2, Cg.Cg.NatMatch>}) -> tg3n.PO<t, depth, acc, A, R, c>:
  +ea = Equal.sym(List<&2, Bk.Term>, List.reverse(&2, Bk.Term, acc), A,
    Equal.cong(Maybe<&2, Cg.Cg.NatMatch>, List<&2, Bk.Term>, z => tg3n.nm_a(z), Some{Cg.Cg.NatMatch{List.reverse(&2, Bk.Term, acc), t, U32.from_nat(depth)}}, Some{Cg.Cg.NatMatch{A, R, c}}, hp))
  +er : {t == R : Bk.Term} =
    Equal.cong(Maybe<&2, Cg.Cg.NatMatch>, Bk.Term, z => tg3n.nm_r(z), Some{Cg.Cg.NatMatch{List.reverse(&2, Bk.Term, acc), t, U32.from_nat(depth)}}, Some{Cg.Cg.NatMatch{A, R, c}}, hp)
  +ec = Equal.sym(U32, U32.from_nat(depth), c,
    Equal.cong(Maybe<&2, Cg.Cg.NatMatch>, U32, z => tg3n.nm_c(z), Some{Cg.Cg.NatMatch{List.reverse(&2, Bk.Term, acc), t, U32.from_nat(depth)}}, Some{Cg.Cg.NatMatch{A, R, c}}, hp))
  tg3n.PO{Nil{}, ea, ec, Unit{}, (%er : tg3n.Sub<_, t>; tg3n.sub_refl(t)),
    +b => +s => +ps => (Unit{}, (%er : {Bool.or(Bool.not(tg3n.P(b, t, 1n+Nat.add(depth, s), ps)), tg3n.P(b, _, 1n+Nat.add(depth, s), ps)) == True{} : Bool};
      TG2.tg2.imp_or_self(tg3n.P(b, t, 1n+Nat.add(depth, s), ps)))),
    +e => +q => +n => +ys => +hl =>
      Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk(z, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, depth, ys)}), t, R, er)}

def tg3n.po_done(depth: Nat, +t: Bk.Term, +acc: List<&2, Bk.Term>, +A: List<&2, Bk.Term>, +R: Bk.Term, +c: U32,
  +hp: {Cg.Cg.peel_nat.done(depth, acc, t) == Some{Cg.Cg.NatMatch{A, R, c}} : Maybe<&2, Cg.Cg.NatMatch>}) -> tg3n.PO<t, depth, acc, A, R, c>:
  match depth:
    case 0n:
      tg3n.nsm(tg3n.PO<t, 0n, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
    case 1n++d:
      tg3n.po_mk0(t, 1n+d, acc, A, R, c, hp)


def tg3n.po_w(n: Nat, +hz: Bk.Term, +body: Bk.Term, +next: Bk.Term, +arm: Bk.Term, +a2: List<&2, Bk.Term>, +R: Bk.Term,
  +depth: Nat, +e: List<&2, Bk.Term>, +q: Bk.Quan, +ys: List<&2, El.Arg>,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +ez: {Cg.Cg.nat_find_mat(body, Mc.Img.name.zero()) == Some{hz} : Maybe<&2, Bk.Term>},
  +es: {Cg.Cg.nat_find_mat(body, Mc.Img.name.succ()) == Some{Bk.Term.Prj{next}} : Maybe<&2, Bk.Term>},
  +eS: {Cg.Cg.strip_units(1n+depth, hz) == Some{arm} : Maybe<&2, Bk.Term>},
  hw: @+m:Nat -> {El.Eval.walk(next, e, Con{El.Arg{q, Hp.V.nat(m)}, tg3n.U(q, 1n+depth, ys)}) == tg3n.NW(a2, m, R, e, q, 1n+depth, ys) : Maybe<Maybe<Bk.Term>>}
) -> {El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, depth, ys)}) == tg3n.NW(Con{arm, a2}, n, R, e, q, depth, ys) : Maybe<Maybe<Bk.Term>>}:
  +UN = Bk.Term.Lab{Pg.Program.name.unit()}
  +Y = tg3n.U(q, depth, ys)
  match n:
    case 0n:
      +ZE = Bk.Term.Lab{Mc.Img.name.zero()}
      Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q1{}, ZE, UN}}, Y}),
        El.Eval.walk(hz, e, Con{El.Arg{q, UN}, Y}), El.Eval.walk(arm, e, ys),
        Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q1{}, ZE, UN}}, Y}),
          El.Eval.walk(body, e, Con{El.Arg{q, ZE}, Con{El.Arg{q, UN}, Y}}), El.Eval.walk(hz, e, Con{El.Arg{q, UN}, Y}),
          tg3n.prj_tup(body, q, Bk.Quan.Q1{}, ZE, UN, e, Y, hl),
          tg3n.find_walk(body, Mc.Img.name.zero(), hz, e, q, Con{El.Arg{q, UN}, Y}, hl, ez)),
        tg3n.strip_walk(1n+depth, hz, arm, e, q, ys, hl, eS))
    case 1n++m:
      +SU = Bk.Term.Lab{Mc.Img.name.succ()}
      +P = Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(m), UN}
      Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q1{}, SU, P}}, Y}),
        El.Eval.walk(next, e, Con{El.Arg{q, Hp.V.nat(m)}, Con{El.Arg{q, UN}, Y}}), tg3n.NW(a2, m, R, e, q, 1n+depth, ys),
        Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q1{}, SU, P}}, Y}),
          El.Eval.walk(Bk.Term.Prj{next}, e, Con{El.Arg{q, P}, Y}), El.Eval.walk(next, e, Con{El.Arg{q, Hp.V.nat(m)}, Con{El.Arg{q, UN}, Y}}),
          Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q1{}, SU, P}}, Y}),
            El.Eval.walk(body, e, Con{El.Arg{q, SU}, Con{El.Arg{q, P}, Y}}), El.Eval.walk(Bk.Term.Prj{next}, e, Con{El.Arg{q, P}, Y}),
            tg3n.prj_tup(body, q, Bk.Quan.Q1{}, SU, P, e, Y, hl),
            tg3n.find_walk(body, Mc.Img.name.succ(), Bk.Term.Prj{next}, e, q, Con{El.Arg{q, P}, Y}, hl, es)),
          tg3n.prj_tup(next, q, Bk.Quan.Q1{}, Hp.V.nat(m), UN, e, Y, hl)),
        hw(m))


def tg3n.po_step2(ms2: Maybe<&2, Bk.Term>, +hz: Bk.Term, +body: Bk.Term, +next: Bk.Term, +p: Nat, +depth: Nat, +acc: List<&2, Bk.Term>,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +c: U32,
  +ez: {Cg.Cg.nat_find_mat(body, Mc.Img.name.zero()) == Some{hz} : Maybe<&2, Bk.Term>},
  +es: {Cg.Cg.nat_find_mat(body, Mc.Img.name.succ()) == Some{Bk.Term.Prj{next}} : Maybe<&2, Bk.Term>},
  +eS: {Cg.Cg.strip_units(1n+depth, hz) == ms2 : Maybe<&2, Bk.Term>},
  +hp: {Maybe.bind(&2, Bk.Term, Cg.Cg.NatMatch, ms2, arm => Cg.Cg.peel_nat(p, next, 1n+depth, Con{arm, acc})) == Some{Cg.Cg.NatMatch{A, R, c}} : Maybe<&2, Cg.Cg.NatMatch>},
  rec: @+nx:Bk.Term -> @+dp:Nat -> @+ac:List<&2, Bk.Term> -> {Cg.Cg.peel_nat(p, nx, dp, ac) == Some{Cg.Cg.NatMatch{A, R, c}} : Maybe<&2, Cg.Cg.NatMatch>} -> tg3n.PO<nx, dp, ac, A, R, c>
) -> tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>:
  match ms2:
    case None{}:
      tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
    case Some{+arm}:
      +T = Bk.Term.Prj{body}
      +sn : tg3n.Sub<next, Bk.Term.Prj{body}> = tg3n.sub_trans(next, Bk.Term.Prj{next}, T, tg3n.sub_prj(next),
        tg3n.sub_trans(Bk.Term.Prj{next}, body, T, tg3n.find_sub(body, Mc.Img.name.succ(), Bk.Term.Prj{next}, es), tg3n.sub_prj(body)))
      +sa : tg3n.Sub<arm, Bk.Term.Prj{body}> = tg3n.sub_trans(arm, hz, T, tg3n.strip_sub(1n+depth, hz, arm, eS),
        tg3n.sub_trans(hz, body, T, tg3n.find_sub(body, Mc.Img.name.zero(), hz, ez), tg3n.sub_prj(body)))
      match rec(next, 1n+depth, Con{arm, acc}, hp):
        case tg3n.PO{+a2, +ha, +hc, hs, +hr, hP, hw}:
          +hc2 : {c == U32.from_nat(1n+Nat.add(List.length(&2, Bk.Term, a2), depth)) : U32} =
            (%N.add_succ_r(List.length(&2, Bk.Term, a2), depth) : {c == U32.from_nat(_) : U32}; hc)
          tg3n.PO{Con{arm, a2}, ha, hc2, (sa, tg3n.allsub_trans(a2, next, T, hs, sn)), tg3n.sub_trans(R, next, T, hr, sn),
            +b => +s => +ps =>
              +X = Nat.add(depth, s)
              +lk : {Bool.or(Bool.not(tg3n.P(b, T, 1n+X, ps)), tg3n.P(b, next, 2n+X, ps)) == True{} : Bool} =
                tg3n.imp_trans(tg3n.P(b, T, 1n+X, ps), tg3n.P(b, Bk.Term.Prj{next}, 1n+X, ps), tg3n.P(b, next, 2n+X, ps),
                  tg3n.imp_trans(tg3n.P(b, T, 1n+X, ps), tg3n.P(b, body, 2n+X, ps), tg3n.P(b, Bk.Term.Prj{next}, 1n+X, ps),
                    tg3n.pp_prj(b, body, X, ps), tg3n.find_p(body, Mc.Img.name.succ(), Bk.Term.Prj{next}, es, b, 1n+X, ps)),
                  tg3n.pp_prj(b, next, X, ps))
              +la : {Bool.or(Bool.not(tg3n.P(b, T, 1n+X, ps)), tg3n.P(b, arm, s, ps)) == True{} : Bool} =
                tg3n.imp_trans(tg3n.P(b, T, 1n+X, ps), tg3n.P(b, hz, 1n+X, ps), tg3n.P(b, arm, s, ps),
                  tg3n.imp_trans(tg3n.P(b, T, 1n+X, ps), tg3n.P(b, body, 2n+X, ps), tg3n.P(b, hz, 1n+X, ps),
                    tg3n.pp_prj(b, body, X, ps), tg3n.find_p(body, Mc.Img.name.zero(), hz, ez, b, 1n+X, ps)),
                  tg3n.strip_p(1n+depth, hz, arm, eS, b, s, ps))
              (hL, +hRr) = hP(b, s, ps)
              +L2 = List.length(&2, Bk.Term, a2)
              +hR2 : {Bool.or(Bool.not(tg3n.P(b, next, 2n+X, ps)), tg3n.P(b, R, 1n+Nat.add(1n+Nat.add(L2, depth), s), ps)) == True{} : Bool} =
                (%N.add_succ_r(L2, depth) : {Bool.or(Bool.not(tg3n.P(b, next, 2n+X, ps)), tg3n.P(b, R, 1n+Nat.add(_, s), ps)) == True{} : Bool}; hRr)
              ((la, tg3n.alli_trans(b, a2, next, T, 2n+X, 1n+X, s, ps, lk, hL)),
               tg3n.imp_trans(tg3n.P(b, T, 1n+X, ps), tg3n.P(b, next, 2n+X, ps), tg3n.P(b, R, 1n+Nat.add(1n+Nat.add(L2, depth), s), ps), lk, hR2)),
            +e => +q => +n => +ys => +hl =>
              tg3n.po_w(n, hz, body, next, arm, a2, R, depth, e, q, ys, hl, ez, es, eS, +m => hw(e, q, m, ys, hl))}


def tg3n.po_step(ok: Bool, mz: Maybe<&2, Bk.Term>, ms: Maybe<&2, Bk.Term>, +body: Bk.Term, +p: Nat, +depth: Nat, +acc: List<&2, Bk.Term>,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +c: U32,
  +ez: {Cg.Cg.nat_find_mat(body, Mc.Img.name.zero()) == mz : Maybe<&2, Bk.Term>},
  +es: {Cg.Cg.nat_find_mat(body, Mc.Img.name.succ()) == ms : Maybe<&2, Bk.Term>},
  +hp: {Cg.Cg.peel_nat.step(ok, body, depth, acc, mz, ms, nx => dp => ac => Cg.Cg.peel_nat(p, nx, dp, ac)) == Some{Cg.Cg.NatMatch{A, R, c}} : Maybe<&2, Cg.Cg.NatMatch>},
  rec: @+nx:Bk.Term -> @+dp:Nat -> @+ac:List<&2, Bk.Term> -> {Cg.Cg.peel_nat(p, nx, dp, ac) == Some{Cg.Cg.NatMatch{A, R, c}} : Maybe<&2, Cg.Cg.NatMatch>} -> tg3n.PO<nx, dp, ac, A, R, c>
) -> tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>:
  match ok:
    case False{}:
      tg3n.po_done(depth, Bk.Term.Prj{body}, acc, A, R, c, hp)
    case True{}:
      match mz:
        case None{}:
          tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
        case Some{+hz}:
          match ms:
            case None{}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Prj{+next}}:
              tg3n.po_step2(Cg.Cg.strip_units(1n+depth, hz), hz, body, next, p, depth, acc, A, R, c, ez, es, {==}, hp, rec)
            case Some{Bk.Term.Var{+w0}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Ref{+w0}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Ann{+w0, +w1}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Let{+w0, +w1, +w2}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Typ{+w0}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Min{+w0, +w1}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.All{+w0, +w1, +w2}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Lam{+w0, +w1}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.App{+w0, +w1, +w2}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Sig{+w0, +w1, +w2}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Tup{+w0, +w1, +w2}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Enu{+w0}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Lab{+w0}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Mat{+w0, +w1, +w2}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Efq{}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Eql{+w0, +w1, +w2}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Rfl{}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)
            case Some{Bk.Term.Rwt{+w0, +w1, +w2}}:
              tg3n.nsm(tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>, Cg.Cg.NatMatch{A, R, c}, hp)


def tg3n.peel(lim: Nat, t: Bk.Term, +depth: Nat, +acc: List<&2, Bk.Term>, +A: List<&2, Bk.Term>, +R: Bk.Term, +c: U32,
  +hp: {Cg.Cg.peel_nat(lim, t, depth, acc) == Some{Cg.Cg.NatMatch{A, R, c}} : Maybe<&2, Cg.Cg.NatMatch>}) -> tg3n.PO<t, depth, acc, A, R, c>:
  match lim:
    case 0n:
      tg3n.po_mk0(t, depth, acc, A, R, c, hp)
    case 1n++p:
      match t:
        case Bk.Term.Prj{+body}:
          tg3n.po_step(Cg.Cg.nat_is_only(body), Cg.Cg.nat_find_mat(body, Mc.Img.name.zero()), Cg.Cg.nat_find_mat(body, Mc.Img.name.succ()),
            body, p, depth, acc, A, R, c, {==}, {==}, hp,
            +nx => +dp => +ac => +h => tg3n.peel(p, nx, dp, ac, A, R, c, h))
        case Bk.Term.Var{+z0}:
          tg3n.po_done(depth, Bk.Term.Var{z0}, acc, A, R, c, hp)
        case Bk.Term.Ref{+z0}:
          tg3n.po_done(depth, Bk.Term.Ref{z0}, acc, A, R, c, hp)
        case Bk.Term.Ann{+z0, +z1}:
          tg3n.po_done(depth, Bk.Term.Ann{z0, z1}, acc, A, R, c, hp)
        case Bk.Term.Let{+z0, +z1, +z2}:
          tg3n.po_done(depth, Bk.Term.Let{z0, z1, z2}, acc, A, R, c, hp)
        case Bk.Term.Typ{+z0}:
          tg3n.po_done(depth, Bk.Term.Typ{z0}, acc, A, R, c, hp)
        case Bk.Term.Min{+z0, +z1}:
          tg3n.po_done(depth, Bk.Term.Min{z0, z1}, acc, A, R, c, hp)
        case Bk.Term.All{+z0, +z1, +z2}:
          tg3n.po_done(depth, Bk.Term.All{z0, z1, z2}, acc, A, R, c, hp)
        case Bk.Term.Lam{+z0, +z1}:
          tg3n.po_done(depth, Bk.Term.Lam{z0, z1}, acc, A, R, c, hp)
        case Bk.Term.App{+z0, +z1, +z2}:
          tg3n.po_done(depth, Bk.Term.App{z0, z1, z2}, acc, A, R, c, hp)
        case Bk.Term.Sig{+z0, +z1, +z2}:
          tg3n.po_done(depth, Bk.Term.Sig{z0, z1, z2}, acc, A, R, c, hp)
        case Bk.Term.Tup{+z0, +z1, +z2}:
          tg3n.po_done(depth, Bk.Term.Tup{z0, z1, z2}, acc, A, R, c, hp)
        case Bk.Term.Enu{+z0}:
          tg3n.po_done(depth, Bk.Term.Enu{z0}, acc, A, R, c, hp)
        case Bk.Term.Lab{+z0}:
          tg3n.po_done(depth, Bk.Term.Lab{z0}, acc, A, R, c, hp)
        case Bk.Term.Mat{+z0, +z1, +z2}:
          tg3n.po_done(depth, Bk.Term.Mat{z0, z1, z2}, acc, A, R, c, hp)
        case Bk.Term.Efq{}:
          tg3n.po_done(depth, Bk.Term.Efq{}, acc, A, R, c, hp)
        case Bk.Term.Eql{+z0, +z1, +z2}:
          tg3n.po_done(depth, Bk.Term.Eql{z0, z1, z2}, acc, A, R, c, hp)
        case Bk.Term.Rfl{}:
          tg3n.po_done(depth, Bk.Term.Rfl{}, acc, A, R, c, hp)
        case Bk.Term.Rwt{+z0, +z1, +z2}:
          tg3n.po_done(depth, Bk.Term.Rwt{z0, z1, z2}, acc, A, R, c, hp)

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
