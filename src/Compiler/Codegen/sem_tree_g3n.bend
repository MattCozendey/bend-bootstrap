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
import ./sem_bit_root.bend as SBR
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

# a is a subterm of t: a path of Prj / Mat-head / Mat-arm steps from t down to a
type tg3n.Sub<+a: Bk.Term, +t: Bk.Term> is Data:
  tg3n.Sub.rfl{e: {a == t : Bk.Term}}
  tg3n.Sub.prj{+h: Bk.Term, s: tg3n.Sub<a, h>, e: {t == Bk.Term.Prj{h} : Bk.Term}}
  tg3n.Sub.mh{+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, s: tg3n.Sub<a, h>, e: {t == Bk.Term.Mat{k, h, m} : Bk.Term}}
  tg3n.Sub.mm{+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, s: tg3n.Sub<a, m>, e: {t == Bk.Term.Mat{k, h, m} : Bk.Term}}

def tg3n.sub_refl(+t: Bk.Term) -> tg3n.Sub<t, t>:
  tg3n.Sub.rfl{{==}}

def tg3n.sub_trans(-a: Bk.Term, -b: Bk.Term, -t: Bk.Term, +h1: tg3n.Sub<a, b>, +h2: tg3n.Sub<b, t>) -> tg3n.Sub<a, t>:
  match h2:
    case tg3n.Sub.rfl{+e}:
      (%e : tg3n.Sub<a, _>; h1)
    case tg3n.Sub.prj{+h, +s, +e}:
      tg3n.Sub.prj{h, tg3n.sub_trans(a, b, h, h1, s), e}
    case tg3n.Sub.mh{+k, +h, +m, +s, +e}:
      tg3n.Sub.mh{k, h, m, tg3n.sub_trans(a, b, h, h1, s), e}
    case tg3n.Sub.mm{+k, +h, +m, +s, +e}:
      tg3n.Sub.mm{k, h, m, tg3n.sub_trans(a, b, m, h1, s), e}

def tg3n.sub_prj(+h: Bk.Term) -> tg3n.Sub<h, Bk.Term.Prj{h}>:
  tg3n.Sub.prj{h, tg3n.Sub.rfl{{==}}, {==}}

def tg3n.sub_mh(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term) -> tg3n.Sub<h, Bk.Term.Mat{k, h, m}>:
  tg3n.Sub.mh{k, h, m, tg3n.Sub.rfl{{==}}, {==}}

def tg3n.sub_mm(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term) -> tg3n.Sub<m, Bk.Term.Mat{k, h, m}>:
  tg3n.Sub.mm{k, h, m, tg3n.Sub.rfl{{==}}, {==}}

# free_in is monotone along a subterm
def tg3n.sub_hf(+a: Bk.Term, -t: Bk.Term, +sb: tg3n.Sub<a, t>, +d: Nat) ->
  {Bool.or(Bool.not(Cg.Cg.free_in(a, d)), Cg.Cg.free_in(t, d)) == True{} : Bool}:
  match sb:
    case tg3n.Sub.rfl{+e}:
      (%e : {Bool.or(Bool.not(Cg.Cg.free_in(a, d)), Cg.Cg.free_in(_, d)) == True{} : Bool}; TG2.tg2.imp_or_self(Cg.Cg.free_in(a, d)))
    case tg3n.Sub.prj{+h, +s, +e}:
      (%Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, e) : {Bool.or(Bool.not(Cg.Cg.free_in(a, d)), Cg.Cg.free_in(_, d)) == True{} : Bool};
        tg3n.imp_trans(Cg.Cg.free_in(a, d), Cg.Cg.free_in(h, d), Cg.Cg.free_in(Bk.Term.Prj{h}, d),
          tg3n.sub_hf(a, h, s, d), TG2.tg2.imp_or_self(Cg.Cg.free_in(h, d))))
    case tg3n.Sub.mh{+k, +h, +m, +s, +e}:
      (%Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, e) : {Bool.or(Bool.not(Cg.Cg.free_in(a, d)), Cg.Cg.free_in(_, d)) == True{} : Bool};
        tg3n.imp_trans(Cg.Cg.free_in(a, d), Cg.Cg.free_in(h, d), Cg.Cg.free_in(Bk.Term.Mat{k, h, m}, d),
          tg3n.sub_hf(a, h, s, d), TG2.tg2.imp_or_l(Cg.Cg.free_in(h, d), Cg.Cg.free_in(m, d))))
    case tg3n.Sub.mm{+k, +h, +m, +s, +e}:
      (%Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, e) : {Bool.or(Bool.not(Cg.Cg.free_in(a, d)), Cg.Cg.free_in(_, d)) == True{} : Bool};
        tg3n.imp_trans(Cg.Cg.free_in(a, d), Cg.Cg.free_in(m, d), Cg.Cg.free_in(Bk.Term.Mat{k, h, m}, d),
          tg3n.sub_hf(a, m, s, d), TG2.tg2.imp_or_r(Cg.Cg.free_in(h, d), Cg.Cg.free_in(m, d))))

# NamesOk is inherited by a subterm
def tg3n.sub_hn(+a: Bk.Term, -t: Bk.Term, +sb: tg3n.Sub<a, t>, +ks: List<&2, List<&2, Word(8n)>>) ->
  {Bool.or(Bool.not(STM.stm.NamesOk(ks, t)), STM.stm.NamesOk(ks, a)) == True{} : Bool}:
  match sb:
    case tg3n.Sub.rfl{+e}:
      (%e : {Bool.or(Bool.not(STM.stm.NamesOk(ks, _)), STM.stm.NamesOk(ks, a)) == True{} : Bool}; TG2.tg2.imp_or_self(STM.stm.NamesOk(ks, a)))
    case tg3n.Sub.prj{+h, +s, +e}:
      (%Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, e) : {Bool.or(Bool.not(STM.stm.NamesOk(ks, _)), STM.stm.NamesOk(ks, a)) == True{} : Bool};
        tg3n.imp_trans(STM.stm.NamesOk(ks, Bk.Term.Prj{h}), STM.stm.NamesOk(ks, h), STM.stm.NamesOk(ks, a),
          TG2.tg2.imp_or_self(STM.stm.NamesOk(ks, h)), tg3n.sub_hn(a, h, s, ks)))
    case tg3n.Sub.mh{+k, +h, +m, +s, +e}:
      (%Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, e) : {Bool.or(Bool.not(STM.stm.NamesOk(ks, _)), STM.stm.NamesOk(ks, a)) == True{} : Bool};
        tg3n.imp_trans(STM.stm.NamesOk(ks, Bk.Term.Mat{k, h, m}), STM.stm.NamesOk(ks, h), STM.stm.NamesOk(ks, a),
          TG2.tg2.imp_and3_2(SE.LabOk(ks, k), STM.stm.NamesOk(ks, h), STM.stm.NamesOk(ks, m)), tg3n.sub_hn(a, h, s, ks)))
    case tg3n.Sub.mm{+k, +h, +m, +s, +e}:
      (%Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, e) : {Bool.or(Bool.not(STM.stm.NamesOk(ks, _)), STM.stm.NamesOk(ks, a)) == True{} : Bool};
        tg3n.imp_trans(STM.stm.NamesOk(ks, Bk.Term.Mat{k, h, m}), STM.stm.NamesOk(ks, m), STM.stm.NamesOk(ks, a),
          TG2.tg2.imp_and3_3(SE.LabOk(ks, k), STM.stm.NamesOk(ks, h), STM.stm.NamesOk(ks, m)), tg3n.sub_hn(a, m, s, ks)))

# a subterm is no larger
def tg3n.sub_hz(+a: Bk.Term, -t: Bk.Term, +sb: tg3n.Sub<a, t>) ->
  {Nat.is_le(Pg.Term.size(a), Pg.Term.size(t)) == True{} : Bool}:
  match sb:
    case tg3n.Sub.rfl{+e}:
      (%e : {Nat.is_le(Pg.Term.size(a), Pg.Term.size(_)) == True{} : Bool}; SE.se.nat_le_refl(Pg.Term.size(a)))
    case tg3n.Sub.prj{+h, +s, +e}:
      (%Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, e) : {Nat.is_le(Pg.Term.size(a), Pg.Term.size(_)) == True{} : Bool};
        SE.se.nat_le_trans(Pg.Term.size(a), Pg.Term.size(h), Pg.Term.size(Bk.Term.Prj{h}), tg3n.sub_hz(a, h, s),
          SE.se.nat_le_succ_r(Pg.Term.size(h), Pg.Term.size(h), SE.se.nat_le_refl(Pg.Term.size(h)))))
    case tg3n.Sub.mh{+k, +h, +m, +s, +e}:
      (%Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, e) : {Nat.is_le(Pg.Term.size(a), Pg.Term.size(_)) == True{} : Bool};
        SE.se.nat_le_trans(Pg.Term.size(a), Pg.Term.size(h), Pg.Term.size(Bk.Term.Mat{k, h, m}), tg3n.sub_hz(a, h, s),
          SE.se.nat_le_succ_r(Pg.Term.size(h), Nat.add(Pg.Term.size(h), Pg.Term.size(m)), SE.se.nat_le_add_r(Pg.Term.size(h), Pg.Term.size(m)))))
    case tg3n.Sub.mm{+k, +h, +m, +s, +e}:
      (%Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, e) : {Nat.is_le(Pg.Term.size(a), Pg.Term.size(_)) == True{} : Bool};
        SE.se.nat_le_trans(Pg.Term.size(a), Pg.Term.size(m), Pg.Term.size(Bk.Term.Mat{k, h, m}), tg3n.sub_hz(a, m, s),
          SE.se.nat_le_succ_r(Pg.Term.size(m), Nat.add(Pg.Term.size(h), Pg.Term.size(m)), SE.se.nat_le_add_l(Pg.Term.size(h), Pg.Term.size(m)))))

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
# 3b. Eval steps of the nat match (the step versions of the walks of section 2)
# =============================================================================

# the term that Eval reaches on the nat match of n (k units pushed so far): arm n, or the rest on n - |arms|
def tg3n.NT(a2: List<&2, Bk.Term>, n: Nat, +R: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +k: Nat, +ys: List<&2, El.Arg>) -> Bk.Term:
  match a2:
    case Nil{}:
      El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, k, ys)}, El.Term.subst(R, e, 0n))
    case Con{a, rest}:
      match n:
        case 0n:
          El.Term.spine(ys, El.Term.subst(a, e, 0n))
        case 1n+p:
          tg3n.NT(rest, p, R, e, q, 1n+k, ys)

def tg3n.vals_nat(+ds: List<&2, Bk.Def>, n: Nat) -> {El.Eval.vals(ds, Hp.V.nat(n), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      (%Equal.sym(Bool, El.Eval.vals(ds, Hp.V.nat(p), False{}), True{}, tg3n.vals_nat(ds, p)) :
        {(Bool.not(El.Quan.live(Bk.Quan.Q1{})) || El.Eval.vals(ds, Bk.Term.Lab{Mc.Img.name.succ()}, False{})) &&
          ((Bool.not(El.Quan.live(Bk.Quan.Q1{})) || _) && El.Eval.vals(ds, Bk.Term.Lab{Pg.Program.name.unit()}, False{})) == True{} : Bool}; {==})

def tg3n.vals_nu(+ds: List<&2, Bk.Def>, +m: Nat) ->
  {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(m), Bk.Term.Lab{Pg.Program.name.unit()}}, False{}) == True{} : Bool}:
  (%Equal.sym(Bool, El.Eval.vals(ds, Hp.V.nat(m), False{}), True{}, tg3n.vals_nat(ds, m)) :
    {(Bool.not(El.Quan.live(Bk.Quan.Q1{})) || _) && El.Eval.vals(ds, Bk.Term.Lab{Pg.Program.name.unit()}, False{}) == True{} : Bool}; {==})

# a live projection on a tuple of values
def tg3n.prj_s(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +B: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +Y: List<&2, El.Arg>,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hv: {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, False{}) == True{} : Bool},
  f: Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}}, Y}, Bk.Term.Prj{B}))) ->
  Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, a}, Con{El.Arg{q, b}, Y}}, B)):
  +X : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, a, b}
  +P : Bk.Term = Bk.Term.Prj{B}
  +U : Bk.Term = Bk.Term.App{q, Bk.Term.App{q, B, a}, b}
  +ens = ST.st.vals_no_step(ds, X, hv)
  +hs : {El.Eval.step(ds, Bk.Term.App{q, P, X}) == Some{U} : Maybe<Bk.Term>} =
    (%Equal.sym(Bool, El.Eval.vals(ds, X, False{}), True{}, hv) :
      {El.Eval.step.app(q, P, X, None{}, True{}, El.Quan.live(q), El.Eval.step(ds, X), _, El.Eval.redex.if(El.Quan.live(q), U)) == Some{U} : Maybe<Bk.Term>};
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, X), None{}, ens) :
        {El.Eval.step.app(q, P, X, None{}, True{}, El.Quan.live(q), _, True{}, El.Eval.redex.if(El.Quan.live(q), U)) == Some{U} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
          {El.Eval.step.app(q, P, X, None{}, True{}, _, None{}, True{}, El.Eval.redex.if(_, U)) == Some{U} : Maybe<Bk.Term>};
          {==})))
  TG2.tg2.steps_snoc(ds, ct, El.Term.spine(Y, Bk.Term.App{q, P, X}), El.Term.spine(Y, U), f,
    TG2.tg2.step_spine(ds, Y, Bk.Term.App{q, P, X}, U, hs))

# a live match on a label
def tg3n.mat_s(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +j: List<&2, Word(8n)>,
  +q: Bk.Quan, +Y: List<&2, El.Arg>, +hl: {El.Quan.live(q) == True{} : Bool},
  f: Pr.Steps(ds, ct, El.Term.spine(Y, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}))) ->
  Pr.Steps(ds, ct, El.Term.spine(Y, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}}))):
  +U : Bk.Term = El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})
  +P : Bk.Term = Bk.Term.Mat{k, h, m}
  +X : Bk.Term = Bk.Term.Lab{j}
  +hs : {El.Eval.step(ds, Bk.Term.App{q, P, X}) == Some{U} : Maybe<Bk.Term>} =
    (%Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
      {El.Eval.step.app(q, P, X, None{}, True{}, _, None{}, True{}, El.Eval.redex.if(_, U)) == Some{U} : Maybe<Bk.Term>}; {==})
  TG2.tg2.steps_snoc(ds, ct, El.Term.spine(Y, Bk.Term.App{q, P, X}), El.Term.spine(Y, U), f,
    TG2.tg2.step_spine(ds, Y, Bk.Term.App{q, P, X}, U, hs))

def tg3n.mat_hit_s(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +j: List<&2, Word(8n)>,
  +q: Bk.Quan, +Y: List<&2, El.Arg>, +hl: {El.Quan.live(q) == True{} : Bool}, +hk: {Sd.Name.is_eq(j, k) == True{} : Bool},
  f: Pr.Steps(ds, ct, El.Term.spine(Y, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}))) ->
  Pr.Steps(ds, ct, El.Term.spine(Y, h)):
  (%hk : Pr.Steps(ds, ct, El.Term.spine(Y, El.Eval.redex.pick(_, h, Bk.Term.App{q, m, Bk.Term.Lab{j}}))); tg3n.mat_s(ds, ct, k, h, m, j, q, Y, hl, f))

def tg3n.mat_miss_s(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +j: List<&2, Word(8n)>,
  +q: Bk.Quan, +Y: List<&2, El.Arg>, +hl: {El.Quan.live(q) == True{} : Bool}, +hk: {Sd.Name.is_eq(j, k) == False{} : Bool},
  f: Pr.Steps(ds, ct, El.Term.spine(Y, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}))) ->
  Pr.Steps(ds, ct, El.Term.spine(Y, Bk.Term.App{q, m, Bk.Term.Lab{j}})):
  (%hk : Pr.Steps(ds, ct, El.Term.spine(Y, El.Eval.redex.pick(_, h, Bk.Term.App{q, m, Bk.Term.Lab{j}}))); tg3n.mat_s(ds, ct, k, h, m, j, q, Y, hl, f))

# the walk down a Mat chain to the first arm of a name, as Eval steps
def tg3n.find_s(t: Bk.Term, +name: List<&2, Word(8n)>, +h: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +ys: List<&2, El.Arg>,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hf: {Cg.Cg.nat_find_mat(t, name) == Some{h} : Maybe<&2, Bk.Term>}, +ds: List<&2, Bk.Def>, +ct: Bk.Term,
  f: Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, Bk.Term.Lab{name}}, ys}, El.Term.subst(t, e, 0n)))) -> Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))):
  match t:
    case Bk.Term.Mat{+k, +h0, +m}:
      K.bool.case(Sd.Name.is_eq(k, name), Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, Bk.Term.Lab{name}}, ys}, El.Term.subst(Bk.Term.Mat{k, h0, m}, e, 0n))) -> Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))),
        +ht => fx =>
          +eh = tg3n.ss(h0, h, (%ht : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{h} : Maybe<&2, Bk.Term>}; hf))
          +hk : {Sd.Name.is_eq(name, k) == True{} : Bool} = Equal.trans(Bool, Sd.Name.is_eq(name, k), Sd.Name.is_eq(k, name), True{}, tg3n.name_sym(name, k), ht)
          r : Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h0, e, 0n))) =
            tg3n.mat_hit_s(ds, ct, k, El.Term.subst(h0, e, 0n), El.Term.subst(m, e, 0n), name, q, ys, hl, hk, fx)
          (%eh : Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(_, e, 0n))); r),
        +hf2 => fx =>
          +hk : {Sd.Name.is_eq(name, k) == False{} : Bool} = Equal.trans(Bool, Sd.Name.is_eq(name, k), Sd.Name.is_eq(k, name), False{}, tg3n.name_sym(name, k), hf2)
          tg3n.find_s(m, name, h, e, q, ys, hl, (%hf2 : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{h} : Maybe<&2, Bk.Term>}; hf), ds, ct,
            tg3n.mat_miss_s(ds, ct, k, El.Term.subst(h0, e, 0n), El.Term.subst(m, e, 0n), name, q, ys, hl, hk, fx)))(f)
    case Bk.Term.Var{+z0}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Ref{+z0}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Ann{+z0, +z1}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Let{+z0, +z1, +z2}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Typ{+z0}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Min{+z0, +z1}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.All{+z0, +z1, +z2}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Lam{+z0, +z1}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.App{+z0, +z1, +z2}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Prj{+z0}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Enu{+z0}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Lab{+z0}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Efq{}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Rfl{}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(h, e, 0n))), h, hf)

# the unit Mats of an arm, as Eval steps
def tg3n.strip_s(n: Nat, h: Bk.Term, +a: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +ys: List<&2, El.Arg>,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hs: {Cg.Cg.strip_units(n, h) == Some{a} : Maybe<&2, Bk.Term>}, +ds: List<&2, Bk.Def>, +ct: Bk.Term,
  f: Pr.Steps(ds, ct, El.Term.spine(tg3n.U(q, n, ys), El.Term.subst(h, e, 0n)))) -> Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))):
  match n:
    case 0n:
      (%tg3n.ss(h, a, hs) : Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(_, e, 0n))); f)
    case 1n++p:
      match h:
        case Bk.Term.Mat{+k, +h1, mm}:
          match mm:
            case Bk.Term.Efq{}:
              K.bool.case(Sd.Name.is_eq(k, Pg.Program.name.unit()), Pr.Steps(ds, ct, El.Term.spine(tg3n.U(q, 1n+p, ys), El.Term.subst(Bk.Term.Mat{k, h1, Bk.Term.Efq{}}, e, 0n))) -> Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))),
                +ht => fx =>
                  +hk : {Sd.Name.is_eq(Pg.Program.name.unit(), k) == True{} : Bool} =
                    Equal.trans(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), k), Sd.Name.is_eq(k, Pg.Program.name.unit()), True{}, tg3n.name_sym(Pg.Program.name.unit(), k), ht)
                  tg3n.strip_s(p, h1, a, e, q, ys, hl, (%ht : {Mc.Img.maybe_if(Bk.Term, _, u => Cg.Cg.strip_units(p, h1), u => None{}) == Some{a} : Maybe<&2, Bk.Term>}; hs), ds, ct,
                    tg3n.mat_hit_s(ds, ct, k, El.Term.subst(h1, e, 0n), Bk.Term.Efq{}, Pg.Program.name.unit(), q, tg3n.U(q, p, ys), hl, hk, fx)),
                +hf => fx =>
                  tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, (%hf : {Mc.Img.maybe_if(Bk.Term, _, u => Cg.Cg.strip_units(p, h1), u => None{}) == Some{a} : Maybe<&2, Bk.Term>}; hs)))(f)
            case Bk.Term.Var{+w0}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Ref{+w0}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Ann{+w0, +w1}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Let{+w0, +w1, +w2}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Typ{+w0}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Min{+w0, +w1}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.All{+w0, +w1, +w2}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Lam{+w0, +w1}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.App{+w0, +w1, +w2}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Sig{+w0, +w1, +w2}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Tup{+w0, +w1, +w2}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Prj{+w0}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Enu{+w0}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Lab{+w0}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Mat{+w0, +w1, +w2}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Eql{+w0, +w1, +w2}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Rfl{}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
            case Bk.Term.Rwt{+w0, +w1, +w2}:
              tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Var{+z0}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Ref{+z0}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Ann{+z0, +z1}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Let{+z0, +z1, +z2}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Typ{+z0}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Min{+z0, +z1}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.All{+z0, +z1, +z2}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Lam{+z0, +z1}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.App{+z0, +z1, +z2}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Sig{+z0, +z1, +z2}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Tup{+z0, +z1, +z2}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Prj{+z0}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Enu{+z0}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Lab{+z0}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Efq{}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Eql{+z0, +z1, +z2}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Rfl{}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)
        case Bk.Term.Rwt{+z0, +z1, +z2}:
          tg3n.ns(Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.subst(a, e, 0n))), a, hs)

# =============================================================================
# 4. peel_nat
# =============================================================================

def tg3n.Push(a2: List<&2, Bk.Term>, acc: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match a2:
    case Nil{}:
      acc
    case Con{a, rest}:
      tg3n.Push(rest, Con{a, acc})

# what peel_nat(lim, t, depth, acc) == Some{NatMatch{A, R, c}} says: the arms a2 found at t,
# their walks, and their subterm facts
type tg3n.PO<+t: Bk.Term, +depth: Nat, +acc: List<&2, Bk.Term>, +A: List<&2, Bk.Term>, +R: Bk.Term, +c: U32> is Type:
  tg3n.PO{a2: List<&2, Bk.Term>,
    ha: {A == List.reverse(&2, Bk.Term, tg3n.Push(a2, acc)) : List<&2, Bk.Term>},
    hc: {c == U32.from_nat(Nat.add(List.length(&2, Bk.Term, a2), depth)) : U32},
    hs: tg3n.AllSub(a2, t),
    hr: tg3n.Sub<R, t>,
    hPT: @+s:Nat -> @+ps:List<&2, El.Arg> ->
      tg3n.AllI(True{}, a2, t, 1n+Nat.add(depth, s), s, ps) &
      {Bool.or(Bool.not(tg3n.P(True{}, t, 1n+Nat.add(depth, s), ps)), tg3n.P(True{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, a2), depth), s), ps)) == True{} : Bool},
    hPF: @+s:Nat -> @+ps:List<&2, El.Arg> ->
      tg3n.AllI(False{}, a2, t, 1n+Nat.add(depth, s), s, ps) &
      {Bool.or(Bool.not(tg3n.P(False{}, t, 1n+Nat.add(depth, s), ps)), tg3n.P(False{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, a2), depth), s), ps)) == True{} : Bool},
    hw: @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} ->
      {El.Eval.walk(t, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, depth, ys)}) == tg3n.NW(a2, n, R, e, q, depth, ys) : Maybe<Maybe<Bk.Term>>},
    hf: @+ds:List<&2, Bk.Def> -> @+ct:Bk.Term -> @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} ->
      Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, depth, ys)}, El.Term.subst(t, e, 0n))) ->
      Pr.Steps(ds, ct, tg3n.NT(a2, n, R, e, q, depth, ys))}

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
    +s => +ps => (Unit{}, (%er : {Bool.or(Bool.not(tg3n.P(True{}, t, 1n+Nat.add(depth, s), ps)), tg3n.P(True{}, _, 1n+Nat.add(depth, s), ps)) == True{} : Bool};
      TG2.tg2.imp_or_self(tg3n.P(True{}, t, 1n+Nat.add(depth, s), ps)))),
    +s => +ps => (Unit{}, (%er : {Bool.or(Bool.not(tg3n.P(False{}, t, 1n+Nat.add(depth, s), ps)), tg3n.P(False{}, _, 1n+Nat.add(depth, s), ps)) == True{} : Bool};
      TG2.tg2.imp_or_self(tg3n.P(False{}, t, 1n+Nat.add(depth, s), ps)))),
    +e => +q => +n => +ys => +hl =>
      Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk(z, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, depth, ys)}), t, R, er),
    +ds => +ct => +e => +q => +n => +ys => +hl => f =>
      (%er : Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, depth, ys)}, El.Term.subst(_, e, 0n))); f)}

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
  match n:
    case 0n:
      +UN : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      +Y = tg3n.U(q, depth, ys)
      +ZE : Bk.Term = Bk.Term.Lab{Mc.Img.name.zero()}
      Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q1{}, ZE, UN}}, Y}),
        El.Eval.walk(hz, e, Con{El.Arg{q, UN}, Y}), El.Eval.walk(arm, e, ys),
        Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q1{}, ZE, UN}}, Y}),
          El.Eval.walk(body, e, Con{El.Arg{q, ZE}, Con{El.Arg{q, UN}, Y}}), El.Eval.walk(hz, e, Con{El.Arg{q, UN}, Y}),
          tg3n.prj_tup(body, q, Bk.Quan.Q1{}, ZE, UN, e, Y, hl),
          tg3n.find_walk(body, Mc.Img.name.zero(), hz, e, q, Con{El.Arg{q, UN}, Y}, hl, ez)),
        tg3n.strip_walk(1n+depth, hz, arm, e, q, ys, hl, eS))
    case 1n++m:
      +UN : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      +Y = tg3n.U(q, depth, ys)
      +SU : Bk.Term = Bk.Term.Lab{Mc.Img.name.succ()}
      +P : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(m), UN}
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



def tg3n.po_f(n: Nat, +hz: Bk.Term, +body: Bk.Term, +next: Bk.Term, +arm: Bk.Term, +a2: List<&2, Bk.Term>, +R: Bk.Term,
  +depth: Nat, +e: List<&2, Bk.Term>, +q: Bk.Quan, +ys: List<&2, El.Arg>,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +ez: {Cg.Cg.nat_find_mat(body, Mc.Img.name.zero()) == Some{hz} : Maybe<&2, Bk.Term>},
  +es: {Cg.Cg.nat_find_mat(body, Mc.Img.name.succ()) == Some{Bk.Term.Prj{next}} : Maybe<&2, Bk.Term>},
  +eS: {Cg.Cg.strip_units(1n+depth, hz) == Some{arm} : Maybe<&2, Bk.Term>},
  +ds: List<&2, Bk.Def>, +ct: Bk.Term,
  hf: @+m:Nat -> Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(m)}, tg3n.U(q, 1n+depth, ys)}, El.Term.subst(next, e, 0n))) ->
    Pr.Steps(ds, ct, tg3n.NT(a2, m, R, e, q, 1n+depth, ys)),
  f: Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, depth, ys)}, El.Term.subst(Bk.Term.Prj{body}, e, 0n)))
) -> Pr.Steps(ds, ct, tg3n.NT(Con{arm, a2}, n, R, e, q, depth, ys)):
  match n:
    case 0n:
      +UN : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      +ZE : Bk.Term = Bk.Term.Lab{Mc.Img.name.zero()}
      +Y : List<&2, El.Arg> = tg3n.U(q, depth, ys)
      +B : Bk.Term = El.Term.subst(body, e, 0n)
      f1 : Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, ZE}, Con{El.Arg{q, UN}, Y}}, B)) =
        tg3n.prj_s(ds, ct, B, q, ZE, UN, Y, hl, {==}, f)
      f2 : Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, UN}, Y}, El.Term.subst(hz, e, 0n))) =
        tg3n.find_s(body, Mc.Img.name.zero(), hz, e, q, Con{El.Arg{q, UN}, Y}, hl, ez, ds, ct, f1)
      tg3n.strip_s(1n+depth, hz, arm, e, q, ys, hl, eS, ds, ct, f2)
    case 1n++m:
      +UN : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      +SU : Bk.Term = Bk.Term.Lab{Mc.Img.name.succ()}
      +P : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(m), UN}
      +Y : List<&2, El.Arg> = tg3n.U(q, depth, ys)
      +B : Bk.Term = El.Term.subst(body, e, 0n)
      f1 : Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, SU}, Con{El.Arg{q, P}, Y}}, B)) =
        tg3n.prj_s(ds, ct, B, q, SU, P, Y, hl, tg3n.vals_nat(ds, 1n+m), f)
      f2 : Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, P}, Y}, El.Term.subst(Bk.Term.Prj{next}, e, 0n))) =
        tg3n.find_s(body, Mc.Img.name.succ(), Bk.Term.Prj{next}, e, q, Con{El.Arg{q, P}, Y}, hl, es, ds, ct, f1)
      f3 : Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(m)}, Con{El.Arg{q, UN}, Y}}, El.Term.subst(next, e, 0n))) =
        tg3n.prj_s(ds, ct, El.Term.subst(next, e, 0n), q, Hp.V.nat(m), UN, Y, hl, tg3n.vals_nu(ds, m), f2)
      hf(m, f3)

def tg3n.both(-X: Type, -Y: Type, -G: Type, p: X & Y, k: X -> Y -> G) -> G:
  (a, b) = p
  k(a, b)



def tg3n.po_hp3(+b: Bool, +hz: Bk.Term, +body: Bk.Term, +next: Bk.Term, +depth: Nat, +R: Bk.Term, +arm: Bk.Term, +a2: List<&2, Bk.Term>,
  +ez: {Cg.Cg.nat_find_mat(body, Mc.Img.name.zero()) == Some{hz} : Maybe<&2, Bk.Term>},
  +es: {Cg.Cg.nat_find_mat(body, Mc.Img.name.succ()) == Some{Bk.Term.Prj{next}} : Maybe<&2, Bk.Term>},
  +eS: {Cg.Cg.strip_units(1n+depth, hz) == Some{arm} : Maybe<&2, Bk.Term>},
  +s: Nat, +ps: List<&2, El.Arg>,
  hp: tg3n.AllI(b, a2, next, 1n+Nat.add(1n+depth, s), s, ps) & {Bool.or(Bool.not(tg3n.P(b, next, 1n+Nat.add(1n+depth, s), ps)), tg3n.P(b, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, a2), 1n+depth), s), ps)) == True{} : Bool}
) -> tg3n.AllI(b, Con{arm, a2}, Bk.Term.Prj{body}, 1n+Nat.add(depth, s), s, ps) & {Bool.or(Bool.not(tg3n.P(b, Bk.Term.Prj{body}, 1n+Nat.add(depth, s), ps)), tg3n.P(b, R, 1n+Nat.add(Nat.add(1n+List.length(&2, Bk.Term, a2), depth), s), ps)) == True{} : Bool}:
  +T : Bk.Term = Bk.Term.Prj{body}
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
  tg3n.both(tg3n.AllI(b, a2, next, 1n+Nat.add(1n+depth, s), s, ps), {Bool.or(Bool.not(tg3n.P(b, next, 1n+Nat.add(1n+depth, s), ps)), tg3n.P(b, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, a2), 1n+depth), s), ps)) == True{} : Bool}, tg3n.AllI(b, Con{arm, a2}, Bk.Term.Prj{body}, 1n+Nat.add(depth, s), s, ps) & {Bool.or(Bool.not(tg3n.P(b, Bk.Term.Prj{body}, 1n+Nat.add(depth, s), ps)), tg3n.P(b, R, 1n+Nat.add(Nat.add(1n+List.length(&2, Bk.Term, a2), depth), s), ps)) == True{} : Bool}, hp, hL => +hRr =>
    +L2 = List.length(&2, Bk.Term, a2)
    +hR2 : {Bool.or(Bool.not(tg3n.P(b, next, 2n+X, ps)), tg3n.P(b, R, 1n+Nat.add(1n+Nat.add(L2, depth), s), ps)) == True{} : Bool} =
      (%N.add_succ_r(L2, depth) : {Bool.or(Bool.not(tg3n.P(b, next, 2n+X, ps)), tg3n.P(b, R, 1n+Nat.add(_, s), ps)) == True{} : Bool}; hRr)
    ((la, tg3n.alli_trans(b, a2, next, T, 2n+X, 1n+X, s, ps, lk, hL)),
     tg3n.imp_trans(tg3n.P(b, T, 1n+X, ps), tg3n.P(b, next, 2n+X, ps), tg3n.P(b, R, 1n+Nat.add(1n+Nat.add(L2, depth), s), ps), lk, hR2)))


def tg3n.po_step3(+hz: Bk.Term, +body: Bk.Term, +next: Bk.Term, +depth: Nat, +acc: List<&2, Bk.Term>,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +c: U32, +arm: Bk.Term,
  +ez: {Cg.Cg.nat_find_mat(body, Mc.Img.name.zero()) == Some{hz} : Maybe<&2, Bk.Term>},
  +es: {Cg.Cg.nat_find_mat(body, Mc.Img.name.succ()) == Some{Bk.Term.Prj{next}} : Maybe<&2, Bk.Term>},
  +eS: {Cg.Cg.strip_units(1n+depth, hz) == Some{arm} : Maybe<&2, Bk.Term>},
  po2: tg3n.PO<next, 1n+depth, Con{arm, acc}, A, R, c>
) -> tg3n.PO<Bk.Term.Prj{body}, depth, acc, A, R, c>:
  match po2:
    case tg3n.PO{+a2, +ha, +hc, hs, +hr, hPT, hPF, hw, hf}:
      +T : Bk.Term = Bk.Term.Prj{body}
      +sn : tg3n.Sub<next, Bk.Term.Prj{body}> = tg3n.sub_trans(next, Bk.Term.Prj{next}, T, tg3n.sub_prj(next),
        tg3n.sub_trans(Bk.Term.Prj{next}, body, T, tg3n.find_sub(body, Mc.Img.name.succ(), Bk.Term.Prj{next}, es), tg3n.sub_prj(body)))
      +sa : tg3n.Sub<arm, Bk.Term.Prj{body}> = tg3n.sub_trans(arm, hz, T, tg3n.strip_sub(1n+depth, hz, arm, eS),
        tg3n.sub_trans(hz, body, T, tg3n.find_sub(body, Mc.Img.name.zero(), hz, ez), tg3n.sub_prj(body)))
      +hc2 : {c == U32.from_nat(1n+Nat.add(List.length(&2, Bk.Term, a2), depth)) : U32} =
        (%N.add_succ_r(List.length(&2, Bk.Term, a2), depth) : {c == U32.from_nat(_) : U32}; hc)
      tg3n.PO{Con{arm, a2}, ha, hc2, (sa, tg3n.allsub_trans(a2, next, T, hs, sn)), tg3n.sub_trans(R, next, T, hr, sn),
        +s => +ps => tg3n.po_hp3(True{}, hz, body, next, depth, R, arm, a2, ez, es, eS, s, ps, hPT(s, ps)),
        +s => +ps => tg3n.po_hp3(False{}, hz, body, next, depth, R, arm, a2, ez, es, eS, s, ps, hPF(s, ps)),
        +e => +q => +n => +ys => +hl =>
          tg3n.po_w(n, hz, body, next, arm, a2, R, depth, e, q, ys, hl, ez, es, eS, +m => hw(e, q, m, ys, hl)),
        +ds => +ct => +e => +q => +n => +ys => +hl => f =>
          tg3n.po_f(n, hz, body, next, arm, a2, R, depth, e, q, ys, hl, ez, es, eS, ds, ct, +m => g => hf(ds, ct, e, q, m, ys, hl, g), f)}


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
      tg3n.po_step3(hz, body, next, depth, acc, A, R, c, arm, ez, es, eS, rec(next, 1n+depth, Con{arm, acc}, hp))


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
def tg3n.b_dup(l: Bool, a: Bool, X: Bool, +h: {Bool.or(Bool.not(l && a), l && X) == True{} : Bool}) -> {Bool.or(Bool.not(l && a), l && (l && X)) == True{} : Bool}:
  match l a X:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      K.bool.ff({Bool.or(Bool.not(True{} && True{}), True{} && (True{} && False{})) == True{} : Bool}, h)
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}
def tg3n.b_orx(a: Bool, b: Bool, X: Bool, +h: {Bool.or(Bool.not(a), b) == True{} : Bool}) -> {Bool.or(Bool.not(a || X), b || X) == True{} : Bool}:
  match a b X:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      K.bool.ff({Bool.or(Bool.not(True{} || False{}), False{} || False{}) == True{} : Bool}, h)
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}
def tg3n.b_lv(lt: Bool, la: Bool, v1: Bool, vs: Bool, +h: {Bool.or(Bool.not(lt), la) == True{} : Bool}) -> {Bool.or(Bool.not(lt && (v1 && vs)), la && vs) == True{} : Bool}:
  match lt la v1 vs:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      K.bool.ff({Bool.or(Bool.not(True{} && (True{} && True{})), False{} && True{}) == True{} : Bool}, h)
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
def tg3n.b_lvef(lp: Bool, lc: Bool, ep: Bool, ec: Bool, +h1: {Bool.or(Bool.not(lp), lc) == True{} : Bool}, +h2: {Bool.or(Bool.not(ep), ec) == True{} : Bool}) -> {Bool.or(Bool.not(lp || ep), lc || ec) == True{} : Bool}:
  match lp lc ep ec:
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
      K.bool.ff({Bool.or(Bool.not(True{} || True{}), False{} || False{}) == True{} : Bool}, h1)
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      K.bool.ff({Bool.or(Bool.not(True{} || False{}), False{} || False{}) == True{} : Bool}, h1)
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
      K.bool.ff({Bool.or(Bool.not(False{} || True{}), False{} || False{}) == True{} : Bool}, h2)
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}
def tg3n.b_ctr(al: Bool, efp: Bool, alc: Bool, efc: Bool, +h1: {al || efp == True{} : Bool}, +h2: {Bool.or(Bool.not(al), alc) == True{} : Bool}, +h3: {Bool.or(Bool.not(efp), efc) == True{} : Bool}) -> {alc || efc == True{} : Bool}:
  match al efp alc efc:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      K.bool.ff({False{} || False{} == True{} : Bool}, h2)
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      K.bool.ff({False{} || False{} == True{} : Bool}, h2)
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      K.bool.ff({False{} || False{} == True{} : Bool}, h3)
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      K.bool.ff({False{} || False{} == True{} : Bool}, h1)

# =============================================================================
# 5. Lists, units, the switch
# =============================================================================

def tg3n.rev_push(a2: List<&2, Bk.Term>, +acc: List<&2, Bk.Term>, +Z: List<&2, Bk.Term>) ->
  {List.reverse.go(&2, Bk.Term, tg3n.Push(a2, acc), Z) == List.reverse.go(&2, Bk.Term, acc, List.append(&2, Bk.Term, a2, Z)) : List<&2, Bk.Term>}:
  match a2:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      tg3n.rev_push(rest, Con{a, acc}, Z)

def tg3n.app_nil(a2: List<&2, Bk.Term>) -> {List.append(&2, Bk.Term, a2, Nil{}) == a2 : List<&2, Bk.Term>}:
  match a2:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, z => Con{a, z}, List.append(&2, Bk.Term, rest, Nil{}), rest, tg3n.app_nil(rest))

def tg3n.rev_nil(+a2: List<&2, Bk.Term>) -> {List.reverse(&2, Bk.Term, tg3n.Push(a2, Nil{})) == a2 : List<&2, Bk.Term>}:
  Equal.trans(List<&2, Bk.Term>, List.reverse(&2, Bk.Term, tg3n.Push(a2, Nil{})), List.append(&2, Bk.Term, a2, Nil{}), a2,
    tg3n.rev_push(a2, Nil{}, Nil{}), tg3n.app_nil(a2))

def tg3n.iz(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def tg3n.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def tg3n.n0(-G: Type, +a: Nat, +e: {0n == 1n+a : Nat}) -> G:
  K.bool.tf(G, Equal.cong(Nat, Bool, z => tg3n.iz(z), 0n, 1n+a, e))

def tg3n.pick_end(Ss: List<&2, Cr.Cir.Stmt>, +sr: Cr.Cir.Stmt) ->
  {ST.st.switch_pick(Ss, List.length(&2, Cr.Cir.Stmt, Ss), sr) == sr : Cr.Cir.Stmt}:
  match Ss:
    case Nil{}:
      {==}
    case Con{+s0, rest}:
      tg3n.pick_end(rest, sr)

def tg3n.target_miss(n: Nat, +v: U32, +acc: Nat, N: Nat, +hv: {U32.to_nat(v) == N : Nat}, +hle: {Nat.is_le(n, N) == True{} : Bool}) ->
  {Cr.Cir.br_table.target(n, v, acc) == Nat.add(n, acc) : Nat}:
  match n N:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.bool.ff({Cr.Cir.br_table.target(1n+p, v, acc) == Nat.add(1n+p, acc) : Nat}, hle)
    case 1n++p 1n++N2:
      +hz = ST.st.u32_to_nat_succ_nz(v, N2, hv)
      +ih = tg3n.target_miss(p, U32.sub(v, 1), 1n+acc, N2, ST.st.u32_sub1_to_nat(v, N2, hv), hle)
      (%Equal.sym(Bool, U32.is_zero(v), False{}, hz) :
        {Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)) == Nat.add(1n+p, acc) : Nat};
        Equal.trans(Nat, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), Nat.add(p, 1n+acc), 1n+Nat.add(p, acc), ih, N.add_succ_r(p, acc)))

def tg3n.nw_miss(a2: List<&2, Bk.Term>, n: Nat, +R: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +k: Nat, +ys: List<&2, El.Arg>,
  +hle: {Nat.is_le(List.length(&2, Bk.Term, a2), n) == True{} : Bool}) ->
  {tg3n.NW(a2, n, R, e, q, k, ys) ==
    El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(Nat.sub(n, List.length(&2, Bk.Term, a2)))}, tg3n.U(q, Nat.add(List.length(&2, Bk.Term, a2), k), ys)}) : Maybe<Maybe<Bk.Term>>}:
  match a2 n:
    case Nil{} _:
      Equal.cong(Nat, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(z)}, tg3n.U(q, k, ys)}), n, Nat.sub(n, 0n),
        Equal.sym(Nat, Nat.sub(n, 0n), n, SE.se.nat_sub_zero(n)))
    case Con{+a, +rest} 0n:
      K.bool.ff({tg3n.NW(Con{a, rest}, 0n, R, e, q, k, ys) ==
        El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(Nat.sub(0n, 1n+List.length(&2, Bk.Term, rest)))}, tg3n.U(q, Nat.add(1n+List.length(&2, Bk.Term, rest), k), ys)}) : Maybe<Maybe<Bk.Term>>}, hle)
    case Con{+a, rest} 1n++p:
      +lr = List.length(&2, Bk.Term, rest)
      (%N.add_succ_r(lr, k) : {tg3n.NW(rest, p, R, e, q, 1n+k, ys) ==
        El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(Nat.sub(p, lr))}, tg3n.U(q, _, ys)}) : Maybe<Maybe<Bk.Term>>};
        tg3n.nw_miss(rest, p, R, e, q, 1n+k, ys, hle))

def tg3n.walk_dead(n: Nat, +h: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +ys: List<&2, El.Arg>, +hq: {El.Quan.live(q) == False{} : Bool}) ->
  {El.Eval.walk(Bk.Term.Prj{h}, e, Con{El.Arg{q, Hp.V.nat(n)}, ys}) == None{} : Maybe<Maybe<Bk.Term>>}:
  match n:
    case 0n:
      +UN : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      (%Equal.sym(Bool, El.Quan.live(q), False{}, hq) :
        {El.Eval.walk.if(_, El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(Bk.Quan.Q1{}, q), Bk.Term.Lab{Mc.Img.name.zero()}}, Con{El.Arg{q, UN}, ys}})) == None{} : Maybe<Maybe<Bk.Term>>}; {==})
    case 1n++m:
      +UN : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      (%Equal.sym(Bool, El.Quan.live(q), False{}, hq) :
        {El.Eval.walk.if(_, El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(Bk.Quan.Q1{}, q), Bk.Term.Lab{Mc.Img.name.succ()}},
          Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(m), UN}}, ys}})) == None{} : Maybe<Maybe<Bk.Term>>}; {==})

type tg3n.HP<+A: List<&2, Bk.Term>, +R: Bk.Term, +t: Bk.Term> is Type:
  tg3n.HP{fT: @+s:Nat -> @+ps:List<&2, El.Arg> -> tg3n.AllI(True{}, A, t, 1n+Nat.add(0n, s), s, ps) &
    {Bool.or(Bool.not(tg3n.P(True{}, t, 1n+Nat.add(0n, s), ps)), tg3n.P(True{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), s), ps)) == True{} : Bool},
    fF: @+s:Nat -> @+ps:List<&2, El.Arg> -> tg3n.AllI(False{}, A, t, 1n+Nat.add(0n, s), s, ps) &
    {Bool.or(Bool.not(tg3n.P(False{}, t, 1n+Nat.add(0n, s), ps)), tg3n.P(False{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), s), ps)) == True{} : Bool}}

def tg3n.hp_at(+A: List<&2, Bk.Term>, +R: Bk.Term, +t: Bk.Term, w: tg3n.HP<A, R, t>, +s: Nat, +ps: List<&2, El.Arg>) ->
  (tg3n.AllI(True{}, A, t, 1n+Nat.add(0n, s), s, ps) &
    {Bool.or(Bool.not(tg3n.P(True{}, t, 1n+Nat.add(0n, s), ps)), tg3n.P(True{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), s), ps)) == True{} : Bool}) & (tg3n.AllI(False{}, A, t, 1n+Nat.add(0n, s), s, ps) &
    {Bool.or(Bool.not(tg3n.P(False{}, t, 1n+Nat.add(0n, s), ps)), tg3n.P(False{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), s), ps)) == True{} : Bool}):
  match w:
    case tg3n.HP{fT, fF}:
      (fT(s, ps), fF(s, ps))

def tg3n.nt_miss(a2: List<&2, Bk.Term>, n: Nat, +R: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +k: Nat, +ys: List<&2, El.Arg>,
  +hle: {Nat.is_le(List.length(&2, Bk.Term, a2), n) == True{} : Bool}) ->
  {tg3n.NT(a2, n, R, e, q, k, ys) ==
    El.Term.spine(Con{El.Arg{q, Hp.V.nat(Nat.sub(n, List.length(&2, Bk.Term, a2)))}, tg3n.U(q, Nat.add(List.length(&2, Bk.Term, a2), k), ys)}, El.Term.subst(R, e, 0n)) : Bk.Term}:
  match a2 n:
    case Nil{} _:
      Equal.cong(Nat, Bk.Term, z => El.Term.spine(Con{El.Arg{q, Hp.V.nat(z)}, tg3n.U(q, k, ys)}, El.Term.subst(R, e, 0n)), n, Nat.sub(n, 0n),
        Equal.sym(Nat, Nat.sub(n, 0n), n, SE.se.nat_sub_zero(n)))
    case Con{+a, +rest} 0n:
      K.bool.ff({tg3n.NT(Con{a, rest}, 0n, R, e, q, k, ys) ==
        El.Term.spine(Con{El.Arg{q, Hp.V.nat(Nat.sub(0n, 1n+List.length(&2, Bk.Term, rest)))}, tg3n.U(q, Nat.add(1n+List.length(&2, Bk.Term, rest), k), ys)}, El.Term.subst(R, e, 0n)) : Bk.Term}, hle)
    case Con{+a, rest} 1n++p:
      +lr = List.length(&2, Bk.Term, rest)
      (%N.add_succ_r(lr, k) : {tg3n.NT(rest, p, R, e, q, 1n+k, ys) ==
        El.Term.spine(Con{El.Arg{q, Hp.V.nat(Nat.sub(p, lr))}, tg3n.U(q, _, ys)}, El.Term.subst(R, e, 0n)) : Bk.Term};
        tg3n.nt_miss(rest, p, R, e, q, 1n+k, ys, hle))

def tg3n.rest_t(+R: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +Y: List<&2, El.Arg>, +Z: List<&2, El.Arg>, +n1: Nat, +n2: Nat, +k1: Nat, +k2: Nat,
  +e1: {n2 == n1 : Nat}, +e2: {Z == tg3n.U(q, k2, Y) : List<&2, El.Arg>}, +e3: {k2 == k1 : Nat}) ->
  {El.Term.spine(Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}, El.Term.subst(R, e, 0n)) == El.Term.spine(Con{El.Arg{q, Hp.V.nat(n2)}, Z}, El.Term.subst(R, e, 0n)) : Bk.Term}:
  +S = El.Term.subst(R, e, 0n)
  +W1 = El.Term.spine(Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}, S)
  +t0 : {W1 == W1 : Bk.Term} = {==}
  +t1 : {W1 == El.Term.spine(Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k2, Y)}, S) : Bk.Term} =
    (%Equal.sym(Nat, k2, k1, e3) : {W1 == El.Term.spine(Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, _, Y)}, S) : Bk.Term}; t0)
  +t2 : {W1 == El.Term.spine(Con{El.Arg{q, Hp.V.nat(n1)}, Z}, S) : Bk.Term} =
    (%Equal.sym(List<&2, El.Arg>, Z, tg3n.U(q, k2, Y), e2) : {W1 == El.Term.spine(Con{El.Arg{q, Hp.V.nat(n1)}, _}, S) : Bk.Term}; t1)
  (%Equal.sym(Nat, n2, n1, e1) : {W1 == El.Term.spine(Con{El.Arg{q, Hp.V.nat(_)}, Z}, S) : Bk.Term}; t2)

# OPEN (Eval): a Prj redex on a dead App does not step, so a call that runs to it is stuck
def tg3n.vals_app_prj(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +h0: Bk.Term,
  +eh: {El.Term.head(f) == Bk.Term.Prj{h0} : Bk.Term}) ->
  {El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == False{} : Bool}:
  +ok = El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))
  (%Equal.sym(Bk.Term, El.Term.head(f), Bk.Term.Prj{h0}, eh) :
    {ok && El.Eval.waits(El.Eval.callWalk.head(ds, _, El.Term.args(Bk.Term.App{q, f, x}, Nil{}))) == False{} : Bool};
    TG2.tg2.and_ff(ok))

def tg3n.stk_spine_prj(+ds: List<&2, Bk.Def>, xs: List<&2, El.Arg>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +h0: Bk.Term,
  +eh: {El.Term.head(f) == Bk.Term.Prj{h0} : Bk.Term},
  +hs: {El.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, El.Term.spine(xs, Bk.Term.App{q, f, x})) == None{} : Maybe<Bk.Term>} &
  {El.Eval.vals(ds, El.Term.spine(xs, Bk.Term.App{q, f, x}), False{}) == False{} : Bool}:
  match xs:
    case Nil{}:
      (hs, tg3n.vals_app_prj(ds, q, f, x, h0, eh))
    case Con{El.Arg{+q2, +x2}, +rest}:
      +u : Bk.Term = Bk.Term.App{q, f, x}
      +hv = tg3n.vals_app_prj(ds, q, f, x, h0, eh)
      +hs2 : {El.Eval.step(ds, Bk.Term.App{q2, u, x2}) == None{} : Maybe<Bk.Term>} =
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), None{}, hs) :
          {El.Eval.step.app(q2, u, x2, _, El.Eval.vals(ds, u, False{}), El.Quan.live(q2), El.Eval.step(ds, x2), El.Eval.vals(ds, x2, False{}),
            El.Eval.redex(ds, q2, u, x2)) == None{} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, El.Eval.vals(ds, u, False{}), False{}, hv) :
            {El.Eval.step.app(q2, u, x2, None{}, _, El.Quan.live(q2), El.Eval.step(ds, x2), El.Eval.vals(ds, x2, False{}),
              El.Eval.redex(ds, q2, u, x2)) == None{} : Maybe<Bk.Term>}; {==}))
      tg3n.stk_spine_prj(ds, rest, q2, u, x2, h0, eh, hs2)

def tg3n.fwd_dead(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +h: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, n: Nat, +ys: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == False{} : Bool},
  f: Pr.Steps(ds, ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, ys}, El.Term.subst(Bk.Term.Prj{h}, e, 0n)))) ->
  SS.Eval.stuck(ds, ct):
  match q n:
    case Bk.Quan.Q0{} 0n:
      +h0 : Bk.Term = El.Term.subst(h, e, 0n)
      +F : Bk.Term = Bk.Term.Prj{h0}
      TG2.tg2.stuck_fin(ds, ct, El.Term.spine(ys, Bk.Term.App{Bk.Quan.Q0{}, F, Hp.V.nat(0n)}), f,
        tg3n.stk_spine_prj(ds, ys, Bk.Quan.Q0{}, F, Hp.V.nat(0n), h0, {==}, {==}))
    case Bk.Quan.Q0{} 1n++p:
      +h0 : Bk.Term = El.Term.subst(h, e, 0n)
      +F : Bk.Term = Bk.Term.Prj{h0}
      TG2.tg2.stuck_fin(ds, ct, El.Term.spine(ys, Bk.Term.App{Bk.Quan.Q0{}, F, Hp.V.nat(1n+p)}), f,
        tg3n.stk_spine_prj(ds, ys, Bk.Quan.Q0{}, F, Hp.V.nat(1n+p), h0, {==}, {==}))
    case Bk.Quan.Q1{} _:
      K.bool.tf2(SS.Eval.stuck(ds, ct), True{}, {==}, hq)
    case Bk.Quan.Q2{} _:
      K.bool.tf2(SS.Eval.stuck(ds, ct), True{}, {==}, hq)

def tg3n.rest_w(+R: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +Y: List<&2, El.Arg>, +Z: List<&2, El.Arg>, +n1: Nat, +n2: Nat, +k1: Nat, +k2: Nat,
  +e1: {n2 == n1 : Nat}, +e2: {Z == tg3n.U(q, k2, Y) : List<&2, El.Arg>}, +e3: {k2 == k1 : Nat}) ->
  {El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}) == El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n2)}, Z}) : Maybe<Maybe<Bk.Term>>}:
  +t0 : {El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}) == El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}) : Maybe<Maybe<Bk.Term>>} = {==}
  +t1 : {El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}) == El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k2, Y)}) : Maybe<Maybe<Bk.Term>>} =
    (%Equal.sym(Nat, k2, k1, e3) : {El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}) == El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, _, Y)}) : Maybe<Maybe<Bk.Term>>}; t0)
  +t2 : {El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}) == El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, Z}) : Maybe<Maybe<Bk.Term>>} =
    (%Equal.sym(List<&2, El.Arg>, Z, tg3n.U(q, k2, Y), e2) : {El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}) == El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, _}) : Maybe<Maybe<Bk.Term>>}; t1)
  (%Equal.sym(Nat, n2, n1, e1) : {El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(n1)}, tg3n.U(q, k1, Y)}) == El.Eval.walk(R, e, Con{El.Arg{q, Hp.V.nat(_)}, Z}) : Maybe<Maybe<Bk.Term>>}; t2)

# k unit scrutinees of quantity q in front of ss
def tg3n.USc(+q: Bk.Quan, k: Nat, ss: List<&2, STM.STM.Sc>) -> List<&2, STM.STM.Sc>:
  match k:
    case 0n:
      ss
    case 1n+p:
      Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, tg3n.USc(q, p, ss)}

def tg3n.usc_scs(+q: Bk.Quan, k: Nat, +ss: List<&2, STM.STM.Sc>) ->
  {STM.stm.scs(tg3n.USc(q, k, ss)) == Cg.Cg.push_units(k, STM.stm.scs(ss)) : List<&2, Cg.Cg.Scrut>}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.unit{}, z},
        STM.stm.scs(tg3n.USc(q, p, ss)), Cg.Cg.push_units(p, STM.stm.scs(ss)), tg3n.usc_scs(q, p, ss))

def tg3n.usc_args(+q: Bk.Quan, k: Nat, +ss: List<&2, STM.STM.Sc>, +D: List<&2, El.Arg>) ->
  {List.append(&2, El.Arg, STM.stm.args(tg3n.USc(q, k, ss)), D) == tg3n.U(q, k, List.append(&2, El.Arg, STM.stm.args(ss), D)) : List<&2, El.Arg>}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{q, Bk.Term.Lab{Pg.Program.name.unit()}}, z},
        List.append(&2, El.Arg, STM.stm.args(tg3n.USc(q, p, ss)), D), tg3n.U(q, p, List.append(&2, El.Arg, STM.stm.args(ss), D)),
        tg3n.usc_args(q, p, ss, D))

def tg3n.usc_len(+q: Bk.Quan, k: Nat, +ss: List<&2, STM.STM.Sc>) ->
  {List.length(&2, STM.STM.Sc, tg3n.USc(q, k, ss)) == Nat.add(k, List.length(&2, STM.STM.Sc, ss)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, STM.STM.Sc, tg3n.USc(q, p, ss)), Nat.add(p, List.length(&2, STM.STM.Sc, ss)),
        tg3n.usc_len(q, p, ss))

def tg3n.usc_ok(+x: Hp.Cx, +meta: Mc.Img.Trie, +k0: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +q: Bk.Quan, k: Nat, +ss: List<&2, STM.STM.Sc>, +hl: {El.Quan.live(q) == True{} : Bool}, +h: {STM.stm.ScsOk(x, meta, k0, nr, st, L, ss) == True{} : Bool}) ->
  {STM.stm.ScsOk(x, meta, k0, nr, st, L, tg3n.USc(q, k, ss)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      +UN : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      K.bool.and_i(C.Term.is_eq(UN, UN) && El.Quan.live(q), STM.stm.ScsOk(x, meta, k0, nr, st, L, tg3n.USc(q, p, ss)),
        K.bool.and_i(C.Term.is_eq(UN, UN), El.Quan.live(q), C.term.is_eq_refl(UN), hl),
        tg3n.usc_ok(x, meta, k0, nr, st, L, q, p, ss, hl, h))

def tg3n.usc_rt(+q: Bk.Quan, k: Nat, +ss: List<&2, STM.STM.Sc>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>) ->
  {STM.stm.ScRt(tg3n.USc(q, k, ss), st, rs) == STM.stm.ScRt(ss, st, rs) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      tg3n.usc_rt(q, p, ss, st, rs)

def tg3n.usc_vals(+ds: List<&2, Bk.Def>, +q: Bk.Quan, k: Nat, +ss: List<&2, STM.STM.Sc>) ->
  {STM.stm.ScVals(ds, tg3n.USc(q, k, ss)) == STM.stm.ScVals(ds, ss) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      tg3n.usc_vals(ds, q, p, ss)

def tg3n.usc_live(+q: Bk.Quan, k: Nat, +ss: List<&2, STM.STM.Sc>) ->
  {Bool.or(Bool.not(El.Quan.live(q) && STM.stm.AllLive(ss)), El.Quan.live(q) && STM.stm.AllLive(tg3n.USc(q, k, ss))) == True{} : Bool}:
  match k:
    case 0n:
      TG2.tg2.imp_or_self(El.Quan.live(q) && STM.stm.AllLive(ss))
    case 1n++p:
      tg3n.b_dup(El.Quan.live(q), STM.stm.AllLive(ss), STM.stm.AllLive(tg3n.USc(q, p, ss)), tg3n.usc_live(q, p, ss))


# =============================================================================
# 6. Facts of a node state
# =============================================================================

def tg3n.held_nat(+x: Hp.Cx, +meta: Mc.Img.Trie, st: Cr.Cir.State, +c: U32, +v: Bk.Term, +mp: VM.MetaPrimOk(x, meta),
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c) == Mc.T.nat() : U32}) -> {v == Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), c))) : Bk.Term}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +Sm = VM.StripCells(cells)
      +g = U32.to_nat(next)
      +h1 = K.bool.and_l(Hp.V.is(SS.V.tm(g, x, meta, cells, c, 0n), v), Hp.V.rc(g, cells, c, 0n), hh)
      +is0 = VM.vm.v_tm.to_strip_is(g, x, meta, cells, c, 0n, v, mp, h1)
      +e0 = SP.sp.v_is_some(Hp.V.tm(g, x, Sm, c, 0n), v, is0)
      +etg0 : {Hp.Tg(Sm, c) == Mc.T.nat() : U32} = Equal.trans(U32, Hp.Tg(Sm, c), Hp.Tg(cells, c), Mc.T.nat(), VM.vm.strip_tg(cells, c), etg)
      +en = Hp.view.nat(g, x, Sm, c, 0n, v, e0, etg0)
      (%VM.vm.strip_fd2(cells, c) : {v == Hp.V.nat(U32.to_nat(_)) : Bk.Term}; en)

def tg3n.lv_sub(es: List<&2, SS.EnvItem>, +a: Bk.Term, +t: Bk.Term, +d: Nat, +sb: tg3n.Sub<a, t>) ->
  {Bool.or(Bool.not(SS.LiveVarsOk(es, t, d)), SS.LiveVarsOk(es, a, d)) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, +rest}:
      tg3n.imp_lv(live, Cg.Cg.free_in(a, d), Cg.Cg.free_in(t, d), SS.LiveVarsOk(rest, t, 1n+d), SS.LiveVarsOk(rest, a, 1n+d),
        tg3n.sub_hf(a, t, sb, d), tg3n.lv_sub(rest, a, t, 1n+d, sb))

def tg3n.pre_swap(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mr2: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +ss2: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term, +t2: Bk.Term,
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool},
  +hmr2: {Nat.is_le(mr2, nregs) == True{} : Bool},
  +hss2: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss2) == True{} : Bool},
  +hlv2: {(SS.LiveVarsOk(es, t2, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss2)) || SG.tg5.Ef(t2, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  +hnm2: {STM.stm.NamesOk(Hp.Cx.ks(x), t2) == True{} : Bool},
  +hsg2: {SG.tg5.Sg(t2, List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hsr2: {STM.stm.ScRt(ss2, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}) ->
  {STM.stm.Pre(x, meta, nregs, ctx, nr, mr2, next_p, loop_in, st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, t2) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +e = SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs)
  +q2 = Nat.is_le(mr, nregs)
  +r2 = Nat.is_le(mr2, nregs)
  +q3 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st))
  +q4 = U32.is_le(307, Hp.Cx.im(x))
  +q5 = SX.sx.Room(os, ar, rs_caller, nregs, nr)
  +q6 = SS.MemOk(x, st, st, L, bd)
  +q7 = SX.sx.VmF(x, meta, st)
  +p1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +o1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr2, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss)
  +o2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2)
  +p3 = Nat.is_le(next_p, ar)
  +p4 = (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))
  +o4 = (SS.LiveVarsOk(es, t2, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss2)) || SG.tg5.Ef(t2, List.length(&2, STM.STM.Sc, ss2))
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +o5 = STM.stm.NamesOk(Hp.Cx.ks(x), t2)
  +p6 = SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +o6 = SG.tg5.Sg(t2, List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +p7 = STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  +o7 = STM.stm.ScRt(ss2, st, SX.sx.Roots(st, os, p_args, rs_caller))
  +g6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, hp)
  +g5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, g6)
  +g4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, g5)
  +g3 = K.bool.and_l(p1 && p2 && p3, p4, g4)
  +g2 = K.bool.and_l(p1 && p2, p3, g3)
  +hnp = K.bool.and_r(p1 && p2, p3, g3)
  +h1 = K.bool.and_l(p1, p2, g2)
  +f6 = K.bool.and_l(e && q2 && q3 && q4 && q5 && q6, q7, h1)
  +f5 = K.bool.and_l(e && q2 && q3 && q4 && q5, q6, f6)
  +f4 = K.bool.and_l(e && q2 && q3 && q4, q5, f5)
  +f3 = K.bool.and_l(e && q2 && q3, q4, f4)
  +f2 = K.bool.and_l(e && q2, q3, f3)
  +f1 = K.bool.and_l(e, q2, f2)
  +k1 : {o1 == True{} : Bool} =
    K.bool.and_i(e && r2 && q3 && q4 && q5 && q6, q7,
      K.bool.and_i(e && r2 && q3 && q4 && q5, q6,
        K.bool.and_i(e && r2 && q3 && q4, q5,
          K.bool.and_i(e && r2 && q3, q4,
            K.bool.and_i(e && r2, q3, K.bool.and_i(e, r2, f1, hmr2), K.bool.and_r(e && q2, q3, f3)),
            K.bool.and_r(e && q2 && q3, q4, f4)),
          K.bool.and_r(e && q2 && q3 && q4, q5, f5)),
        K.bool.and_r(e && q2 && q3 && q4 && q5, q6, f6)),
      K.bool.and_r(e && q2 && q3 && q4 && q5 && q6, q7, h1))
  K.bool.and_i(o1 && o2 && p3 && o4 && o5 && o6, o7,
    K.bool.and_i(o1 && o2 && p3 && o4 && o5, o6,
      K.bool.and_i(o1 && o2 && p3 && o4, o5,
        K.bool.and_i(o1 && o2 && p3, o4,
          K.bool.and_i(o1 && o2, p3, K.bool.and_i(o1, o2, k1, hss2), hnp), hlv2), hnm2), hsg2), hsr2)

# a child's head and walk premises from the node's
def tg3n.ctr(+ds: List<&2, Bk.Def>, -W0: Maybe<Maybe<Bk.Term>>, -wp: Maybe<Maybe<Bk.Term>>, -wc: Maybe<Maybe<Bk.Term>>, -FP: Type, -FC: Type, -STK: Type, lq: Bool,
  +al: Bool, +alc: Bool, +efp: Bool, +efc: Bool, +lvp: Bool, +lvc: Bool,
  +hhd: {(lq && al) || efp == True{} : Bool},
  hw2: Or(Or(STM.stm.Rch(ds, W0, wp), FP) & {lvp == True{} : Bool}, STK & {efp == True{} : Bool}),
  +hal: {Bool.or(Bool.not(lq && al), alc) == True{} : Bool}, +hef: {Bool.or(Bool.not(efp), efc) == True{} : Bool}, +hlv: {Bool.or(Bool.not(lvp), lvc) == True{} : Bool},
  hwl: @+h:{lq == True{} : Bool} -> {wp == wc : Maybe<Maybe<Bk.Term>>},
  hwd: @+h:{lq == False{} : Bool} -> {wp == None{} : Maybe<Maybe<Bk.Term>>},
  hnone: STM.stm.Rch(ds, W0, None{}) -> STK,
  hfl: @+h:{lq == True{} : Bool} -> FP -> FC,
  hfd: @+h:{lq == False{} : Bool} -> FP -> STK, -G: Type,
  k: {alc || efc == True{} : Bool} -> Or(Or(STM.stm.Rch(ds, W0, wc), FC) & {lvc == True{} : Bool}, STK & {efc == True{} : Bool}) -> G) -> G:
  match lq:
    case True{}:
      match hw2:
        case Inl{pp}:
          (o, hl) = pp
          match o:
            case Inl{rr}:
              +e = hwl({==})
              +hh2 = tg3n.b_ctr(al, efp, alc, efc, hhd, hal, hef)
              +hl2 = tg3n.mp(lvp, lvc, hlv, hl)
              k(hh2, Inl{(Inl{(%e : STM.stm.Rch(ds, W0, _); rr)}, hl2)})
            case Inr{fp}:
              +hh2 = tg3n.b_ctr(al, efp, alc, efc, hhd, hal, hef)
              +hl2 = tg3n.mp(lvp, lvc, hlv, hl)
              k(hh2, Inl{(Inr{hfl({==}, fp)}, hl2)})
        case Inr{pp}:
          (stk, he) = pp
          +hh2 = tg3n.b_ctr(al, efp, alc, efc, hhd, hal, hef)
          k(hh2, Inr{(stk, tg3n.mp(efp, efc, hef, he))})
    case False{}:
      match hw2:
        case Inl{pp}:
          (o, _) = pp
          match o:
            case Inl{rr}:
              +e = hwd({==})
              +hefc = tg3n.mp(efp, efc, hef, hhd)
              k(K.bool.or_r(alc, efc, hefc), Inr{(hnone((%e : STM.stm.Rch(ds, W0, _); rr)), hefc)})
            case Inr{fp}:
              +hefc = tg3n.mp(efp, efc, hef, hhd)
              k(K.bool.or_r(alc, efc, hefc), Inr{(hfd({==}, fp), hefc)})
        case Inr{pp}:
          (stk, _) = pp
          +hefc = tg3n.mp(efp, efc, hef, hhd)
          k(K.bool.or_r(alc, efc, hefc), Inr{(stk, hefc)})


# =============================================================================
# 7. The arms and the rest
# =============================================================================

# the node's facts, unpacked
def tg3n.hnone(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +p_args: List<&2, El.Arg>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  rr: STM.stm.Rch(Hp.Cx.ds(x), El.Eval.walk(sbody, Nil{}, p_args), None{})) -> SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)):
  match fx:
    case STM.STM.Fx{+fn, +fT, +fo, +hdef, _, _}:
      TG1A.tg1a.stk_none(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), fn, fT, sbody, fo, Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, hdef, hpo, rr)

# an arm a (hit): its premises, then its statement
def tg3n.arm_fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +cnt: U32, +Ss: List<&2, Cr.Cir.Stmt>, +mra: Nat, +ula: Bool, +sr: Cr.Cir.Stmt, +mrr: Nat, +ulr: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +q: Bk.Quan, +N: Nat, +ss2: List<&2, STM.STM.Sc>,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}), STM.stm.HeadOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2})) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2})) == True{} : Bool},
  hw2: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Prj{body}, bd),
  hF: @+ct:Bk.Term -> @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> Pr.Steps(Hp.Cx.ds(x), ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, ys}, El.Term.subst(Bk.Term.Prj{body}, e, 0n))) -> Pr.Steps(Hp.Cx.ds(x), ct, tg3n.NT(A, n, R, e, q, 0n, ys)),
  +a: Bk.Term, +s0: Cr.Cir.Stmt,
  +sb: tg3n.Sub<a, Bk.Term.Prj{body}>,
  +hie: {Bool.or(Bool.not(tg3n.P(True{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))), tg3n.P(True{}, a, List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))) == True{} : Bool},
  +his: {Bool.or(Bool.not(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))), tg3n.P(False{}, a, List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))) == True{} : Bool},
  hwl: @+h:{El.Quan.live(q) == True{} : Bool} -> {El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{q, Hp.V.nat(N)}, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))}) == El.Eval.walk(a, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) : Maybe<Maybe<Bk.Term>>},
  +et: {tg3n.NT(A, N, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) == El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), El.Term.subst(a, SS.EnvItems.terms(es), 0n)) : Bk.Term},
  sok: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, a, s0, mra, ula, False{}),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}>
) -> SS.Exec(x, bd, R.Funcs(extra), s0, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{STM.STM.PP{STM.STM.EP{_, _, _, _, _, +hpo, _, _, _}, +hmr, _, _, _, _, _}, +hss, _, +hlv, +hnm, +hsg, +hsr}:
      +hz = tg3n.sub_hz(a, Bk.Term.Prj{body}, sb)
      +ps = SS.ArgsDrop(next_p, p_args)
      +ks = Hp.Cx.ks(x)
      +hss2 = K.bool.and_r(STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss2), hss)
      +LVP = SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)) && STM.stm.ScVals(Hp.Cx.ds(x), ss2))
      +LVC = SS.LiveVarsOk(es, a, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss2)
      +hlvi = tg3n.b_lv(SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n), SS.LiveVarsOk(es, a, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)),
        STM.stm.ScVals(Hp.Cx.ds(x), ss2), tg3n.lv_sub(es, a, Bk.Term.Prj{body}, 0n, sb))
      +hpa = tg3n.pre_swap(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), mra, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, ss2, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}, a,
        hp, tg3n.mp(Nat.is_le(Cg.Cg.nat_max(mra, mrr), nregs), Nat.is_le(mra, nregs), TG2.tg2.imp_max_l(mra, mrr, nregs), hmr), hss2,
        tg3n.mp(LVP || SG.tg5.Ef(Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2)), LVC || SG.tg5.Ef(a, List.length(&2, STM.STM.Sc, ss2)),
          tg3n.b_lvef(LVP, LVC, SG.tg5.Ef(Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2)), SG.tg5.Ef(a, List.length(&2, STM.STM.Sc, ss2)), hlvi, hie), hlv),
        tg3n.mp(STM.stm.NamesOk(ks, Bk.Term.Prj{body}), STM.stm.NamesOk(ks, a), tg3n.sub_hn(a, Bk.Term.Prj{body}, sb, ks), hnm),
        tg3n.mp(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), ps) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), tg3n.P(False{}, a, List.length(&2, STM.STM.Sc, ss2), ps) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p),
          tg3n.b_orx(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), ps), tg3n.P(False{}, a, List.length(&2, STM.STM.Sc, ss2), ps), Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), his), hsg),
        K.bool.and_r(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, SX.sx.Roots(st, os, p_args, rs_caller)), STM.stm.ScRt(ss2, st, SX.sx.Roots(st, os, p_args, rs_caller)), hsr))
      tg3n.ctr(Hp.Cx.ds(x), El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{q, Hp.V.nat(N)}, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))}),
        El.Eval.walk(a, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))), STM.stm.Fwd(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, next_p, p_args, SE.se.ctx.self_k(ctx)), STM.stm.Fwd(Hp.Cx.ds(x), a, es, ss2, next_p, p_args, SE.se.ctx.self_k(ctx)), SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)), El.Quan.live(q), STM.stm.AllLive(ss2), STM.stm.AllLive(ss2),
        SG.tg5.Ef(Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2)), SG.tg5.Ef(a, List.length(&2, STM.STM.Sc, ss2)), LVP, LVC, hhd, hw2, TG2.tg2.imp_and_r(El.Quan.live(q), STM.stm.AllLive(ss2)), hie, hlvi, hwl,
        +h => tg3n.walk_dead(N, body, SS.EnvItems.terms(es), q, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), h),
        rr => tg3n.hnone(x, meta, extra, ctx, sbody, fx, p_args, hpo, rr),
        +h => fp => (%et : Pr.Steps(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), _); hF(SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), SS.EnvItems.terms(es), q, N, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), h, fp)),
        +h => fp => tg3n.fwd_dead(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), body, SS.EnvItems.terms(es), q, N, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), h, fp),
        SS.Exec(x, bd, R.Funcs(extra), s0, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        hha => hwa => sok(st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hpa, hha, hwa, er, htb, hfr,
          TG2.tg2.eroom_le(L, Bk.Term.Prj{body}, a, bd, hz, her)))


def tg3n.arm_go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool, +sr: Cr.Cir.Stmt, +mra: Nat, +ula: Bool, +R: Bk.Term, +q: Bk.Quan, +ss2: List<&2, STM.STM.Sc>,
  +A0: List<&2, Bk.Term>, +N0: Nat,
  A: List<&2, Bk.Term>, Ss: List<&2, Cr.Cir.Stmt>, n: Nat, +k: Nat,
  haok: STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, A, Ss, mra, ula),
  +hlt: {Nat.is_lt(n, List.length(&2, Cr.Cir.Stmt, Ss)) == True{} : Bool},
  +hlen: {List.length(&2, Bk.Term, A) == List.length(&2, Cr.Cir.Stmt, Ss) : Nat},
  hs: tg3n.AllSub(A, Bk.Term.Prj{body}),
  hie: tg3n.AllI(True{}, A, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args)),
  his: tg3n.AllI(False{}, A, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args)),
  +ew: {tg3n.NW(A0, N0, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) == tg3n.NW(A, n, R, SS.EnvItems.terms(es), q, k, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) : Maybe<Maybe<Bk.Term>>},
  +et: {tg3n.NT(A0, N0, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) == tg3n.NT(A, n, R, SS.EnvItems.terms(es), q, k, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) : Bk.Term},
  fin: @+a:Bk.Term -> @+s0:Cr.Cir.Stmt -> @+sb:tg3n.Sub<a, Bk.Term.Prj{body}> -> @+hie:{Bool.or(Bool.not(tg3n.P(True{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))), tg3n.P(True{}, a, List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))) == True{} : Bool} -> @+his:{Bool.or(Bool.not(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))), tg3n.P(False{}, a, List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))) == True{} : Bool} -> @+ew:{tg3n.NW(A0, N0, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) == El.Eval.walk(a, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) : Maybe<Maybe<Bk.Term>>} -> @+et:{tg3n.NT(A0, N0, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) == El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), El.Term.subst(a, SS.EnvItems.terms(es), 0n)) : Bk.Term} -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, a, s0, mra, ula, False{}) -> SS.Exec(x, bd, R.Funcs(extra), s0, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, loop_in, st, p_args, rs_caller, sp, fs, bd, st2))
) -> SS.Exec(x, bd, R.Funcs(extra), ST.st.switch_pick(Ss, n, sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match A Ss n:
    case Con{+a, ra} Con{+s0, rs} 0n:
      (h1, _) = haok
      (sa, _) = hs
      (+ie, _) = hie
      (+is0, _) = his
      fin(a, s0, sa, ie, is0, ew, et, h1)
    case Con{+a, ra} Con{+s0, rs} 1n++p:
      (_, h2) = haok
      (_, hs2) = hs
      (_, hie2) = hie
      (_, his2) = his
      tg3n.arm_go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, sr, mra, ula, R, q, ss2, A0, N0, ra, rs, p, 1n+k, h2, hlt,
        Equal.cong(Nat, Nat, z => tg3n.pred(z), 1n+List.length(&2, Bk.Term, ra), 1n+List.length(&2, Cr.Cir.Stmt, rs), hlen),
        hs2, hie2, his2, ew, et, fin)
    case Con{+a, ra} Nil{} _:
      tg3n.n0(SS.Exec(x, bd, R.Funcs(extra), ST.st.switch_pick(Nil{}, n, sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), List.length(&2, Bk.Term, ra), Equal.sym(Nat, 1n+List.length(&2, Bk.Term, ra), 0n, hlen))
    case Nil{} Con{+s0, rs} _:
      tg3n.n0(SS.Exec(x, bd, R.Funcs(extra), ST.st.switch_pick(Con{s0, rs}, n, sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), List.length(&2, Cr.Cir.Stmt, rs), hlen)
    case Nil{} Nil{} 0n:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), ST.st.switch_pick(Nil{}, 0n, sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), hlt)
    case Nil{} Nil{} 1n+p:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), ST.st.switch_pick(Nil{}, 1n+p, sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), hlt)


def tg3n.rest_fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +cnt: U32, +Ss: List<&2, Cr.Cir.Stmt>, +mra: Nat, +ula: Bool, +sr: Cr.Cir.Stmt, +mrr: Nat, +ulr: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +q: Bk.Quan, +N: Nat, +ss2: List<&2, STM.STM.Sc>,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}), STM.stm.HeadOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2})) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2})) == True{} : Bool},
  hw2: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Prj{body}, bd),
  +hev: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) == True{} : Bool}, +hin: {Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool},
  +ebq: {U32.is_eq(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r)), Mc.T.nat()) == True{} : Bool}, +eN: {U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))) == N : Nat},
  +hK: {U32.to_nat(cnt) == List.length(&2, Bk.Term, A) : Nat}, +hleA: {Nat.is_le(List.length(&2, Bk.Term, A), N) == True{} : Bool},
  +hcle: {U32.is_le(cnt, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))) == True{} : Bool}, +esub: {U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)) == Nat.sub(N, List.length(&2, Bk.Term, A)) : Nat},
  +hr: tg3n.Sub<R, Bk.Term.Prj{body}>,
  +hre: {Bool.or(Bool.not(tg3n.P(True{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))), tg3n.P(True{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), SS.ArgsDrop(next_p, p_args))) == True{} : Bool},
  +hrs: {Bool.or(Bool.not(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))), tg3n.P(False{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), SS.ArgsDrop(next_p, p_args))) == True{} : Bool},
  hrok: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, R, sr, mrr, ulr, False{}),
  +q1: Bk.Quan, +hl1: {El.Quan.live(q1) == True{} : Bool},
  +hal: {Bool.or(Bool.not(El.Quan.live(q) && STM.stm.AllLive(ss2)), STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, q1, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(q1, U32.to_nat(cnt), ss2)})) == True{} : Bool},
  hwl: @+h:{El.Quan.live(q) == True{} : Bool} -> {El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{q, Hp.V.nat(N)}, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))}) ==
    El.Eval.walk(R, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, q1, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(q1, U32.to_nat(cnt), ss2)}), SS.ArgsDrop(next_p, p_args))) : Maybe<Maybe<Bk.Term>>},
  hfl: @+h:{El.Quan.live(q) == True{} : Bool} -> STM.stm.Fwd(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, next_p, p_args, SE.se.ctx.self_k(ctx)) -> STM.stm.Fwd(Hp.Cx.ds(x), R, es, Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, q1, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(q1, U32.to_nat(cnt), ss2)}, next_p, p_args, SE.se.ctx.self_k(ctx)),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}>
) -> SS.Exec(x, bd, R.Funcs(extra), sr, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{STM.STM.PP{STM.STM.EP{_, _, _, _, _, +hpo, _, _, +g9}, +hmr, _, _, _, _, _}, +hss, _, +hlv, +hnm, +hsg, +hsr}:
      +hz = tg3n.sub_hz(R, Bk.Term.Prj{body}, hr)
      +ps = SS.ArgsDrop(next_p, p_args)
      +ks = Hp.Cx.ks(x)
      +ar = Cg.Cg.ctx.arity(ctx)
      +SR : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, q1, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(q1, U32.to_nat(cnt), ss2)}
      +hss2 = K.bool.and_r(STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
      +c = Lg.St.reg(st, r)
      +hc0 = K.bool.and_l(STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
      +a1 = SS.EnvRegValid(ar, nr, r)
      +a2 = Hp.V.in(x, st, L, c)
      +a3 = SS.V.held.at(x, meta, st, c, 0n, Hp.V.nat(N))
      +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
      +hall = K.bool.and_r(a1 && a2 && a3, a4, hc0)
      +hheld0 = K.bool.and_r(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, hc0))
      +hheld : {SS.V.held.at(x, meta, st, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))), N, eN) : {SS.V.held.at(x, meta, st, c, 0n, Hp.V.nat(_)) == True{} : Bool}; hheld0)
      +p1 = SS.EnvRegValid(ar, nr, r)
      +p2 = Hp.V.in(x, st, L, Lg.St.reg(st, r))
      +p3 = U32.is_eq(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r)), Mc.T.nat())
      +p4 = U32.is_le(cnt, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)))
      +p5 = C.Term.is_eq(Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt))), Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt))))
      +hsv = K.bool.and_i(p1 && p2 && p3 && p4, p5,
        K.bool.and_i(p1 && p2 && p3, p4, K.bool.and_i(p1 && p2, p3, K.bool.and_i(p1, p2, hev, hin), ebq), hcle),
        C.term.is_eq_refl(Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))))
      +p6 = SS.V.held.at(x, meta, st, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)))))
      +hssr : {STM.stm.ScsOk(x, meta, ar, nr, st, L, SR) == True{} : Bool} =
        K.bool.and_i(p1 && p2 && p3 && p4 && p5 && El.Quan.live(q1) && p6 && a4, STM.stm.ScsOk(x, meta, ar, nr, st, L, tg3n.USc(q1, U32.to_nat(cnt), ss2)),
          K.bool.and_i(p1 && p2 && p3 && p4 && p5 && El.Quan.live(q1) && p6, a4,
            K.bool.and_i(p1 && p2 && p3 && p4 && p5 && El.Quan.live(q1), p6,
              K.bool.and_i(p1 && p2 && p3 && p4 && p5, El.Quan.live(q1), hsv, hl1), hheld), hall),
          tg3n.usc_ok(x, meta, ar, nr, st, L, q1, U32.to_nat(cnt), ss2, hl1, hss2))
      +RB = STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, c)
      +hsr2 : {STM.stm.ScRt(SR, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} =
        K.bool.and_i(RB, STM.stm.ScRt(tg3n.USc(q1, U32.to_nat(cnt), ss2), st, SX.sx.Roots(st, os, p_args, rs_caller)),
          STM.stm.rtinb_tup(RB, SX.sx.Roots(st, os, p_args, rs_caller), st, c, Hp.V.nat(N), x, meta, nregs, L,
            List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, g9, hheld0,
            STM.stm.nat_tup(N), SX.sx.vm.mp(x, meta, st, STM.stm.pre_vm(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es,
              Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}, hp)), SBR.sbr.bs_nat(N), {==}, K.bool.and_l(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, SX.sx.Roots(st, os, p_args, rs_caller)), STM.stm.ScRt(ss2, st, SX.sx.Roots(st, os, p_args, rs_caller)), hsr)),
          (%Equal.sym(Bool, STM.stm.ScRt(tg3n.USc(q1, U32.to_nat(cnt), ss2), st, SX.sx.Roots(st, os, p_args, rs_caller)), STM.stm.ScRt(ss2, st, SX.sx.Roots(st, os, p_args, rs_caller)), tg3n.usc_rt(q1, U32.to_nat(cnt), ss2, st, SX.sx.Roots(st, os, p_args, rs_caller))) :
            {_ == True{} : Bool}; K.bool.and_r(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, SX.sx.Roots(st, os, p_args, rs_caller)), STM.stm.ScRt(ss2, st, SX.sx.Roots(st, os, p_args, rs_caller)), hsr)))
      +ea : {Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)) == Nat.add(U32.to_nat(cnt), List.length(&2, STM.STM.Sc, ss2)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), Nat.add(List.length(&2, Bk.Term, A), List.length(&2, STM.STM.Sc, ss2)), Nat.add(U32.to_nat(cnt), List.length(&2, STM.STM.Sc, ss2)),
          Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, STM.STM.Sc, ss2)), Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, Bk.Term, A), N.add_zero(List.length(&2, Bk.Term, A))),
          Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, STM.STM.Sc, ss2)), List.length(&2, Bk.Term, A), U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), List.length(&2, Bk.Term, A), hK)))
      +eLen : {1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)) == List.length(&2, STM.STM.Sc, SR) : Nat} =
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), List.length(&2, STM.STM.Sc, tg3n.USc(q1, U32.to_nat(cnt), ss2)),
          Equal.trans(Nat, Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), Nat.add(U32.to_nat(cnt), List.length(&2, STM.STM.Sc, ss2)), List.length(&2, STM.STM.Sc, tg3n.USc(q1, U32.to_nat(cnt), ss2)),
            ea, Equal.sym(Nat, List.length(&2, STM.STM.Sc, tg3n.USc(q1, U32.to_nat(cnt), ss2)), Nat.add(U32.to_nat(cnt), List.length(&2, STM.STM.Sc, ss2)), tg3n.usc_len(q1, U32.to_nat(cnt), ss2))))
      +hre2 : {Bool.or(Bool.not(tg3n.P(True{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), ps)), tg3n.P(True{}, R, List.length(&2, STM.STM.Sc, SR), ps)) == True{} : Bool} =
        (%eLen : {Bool.or(Bool.not(tg3n.P(True{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), ps)), tg3n.P(True{}, R, _, ps)) == True{} : Bool}; hre)
      +hrs2 : {Bool.or(Bool.not(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), ps)), tg3n.P(False{}, R, List.length(&2, STM.STM.Sc, SR), ps)) == True{} : Bool} =
        (%eLen : {Bool.or(Bool.not(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), ps)), tg3n.P(False{}, R, _, ps)) == True{} : Bool}; hrs)
      +DS = Hp.Cx.ds(x)
      +LVP = SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && (STM.stm.ScVal1(DS, Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)) && STM.stm.ScVals(DS, ss2))
      +LVC = SS.LiveVarsOk(es, R, 0n) && STM.stm.ScVals(DS, SR)
      +hlv0 = tg3n.b_lv(SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n), SS.LiveVarsOk(es, R, 0n), STM.stm.ScVal1(DS, Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)),
        STM.stm.ScVals(DS, ss2), tg3n.lv_sub(es, R, Bk.Term.Prj{body}, 0n, hr))
      +hlvr : {Bool.or(Bool.not(LVP), LVC) == True{} : Bool} =
        (%Equal.sym(Bool, STM.stm.ScVals(DS, tg3n.USc(q1, U32.to_nat(cnt), ss2)), STM.stm.ScVals(DS, ss2), tg3n.usc_vals(DS, q1, U32.to_nat(cnt), ss2)) :
          {Bool.or(Bool.not(LVP), SS.LiveVarsOk(es, R, 0n) && _) == True{} : Bool}; hlv0)
      +hpr = tg3n.pre_swap(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), mrr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, SR, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}, R,
        hp, tg3n.mp(Nat.is_le(Cg.Cg.nat_max(mra, mrr), nregs), Nat.is_le(mrr, nregs), TG2.tg2.imp_max_r(mra, mrr, nregs), hmr), hssr,
        tg3n.mp(LVP || SG.tg5.Ef(Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2)), LVC || SG.tg5.Ef(R, List.length(&2, STM.STM.Sc, SR)),
          tg3n.b_lvef(LVP, LVC, SG.tg5.Ef(Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2)), SG.tg5.Ef(R, List.length(&2, STM.STM.Sc, SR)), hlvr, hre2), hlv),
        tg3n.mp(STM.stm.NamesOk(ks, Bk.Term.Prj{body}), STM.stm.NamesOk(ks, R), tg3n.sub_hn(R, Bk.Term.Prj{body}, hr, ks), hnm),
        tg3n.mp(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), ps) || Nat.is_le(ar, next_p), tg3n.P(False{}, R, List.length(&2, STM.STM.Sc, SR), ps) || Nat.is_le(ar, next_p),
          tg3n.b_orx(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), ps), tg3n.P(False{}, R, List.length(&2, STM.STM.Sc, SR), ps), Nat.is_le(ar, next_p), hrs2), hsg),
        hsr2)
      +e2r : {STM.stm.scs(SR) == Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)} : List<&2, Cg.Cg.Scrut>} =
        Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.nat_rem{r, cnt}, z},
          STM.stm.scs(tg3n.USc(q1, U32.to_nat(cnt), ss2)), Cg.Cg.push_units(U32.to_nat(cnt), scruts),
          (%e2 : {STM.stm.scs(tg3n.USc(q1, U32.to_nat(cnt), ss2)) == Cg.Cg.push_units(U32.to_nat(cnt), _) : List<&2, Cg.Cg.Scrut>}; tg3n.usc_scs(q1, U32.to_nat(cnt), ss2)))
      tg3n.ctr(Hp.Cx.ds(x), El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{q, Hp.V.nat(N)}, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))}),
        El.Eval.walk(R, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(SR), SS.ArgsDrop(next_p, p_args))), STM.stm.Fwd(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, next_p, p_args, SE.se.ctx.self_k(ctx)), STM.stm.Fwd(Hp.Cx.ds(x), R, es, SR, next_p, p_args, SE.se.ctx.self_k(ctx)), SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)),
        El.Quan.live(q), STM.stm.AllLive(ss2), STM.stm.AllLive(SR),
        SG.tg5.Ef(Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2)), SG.tg5.Ef(R, List.length(&2, STM.STM.Sc, SR)), LVP, LVC, hhd, hw2, hal, hre2, hlvr, hwl,
        +h => tg3n.walk_dead(N, body, SS.EnvItems.terms(es), q, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), h),
        rr => tg3n.hnone(x, meta, extra, ctx, sbody, fx, p_args, hpo, rr),
        hfl,
        +h => fp => tg3n.fwd_dead(DS, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), body, SS.EnvItems.terms(es), q, N, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), h, fp),
        SS.Exec(x, bd, R.Funcs(extra), sr, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        hhr => hwr => hrok(st, L, es, SR, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2r, e3, hpr, hhr, hwr, er, htb, hfr,
          TG2.tg2.eroom_le(L, Bk.Term.Prj{body}, R, bd, hz, her)))

def tg3n.rest_go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +cnt: U32, +Ss: List<&2, Cr.Cir.Stmt>, +mra: Nat, +ula: Bool, +sr: Cr.Cir.Stmt, +mrr: Nat, +ulr: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +q: Bk.Quan, +N: Nat, +ss2: List<&2, STM.STM.Sc>,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}), STM.stm.HeadOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2})) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2})) == True{} : Bool},
  hw2: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Prj{body}, bd),
  hF: @+ct:Bk.Term -> @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> Pr.Steps(Hp.Cx.ds(x), ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, ys}, El.Term.subst(Bk.Term.Prj{body}, e, 0n))) -> Pr.Steps(Hp.Cx.ds(x), ct, tg3n.NT(A, n, R, e, q, 0n, ys)),
  +hev: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) == True{} : Bool}, +hin: {Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool},
  +ebq: {U32.is_eq(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r)), Mc.T.nat()) == True{} : Bool}, +eN: {U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))) == N : Nat},
  +hK: {U32.to_nat(cnt) == List.length(&2, Bk.Term, A) : Nat}, +hleA: {Nat.is_le(List.length(&2, Bk.Term, A), N) == True{} : Bool},
  +hcle: {U32.is_le(cnt, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))) == True{} : Bool}, +esub: {U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)) == Nat.sub(N, List.length(&2, Bk.Term, A)) : Nat},
  hr: tg3n.Sub<R, Bk.Term.Prj{body}>,
  +hre: {Bool.or(Bool.not(tg3n.P(True{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))), tg3n.P(True{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), SS.ArgsDrop(next_p, p_args))) == True{} : Bool},
  +hrs: {Bool.or(Bool.not(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args))), tg3n.P(False{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), SS.ArgsDrop(next_p, p_args))) == True{} : Bool},
  hw: @+hl:{El.Quan.live(q) == True{} : Bool} -> {El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{q, Hp.V.nat(N)}, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))}) == tg3n.NW(A, N, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) : Maybe<Maybe<Bk.Term>>},
  hrok: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, R, sr, mrr, ulr, False{}),
  lq: Bool, +elq: {El.Quan.live(q) == lq : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), sr, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match lq:
    case True{}:
      +etr : {tg3n.NT(A, N, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))) == El.Term.spine(List.append(&2, El.Arg, STM.stm.args(Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, q, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(q, U32.to_nat(cnt), ss2)}), SS.ArgsDrop(next_p, p_args)), El.Term.subst(R, SS.EnvItems.terms(es), 0n)) : Bk.Term} =
        Equal.trans(Bk.Term, tg3n.NT(A, N, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))),
          El.Term.spine(Con{El.Arg{q, Hp.V.nat(Nat.sub(N, List.length(&2, Bk.Term, A)))}, tg3n.U(q, Nat.add(List.length(&2, Bk.Term, A), 0n), List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)))}, El.Term.subst(R, SS.EnvItems.terms(es), 0n)),
          El.Term.spine(List.append(&2, El.Arg, STM.stm.args(Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, q, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(q, U32.to_nat(cnt), ss2)}), SS.ArgsDrop(next_p, p_args)), El.Term.subst(R, SS.EnvItems.terms(es), 0n)),
          tg3n.nt_miss(A, N, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), hleA),
          tg3n.rest_t(R, SS.EnvItems.terms(es), q, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), List.append(&2, El.Arg, STM.stm.args(tg3n.USc(q, U32.to_nat(cnt), ss2)), SS.ArgsDrop(next_p, p_args)),
            Nat.sub(N, List.length(&2, Bk.Term, A)), U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)), Nat.add(List.length(&2, Bk.Term, A), 0n), U32.to_nat(cnt),
            esub, tg3n.usc_args(q, U32.to_nat(cnt), ss2, SS.ArgsDrop(next_p, p_args)),
            Equal.trans(Nat, U32.to_nat(cnt), List.length(&2, Bk.Term, A), Nat.add(List.length(&2, Bk.Term, A), 0n), hK, Equal.sym(Nat, Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, Bk.Term, A), N.add_zero(List.length(&2, Bk.Term, A))))))
      tg3n.rest_fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, A, R, cnt, Ss, mra, ula, sr, mrr, ulr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, q, N, ss2, e1, e2, e3, hp, hhd, hw2, er, htb, hfr, her, hev, hin, ebq, eN, hK, hleA, hcle, esub, hr, hre, hrs, hrok, q, elq, tg3n.usc_live(q, U32.to_nat(cnt), ss2),
        +h => Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{q, Hp.V.nat(N)}, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))}), tg3n.NW(A, N, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))),
          El.Eval.walk(R, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, q, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(q, U32.to_nat(cnt), ss2)}), SS.ArgsDrop(next_p, p_args))),
          hw(h),
          Equal.trans(Maybe<Maybe<Bk.Term>>, tg3n.NW(A, N, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))),
            El.Eval.walk(R, SS.EnvItems.terms(es), Con{El.Arg{q, Hp.V.nat(Nat.sub(N, List.length(&2, Bk.Term, A)))}, tg3n.U(q, Nat.add(List.length(&2, Bk.Term, A), 0n), List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)))}),
            El.Eval.walk(R, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, q, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(q, U32.to_nat(cnt), ss2)}), SS.ArgsDrop(next_p, p_args))),
            tg3n.nw_miss(A, N, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), hleA),
            tg3n.rest_w(R, SS.EnvItems.terms(es), q, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), List.append(&2, El.Arg, STM.stm.args(tg3n.USc(q, U32.to_nat(cnt), ss2)), SS.ArgsDrop(next_p, p_args)),
              Nat.sub(N, List.length(&2, Bk.Term, A)), U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)), Nat.add(List.length(&2, Bk.Term, A), 0n), U32.to_nat(cnt),
              esub, tg3n.usc_args(q, U32.to_nat(cnt), ss2, SS.ArgsDrop(next_p, p_args)),
              Equal.trans(Nat, U32.to_nat(cnt), List.length(&2, Bk.Term, A), Nat.add(List.length(&2, Bk.Term, A), 0n), hK, Equal.sym(Nat, Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, Bk.Term, A), N.add_zero(List.length(&2, Bk.Term, A))))))),
        +h => fp => (%etr : Pr.Steps(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), _); hF(SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), SS.EnvItems.terms(es), q, N, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), h, fp)),
        STM.stm.np(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}, hp))
    case False{}:
      +Q1 : Bk.Quan = Bk.Quan.Q1{}
      tg3n.rest_fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, A, R, cnt, Ss, mra, ula, sr, mrr, ulr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, q, N, ss2, e1, e2, e3, hp, hhd, hw2, er, htb, hfr, her, hev, hin, ebq, eN, hK, hleA, hcle, esub, hr, hre, hrs, hrok, Q1, {==},
        (%Equal.sym(Bool, El.Quan.live(q), False{}, elq) : {Bool.or(Bool.not(_ && STM.stm.AllLive(ss2)), STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, Q1, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(Q1, U32.to_nat(cnt), ss2)})) == True{} : Bool}; {==}),
        +h => K.bool.tf2({El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{q, Hp.V.nat(N)}, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))}) ==
          El.Eval.walk(R, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, Q1, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(Q1, U32.to_nat(cnt), ss2)}), SS.ArgsDrop(next_p, p_args))) : Maybe<Maybe<Bk.Term>>}, El.Quan.live(q), h, elq),
        +h => fp => K.bool.tf2(STM.stm.Fwd(Hp.Cx.ds(x), R, es, Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, cnt}, Q1, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)))}, tg3n.USc(Q1, U32.to_nat(cnt), ss2)}, next_p, p_args, SE.se.ctx.self_k(ctx)), El.Quan.live(q), h, elq),
        STM.stm.np(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}, hp))

# =============================================================================
# 8. The switch, the tag test, the node
# =============================================================================

def tg3n.sw_pick(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +cnt: U32, +Ss: List<&2, Cr.Cir.Stmt>, +mra: Nat, +ula: Bool, +sr: Cr.Cir.Stmt, +mrr: Nat, +ulr: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +q: Bk.Quan, +N: Nat, +ss2: List<&2, STM.STM.Sc>,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}), STM.stm.HeadOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2})) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2})) == True{} : Bool},
  hw2: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Prj{body}, bd),
  hF: @+ct:Bk.Term -> @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> Pr.Steps(Hp.Cx.ds(x), ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, ys}, El.Term.subst(Bk.Term.Prj{body}, e, 0n))) -> Pr.Steps(Hp.Cx.ds(x), ct, tg3n.NT(A, n, R, e, q, 0n, ys)),
  +hev: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) == True{} : Bool}, +hin: {Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool},
  +ebq: {U32.is_eq(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r)), Mc.T.nat()) == True{} : Bool}, +eN: {U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))) == N : Nat},
  haok: STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, A, Ss, mra, ula),
  +hlen: {List.length(&2, Bk.Term, A) == List.length(&2, Cr.Cir.Stmt, Ss) : Nat},
  hs: tg3n.AllSub(A, Bk.Term.Prj{body}), hr: tg3n.Sub<R, Bk.Term.Prj{body}>, hPw: tg3n.HP<A, R, Bk.Term.Prj{body}>, hw: @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> {El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, 0n, ys)}) == tg3n.NW(A, n, R, e, q, 0n, ys) : Maybe<Maybe<Bk.Term>>}, +hc: {cnt == U32.from_nat(Nat.add(List.length(&2, Bk.Term, A), 0n)) : U32},
  hrok: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, R, sr, mrr, ulr, False{}),
  bl: Bool, +ebl: {Nat.is_lt(N, List.length(&2, Cr.Cir.Stmt, Ss)) == bl : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), ST.st.switch_pick(Ss, Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, Ss), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), 0n), sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match hPw:
    case tg3n.HP{fT, fF}:
      match bl:
        case True{}:
          +ps = SS.ArgsDrop(next_p, p_args)
          +nS = List.length(&2, Cr.Cir.Stmt, Ss)
          hie = SP.sp.fst(tg3n.AllI(True{}, A, Bk.Term.Prj{body}, 1n+Nat.add(0n, List.length(&2, STM.STM.Sc, ss2)), List.length(&2, STM.STM.Sc, ss2), ps), {Bool.or(Bool.not(tg3n.P(True{}, Bk.Term.Prj{body}, 1n+Nat.add(0n, List.length(&2, STM.STM.Sc, ss2)), ps)), tg3n.P(True{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), ps)) == True{} : Bool}, fT(List.length(&2, STM.STM.Sc, ss2), ps))
          his = SP.sp.fst(tg3n.AllI(False{}, A, Bk.Term.Prj{body}, 1n+Nat.add(0n, List.length(&2, STM.STM.Sc, ss2)), List.length(&2, STM.STM.Sc, ss2), ps), {Bool.or(Bool.not(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+Nat.add(0n, List.length(&2, STM.STM.Sc, ss2)), ps)), tg3n.P(False{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), ps)) == True{} : Bool}, fF(List.length(&2, STM.STM.Sc, ss2), ps))
          +et = Equal.trans(Nat, Cr.Cir.br_table.target(nS, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), 0n), Nat.add(N, 0n), N,
            ST.st.br_table_target_hit(nS, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), 0n, N, eN, ebl), N.add_zero(N))
          (%Equal.sym(Nat, Cr.Cir.br_table.target(nS, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), 0n), N, et) : SS.Exec(x, bd, R.Funcs(extra), ST.st.switch_pick(Ss, _, sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2));
            ST.st.exec.wk(x, bd, R.Funcs(extra), ST.st.switch_pick(Ss, N, sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
      st2 => qq => TG2.tg2.post_ul(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula, ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2, TG2.tg2.imp_or_l(ula, ulr), qq),
      tg3n.arm_go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, sr, mra, ula, R, q, ss2, A, N, A, Ss, N, 0n, haok, ebl, hlen, hs, hie, his, {==}, {==},
                +a => +s0 => +sb => +hie1 => +his1 => +ew => +et => sok =>
                  tg3n.arm_fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, A, R, cnt, Ss, mra, ula, sr, mrr, ulr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, q, N, ss2, e1, e2, e3, hp, hhd, hw2, er, htb, hfr, her, hF, a, s0, sb, hie1, his1,
                    +h => Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{q, Hp.V.nat(N)}, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))}), tg3n.NW(A, N, R, SS.EnvItems.terms(es), q, 0n, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))),
                      El.Eval.walk(a, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))), hw(SS.EnvItems.terms(es), q, N, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), h), ew),
                    et, sok, STM.stm.np(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(N)}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}, hp)))))
        case False{}:
          +ps = SS.ArgsDrop(next_p, p_args)
          +nS = List.length(&2, Cr.Cir.Stmt, Ss)
          +hre = SP.sp.snd(tg3n.AllI(True{}, A, Bk.Term.Prj{body}, 1n+Nat.add(0n, List.length(&2, STM.STM.Sc, ss2)), List.length(&2, STM.STM.Sc, ss2), ps), {Bool.or(Bool.not(tg3n.P(True{}, Bk.Term.Prj{body}, 1n+Nat.add(0n, List.length(&2, STM.STM.Sc, ss2)), ps)), tg3n.P(True{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), ps)) == True{} : Bool}, fT(List.length(&2, STM.STM.Sc, ss2), ps))
          +hrs = SP.sp.snd(tg3n.AllI(False{}, A, Bk.Term.Prj{body}, 1n+Nat.add(0n, List.length(&2, STM.STM.Sc, ss2)), List.length(&2, STM.STM.Sc, ss2), ps), {Bool.or(Bool.not(tg3n.P(False{}, Bk.Term.Prj{body}, 1n+Nat.add(0n, List.length(&2, STM.STM.Sc, ss2)), ps)), tg3n.P(False{}, R, 1n+Nat.add(Nat.add(List.length(&2, Bk.Term, A), 0n), List.length(&2, STM.STM.Sc, ss2)), ps)) == True{} : Bool}, fF(List.length(&2, STM.STM.Sc, ss2), ps))
          +hle = SE.se.nat_lt_false_to_le(N, nS, ebl)
          +et = Equal.trans(Nat, Cr.Cir.br_table.target(nS, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), 0n), Nat.add(nS, 0n), nS,
            tg3n.target_miss(nS, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), 0n, N, eN, hle), N.add_zero(nS))
          +hleA : {Nat.is_le(List.length(&2, Bk.Term, A), N) == True{} : Bool} = (%Equal.sym(Nat, List.length(&2, Bk.Term, A), nS, hlen) : {Nat.is_le(_, N) == True{} : Bool}; hle)
          +hNle : N.Le(List.length(&2, Bk.Term, A), U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)))) =
            N.toLe(List.length(&2, Bk.Term, A), U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))), (%Equal.sym(Nat, U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))), N, eN) : {Nat.is_le(List.length(&2, Bk.Term, A), _) == True{} : Bool}; hleA))
          +hc1 : {cnt == U32.from_nat(List.length(&2, Bk.Term, A)) : U32} = (%N.add_zero(List.length(&2, Bk.Term, A)) : {cnt == U32.from_nat(_) : U32}; hc)
          +hK : {U32.to_nat(cnt) == List.length(&2, Bk.Term, A) : Nat} = Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(List.length(&2, Bk.Term, A))), List.length(&2, Bk.Term, A),
            Equal.cong(U32, Nat, z => U32.to_nat(z), cnt, U32.from_nat(List.length(&2, Bk.Term, A)), hc1), RN.nth.from_nat_to_nat(List.length(&2, Bk.Term, A), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), hNle))
          +hcN : N.Le(U32.to_nat(cnt), U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)))) = (%Equal.sym(Nat, U32.to_nat(cnt), List.length(&2, Bk.Term, A), hK) : N.Le(_, U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)))); hNle)
          +hcle = Z.le.to(cnt, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), hcN)
          +es0 = SFC.sub.nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt, hcN)
          +es1 : {U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)) == Nat.sub(N, U32.to_nat(cnt)) : Nat} =
            (%eN : {U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)) == Nat.sub(_, U32.to_nat(cnt)) : Nat}; es0)
          +esub : {U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)) == Nat.sub(N, List.length(&2, Bk.Term, A)) : Nat} =
            (%hK : {U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), cnt)) == Nat.sub(N, _) : Nat}; es1)
          r0 = ST.st.exec.wk(x, bd, R.Funcs(extra), sr, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
      st2 => qq => TG2.tg2.post_ul(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulr, ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2, TG2.tg2.imp_or_r(ula, ulr), qq),
      tg3n.rest_go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, A, R, cnt, Ss, mra, ula, sr, mrr, ulr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, q, N, ss2, e1, e2, e3, hp, hhd, hw2, er, htb, hfr, her, hF, hev, hin, ebq, eN, hK, hleA, hcle, esub, hr, hre, hrs, +hl => hw(SS.EnvItems.terms(es), q, N, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args)), hl), hrok, El.Quan.live(q), {==}))
          r1 : SS.Exec(x, bd, R.Funcs(extra), ST.st.switch_pick(Ss, nS, sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)) = (%Equal.sym(Cr.Cir.Stmt, ST.st.switch_pick(Ss, nS, sr), sr, tg3n.pick_end(Ss, sr)) : SS.Exec(x, bd, R.Funcs(extra), _, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)); r0)
          (%Equal.sym(Nat, Cr.Cir.br_table.target(nS, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), 0n), nS, et) : SS.Exec(x, bd, R.Funcs(extra), ST.st.switch_pick(Ss, _, sr), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)); r1)


def tg3n.br(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +cnt: U32, +Ss: List<&2, Cr.Cir.Stmt>, +mra: Nat, +ula: Bool, +sr: Cr.Cir.Stmt, +mrr: Nat, +ulr: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +q: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}), STM.stm.HeadOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2})) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2})) == True{} : Bool},
  hw2: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Prj{body}, bd),
  hF: @+ct:Bk.Term -> @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> Pr.Steps(Hp.Cx.ds(x), ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, ys}, El.Term.subst(Bk.Term.Prj{body}, e, 0n))) -> Pr.Steps(Hp.Cx.ds(x), ct, tg3n.NT(A, n, R, e, q, 0n, ys)),
  +hev: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) == True{} : Bool}, +hin: {Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool},
  +hheld: {SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, v) == True{} : Bool}, +mp: VM.MetaPrimOk(x, meta),
  +ef2: {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(r)), st) == Some{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))} : Maybe<&2, U32>},
  haok: STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, A, Ss, mra, ula),
  +hlen: {List.length(&2, Bk.Term, A) == List.length(&2, Cr.Cir.Stmt, Ss) : Nat},
  hs: tg3n.AllSub(A, Bk.Term.Prj{body}), hr: tg3n.Sub<R, Bk.Term.Prj{body}>, hPw: tg3n.HP<A, R, Bk.Term.Prj{body}>, hw: @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> {El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, 0n, ys)}) == tg3n.NW(A, n, R, e, q, 0n, ys) : Maybe<Maybe<Bk.Term>>}, +hc: {cnt == U32.from_nat(Nat.add(List.length(&2, Bk.Term, A), 0n)) : U32},
  hrok: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, R, sr, mrr, ulr, False{}),
  b: Bool, +ebq: {U32.is_eq(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r)), Mc.T.nat()) == b : Bool},
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)), Cg.Cg.bail(ctx, owned), Mc.M.switch(Mc.M.f(2n, Mc.M.g(r)), Ss, sr)), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match b:
    case False{}:
      STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, Cg.Cg.nat_max(mra, mrr), next_p, owned, loop_in, ula || ulr, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}, os,
        p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}, e3, hp, her, kb)
    case True{}:
      +etg = ST.st.u32_eq_ok(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r)), Mc.T.nat(), ebq)
      +ev = tg3n.held_nat(x, meta, st, Lg.St.reg(st, r), v, mp, hheld, etg)
      +hp2 : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))))}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool} = (%ev : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool}; hp)
      +hhd2 : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))))}, ss2}), STM.stm.HeadOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))))}, ss2})) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))))}, ss2})) == True{} : Bool} = (%ev : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss2}), STM.stm.HeadOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss2})) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss2})) == True{} : Bool}; hhd)
      hw22 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))))}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) = (%ev : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw2)
      ST.st.exec.switch(x, bd, R.Funcs(extra), Mc.M.f(2n, Mc.M.g(r)), Ss, sr, st, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), ef2,
        tg3n.sw_pick(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, A, R, cnt, Ss, mra, ula, sr, mrr, ulr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, q, U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))), ss2, e1, e2, e3, hp2, hhd2, hw22, er, htb, hfr, her, hF,
          hev, hin, ebq, {==}, haok, hlen, hs, hr, hPw, hw, hc, hrok, Nat.is_lt(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))), List.length(&2, Cr.Cir.Stmt, Ss)), {==}))

def tg3n.node_c(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +cnt: U32, +Ss: List<&2, Cr.Cir.Stmt>, +mra: Nat, +ula: Bool, +sr: Cr.Cir.Stmt, +mrr: Nat, +ulr: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +q: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}), STM.stm.HeadOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2})) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2})) == True{} : Bool},
  hw2: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Prj{body}, bd),
  hF: @+ct:Bk.Term -> @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> Pr.Steps(Hp.Cx.ds(x), ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, ys}, El.Term.subst(Bk.Term.Prj{body}, e, 0n))) -> Pr.Steps(Hp.Cx.ds(x), ct, tg3n.NT(A, n, R, e, q, 0n, ys)),
  haok: STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, A, Ss, mra, ula),
  +hlen: {List.length(&2, Bk.Term, A) == List.length(&2, Cr.Cir.Stmt, Ss) : Nat},
  hs: tg3n.AllSub(A, Bk.Term.Prj{body}), hr: tg3n.Sub<R, Bk.Term.Prj{body}>, hPw: tg3n.HP<A, R, Bk.Term.Prj{body}>, hw: @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> {El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, 0n, ys)}) == tg3n.NW(A, n, R, e, q, 0n, ys) : Maybe<Maybe<Bk.Term>>}, +hc: {cnt == U32.from_nat(Nat.add(List.length(&2, Bk.Term, A), 0n)) : U32},
  hrok: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, R, sr, mrr, ulr, False{}),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.nat())), Mc.M.switch(Mc.M.f(2n, Mc.M.g(r)), Ss, sr), Cg.Cg.bail(ctx, owned)), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{STM.STM.PP{STM.STM.EP{+har, +hnr, _, _, _, _, _, _, +hh}, _, _, _, _, _, +hvm}, +hss, _, _, _, _, _}:
      +ar = Cg.Cg.ctx.arity(ctx)
      +RS = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
      +c = Lg.St.reg(st, r)
      +hc0 = K.bool.and_l(STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q, v), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
      +a1 = SS.EnvRegValid(ar, nr, r)
      +a2 = Hp.V.in(x, st, L, c)
      +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
      +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
      +c3 = K.bool.and_l(a1 && a2 && a3, a4, hc0)
      +c2 = K.bool.and_l(a1 && a2, a3, c3)
      +hev = K.bool.and_l(a1, a2, c2)
      +hin = K.bool.and_r(a1, a2, c2)
      +hheld = K.bool.and_r(a1 && a2, a3, c3)
      +hlt = SE.se.env_reg_lt(ar, nr, r, hev, har)
      +hle = ST.st.nat_le_trans(nr, nregs, Lg.St.nregs(st), hnr, SE.se.op.cgh_nregs(x, meta, nregs, st, L, RS, sp, fs, hh))
      +hreg = ST.st.reg_some(st, r, SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), hlt, hle))
      +hcell = TG1A.tg1a.in_is_cell(x, meta, nregs, st, L, RS, sp, fs, c, hh, hin)
      +f0 = Hp.Fd(0n, Lg.St.cells(st), c)
      +eg = SP.sp.eval_get(st, r, c, hreg)
      +ef = SP.sp.eval_field(0n, Mc.M.g(r), st, c, eg, hcell)
      +ef2 = SP.sp.eval_field(2n, Mc.M.g(r), st, c, eg, hcell)
      +ea = SP.sp.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(63), st, f0, 63, ef, {==})
      +ee = SP.sp.eval_op(Cr.Cir.Op.eq{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(63)), Mc.M.c(Mc.T.nat()), st,
        Cr.Cir.op.eval(Cr.Cir.Op.and{}, f0, 63), Mc.T.nat(), ea, {==})
      ST.st.exec.if(x, bd, R.Funcs(extra), Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.nat())), Mc.M.switch(Mc.M.f(2n, Mc.M.g(r)), Ss, sr), Cg.Cg.bail(ctx, owned), st,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, Cr.Cir.op.eval(Cr.Cir.Op.and{}, f0, 63), Mc.T.nat()), st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), ee,
        tg3n.br(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, A, R, cnt, Ss, mra, ula, sr, mrr, ulr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, q, v, ss2, e1, e2, e3, hp, hhd, hw2, er, htb, hfr, her, hF, hev, hin, hheld, SX.sx.vm.mp(x, meta, st, hvm), ef2, haok, hlen, hs, hr, hPw, hw, hc, hrok, U32.is_eq(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r)), Mc.T.nat()), {==}, kb))

def tg3n.node_s(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +cnt: U32, +Ss: List<&2, Cr.Cir.Stmt>, +mra: Nat, +ula: Bool, +sr: Cr.Cir.Stmt, +mrr: Nat, +ulr: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +ss: List<&2, STM.STM.Sc>,
  shp: TG1A.tg1a.Sh(ss, Cg.Cg.Scrut.cell{r}, scruts),
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, ss), STM.stm.HeadOk(Bk.Term.Prj{body}, ss)) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw2: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Prj{body}, bd), hF: @+ct:Bk.Term -> @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> Pr.Steps(Hp.Cx.ds(x), ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, ys}, El.Term.subst(Bk.Term.Prj{body}, e, 0n))) -> Pr.Steps(Hp.Cx.ds(x), ct, tg3n.NT(A, n, R, e, q, 0n, ys)),
  haok: STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, A, Ss, mra, ula),
  +hlen: {List.length(&2, Bk.Term, A) == List.length(&2, Cr.Cir.Stmt, Ss) : Nat},
  hs: tg3n.AllSub(A, Bk.Term.Prj{body}), hr: tg3n.Sub<R, Bk.Term.Prj{body}>, hPw: tg3n.HP<A, R, Bk.Term.Prj{body}>, hw: @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> {El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, 0n, ys)}) == tg3n.NW(A, n, R, e, q, 0n, ys) : Maybe<Maybe<Bk.Term>>}, +hc: {cnt == U32.from_nat(Nat.add(List.length(&2, Bk.Term, A), 0n)) : U32},
  hrok: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, R, sr, mrr, ulr, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.nat())), Mc.M.switch(Mc.M.f(2n, Mc.M.g(r)), Ss, sr), Cg.Cg.bail(ctx, owned)), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ula || ulr, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +e2) = r3
  +hp2 : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool} = (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool}; hp)
  +hhd2 : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}), STM.stm.HeadOk(Bk.Term.Prj{body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2})) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2})) == True{} : Bool} = (%ess : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, _), STM.stm.HeadOk(Bk.Term.Prj{body}, _)) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw22 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) = (%ess : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw2)
  tg3n.node_c(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, A, R, cnt, Ss, mra, ula, sr, mrr, ulr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, q, v, ss2, e1, e2, e3, hp2, hhd2, hw22, er, htb, hfr, her, hF, haok, hlen, hs, hr, hPw, hw, hc, hrok,
    STM.stm.np(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}, hp2), kb)

def tg3n.node(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +cnt: U32, +Ss: List<&2, Cr.Cir.Stmt>, +mra: Nat, +ula: Bool, +sr: Cr.Cir.Stmt, +mrr: Nat, +ulr: Bool,
  hF: @+ct:Bk.Term -> @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> Pr.Steps(Hp.Cx.ds(x), ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, ys}, El.Term.subst(Bk.Term.Prj{body}, e, 0n))) -> Pr.Steps(Hp.Cx.ds(x), ct, tg3n.NT(A, n, R, e, q, 0n, ys)),
  haok: STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, A, Ss, mra, ula),
  +hlen: {List.length(&2, Bk.Term, A) == List.length(&2, Cr.Cir.Stmt, Ss) : Nat},
  hs: tg3n.AllSub(A, Bk.Term.Prj{body}), hr: tg3n.Sub<R, Bk.Term.Prj{body}>, hPw: tg3n.HP<A, R, Bk.Term.Prj{body}>, hw: @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> {El.Eval.walk(Bk.Term.Prj{body}, e, Con{El.Arg{q, Hp.V.nat(n)}, tg3n.U(q, 0n, ys)}) == tg3n.NW(A, n, R, e, q, 0n, ys) : Maybe<Maybe<Bk.Term>>}, +hc: {cnt == U32.from_nat(Nat.add(List.length(&2, Bk.Term, A), 0n)) : U32},
  hrok: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, R, sr, mrr, ulr, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.nat())), Mc.M.switch(Mc.M.f(2n, Mc.M.g(r)), Ss, sr), Cg.Cg.bail(ctx, owned)), Cg.Cg.nat_max(mra, mrr), ula || ulr, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +e1 => +e2 => +e3 => +hp => +hhd => hw2 => er => htb => hfr => her =>
    tg3n.node_s(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, A, R, cnt, Ss, mra, ula, sr, mrr, ulr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, ss, TG1A.tg1a.sh(ss, Cg.Cg.Scrut.cell{r}, scruts, e2), e1, e3, hp, hhd, hw2, er, htb, hfr, her, hF, haok, hlen, hs, hr, hPw, hw, hc, hrok, kb)

# =============================================================================
# 9a. The arms' length, the final assembly
# =============================================================================

def tg3n.ALenM(+A: List<&2, Bk.Term>, m: Maybe<&2, Cg.Cg.ArmsOut>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.ArmsOut{+Ss, _, _, _, _, _, _}}:
      {List.length(&2, Bk.Term, A) == List.length(&2, Cr.Cir.Stmt, Ss) : Nat}

def tg3n.alen_cons(+a: Bk.Term, +rest: List<&2, Bk.Term>, m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.ArmsOut>, h: tg3n.ALenM(rest, m2)) ->
  tg3n.ALenM(Con{a, rest}, Cg.Cg.arms_out.cons(m1, m2)):
  match m1 m2:
    case None{} _:
      Unit{}
    case Some{Cg.Cg.Out{_, _, _, _, _, _, _}} None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s1, _, _, _, _, _, _}} Some{Cg.Cg.ArmsOut{+Ss, _, _, _, _, _, _}}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, rest), List.length(&2, Cr.Cir.Stmt, Ss), h)

def tg3n.alen(fuel: Nat, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>,
  +next_p: Nat, +nr: Nat, A: List<&2, Bk.Term>) ->
  tg3n.ALenM(A, Cg.Cg.tres.arms(Cg.Cg.tree(fuel, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{A}))):
  match fuel A:
    case 0n _:
      Unit{}
    case 1n++f Nil{}:
      {==}
    case 1n++f Con{+a, +rest}:
      tg3n.alen_cons(a, rest, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{a})),
        Cg.Cg.tres.arms(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{rest})),
        tg3n.alen(f, ctx, env, scruts, owned, next_p, nr, rest))

def tg3n.fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  +A: List<&2, Bk.Term>, +R: Bk.Term, +cnt: U32,
  m_a: Maybe<&2, Cg.Cg.ArmsOut>, m_r: Maybe<&2, Cg.Cg.Out>,
  haa: STM.stm.AMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, A, m_a),
  hla: tg3n.ALenM(A, m_a),
  hrr: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, R, False{}, m_r),
  po: tg3n.PO<Bk.Term.Prj{body}, 0n, Nil{}, A, R, cnt>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{},
    Cg.Cg.bind_arms(m_a, ao => Cg.Cg.bind_out(m_r, or => Cg.Cg.out.nat_sw(ctx, owned, r, ao, or)))):
  match m_a:
    case None{}:
      Unit{}
    case Some{Cg.Cg.ArmsOut{+Ss, +mra, +dpa, +cfa, +uea, +ula, +hnta}}:
      match m_r:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sr, +mrr, +dpr, +cfr, +uer, +ulr, +hntr}}:
          match po:
            case tg3n.PO{+a2, +ha, +hc, hs, +hr, hPT, hPF, hw, hf}:
              +eA = Equal.trans(List<&2, Bk.Term>, A, List.reverse(&2, Bk.Term, tg3n.Push(a2, Nil{})), a2, ha, tg3n.rev_nil(a2))
              haok2 : STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, a2, Ss, mra, ula) = (%eA : STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, _, Ss, mra, ula); haa)
              +hla2 : {List.length(&2, Bk.Term, a2) == List.length(&2, Cr.Cir.Stmt, Ss) : Nat} = (%eA : {List.length(&2, Bk.Term, _) == List.length(&2, Cr.Cir.Stmt, Ss) : Nat}; hla)
              hrok = hrr
              hF2 : @+ct:Bk.Term -> @+e:List<&2, Bk.Term> -> @+q:Bk.Quan -> @+n:Nat -> @+ys:List<&2, El.Arg> -> @+hl:{El.Quan.live(q) == True{} : Bool} -> Pr.Steps(Hp.Cx.ds(x), ct, El.Term.spine(Con{El.Arg{q, Hp.V.nat(n)}, ys}, El.Term.subst(Bk.Term.Prj{body}, e, 0n))) -> Pr.Steps(Hp.Cx.ds(x), ct, tg3n.NT(a2, n, R, e, q, 0n, ys)) = +ct => +e => +q => +n => +ys => +hl => fp => hf(Hp.Cx.ds(x), ct, e, q, n, ys, hl, fp)
              hPw : tg3n.HP<a2, R, Bk.Term.Prj{body}> = tg3n.HP{hPT, hPF}
              tg3n.node(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, a2, R, cnt, Ss, mra, ula, sr, mrr, ulr, hF2, haok2, hla2, hs, hr, hPw, hw, hc, hrok, kb)

# =============================================================================
# 9. The nat switch
# =============================================================================

def tg3n.nat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +nm: Cg.Cg.NatMatch,
  +hm: {Cg.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{}) == Some{nm} : Maybe<&2, Cg.Cg.NatMatch>},
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> G3.tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, body, Some{nm}):
  match nm:
    case Cg.Cg.NatMatch{+A, +R, +cnt}:
      tg3n.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, A, R, cnt,
        Cg.Cg.tres.arms(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{A})),
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, Cg.Cg.TTask.tree{R})),
        TG2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{A}),
        tg3n.alen(f, ctx, env, scruts, owned, next_p, nr, A),
        TG2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih2, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, Cg.Cg.TTask.tree{R}),
        tg3n.peel(16n, Bk.Term.Prj{body}, 0n, Nil{}, A, R, cnt, hm), kb)
