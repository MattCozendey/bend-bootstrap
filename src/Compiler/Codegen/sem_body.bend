# compiler: the compiled bodies of the compile loop follow ST.BodyOk
# =================================================================
#
# sb.bodies.ok gives SL.sl.BodyOks for every request that the compile loop
# commits (SL.sl.reqs). Each body is the output of Cg.tree on the def's case
# tree; its proof is the tree theorem (sb.tree.top). The contexts' CtxOk needs
# the FuncOk of the requests compiled before, so the iteration is a recursion
# on the request index (sb.rk), with the earlier bodies in a Data box (SBT.Cb).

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
import ../Machine/memory/impl.bend as MeP
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./sem_loop.bend as SL
import ./sem_bail_sig.bend as BSG
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_image.bend as Img
import ./sem_tree_main.bend as STM
import ./sem_tree_go.bend as SGO
import ./sem_body_names.bend as SBN
import ./sem_wire_vm.bend as WR
import ./sem_body_hul.bend as SBH
import ./sem_body_rc.bend as SBR

# =============================================================================
# 1. Premises not proven here (one ?TODO each)
# =============================================================================

# routine premises: sem_wire_vm's proofs
def sb.inc_ss(+extra: List<&2, Cr.Cir.Func>) -> SE.IncSS(extra):
  WR.wr.inc_ssb(extra)

def sb.dec_ss(+extra: List<&2, Cr.Cir.Func>) -> SE.DecSS(extra):
  WR.wr.dec_ssb(extra)

def sb.make_ss(+extra: List<&2, Cr.Cir.Func>) -> SE.MakeSS(extra):
  WR.wr.make_ssb(extra)

# the Ref cells of the rc trie on the cells of a codegen state (coordinator decision:
# from Hp.ImgOK's snap facts, through the image agent's transfer lemma)
def sb.ref_cells(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {im == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  +st0: Cr.Cir.State,
  +hvm: {SX.sx.VmF(I.Cx.of(ds, im, first), meta, st0) == True{} : Bool}
) -> SS.RefCellsOk(I.Cx.of(ds, im, first), meta, Lg.St.cells(st0), SL.sl.rc(ds)):
  SBR.sbr.ref_cells(p, ds, im, first, meta, Lg.St.cells(st0), rd, small, ek,
    SX.sx.vm.rm(I.Cx.of(ds, im, first), meta, st0, hvm), SX.sx.vm.ic(I.Cx.of(ds, im, first), meta, st0, hvm))

# =============================================================================
# 2. Small helpers
# =============================================================================

def sb.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  ST.st.u32_eq_refl(a)

def sb.lt_zero(i: Nat, +h: {Nat.is_lt(i, 0n) == True{} : Bool}) -> Empty:
  match i:
    case 0n:
      K.bool.ff(Empty, h)
    case 1n+p:
      K.bool.ff(Empty, h)

# j < i and i < 1+f give j < f
def sb.lt_succ_trans(j: Nat, i: Nat, f: Nat,
  +hji: {Nat.is_lt(j, i) == True{} : Bool}, +hif: {Nat.is_lt(i, 1n+f) == True{} : Bool}) ->
  {Nat.is_lt(j, f) == True{} : Bool}:
  match j i f:
    case _ 0n _:
      K.bool.ff({Nat.is_lt(j, f) == True{} : Bool}, hji)
    case 0n 1n+ip 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, sb.lt_zero(ip, hif))
    case 0n 1n+ip 1n+fp:
      {==}
    case 1n+jp 1n+ip 0n:
      Empty.absurd({Nat.is_lt(1n+jp, 0n) == True{} : Bool}, sb.lt_zero(ip, hif))
    case 1n+jp 1n+ip 1n+fp:
      sb.lt_succ_trans(jp, ip, fp, hji, hif)

# get of a list at an index below its length
def sb.get_lt(-A: Data, xs: List<&2, A>, j: Nat, +r: A,
  +hget: {List.get(&2, A, xs, j) == Some{r} : Maybe<&2, A>}) ->
  {Nat.is_lt(j, List.length(&2, A, xs)) == True{} : Bool}:
  match xs j:
    case Nil{} _:
      Empty.absurd({Nat.is_lt(j, 0n) == True{} : Bool}, SL.sl.none_ne_some(A, r, hget))
    case Con{_, rest} 0n:
      {==}
    case Con{_, rest} 1n+jp:
      sb.get_lt(A, rest, jp, r, hget)

def sb.get_ge_none(-A: Data, xs: List<&2, A>, j: Nat,
  +h: {Nat.is_le(List.length(&2, A, xs), j) == True{} : Bool}) ->
  {List.get(&2, A, xs, j) == None{} : Maybe<&2, A>}:
  match xs j:
    case Nil{} _:
      {==}
    case Con{_, rest} 0n:
      K.bool.ff({List.get(&2, A, xs, 0n) == None{} : Maybe<&2, A>}, h)
    case Con{_, rest} 1n+jp:
      sb.get_ge_none(A, rest, jp, h)

def sb.get_app_l(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, j: Nat, +r: A,
  +hget: {List.get(&2, A, xs, j) == Some{r} : Maybe<&2, A>}) ->
  {List.get(&2, A, List.append(&2, A, xs, ys), j) == Some{r} : Maybe<&2, A>}:
  match xs j:
    case Nil{} _:
      Empty.absurd({List.get(&2, A, List.append(&2, A, Nil{}, ys), j) == Some{r} : Maybe<&2, A>}, SL.sl.none_ne_some(A, r, hget))
    case Con{_, rest} 0n:
      hget
    case Con{_, rest} 1n+jp:
      sb.get_app_l(A, rest, ys, jp, r, hget)

def sb.prefix.get(
  +xs: List<&2, SL.SL.Req>, +ys: List<&2, SL.SL.Req>, hp: SL.sl.IsPrefix(xs, ys), +j: Nat, +r: SL.SL.Req,
  +hget: {List.get(&2, SL.SL.Req, xs, j) == Some{r} : Maybe<&2, SL.SL.Req>}) ->
  {List.get(&2, SL.SL.Req, ys, j) == Some{r} : Maybe<&2, SL.SL.Req>}:
  (+rest, +e) = hp
  %e : {List.get(&2, SL.SL.Req, _, j) == Some{r} : Maybe<&2, SL.SL.Req>}
  sb.get_app_l(SL.SL.Req, xs, rest, j, r, hget)

def sb.u32_one_ne_zero(+e: {1 == 0 : U32}) -> Empty:
  K.bool.ff(Empty, Equal.cong(U32, Bool, z => U32.is_zero(z), 1, 0, e))

# =============================================================================
# 3. The seen trie: an unseen name has no earlier def
# =============================================================================

def SBT.SJ(+ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +dl: List<&2, Bk.Def>, +a: U32, +k: List<&2, Word(8n)>) -> Type:
  {Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>} &
    {El.Book.get(ds, k) == El.Book.get(dl, k) : Maybe<Bk.Def>} &
    {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(dl, a), k) : U32}

type SBT.SW<+n: Nat, +ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +dl: List<&2, Bk.Def>, +a: U32> is Data:
  SBT.SW.init{e1: {seen == Mc.Img.Trie.none{} : Mc.Img.Trie}, e2: {dl == ds : List<&2, Bk.Def>}, e3: {a == Mc.I.book() : U32}}
  SBT.SW.step{n0: Nat, s0: Mc.Img.Trie, k0: List<&2, Word(8n)>, T0: Bk.Term, v0: Bk.Term, o0: Bool, a0: U32,
    w: SBT.SW<n0, ds, s0, Con{Bk.Def{k0, T0, v0, o0}, dl}, a0>,
    en: {n == 1n+n0 : Nat}, es: {seen == Mc.Img.trie.add(s0, k0, 1) : Mc.Img.Trie}, ea: {a == U32.add(a0, Mc.Img.size(v0)) : U32}}

type SBT.Seen<+ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +dl: List<&2, Bk.Def>, +a: U32> is Data:
  SBT.Seen{n: Nat, w: SBT.SW<n, ds, seen, dl, a>}

def sb.seen.init(+ds: List<&2, Bk.Def>) -> SBT.Seen<ds, Mc.Img.Trie.none{}, ds, Mc.I.book()>:
  SBT.Seen{0n, SBT.SW.init{{==}, {==}, {==}}}

# a name just added to the trie is found
def sb.seen.self(+seen: Mc.Img.Trie, +k0: List<&2, Word(8n)>,
  +hn: {Mc.Img.trie.get(k0, seen) == None{} : Maybe<&2, U32>},
  +hz: {Mc.Img.trie.find(Mc.Img.trie.add(seen, k0, 1), k0) == 0 : U32}) -> Empty:
  +hs : {Mc.Img.trie.get(k0, Mc.Img.trie.add(seen, k0, 1)) == Some{1} : Maybe<&2, U32>} =
    Img.si.trie.get_add_same(k0, seen, 1, hn)
  +e1 : {Mc.Img.trie.find(Mc.Img.trie.add(seen, k0, 1), k0) == 1 : U32} =
    Equal.cong(Maybe<&2, U32>, U32, z => Mc.Img.trie.find.of(z),
      Mc.Img.trie.get(k0, Mc.Img.trie.add(seen, k0, 1)), Some{1}, hs)
  sb.u32_one_ne_zero(Equal.trans(U32, 1, Mc.Img.trie.find(Mc.Img.trie.add(seen, k0, 1), k0), 0,
    Equal.sym(U32, Mc.Img.trie.find(Mc.Img.trie.add(seen, k0, 1), k0), 1, e1), hz))

def sb.seen.prev(+seen: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +hz: {Mc.Img.trie.find(Mc.Img.trie.add(seen, k0, 1), k) == 0 : U32}) ->
  {Mc.Img.trie.find(seen, k) == 0 : U32}:
  ST.st.or_elim({Mc.Img.trie.find(seen, k) == 0 : U32},
    {k == k0 : List<&2, Word(8n)>} & {0 == 1 : U32},
    {Mc.Img.trie.find(seen, k) == 0 : U32},
    Pr.trie.find_add(seen, k0, 1, k, 0, hz),
    h => h,
    p => ST.st.pair_elim({k == k0 : List<&2, Word(8n)>}, {0 == 1 : U32}, {Mc.Img.trie.find(seen, k) == 0 : U32}, p,
      ek => e01 => Empty.absurd({Mc.Img.trie.find(seen, k) == 0 : U32},
        sb.u32_one_ne_zero(Equal.sym(U32, 0, 1, e01)))))

def sb.seen.step.ne(
  +ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool,
  +rds: List<&2, Bk.Def>, +a: U32, +k: List<&2, Word(8n)>,
  +hne: {Sd.Name.is_eq(k0, k) == False{} : Bool},
  +hg: {Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>},
  +hb: {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k0, T0, v0, o0}, rds}, k) : Maybe<Bk.Def>},
  +hr: {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k0, T0, v0, o0}, rds}, a), k) : U32}
) -> {Mc.Img.trie.get(k, Mc.Img.trie.add(seen, k0, 1)) == None{} : Maybe<&2, U32>} &
    {El.Book.get(ds, k) == El.Book.get(rds, k) : Maybe<Bk.Def>} &
    {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(rds, U32.add(a, Mc.Img.size(v0))), k) : U32}:
  +upto = U32.add(a, Mc.Img.size(v0))
  +hg1 : {Mc.Img.trie.get(k, Mc.Img.trie.add(seen, k0, 1)) == None{} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Mc.Img.trie.get(k, Mc.Img.trie.add(seen, k0, 1)), Mc.Img.trie.get(k, seen), None{},
      Img.si.trie.get_add_other(k0, k, seen, 1, hne), hg)
  +hb1 : {El.Book.get(ds, k) == El.Book.get(rds, k) : Maybe<Bk.Def>} =
    Equal.trans(Maybe<Bk.Def>, El.Book.get(ds, k), El.Book.get(Con{Bk.Def{k0, T0, v0, o0}, rds}, k), El.Book.get(rds, k),
      hb, Img.si.book_get.tail(k0, T0, v0, o0, rds, k, hne))
  +er : {Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k0, T0, v0, o0}, rds}, a), k) == Mc.Img.ref(Mc.Img.defs(rds, upto), k) : U32} =
    %Equal.sym(Bool, Sd.Name.is_eq(k0, k), False{}, hne) :
      {Mc.Img.ref.if(_, a, u => Mc.Img.ref(Mc.Img.defs(rds, upto), k)) == Mc.Img.ref(Mc.Img.defs(rds, upto), k) : U32}
    {==}
  (hg1, (hb1, Equal.trans(U32, Mc.Img.ref(SL.sl.es(ds), k), Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k0, T0, v0, o0}, rds}, a), k),
    Mc.Img.ref(Mc.Img.defs(rds, upto), k), hr, er)))


def sb.snd3(-A: Type, -B: Type, -C: Type, p: A & B & C) -> B:
  (_, q) = p
  (y, _) = q
  y

def sb.thd3(-A: Type, -B: Type, -C: Type, p: A & B & C) -> C:
  (_, q) = p
  (_, z) = q
  z

def sb.seen.step.at(
  +ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool,
  +rds: List<&2, Bk.Def>, +a: U32, +k: List<&2, Word(8n)>,
  +hz: {Mc.Img.trie.find(Mc.Img.trie.add(seen, k0, 1), k) == 0 : U32},
  +hg: {Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>},
  +hb: {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k0, T0, v0, o0}, rds}, k) : Maybe<Bk.Def>},
  +hr: {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k0, T0, v0, o0}, rds}, a), k) : U32}
) -> SBT.SJ(ds, Mc.Img.trie.add(seen, k0, 1), rds, U32.add(a, Mc.Img.size(v0)), k):
  K.bool.case(Sd.Name.is_eq(k0, k),
    {Mc.Img.trie.get(k, Mc.Img.trie.add(seen, k0, 1)) == None{} : Maybe<&2, U32>} &
    {El.Book.get(ds, k) == El.Book.get(rds, k) : Maybe<Bk.Def>} &
    {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(rds, U32.add(a, Mc.Img.size(v0))), k) : U32},
    +heq =>
      +ek : {k0 == k : List<&2, Word(8n)>} = CP.canon.name.is_eq.ok(k0, k, heq)
      +hg0 : {Mc.Img.trie.get(k0, seen) == None{} : Maybe<&2, U32>} =
        %Equal.sym(List<&2, Word(8n)>, k0, k, ek) : {Mc.Img.trie.get(_, seen) == None{} : Maybe<&2, U32>}
        hg
      +hzk0 : {Mc.Img.trie.find(Mc.Img.trie.add(seen, k0, 1), k0) == 0 : U32} =
        %Equal.sym(List<&2, Word(8n)>, k0, k, ek) : {Mc.Img.trie.find(Mc.Img.trie.add(seen, k0, 1), _) == 0 : U32}
        hz
      Empty.absurd({Mc.Img.trie.get(k, Mc.Img.trie.add(seen, k0, 1)) == None{} : Maybe<&2, U32>} &
        {El.Book.get(ds, k) == El.Book.get(rds, k) : Maybe<Bk.Def>} &
        {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(rds, U32.add(a, Mc.Img.size(v0))), k) : U32},
        sb.seen.self(seen, k0, hg0, hzk0)),
    +hne => sb.seen.step.ne(ds, seen, k0, T0, v0, o0, rds, a, k, hne,
      hg,
      hb,
      hr))

def sb.seen.step.at2(
  +ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool,
  +rds: List<&2, Bk.Def>, +a: U32, +k: List<&2, Word(8n)>,
  +hz: {Mc.Img.trie.find(Mc.Img.trie.add(seen, k0, 1), k) == 0 : U32},
  ih: {Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>} &
    {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k0, T0, v0, o0}, rds}, k) : Maybe<Bk.Def>} &
    {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k0, T0, v0, o0}, rds}, a), k) : U32}
) -> SBT.SJ(ds, Mc.Img.trie.add(seen, k0, 1), rds, U32.add(a, Mc.Img.size(v0)), k):
  match ih:
    case (hg, (hb, hr)):
      sb.seen.step.at(ds, seen, k0, T0, v0, o0, rds, a, k, hz, hg, hb, hr)

def sb.seen.z_ne_s(+n0: Nat, +e: {0n == 1n+n0 : Nat}) -> Empty:
  K.bool.ff(Empty, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+n0, 0n, Equal.sym(Nat, 0n, 1n+n0, e)))

def sb.seen.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def sb.seen.succ_inj(+p: Nat, +n0: Nat, +e: {1n+p == 1n+n0 : Nat}) -> {n0 == p : Nat}:
  Equal.sym(Nat, p, n0, Equal.cong(Nat, Nat, z => sb.seen.pred(z), 1n+p, 1n+n0, e))

def sb.seen.init.at(+ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +dl: List<&2, Bk.Def>, +a: U32, +k: List<&2, Word(8n)>,
  +e1: {seen == Mc.Img.Trie.none{} : Mc.Img.Trie}, +e2: {dl == ds : List<&2, Bk.Def>}, +e3: {a == Mc.I.book() : U32}) -> SBT.SJ(ds, seen, dl, a, k):
  r0 : SBT.SJ(ds, Mc.Img.Trie.none{}, ds, Mc.I.book(), k) = ({==}, ({==}, {==}))
  r1 : SBT.SJ(ds, seen, ds, Mc.I.book(), k) = (%Equal.sym(Mc.Img.Trie, seen, Mc.Img.Trie.none{}, e1) : SBT.SJ(ds, _, ds, Mc.I.book(), k); r0)
  r2 : SBT.SJ(ds, seen, dl, Mc.I.book(), k) = (%Equal.sym(List<&2, Bk.Def>, dl, ds, e2) : SBT.SJ(ds, seen, _, Mc.I.book(), k); r1)
  (%Equal.sym(U32, a, Mc.I.book(), e3) : SBT.SJ(ds, seen, dl, _, k); r2)

def sb.seen.w.at(+n: Nat, +ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +dl: List<&2, Bk.Def>, +a: U32, +w: SBT.SW<n, ds, seen, dl, a>,
  +k: List<&2, Word(8n)>, +hz: {Mc.Img.trie.find(seen, k) == 0 : U32}) -> SBT.SJ(ds, seen, dl, a, k):
  match n:
    case 0n:
      match w:
        case SBT.SW.init{+e1, +e2, +e3}:
          sb.seen.init.at(ds, seen, dl, a, k, e1, e2, e3)
        case SBT.SW.step{+n0, _, _, _, _, _, _, _, +en, _, _}:
          Empty.absurd(SBT.SJ(ds, seen, dl, a, k), sb.seen.z_ne_s(n0, en))
    case 1n+p:
      match w:
        case SBT.SW.init{+e1, +e2, +e3}:
          sb.seen.init.at(ds, seen, dl, a, k, e1, e2, e3)
        case SBT.SW.step{+n0, +s0, +k0, +T0, +v0, +o0, +a0, +w0, +en, +es, +ea}:
          +d0 : List<&2, Bk.Def> = Con{Bk.Def{k0, T0, v0, o0}, dl}
          +w1 : SBT.SW<p, ds, s0, d0, a0> = (%sb.seen.succ_inj(p, n0, en) : SBT.SW<_, ds, s0, d0, a0>; w0)
          +hz1 : {Mc.Img.trie.find(Mc.Img.trie.add(s0, k0, 1), k) == 0 : U32} =
            (%es : {Mc.Img.trie.find(_, k) == 0 : U32}; hz)
          r : SBT.SJ(ds, Mc.Img.trie.add(s0, k0, 1), dl, U32.add(a0, Mc.Img.size(v0)), k) =
            sb.seen.step.at2(ds, s0, k0, T0, v0, o0, dl, a0, k, hz1,
              sb.seen.w.at(p, ds, s0, d0, a0, w1, k, sb.seen.prev(s0, k0, k, hz1)))
          r2 : SBT.SJ(ds, seen, dl, U32.add(a0, Mc.Img.size(v0)), k) =
            (%Equal.sym(Mc.Img.Trie, seen, Mc.Img.trie.add(s0, k0, 1), es) : SBT.SJ(ds, _, dl, U32.add(a0, Mc.Img.size(v0)), k); r)
          (%Equal.sym(U32, a, U32.add(a0, Mc.Img.size(v0)), ea) : SBT.SJ(ds, seen, dl, _, k); r2)

def sb.seen.at(+ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +dl: List<&2, Bk.Def>, +a: U32, +hs: SBT.Seen<ds, seen, dl, a>,
  +k: List<&2, Word(8n)>, +hz: {Mc.Img.trie.find(seen, k) == 0 : U32}) -> SBT.SJ(ds, seen, dl, a, k):
  match hs:
    case SBT.Seen{+n, +w}:
      sb.seen.w.at(n, ds, seen, dl, a, w, k, hz)

def sb.seen.step(
  +ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool,
  +rds: List<&2, Bk.Def>, +a: U32,
  +hs: SBT.Seen<ds, seen, Con{Bk.Def{k0, T0, v0, o0}, rds}, a>
) -> SBT.Seen<ds, Mc.Img.trie.add(seen, k0, 1), rds, U32.add(a, Mc.Img.size(v0))>:
  match hs:
    case SBT.Seen{+n, +w}:
      SBT.Seen{1n+n, SBT.SW.step{n, seen, k0, T0, v0, o0, a, w, {==}, {==}, {==}}}

# =============================================================================
# 4. The cg trie facts stay true when the request list grows
# =============================================================================

def sb.facts.ext(
  +xs: List<&2, SL.SL.Req>, +ys: List<&2, SL.SL.Req>, +hp: SL.sl.IsPrefix(xs, ys),
  +k: List<&2, Word(8n)>, +info: U32, +r: SL.SL.Req, hf: SL.sl.Facts(xs, k, info, r)
) -> SL.sl.Facts(ys, k, info, r):
  (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, +a8))))))) = hf
  (a1, (a2, (a3, (a4, (a5, (a6, (sb.prefix.get(xs, ys, hp, U32.to_nat(U32.sub(SL.sl.req.cid(r), 1)), r, a7), a8)))))))

def sb.ed.ext.of(
  z: Bool, +xs: List<&2, SL.SL.Req>, +ys: List<&2, SL.SL.Req>, +hp: SL.sl.IsPrefix(xs, ys),
  +k: List<&2, Word(8n)>, +info: U32, hd: SL.sl.EntryData.of(z, xs, k, info)
) -> SL.sl.EntryData.of(z, ys, k, info):
  match z:
    case True{}:
      hd
    case False{}:
      (+r, +hf) = hd
      (r, sb.facts.ext(xs, ys, hp, k, info, r, hf))

def sb.edp(+xs: List<&2, SL.SL.Req>) -> List<&2, Word(8n)> -> U32 -> Data:
  k => info => SL.sl.EntryData(xs, k, info)

def sb.bucket.ext(
  +xs: List<&2, SL.SL.Req>, +ys: List<&2, SL.SL.Req>, +hp: SL.sl.IsPrefix(xs, ys),
  es: List<&2, Mc.Img.Entry>,
  h: SL.sl.bucket.allk(sb.edp(xs), es)
) -> SL.sl.bucket.allk(sb.edp(ys), es):
  match es:
    case Nil{}:
      Unit{}
    case Con{Mc.Img.Entry{+k, +v}, rest}:
      (+h1, +h2) = h
      (sb.ed.ext.of(U32.is_zero(v), xs, ys, hp, k, v, h1), sb.bucket.ext(xs, ys, hp, rest, h2))

def sb.trie.ext(
  +xs: List<&2, SL.SL.Req>, +ys: List<&2, SL.SL.Req>, +hp: SL.sl.IsPrefix(xs, ys),
  t: Mc.Img.Trie,
  h: SL.sl.trie.allk(k => info => SL.sl.EntryData(xs, k, info), t)
) -> SL.sl.trie.allk(k => info => SL.sl.EntryData(ys, k, info), t):
  match t:
    case Mc.Img.Trie.none{}:
      Unit{}
    case Mc.Img.Trie.leaf{es}:
      sb.bucket.ext(xs, ys, hp, es, h)
    case Mc.Img.Trie.node{+c0, +c1, +c2, +c3}:
      (+h0, (+h1, (+h2, +h3))) = h
      (sb.trie.ext(xs, ys, hp, c0, h0), (sb.trie.ext(xs, ys, hp, c1, h1),
        (sb.trie.ext(xs, ys, hp, c2, h2), sb.trie.ext(xs, ys, hp, c3, h3))))

def sb.accsem.ext(
  +xs: List<&2, SL.SL.Req>, +ys: List<&2, SL.SL.Req>, +hp: SL.sl.IsPrefix(xs, ys),
  acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.SL.Req>, h: SL.SL.AccSem(xs, acc, reqs)
) -> SL.SL.AccSem(ys, acc, reqs):
  match acc:
    case Cg.Cg.LoopAcc{+cid, _, _, +cg, _, +funcs, +frs}:
      (+h1, (+h2, +h3)) = h
      (h1, (h2, sb.trie.ext(xs, ys, hp, cg, h3)))

# =============================================================================
# 5. One step of the compile loop: no new request, or the facts of the new one
# =============================================================================

type SBT.Com<+k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +reqs: List<&2, SL.SL.Req>, +reqs1: List<&2, SL.SL.Req>> is Data:
  SBT.Com{ar: Nat, qm: U32, dp: U32, cf: Bool, ue: Bool, ul: Bool, hnt: Bool, body: Cr.Cir.Stmt, mr: Nat,
    hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
    htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, Cg.Cg.Ctx{k, at, Cg.Cg.pack_meta(cid, ar, qm), ar, qm, ids, refs, rc, meta, consts, cg},
      Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})) ==
      Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}} : Maybe<&2, Cg.Cg.Out>},
    hnd: {Mc.Img.trie.find(seen, k) == 0 : U32},
    hlt: {U32.is_lt(cid, 8000) == True{} : Bool},
    htk: {Cg.Cg.takes_term(v) == True{} : Bool},
    ereq: {reqs1 == List.append(&2, SL.SL.Req, reqs,
      Con{SL.SL.Req{cid, k, ar, Cg.Cg.info.qmask(Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)), ul, body, mr}, Nil{}})
      : List<&2, SL.SL.Req>}}

def sb.com.commit(ok: Bool, +r: SL.SL.Req, +reqs: List<&2, SL.SL.Req>) ->
  Or({SL.sl.collect.commit(ok, r, reqs) == reqs : List<&2, SL.SL.Req>},
     {SL.sl.collect.commit(ok, r, reqs) == List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}) : List<&2, SL.SL.Req>}):
  match ok:
    case False{}:
      Inl{{==}}
    case True{}:
      Inr{{==}}

def sb.com.built(
  res: Maybe<&2, Cg.Cg.Out>, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +frs: List<&2, Nat>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +ar: Nat, +qm: U32, +reqs: List<&2, SL.SL.Req>,
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +hnd: {Mc.Img.trie.find(seen, k) == 0 : U32},
  +hlt: {U32.is_lt(cid, 8000) == True{} : Bool},
  +htk: {Cg.Cg.takes_term(v) == True{} : Bool},
  +htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, Cg.Cg.Ctx{k, at, Cg.Cg.pack_meta(cid, ar, qm), ar, qm, ids, refs, rc, meta, consts, cg},
      Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})) == res : Maybe<&2, Cg.Cg.Out>}
) -> Or({SL.sl.collect.built(res, k, ar, qm, cid, bud, frs, reqs) == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen, cg, meta, reqs, SL.sl.collect.built(res, k, ar, qm, cid, bud, frs, reqs)>):
  match res:
    case None{}:
      Inl{{==}}
    case Some{Cg.Cg.Out{+body, +mr, +dp, +cf, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +r : SL.SL.Req = SL.SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}
      +nf = Cg.Cg.frames.def(wrapped, frs, Nat.sub(U32.to_nat(cid), 1n))
      ST.st.or_elim({SL.sl.collect.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()), r, reqs) == reqs : List<&2, SL.SL.Req>},
        {SL.sl.collect.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()), r, reqs) == List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}) : List<&2, SL.SL.Req>},
        Or({SL.sl.collect.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()), r, reqs) == reqs : List<&2, SL.SL.Req>},
          SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen, cg, meta, reqs, SL.sl.collect.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()), r, reqs)>),
        sb.com.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()), r, reqs),
        e => Inl{e},
        e => Inr{SBT.Com{ar, qm, dp, cf, ue, ul, hnt, body, mr, hsig, htree, hnd, hlt, htk, e}})

def sb.com.sig(
  sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen0: Mc.Img.Trie, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>, +reqs: List<&2, SL.SL.Req>,
  +hsr: {Cg.Cg.sig.go(v, 0n, 0n, 0) == sr : Cg.Cg.SigRes},
  +hnd: {Mc.Img.trie.find(seen0, k) == 0 : U32},
  +hlt: {U32.is_lt(cid, 8000) == True{} : Bool},
  +htk: {Cg.Cg.takes_term(v) == True{} : Bool}
) -> Or({SL.sl.collect.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, reqs) == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen0, cg, meta, reqs,
          SL.sl.collect.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, reqs)>):
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      sb.com.built(Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, v, at, ids, refs, rc, consts, cid, bud, frs, seen0, cg, meta, ar, qm, reqs, hsr, hnd, hlt, htk, {==})
    case Cg.Cg.SigRes.bad{}:
      Inl{{==}}
    case Cg.Cg.SigRes.any{}:
      Inl{{==}}

def sb.com.if(
  b_pre: Bool, b_lt: Bool, b_post: Bool, +X: Bool, +Y: Bool,
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen0: Mc.Img.Trie, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>, +reqs: List<&2, SL.SL.Req>,
  +e_pre: {((Bool.not(U32.is_ne(Mc.Img.trie.find(seen0, k), 0)) && X) && Y) == b_pre : Bool},
  +e_lt: {U32.is_lt(cid, 8000) == b_lt : Bool},
  +e_post: {Cg.Cg.takes_term(v) == b_post : Bool}
) -> Or({SL.sl.collect.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, reqs) == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen0, cg, meta, reqs,
          SL.sl.collect.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, reqs)>):
  match b_pre b_lt b_post:
    case True{} True{} True{}:
      +h1 = K.bool.and_l(Bool.not(U32.is_ne(Mc.Img.trie.find(seen0, k), 0)) && X, Y, e_pre)
      +h2 = K.bool.and_l(Bool.not(U32.is_ne(Mc.Img.trie.find(seen0, k), 0)), X, h1)
      +h3 = K.bool.not_t(U32.is_ne(Mc.Img.trie.find(seen0, k), 0), h2)
      +hnd = Img.si.not_ne_zero(Mc.Img.trie.find(seen0, k), h3)
      sb.com.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen0, seen, cg, meta, funcs, frs, reqs,
        {==}, hnd, e_lt, e_post)
    case False{} _ _:
      Inl{{==}}
    case True{} False{} _:
      Inl{{==}}
    case True{} True{} False{}:
      Inl{{==}}

def sb.com.def(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>, +reqs: List<&2, SL.SL.Req>
) -> Or({SL.sl.collect.def(k, v, at, sz, ids, refs, rc, consts, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs}, reqs) == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen, cg, meta, reqs,
          SL.sl.collect.def(k, v, at, sz, ids, refs, rc, consts, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs}, reqs)>):
  +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
  +seen1 = Mc.Img.trie.add(seen, k, 1)
  +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
  +b_pre = Bool.not(is_dup) && Bool.not(is_prim) && U32.is_le(sz, 640)
  +b_lt = U32.is_lt(cid, 8000)
  +b_post = Cg.Cg.takes_term(v)
  sb.com.if(b_pre, b_lt, b_post, Bool.not(is_prim), U32.is_le(sz, 640), k, v, at, ids, refs, rc, consts,
    cid, bud, seen, seen1, cg, meta, funcs, frs, reqs, {==}, {==}, {==})

# the seen trie after one step
def sb.acc.seen(a: Cg.Cg.LoopAcc) -> Mc.Img.Trie:
  match a:
    case Cg.Cg.LoopAcc{_, _, seen, _, _, _, frs}:
      seen

def sb.seen.commit(
  ok: Bool, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +k: List<&2, Word(8n)>, +info: U32, +smeta: U32, +fn: Cr.Cir.Func, +ar: Nat
, +nf: Nat) -> {sb.acc.seen(Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, frs, k, info, smeta, fn, ar, nf)) == seen : Mc.Img.Trie}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def sb.seen.built(
  res: Maybe<&2, Cg.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +smeta: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>
, +frs: List<&2, Nat>) -> {sb.acc.seen(Cg.Cg.compile_def.built(res, k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs)) == seen : Mc.Img.Trie}:
  match res:
    case None{}:
      {==}
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), wrapped,
        [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +nf = Cg.Cg.frames.def(wrapped, frs, Nat.sub(U32.to_nat(cid), 1n))
      sb.seen.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()), cid, bud, bud1, seen, cg, meta, funcs, frs, k, info, smeta, fn, ar, nf)

def sb.seen.sig(
  sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>
, +frs: List<&2, Nat>) -> {sb.acc.seen(Cg.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)) == seen : Mc.Img.Trie}:
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      sb.seen.built(Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs)
    case Cg.Cg.SigRes.bad{}:
      {==}
    case Cg.Cg.SigRes.any{}:
      {==}

def sb.seen.if(
  ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>
, +frs: List<&2, Nat>) -> {sb.acc.seen(Cg.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)) == seen : Mc.Img.Trie}:
  match ok:
    case False{}:
      {==}
    case True{}:
      sb.seen.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)

def sb.seen.def(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>
, +frs: List<&2, Nat>) -> {sb.acc.seen(Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs})) ==
      Mc.Img.trie.add(seen, k, 1) : Mc.Img.Trie}:
  +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
  +seen1 = Mc.Img.trie.add(seen, k, 1)
  +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
  +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
  sb.seen.if(Bool.not(is_dup) && Bool.not(is_prim) && ok_size && Cg.Cg.takes_term(v),
    k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs)

# =============================================================================
# 6. The origin of a request: the def, the loop state and the facts it was made from
# =============================================================================

type SBT.O<+ds: List<&2, Bk.Def>, +i: Nat, +r: SL.SL.Req> is Data:
  SBT.O{k: List<&2, Word(8n)>, T: Bk.Term, o: Bool, v: Bk.Term, at: U32,
    cid: U32, bud: U32, seen: Mc.Img.Trie, cg: Mc.Img.Trie, meta: Mc.Img.Trie, funcs: List<&2, Cg.Cg.Compiled>,
    frs: List<&2, Nat>, reqs: List<&2, SL.SL.Req>,
    ar: Nat, qm: U32, dp: U32, cf: Bool, ue: Bool, ul: Bool, hnt: Bool, body: Cr.Cir.Stmt, mr: Nat,
    er: {r == SL.SL.Req{cid, k, ar, Cg.Cg.info.qmask(Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)), ul, body, mr} : SL.SL.Req},
    elen: {List.length(&2, SL.SL.Req, reqs) == i : Nat},
    hp: SL.sl.IsPrefix(List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}), SL.sl.reqs(ds)),
    hacc: SL.SL.AccSem(reqs, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs}, reqs),
    hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
    htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, Cg.Cg.Ctx{k, at, Cg.Cg.pack_meta(cid, ar, qm), ar, qm,
        SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds), meta, SL.sl.consts(ds), cg},
      Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})) ==
      Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}} : Maybe<&2, Cg.Cg.Out>},
    hlt: {U32.is_lt(cid, 8000) == True{} : Bool},
    htk: {Cg.Cg.takes_term(v) == True{} : Bool},
    hdef: {El.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
    href: {Mc.Img.ref(SL.sl.es(ds), k) == at : U32},
    hml: Img.SI.MetaLow(SL.sl.prims(ds), meta)}

def sb.le_zero(i: Nat) -> {Nat.is_le(0n, i) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+ip:
      {==}

def sb.le_add1(n: Nat, i: Nat, +hle: {Nat.is_le(n, i) == True{} : Bool}, +hne: {Nat.is_eq(n, i) == False{} : Bool}) ->
  {Nat.is_le(Nat.add(n, 1n), i) == True{} : Bool}:
  match n i:
    case 0n 0n:
      K.bool.tf({Nat.is_le(Nat.add(0n, 1n), 0n) == True{} : Bool}, hne)
    case 0n 1n+ip:
      sb.le_zero(ip)
    case 1n+np 0n:
      K.bool.ff({Nat.is_le(Nat.add(1n+np, 1n), 0n) == True{} : Bool}, hle)
    case 1n+np 1n+ip:
      sb.le_add1(np, ip, hle, hne)

def sb.com.step(
  +ds: List<&2, Bk.Def>, +i: Nat, +r: SL.SL.Req,
  +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +rds: List<&2, Bk.Def>, +a: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +reqs: List<&2, SL.SL.Req>, +reqs1: List<&2, SL.SL.Req>,
  c: SBT.Com<k, v, a, SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds), SL.sl.consts(ds), cid, seen, cg, meta, reqs, reqs1>,
  +hacc: SL.SL.AccSem(reqs, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs}, reqs),
  +hseen: SBT.Seen<ds, seen, Con{Bk.Def{k, T, v, o}, rds}, a>,
  +hml: Img.SI.MetaLow(SL.sl.prims(ds), meta),
  +hfp: SL.sl.IsPrefix(reqs1, SL.sl.reqs(ds)),
  +hget: {List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i) == Some{r} : Maybe<&2, SL.SL.Req>},
  +hle: {Nat.is_le(List.length(&2, SL.SL.Req, reqs), i) == True{} : Bool},
  rec: @+hle1:{Nat.is_le(List.length(&2, SL.SL.Req, reqs1), i) == True{} : Bool} -> SBT.O<ds, i, r>
) -> SBT.O<ds, i, r>:
  match c:
    case SBT.Com{+ar, +qm, +dp, +cf, +ue, +ul, +hnt, +body, +mr, +hsig, +htree, +hnd, +hlt, +htk, +ereq}:
      +R : SL.SL.Req = SL.SL.Req{cid, k, ar, Cg.Cg.info.qmask(Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)), ul, body, mr}
      +eLen : {Nat.add(List.length(&2, SL.SL.Req, reqs), 1n) == List.length(&2, SL.SL.Req, reqs1) : Nat} =
        %Equal.sym(List<&2, SL.SL.Req>, reqs1, List.append(&2, SL.SL.Req, reqs, Con{R, Nil{}}), ereq) :
          {Nat.add(List.length(&2, SL.SL.Req, reqs), 1n) == List.length(&2, SL.SL.Req, _) : Nat}
        Equal.sym(Nat, List.length(&2, SL.SL.Req, List.append(&2, SL.SL.Req, reqs, Con{R, Nil{}})),
          Nat.add(List.length(&2, SL.SL.Req, reqs), 1n), SL.sl.len_app(SL.SL.Req, reqs, Con{R, Nil{}}))
      K.bool.case(Nat.is_eq(List.length(&2, SL.SL.Req, reqs), i), SBT.O<ds, i, r>,
        +ht =>
          +ei : {List.length(&2, SL.SL.Req, reqs) == i : Nat} = K.nat.is_eq_ok(List.length(&2, SL.SL.Req, reqs), i, ht)
          +hpR : SL.sl.IsPrefix(List.append(&2, SL.SL.Req, reqs, Con{R, Nil{}}), SL.sl.reqs(ds)) =
            %ereq : SL.sl.IsPrefix(_, SL.sl.reqs(ds))
            hfp
          +hgR = SL.sl.get_new(SL.sl.reqs(ds), reqs, R, i, Equal.sym(Nat, List.length(&2, SL.SL.Req, reqs), i, ei), hpR)
          +erR : {r == R : SL.SL.Req} = SL.sl.some.inj(SL.SL.Req, r, R,
            Equal.trans(Maybe<&2, SL.SL.Req>, Some{r}, List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i), Some{R},
              Equal.sym(Maybe<&2, SL.SL.Req>, List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i), Some{r}, hget), hgR))
          +hpr : SL.sl.IsPrefix(List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}), SL.sl.reqs(ds)) =
            %Equal.sym(SL.SL.Req, r, R, erR) : SL.sl.IsPrefix(List.append(&2, SL.SL.Req, reqs, Con{_, Nil{}}), SL.sl.reqs(ds))
            hpR
          +hbk = sb.snd3({Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>},
            {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k, T, v, o}, rds}, k) : Maybe<Bk.Def>},
            {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k, T, v, o}, rds}, a), k) : U32},
            sb.seen.at(ds, seen, Con{Bk.Def{k, T, v, o}, rds}, a, hseen, k, hnd))
          +hrf = sb.thd3({Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>},
            {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k, T, v, o}, rds}, k) : Maybe<Bk.Def>},
            {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k, T, v, o}, rds}, a), k) : U32},
            sb.seen.at(ds, seen, Con{Bk.Def{k, T, v, o}, rds}, a, hseen, k, hnd))
          +hdef : {El.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>} =
            Equal.trans(Maybe<Bk.Def>, El.Book.get(ds, k), El.Book.get(Con{Bk.Def{k, T, v, o}, rds}, k), Some{Bk.Def{k, T, v, o}},
              hbk, Img.si.book_get.head(k, T, v, o, rds, k, IP.st.tr.name.eq.refl(k)))
          +upto = U32.add(a, Mc.Img.size(v))
          +er2 : {Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k, T, v, o}, rds}, a), k) == a : U32} =
            %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, IP.st.tr.name.eq.refl(k)) :
              {Mc.Img.ref.if(_, a, u => Mc.Img.ref(Mc.Img.defs(rds, upto), k)) == a : U32}
            {==}
          +href : {Mc.Img.ref(SL.sl.es(ds), k) == a : U32} =
            Equal.trans(U32, Mc.Img.ref(SL.sl.es(ds), k), Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k, T, v, o}, rds}, a), k), a, hrf, er2)
          SBT.O{k, T, o, v, a, cid, bud, seen, cg, meta, funcs, frs, reqs, ar, qm, dp, cf, ue, ul, hnt, body, mr,
            erR, ei, hpr, hacc, hsig, htree, hlt, htk, hdef, href, hml},
        +hf =>
          rec(%eLen : {Nat.is_le(_, i) == True{} : Bool}; sb.le_add1(List.length(&2, SL.SL.Req, reqs), i, hle, hf)))

def sb.find(
  dl: List<&2, Bk.Def>, +a: U32, +ds: List<&2, Bk.Def>, +acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.SL.Req>,
  +i: Nat, +r: SL.SL.Req,
  +hacc: SL.SL.AccSem(reqs, acc, reqs),
  +hseen: SBT.Seen<ds, sb.acc.seen(acc), dl, a>,
  +hml: Img.SI.MetaLow(SL.sl.prims(ds), Img.SI.acc.meta(acc)),
  +hfin: {SL.sl.collect.fwd(dl, Mc.Img.defs(dl, a), SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds), SL.sl.consts(ds), acc, reqs) ==
          SL.sl.reqs(ds) : List<&2, SL.SL.Req>},
  +hget: {List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i) == Some{r} : Maybe<&2, SL.SL.Req>},
  +hle: {Nat.is_le(List.length(&2, SL.SL.Req, reqs), i) == True{} : Bool}
) -> SBT.O<ds, i, r>:
  match dl acc:
    case Nil{} _:
      +h0 = sb.get_ge_none(SL.SL.Req, reqs, i, hle)
      +h1 : {List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i) == None{} : Maybe<&2, SL.SL.Req>} =
        %hfin : {List.get(&2, SL.SL.Req, _, i) == None{} : Maybe<&2, SL.SL.Req>}
        h0
      Empty.absurd(SBT.O<ds, i, r>, SL.sl.none_ne_some(SL.SL.Req, r,
        Equal.trans(Maybe<&2, SL.SL.Req>, None{}, List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i), Some{r},
          Equal.sym(Maybe<&2, SL.SL.Req>, List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i), None{}, h1), hget)))
    case Con{Bk.Def{+k, +T, +v, +o}, +rds} Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs, +frs}:
      +ids = SL.sl.ids(ds)
      +refs = SL.sl.refs(ds)
      +rc = SL.sl.rc(ds)
      +consts = SL.sl.consts(ds)
      +upto = U32.add(a, Mc.Img.size(v))
      +sz = U32.sub(upto, a)
      +acc0 : Cg.Cg.LoopAcc = Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs}
      +acc1 = Cg.Cg.compile_def(k, v, a, sz, ids, refs, rc, consts, acc0)
      +reqs1 = SL.sl.collect.def(k, v, a, sz, ids, refs, rc, consts, acc0, reqs)
      +hpre1 = SL.sl.collect.def.prefix(k, v, a, sz, ids, refs, rc, consts, acc0, reqs)
      +hacc1 : SL.SL.AccSem(reqs1, acc1, reqs1) =
        SL.sl.compile_def.ok(k, v, a, sz, ids, refs, rc, consts, acc0, reqs, reqs1,
          sb.accsem.ext(reqs, reqs1, hpre1, acc0, reqs, hacc), SL.sl.prefix.refl(reqs1))
      +hseen1 : SBT.Seen<ds, sb.acc.seen(acc1), rds, upto> =
        %Equal.sym(Mc.Img.Trie, sb.acc.seen(acc1), Mc.Img.trie.add(seen, k, 1),
          sb.seen.def(k, v, a, sz, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)) :
          SBT.Seen<ds, _, rds, upto>
        sb.seen.step(ds, seen, k, T, v, o, rds, a, hseen)
      +hml1 = Img.SI.meta_low.step(ds, SL.sl.prims(ds), k, v, a, sz, ids, refs, rc, consts, acc0, hml)
      +hfp : SL.sl.IsPrefix(reqs1, SL.sl.reqs(ds)) =
        %hfin : SL.sl.IsPrefix(reqs1, _)
        SL.sl.collect.fwd.prefix(rds, Mc.Img.defs(rds, upto), ids, refs, rc, consts, acc1, reqs1)
      ST.st.or_elim({reqs1 == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, a, ids, refs, rc, consts, cid, seen, cg, meta, reqs, reqs1>,
        SBT.O<ds, i, r>,
        sb.com.def(k, v, a, sz, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, reqs),
        e0 =>
          sb.find(rds, upto, ds, acc1, reqs1, i, r, hacc1, hseen1, hml1, hfin, hget,
            (%Equal.sym(List<&2, SL.SL.Req>, reqs1, reqs, e0) : {Nat.is_le(List.length(&2, SL.SL.Req, _), i) == True{} : Bool}; hle)),
        c => sb.com.step(ds, i, r, k, T, v, o, rds, a, cid, bud, seen, cg, meta, funcs, frs, reqs, reqs1, c,
          hacc, hseen, hml, hfp, hget, hle,
          +hle1 => sb.find(rds, upto, ds, acc1, reqs1, i, r, hacc1, hseen1, hml1, hfin, hget, hle1)))

def sb.origin(+ds: List<&2, Bk.Def>, +i: Nat, +r: SL.SL.Req,
  +hget: {List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i) == Some{r} : Maybe<&2, SL.SL.Req>}) -> SBT.O<ds, i, r>:
  sb.find(ds, Mc.I.book(), ds, SL.sl.init(ds), Nil{}, i, r, SL.sl.init.sem(ds), sb.seen.init(ds),
    (%Equal.sym(Mc.Img.Trie, Hp.CgMeta.prims(ds), Mc.Img.prims(ds, Hp.CgMeta.refs(ds)), Hp.CgMeta.prims.eq(ds)) :
      Img.SI.MetaLow(_, _); Img.SI.meta_low.init(ds, Hp.CgMeta.refs(ds))), {==}, hget, sb.le_zero(i))

# =============================================================================
# 7. The context of a request is CtxOk
# =============================================================================

# boxes: the bodies of the requests before index i, and the BodyOk of one request
type SBT.Cb<+ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie, +i: Nat> is Type:
  SBT.Cb{fn: @+j:Nat -> @+r:SL.SL.Req ->
    @+hg:{List.get(&2, SL.SL.Req, SL.sl.reqs(ds), j) == Some{r} : Maybe<&2, SL.SL.Req>} ->
    @+hl:{Nat.is_lt(j, i) == True{} : Bool} ->
    SL.sl.BodyOk(I.Cx.of(ds, im, first), meta, SL.sl.extra(ds), r)}

def sb.cgh_img(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {SS.ImgOK(x, meta, Lg.St.cells(st)) == True{} : Bool}:
  +c1 = SS.Room(x, meta, nregs, st, L)
  +c2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +c3 = Hp.Clo(x, st, L)
  +c4 = SS.Rts(rs, x, meta, st)
  +c5 = SS.Frs(fs, x, meta, st, sp)
  +c6 = SS.Chs([], x, meta, st)
  +c7 = SS.Cov(x, st, L, rs, sp, fs, [])
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +g1 = K.bool.and_l(c1, c2, g2)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), g1)
  +f1 = SS.ImgOK(x, meta, Lg.St.cells(st))
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix)
  +h8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, h9)
  +h7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, h8)
  +h6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, h7)
  +h5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, h6)
  +h4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, h5)
  +h3 = K.bool.and_l(f1 && f2 && f3, f4, h4)
  +h2 = K.bool.and_l(f1 && f2, f3, h3)
  K.bool.and_l(f1, f2, h2)

def sb.prims_meta(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, hml: Img.SI.MetaLow(SL.sl.prims(ds), meta)) ->
  SS.PrimsMetaOk(ds, meta):
  +k => +hnz =>
    +e : {U32.and(Mc.Img.trie.find(meta, k), 255) == Mc.Img.trie.find(SL.sl.prims(ds), k) : U32} =
      Img.si.metalow.at(SL.sl.prims(ds), meta, hml, k)
    +hnz2 : {U32.is_ne(Mc.Img.trie.find(SL.sl.prims(ds), k), 0) == True{} : Bool} =
      (%e : {U32.is_ne(_, 0) == True{} : Bool}; hnz)
    %Equal.sym(U32, U32.and(Mc.Img.trie.find(meta, k), 255), Mc.Img.trie.find(SL.sl.prims(ds), k), e) : Pr.PrimOk(ds, k, _)
    # sl.prims at the right side only, so that no check hashes the prim names twice
    +esl : {Hp.CgMeta.prims(ds) == SL.sl.prims(ds) : Mc.Img.Trie} = {==}
    +hp : {Mc.Img.trie.find(Mc.Img.prims(ds, Hp.CgMeta.refs(ds)), k) == Mc.Img.trie.find(SL.sl.prims(ds), k) : U32} =
      (%esl : {Mc.Img.trie.find(Mc.Img.prims(ds, Hp.CgMeta.refs(ds)), k) == Mc.Img.trie.find(_, k) : U32};
       Equal.cong(Mc.Img.Trie, U32, t => Mc.Img.trie.find(t, k), Mc.Img.prims(ds, Hp.CgMeta.refs(ds)), Hp.CgMeta.prims(ds),
         Equal.sym(Mc.Img.Trie, Hp.CgMeta.prims(ds), Mc.Img.prims(ds, Hp.CgMeta.refs(ds)), Hp.CgMeta.prims.eq(ds))))
    Pr.prims.body_ok(ds, Hp.CgMeta.refs(ds), k, Mc.Img.trie.find(SL.sl.prims(ds), k), hp,
      Img.si.u32.ne_to_nz(Mc.Img.trie.find(SL.sl.prims(ds), k), hnz2))

def sb.efs.of(+reqsF: List<&2, SL.SL.Req>, accF: Cg.Cg.LoopAcc, hacc: SL.SL.AccSem(reqsF, accF, reqsF)) ->
  {List.reverse(&2, Cg.Cg.Compiled, SL.sl.acc.funcs(accF)) == SL.sl.comps(reqsF) : List<&2, Cg.Cg.Compiled>}:
  match accF:
    case Cg.Cg.LoopAcc{+cid, _, _, +cg, _, +funcs, +frs}:
      (+hcid, (+hfuncs, +hcg)) = hacc
      Equal.trans(List<&2, Cg.Cg.Compiled>,
        List.reverse(&2, Cg.Cg.Compiled, funcs),
        List.reverse(&2, Cg.Cg.Compiled, List.reverse(&2, Cg.Cg.Compiled, SL.sl.comps(reqsF))),
        SL.sl.comps(reqsF),
        Equal.cong(List<&2, Cg.Cg.Compiled>, List<&2, Cg.Cg.Compiled>, z => List.reverse(&2, Cg.Cg.Compiled, z),
          funcs, List.reverse(&2, Cg.Cg.Compiled, SL.sl.comps(reqsF)), hfuncs),
        SL.sl.rev_rev(Cg.Cg.Compiled, SL.sl.comps(reqsF)))

def sb.efs(+ds: List<&2, Bk.Def>) -> {SL.sl.fs(ds) == SL.sl.comps(SL.sl.reqs(ds)) : List<&2, Cg.Cg.Compiled>}:
  +hres = SL.sl.defs.ok(ds, SL.sl.es(ds), SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds), SL.sl.consts(ds),
    SL.sl.init(ds), Nil{}, SL.sl.init.sem(ds))
  sb.efs.of(SL.sl.reqs(ds), SL.sl.acc(ds), hres)

def sb.perkey.f(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +fs: List<&2, Cg.Cg.Compiled>, +cg: Mc.Img.Trie,
  +finalReqs: List<&2, SL.SL.Req>,
  +efs: {fs == SL.sl.comps(finalReqs) : List<&2, Cg.Cg.Compiled>},
    +k: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32, +info: U32,
  +eid_cid: {cid == Cg.Cg.info.id(info) : U32},
  +c_ar: {Nat.is_eq(ar, Cg.Cg.info.arity(info)) == True{} : Bool},
  +dq: {U32.is_eq(qm, Cg.Cg.info.qmask(info)) == True{} : Bool},
  +r: SL.SL.Req, hfacts: SL.sl.Facts(finalReqs, k, info, r),
  hrok: SL.sl.ReqOk(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, r)
) -> SL.sl.DispatchAt(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, cg, fs, k, cid, ar, qm):
  (+hid_r, (+har_r, (+hqm_r, (+hge, (+hle, (+hname, (+hget_req, harith))))))) = hfacts
  +extra : List<&2, Cr.Cir.Func> = Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}
  +ecid_r : {cid == SL.sl.req.cid(r) : U32} =
    Equal.trans(U32, cid, Cg.Cg.info.id(info), SL.sl.req.cid(r), eid_cid, hid_r)
  +ear_info : {ar == Cg.Cg.info.arity(info) : Nat} = K.nat.is_eq_ok(ar, Cg.Cg.info.arity(info), c_ar)
  +ear_req_r : {SL.sl.req.ar(r) == ar : Nat} =
    Equal.sym(Nat, ar, SL.sl.req.ar(r), Equal.trans(Nat, ar, Cg.Cg.info.arity(info), SL.sl.req.ar(r), ear_info, har_r))
  +eqm_info : {qm == Cg.Cg.info.qmask(info) : U32} = LgP.lg.u32.eq_ok(qm, Cg.Cg.info.qmask(info), dq)
  +eqm_req_r : {SL.sl.req.qm(r) == qm : U32} =
    Equal.sym(U32, qm, SL.sl.req.qm(r), Equal.trans(U32, qm, Cg.Cg.info.qmask(info), SL.sl.req.qm(r), eqm_info, hqm_r))
  +ek_req_r : {SL.sl.req.k(r) == k : List<&2, Word(8n)>} = CP.canon.name.is_eq.ok(SL.sl.req.k(r), k, hname)
  +idx_req = U32.to_nat(U32.sub(SL.sl.req.cid(r), 1))
  +idx_cid = U32.to_nat(U32.sub(cid, 1))
  hFok = SL.sl.funcok.rewrite(x, meta, extra, SL.sl.req.fn(r), SL.sl.req.k(r), k, SL.sl.req.ar(r), ar, SL.sl.req.qm(r), qm,
    ek_req_r, ear_req_r, eqm_req_r, hrok)
  +hge_ar : {Nat.is_ge(ar, 1n) == True{} : Bool} =
    %Equal.sym(Nat, ar, Cg.Cg.info.arity(info), ear_info) : {Nat.is_ge(_, 1n) == True{} : Bool}
    hge
  +hle_ar : {Nat.is_le(ar, 4n) == True{} : Bool} =
    %Equal.sym(Nat, ar, Cg.Cg.info.arity(info), ear_info) : {Nat.is_le(_, 4n) == True{} : Bool}
    hle
  +har : {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) == True{} : Bool} =
    K.bool.and_i(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), hge_ar, hle_ar)
  +hcomp_req : {List.get(&2, Cg.Cg.Compiled, SL.sl.comps(finalReqs), idx_req) == Some{SL.sl.req.comp(r)} : Maybe<&2, Cg.Cg.Compiled>} =
    SL.sl.comps.get(finalReqs, idx_req, r, hget_req)
  +ecomp_r : {SL.sl.req.comp(r) == Cg.Cg.Compiled{SL.sl.req.fn(r), ar} : Cg.Cg.Compiled} =
    SL.sl.req.comp.eq(r, ar, ear_req_r)
  +hcomp_get : {List.get(&2, Cg.Cg.Compiled, SL.sl.comps(finalReqs), idx_req) ==
                Some{Cg.Cg.Compiled{SL.sl.req.fn(r), ar}} : Maybe<&2, Cg.Cg.Compiled>} =
    Equal.trans(Maybe<&2, Cg.Cg.Compiled>,
      List.get(&2, Cg.Cg.Compiled, SL.sl.comps(finalReqs), idx_req),
      Some{SL.sl.req.comp(r)}, Some{Cg.Cg.Compiled{SL.sl.req.fn(r), ar}},
      hcomp_req,
      Equal.cong(Cg.Cg.Compiled, Maybe<&2, Cg.Cg.Compiled>, z => Some{z},
        SL.sl.req.comp(r), Cg.Cg.Compiled{SL.sl.req.fn(r), ar}, ecomp_r))
  +eidx_cid_req : {idx_cid == idx_req : Nat} =
    Equal.cong(U32, Nat, z => U32.to_nat(U32.sub(z, 1)), cid, SL.sl.req.cid(r), ecid_r)
  +eidx_req_cid : {idx_req == idx_cid : Nat} = Equal.sym(Nat, idx_cid, idx_req, eidx_cid_req)
  +hcomp_idx : {List.get(&2, Cg.Cg.Compiled, SL.sl.comps(finalReqs), idx_cid) ==
                Some{Cg.Cg.Compiled{SL.sl.req.fn(r), ar}} : Maybe<&2, Cg.Cg.Compiled>} =
    %eidx_req_cid : {List.get(&2, Cg.Cg.Compiled, SL.sl.comps(finalReqs), _) ==
      Some{Cg.Cg.Compiled{SL.sl.req.fn(r), ar}} : Maybe<&2, Cg.Cg.Compiled>}
    hcomp_get
  +hget_fs : {List.get(&2, Cg.Cg.Compiled, fs, idx_cid) ==
              Some{Cg.Cg.Compiled{SL.sl.req.fn(r), ar}} : Maybe<&2, Cg.Cg.Compiled>} =
    Equal.trans(Maybe<&2, Cg.Cg.Compiled>,
      List.get(&2, Cg.Cg.Compiled, fs, idx_cid),
      List.get(&2, Cg.Cg.Compiled, SL.sl.comps(finalReqs), idx_cid),
      Some{Cg.Cg.Compiled{SL.sl.req.fn(r), ar}},
      Equal.sym(Maybe<&2, Cg.Cg.Compiled>,
        List.get(&2, Cg.Cg.Compiled, SL.sl.comps(finalReqs), idx_cid),
        List.get(&2, Cg.Cg.Compiled, fs, idx_cid),
        Equal.cong(List<&2, Cg.Cg.Compiled>, Maybe<&2, Cg.Cg.Compiled>,
          z => List.get(&2, Cg.Cg.Compiled, z, idx_cid),
          SL.sl.comps(finalReqs), fs, Equal.sym(List<&2, Cg.Cg.Compiled>, fs, SL.sl.comps(finalReqs), efs))),
      hcomp_idx)
  +sp = SL.sl.list.get_split(Cg.Cg.Compiled, fs, idx_cid, Cg.Cg.Compiled{SL.sl.req.fn(r), ar}, hget_fs)
  +hextra8 : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), Nat.add(8n, idx_cid)) == Some{SL.sl.req.fn(r)} : Maybe<&2, Cr.Cir.Func>} =
    SL.sl.get_extra_split(fs, idx_cid, SL.sl.req.fn(r), ar, sp)
  +harith_cid : {U32.to_nat(U32.add(7, cid)) == Nat.add(8n, idx_cid) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(7, cid)), U32.to_nat(U32.add(7, SL.sl.req.cid(r))), Nat.add(8n, idx_cid),
      Equal.cong(U32, Nat, z => U32.to_nat(U32.add(7, z)), cid, SL.sl.req.cid(r), ecid_r),
      Equal.trans(Nat, U32.to_nat(U32.add(7, SL.sl.req.cid(r))), Nat.add(8n, idx_req), Nat.add(8n, idx_cid),
        harith,
        Equal.cong(Nat, Nat, z => Nat.add(8n, z), idx_req, idx_cid, eidx_req_cid)))
  +hextra : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{SL.sl.req.fn(r)} : Maybe<&2, Cr.Cir.Func>} =
    %Equal.sym(Nat, U32.to_nat(U32.add(7, cid)), Nat.add(8n, idx_cid), harith_cid) :
      {List.get(&2, Cr.Cir.Func, R.Funcs(extra), _) == Some{SL.sl.req.fn(r)} : Maybe<&2, Cr.Cir.Func>}
    hextra8
  (SL.sl.req.fn(r), (har, (hget_fs, (hextra, (harith_cid, hFok)))))


def sb.cgkey.out(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +cg: Mc.Img.Trie, +fs: List<&2, Cg.Cg.Compiled>,
  +k: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32,
  da: SL.sl.DispatchAt(x, meta, extra, cg, fs, k, cid, ar, qm),
  hd: &v:Bk.Term -> Pr.HasDef(Hp.Cx.ds(x), k, v) & ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(ar, 4n) == True{} : Bool})
) -> &fn:Cr.Cir.Func ->
    {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
    SS.FuncOk(x, meta, extra, fn, k, ar, qm) &
    (&v:Bk.Term -> Pr.HasDef(Hp.Cx.ds(x), k, v) & ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(ar, 4n) == True{} : Bool})):
  (+fn, (_, (_, (+hx, (_, hf))))) = da
  (fn, (hx, (hf, hd)))

def sb.cgkey(
  +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie, +i: Nat, +r: SL.SL.Req,
  +reqs: List<&2, SL.SL.Req>,
  +elen: {List.length(&2, SL.SL.Req, reqs) == i : Nat},
  +hp: SL.sl.IsPrefix(List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}), SL.sl.reqs(ds)),
  cb: SBT.Cb<ds, im, first, meta, i>,
  +k: List<&2, Word(8n)>, +info: U32, +r2: SL.SL.Req, +hf: SL.sl.Facts(reqs, k, info, r2)
) -> &fn:Cr.Cir.Func ->
    {List.get(&2, Cr.Cir.Func, R.Funcs(SL.sl.extra(ds)), U32.to_nat(U32.add(7, Cg.Cg.info.id(info)))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
    SS.FuncOk(I.Cx.of(ds, im, first), meta, SL.sl.extra(ds), fn, k, Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)) &
    (&v:Bk.Term -> Pr.HasDef(Hp.Cx.ds(I.Cx.of(ds, im, first)), k, v) &
      ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool})):
  match cb:
    case SBT.Cb{g}:
      (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, +a8))))))) = hf
      +x = I.Cx.of(ds, im, first)
      +FIN = SL.sl.reqs(ds)
      +hpf : SL.sl.IsPrefix(reqs, FIN) = SL.sl.prefix.trans(reqs, List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}), FIN,
        SL.sl.prefix.snoc(reqs, r), hp)
      +j = U32.to_nat(U32.sub(SL.sl.req.cid(r2), 1))
      +hlt0 : {Nat.is_lt(j, List.length(&2, SL.SL.Req, reqs)) == True{} : Bool} = sb.get_lt(SL.SL.Req, reqs, j, r2, a7)
      +hlt : {Nat.is_lt(j, i) == True{} : Bool} = (%elen : {Nat.is_lt(j, _) == True{} : Bool}; hlt0)
      +hgF = sb.prefix.get(reqs, FIN, hpf, j, r2, a7)
      +hfF : SL.sl.Facts(FIN, k, info, r2) = (a1, (a2, (a3, (a4, (a5, (a6, (hgF, a8)))))))
      hrok = SL.sl.reqok.of_body(x, meta, SL.sl.extra(ds), r2, g(j, r2, hgF, hlt), SL.sl.allregs.get(FIN, j, r2, SL.sl.allregs.reqs(ds), hgF))
      da = sb.perkey.f(x, meta, SL.sl.fs(ds), Mc.Img.Trie.none{}, FIN, sb.efs(ds), k, Cg.Cg.info.id(info),
        Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info), info, {==}, K.nat.is_eq_refl(Cg.Cg.info.arity(info)),
        ST.st.u32_eq_refl(Cg.Cg.info.qmask(info)), r2, hfF, hrok)
      sb.cgkey.out(x, meta, SL.sl.extra(ds), Mc.Img.Trie.none{}, SL.sl.fs(ds), k, Cg.Cg.info.id(info),
        Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info), da, BSG.bsg.cgkey(ds, k, info, r2, j, hgF, a2, a3, a6))

def sb.cgtrie(
  +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie, +i: Nat, +r: SL.SL.Req,
  +reqs: List<&2, SL.SL.Req>, +cg: Mc.Img.Trie,
  +elen: {List.length(&2, SL.SL.Req, reqs) == i : Nat},
  +hp: SL.sl.IsPrefix(List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}), SL.sl.reqs(ds)),
  +hcg: SL.sl.trie.allk(sb.edp(reqs), cg),
  cb: SBT.Cb<ds, im, first, meta, i>
) -> SS.CgTrieOk(I.Cx.of(ds, im, first), meta, SL.sl.extra(ds), cg):
  +k => +hid =>
    +info = Mc.Img.trie.find(cg, k)
    +hnz_id : {U32.is_zero(Cg.Cg.info.id(info)) == False{} : Bool} = K.bool.not_t(U32.is_zero(Cg.Cg.info.id(info)), hid)
    +hnz = SL.sl.info_nz_of_id(info, Cg.Cg.info.id(info), {==}, hnz_id)
    +hP = SL.sl.trie.allk.find(sb.edp(reqs), cg, k, Unit{}, hcg)
    +hd = SL.sl.entrydata.get(reqs, k, info, hnz, hP)
    SL.sl.entrydata.elim(
      &fn:Cr.Cir.Func ->
        {List.get(&2, Cr.Cir.Func, R.Funcs(SL.sl.extra(ds)), U32.to_nat(U32.add(7, Cg.Cg.info.id(info)))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
        SS.FuncOk(I.Cx.of(ds, im, first), meta, SL.sl.extra(ds), fn, k, Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)) &
        (&v:Bk.Term -> Pr.HasDef(Hp.Cx.ds(I.Cx.of(ds, im, first)), k, v) &
          ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool})),
      reqs, k, info, hd, +r2 => hf => sb.cgkey(ds, im, first, meta, i, r, reqs, elen, hp, cb, k, info, r2, hf))

def sb.ctxok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {im == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  +i: Nat, +r: SL.SL.Req,
  +k: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool, +v: Bk.Term, +at: U32,
  +cid: U32, +cg: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +reqs: List<&2, SL.SL.Req>, +ar: Nat, +qm: U32,
  +elen: {List.length(&2, SL.SL.Req, reqs) == i : Nat},
  +hp: SL.sl.IsPrefix(List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}), SL.sl.reqs(ds)),
  +hcg: SL.sl.trie.allk(sb.edp(reqs), cg),
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +htk: {Cg.Cg.takes_term(v) == True{} : Bool},
  +hdef: {El.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
  +href: {Mc.Img.ref(SL.sl.es(ds), k) == at : U32},
  hml: Img.SI.MetaLow(SL.sl.prims(ds), cmeta),
  cb: SBT.Cb<ds, im, first, meta, i>,
  +st0: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(I.Cx.of(ds, im, first), meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool},
  +hvm: {SX.sx.VmF(I.Cx.of(ds, im, first), meta, st0) == True{} : Bool}
) -> SS.CtxOk(I.Cx.of(ds, im, first), meta, SL.sl.extra(ds), Lg.St.cells(st0),
      Cg.Cg.Ctx{k, at, Cg.Cg.pack_meta(cid, ar, qm), ar, qm, SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds), cmeta, SL.sl.consts(ds), cg}):
  +x = I.Cx.of(ds, im, first)
  +m = Lg.St.cells(st0)
  +g = U32.to_nat(im)
  +him = sb.cgh_img(x, meta, nregs, st0, L, rs, sp, fs, hh)
  +habc : {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16) == True{} : Bool} =
    (%hsig : {CgS.Sig.ok(_) == True{} : Bool}; Prf.sig.ok(v))
  +hat : {U32.is_eq(at, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k)) == True{} : Bool} =
    (%Equal.sym(U32, Mc.Img.ref(SL.sl.es(ds), k), at, href) : {U32.is_eq(at, _) == True{} : Bool}; sb.u32_eq_refl(at))
  +h1 = Img.SI.img_ok.ref(x, meta, m, k, him)
  +h2 : {Img.SI.ImgOK.ref.of(Some{Bk.Def{k, T, v, o}}, x, meta, m, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k)) == True{} : Bool} =
    (%hdef : {Img.SI.ImgOK.ref.of(_, x, meta, m, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k)) == True{} : Bool}; h1)
  +h3 : {Img.SI.ImgOK.ref.of(Some{Bk.Def{k, T, v, o}}, x, meta, m, at) == True{} : Bool} =
    (%href : {Img.SI.ImgOK.ref.of(Some{Bk.Def{k, T, v, o}}, x, meta, m, _) == True{} : Bool}; h2)
  +bimg = Hp.V.img(x, m, at)
  +bis = Hp.V.is(SS.V.tm(g, x, meta, m, at, 0n), v)
  +bwi = Hp.ImgOK.within(Hp.V.cells(g, m, at), x)
  +bfl = Hp.Fl(m, at, Mc.F.static())
  +hA = K.bool.and_l(bimg && bis, bwi, h3)
  +hW = K.bool.and_r(bimg && bis, bwi, h3)
  +hVimg = K.bool.and_l(bimg, bis, hA)
  +hVis = K.bool.and_r(bimg, bis, hA)
  +hFl = K.bool.and_r(Bool.not(U32.is_zero(at)) && U32.is_le(at, im), bfl, hVimg)
  +himg_at : {SS.ImgOK.at(g, x, meta, m, at, v) == True{} : Bool} =
    K.bool.and_i(bfl && bis, bwi, K.bool.and_i(bfl, bis, hFl, hVis), hW)
  +bA = Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16)
  +bB = bA && Cg.Cg.takes_term(v)
  +bC = bB && U32.is_eq(at, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k))
  +hbig = K.bool.and_i(bC, SS.ImgOK.at(g, x, meta, m, at, v),
    K.bool.and_i(bB, U32.is_eq(at, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k)),
      K.bool.and_i(bA, Cg.Cg.takes_term(v), habc, htk), hat), himg_at)
  (v, ((k, (T, (o, hdef))), (hbig, (hsig, (Hp.CgMeta.ids.eq(ds), ({==},
    (sb.ref_cells(p, ds, im, first, meta, rd, small, ek, st0, hvm),
    (Img.SI.consts.ok(p, ds, meta, im, first, m, rd, small, ek, him),
    (sb.prims_meta(ds, cmeta, hml),
     sb.cgtrie(ds, im, first, meta, i, r, reqs, cg, elen, hp, hcg, cb))))))))))

# =============================================================================
# 8. The tree theorem (Cg.tree on a def's case tree follows ST.BodyOk)
# =============================================================================

# the case-tree names of a def body are known (the book is small, so each name's id fits a U32)
def sb.names(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +k: List<&2, Word(8n)>,
  +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hdef: {El.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}) ->
  {STM.stm.NamesOk(Hp.Cx.ks(I.Cx.of(ds, im, first)), v) == True{} : Bool}:
  SBN.sbn.names(p, ds, im, first, k, T, v, o, rd, small, hdef)

# the loop flag of a body asks for its def in the rc trie (open: root gap hul)
def sb.hul(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +at: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +v: Bk.Term, +body: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +hrc: {rc == SL.sl.rc(ds) : Mc.Img.Trie},
  +htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg},
      Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})) ==
      Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}} : Maybe<&2, Cg.Cg.Out>}
) -> {Bool.not(ul) || SS.LoopRefOk(True{}, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool}:
  +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
  %htree :
    SBH.sbh.OM(SBH.sbh.B(ctx), _)
  SBH.sbh.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})

def sb.tree.top(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +k: List<&2, Word(8n)>, +at: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +v: Bk.Term, +body: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg},
      Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})) ==
      Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}} : Maybe<&2, Cg.Cg.Out>},
  +fx: STM.STM.Fx<x, meta, extra, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, v>,
  +hul: {Bool.not(ul) || SS.LoopRefOk(True{}, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool},
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  ks: STM.stm.Ks(x, meta, extra, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, 128n)
) -> ST.BodyOk(x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), k, ar, qm, ul, body):
  SGO.tgo.top(x, meta, extra, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, v, fx,
    body, mr, dp, cf, ue, ul, hnt, htree, hul, hsig, ks)

# =============================================================================
# 9. Every request's body, by recursion on its index
# =============================================================================

# the kit of request i (its callee oracle cb is used once)
def sb.KitO(+ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie, +i: Nat, +r: SL.SL.Req,
  +o: SBT.O<ds, i, r>) -> Type:
  match o:
    case SBT.O{+k, +T, +oo, +v, +at, +cid, +bud, +seen, +cg, +cmeta, +funcs, +frs, +reqs, +ar, +qm, +dp, +cf, +ue, +ul, +hnt,
        +body, +mr, +er, +elen, +hp, +hacc, +hsig, +htree, +hlt, +htk, +hdef, +href, +hml}:
      STM.STM.Kit<I.Cx.of(ds, im, first), meta, SL.sl.extra(ds), Cg.Cg.Ctx{k, at, Cg.Cg.pack_meta(cid, ar, qm), ar, qm, SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds), cmeta, SL.sl.consts(ds), cg}>

def sb.kito(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {im == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  +i: Nat, +r: SL.SL.Req, +o: SBT.O<ds, i, r>, cb: SBT.Cb<ds, im, first, meta, i>
) -> sb.KitO(ds, im, first, meta, i, r, o):
  match o:
    case SBT.O{+k, +T, +oo, +v, +at, +cid, +bud, +seen, +cg, +cmeta, +funcs, +frs, +reqs, +ar, +qm, +dp, +cf, +ue, +ul, +hnt,
        +body, +mr, +er, +elen, +hp, +hacc, +hsig, +htree, +hlt, +htk, +hdef, +href, +hml}:
      (_, (_, +hcg)) = hacc
      +extra = SL.sl.extra(ds)
      STM.STM.Kit{st0 => nregs => L => rs => sp => fs => +hh => +hvm =>
        (sb.inc_ss(extra), (sb.dec_ss(extra), (sb.make_ss(extra),
          sb.ctxok(p, ds, im, first, meta, rd, small, ek, i, r, k, T, oo, v, at, cid, cg, cmeta, reqs, ar, qm,
            elen, hp, hcg, hsig, htk, hdef, href, hml, cb, st0, nregs, L, rs, sp, fs, hh, hvm))))}

# n tree theorems, one for each supply
def sb.bbs(n: Nat,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +k: List<&2, Word(8n)>, +at: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +v: Bk.Term, +body: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg},
      Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})) ==
      Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}} : Maybe<&2, Cg.Cg.Out>},
  +fx: STM.STM.Fx<x, meta, extra, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, v>,
  +hul: {Bool.not(ul) || SS.LoopRefOk(True{}, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool},
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  cs: ST.st.Copies(STM.stm.Ks(x, meta, extra, Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, 128n), n)
) -> ST.st.Copies(ST.BodyOk(x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), k, ar, qm, ul, body), n):
  match n:
    case 0n:
      Unit{}
    case 1n+q:
      match cs:
        case Tuple{c1, rest}:
          (sb.tree.top(x, meta, extra, k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, v, body, mr, dp, cf, ue, ul, hnt, htree, fx, hul, hsig, c1), sb.bbs(q, x, meta, extra, k, at, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, v, body, mr, dp, cf, ue, ul, hnt, htree, fx, hul, hsig, rest))

def sb.req.bodyok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {im == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  +i: Nat, +r: SL.SL.Req, +o: SBT.O<ds, i, r>,
  sup: STM.stm.Sup(STM.stm.Sup(sb.KitO(ds, im, first, meta, i, r, o), 130n), 130n)
) -> SL.sl.BodyOk(I.Cx.of(ds, im, first), meta, SL.sl.extra(ds), r):
  match o:
    case SBT.O{+k, +T, +oo, +v, +at, +cid, +bud, +seen, +cg, +cmeta, +funcs, +frs, +reqs, +ar, +qm, +dp, +cf, +ue, +ul, +hnt,
        +body, +mr, +er, +elen, +hp, +hacc, +hsig, +htree, +hlt, +htk, +hdef, +href, +hml}:
      +x = I.Cx.of(ds, im, first)
      +extra = SL.sl.extra(ds)
      +habc : {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16) == True{} : Bool} =
        (%hsig : {CgS.Sig.ok(_) == True{} : Bool}; Prf.sig.ok(v))
      +hab = K.bool.and_l(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), habc)
      +hqm = K.bool.and_r(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), habc)
      +h4 = K.bool.and_r(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), hab)
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +eqm : {Cg.Cg.info.qmask(info) == qm : U32} =
        Prf.pack_info.qmask(cid, ar, qm, dp, Bool.not(ue), hnt, SL.sl.cid_lt8192(cid, hlt), h4, hqm)
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +fx : STM.STM.Fx<x, meta, extra, Cg.Cg.Ctx{k, at, Cg.Cg.pack_meta(cid, ar, qm), ar, qm, SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds), cmeta, SL.sl.consts(ds), cg}, v> =
        STM.STM.Fx{k, T, oo, hdef, h4, sb.names(p, ds, im, first, k, T, v, oo, rd, small, hdef)}
      +hul = sb.hul(ds, k, at, smeta, ar, qm, SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds),
            cmeta, SL.sl.consts(ds), cg, v, body, mr, dp, cf, ue, ul, hnt, {==}, htree)
      %Equal.sym(SL.SL.Req, r, SL.SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}, er) : SL.sl.BodyOk(x, meta, extra, _)
      %Equal.sym(U32, Cg.Cg.info.qmask(info), qm, eqm) : SL.sl.BodyOk(x, meta, extra, SL.SL.Req{cid, k, ar, _, ul, body, mr})
      +n => sb.bbs(n, x, meta, extra, k, at, smeta, ar, qm, SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds),
        cmeta, SL.sl.consts(ds), cg, v, body, mr, dp, cf, ue, ul, hnt, htree, fx, hul, hsig,
        STM.stm.sup.subs(STM.stm.Sup(sb.KitO(ds, im, first, meta, i, r, o), 130n), 129n, n, sup))

# what sb.rk gives at level t (0: kits, 1: KLs, 2: a body), mode k (0: n atoms, 1: n supplies, 2: a supply of depth d)
def sb.GenM(-A: Type, +d: Nat, +n: Nat, +k: Nat) -> Type:
  match k:
    case 0n:
      ST.st.Copies(A, n)
    case 1n+k0:
      match k0:
        case 0n:
          ST.st.Copies(STM.stm.Sup(A, d), n)
        case 1n+_:
          STM.stm.Sup(A, d)

def sb.GenT(+t: Nat, +d: Nat, +n: Nat, +k: Nat, +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie,
  +i: Nat, +r: SL.SL.Req, +o: SBT.O<ds, i, r>) -> Type:
  match t:
    case 0n:
      sb.GenM(sb.KitO(ds, im, first, meta, i, r, o), d, n, k)
    case 1n+t1:
      match t1:
        case 0n:
          sb.GenM(STM.stm.Sup(sb.KitO(ds, im, first, meta, i, r, o), 130n), d, n, k)
        case 1n+t2:
          match t2:
            case 0n:
              SL.sl.BodyOk(I.Cx.of(ds, im, first), meta, SL.sl.extra(ds), r)
            case 1n+_:
              Unit

# every request's body, and the kits of its tree theorem: one recursion on (fuel, t, d, n)
def sb.rk(
  +fuel: Nat, +t: Nat, +d: Nat, +n: Nat, +k: Nat,
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {im == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  +i: Nat, +r: SL.SL.Req,
  +hget: {List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i) == Some{r} : Maybe<&2, SL.SL.Req>},
  +hlt: {Nat.is_lt(i, fuel) == True{} : Bool}
) -> sb.GenT(t, d, n, k, ds, im, first, meta, i, r, sb.origin(ds, i, r, hget)):
  match fuel:
    case 0n:
      Empty.absurd(sb.GenT(t, d, n, k, ds, im, first, meta, i, r, sb.origin(ds, i, r, hget)), sb.lt_zero(i, hlt))
    case 1n+(+f):
      match t:
        case 0n:
          match d:
            case 0n:
              match n:
                case 0n:
                  match k:
                    case 0n:
                      Unit{}
                    case 1n+(+k0):
                      match k0:
                        case 0n:
                          Unit{}
                        case 1n+_:
                          Unit{}
                case 1n+(+q):
                  match k:
                    case 0n:
                      (sb.kito(p, ds, im, first, meta, rd, small, ek, i, r, sb.origin(ds, i, r, hget), SBT.Cb{j => r2 => +hg => +hl => sb.rk(f, 2n, 0n, 0n, 0n, p, ds, im, first, meta, rd, small, ek, j, r2, hg, sb.lt_succ_trans(j, i, f, hl, hlt))}), sb.rk(1n+f, 0n, 0n, q, 0n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                    case 1n+(+k0):
                      match k0:
                        case 0n:
                          (sb.rk(1n+f, 0n, 0n, q, 2n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 0n, 0n, q, 1n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                        case 1n+_:
                          Unit{}
            case 1n+(+e):
              match n:
                case 0n:
                  match k:
                    case 0n:
                      Unit{}
                    case 1n+(+k0):
                      match k0:
                        case 0n:
                          Unit{}
                        case 1n+_:
                          +m => (sb.rk(1n+f, 0n, e, m, 0n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 0n, e, m, 1n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                case 1n+(+q):
                  match k:
                    case 0n:
                      (sb.kito(p, ds, im, first, meta, rd, small, ek, i, r, sb.origin(ds, i, r, hget), SBT.Cb{j => r2 => +hg => +hl => sb.rk(f, 2n, 0n, 0n, 0n, p, ds, im, first, meta, rd, small, ek, j, r2, hg, sb.lt_succ_trans(j, i, f, hl, hlt))}), sb.rk(1n+f, 0n, 1n+e, q, 0n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                    case 1n+(+k0):
                      match k0:
                        case 0n:
                          (sb.rk(1n+f, 0n, 1n+e, q, 2n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 0n, 1n+e, q, 1n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                        case 1n+_:
                          +m => (sb.rk(1n+f, 0n, e, m, 0n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 0n, e, m, 1n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
        case 1n+(+t1):
          match t1:
            case 0n:
              match d:
                case 0n:
                  match n:
                    case 0n:
                      match k:
                        case 0n:
                          Unit{}
                        case 1n+(+k0):
                          match k0:
                            case 0n:
                              Unit{}
                            case 1n+_:
                              Unit{}
                    case 1n+(+q):
                      match k:
                        case 0n:
                          (sb.rk(1n+f, t1, 130n, 0n, 2n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 1n+t1, 0n, q, 0n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                        case 1n+(+k0):
                          match k0:
                            case 0n:
                              (sb.rk(1n+f, 1n+t1, 0n, q, 2n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 1n+t1, 0n, q, 1n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                            case 1n+_:
                              Unit{}
                case 1n+(+e):
                  match n:
                    case 0n:
                      match k:
                        case 0n:
                          Unit{}
                        case 1n+(+k0):
                          match k0:
                            case 0n:
                              Unit{}
                            case 1n+_:
                              +m => (sb.rk(1n+f, 1n+t1, e, m, 0n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 1n+t1, e, m, 1n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                    case 1n+(+q):
                      match k:
                        case 0n:
                          (sb.rk(1n+f, t1, 130n, 0n, 2n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 1n+t1, 1n+e, q, 0n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                        case 1n+(+k0):
                          match k0:
                            case 0n:
                              (sb.rk(1n+f, 1n+t1, 1n+e, q, 2n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 1n+t1, 1n+e, q, 1n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                            case 1n+_:
                              +m => (sb.rk(1n+f, 1n+t1, e, m, 0n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt), sb.rk(1n+f, 1n+t1, e, m, 1n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
            case 1n+(+t2):
              match t2:
                case 0n:
                  sb.req.bodyok(p, ds, im, first, meta, rd, small, ek, i, r, sb.origin(ds, i, r, hget),
                    sb.rk(1n+f, t1, 130n, 0n, 2n, p, ds, im, first, meta, rd, small, ek, i, r, hget, hlt))
                case 1n+_:
                  Unit{}

def sb.lt_self(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      sb.lt_self(q)

def sb.all(
  rs: List<&2, SL.SL.Req>, +pre: List<&2, SL.SL.Req>,
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {im == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  +e: {List.append(&2, SL.SL.Req, pre, rs) == SL.sl.reqs(ds) : List<&2, SL.SL.Req>}
) -> SL.sl.BodyOks(I.Cx.of(ds, im, first), meta, SL.sl.extra(ds), rs):
  match rs:
    case Nil{}:
      Unit{}
    case Con{+r, +rest}:
      +n = List.length(&2, SL.SL.Req, pre)
      +g0 : {List.get(&2, SL.SL.Req, List.append(&2, SL.SL.Req, pre, Con{r, rest}), Nat.add(n, 0n)) == Some{r} : Maybe<&2, SL.SL.Req>} =
        SL.sl.get_app_r(SL.SL.Req, pre, Con{r, rest}, 0n)
      +g1 : {List.get(&2, SL.SL.Req, List.append(&2, SL.SL.Req, pre, Con{r, rest}), n) == Some{r} : Maybe<&2, SL.SL.Req>} =
        (%N.add_zero(n) : {List.get(&2, SL.SL.Req, List.append(&2, SL.SL.Req, pre, Con{r, rest}), _) == Some{r} : Maybe<&2, SL.SL.Req>}; g0)
      +g2 : {List.get(&2, SL.SL.Req, SL.sl.reqs(ds), n) == Some{r} : Maybe<&2, SL.SL.Req>} =
        (%e : {List.get(&2, SL.SL.Req, _, n) == Some{r} : Maybe<&2, SL.SL.Req>}; g1)
      +e2 : {List.append(&2, SL.SL.Req, List.append(&2, SL.SL.Req, pre, Con{r, Nil{}}), rest) == SL.sl.reqs(ds) : List<&2, SL.SL.Req>} =
        Equal.trans(List<&2, SL.SL.Req>,
          List.append(&2, SL.SL.Req, List.append(&2, SL.SL.Req, pre, Con{r, Nil{}}), rest),
          List.append(&2, SL.SL.Req, pre, Con{r, rest}), SL.sl.reqs(ds),
          SL.sl.app_assoc(SL.SL.Req, pre, Con{r, Nil{}}, rest), e)
      (sb.rk(1n+n, 2n, 0n, 0n, 0n, p, ds, im, first, meta, rd, small, ek, n, r, g2, sb.lt_self(n)),
       sb.all(rest, List.append(&2, SL.SL.Req, pre, Con{r, Nil{}}), p, ds, im, first, meta, rd, small, ek, e2))

# =============================================================================
# 10. The top: SL.sl.BodyOks for every request of the compile loop
# =============================================================================

def sb.bodies.ok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +inp: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +meta: Mc.Img.Trie,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgS.Result.cells(Cg.Cg.compile(ds)), inp, m, k, len, pg, lim, first) == True{} : Bool}
) -> SL.sl.BodyOks(I.Cx.of(ds, k, first), meta, SL.sl.extra(ds), SL.sl.reqs(ds)):
  +ec = Img.SI.compile.cells_eq(ds)
  +s1 : {I.Start(Img.SI.cells_of(ds, Img.SI.meta(ds)), inp, m, k, len, pg, lim, first) == True{} : Bool} =
    (%ec : {I.Start(_, inp, m, k, len, pg, lim, first) == True{} : Bool}; s)
  +s0 : {I.Start(Mc.Img.cells(ds), inp, m, k, len, pg, lim, first) == True{} : Bool} =
    (%Img.SI.start.equiv(ds, Img.SI.meta(ds), inp, m, k, len, pg, lim, first) : {_ == True{} : Bool}; s1)
  +ek = MeP.mb.start.k(Mc.Img.cells(ds), inp, m, k, len, pg, lim, first, s0)
  sb.all(SL.sl.reqs(ds), Nil{}, p, ds, k, first, meta, rd, small, ek, {==})
