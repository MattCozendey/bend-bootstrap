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
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_image.bend as Img

# =============================================================================
# 1. Premises not proven here (one ?TODO each)
# =============================================================================

# routine premises (agent semvm: the provable forms carry MetaPrimOk/RefMetaOk)
def sb.inc_ss(+extra: List<&2, Cr.Cir.Func>) -> SE.IncSS(extra):
  ?TODO

def sb.dec_ss(+extra: List<&2, Cr.Cir.Func>) -> SE.DecSS(extra):
  ?TODO

def sb.make_ss(+extra: List<&2, Cr.Cir.Func>) -> SE.MakeSS(extra):
  ?TODO

# the Ref cells of the rc trie on the cells of a codegen state (coordinator decision:
# from Hp.ImgOK's snap facts, through the image agent's transfer lemma)
def sb.ref_cells(
  +ds: List<&2, Bk.Def>, +im: U32, +first: U32, +meta: Mc.Img.Trie,
  +st0: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(I.Cx.of(ds, im, first), meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool}
) -> SS.RefCellsOk(I.Cx.of(ds, im, first), meta, Lg.St.cells(st0), SL.sl.rc(ds)):
  ?TODO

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

type SBT.Seen<+ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +dl: List<&2, Bk.Def>, +a: U32> is Data:
  SBT.Seen{fn: @+k:List<&2, Word(8n)> -> @+hz:{Mc.Img.trie.find(seen, k) == 0 : U32} ->
    {Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>} &
    {El.Book.get(ds, k) == El.Book.get(dl, k) : Maybe<Bk.Def>} &
    {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(dl, a), k) : U32}}

def sb.seen.init(+ds: List<&2, Bk.Def>) -> SBT.Seen<ds, Mc.Img.Trie.none{}, ds, Mc.I.book()>:
  SBT.Seen{k => hz => ({==}, ({==}, {==}))}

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

def sb.fst3(-A: Type, -B: Type, -C: Type, p: A & B & C) -> A:
  (x, _) = p
  x

def sb.snd3(-A: Type, -B: Type, -C: Type, p: A & B & C) -> B:
  (_, q) = p
  (y, _) = q
  y

def sb.thd3(-A: Type, -B: Type, -C: Type, p: A & B & C) -> C:
  (_, q) = p
  (_, z) = q
  z

def sb.seen.step(
  +ds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool,
  +rds: List<&2, Bk.Def>, +a: U32,
  +hs: SBT.Seen<ds, seen, Con{Bk.Def{k0, T0, v0, o0}, rds}, a>
) -> SBT.Seen<ds, Mc.Img.trie.add(seen, k0, 1), rds, U32.add(a, Mc.Img.size(v0))>:
  match hs:
    case SBT.Seen{f}:
      SBT.Seen{k => +hz =>
        K.bool.case(Sd.Name.is_eq(k0, k),
          {Mc.Img.trie.get(k, Mc.Img.trie.add(seen, k0, 1)) == None{} : Maybe<&2, U32>} &
          {El.Book.get(ds, k) == El.Book.get(rds, k) : Maybe<Bk.Def>} &
          {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(rds, U32.add(a, Mc.Img.size(v0))), k) : U32},
          +heq =>
            +ek : {k0 == k : List<&2, Word(8n)>} = CP.canon.name.is_eq.ok(k0, k, heq)
            +hg = sb.fst3({Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>},
              {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k0, T0, v0, o0}, rds}, k) : Maybe<Bk.Def>},
              {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k0, T0, v0, o0}, rds}, a), k) : U32},
              f(k, sb.seen.prev(seen, k0, k, hz)))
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
            sb.fst3({Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>},
              {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k0, T0, v0, o0}, rds}, k) : Maybe<Bk.Def>},
              {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k0, T0, v0, o0}, rds}, a), k) : U32},
              f(k, sb.seen.prev(seen, k0, k, hz))),
            sb.snd3({Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>},
              {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k0, T0, v0, o0}, rds}, k) : Maybe<Bk.Def>},
              {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k0, T0, v0, o0}, rds}, a), k) : U32},
              f(k, sb.seen.prev(seen, k0, k, hz))),
            sb.thd3({Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>},
              {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k0, T0, v0, o0}, rds}, k) : Maybe<Bk.Def>},
              {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k0, T0, v0, o0}, rds}, a), k) : U32},
              f(k, sb.seen.prev(seen, k0, k, hz)))))}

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
    case Cg.Cg.LoopAcc{+cid, _, _, +cg, _, +funcs}:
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
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +ar: Nat, +qm: U32, +reqs: List<&2, SL.SL.Req>,
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +hnd: {Mc.Img.trie.find(seen, k) == 0 : U32},
  +hlt: {U32.is_lt(cid, 8000) == True{} : Bool},
  +htk: {Cg.Cg.takes_term(v) == True{} : Bool},
  +htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, Cg.Cg.Ctx{k, at, Cg.Cg.pack_meta(cid, ar, qm), ar, qm, ids, refs, rc, meta, consts, cg},
      Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})) == res : Maybe<&2, Cg.Cg.Out>}
) -> Or({SL.sl.collect.built(res, k, ar, qm, cid, bud, reqs) == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen, cg, meta, reqs, SL.sl.collect.built(res, k, ar, qm, cid, bud, reqs)>):
  match res:
    case None{}:
      Inl{{==}}
    case Some{Cg.Cg.Out{+body, +mr, +dp, +cf, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +r : SL.SL.Req = SL.SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}
      ST.st.or_elim({SL.sl.collect.commit(U32.is_ne(bud1, 0), r, reqs) == reqs : List<&2, SL.SL.Req>},
        {SL.sl.collect.commit(U32.is_ne(bud1, 0), r, reqs) == List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}) : List<&2, SL.SL.Req>},
        Or({SL.sl.collect.commit(U32.is_ne(bud1, 0), r, reqs) == reqs : List<&2, SL.SL.Req>},
          SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen, cg, meta, reqs, SL.sl.collect.commit(U32.is_ne(bud1, 0), r, reqs)>),
        sb.com.commit(U32.is_ne(bud1, 0), r, reqs),
        e => Inl{e},
        e => Inr{SBT.Com{ar, qm, dp, cf, ue, ul, hnt, body, mr, hsig, htree, hnd, hlt, htk, e}})

def sb.com.sig(
  sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen0: Mc.Img.Trie, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.SL.Req>,
  +hsr: {Cg.Cg.sig.go(v, 0n, 0n, 0) == sr : Cg.Cg.SigRes},
  +hnd: {Mc.Img.trie.find(seen0, k) == 0 : U32},
  +hlt: {U32.is_lt(cid, 8000) == True{} : Bool},
  +htk: {Cg.Cg.takes_term(v) == True{} : Bool}
) -> Or({SL.sl.collect.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs) == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen0, cg, meta, reqs,
          SL.sl.collect.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)>):
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      sb.com.built(Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, v, at, ids, refs, rc, consts, cid, bud, seen0, cg, meta, ar, qm, reqs, hsr, hnd, hlt, htk, {==})
    case Cg.Cg.SigRes.bad{}:
      Inl{{==}}
    case Cg.Cg.SigRes.any{}:
      Inl{{==}}

def sb.com.if(
  b_pre: Bool, b_lt: Bool, b_post: Bool, +X: Bool, +Y: Bool,
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen0: Mc.Img.Trie, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.SL.Req>,
  +e_pre: {((Bool.not(U32.is_ne(Mc.Img.trie.find(seen0, k), 0)) && X) && Y) == b_pre : Bool},
  +e_lt: {U32.is_lt(cid, 8000) == b_lt : Bool},
  +e_post: {Cg.Cg.takes_term(v) == b_post : Bool}
) -> Or({SL.sl.collect.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs) == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen0, cg, meta, reqs,
          SL.sl.collect.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)>):
  match b_pre b_lt b_post:
    case True{} True{} True{}:
      +h1 = K.bool.and_l(Bool.not(U32.is_ne(Mc.Img.trie.find(seen0, k), 0)) && X, Y, e_pre)
      +h2 = K.bool.and_l(Bool.not(U32.is_ne(Mc.Img.trie.find(seen0, k), 0)), X, h1)
      +h3 = K.bool.not_t(U32.is_ne(Mc.Img.trie.find(seen0, k), 0), h2)
      +hnd = Img.si.not_ne_zero(Mc.Img.trie.find(seen0, k), h3)
      sb.com.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen0, seen, cg, meta, funcs, reqs,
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
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.SL.Req>
) -> Or({SL.sl.collect.def(k, v, at, sz, ids, refs, rc, consts, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs}, reqs) == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, at, ids, refs, rc, consts, cid, seen, cg, meta, reqs,
          SL.sl.collect.def(k, v, at, sz, ids, refs, rc, consts, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs}, reqs)>):
  +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
  +seen1 = Mc.Img.trie.add(seen, k, 1)
  +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
  +b_pre = Bool.not(is_dup) && Bool.not(is_prim) && U32.is_le(sz, 640)
  +b_lt = U32.is_lt(cid, 8000)
  +b_post = Cg.Cg.takes_term(v)
  sb.com.if(b_pre, b_lt, b_post, Bool.not(is_prim), U32.is_le(sz, 640), k, v, at, ids, refs, rc, consts,
    cid, bud, seen, seen1, cg, meta, funcs, reqs, {==}, {==}, {==})

# the seen trie after one step
def sb.acc.seen(a: Cg.Cg.LoopAcc) -> Mc.Img.Trie:
  match a:
    case Cg.Cg.LoopAcc{_, _, seen, _, _, _}:
      seen

def sb.seen.commit(
  ok: Bool, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +k: List<&2, Word(8n)>, +info: U32, +smeta: U32, +fn: Cr.Cir.Func, +ar: Nat
) -> {sb.acc.seen(Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, k, info, smeta, fn, ar)) == seen : Mc.Img.Trie}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def sb.seen.built(
  res: Maybe<&2, Cg.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +smeta: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>
) -> {sb.acc.seen(Cg.Cg.compile_def.built(res, k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs)) == seen : Mc.Img.Trie}:
  match res:
    case None{}:
      {==}
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), wrapped,
        [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      sb.seen.commit(U32.is_ne(bud1, 0), cid, bud, bud1, seen, cg, meta, funcs, k, info, smeta, fn, ar)

def sb.seen.sig(
  sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>
) -> {sb.acc.seen(Cg.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs)) == seen : Mc.Img.Trie}:
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      sb.seen.built(Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs)
    case Cg.Cg.SigRes.bad{}:
      {==}
    case Cg.Cg.SigRes.any{}:
      {==}

def sb.seen.if(
  ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>
) -> {sb.acc.seen(Cg.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs)) == seen : Mc.Img.Trie}:
  match ok:
    case False{}:
      {==}
    case True{}:
      sb.seen.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs)

def sb.seen.def(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>
) -> {sb.acc.seen(Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs})) ==
      Mc.Img.trie.add(seen, k, 1) : Mc.Img.Trie}:
  +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
  +seen1 = Mc.Img.trie.add(seen, k, 1)
  +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
  +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
  sb.seen.if(Bool.not(is_dup) && Bool.not(is_prim) && ok_size && Cg.Cg.takes_term(v),
    k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs)

# =============================================================================
# 6. The origin of a request: the def, the loop state and the facts it was made from
# =============================================================================

type SBT.O<+ds: List<&2, Bk.Def>, +i: Nat, +r: SL.SL.Req> is Data:
  SBT.O{k: List<&2, Word(8n)>, T: Bk.Term, o: Bool, v: Bk.Term, at: U32,
    cid: U32, bud: U32, seen: Mc.Img.Trie, cg: Mc.Img.Trie, meta: Mc.Img.Trie, funcs: List<&2, Cg.Cg.Compiled>,
    reqs: List<&2, SL.SL.Req>,
    ar: Nat, qm: U32, dp: U32, cf: Bool, ue: Bool, ul: Bool, hnt: Bool, body: Cr.Cir.Stmt, mr: Nat,
    er: {r == SL.SL.Req{cid, k, ar, Cg.Cg.info.qmask(Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)), ul, body, mr} : SL.SL.Req},
    elen: {List.length(&2, SL.SL.Req, reqs) == i : Nat},
    hp: SL.sl.IsPrefix(List.append(&2, SL.SL.Req, reqs, Con{r, Nil{}}), SL.sl.reqs(ds)),
    hacc: SL.SL.AccSem(reqs, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs}, reqs),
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

def sb.le_add1(n: Nat, i: Nat, +hle: {Nat.is_le(n, i) == True{} : Bool}, +hne: {Nat.is_eq(n, i) == False{} : Bool}) ->
  {Nat.is_le(Nat.add(n, 1n), i) == True{} : Bool}:
  match n i:
    case 0n 0n:
      K.bool.tf({Nat.is_le(Nat.add(0n, 1n), 0n) == True{} : Bool}, hne)
    case 0n 1n+ip:
      {==}
    case 1n+np 0n:
      K.bool.ff({Nat.is_le(Nat.add(1n+np, 1n), 0n) == True{} : Bool}, hle)
    case 1n+np 1n+ip:
      sb.le_add1(np, ip, hle, hne)

def sb.com.step(
  +ds: List<&2, Bk.Def>, +i: Nat, +r: SL.SL.Req,
  +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +rds: List<&2, Bk.Def>, +a: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +reqs: List<&2, SL.SL.Req>, +reqs1: List<&2, SL.SL.Req>,
  c: SBT.Com<k, v, a, SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds), SL.sl.consts(ds), cid, seen, cg, meta, reqs, reqs1>,
  +hacc: SL.SL.AccSem(reqs, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs}, reqs),
  +hseen: SBT.Seen<ds, seen, Con{Bk.Def{k, T, v, o}, rds}, a>,
  +hml: Img.SI.MetaLow(SL.sl.prims(ds), meta),
  +hfp: SL.sl.IsPrefix(reqs1, SL.sl.reqs(ds)),
  +hget: {List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i) == Some{r} : Maybe<&2, SL.SL.Req>},
  +hle: {Nat.is_le(List.length(&2, SL.SL.Req, reqs), i) == True{} : Bool},
  rec: @+hle1:{Nat.is_le(List.length(&2, SL.SL.Req, reqs1), i) == True{} : Bool} -> SBT.O<ds, i, r>
) -> SBT.O<ds, i, r>:
  match c:
    case SBT.Com{+ar, +qm, +dp, +cf, +ue, +ul, +hnt, +body, +mr, +hsig, +htree, +hnd, +hlt, +htk, +ereq}:
      match hseen:
        case SBT.Seen{f}:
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
                f(k, hnd))
              +hrf = sb.thd3({Mc.Img.trie.get(k, seen) == None{} : Maybe<&2, U32>},
                {El.Book.get(ds, k) == El.Book.get(Con{Bk.Def{k, T, v, o}, rds}, k) : Maybe<Bk.Def>},
                {Mc.Img.ref(SL.sl.es(ds), k) == Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{k, T, v, o}, rds}, a), k) : U32},
                f(k, hnd))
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
              SBT.O{k, T, o, v, a, cid, bud, seen, cg, meta, funcs, reqs, ar, qm, dp, cf, ue, ul, hnt, body, mr,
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
    case Con{Bk.Def{+k, +T, +v, +o}, +rds} Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs}:
      +ids = SL.sl.ids(ds)
      +refs = SL.sl.refs(ds)
      +rc = SL.sl.rc(ds)
      +consts = SL.sl.consts(ds)
      +upto = U32.add(a, Mc.Img.size(v))
      +sz = U32.sub(upto, a)
      +acc0 : Cg.Cg.LoopAcc = Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs}
      +acc1 = Cg.Cg.compile_def(k, v, a, sz, ids, refs, rc, consts, acc0)
      +reqs1 = SL.sl.collect.def(k, v, a, sz, ids, refs, rc, consts, acc0, reqs)
      +hpre1 = SL.sl.collect.def.prefix(k, v, a, sz, ids, refs, rc, consts, acc0, reqs)
      +hacc1 : SL.SL.AccSem(reqs1, acc1, reqs1) =
        SL.sl.compile_def.ok(k, v, a, sz, ids, refs, rc, consts, acc0, reqs, reqs1,
          sb.accsem.ext(reqs, reqs1, hpre1, acc0, reqs, hacc), SL.sl.prefix.refl(reqs1))
      +hseen1 : SBT.Seen<ds, sb.acc.seen(acc1), rds, upto> =
        %Equal.sym(Mc.Img.Trie, sb.acc.seen(acc1), Mc.Img.trie.add(seen, k, 1),
          sb.seen.def(k, v, a, sz, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs)) :
          SBT.Seen<ds, _, rds, upto>
        sb.seen.step(ds, seen, k, T, v, o, rds, a, hseen)
      +hml1 = Img.SI.meta_low.step(ds, SL.sl.prims(ds), k, v, a, sz, ids, refs, rc, consts, acc0, hml)
      +hfp : SL.sl.IsPrefix(reqs1, SL.sl.reqs(ds)) =
        %hfin : SL.sl.IsPrefix(reqs1, _)
        SL.sl.collect.fwd.prefix(rds, Mc.Img.defs(rds, upto), ids, refs, rc, consts, acc1, reqs1)
      ST.st.or_elim({reqs1 == reqs : List<&2, SL.SL.Req>},
        SBT.Com<k, v, a, ids, refs, rc, consts, cid, seen, cg, meta, reqs, reqs1>,
        SBT.O<ds, i, r>,
        sb.com.def(k, v, a, sz, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs),
        e0 =>
          sb.find(rds, upto, ds, acc1, reqs1, i, r, hacc1, hseen1, hml1, hfin, hget,
            (%Equal.sym(List<&2, SL.SL.Req>, reqs1, reqs, e0) : {Nat.is_le(List.length(&2, SL.SL.Req, _), i) == True{} : Bool}; hle)),
        c => sb.com.step(ds, i, r, k, T, v, o, rds, a, cid, bud, seen, cg, meta, funcs, reqs, reqs1, c,
          hacc, hseen, hml, hfp, hget, hle,
          +hle1 => sb.find(rds, upto, ds, acc1, reqs1, i, r, hacc1, hseen1, hml1, hfin, hget, hle1)))

def sb.origin(+ds: List<&2, Bk.Def>, +i: Nat, +r: SL.SL.Req,
  +hget: {List.get(&2, SL.SL.Req, SL.sl.reqs(ds), i) == Some{r} : Maybe<&2, SL.SL.Req>}) -> SBT.O<ds, i, r>:
  sb.find(ds, Mc.I.book(), ds, SL.sl.init(ds), Nil{}, i, r, SL.sl.init.sem(ds), sb.seen.init(ds),
    Img.SI.meta_low.init(ds, SL.sl.refs(ds)), {==}, hget, {==})
