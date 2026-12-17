# compiler: semantic proof of the Codegen compile loop and dispatch table
# ======================================================================
#
# Proves the compile-loop invariant that Cg.compile_defs / Cg.compile build
# a DispatchMapOk table, with the per-definition body proof (SS.FuncOk)
# taken as a premise. The final theorem has the type of cg.dispatch.ok
# (Codegen/runs_as_eval.bend), given that premise.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Cir/simulation_numbers.bend as Z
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
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./valid.bend as VL
import ./valid_stmt.bend as VS

# =============================================================================
# 1. Compile projections (same definitions as CgAcc / CgMeta / CgExtra / CgTrie)
# =============================================================================

def sl.es(+ds: List<&2, Bk.Def>) -> List<&2, Mc.Img.Def>:
  Mc.Img.defs(ds, Mc.I.book())

def sl.ids(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})

def sl.refs(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Mc.Img.refs(sl.es(ds), Mc.Img.Trie.none{})

def sl.rc(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Cg.Cg.ref_scan.defs(ds, sl.es(ds), Mc.Img.Trie.none{})

def sl.prims(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Mc.Img.prims(ds, sl.refs(ds))

def sl.consts(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Cg.Cg.consts.go(ds, sl.es(ds), Mc.Img.Trie.none{})

def sl.acc(+ds: List<&2, Bk.Def>) -> Cg.Cg.LoopAcc:
  Cg.Cg.compile_defs(ds, sl.es(ds), sl.ids(ds), sl.refs(ds), sl.rc(ds), sl.consts(ds),
    Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, sl.prims(ds), Nil{}})

def sl.acc.cg(a: Cg.Cg.LoopAcc) -> Mc.Img.Trie:
  match a:
    case Cg.Cg.LoopAcc{_, _, _, cg, _, _}:
      cg

def sl.acc.meta(a: Cg.Cg.LoopAcc) -> Mc.Img.Trie:
  match a:
    case Cg.Cg.LoopAcc{_, _, _, _, meta, _}:
      meta

def sl.acc.funcs(a: Cg.Cg.LoopAcc) -> List<&2, Cg.Cg.Compiled>:
  match a:
    case Cg.Cg.LoopAcc{_, _, _, _, _, rev_fs}:
      rev_fs

def sl.cg(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  sl.acc.cg(sl.acc(ds))

def sl.meta(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  sl.acc.meta(sl.acc(ds))

def sl.fs(+ds: List<&2, Bk.Def>) -> List<&2, Cg.Cg.Compiled>:
  List.reverse(&2, Cg.Cg.Compiled, sl.acc.funcs(sl.acc(ds)))

def sl.extra(+ds: List<&2, Bk.Def>) -> List<&2, Cr.Cir.Func>:
  Con{Cg.Cg.make_dispatch(sl.fs(ds)), Cg.Cg.extract_funcs(sl.fs(ds))}

def sl.cells(+ds: List<&2, Bk.Def>) -> List<&2, Cr.Cir.Cell>:
  CgS.Result.cells(Cg.Cg.compile(ds))

# =============================================================================
# 2. Requests: the data of one committed compiled definition
# =============================================================================

type SL.Req is Data:
  SL.Req{cid: U32, k: List<&2, Word(8n)>, ar: Nat, qm: U32, ul: Bool, body: Cr.Cir.Stmt, mr: Nat}

def sl.req.fn(r: SL.Req) -> Cr.Cir.Func:
  match r:
    case SL.Req{_, _, +ar, _, +ul, +body, +mr}:
      Cr.Cir.Func{ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), Cg.Cg.wrap_body(ar, ul, body),
        [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}

def sl.req.comp(r: SL.Req) -> Cg.Cg.Compiled:
  match r:
    case SL.Req{_, _, +ar, _, _, _, _}:
      Cg.Cg.Compiled{sl.req.fn(r), ar}

def sl.comps(rs: List<&2, SL.Req>) -> List<&2, Cg.Cg.Compiled>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r, rest}:
      Con{sl.req.comp(r), sl.comps(rest)}

# =============================================================================
# 3. The pure mirror of the compile loop: collect the requests in order
# =============================================================================

def sl.collect.commit(ok: Bool, +r: SL.Req, +reqs: List<&2, SL.Req>) -> List<&2, SL.Req>:
  match ok:
    case False{}:
      reqs
    case True{}:
      List.append(&2, SL.Req, reqs, Con{r, Nil{}})

def sl.collect.built(
  res: Maybe<&2, Cg.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +cid: U32, +bud: U32, +reqs: List<&2, SL.Req>
) -> List<&2, SL.Req>:
  match res:
    case None{}:
      reqs
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      sl.collect.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n),
        SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}, reqs)

def sl.collect.sig(
  sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.Req>
) -> List<&2, SL.Req>:
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      sl.collect.built(
        Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, ar, qm, cid, bud, reqs)
    case Cg.Cg.SigRes.bad{}:
      reqs
    case Cg.Cg.SigRes.any{}:
      reqs

def sl.collect.if(
  ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.Req>
) -> List<&2, SL.Req>:
  match ok:
    case False{}:
      reqs
    case True{}:
      sl.collect.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)

def sl.collect.def(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.Req>
) -> List<&2, SL.Req>:
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, funcs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +b_pre = Bool.not(is_dup) && Bool.not(is_prim) && U32.is_le(sz, 640)
      +b_lt = U32.is_lt(cid, 8000)
      +b_post = Cg.Cg.takes_term(v)
      sl.collect.if(b_pre && b_lt && b_post,
        k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, reqs)

def sl.collect.fwd(
  dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.Req>
) -> List<&2, SL.Req>:
  match dl el:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      +reqs1 = sl.collect.def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, reqs)
      sl.collect.fwd(rds, res, ids, refs, rc, consts, acc1, reqs1)
    case Nil{} _:
      reqs
    case Con{_, _} Nil{}:
      reqs

# =============================================================================
# 4. List and prefix helpers
# =============================================================================

def sl.app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r}, List.append(&2, A, rest, Nil{}), rest, sl.app_nil(A, rest))

def sl.app_assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r},
        List.append(&2, A, List.append(&2, A, rest, ys), zs),
        List.append(&2, A, rest, List.append(&2, A, ys, zs)),
        sl.app_assoc(A, rest, ys, zs))

def sl.len_app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, v => 1n+v,
        List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)),
        sl.len_app(A, rest, ys))

def sl.rev_go_app(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.reverse.go(&2, A, xs, acc) == List.append(&2, A, List.reverse.go(&2, A, xs, Nil{}), acc) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +ih1 = sl.rev_go_app(A, rest, Con{x, acc})
      +ih2 = sl.rev_go_app(A, rest, Con{x, Nil{}})
      +e1 : {List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}) ==
             List.append(&2, A, List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), acc) : List<&2, A>} =
        Equal.sym(List<&2, A>,
          List.append(&2, A, List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), acc),
          List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}),
          sl.app_assoc(A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}, acc))
      +e2 = Equal.cong(List<&2, A>, List<&2, A>, v => List.append(&2, A, v, acc),
        List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}),
        List.reverse.go(&2, A, rest, Con{x, Nil{}}),
        Equal.sym(List<&2, A>, List.reverse.go(&2, A, rest, Con{x, Nil{}}),
          List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), ih2))
      Equal.trans(List<&2, A>, List.reverse.go(&2, A, rest, Con{x, acc}),
        List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}),
        List.append(&2, A, List.reverse.go(&2, A, rest, Con{x, Nil{}}), acc),
        ih1, Equal.trans(List<&2, A>,
          List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}),
          List.append(&2, A, List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), acc),
          List.append(&2, A, List.reverse.go(&2, A, rest, Con{x, Nil{}}), acc), e1, e2))

def sl.rev_app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.reverse(&2, A, List.append(&2, A, xs, ys)) == List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, xs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      Equal.sym(List<&2, A>, List.append(&2, A, List.reverse(&2, A, ys), Nil{}), List.reverse(&2, A, ys), sl.app_nil(A, List.reverse(&2, A, ys)))
    case Con{+x, +rest}:
      +ih = sl.rev_app(A, rest, ys)
      +e1 = sl.rev_go_app(A, List.append(&2, A, rest, ys), Con{x, Nil{}})
      +e2 = Equal.cong(List<&2, A>, List<&2, A>, v => List.append(&2, A, v, Con{x, Nil{}}),
        List.reverse(&2, A, List.append(&2, A, rest, ys)),
        List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, rest)), ih)
      +e3 = sl.app_assoc(A, List.reverse(&2, A, ys), List.reverse(&2, A, rest), Con{x, Nil{}})
      +e4 = Equal.cong(List<&2, A>, List<&2, A>, v => List.append(&2, A, List.reverse(&2, A, ys), v),
        List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}}),
        List.reverse.go(&2, A, rest, Con{x, Nil{}}),
        Equal.sym(List<&2, A>, List.reverse.go(&2, A, rest, Con{x, Nil{}}),
          List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}}), sl.rev_go_app(A, rest, Con{x, Nil{}})))
      Equal.trans(List<&2, A>, List.reverse(&2, A, Con{x, List.append(&2, A, rest, ys)}),
        List.append(&2, A, List.reverse(&2, A, List.append(&2, A, rest, ys)), Con{x, Nil{}}),
        List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, Con{x, rest})),
        e1, Equal.trans(List<&2, A>,
          List.append(&2, A, List.reverse(&2, A, List.append(&2, A, rest, ys)), Con{x, Nil{}}),
          List.append(&2, A, List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, rest)), Con{x, Nil{}}),
          List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, Con{x, rest})),
          e2, Equal.trans(List<&2, A>,
            List.append(&2, A, List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, rest)), Con{x, Nil{}}),
            List.append(&2, A, List.reverse(&2, A, ys), List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}})),
            List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, Con{x, rest})), e3, e4)))

def sl.rev_len_go(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.length(&2, A, List.reverse.go(&2, A, xs, acc)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, List.length(&2, A, List.reverse.go(&2, A, rest, Con{x, acc})),
        Nat.add(List.length(&2, A, rest), 1n+List.length(&2, A, acc)),
        1n+Nat.add(List.length(&2, A, rest), List.length(&2, A, acc)),
        sl.rev_len_go(A, rest, Con{x, acc}),
        N.add_succ_r(List.length(&2, A, rest), List.length(&2, A, acc)))

def sl.rev_len(-A: Data, +xs: List<&2, A>) ->
  {List.length(&2, A, List.reverse(&2, A, xs)) == List.length(&2, A, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, A, List.reverse(&2, A, xs)), Nat.add(List.length(&2, A, xs), 0n), List.length(&2, A, xs),
    sl.rev_len_go(A, xs, Nil{}), N.add_zero(List.length(&2, A, xs)))

def sl.rev_snoc(-A: Data, xs: List<&2, A>, +x: A) ->
  {List.reverse(&2, A, List.append(&2, A, xs, Con{x, Nil{}})) == Con{x, List.reverse(&2, A, xs)} : List<&2, A>}:
  sl.rev_app(A, xs, Con{x, Nil{}})

def sl.rev_rev(-A: Data, xs: List<&2, A>) -> {List.reverse(&2, A, List.reverse(&2, A, xs)) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +ih = sl.rev_rev(A, rest)
      +er : {List.reverse(&2, A, List.reverse(&2, A, Con{x, rest})) ==
             List.reverse(&2, A, List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}})) : List<&2, A>} =
        Equal.cong(List<&2, A>, List<&2, A>, z => List.reverse(&2, A, z),
          List.reverse(&2, A, Con{x, rest}),
          List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}}),
          sl.rev_go_app(A, rest, Con{x, Nil{}}))
      Equal.trans(List<&2, A>, List.reverse(&2, A, List.reverse(&2, A, Con{x, rest})),
        List.reverse(&2, A, List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}})),
        Con{x, rest},
        er,
        Equal.trans(List<&2, A>, List.reverse(&2, A, List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}})),
          Con{x, List.reverse(&2, A, List.reverse(&2, A, rest))},
          Con{x, rest},
          sl.rev_snoc(A, List.reverse(&2, A, rest), x),
          Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r},
            List.reverse(&2, A, List.reverse(&2, A, rest)), rest, ih)))

def sl.get_app_r(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +i: Nat) ->
  {List.get(&2, A, List.append(&2, A, xs, ys), Nat.add(List.length(&2, A, xs), i)) == List.get(&2, A, ys, i) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      sl.get_app_r(A, rest, ys, i)

def sl.comps_app(xs: List<&2, SL.Req>, +ys: List<&2, SL.Req>) ->
  {sl.comps(List.append(&2, SL.Req, xs, ys)) ==
   List.append(&2, Cg.Cg.Compiled, sl.comps(xs), sl.comps(ys)) : List<&2, Cg.Cg.Compiled>}:
  match xs:
    case Nil{}:
      {==}
    case Con{r, rest}:
      Equal.cong(List<&2, Cg.Cg.Compiled>, List<&2, Cg.Cg.Compiled>, z => Con{sl.req.comp(r), z},
        sl.comps(List.append(&2, SL.Req, rest, ys)),
        List.append(&2, Cg.Cg.Compiled, sl.comps(rest), sl.comps(ys)),
        sl.comps_app(rest, ys))

def sl.comps_len(rs: List<&2, SL.Req>) ->
  {List.length(&2, Cg.Cg.Compiled, sl.comps(rs)) == List.length(&2, SL.Req, rs) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, Cg.Cg.Compiled, sl.comps(rest)), List.length(&2, SL.Req, rest), sl.comps_len(rest))

# =============================================================================
# 5. Prefix of requests
# =============================================================================

def sl.IsPrefix(xs: List<&2, SL.Req>, ys: List<&2, SL.Req>) -> Data:
  Sigma<&2, &2, List<&2, SL.Req>, rest =>
    {List.append(&2, SL.Req, xs, rest) == ys : List<&2, SL.Req>}>

def sl.prefix.refl(+xs: List<&2, SL.Req>) -> sl.IsPrefix(xs, xs):
  (Nil{}, sl.app_nil(SL.Req, xs))

def sl.prefix.snoc(+xs: List<&2, SL.Req>, +r: SL.Req) ->
  sl.IsPrefix(xs, List.append(&2, SL.Req, xs, Con{r, Nil{}})):
  (Con{r, Nil{}}, {==})

def sl.prefix.trans(
  +xs: List<&2, SL.Req>, +ys: List<&2, SL.Req>, +zs: List<&2, SL.Req>,
  hxy: sl.IsPrefix(xs, ys), hyz: sl.IsPrefix(ys, zs)
) -> sl.IsPrefix(xs, zs):
  (+r1, e1) = hxy
  (+r2, e2) = hyz
  (List.append(&2, SL.Req, r1, r2),
   Equal.trans(List<&2, SL.Req>,
     List.append(&2, SL.Req, xs, List.append(&2, SL.Req, r1, r2)),
     List.append(&2, SL.Req, List.append(&2, SL.Req, xs, r1), r2),
     zs,
     Equal.sym(List<&2, SL.Req>,
       List.append(&2, SL.Req, List.append(&2, SL.Req, xs, r1), r2),
       List.append(&2, SL.Req, xs, List.append(&2, SL.Req, r1, r2)),
       sl.app_assoc(SL.Req, xs, r1, r2)),
     Equal.trans(List<&2, SL.Req>,
       List.append(&2, SL.Req, List.append(&2, SL.Req, xs, r1), r2),
       List.append(&2, SL.Req, ys, r2), zs,
       Equal.cong(List<&2, SL.Req>, List<&2, SL.Req>, z => List.append(&2, SL.Req, z, r2),
         List.append(&2, SL.Req, xs, r1), ys, e1),
       e2)))

def sl.collect.commit.prefix(ok: Bool, +r: SL.Req, +reqs: List<&2, SL.Req>) ->
  sl.IsPrefix(reqs, sl.collect.commit(ok, r, reqs)):
  match ok:
    case False{}:
      sl.prefix.refl(reqs)
    case True{}:
      sl.prefix.snoc(reqs, r)

def sl.collect.built.prefix(
  res: Maybe<&2, Cg.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +cid: U32, +bud: U32, +reqs: List<&2, SL.Req>
) -> sl.IsPrefix(reqs, sl.collect.built(res, k, ar, qm, cid, bud, reqs)):
  match res:
    case None{}:
      sl.prefix.refl(reqs)
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      sl.collect.commit.prefix(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n),
        SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}, reqs)

def sl.collect.sig.prefix(
  sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.Req>
) -> sl.IsPrefix(reqs, sl.collect.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)):
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      sl.collect.built.prefix(
        Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, ar, qm, cid, bud, reqs)
    case Cg.Cg.SigRes.bad{}:
      sl.prefix.refl(reqs)
    case Cg.Cg.SigRes.any{}:
      sl.prefix.refl(reqs)

def sl.collect.if.prefix(
  ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.Req>
) -> sl.IsPrefix(reqs, sl.collect.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)):
  match ok:
    case False{}:
      sl.prefix.refl(reqs)
    case True{}:
      sl.collect.sig.prefix(Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)

def sl.collect.def.prefix(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.Req>
) -> sl.IsPrefix(reqs, sl.collect.def(k, v, at, sz, ids, refs, rc, consts, acc, reqs)):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, funcs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +b_pre = Bool.not(is_dup) && Bool.not(is_prim) && U32.is_le(sz, 640)
      +b_lt = U32.is_lt(cid, 8000)
      +b_post = Cg.Cg.takes_term(v)
      sl.collect.if.prefix(b_pre && b_lt && b_post,
        k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, reqs)

def sl.collect.fwd.prefix(
  dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.Req>
) -> sl.IsPrefix(reqs, sl.collect.fwd(dl, el, ids, refs, rc, consts, acc, reqs)):
  match dl el:
    case Con{Bk.Def{+k, _, +v, _}, +rds} Con{Mc.Img.Def{_, +at, +upto}, +res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      +reqs1 = sl.collect.def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, reqs)
      sl.prefix.trans(reqs, reqs1, sl.collect.fwd(rds, res, ids, refs, rc, consts, acc1, reqs1),
        sl.collect.def.prefix(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, reqs),
        sl.collect.fwd.prefix(rds, res, ids, refs, rc, consts, acc1, reqs1))
    case Nil{} _:
      sl.prefix.refl(reqs)
    case Con{_, _} Nil{}:
      sl.prefix.refl(reqs)

# =============================================================================
# 6. Key-aware universal predicate on tries
# =============================================================================

def sl.bucket.allk(
  -P: List<&2, Word(8n)> -> U32 -> Data, es: List<&2, Mc.Img.Entry>
) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Mc.Img.Entry{+k, +v}, rest}:
      Sigma<&2, &2, P(k, v), _ => sl.bucket.allk(P, rest)>

def sl.trie.allk(
  -P: List<&2, Word(8n)> -> U32 -> Data, t: Mc.Img.Trie
) -> Data:
  match t:
    case Mc.Img.Trie.none{}:
      Unit
    case Mc.Img.Trie.leaf{es}:
      sl.bucket.allk(P, es)
    case Mc.Img.Trie.node{+c0, +c1, +c2, +c3}:
      Sigma<&2, &2, sl.trie.allk(P, c0), _ =>
      Sigma<&2, &2, sl.trie.allk(P, c1), _ =>
      Sigma<&2, &2, sl.trie.allk(P, c2), _ =>
        sl.trie.allk(P, c3)>>>

def sl.trie.allk.put_at.none(
  -P: List<&2, Word(8n)> -> U32 -> Data, b0: Bool, b1: Bool,
  +rec: Mc.Img.Trie, hrec: sl.trie.allk(P, rec)
) -> sl.trie.allk(P, Mc.Img.trie.set4(b0, b1, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, rec)):
  match b0 b1:
    case False{} False{}:
      (hrec, (Unit{}, (Unit{}, Unit{})))
    case True{} False{}:
      (Unit{}, (hrec, (Unit{}, Unit{})))
    case False{} True{}:
      (Unit{}, (Unit{}, (hrec, Unit{})))
    case True{} True{}:
      (Unit{}, (Unit{}, (Unit{}, hrec)))

def sl.trie.allk.put_at.node(
  -P: List<&2, Word(8n)> -> U32 -> Data, +p: Nat, +h2: U32, b0: Bool, b1: Bool,
  +c0: Mc.Img.Trie, +c1: Mc.Img.Trie, +c2: Mc.Img.Trie, +c3: Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +v: U32,
  h0: sl.trie.allk(P, c0), h1: sl.trie.allk(P, c1), h2p: sl.trie.allk(P, c2), h3: sl.trie.allk(P, c3),
  go: @t:Mc.Img.Trie -> sl.trie.allk(P, t) -> sl.trie.allk(P, Mc.Img.trie.put_at(p, h2, t, k, v))
) -> sl.trie.allk(P, Mc.Img.trie.set4(b0, b1, c0, c1, c2, c3,
       Mc.Img.trie.put_at(p, h2, Mc.Img.trie.pick(b0, b1, c0, c1, c2, c3), k, v))):
  match b0 b1:
    case False{} False{}:
      (go(c0, h0), (h1, (h2p, h3)))
    case True{} False{}:
      (h0, (go(c1, h1), (h2p, h3)))
    case False{} True{}:
      (h0, (h1, (go(c2, h2p), h3)))
    case True{} True{}:
      (h0, (h1, (h2p, go(c3, h3))))

def sl.trie.allk.put_at(
  -P: List<&2, Word(8n)> -> U32 -> Data, +depth: Nat, +h: U32, t: Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +v: U32,
  ht: sl.trie.allk(P, t), hv: P(k, v)
) -> sl.trie.allk(P, Mc.Img.trie.put_at(depth, h, t, k, v)):
  match depth t:
    case 0n Mc.Img.Trie.none{}:
      (hv, Unit{})
    case 0n Mc.Img.Trie.leaf{es}:
      (hv, ht)
    case 0n Mc.Img.Trie.node{_, _, _, _}:
      (hv, Unit{})
    case 1n+p Mc.Img.Trie.none{}:
      sl.trie.allk.put_at.none(P, U32.is_ne(U32.and(h, 1), 0), U32.is_ne(U32.and(h, 2), 0),
        Mc.Img.trie.put_at(p, U32.shrn(h, 2n), Mc.Img.Trie.none{}, k, v),
        sl.trie.allk.put_at(P, p, U32.shrn(h, 2n), Mc.Img.Trie.none{}, k, v, Unit{}, hv))
    case 1n+p Mc.Img.Trie.leaf{es}:
      (hv, ht)
    case 1n+p Mc.Img.Trie.node{+c0, +c1, +c2, +c3}:
      (h0, (h1, (h2p, h3))) = ht
      sl.trie.allk.put_at.node(P, p, U32.shrn(h, 2n), U32.is_ne(U32.and(h, 1), 0), U32.is_ne(U32.and(h, 2), 0),
        c0, c1, c2, c3, k, v, h0, h1, h2p, h3,
        sub => hsub => sl.trie.allk.put_at(P, p, U32.shrn(h, 2n), sub, k, v, hsub, hv))

def sl.trie.allk.add.if(
  -P: List<&2, Word(8n)> -> U32 -> Data, r: Maybe<&2, U32>, +t: Mc.Img.Trie, +h: U32,
  +k: List<&2, Word(8n)>, +v: U32,
  ht: sl.trie.allk(P, t), hv: P(k, v)
) -> sl.trie.allk(P, Mc.Img.trie.add.if(r, t, h, k, v)):
  match r:
    case None{}:
      sl.trie.allk.put_at(P, 5n, h, t, k, v, ht, hv)
    case Some{_}:
      ht

def sl.trie.allk.add(
  -P: List<&2, Word(8n)> -> U32 -> Data, +t: Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +v: U32,
  ht: sl.trie.allk(P, t), hv: P(k, v)
) -> sl.trie.allk(P, Mc.Img.trie.add(t, k, v)):
  +h = Mc.Img.hash(k, 5381)
  sl.trie.allk.add.if(P, Mc.Img.bucket.get(Mc.Img.trie.at(5n, h, t), k), t, h, k, v, ht, hv)

def sl.trie.allk.at.node(
  -P: List<&2, Word(8n)> -> U32 -> Data, +p: Nat, +h2: U32, b0: Bool, b1: Bool,
  +c0: Mc.Img.Trie, +c1: Mc.Img.Trie, +c2: Mc.Img.Trie, +c3: Mc.Img.Trie,
  h0: sl.trie.allk(P, c0), h1: sl.trie.allk(P, c1), h2p: sl.trie.allk(P, c2), h3: sl.trie.allk(P, c3),
  go: @t:Mc.Img.Trie -> sl.trie.allk(P, t) -> sl.bucket.allk(P, Mc.Img.trie.at(p, h2, t))
) -> sl.bucket.allk(P, Mc.Img.trie.at(p, h2, Mc.Img.trie.pick(b0, b1, c0, c1, c2, c3))):
  match b0 b1:
    case False{} False{}:
      go(c0, h0)
    case True{} False{}:
      go(c1, h1)
    case False{} True{}:
      go(c2, h2p)
    case True{} True{}:
      go(c3, h3)

def sl.trie.allk.at(
  -P: List<&2, Word(8n)> -> U32 -> Data, +depth: Nat, +h: U32,
  t: Mc.Img.Trie, ht: sl.trie.allk(P, t)
) -> sl.bucket.allk(P, Mc.Img.trie.at(depth, h, t)):
  match depth t:
    case _ Mc.Img.Trie.none{}:
      Unit{}
    case _ Mc.Img.Trie.leaf{es}:
      ht
    case 0n Mc.Img.Trie.node{_, _, _, _}:
      Unit{}
    case 1n+p Mc.Img.Trie.node{+c0, +c1, +c2, +c3}:
      (h0, (h1, (h2p, h3))) = ht
      sl.trie.allk.at.node(P, p, U32.shrn(h, 2n), U32.is_ne(U32.and(h, 1), 0), U32.is_ne(U32.and(h, 2), 0),
        c0, c1, c2, c3, h0, h1, h2p, h3,
        sub => hsub => sl.trie.allk.at(P, p, U32.shrn(h, 2n), sub, hsub))

def sl.entry.key.cong(
  -P: List<&2, Word(8n)> -> U32 -> Data,
  +ek: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +nv: U32,
  +hf: {Sd.Name.is_eq(ek, k) == True{} : Bool}, hnv: P(ek, nv)
) -> P(k, nv):
  +e = CP.canon.name.is_eq.ok(ek, k, hf)
  %e : P(_, nv)
  hnv

def sl.bucket.allk.get.go(
  -P: List<&2, Word(8n)> -> U32 -> Data,
  es: List<&2, Mc.Img.Entry>, +k: List<&2, Word(8n)>,
  found: Bool, +v: U32, h0: P(k, 0),
  hv: {found == True{} : Bool} -> P(k, v),
  hes: sl.bucket.allk(P, es)
) -> P(k, Mc.Img.trie.find.of(Mc.Img.bucket.get.go(es, k, found, v))):
  match es found:
    case _ True{}:
      hv({==})
    case Nil{} False{}:
      h0
    case Con{Mc.Img.Entry{+ek, +nv}, rest} False{}:
      (hnv, hrest) = hes
      sl.bucket.allk.get.go(P, rest, k, Sd.Name.is_eq(ek, k), nv, h0,
        hf => sl.entry.key.cong(P, ek, k, nv, hf, hnv), hrest)

def sl.trie.allk.find(
  -P: List<&2, Word(8n)> -> U32 -> Data,
  +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, h0: P(k, 0), ht: sl.trie.allk(P, t)
) -> P(k, Mc.Img.trie.find(t, k)):
  +es = Mc.Img.trie.at(5n, Mc.Img.hash(k, 5381), t)
  sl.bucket.allk.get.go(P, es, k, False{}, 0, h0,
    hf => K.bool.ff(P(k, 0), hf),
    sl.trie.allk.at(P, 5n, Mc.Img.hash(k, 5381), t, ht))

# =============================================================================
# 7. The structural predicate stored in the cg trie
# =============================================================================

def sl.req.cid(r: SL.Req) -> U32:
  match r:
    case SL.Req{cid, _, _, _, _, _, _}:
      cid

def sl.req.k(r: SL.Req) -> List<&2, Word(8n)>:
  match r:
    case SL.Req{_, k, _, _, _, _, _}:
      k

def sl.req.ar(r: SL.Req) -> Nat:
  match r:
    case SL.Req{_, _, ar, _, _, _, _}:
      ar

def sl.req.qm(r: SL.Req) -> U32:
  match r:
    case SL.Req{_, _, _, qm, _, _, _}:
      qm

def sl.Facts(
  +finalReqs: List<&2, SL.Req>, +k: List<&2, Word(8n)>, +info: U32, r: SL.Req
) -> Data:
  Sigma<&2, &2, {Cg.Cg.info.id(info) == sl.req.cid(r) : U32}, _ =>
  Sigma<&2, &2, {Cg.Cg.info.arity(info) == sl.req.ar(r) : Nat}, _ =>
  Sigma<&2, &2, {Cg.Cg.info.qmask(info) == sl.req.qm(r) : U32}, _ =>
  Sigma<&2, &2, {Nat.is_ge(Cg.Cg.info.arity(info), 1n) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Sd.Name.is_eq(sl.req.k(r), k) == True{} : Bool}, _ =>
  Sigma<&2, &2, {List.get(&2, SL.Req, finalReqs, U32.to_nat(U32.sub(sl.req.cid(r), 1))) == Some{r} : Maybe<&2, SL.Req>}, _ =>
    {U32.to_nat(U32.add(7, sl.req.cid(r))) == Nat.add(8n, U32.to_nat(U32.sub(sl.req.cid(r), 1))) : Nat}>>>>>>>

def sl.EntryData.of(
  z: Bool, +finalReqs: List<&2, SL.Req>, +k: List<&2, Word(8n)>, +info: U32
) -> Data:
  match z:
    case True{}:
      Unit
    case False{}:
      Sigma<&2, &2, SL.Req, r => sl.Facts(finalReqs, k, info, r)>

def sl.EntryData(
  +finalReqs: List<&2, SL.Req>, +k: List<&2, Word(8n)>, +info: U32
) -> Data:
  sl.EntryData.of(U32.is_zero(info), finalReqs, k, info)

# =============================================================================
# 8. Arithmetic helpers for the commit step
# =============================================================================

def sl.big() -> VL.BigOk(1n, 1024, 8000, 8192, 65536):
  ({==}, ({==}, (VL.val_1024(), ({==}, ({==}, (VL.val_8192(), N.val_65536()))))))

def sl.add7_nat(+cid: U32, +hlt: {U32.is_lt(cid, 8000) == True{} : Bool}) ->
  {U32.to_nat(U32.add(7, cid)) == Nat.add(7n, U32.to_nat(cid)) : Nat}:
  VL.u32.add7_nat(cid, 1n, 1024, 8000, 8192, 65536, sl.big(), hlt)

def sl.cid_le1(
  +cid: U32, +len: Nat, +hcid: {U32.to_nat(cid) == 1n+len : Nat}
) -> N.Le(1n, U32.to_nat(cid)):
  N.le_rw_r(1n, 1n+len, U32.to_nat(cid), Equal.sym(Nat, U32.to_nat(cid), 1n+len, hcid),
    N.le_add_r(1n, len))

def sl.cid_nz(
  +cid: U32, +len: Nat, +hcid: {U32.to_nat(cid) == 1n+len : Nat}
) -> {U32.is_zero(cid) == False{} : Bool}:
  Z.nz.to(cid, sl.cid_le1(cid, len, hcid))

def sl.sub1_len(
  +cid: U32, +len: Nat, +hcid: {U32.to_nat(cid) == 1n+len : Nat}
) -> {U32.to_nat(U32.sub(cid, 1)) == len : Nat}:
  +hdec : {1n+U32.to_nat(U32.sub(cid, 1)) == U32.to_nat(cid) : Nat} =
    IP.st.dec.nat(cid, sl.cid_le1(cid, len, hcid))
  IP.st.succ.inj(U32.to_nat(U32.sub(cid, 1)), len,
    Equal.trans(Nat, 1n+U32.to_nat(U32.sub(cid, 1)), U32.to_nat(cid), 1n+len, hdec, hcid))

def sl.add7_sub_idx(
  +cid: U32, +len: Nat,
  +hcid: {U32.to_nat(cid) == 1n+len : Nat},
  +hlt: {U32.is_lt(cid, 8000) == True{} : Bool}
) -> {U32.to_nat(U32.add(7, cid)) == Nat.add(8n, U32.to_nat(U32.sub(cid, 1))) : Nat}:
  +e7 = sl.add7_nat(cid, hlt)
  +esub = sl.sub1_len(cid, len, hcid)
  +eL : {U32.to_nat(U32.add(7, cid)) == Nat.add(7n, 1n+len) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(7, cid)), Nat.add(7n, U32.to_nat(cid)), Nat.add(7n, 1n+len),
      e7, Equal.cong(Nat, Nat, z => Nat.add(7n, z), U32.to_nat(cid), 1n+len, hcid))
  +eR : {Nat.add(8n, len) == Nat.add(8n, U32.to_nat(U32.sub(cid, 1))) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(8n, z), len, U32.to_nat(U32.sub(cid, 1)),
      Equal.sym(Nat, U32.to_nat(U32.sub(cid, 1)), len, esub))
  Equal.trans(Nat, U32.to_nat(U32.add(7, cid)), Nat.add(7n, 1n+len), Nat.add(8n, U32.to_nat(U32.sub(cid, 1))),
    eL,
    Equal.trans(Nat, Nat.add(7n, 1n+len), Nat.add(8n, len), Nat.add(8n, U32.to_nat(U32.sub(cid, 1))),
      Equal.sym(Nat, Nat.add(8n, len), Nat.add(7n, 1n+len), N.add_assoc(7n, 1n, len)), eR))

def sl.hcid_inc(
  +cid: U32, +reqs: List<&2, SL.Req>, +r: SL.Req,
  +hcid: {U32.to_nat(cid) == 1n+List.length(&2, SL.Req, reqs) : Nat},
  +hlt: {U32.is_lt(cid, 8000) == True{} : Bool}
) -> {U32.to_nat(U32.inc(cid)) ==
      1n+List.length(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}})) : Nat}:
  +einc : {U32.to_nat(U32.inc(cid)) == 1n+U32.to_nat(cid) : Nat} =
    IP.img.u32.inc_nat(cid, 8000, Z.lt.of(cid, 8000, hlt))
  +elen0 : {List.length(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}})) ==
            Nat.add(List.length(&2, SL.Req, reqs), 1n) : Nat} =
    sl.len_app(SL.Req, reqs, Con{r, Nil{}})
  +elen1 : {Nat.add(List.length(&2, SL.Req, reqs), 1n) == 1n+List.length(&2, SL.Req, reqs) : Nat} =
    Equal.trans(Nat, Nat.add(List.length(&2, SL.Req, reqs), 1n),
      1n+Nat.add(List.length(&2, SL.Req, reqs), 0n),
      1n+List.length(&2, SL.Req, reqs),
      N.add_succ_r(List.length(&2, SL.Req, reqs), 0n),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(List.length(&2, SL.Req, reqs), 0n),
        List.length(&2, SL.Req, reqs), N.add_zero(List.length(&2, SL.Req, reqs))))
  +elen : {List.length(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}})) ==
           1n+List.length(&2, SL.Req, reqs) : Nat} =
    Equal.trans(Nat, List.length(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}})),
      Nat.add(List.length(&2, SL.Req, reqs), 1n), 1n+List.length(&2, SL.Req, reqs), elen0, elen1)
  Equal.trans(Nat, U32.to_nat(U32.inc(cid)), 1n+U32.to_nat(cid),
    1n+List.length(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}})),
    einc,
    Equal.trans(Nat, 1n+U32.to_nat(cid), 1n+(1n+List.length(&2, SL.Req, reqs)),
      1n+List.length(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}})),
      Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(cid), 1n+List.length(&2, SL.Req, reqs), hcid),
      Equal.cong(Nat, Nat, z => 1n+z, 1n+List.length(&2, SL.Req, reqs),
        List.length(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}})),
        Equal.sym(Nat, List.length(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}})),
          1n+List.length(&2, SL.Req, reqs), elen))))

def sl.get_new(
  +finalReqs: List<&2, SL.Req>, +reqs: List<&2, SL.Req>, +r: SL.Req,
  +idx: Nat,
  +hsub: {idx == List.length(&2, SL.Req, reqs) : Nat},
  hp: sl.IsPrefix(List.append(&2, SL.Req, reqs, Con{r, Nil{}}), finalReqs)
) -> {List.get(&2, SL.Req, finalReqs, idx) == Some{r} : Maybe<&2, SL.Req>}:
  (+future, eapp) = hp
  +efin : {List.append(&2, SL.Req, reqs, Con{r, future}) == finalReqs : List<&2, SL.Req>} =
    Equal.trans(List<&2, SL.Req>,
      List.append(&2, SL.Req, reqs, Con{r, future}),
      List.append(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}}), future),
      finalReqs,
      Equal.sym(List<&2, SL.Req>,
        List.append(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, Nil{}}), future),
        List.append(&2, SL.Req, reqs, Con{r, future}),
        sl.app_assoc(SL.Req, reqs, Con{r, Nil{}}, future)),
      eapp)
  +hget0 : {List.get(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, future}), Nat.add(List.length(&2, SL.Req, reqs), 0n)) ==
            Some{r} : Maybe<&2, SL.Req>} =
    Equal.trans(Maybe<&2, SL.Req>,
      List.get(&2, SL.Req, List.append(&2, SL.Req, reqs, Con{r, future}), Nat.add(List.length(&2, SL.Req, reqs), 0n)),
      List.get(&2, SL.Req, Con{r, future}, 0n), Some{r},
      sl.get_app_r(SL.Req, reqs, Con{r, future}, 0n), {==})
  +hget1 : {List.get(&2, SL.Req, finalReqs, Nat.add(List.length(&2, SL.Req, reqs), 0n)) ==
            Some{r} : Maybe<&2, SL.Req>} =
    %efin : {List.get(&2, SL.Req, _, Nat.add(List.length(&2, SL.Req, reqs), 0n)) ==
             Some{r} : Maybe<&2, SL.Req>}
    hget0
  +eidx : {Nat.add(List.length(&2, SL.Req, reqs), 0n) == idx : Nat} =
    Equal.trans(Nat, Nat.add(List.length(&2, SL.Req, reqs), 0n),
      List.length(&2, SL.Req, reqs), idx,
      N.add_zero(List.length(&2, SL.Req, reqs)), Equal.sym(Nat, idx, List.length(&2, SL.Req, reqs), hsub))
  %eidx : {List.get(&2, SL.Req, finalReqs, _) == Some{r} : Maybe<&2, SL.Req>}
  hget1

def sl.info_nz_false(
  +cid: U32, +ar: Nat, +qm: U32, +dp: U32, +pv: Bool, +hnt: Bool,
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +hnz: {U32.is_zero(cid) == False{} : Bool}
) -> {U32.is_zero(Cg.Cg.pack_info(cid, ar, qm, dp, pv, hnt)) == False{} : Bool}:
  +info = Cg.Cg.pack_info(cid, ar, qm, dp, pv, hnt)
  +eid : {Cg.Cg.info.id(info) == cid : U32} = Prf.pack_info.id(cid, ar, qm, dp, pv, hnt, hid)
  K.bool.case(U32.is_zero(info),
    {U32.is_zero(Cg.Cg.pack_info(cid, ar, qm, dp, pv, hnt)) == False{} : Bool},
    +ht =>
      +e0 : {info == 0 : U32} = K.u32.is_zero_t(info, ht)
      +eid0 : {Cg.Cg.info.id(info) == 0 : U32} =
        Equal.trans(U32, Cg.Cg.info.id(info), Cg.Cg.info.id(0), 0,
          Equal.cong(U32, U32, z => Cg.Cg.info.id(z), info, 0, e0), {==})
      +ec0 : {cid == 0 : U32} = Equal.trans(U32, cid, Cg.Cg.info.id(info), 0, Equal.sym(U32, Cg.Cg.info.id(info), cid, eid), eid0)
      +h0 : {U32.is_zero(0) == False{} : Bool} =
        %ec0 : {U32.is_zero(_) == False{} : Bool}
        hnz
      K.bool.tf({U32.is_zero(Cg.Cg.pack_info(cid, ar, qm, dp, pv, hnt)) == False{} : Bool}, h0),
    +hf => hf)

# =============================================================================
# 9. The compile-loop invariant
# =============================================================================

def SL.AccSem(
  +finalReqs: List<&2, SL.Req>, acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.Req>
) -> Data:
  match acc:
    case Cg.Cg.LoopAcc{+cid, _, _, +cg, _, +funcs}:
      Sigma<&2, &2, {U32.to_nat(cid) == 1n+List.length(&2, SL.Req, reqs) : Nat}, _ =>
      Sigma<&2, &2, {funcs == List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs)) : List<&2, Cg.Cg.Compiled>}, _ =>
        sl.trie.allk(k => info => sl.EntryData(finalReqs, k, info), cg)>>

def sl.init(+ds: List<&2, Bk.Def>) -> Cg.Cg.LoopAcc:
  Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, sl.prims(ds), Nil{}}

def sl.init.sem(+ds: List<&2, Bk.Def>) ->
  SL.AccSem(sl.collect.fwd(ds, sl.es(ds), sl.ids(ds), sl.refs(ds), sl.rc(ds), sl.consts(ds), sl.init(ds), Nil{}),
    sl.init(ds), Nil{}):
  ({==}, ({==}, Unit{}))

def sl.cid_lt8192(+cid: U32, +hlt: {U32.is_lt(cid, 8000) == True{} : Bool}) ->
  {U32.is_lt(cid, 8192) == True{} : Bool}:
  +h1 = Z.lt.of(cid, 8000, hlt)
  +h2 : N.Le(U32.to_nat(8000), U32.to_nat(8192)) = Z.le.of(8000, 8192, {==})
  Z.lt.to(cid, 8192, N.le_trans(1n+U32.to_nat(cid), U32.to_nat(8000), U32.to_nat(8192), h1, h2))

def sl.entrydata.mk(
  +finalReqs: List<&2, SL.Req>, +k: List<&2, Word(8n)>, +info: U32,
  +r: SL.Req, hfacts: sl.Facts(finalReqs, k, info, r),
  +hnz: {U32.is_zero(info) == False{} : Bool}
) -> sl.EntryData(finalReqs, k, info):
  %Equal.sym(Bool, U32.is_zero(info), False{}, hnz) : sl.EntryData.of(_, finalReqs, k, info)
  (r, hfacts)

def sl.entrydata.get(
  +finalReqs: List<&2, SL.Req>, +k: List<&2, Word(8n)>, +info: U32,
  +hnz: {U32.is_zero(info) == False{} : Bool},
  hd: sl.EntryData(finalReqs, k, info)
) -> Sigma<&2, &2, SL.Req, r => sl.Facts(finalReqs, k, info, r)>:
  %hnz : sl.EntryData.of(_, finalReqs, k, info)
  hd

def sl.compile_def.commit.ok(
  ok: Bool,
  +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +k: List<&2, Word(8n)>, +info: U32, +smeta: U32, +fn: Cr.Cir.Func, +ar: Nat,
  +qm: U32, +dp: U32, +pv: Bool, +hnt: Bool,
  +ul: Bool, +body: Cr.Cir.Stmt, +mr: Nat,
  +reqs: List<&2, SL.Req>, +finalReqs: List<&2, SL.Req>,
  +hcid: {U32.to_nat(cid) == 1n+List.length(&2, SL.Req, reqs) : Nat},
  +hfuncs: {funcs == List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs)) : List<&2, Cg.Cg.Compiled>},
  +hcg: sl.trie.allk(k2 => info2 => sl.EntryData(finalReqs, k2, info2), cg),
  +hlt: {U32.is_lt(cid, 8000) == True{} : Bool},
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  +h_id: {Cg.Cg.info.id(info) == cid : U32},
  +h_ar: {Cg.Cg.info.arity(info) == ar : Nat},
  +hnz_info: {U32.is_zero(info) == False{} : Bool},
  +hfn: {sl.req.fn(SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}) == fn : Cr.Cir.Func},
  hp: sl.IsPrefix(sl.collect.commit(ok, SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}, reqs), finalReqs)
) -> SL.AccSem(finalReqs,
      Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, k, info, smeta, fn, ar),
      sl.collect.commit(ok, SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}, reqs)):
  match ok:
    case False{}:
      (hcid, (hfuncs, hcg))
    case True{}:
      +r : SL.Req = SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}
      +len = List.length(&2, SL.Req, reqs)
      +hcid_new = sl.hcid_inc(cid, reqs, r, hcid, hlt)
      +hge_info : {Nat.is_ge(Cg.Cg.info.arity(info), 1n) == True{} : Bool} =
        %Equal.sym(Nat, Cg.Cg.info.arity(info), ar, h_ar) : {Nat.is_ge(_, 1n) == True{} : Bool}
        h1
      +hle_info : {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool} =
        %Equal.sym(Nat, Cg.Cg.info.arity(info), ar, h_ar) : {Nat.is_le(_, 4n) == True{} : Bool}
        h4
      +hname : {Sd.Name.is_eq(sl.req.k(r), k) == True{} : Bool} =
        IP.st.tr.name.eq.refl(k)
      +hsub : {U32.to_nat(U32.sub(sl.req.cid(r), 1)) == len : Nat} =
        sl.sub1_len(cid, len, hcid)
      +hget_req : {List.get(&2, SL.Req, finalReqs, U32.to_nat(U32.sub(sl.req.cid(r), 1))) == Some{r} : Maybe<&2, SL.Req>} =
        sl.get_new(finalReqs, reqs, r, U32.to_nat(U32.sub(sl.req.cid(r), 1)), hsub, hp)
      +harith : {U32.to_nat(U32.add(7, sl.req.cid(r))) ==
                 Nat.add(8n, U32.to_nat(U32.sub(sl.req.cid(r), 1))) : Nat} =
        sl.add7_sub_idx(cid, len, hcid, hlt)
      +hfacts : sl.Facts(finalReqs, k, info, r) =
        (h_id, (h_ar, ({==}, (hge_info, (hle_info, (hname, (hget_req, harith)))))))
      +hv : sl.EntryData(finalReqs, k, info) =
        sl.entrydata.mk(finalReqs, k, info, r, hfacts, hnz_info)
      +hcomp : {sl.req.comp(r) == Cg.Cg.Compiled{fn, ar} : Cg.Cg.Compiled} =
        Equal.trans(Cg.Cg.Compiled, sl.req.comp(r), Cg.Cg.Compiled{sl.req.fn(r), ar}, Cg.Cg.Compiled{fn, ar},
          {==},
          Equal.cong(Cr.Cir.Func, Cg.Cg.Compiled, f => Cg.Cg.Compiled{f, ar}, sl.req.fn(r), fn, hfn))
      +ecomp1 : {sl.comps(Con{r, Nil{}}) == Con{Cg.Cg.Compiled{fn, ar}, Nil{}} : List<&2, Cg.Cg.Compiled>} =
        Equal.cong(Cg.Cg.Compiled, List<&2, Cg.Cg.Compiled>, z => Con{z, Nil{}},
          sl.req.comp(r), Cg.Cg.Compiled{fn, ar}, hcomp)
      +hcomps : {sl.comps(List.append(&2, SL.Req, reqs, Con{r, Nil{}})) ==
                 List.append(&2, Cg.Cg.Compiled, sl.comps(reqs), Con{Cg.Cg.Compiled{fn, ar}, Nil{}}) :
                 List<&2, Cg.Cg.Compiled>} =
        Equal.trans(List<&2, Cg.Cg.Compiled>,
          sl.comps(List.append(&2, SL.Req, reqs, Con{r, Nil{}})),
          List.append(&2, Cg.Cg.Compiled, sl.comps(reqs), sl.comps(Con{r, Nil{}})),
          List.append(&2, Cg.Cg.Compiled, sl.comps(reqs), Con{Cg.Cg.Compiled{fn, ar}, Nil{}}),
          sl.comps_app(reqs, Con{r, Nil{}}),
          Equal.cong(List<&2, Cg.Cg.Compiled>, List<&2, Cg.Cg.Compiled>,
            z => List.append(&2, Cg.Cg.Compiled, sl.comps(reqs), z),
            sl.comps(Con{r, Nil{}}), Con{Cg.Cg.Compiled{fn, ar}, Nil{}}, ecomp1))
      +eB : {List.reverse(&2, Cg.Cg.Compiled, sl.comps(List.append(&2, SL.Req, reqs, Con{r, Nil{}}))) ==
             Con{Cg.Cg.Compiled{fn, ar}, List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs))} :
             List<&2, Cg.Cg.Compiled>} =
        Equal.trans(List<&2, Cg.Cg.Compiled>,
          List.reverse(&2, Cg.Cg.Compiled, sl.comps(List.append(&2, SL.Req, reqs, Con{r, Nil{}}))),
          List.reverse(&2, Cg.Cg.Compiled,
            List.append(&2, Cg.Cg.Compiled, sl.comps(reqs), Con{Cg.Cg.Compiled{fn, ar}, Nil{}})),
          Con{Cg.Cg.Compiled{fn, ar}, List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs))},
          Equal.cong(List<&2, Cg.Cg.Compiled>, List<&2, Cg.Cg.Compiled>,
            z => List.reverse(&2, Cg.Cg.Compiled, z),
            sl.comps(List.append(&2, SL.Req, reqs, Con{r, Nil{}})),
            List.append(&2, Cg.Cg.Compiled, sl.comps(reqs), Con{Cg.Cg.Compiled{fn, ar}, Nil{}}),
            hcomps),
          sl.rev_snoc(Cg.Cg.Compiled, sl.comps(reqs), Cg.Cg.Compiled{fn, ar}))
      +eA : {Con{Cg.Cg.Compiled{fn, ar}, funcs} ==
             Con{Cg.Cg.Compiled{fn, ar}, List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs))} :
             List<&2, Cg.Cg.Compiled>} =
        Equal.cong(List<&2, Cg.Cg.Compiled>, List<&2, Cg.Cg.Compiled>,
          z => Con{Cg.Cg.Compiled{fn, ar}, z},
          funcs, List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs)), hfuncs)
      +hfuncs_new : {Con{Cg.Cg.Compiled{fn, ar}, funcs} ==
                     List.reverse(&2, Cg.Cg.Compiled, sl.comps(List.append(&2, SL.Req, reqs, Con{r, Nil{}}))) :
                     List<&2, Cg.Cg.Compiled>} =
        Equal.trans(List<&2, Cg.Cg.Compiled>,
          Con{Cg.Cg.Compiled{fn, ar}, funcs},
          Con{Cg.Cg.Compiled{fn, ar}, List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs))},
          List.reverse(&2, Cg.Cg.Compiled, sl.comps(List.append(&2, SL.Req, reqs, Con{r, Nil{}}))),
          eA, Equal.sym(List<&2, Cg.Cg.Compiled>,
            List.reverse(&2, Cg.Cg.Compiled, sl.comps(List.append(&2, SL.Req, reqs, Con{r, Nil{}}))),
            Con{Cg.Cg.Compiled{fn, ar}, List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs))}, eB))
      +hcg_new = sl.trie.allk.add(k2 => info2 => sl.EntryData(finalReqs, k2, info2),
        cg, k, info, hcg, hv)
      (hcid_new, (hfuncs_new, hcg_new))

def sl.compile_def.built.ok(
  res: Maybe<&2, Cg.Cg.Out>,
  +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +smeta: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +reqs: List<&2, SL.Req>, +finalReqs: List<&2, SL.Req>,
  +hcid: {U32.to_nat(cid) == 1n+List.length(&2, SL.Req, reqs) : Nat},
  +hfuncs: {funcs == List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs)) : List<&2, Cg.Cg.Compiled>},
  +hcg: sl.trie.allk(k2 => info2 => sl.EntryData(finalReqs, k2, info2), cg),
  +hlt: {U32.is_lt(cid, 8000) == True{} : Bool},
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  hp: sl.IsPrefix(sl.collect.built(res, k, ar, qm, cid, bud, reqs), finalReqs)
) -> SL.AccSem(finalReqs,
      Cg.Cg.compile_def.built(res, k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs),
      sl.collect.built(res, k, ar, qm, cid, bud, reqs)):
  match res:
    case None{}:
      (hcid, (hfuncs, hcg))
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), wrapped,
        [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +hid8192 = sl.cid_lt8192(cid, hlt)
      +h_id : {Cg.Cg.info.id(info) == cid : U32} =
        Prf.pack_info.id(cid, ar, qm, dp, Bool.not(ue), hnt, hid8192)
      +h_ar : {Cg.Cg.info.arity(info) == ar : Nat} =
        Prf.pack_info.arity(cid, ar, qm, dp, Bool.not(ue), hnt, hid8192, h1, h4)
      +hnz_cid = sl.cid_nz(cid, List.length(&2, SL.Req, reqs), hcid)
      +hnz_info : {U32.is_zero(info) == False{} : Bool} =
        sl.info_nz_false(cid, ar, qm, dp, Bool.not(ue), hnt, hid8192, hnz_cid)
      +hfn : {sl.req.fn(SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}) == fn : Cr.Cir.Func} =
        {==}
      sl.compile_def.commit.ok(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n), cid, bud, bud1, seen, cg, meta, funcs,
        k, info, smeta, fn, ar, qm, dp, Bool.not(ue), hnt, ul, body, mr, reqs, finalReqs,
        hcid, hfuncs, hcg, hlt, h1, h4, h_id, h_ar, hnz_info, hfn, hp)

def sl.compile_def.sig.ok(
  sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.Req>, +finalReqs: List<&2, SL.Req>,
  +hcid: {U32.to_nat(cid) == 1n+List.length(&2, SL.Req, reqs) : Nat},
  +hfuncs: {funcs == List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs)) : List<&2, Cg.Cg.Compiled>},
  +hcg: sl.trie.allk(k2 => info2 => sl.EntryData(finalReqs, k2, info2), cg),
  +hlt: {U32.is_lt(cid, 8000) == True{} : Bool},
  +hsr: {CgS.Sig.ok(sr) == True{} : Bool},
  hp: sl.IsPrefix(sl.collect.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs), finalReqs)
) -> SL.AccSem(finalReqs,
      Cg.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs),
      sl.collect.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)):
  match sr:
    case Cg.Cg.SigRes.bad{}:
      (hcid, (hfuncs, hcg))
    case Cg.Cg.SigRes.any{}:
      (hcid, (hfuncs, hcg))
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +h14 = Prf.and.l(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), hsr)
      +h1 = Prf.and.l(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +h4 = Prf.and.r(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      sl.compile_def.built.ok(
        Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, reqs, finalReqs,
        hcid, hfuncs, hcg, hlt, h1, h4, hp)

def sl.compile_def.if.ok(
  b_pre: Bool, b_lt: Bool, b_post: Bool,
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.Req>, +finalReqs: List<&2, SL.Req>,
  +hcid: {U32.to_nat(cid) == 1n+List.length(&2, SL.Req, reqs) : Nat},
  +hfuncs: {funcs == List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqs)) : List<&2, Cg.Cg.Compiled>},
  +hcg: sl.trie.allk(k2 => info2 => sl.EntryData(finalReqs, k2, info2), cg),
  +eblt: {U32.is_lt(cid, 8000) == b_lt : Bool},
  hp: sl.IsPrefix(sl.collect.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs), finalReqs)
) -> SL.AccSem(finalReqs,
      Cg.Cg.compile_def.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs),
      sl.collect.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)):
  match b_pre b_lt b_post:
    case True{} True{} True{}:
      +hlt : {U32.is_lt(cid, 8000) == True{} : Bool} = eblt
      sl.compile_def.sig.ok(Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts,
        cid, bud, seen, cg, meta, funcs, reqs, finalReqs, hcid, hfuncs, hcg, hlt, Prf.sig.ok(v), hp)
    case False{} _ _:
      (hcid, (hfuncs, hcg))
    case True{} False{} _:
      (hcid, (hfuncs, hcg))
    case True{} True{} False{}:
      (hcid, (hfuncs, hcg))

def sl.compile_def.ok(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.Req>, +finalReqs: List<&2, SL.Req>,
  hacc: SL.AccSem(finalReqs, acc, reqs),
  hp: sl.IsPrefix(sl.collect.def(k, v, at, sz, ids, refs, rc, consts, acc, reqs), finalReqs)
) -> SL.AccSem(finalReqs, Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc),
               sl.collect.def(k, v, at, sz, ids, refs, rc, consts, acc, reqs)):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, funcs}:
      (+hcid, (+hfuncs, +hcg)) = hacc
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      +b_pre = Bool.not(is_dup) && Bool.not(is_prim) && U32.is_le(sz, 640)
      +b_lt = U32.is_lt(cid, 8000)
      +b_post = Cg.Cg.takes_term(v)
      +e_and : {(Bool.not(is_dup) && Bool.not(is_prim) && ok_size && b_post) == (b_pre && b_lt && b_post) : Bool} =
        VL.bool.and_assoc3(Bool.not(is_dup), Bool.not(is_prim), U32.is_le(sz, 640), b_lt, b_post)
      +res = sl.compile_def.if.ok(b_pre, b_lt, b_post, k, v, at, ids, refs, rc, consts,
        cid, bud, seen1, cg, meta, funcs, reqs, finalReqs, hcid, hfuncs, hcg, {==}, hp)
      %Equal.sym(Bool, Bool.not(is_dup) && Bool.not(is_prim) && ok_size && b_post, b_pre && b_lt && b_post, e_and) :
        SL.AccSem(finalReqs,
          Cg.Cg.compile_def.if(_, k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs),
          sl.collect.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, reqs))
      res

def sl.defs.ok(
  dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.Req>,
  hacc: SL.AccSem(sl.collect.fwd(dl, el, ids, refs, rc, consts, acc, reqs), acc, reqs)
) -> SL.AccSem(sl.collect.fwd(dl, el, ids, refs, rc, consts, acc, reqs),
      Cg.Cg.compile_defs(dl, el, ids, refs, rc, consts, acc),
      sl.collect.fwd(dl, el, ids, refs, rc, consts, acc, reqs)):
  match dl el:
    case Con{Bk.Def{+k, _, +v, _}, +rds} Con{Mc.Img.Def{_, +at, +upto}, +res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      +reqs1 = sl.collect.def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, reqs)
      +finalReqs = sl.collect.fwd(rds, res, ids, refs, rc, consts, acc1, reqs1)
      +hp1 = sl.collect.fwd.prefix(rds, res, ids, refs, rc, consts, acc1, reqs1)
      +hacc1 = sl.compile_def.ok(k, v, at, U32.sub(upto, at), ids, refs, rc, consts,
        acc, reqs, finalReqs, hacc, hp1)
      sl.defs.ok(rds, res, ids, refs, rc, consts, acc1, reqs1, hacc1)
    case Nil{} _:
      hacc
    case Con{_, _} Nil{}:
      hacc

# =============================================================================
# 10. Per-request semantic premise: ReqOk list and lookup
# =============================================================================

def sl.ReqOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +r: SL.Req
) -> Type:
  SS.FuncOk(x, meta, extra, sl.req.fn(r), sl.req.k(r), sl.req.ar(r), sl.req.qm(r))

def sl.req.comp.eq(r: SL.Req, +ar: Nat, +ear: {sl.req.ar(r) == ar : Nat}) ->
  {sl.req.comp(r) == Cg.Cg.Compiled{sl.req.fn(r), ar} : Cg.Cg.Compiled}:
  match r:
    case SL.Req{cid, k, ar0, qm, ul, body, mr}:
      Equal.cong(Nat, Cg.Cg.Compiled, z => Cg.Cg.Compiled{sl.req.fn(r), z}, ar0, ar, ear)

def sl.ReqOks(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, rs: List<&2, SL.Req>
) -> Type:
  match rs:
    case Nil{}:
      Unit
    case Con{r, rest}:
      sl.ReqOk(x, meta, extra, r) & sl.ReqOks(x, meta, extra, rest)

def sl.maybe.is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def sl.none_ne_some(-A: Data, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> Empty:
  +h = Equal.cong(Maybe<&2, A>, Bool, z => sl.maybe.is_some(A, z), None{}, Some{a}, e)
  K.bool.ff(Empty, h)

def sl.some.inj(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, z => Maybe.default(&2, A, z, b), Some{a}, Some{b}, e)

def sl.ReqOks.get(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  rs: List<&2, SL.Req>, +r: SL.Req, idx: Nat,
  +hget: {List.get(&2, SL.Req, rs, idx) == Some{r} : Maybe<&2, SL.Req>},
  h: sl.ReqOks(x, meta, extra, rs)
) -> sl.ReqOk(x, meta, extra, r):
  match rs:
    case Nil{}:
      Empty.absurd(sl.ReqOk(x, meta, extra, r), sl.none_ne_some(SL.Req, r, hget))
    case Con{r0, rest}:
      match idx:
        case 0n:
          (ho, hr) = h
          +er0 : {r0 == r : SL.Req} = sl.some.inj(SL.Req, r0, r, hget)
          %er0 : sl.ReqOk(x, meta, extra, _)
          ho
        case 1n+j:
          (ho, hr) = h
          sl.ReqOks.get(x, meta, extra, rest, r, j, hget, hr)

def sl.comps.get(
  rs: List<&2, SL.Req>, idx: Nat, +r: SL.Req,
  +hget: {List.get(&2, SL.Req, rs, idx) == Some{r} : Maybe<&2, SL.Req>}
) -> {List.get(&2, Cg.Cg.Compiled, sl.comps(rs), idx) == Some{sl.req.comp(r)} : Maybe<&2, Cg.Cg.Compiled>}:
  match rs:
    case Nil{}:
      Empty.absurd({List.get(&2, Cg.Cg.Compiled, sl.comps(Nil{}), idx) == Some{sl.req.comp(r)} : Maybe<&2, Cg.Cg.Compiled>},
        sl.none_ne_some(SL.Req, r, hget))
    case Con{r0, rest}:
      match idx:
        case 0n:
          +er0 : {r0 == r : SL.Req} = sl.some.inj(SL.Req, r0, r, hget)
          +ec : {sl.req.comp(r0) == sl.req.comp(r) : Cg.Cg.Compiled} =
            Equal.cong(SL.Req, Cg.Cg.Compiled, z => sl.req.comp(z), r0, r, er0)
          Equal.trans(Maybe<&2, Cg.Cg.Compiled>,
            List.get(&2, Cg.Cg.Compiled, sl.comps(Con{r0, rest}), 0n),
            Some{sl.req.comp(r0)}, Some{sl.req.comp(r)},
            {==}, Equal.cong(Cg.Cg.Compiled, Maybe<&2, Cg.Cg.Compiled>, z => Some{z},
              sl.req.comp(r0), sl.req.comp(r), ec))
        case 1n+j:
          sl.comps.get(rest, j, r, hget)

def sl.list.get_split.step(
  -A: Data, +y: A, +rest: List<&2, A>, +j: Nat, +x: A,
  rec: Sigma<&2, &2, List<&2, A>, pfx => Sigma<&2, &2, List<&2, A>, rest1 =>
         Sigma<&2, &2, {rest == List.append(&2, A, pfx, Con{x, rest1}) : List<&2, A>}, _ =>
         {List.length(&2, A, pfx) == j : Nat}>>>
) -> Sigma<&2, &2, List<&2, A>, pfx => Sigma<&2, &2, List<&2, A>, rest1 =>
       Sigma<&2, &2, {Con{y, rest} == List.append(&2, A, pfx, Con{x, rest1}) : List<&2, A>}, _ =>
       {List.length(&2, A, pfx) == 1n+j : Nat}>>>:
  (+pfx1, (+rest1, (+e1, +el1))) = rec
  +econ : {Con{y, rest} == List.append(&2, A, Con{y, pfx1}, Con{x, rest1}) : List<&2, A>} =
    Equal.cong(List<&2, A>, List<&2, A>, z => Con{y, z},
      rest, List.append(&2, A, pfx1, Con{x, rest1}), e1)
  (Con{y, pfx1}, (rest1, (econ, Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, pfx1), j, el1))))

def sl.list.get_split(
  -A: Data, xs: List<&2, A>, idx: Nat, +x: A,
  +hget: {List.get(&2, A, xs, idx) == Some{x} : Maybe<&2, A>}
) -> Sigma<&2, &2, List<&2, A>, pfx => Sigma<&2, &2, List<&2, A>, rest =>
       Sigma<&2, &2, {xs == List.append(&2, A, pfx, Con{x, rest}) : List<&2, A>}, _ =>
       {List.length(&2, A, pfx) == idx : Nat}>>>:
  match xs:
    case Nil{}:
      Empty.absurd(Sigma<&2, &2, List<&2, A>, pfx => Sigma<&2, &2, List<&2, A>, rest =>
        Sigma<&2, &2, {xs == List.append(&2, A, pfx, Con{x, rest}) : List<&2, A>}, _ =>
        {List.length(&2, A, pfx) == idx : Nat}>>>, sl.none_ne_some(A, x, hget))
    case Con{+y, +rest}:
      match idx:
        case 0n:
          +eyx : {y == x : A} = sl.some.inj(A, y, x, hget)
          +econ : {Con{y, rest} == Con{x, rest} : List<&2, A>} =
            Equal.cong(A, List<&2, A>, z => Con{z, rest}, y, x, eyx)
          (Nil{}, (rest, (econ, {==})))
        case 1n+(+j):
          sl.list.get_split.step(A, y, rest, j, x, sl.list.get_split(A, rest, j, x, hget))

def sl.extract.app(xs: List<&2, Cg.Cg.Compiled>, +ys: List<&2, Cg.Cg.Compiled>) ->
  {Cg.Cg.extract_funcs(List.append(&2, Cg.Cg.Compiled, xs, ys)) ==
   List.append(&2, Cr.Cir.Func, Cg.Cg.extract_funcs(xs), Cg.Cg.extract_funcs(ys)) : List<&2, Cr.Cir.Func>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cg.Cg.Compiled{f, _}, rest}:
      Equal.cong(List<&2, Cr.Cir.Func>, List<&2, Cr.Cir.Func>, r => Con{f, r},
        Cg.Cg.extract_funcs(List.append(&2, Cg.Cg.Compiled, rest, ys)),
        List.append(&2, Cr.Cir.Func, Cg.Cg.extract_funcs(rest), Cg.Cg.extract_funcs(ys)),
        sl.extract.app(rest, ys))

def sl.extract.len(xs: List<&2, Cg.Cg.Compiled>) ->
  {List.length(&2, Cr.Cir.Func, Cg.Cg.extract_funcs(xs)) == List.length(&2, Cg.Cg.Compiled, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cg.Cg.Compiled{_, _}, rest}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Func, Cg.Cg.extract_funcs(rest)),
        List.length(&2, Cg.Cg.Compiled, rest), sl.extract.len(rest))

def sl.get_extra_at(
  +pfx: List<&2, Cg.Cg.Compiled>, +fn: Cr.Cir.Func, +ar: Nat, +rest: List<&2, Cg.Cg.Compiled>
) ->
  {List.get(&2, Cr.Cir.Func,
     List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
       Con{Cg.Cg.make_dispatch(List.append(&2, Cg.Cg.Compiled, pfx, Con{Cg.Cg.Compiled{fn, ar}, rest})),
           Cg.Cg.extract_funcs(List.append(&2, Cg.Cg.Compiled, pfx, Con{Cg.Cg.Compiled{fn, ar}, rest}))}),
     Nat.add(8n, List.length(&2, Cg.Cg.Compiled, pfx))) == Some{fn} : Maybe<&2, Cr.Cir.Func>}:
  +ex = Cg.Cg.extract_funcs(pfx)
  +er = Cg.Cg.extract_funcs(rest)
  +e1 = sl.extract.app(pfx, Con{Cg.Cg.Compiled{fn, ar}, rest})
  +el = sl.extract.len(pfx)
  %Equal.sym(List<&2, Cr.Cir.Func>,
    Cg.Cg.extract_funcs(List.append(&2, Cg.Cg.Compiled, pfx, Con{Cg.Cg.Compiled{fn, ar}, rest})),
    List.append(&2, Cr.Cir.Func, ex, Con{fn, er}), e1) :
    {List.get(&2, Cr.Cir.Func, _, List.length(&2, Cg.Cg.Compiled, pfx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
  %el : {List.get(&2, Cr.Cir.Func, List.append(&2, Cr.Cir.Func, ex, Con{fn, er}), _) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
  %N.add_zero(List.length(&2, Cr.Cir.Func, ex)) :
    {List.get(&2, Cr.Cir.Func, List.append(&2, Cr.Cir.Func, ex, Con{fn, er}), _) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
  sl.get_app_r(Cr.Cir.Func, ex, Con{fn, er}, 0n)

def sl.get_extra_split(
  +fs: List<&2, Cg.Cg.Compiled>, +idx: Nat, +fn: Cr.Cir.Func, +ar: Nat,
  sp: Sigma<&2, &2, List<&2, Cg.Cg.Compiled>, pfx => Sigma<&2, &2, List<&2, Cg.Cg.Compiled>, rest =>
        Sigma<&2, &2, {fs == List.append(&2, Cg.Cg.Compiled, pfx, Con{Cg.Cg.Compiled{fn, ar}, rest}) : List<&2, Cg.Cg.Compiled>}, _ =>
        {List.length(&2, Cg.Cg.Compiled, pfx) == idx : Nat}>>>
) -> {List.get(&2, Cr.Cir.Func,
       R.Funcs(Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}),
       Nat.add(8n, idx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>}:
  (+pfx, (+rest, (+e, +elen))) = sp
  +full = List.append(&2, Cg.Cg.Compiled, pfx, Con{Cg.Cg.Compiled{fn, ar}, rest})
  +hr = sl.get_extra_at(pfx, fn, ar, rest)
  +eR : {R.Funcs(Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}) ==
         R.Funcs(Con{Cg.Cg.make_dispatch(full), Cg.Cg.extract_funcs(full)}) : List<&2, Cr.Cir.Func>} =
    Equal.cong(List<&2, Cg.Cg.Compiled>, List<&2, Cr.Cir.Func>,
      z => R.Funcs(Con{Cg.Cg.make_dispatch(z), Cg.Cg.extract_funcs(z)}), fs, full, e)
  +eidx : {Nat.add(8n, List.length(&2, Cg.Cg.Compiled, pfx)) == Nat.add(8n, idx) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(8n, z), List.length(&2, Cg.Cg.Compiled, pfx), idx, elen)
  +hR : {List.get(&2, Cr.Cir.Func,
           R.Funcs(Con{Cg.Cg.make_dispatch(full), Cg.Cg.extract_funcs(full)}),
           Nat.add(8n, idx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>} =
    %eidx : {List.get(&2, Cr.Cir.Func,
      R.Funcs(Con{Cg.Cg.make_dispatch(full), Cg.Cg.extract_funcs(full)}), _) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
    hr
  Equal.trans(Maybe<&2, Cr.Cir.Func>,
    List.get(&2, Cr.Cir.Func, R.Funcs(Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}), Nat.add(8n, idx)),
    List.get(&2, Cr.Cir.Func, R.Funcs(Con{Cg.Cg.make_dispatch(full), Cg.Cg.extract_funcs(full)}), Nat.add(8n, idx)),
    Some{fn},
    Equal.cong(List<&2, Cr.Cir.Func>, Maybe<&2, Cr.Cir.Func>,
      z => List.get(&2, Cr.Cir.Func, z, Nat.add(8n, idx)),
      R.Funcs(Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}),
      R.Funcs(Con{Cg.Cg.make_dispatch(full), Cg.Cg.extract_funcs(full)}), eR),
    hR)

def sl.info_nz_of_id(
  +info: U32, +cid: U32,
  +hid: {Cg.Cg.info.id(info) == cid : U32},
  +hnz: {U32.is_zero(cid) == False{} : Bool}
) -> {U32.is_zero(info) == False{} : Bool}:
  K.bool.case(U32.is_zero(info), {U32.is_zero(info) == False{} : Bool},
    +ht =>
      +e0 : {info == 0 : U32} = K.u32.is_zero_t(info, ht)
      +eid0 : {Cg.Cg.info.id(info) == 0 : U32} =
        Equal.trans(U32, Cg.Cg.info.id(info), Cg.Cg.info.id(0), 0,
          Equal.cong(U32, U32, z => Cg.Cg.info.id(z), info, 0, e0), {==})
      +ec0 : {cid == 0 : U32} = Equal.trans(U32, cid, Cg.Cg.info.id(info), 0, Equal.sym(U32, Cg.Cg.info.id(info), cid, hid), eid0)
      +h0 : {U32.is_zero(0) == False{} : Bool} =
        %ec0 : {U32.is_zero(_) == False{} : Bool}
        hnz
      K.bool.tf({U32.is_zero(info) == False{} : Bool}, h0),
    +hf => hf)

def sl.funcok.rewrite(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +fn: Cr.Cir.Func,
  +k0: List<&2, Word(8n)>, +k1: List<&2, Word(8n)>,
  +ar0: Nat, +ar1: Nat, +qm0: U32, +qm1: U32,
  +ek: {k0 == k1 : List<&2, Word(8n)>},
  +ear: {ar0 == ar1 : Nat},
  +eqm: {qm0 == qm1 : U32},
  h: SS.FuncOk(x, meta, extra, fn, k0, ar0, qm0)
) -> SS.FuncOk(x, meta, extra, fn, k1, ar1, qm1):
  h1 : SS.FuncOk(x, meta, extra, fn, k0, ar0, qm1) =
    %eqm : SS.FuncOk(x, meta, extra, fn, k0, ar0, _)
    h
  h2 : SS.FuncOk(x, meta, extra, fn, k0, ar1, qm1) =
    %ear : SS.FuncOk(x, meta, extra, fn, k0, _, qm1)
    h1
  %ek : SS.FuncOk(x, meta, extra, fn, _, ar1, qm1)
  h2

def sl.DispatchAt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +cg: Mc.Img.Trie, +fs: List<&2, Cg.Cg.Compiled>,
  +k: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32
) -> Type:
  &fn:Cr.Cir.Func ->
    {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) == True{} : Bool} &
    {List.get(&2, Cg.Cg.Compiled, fs, U32.to_nat(U32.sub(cid, 1))) == Some{Cg.Cg.Compiled{fn, ar}} : Maybe<&2, Cg.Cg.Compiled>} &
    {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
    {U32.to_nat(U32.add(7, cid)) == Nat.add(8n, U32.to_nat(U32.sub(cid, 1))) : Nat} &
    SS.FuncOk(x, meta, extra, fn, k, ar, qm)

def sl.entrydata.elim(
  -R: Type, +finalReqs: List<&2, SL.Req>, +k: List<&2, Word(8n)>, +info: U32,
  hd: Sigma<&2, &2, SL.Req, r => sl.Facts(finalReqs, k, info, r)>,
  cont: @+r:SL.Req -> sl.Facts(finalReqs, k, info, r) -> R
) -> R:
  match hd:
    case Tuple{+r, +facts}:
      cont(r, facts)

def sl.perkey.f(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +fs: List<&2, Cg.Cg.Compiled>, +cg: Mc.Img.Trie,
  +finalReqs: List<&2, SL.Req>,
  +efs: {fs == sl.comps(finalReqs) : List<&2, Cg.Cg.Compiled>},
  reqProofs: sl.ReqOks(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, finalReqs),
  +k: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32, +info: U32,
  +eid_cid: {cid == Cg.Cg.info.id(info) : U32},
  +c_ar: {Nat.is_eq(ar, Cg.Cg.info.arity(info)) == True{} : Bool},
  +dq: {U32.is_eq(qm, Cg.Cg.info.qmask(info)) == True{} : Bool},
  +r: SL.Req, hfacts: sl.Facts(finalReqs, k, info, r)
) -> sl.DispatchAt(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, cg, fs, k, cid, ar, qm):
  (+hid_r, (+har_r, (+hqm_r, (+hge, (+hle, (+hname, (+hget_req, harith))))))) = hfacts
  +extra : List<&2, Cr.Cir.Func> = Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}
  +ecid_r : {cid == sl.req.cid(r) : U32} =
    Equal.trans(U32, cid, Cg.Cg.info.id(info), sl.req.cid(r), eid_cid, hid_r)
  +ear_info : {ar == Cg.Cg.info.arity(info) : Nat} = K.nat.is_eq_ok(ar, Cg.Cg.info.arity(info), c_ar)
  +ear_req_r : {sl.req.ar(r) == ar : Nat} =
    Equal.sym(Nat, ar, sl.req.ar(r), Equal.trans(Nat, ar, Cg.Cg.info.arity(info), sl.req.ar(r), ear_info, har_r))
  +eqm_info : {qm == Cg.Cg.info.qmask(info) : U32} = LgP.lg.u32.eq_ok(qm, Cg.Cg.info.qmask(info), dq)
  +eqm_req_r : {sl.req.qm(r) == qm : U32} =
    Equal.sym(U32, qm, sl.req.qm(r), Equal.trans(U32, qm, Cg.Cg.info.qmask(info), sl.req.qm(r), eqm_info, hqm_r))
  +ek_req_r : {sl.req.k(r) == k : List<&2, Word(8n)>} = CP.canon.name.is_eq.ok(sl.req.k(r), k, hname)
  +idx_req = U32.to_nat(U32.sub(sl.req.cid(r), 1))
  +idx_cid = U32.to_nat(U32.sub(cid, 1))
  hrok = sl.ReqOks.get(x, meta, extra, finalReqs, r, idx_req, hget_req, reqProofs)
  hFok = sl.funcok.rewrite(x, meta, extra, sl.req.fn(r), sl.req.k(r), k, sl.req.ar(r), ar, sl.req.qm(r), qm,
    ek_req_r, ear_req_r, eqm_req_r, hrok)
  +hge_ar : {Nat.is_ge(ar, 1n) == True{} : Bool} =
    %Equal.sym(Nat, ar, Cg.Cg.info.arity(info), ear_info) : {Nat.is_ge(_, 1n) == True{} : Bool}
    hge
  +hle_ar : {Nat.is_le(ar, 4n) == True{} : Bool} =
    %Equal.sym(Nat, ar, Cg.Cg.info.arity(info), ear_info) : {Nat.is_le(_, 4n) == True{} : Bool}
    hle
  +har : {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) == True{} : Bool} =
    K.bool.and_i(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), hge_ar, hle_ar)
  +hcomp_req : {List.get(&2, Cg.Cg.Compiled, sl.comps(finalReqs), idx_req) == Some{sl.req.comp(r)} : Maybe<&2, Cg.Cg.Compiled>} =
    sl.comps.get(finalReqs, idx_req, r, hget_req)
  +ecomp_r : {sl.req.comp(r) == Cg.Cg.Compiled{sl.req.fn(r), ar} : Cg.Cg.Compiled} =
    sl.req.comp.eq(r, ar, ear_req_r)
  +hcomp_get : {List.get(&2, Cg.Cg.Compiled, sl.comps(finalReqs), idx_req) ==
                Some{Cg.Cg.Compiled{sl.req.fn(r), ar}} : Maybe<&2, Cg.Cg.Compiled>} =
    Equal.trans(Maybe<&2, Cg.Cg.Compiled>,
      List.get(&2, Cg.Cg.Compiled, sl.comps(finalReqs), idx_req),
      Some{sl.req.comp(r)}, Some{Cg.Cg.Compiled{sl.req.fn(r), ar}},
      hcomp_req,
      Equal.cong(Cg.Cg.Compiled, Maybe<&2, Cg.Cg.Compiled>, z => Some{z},
        sl.req.comp(r), Cg.Cg.Compiled{sl.req.fn(r), ar}, ecomp_r))
  +eidx_cid_req : {idx_cid == idx_req : Nat} =
    Equal.cong(U32, Nat, z => U32.to_nat(U32.sub(z, 1)), cid, sl.req.cid(r), ecid_r)
  +eidx_req_cid : {idx_req == idx_cid : Nat} = Equal.sym(Nat, idx_cid, idx_req, eidx_cid_req)
  +hcomp_idx : {List.get(&2, Cg.Cg.Compiled, sl.comps(finalReqs), idx_cid) ==
                Some{Cg.Cg.Compiled{sl.req.fn(r), ar}} : Maybe<&2, Cg.Cg.Compiled>} =
    %eidx_req_cid : {List.get(&2, Cg.Cg.Compiled, sl.comps(finalReqs), _) ==
      Some{Cg.Cg.Compiled{sl.req.fn(r), ar}} : Maybe<&2, Cg.Cg.Compiled>}
    hcomp_get
  +hget_fs : {List.get(&2, Cg.Cg.Compiled, fs, idx_cid) ==
              Some{Cg.Cg.Compiled{sl.req.fn(r), ar}} : Maybe<&2, Cg.Cg.Compiled>} =
    Equal.trans(Maybe<&2, Cg.Cg.Compiled>,
      List.get(&2, Cg.Cg.Compiled, fs, idx_cid),
      List.get(&2, Cg.Cg.Compiled, sl.comps(finalReqs), idx_cid),
      Some{Cg.Cg.Compiled{sl.req.fn(r), ar}},
      Equal.sym(Maybe<&2, Cg.Cg.Compiled>,
        List.get(&2, Cg.Cg.Compiled, sl.comps(finalReqs), idx_cid),
        List.get(&2, Cg.Cg.Compiled, fs, idx_cid),
        Equal.cong(List<&2, Cg.Cg.Compiled>, Maybe<&2, Cg.Cg.Compiled>,
          z => List.get(&2, Cg.Cg.Compiled, z, idx_cid),
          sl.comps(finalReqs), fs, Equal.sym(List<&2, Cg.Cg.Compiled>, fs, sl.comps(finalReqs), efs))),
      hcomp_idx)
  +sp = sl.list.get_split(Cg.Cg.Compiled, fs, idx_cid, Cg.Cg.Compiled{sl.req.fn(r), ar}, hget_fs)
  +hextra8 : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), Nat.add(8n, idx_cid)) == Some{sl.req.fn(r)} : Maybe<&2, Cr.Cir.Func>} =
    sl.get_extra_split(fs, idx_cid, sl.req.fn(r), ar, sp)
  +harith_cid : {U32.to_nat(U32.add(7, cid)) == Nat.add(8n, idx_cid) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(7, cid)), U32.to_nat(U32.add(7, sl.req.cid(r))), Nat.add(8n, idx_cid),
      Equal.cong(U32, Nat, z => U32.to_nat(U32.add(7, z)), cid, sl.req.cid(r), ecid_r),
      Equal.trans(Nat, U32.to_nat(U32.add(7, sl.req.cid(r))), Nat.add(8n, idx_req), Nat.add(8n, idx_cid),
        harith,
        Equal.cong(Nat, Nat, z => Nat.add(8n, z), idx_req, idx_cid, eidx_req_cid)))
  +hextra : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{sl.req.fn(r)} : Maybe<&2, Cr.Cir.Func>} =
    %Equal.sym(Nat, U32.to_nat(U32.add(7, cid)), Nat.add(8n, idx_cid), harith_cid) :
      {List.get(&2, Cr.Cir.Func, R.Funcs(extra), _) == Some{sl.req.fn(r)} : Maybe<&2, Cr.Cir.Func>}
    hextra8
  (sl.req.fn(r), (har, (hget_fs, (hextra, (harith_cid, hFok)))))

def sl.perkey(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +fs: List<&2, Cg.Cg.Compiled>, +cg: Mc.Img.Trie,
  +finalReqs: List<&2, SL.Req>,
  +efs: {fs == sl.comps(finalReqs) : List<&2, Cg.Cg.Compiled>},
  hcg: sl.trie.allk(k2 => info2 => sl.EntryData(finalReqs, k2, info2), cg),
  reqProofs: sl.ReqOks(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, finalReqs),
  +k: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32,
  +hpre: {U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
         Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) &&
         U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))) == True{} : Bool}
) -> sl.DispatchAt(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, cg, fs, k, cid, ar, qm):
  +info = Mc.Img.trie.find(cg, k)
  +pABC = K.bool.and_l(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(info)) && Nat.is_eq(ar, Cg.Cg.info.arity(info)),
    U32.is_eq(qm, Cg.Cg.info.qmask(info)), hpre)
  +dq = K.bool.and_r(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(info)) && Nat.is_eq(ar, Cg.Cg.info.arity(info)),
    U32.is_eq(qm, Cg.Cg.info.qmask(info)), hpre)
  +pAB = K.bool.and_l(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(info)),
    Nat.is_eq(ar, Cg.Cg.info.arity(info)), pABC)
  +c_ar = K.bool.and_r(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(info)),
    Nat.is_eq(ar, Cg.Cg.info.arity(info)), pABC)
  +pA = K.bool.and_l(U32.is_ne(cid, 0), U32.is_eq(cid, Cg.Cg.info.id(info)), pAB)
  +b_id = K.bool.and_r(U32.is_ne(cid, 0), U32.is_eq(cid, Cg.Cg.info.id(info)), pAB)
  +hnz_cid : {U32.is_zero(cid) == False{} : Bool} = K.bool.not_t(U32.is_zero(cid), pA)
  +eid_cid : {cid == Cg.Cg.info.id(info) : U32} = LgP.lg.u32.eq_ok(cid, Cg.Cg.info.id(info), b_id)
  +eid_info : {Cg.Cg.info.id(info) == cid : U32} = Equal.sym(U32, cid, Cg.Cg.info.id(info), eid_cid)
  +hnz_info : {U32.is_zero(info) == False{} : Bool} = sl.info_nz_of_id(info, cid, eid_info, hnz_cid)
  hP = sl.trie.allk.find(k2 => info2 => sl.EntryData(finalReqs, k2, info2), cg, k, Unit{}, hcg)
  hd = sl.entrydata.get(finalReqs, k, info, hnz_info, hP)
  sl.entrydata.elim(sl.DispatchAt(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, cg, fs, k, cid, ar, qm),
    finalReqs, k, info, hd, r => hfacts => sl.perkey.f(x, meta, fs, cg, finalReqs, efs, reqProofs,
      k, cid, ar, qm, info, eid_cid, c_ar, dq, r, hfacts))

def sl.map.ok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +fs: List<&2, Cg.Cg.Compiled>, +cg: Mc.Img.Trie,
  +finalReqs: List<&2, SL.Req>,
  +efs: {fs == sl.comps(finalReqs) : List<&2, Cg.Cg.Compiled>},
  hcg: sl.trie.allk(k2 => info2 => sl.EntryData(finalReqs, k2, info2), cg),
  reqProofs: sl.ReqOks(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, finalReqs)
) -> ST.DispatchMapOk(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, cg, fs):
  k => cid => ar => qm => hpre =>
    sl.perkey(x, meta, fs, cg, finalReqs, efs, hcg, reqProofs, k, cid, ar, qm, hpre)

def sl.finish(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +fs: List<&2, Cg.Cg.Compiled>,
  +reqsF: List<&2, SL.Req>, accF: Cg.Cg.LoopAcc,
  hacc: SL.AccSem(reqsF, accF, reqsF),
  +hfs: {fs == List.reverse(&2, Cg.Cg.Compiled, sl.acc.funcs(accF)) : List<&2, Cg.Cg.Compiled>},
  reqProofs: sl.ReqOks(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, reqsF)
) -> ST.DispatchMapOk(x, meta, Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, sl.acc.cg(accF), fs):
  match accF:
    case Cg.Cg.LoopAcc{+cid, _, _, +cg, _, +funcs}:
      (+hcid, (+hfuncs, +hcg)) = hacc
      +eR : {List.reverse(&2, Cg.Cg.Compiled, funcs) ==
             List.reverse(&2, Cg.Cg.Compiled, List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqsF))) :
             List<&2, Cg.Cg.Compiled>} =
        Equal.cong(List<&2, Cg.Cg.Compiled>, List<&2, Cg.Cg.Compiled>,
          z => List.reverse(&2, Cg.Cg.Compiled, z),
          funcs, List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqsF)), hfuncs)
      +eRR = sl.rev_rev(Cg.Cg.Compiled, sl.comps(reqsF))
      +efs : {fs == sl.comps(reqsF) : List<&2, Cg.Cg.Compiled>} =
        Equal.trans(List<&2, Cg.Cg.Compiled>, fs, List.reverse(&2, Cg.Cg.Compiled, funcs),
          sl.comps(reqsF), hfs,
          Equal.trans(List<&2, Cg.Cg.Compiled>,
            List.reverse(&2, Cg.Cg.Compiled, funcs),
            List.reverse(&2, Cg.Cg.Compiled, List.reverse(&2, Cg.Cg.Compiled, sl.comps(reqsF))),
            sl.comps(reqsF), eR, eRR))
      sl.map.ok(x, meta, fs, cg, reqsF, efs, hcg, reqProofs)

# The requests that the compile loop commits, in order
def sl.reqs(+ds: List<&2, Bk.Def>) -> List<&2, SL.Req>:
  sl.collect.fwd(ds, sl.es(ds), sl.ids(ds), sl.refs(ds), sl.rc(ds), sl.consts(ds), sl.init(ds), Nil{})

# Body premise of one request: its compiled body follows ST.BodyOk, in as many copies as asked
def sl.BodyOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, r: SL.Req
) -> Type:
  match r:
    case SL.Req{_, +k, +ar, +qm, +ul, +body, +mr}:
      @+n:Nat -> ST.st.Copies(ST.BodyOk(x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), k, ar, qm, ul, body), n)

def sl.BodyOks(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, rs: List<&2, SL.Req>
) -> Type:
  match rs:
    case Nil{}:
      Unit
    case Con{r, rest}:
      sl.BodyOk(x, meta, extra, r) & sl.BodyOks(x, meta, extra, rest)

# a request's body has at most 64 registers (Cg.compile_def.built commits only then)
def sl.RegsOk(r: SL.Req) -> Bool:
  match r:
    case SL.Req{_, _, +ar, _, _, _, +mr}:
      Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n)

def sl.AllRegs(rs: List<&2, SL.Req>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{r, rest}:
      sl.RegsOk(r) && sl.AllRegs(rest)

def sl.allregs.snoc(rs: List<&2, SL.Req>, +r: SL.Req,
  +h: {sl.AllRegs(rs) == True{} : Bool}, +hr: {sl.RegsOk(r) == True{} : Bool}) ->
  {sl.AllRegs(List.append(&2, SL.Req, rs, Con{r, Nil{}})) == True{} : Bool}:
  match rs:
    case Nil{}:
      K.bool.and_i(sl.RegsOk(r), True{}, hr, {==})
    case Con{+x, +rest}:
      K.bool.and_i(sl.RegsOk(x), sl.AllRegs(List.append(&2, SL.Req, rest, Con{r, Nil{}})),
        K.bool.and_l(sl.RegsOk(x), sl.AllRegs(rest), h),
        sl.allregs.snoc(rest, r, K.bool.and_r(sl.RegsOk(x), sl.AllRegs(rest), h), hr))

def sl.allregs.commit(a: Bool, +r: SL.Req, +reqs: List<&2, SL.Req>, +h: {sl.AllRegs(reqs) == True{} : Bool}) ->
  {sl.AllRegs(sl.collect.commit(a && sl.RegsOk(r), r, reqs)) == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.case(sl.RegsOk(r), {sl.AllRegs(sl.collect.commit(sl.RegsOk(r), r, reqs)) == True{} : Bool},
        +ht =>
          %Equal.sym(Bool, sl.RegsOk(r), True{}, ht) : {sl.AllRegs(sl.collect.commit(_, r, reqs)) == True{} : Bool}
          sl.allregs.snoc(reqs, r, h, ht),
        +hf =>
          %Equal.sym(Bool, sl.RegsOk(r), False{}, hf) : {sl.AllRegs(sl.collect.commit(_, r, reqs)) == True{} : Bool}
          h)

def sl.allregs.built(
  res: Maybe<&2, Cg.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +cid: U32, +bud: U32, +reqs: List<&2, SL.Req>, +h: {sl.AllRegs(reqs) == True{} : Bool}) ->
  {sl.AllRegs(sl.collect.built(res, k, ar, qm, cid, bud, reqs)) == True{} : Bool}:
  match res:
    case None{}:
      h
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      sl.allregs.commit(U32.is_ne(bud1, 0), SL.Req{cid, k, ar, Cg.Cg.info.qmask(info), ul, body, mr}, reqs, h)

def sl.allregs.sig(
  sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.Req>, +h: {sl.AllRegs(reqs) == True{} : Bool}) ->
  {sl.AllRegs(sl.collect.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)) == True{} : Bool}:
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      sl.allregs.built(
        Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, ar, qm, cid, bud, reqs, h)
    case Cg.Cg.SigRes.bad{}:
      h
    case Cg.Cg.SigRes.any{}:
      h

def sl.allregs.if(
  ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +reqs: List<&2, SL.Req>, +h: {sl.AllRegs(reqs) == True{} : Bool}) ->
  {sl.AllRegs(sl.collect.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs)) == True{} : Bool}:
  match ok:
    case False{}:
      h
    case True{}:
      sl.allregs.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, reqs, h)

def sl.allregs.def(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.Req>, +h: {sl.AllRegs(reqs) == True{} : Bool}) ->
  {sl.AllRegs(sl.collect.def(k, v, at, sz, ids, refs, rc, consts, acc, reqs)) == True{} : Bool}:
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, funcs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +b_pre = Bool.not(is_dup) && Bool.not(is_prim) && U32.is_le(sz, 640)
      +b_lt = U32.is_lt(cid, 8000)
      +b_post = Cg.Cg.takes_term(v)
      sl.allregs.if(b_pre && b_lt && b_post,
        k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, reqs, h)

def sl.allregs.fwd(
  dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +acc: Cg.Cg.LoopAcc, +reqs: List<&2, SL.Req>, +h: {sl.AllRegs(reqs) == True{} : Bool}) ->
  {sl.AllRegs(sl.collect.fwd(dl, el, ids, refs, rc, consts, acc, reqs)) == True{} : Bool}:
  match dl el:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      +reqs1 = sl.collect.def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, reqs)
      sl.allregs.fwd(rds, res, ids, refs, rc, consts, acc1, reqs1,
        sl.allregs.def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, reqs, h))
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h

def sl.allregs.reqs(+ds: List<&2, Bk.Def>) -> {sl.AllRegs(sl.reqs(ds)) == True{} : Bool}:
  sl.allregs.fwd(ds, sl.es(ds), sl.ids(ds), sl.refs(ds), sl.rc(ds), sl.consts(ds), sl.init(ds), Nil{}, {==})

def sl.allregs.get(rs: List<&2, SL.Req>, +j: Nat, +r: SL.Req, +h: {sl.AllRegs(rs) == True{} : Bool},
  +hget: {List.get(&2, SL.Req, rs, j) == Some{r} : Maybe<&2, SL.Req>}) -> {sl.RegsOk(r) == True{} : Bool}:
  match rs j:
    case Nil{} _:
      Empty.absurd({sl.RegsOk(r) == True{} : Bool}, sl.none_ne_some(SL.Req, r, hget))
    case Con{+x, +rest} 0n:
      %sl.some.inj(SL.Req, x, r, hget) : {sl.RegsOk(_) == True{} : Bool}
      K.bool.and_l(sl.RegsOk(x), sl.AllRegs(rest), h)
    case Con{+x, +rest} 1n+p:
      sl.allregs.get(rest, p, r, K.bool.and_r(sl.RegsOk(x), sl.AllRegs(rest), h), hget)

def sl.reqok.of_body(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, r: SL.Req,
  hb: sl.BodyOk(x, meta, extra, r), +hrg: {sl.RegsOk(r) == True{} : Bool}
) -> sl.ReqOk(x, meta, extra, r):
  match r:
    case SL.Req{+cid, +k, +ar, +qm, +ul, +body, +mr}:
      ST.st.wrap_body_ok(x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), k, ar, qm, ul, body,
        VS.le_to_bool(Cg.Cg.r.first(ar), Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), VS.nat_max.le_r(mr, Cg.Cg.r.first(ar))), hrg, hb)

def sl.reqoks.of_bodies(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, rs: List<&2, SL.Req>,
  hbs: sl.BodyOks(x, meta, extra, rs), +hall: {sl.AllRegs(rs) == True{} : Bool}
) -> sl.ReqOks(x, meta, extra, rs):
  match rs:
    case Nil{}:
      Unit{}
    case Con{+r, +rest}:
      (hb, hrest) = hbs
      (sl.reqok.of_body(x, meta, extra, r, hb, K.bool.and_l(sl.RegsOk(r), sl.AllRegs(rest), hall)),
        sl.reqoks.of_bodies(x, meta, extra, rest, hrest, K.bool.and_r(sl.RegsOk(r), sl.AllRegs(rest), hall)))

def sl.dispatch.ok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +meta: Mc.Img.Trie,
  hbodies: sl.BodyOks(I.Cx.of(ds, k, first), meta, sl.extra(ds), sl.reqs(ds)),
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(sl.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> SS.DispatchOk(I.Cx.of(ds, k, first), meta, sl.extra(ds), sl.cg(ds)):
  +x = I.Cx.of(ds, k, first)
  +acc0 = sl.init(ds)
  +es = sl.es(ds)
  +ids = sl.ids(ds)
  +refs = sl.refs(ds)
  +rc = sl.rc(ds)
  +consts = sl.consts(ds)
  +reqsF = sl.collect.fwd(ds, es, ids, refs, rc, consts, acc0, Nil{})
  +hacc0 = sl.init.sem(ds)
  +hres = sl.defs.ok(ds, es, ids, refs, rc, consts, acc0, Nil{}, hacc0)
  reqProofs = sl.reqoks.of_bodies(x, meta, sl.extra(ds), sl.reqs(ds), hbodies, sl.allregs.reqs(ds))
  hmap = sl.finish(x, meta, sl.fs(ds), reqsF, sl.acc(ds), hres, {==}, reqProofs)
  ST.st.make_dispatch_ok(x, meta, sl.cg(ds), sl.fs(ds), hmap)
