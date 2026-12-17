# compiler: the BAILOUT fact of every compiled def (rdp.st.bail)
# =============================================================================
#
# 1. The compile loop: a name with a cg entry w is the name of the book's first
#    def of that name, and Cg.sig.go of its body is ok{arity(w), qmask(w)}.
# 2. The walk: on a sig.go ok{ar, qm} body and ar arguments, M.walk never waits,
#    and a quantity Q2 read as Q1 changes no move (Cg.sig.nany keeps every
#    param-taking node on a path to an ok leaf).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/impl.bend as IP
import ../Machine/moves/spec.bend as Mv
import ./impl.bend as Cg
import ./spec.bend as CS
import ./proof.bend as CPf
import ./sem_spec.bend as SS
import ./sem_loop.bend as SL
import ./sem_imgcg.bend as SIC
import ./sem_tree_g5s.bend as TG

# Types
# -----

# the def m of a cg entry w: its body's signature is w's
def bsg.DS(+ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>, +w: U32) -> Type:
  match m:
    case None{}:
      Empty
    case Some{Bk.Def{_, _, +v, _}}:
      {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(w), Cg.Cg.info.qmask(w)} : Cg.Cg.SigRes}

def bsg.A(+ds: List<&2, Bk.Def>, gc: Maybe<&2, U32>, +k: List<&2, Word(8n)>) -> Type:
  match gc:
    case None{}:
      Unit
    case Some{+w}:
      bsg.DS(ds, El.Book.get(ds, k), w)

# the loop invariant at one name, with gc the cg trie's value and dl the defs
# left: cg has k only if seen has it; seen's values are not 0; bsg.A; a name
# not seen has its first def in dl
def bsg.Jg(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, gc: Maybe<&2, U32>, +k: List<&2, Word(8n)>) -> Type:
  {SIC.SIC.none(gc) || SIC.SIC.nz(seen, k) == True{} : Bool} &
  {SIC.SIC.none(Mc.Img.trie.get(k, seen)) || SIC.SIC.nz(seen, k) == True{} : Bool} &
  bsg.A(ds, gc, k) &
  ({SIC.SIC.nz(seen, k) == False{} : Bool} -> {El.Book.get(ds, k) == El.Book.get(dl, k) : Maybe<Bk.Def>})

def bsg.J(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +k: List<&2, Word(8n)>) -> Type:
  bsg.Jg(ds, dl, seen, Mc.Img.trie.get(k, cg), k)

type bsg.InvT<+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie> is Data:
  bsg.InvT{fn: @+k:List<&2, Word(8n)> -> bsg.J(ds, dl, seen, cg, k)}

def bsg.Inv(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, acc: Cg.Cg.LoopAcc) -> Data:
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, _, _}:
      bsg.InvT<ds, dl, seen, cg>

type bsg.FinT<+ds: List<&2, Bk.Def>, +cg: Mc.Img.Trie> is Data:
  bsg.FinT{fn: @+k:List<&2, Word(8n)> -> bsg.A(ds, Mc.Img.trie.get(k, cg), k)}

def bsg.Fin(+ds: List<&2, Bk.Def>, acc: Cg.Cg.LoopAcc) -> Data:
  match acc:
    case Cg.Cg.LoopAcc{_, _, _, +cg, _, _}:
      bsg.FinT<ds, cg>

# Functions
# ---------

def bsg.at(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +inv: bsg.InvT<ds, dl, seen, cg>, +k: List<&2, Word(8n)>) -> bsg.J(ds, dl, seen, cg, k):
  match inv:
    case bsg.InvT{+fn}:
      fn(k)

def bsg.j1(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +gc: Maybe<&2, U32>, +k: List<&2, Word(8n)>,
  h: bsg.Jg(ds, dl, seen, gc, k)) -> {SIC.SIC.none(gc) || SIC.SIC.nz(seen, k) == True{} : Bool}:
  match h:
    case (a, _):
      a

def bsg.j2(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +gc: Maybe<&2, U32>, +k: List<&2, Word(8n)>,
  h: bsg.Jg(ds, dl, seen, gc, k)) -> {SIC.SIC.none(Mc.Img.trie.get(k, seen)) || SIC.SIC.nz(seen, k) == True{} : Bool}:
  match h:
    case (_, (b, _)):
      b

def bsg.j3(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +gc: Maybe<&2, U32>, +k: List<&2, Word(8n)>,
  h: bsg.Jg(ds, dl, seen, gc, k)) -> bsg.A(ds, gc, k):
  match h:
    case (_, (_, (c, _))):
      c

def bsg.j4(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +gc: Maybe<&2, U32>, +k: List<&2, Word(8n)>,
  h: bsg.Jg(ds, dl, seen, gc, k)) ->
  {SIC.SIC.nz(seen, k) == False{} : Bool} -> {El.Book.get(ds, k) == El.Book.get(dl, k) : Maybe<Bk.Def>}:
  match h:
    case (_, (_, (_, d))):
      d

def bsg.pre1(+seen: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +cid: U32,
  h: {SIC.SIC.nz(seen, k0) == False{} : Bool} & {U32.is_lt(cid, 8192) == True{} : Bool}) -> {SIC.SIC.nz(seen, k0) == False{} : Bool}:
  match h:
    case (a, _):
      a

def bsg.pre2(+seen: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +cid: U32,
  h: {SIC.SIC.nz(seen, k0) == False{} : Bool} & {U32.is_lt(cid, 8192) == True{} : Bool}) -> {U32.is_lt(cid, 8192) == True{} : Bool}:
  match h:
    case (_, b):
      b

# a name added to seen: the defs left lose their head
def bsg.inv.seen(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +inv: bsg.InvT<ds, Con{Bk.Def{k0, T, v, o}, rds}, seen, cg>) ->
  bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), cg>:
  +s1 = Mc.Img.trie.add(seen, k0, 1)
  +dl = Con{Bk.Def{k0, T, v, o}, rds}
  bsg.InvT{+k =>
    +gc = Mc.Img.trie.get(k, cg)
    +jk = bsg.at(ds, dl, seen, cg, inv, k)
    +h1 = bsg.j1(ds, dl, seen, gc, k, jk)
    +h2 = bsg.j2(ds, dl, seen, gc, k, jk)
    +h3 = bsg.j3(ds, dl, seen, gc, k, jk)
    +h4 = bsg.j4(ds, dl, seen, gc, k, jk)
    +g2 = bsg.j2(ds, dl, seen, Mc.Img.trie.get(k0, cg), k0, bsg.at(ds, dl, seen, cg, inv, k0))
    +p1 : {SIC.SIC.none(gc) || SIC.SIC.nz(s1, k) == True{} : Bool} =
      K.bool.case(SIC.SIC.none(gc), {SIC.SIC.none(gc) || SIC.SIC.nz(s1, k) == True{} : Bool},
        +ht => K.bool.or_l(SIC.SIC.none(gc), SIC.SIC.nz(s1, k), ht),
        +hf => K.bool.or_r(SIC.SIC.none(gc), SIC.SIC.nz(s1, k),
          SIC.SIC.nz_add(seen, k0, k, (%hf : {Bool.or(_, SIC.SIC.nz(seen, k)) == True{} : Bool}; h1))))
    +p2 = SIC.SIC.seen_add(seen, k0, k, h2)
    +p4 : {SIC.SIC.nz(s1, k) == False{} : Bool} -> {El.Book.get(ds, k) == El.Book.get(rds, k) : Maybe<Bk.Def>} =
      +hnz =>
        IP.st.tr.name.split(k0, k, Sd.Name.is_eq(k0, k), {==}, {El.Book.get(ds, k) == El.Book.get(rds, k) : Maybe<Bk.Def>},
          +eq => _ =>
            +ht : {SIC.SIC.nz(s1, k) == True{} : Bool} = (%eq : {SIC.SIC.nz(s1, _) == True{} : Bool}; SIC.SIC.nz_add_self(seen, k0, g2))
            K.bool.tf2({El.Book.get(ds, k) == El.Book.get(rds, k) : Maybe<Bk.Def>}, SIC.SIC.nz(s1, k), ht, hnz),
          _ => +hb =>
            +hnz0 : {SIC.SIC.nz(seen, k) == False{} : Bool} =
              (%SIC.SIC.tr.get_diff(seen, k0, 1, k, hb) : {U32.is_ne(Mc.Img.trie.find.of(_), 0) == False{} : Bool}; hnz)
            +e4 = h4(hnz0)
            (%hb : {El.Book.get(ds, k) == El.Book.get.if(_, Bk.Def{k0, T, v, o}, El.Book.get(rds, k)) : Maybe<Bk.Def>}; e4))
    (p1, (p2, (h3, p4)))}

# a committed name k0, first def of its name, with its signature
def bsg.inv.add(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +info: U32,
  +inv0: bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), cg>,
  +hcg0: {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
  +hs2: {SIC.SIC.none(Mc.Img.trie.get(k0, seen)) || SIC.SIC.nz(seen, k0) == True{} : Bool},
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes}) ->
  bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), Mc.Img.trie.add(cg, k0, info)>:
  +s1 = Mc.Img.trie.add(seen, k0, 1)
  +cg1 = Mc.Img.trie.add(cg, k0, info)
  bsg.InvT{+k =>
    IP.st.tr.name.split(k0, k, Sd.Name.is_eq(k0, k), {==}, bsg.J(ds, rds, s1, cg1, k),
      +eq => _ =>
        +hn1 = SIC.SIC.nz_add_self(seen, k0, hs2)
        +q2 = bsg.j2(ds, rds, s1, Mc.Img.trie.get(k0, cg), k0, bsg.at(ds, rds, s1, cg, inv0, k0))
        +eg : {Mc.Img.trie.get(k0, cg1) == Some{info} : Maybe<&2, U32>} =
          SIC.SIC.tr.get_same_none(cg, k0, info, SIC.SIC.none_ok(Mc.Img.trie.get(k0, cg), hcg0))
        +p3 : bsg.A(ds, Mc.Img.trie.get(k0, cg1), k0) =
          (%Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k0, cg1), Some{info}, eg) : bsg.A(ds, _, k0);
            (%Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, k0), Some{Bk.Def{k0, T, v, o}}, hget) : bsg.DS(ds, _, info); hsig))
        +p1 = K.bool.or_r(SIC.SIC.none(Mc.Img.trie.get(k0, cg1)), SIC.SIC.nz(s1, k0), hn1)
        +p4 : {SIC.SIC.nz(s1, k0) == False{} : Bool} -> {El.Book.get(ds, k0) == El.Book.get(rds, k0) : Maybe<Bk.Def>} =
          +hnz => K.bool.tf2({El.Book.get(ds, k0) == El.Book.get(rds, k0) : Maybe<Bk.Def>}, SIC.SIC.nz(s1, k0), hn1, hnz)
        +r : bsg.J(ds, rds, s1, cg1, k0) = (p1, (q2, (p3, p4)))
        (%eq : bsg.J(ds, rds, s1, cg1, _); r),
      _ => +hb =>
        (%Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, cg1), Mc.Img.trie.get(k, cg), SIC.SIC.tr.get_diff(cg, k0, info, k, hb)) :
          bsg.Jg(ds, rds, s1, _, k);
          bsg.at(ds, rds, s1, cg, inv0, k)))}

def bsg.inv.commit(ok: Bool, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +info: U32, +smeta: U32, +fn: Cr.Cir.Func, +ar: Nat,
  +inv0: bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), cg>,
  +hcg0: {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
  +hs2: {SIC.SIC.none(Mc.Img.trie.get(k0, seen)) || SIC.SIC.nz(seen, k0) == True{} : Bool},
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes}) ->
  bsg.Inv(ds, rds, Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, Mc.Img.trie.add(seen, k0, 1), cg, meta, funcs, k0, info, smeta, fn, ar)):
  match ok:
    case False{}:
      inv0
    case True{}:
      bsg.inv.add(ds, k0, T, v, o, rds, seen, cg, info, inv0, hcg0, hs2, hget, hsig)

def bsg.inv.built(res: Maybe<&2, Cg.Cg.Out>, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +ar: Nat, +qm: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +inv0: bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), cg>,
  +hcg0: {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
  +hs2: {SIC.SIC.none(Mc.Img.trie.get(k0, seen)) || SIC.SIC.nz(seen, k0) == True{} : Bool},
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +hsr: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hqm: {U32.is_lt(qm, 16) == True{} : Bool}) ->
  bsg.Inv(ds, rds, Cg.Cg.compile_def.built(res, k0, ar, qm, Cg.Cg.pack_meta(cid, ar, qm), cid, bud,
    Mc.Img.trie.add(seen, k0, 1), cg, meta, funcs)):
  match res:
    case None{}:
      inv0
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)),
        wrapped, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +iar : {Cg.Cg.info.arity(info) == ar : Nat} = CPf.pack_info.arity(cid, ar, qm, dp, Bool.not(ue), hnt, hid, h1, h4)
      +iqm : {Cg.Cg.info.qmask(info) == qm : U32} = CPf.pack_info.qmask(cid, ar, qm, dp, Bool.not(ue), hnt, hid, h4, hqm)
      +hsig : {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes} =
        (%Equal.sym(Nat, Cg.Cg.info.arity(info), ar, iar) :
          {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{_, Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes};
          (%Equal.sym(U32, Cg.Cg.info.qmask(info), qm, iqm) :
            {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, _} : Cg.Cg.SigRes}; hsr))
      bsg.inv.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n), ds, k0, T, v, o, rds,
        cid, bud, bud1, seen, cg, meta, funcs, info, Cg.Cg.pack_meta(cid, ar, qm), fn, ar, inv0, hcg0, hs2, hget, hsig)

def bsg.inv.sig(sr: Cg.Cg.SigRes, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +inv0: bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), cg>,
  +hcg0: {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
  +hs2: {SIC.SIC.none(Mc.Img.trie.get(k0, seen)) || SIC.SIC.nz(seen, k0) == True{} : Bool},
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +esr: {Cg.Cg.sig.go(v, 0n, 0n, 0) == sr : Cg.Cg.SigRes},
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +hsok: {CS.Sig.ok(sr) == True{} : Bool}) ->
  bsg.Inv(ds, rds, Cg.Cg.compile_def.sig(sr, k0, v, at, ids, refs, rc, consts, cid, bud, Mc.Img.trie.add(seen, k0, 1), cg, meta, funcs)):
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +h14 = K.bool.and_l(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), hsok)
      +hqm = K.bool.and_r(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), hsok)
      +h1 = K.bool.and_l(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +h4 = K.bool.and_r(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k0, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      bsg.inv.built(
        Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        ds, k0, T, v, o, rds, ar, qm, cid, bud, seen, cg, meta, funcs, inv0, hcg0, hs2, hget, esr, hid, h1, h4, hqm)
    case Cg.Cg.SigRes.bad{}:
      inv0
    case Cg.Cg.SigRes.any{}:
      inv0

def bsg.inv.if(ok: Bool, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +inv: bsg.InvT<ds, Con{Bk.Def{k0, T, v, o}, rds}, seen, cg>,
  hpre: @+hok:{ok == True{} : Bool} -> {SIC.SIC.nz(seen, k0) == False{} : Bool} & {U32.is_lt(cid, 8192) == True{} : Bool}) ->
  bsg.Inv(ds, rds, Cg.Cg.compile_def.if(ok, k0, v, at, ids, refs, rc, consts, cid, bud, Mc.Img.trie.add(seen, k0, 1), cg, meta, funcs)):
  match ok:
    case False{}:
      bsg.inv.seen(ds, k0, T, v, o, rds, seen, cg, inv)
    case True{}:
      +inv0 = bsg.inv.seen(ds, k0, T, v, o, rds, seen, cg, inv)
      +hp = hpre({==})
      +hdup = bsg.pre1(seen, k0, cid, hp)
      +hid = bsg.pre2(seen, k0, cid, hp)
      +dl = Con{Bk.Def{k0, T, v, o}, rds}
      +gc0 = Mc.Img.trie.get(k0, cg)
      +j0 = bsg.at(ds, dl, seen, cg, inv, k0)
      +g1 = bsg.j1(ds, dl, seen, gc0, k0, j0)
      +g2 = bsg.j2(ds, dl, seen, gc0, k0, j0)
      +g4 = bsg.j4(ds, dl, seen, gc0, k0, j0)
      +hcg0 = K.bool.case(SIC.SIC.none(Mc.Img.trie.get(k0, cg)), {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
        +ht => ht,
        +hf => K.bool.tf2({SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool}, SIC.SIC.nz(seen, k0),
          (%hf : {Bool.or(_, SIC.SIC.nz(seen, k0)) == True{} : Bool}; g1), hdup))
      +e4 = g4(hdup)
      +hget : {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>} =
        (%IP.st.tr.name.eq.refl(k0) : {El.Book.get(ds, k0) == El.Book.get.if(_, Bk.Def{k0, T, v, o}, El.Book.get(rds, k0)) : Maybe<Bk.Def>}; e4)
      bsg.inv.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), ds, k0, T, v, o, rds, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs,
        inv0, hcg0, g2, hget, {==}, hid, CPf.sig.ok(v))

def bsg.inv.step(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.Cg.LoopAcc,
  +inv: bsg.Inv(ds, Con{Bk.Def{k0, T, v, o}, rds}, acc)) ->
  bsg.Inv(ds, rds, Cg.Cg.compile_def(k0, v, at, sz, ids, refs, rc, consts, acc)):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k0), 0)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k0), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      +takes = Cg.Cg.takes_term(v)
      +ok = Bool.not(is_dup) && Bool.not(is_prim) && ok_size && takes
      bsg.inv.if(ok, ds, k0, T, v, o, rds, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, inv,
        +hok =>
          +hl = K.bool.and_l((Bool.not(is_dup) && Bool.not(is_prim)) && ok_size, takes, hok)
          +hpair = K.bool.and_l(Bool.not(is_dup) && Bool.not(is_prim), ok_size, hl)
          +hos = K.bool.and_r(Bool.not(is_dup) && Bool.not(is_prim), ok_size, hl)
          +hnd = K.bool.and_l(Bool.not(is_dup), Bool.not(is_prim), hpair)
          +hdup : {SIC.SIC.nz(seen, k0) == False{} : Bool} = K.bool.not_t(is_dup, hnd)
          +hlt = K.bool.and_r(U32.is_le(sz, 640), U32.is_lt(cid, 8000), hos)
          (hdup, SL.sl.cid_lt8192(cid, hlt)))

def bsg.fin.of(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, acc: Cg.Cg.LoopAcc, +inv: bsg.Inv(ds, dl, acc)) -> bsg.Fin(ds, acc):
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, _, _}:
      bsg.FinT{+k =>
        bsg.j3(ds, dl, seen, Mc.Img.trie.get(k, cg), k, bsg.at(ds, dl, seen, cg, inv, k))}

def bsg.inv.defs(dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>, +ds: List<&2, Bk.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc,
  +inv: bsg.Inv(ds, dl, acc)) ->
  bsg.Fin(ds, Cg.Cg.compile_defs(dl, el, ids, refs, rc, consts, acc)):
  match dl el:
    case Con{Bk.Def{+k, +T, +v, +o}, +rds} Con{Mc.Img.Def{_, +at, +upto}, +res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      bsg.inv.defs(rds, res, ds, ids, refs, rc, consts, acc1,
        bsg.inv.step(ds, k, T, v, o, rds, at, U32.sub(upto, at), ids, refs, rc, consts, acc, inv))
    case Con{Bk.Def{+k, +T, +v, +o}, +rds} Nil{}:
      bsg.fin.of(ds, Con{Bk.Def{k, T, v, o}, rds}, acc, inv)
    case Nil{} _:
      bsg.fin.of(ds, Nil{}, acc, inv)

def bsg.inv.init(+ds: List<&2, Bk.Def>) -> bsg.InvT<ds, ds, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}>:
  bsg.InvT{+k => ({==}, ({==}, (Unit{}, _ => {==})))}

def bsg.fin.get(+ds: List<&2, Bk.Def>, acc: Cg.Cg.LoopAcc, +fin: bsg.Fin(ds, acc), +k: List<&2, Word(8n)>) ->
  bsg.A(ds, Mc.Img.trie.get(k, SL.sl.acc.cg(acc)), k):
  match acc:
    case Cg.Cg.LoopAcc{_, _, _, +cg, _, _}:
      match fin:
        case bsg.FinT{+fn}:
          fn(k)

# THEOREM: a name with a cg entry w names a def whose body's signature is w's
def bsg.cg_def(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> bsg.A(ds, Mc.Img.trie.get(k, SL.sl.cg(ds)), k):
  +acc0 = Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Hp.CgMeta.prims(ds), Nil{}}
  bsg.fin.get(ds, Hp.CgMeta.accum(ds),
    bsg.inv.defs(ds, Hp.CgMeta.es(ds), ds, Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.rc(ds), Hp.CgMeta.consts(ds),
      acc0, bsg.inv.init(ds)), k)
