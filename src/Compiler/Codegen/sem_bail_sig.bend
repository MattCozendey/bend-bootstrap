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
import ../Machine/canon/spec.bend as C
import ../Machine/heap/spec.bend as Hp
import ../Machine/prims/spec.bend as Pr
import ../Machine/canon/impl.bend as CP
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
def bsg.DS(+ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>, +w: U32) -> Data:
  match m:
    case None{}:
      Empty
    case Some{Bk.Def{_, _, +v, _}}:
      {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(w), Cg.Cg.info.qmask(w)} : Cg.Cg.SigRes}

def bsg.A(+ds: List<&2, Bk.Def>, gc: Maybe<&2, U32>, +k: List<&2, Word(8n)>) -> Data:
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

type bsg.W<+n: Nat, +ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie> is Data:
  bsg.W.init{e1: {dl == ds : List<&2, Bk.Def>}, e2: {seen == Mc.Img.Trie.none{} : Mc.Img.Trie}, e3: {cg == Mc.Img.Trie.none{} : Mc.Img.Trie}}
  bsg.W.seen{n0: Nat, k0: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, o: Bool, s0: Mc.Img.Trie,
    w: bsg.W<n0, ds, Con{Bk.Def{k0, T, v, o}, dl}, s0, cg>,
    en: {n == 1n+n0 : Nat}, es: {seen == Mc.Img.trie.add(s0, k0, 1) : Mc.Img.Trie}}
  bsg.W.add{n0: Nat, k0: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, o: Bool, s0: Mc.Img.Trie, cg0: Mc.Img.Trie, info: U32,
    w: bsg.W<n0, ds, dl, Mc.Img.trie.add(s0, k0, 1), cg0>,
    hcg0: {SIC.SIC.none(Mc.Img.trie.get(k0, cg0)) == True{} : Bool},
    hs2: {SIC.SIC.none(Mc.Img.trie.get(k0, s0)) || SIC.SIC.nz(s0, k0) == True{} : Bool},
    hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
    hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes},
    en: {n == 1n+n0 : Nat}, es: {seen == Mc.Img.trie.add(s0, k0, 1) : Mc.Img.Trie}, ec: {cg == Mc.Img.trie.add(cg0, k0, info) : Mc.Img.Trie}}

type bsg.InvT<+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie> is Data:
  bsg.InvT{n: Nat, w: bsg.W<n, ds, dl, seen, cg>}

def bsg.Inv(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, acc: Cg.Cg.LoopAcc) -> Data:
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, _, _, +frs}:
      bsg.InvT<ds, dl, seen, cg>

type bsg.FinT<+ds: List<&2, Bk.Def>, +cg: Mc.Img.Trie> is Data:
  bsg.FinT{dl: List<&2, Bk.Def>, seen: Mc.Img.Trie, +inv: bsg.InvT<ds, dl, seen, cg>}

def bsg.Fin(+ds: List<&2, Bk.Def>, acc: Cg.Cg.LoopAcc) -> Data:
  match acc:
    case Cg.Cg.LoopAcc{_, _, _, +cg, _, _, +frs}:
      bsg.FinT<ds, cg>

# Functions
# ---------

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

def bsg.z_ne_s(+n0: Nat, +e: {0n == 1n+n0 : Nat}) -> Empty:
  K.bool.ff(Empty, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+n0, 0n, Equal.sym(Nat, 0n, 1n+n0, e)))

def bsg.w.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def bsg.succ_inj(+p: Nat, +n0: Nat, +e: {1n+p == 1n+n0 : Nat}) -> {n0 == p : Nat}:
  Equal.sym(Nat, p, n0, Equal.cong(Nat, Nat, z => bsg.w.pred(z), 1n+p, 1n+n0, e))

def bsg.init.at(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +k: List<&2, Word(8n)>,
  +e1: {dl == ds : List<&2, Bk.Def>}, +e2: {seen == Mc.Img.Trie.none{} : Mc.Img.Trie}, +e3: {cg == Mc.Img.Trie.none{} : Mc.Img.Trie}) -> bsg.J(ds, dl, seen, cg, k):
  r0 : bsg.J(ds, ds, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, k) = ({==}, ({==}, (Unit{}, _ => {==})))
  r1 : bsg.J(ds, dl, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, k) = (%Equal.sym(List<&2, Bk.Def>, dl, ds, e1) : bsg.J(ds, _, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, k); r0)
  r2 : bsg.J(ds, dl, seen, Mc.Img.Trie.none{}, k) = (%Equal.sym(Mc.Img.Trie, seen, Mc.Img.Trie.none{}, e2) : bsg.J(ds, dl, _, Mc.Img.Trie.none{}, k); r1)
  (%Equal.sym(Mc.Img.Trie, cg, Mc.Img.Trie.none{}, e3) : bsg.J(ds, dl, seen, _, k); r2)

def bsg.seen.at(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +k: List<&2, Word(8n)>,
  jk: bsg.Jg(ds, Con{Bk.Def{k0, T, v, o}, rds}, seen, Mc.Img.trie.get(k, cg), k),
  jk0: bsg.J(ds, Con{Bk.Def{k0, T, v, o}, rds}, seen, cg, k0)) ->
  bsg.J(ds, rds, Mc.Img.trie.add(seen, k0, 1), cg, k):
  match jk:
    case (+h1, (+h2, (+h3, h4))):
      +s1 = Mc.Img.trie.add(seen, k0, 1)
      +dl : List<&2, Bk.Def> = Con{Bk.Def{k0, T, v, o}, rds}
      +gc = Mc.Img.trie.get(k, cg)
      +g2 = bsg.j2(ds, dl, seen, Mc.Img.trie.get(k0, cg), k0, jk0)
      +p1 : {SIC.SIC.none(gc) || SIC.SIC.nz(s1, k) == True{} : Bool} =
        K.bool.case(SIC.SIC.none(gc), {SIC.SIC.none(gc) || SIC.SIC.nz(s1, k) == True{} : Bool},
          +ht => K.bool.or_l(SIC.SIC.none(gc), SIC.SIC.nz(s1, k), ht),
          +hf => K.bool.or_r(SIC.SIC.none(gc), SIC.SIC.nz(s1, k),
            SIC.SIC.nz_add(seen, k0, k, (%hf : {Bool.or(_, SIC.SIC.nz(seen, k)) == True{} : Bool}; h1))))
      +p2 = SIC.SIC.seen_add(seen, k0, k, h2)
      p4 : {SIC.SIC.nz(s1, k) == False{} : Bool} -> {El.Book.get(ds, k) == El.Book.get(rds, k) : Maybe<Bk.Def>} =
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
      (p1, (p2, (h3, p4)))

def bsg.add.at(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +info: U32, +k: List<&2, Word(8n)>,
  jk: bsg.J(ds, rds, Mc.Img.trie.add(seen, k0, 1), cg, k), jk0: bsg.J(ds, rds, Mc.Img.trie.add(seen, k0, 1), cg, k0),
  +hcg0: {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
  +hs2: {SIC.SIC.none(Mc.Img.trie.get(k0, seen)) || SIC.SIC.nz(seen, k0) == True{} : Bool},
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes}) ->
  bsg.J(ds, rds, Mc.Img.trie.add(seen, k0, 1), Mc.Img.trie.add(cg, k0, info), k):
  +s1 = Mc.Img.trie.add(seen, k0, 1)
  +cg1 = Mc.Img.trie.add(cg, k0, info)
  IP.st.tr.name.split(k0, k, Sd.Name.is_eq(k0, k), {==}, bsg.J(ds, rds, s1, cg1, k),
    +eq => _ =>
      +hn1 = SIC.SIC.nz_add_self(seen, k0, hs2)
      +q2 = bsg.j2(ds, rds, s1, Mc.Img.trie.get(k0, cg), k0, jk0)
      +eg : {Mc.Img.trie.get(k0, cg1) == Some{info} : Maybe<&2, U32>} =
        SIC.SIC.tr.get_same_none(cg, k0, info, SIC.SIC.none_ok(Mc.Img.trie.get(k0, cg), hcg0))
      +p3 : bsg.A(ds, Mc.Img.trie.get(k0, cg1), k0) =
        (%Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k0, cg1), Some{info}, eg) : bsg.A(ds, _, k0);
          (%Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, k0), Some{Bk.Def{k0, T, v, o}}, hget) : bsg.DS(ds, _, info); hsig))
      +p1 = K.bool.or_r(SIC.SIC.none(Mc.Img.trie.get(k0, cg1)), SIC.SIC.nz(s1, k0), hn1)
      p4 : {SIC.SIC.nz(s1, k0) == False{} : Bool} -> {El.Book.get(ds, k0) == El.Book.get(rds, k0) : Maybe<Bk.Def>} =
        +hnz => K.bool.tf2({El.Book.get(ds, k0) == El.Book.get(rds, k0) : Maybe<Bk.Def>}, SIC.SIC.nz(s1, k0), hn1, hnz)
      r : bsg.J(ds, rds, s1, cg1, k0) = (p1, (q2, (p3, p4)))
      (%eq : bsg.J(ds, rds, s1, cg1, _); r),
    _ => +hb =>
      (%Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, cg1), Mc.Img.trie.get(k, cg), SIC.SIC.tr.get_diff(cg, k0, info, k, hb)) :
        bsg.Jg(ds, rds, s1, _, k);
        jk))

def bsg.w.at(+n: Nat, +ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +w: bsg.W<n, ds, dl, seen, cg>, +k: List<&2, Word(8n)>) ->
  bsg.J(ds, dl, seen, cg, k):
  match n:
    case 0n:
      match w:
        case bsg.W.init{+e1, +e2, +e3}:
          bsg.init.at(ds, dl, seen, cg, k, e1, e2, e3)
        case bsg.W.seen{+n0, _, _, _, _, _, _, +en, _}:
          Empty.absurd(bsg.J(ds, dl, seen, cg, k), bsg.z_ne_s(n0, en))
        case bsg.W.add{+n0, _, _, _, _, _, _, _, _, _, _, _, _, +en, _, _}:
          Empty.absurd(bsg.J(ds, dl, seen, cg, k), bsg.z_ne_s(n0, en))
    case 1n+p:
      match w:
        case bsg.W.init{+e1, +e2, +e3}:
          bsg.init.at(ds, dl, seen, cg, k, e1, e2, e3)
        case bsg.W.seen{+n0, +k0, +T, +v, +o, +s0, +w0, +en, +es}:
          +d0 : List<&2, Bk.Def> = Con{Bk.Def{k0, T, v, o}, dl}
          +w1 : bsg.W<p, ds, d0, s0, cg> = (%bsg.succ_inj(p, n0, en) : bsg.W<_, ds, d0, s0, cg>; w0)
          r : bsg.J(ds, dl, Mc.Img.trie.add(s0, k0, 1), cg, k) =
            bsg.seen.at(ds, k0, T, v, o, dl, s0, cg, k, bsg.w.at(p, ds, d0, s0, cg, w1, k), bsg.w.at(p, ds, d0, s0, cg, w1, k0))
          (%Equal.sym(Mc.Img.Trie, seen, Mc.Img.trie.add(s0, k0, 1), es) : bsg.J(ds, dl, _, cg, k); r)
        case bsg.W.add{+n0, +k0, +T, +v, +o, +s0, +cg0, +info, +w0, +hcg0, +hs2, +hget, +hsig, +en, +es, +ec}:
          +s1 = Mc.Img.trie.add(s0, k0, 1)
          +w1 : bsg.W<p, ds, dl, s1, cg0> = (%bsg.succ_inj(p, n0, en) : bsg.W<_, ds, dl, s1, cg0>; w0)
          r : bsg.J(ds, dl, s1, Mc.Img.trie.add(cg0, k0, info), k) =
            bsg.add.at(ds, k0, T, v, o, dl, s0, cg0, info, k,
              bsg.w.at(p, ds, dl, s1, cg0, w1, k), bsg.w.at(p, ds, dl, s1, cg0, w1, k0), hcg0, hs2, hget, hsig)
          r2 : bsg.J(ds, dl, s1, cg, k) = (%Equal.sym(Mc.Img.Trie, cg, Mc.Img.trie.add(cg0, k0, info), ec) : bsg.J(ds, dl, s1, _, k); r)
          (%Equal.sym(Mc.Img.Trie, seen, s1, es) : bsg.J(ds, dl, _, cg, k); r2)

def bsg.at(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +inv: bsg.InvT<ds, dl, seen, cg>, +k: List<&2, Word(8n)>) -> bsg.J(ds, dl, seen, cg, k):
  match inv:
    case bsg.InvT{+n, +w}:
      bsg.w.at(n, ds, dl, seen, cg, w, k)

# a name added to seen: the defs left lose their head
def bsg.inv.seen(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +inv: bsg.InvT<ds, Con{Bk.Def{k0, T, v, o}, rds}, seen, cg>) ->
  bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), cg>:
  match inv:
    case bsg.InvT{+n, +w}:
      bsg.InvT{1n+n, bsg.W.seen{n, k0, T, v, o, seen, w, {==}, {==}}}

# a committed name k0, first def of its name, with its signature
def bsg.inv.add(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +info: U32,
  +inv0: bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), cg>,
  +hcg0: {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
  +hs2: {SIC.SIC.none(Mc.Img.trie.get(k0, seen)) || SIC.SIC.nz(seen, k0) == True{} : Bool},
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes}) ->
  bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), Mc.Img.trie.add(cg, k0, info)>:
  match inv0:
    case bsg.InvT{+n, +w}:
      bsg.InvT{1n+n, bsg.W.add{n, k0, T, v, o, seen, cg, info, w, hcg0, hs2, hget, hsig, {==}, {==}, {==}}}

def bsg.inv.commit(ok: Bool, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +info: U32, +smeta: U32, +fn: Cr.Cir.Func, +ar: Nat, +nf: Nat,
  +inv0: bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), cg>,
  +hcg0: {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
  +hs2: {SIC.SIC.none(Mc.Img.trie.get(k0, seen)) || SIC.SIC.nz(seen, k0) == True{} : Bool},
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +hsig: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes}) ->
  bsg.Inv(ds, rds, Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, Mc.Img.trie.add(seen, k0, 1), cg, meta, funcs, frs, k0, info, smeta, fn, ar, nf)):
  match ok:
    case False{}:
      inv0
    case True{}:
      bsg.inv.add(ds, k0, T, v, o, rds, seen, cg, info, inv0, hcg0, hs2, hget, hsig)

def bsg.inv.built(res: Maybe<&2, Cg.Cg.Out>, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +ar: Nat, +qm: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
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
    Mc.Img.trie.add(seen, k0, 1), cg, meta, funcs, frs)):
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
      +nf = Cg.Cg.frames.def(wrapped, frs, Nat.sub(U32.to_nat(cid), 1n))
      bsg.inv.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()), ds, k0, T, v, o, rds,
        cid, bud, bud1, seen, cg, meta, funcs, frs, info, Cg.Cg.pack_meta(cid, ar, qm), fn, ar, nf, inv0, hcg0, hs2, hget, hsig)

def bsg.inv.sig(sr: Cg.Cg.SigRes, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +inv0: bsg.InvT<ds, rds, Mc.Img.trie.add(seen, k0, 1), cg>,
  +hcg0: {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
  +hs2: {SIC.SIC.none(Mc.Img.trie.get(k0, seen)) || SIC.SIC.nz(seen, k0) == True{} : Bool},
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +esr: {Cg.Cg.sig.go(v, 0n, 0n, 0) == sr : Cg.Cg.SigRes},
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +hsok: {CS.Sig.ok(sr) == True{} : Bool}) ->
  bsg.Inv(ds, rds, Cg.Cg.compile_def.sig(sr, k0, v, at, ids, refs, rc, consts, cid, bud, Mc.Img.trie.add(seen, k0, 1), cg, meta, funcs, frs)):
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
        ds, k0, T, v, o, rds, ar, qm, cid, bud, seen, cg, meta, funcs, frs, inv0, hcg0, hs2, hget, esr, hid, h1, h4, hqm)
    case Cg.Cg.SigRes.bad{}:
      inv0
    case Cg.Cg.SigRes.any{}:
      inv0

def bsg.inv.if(ok: Bool, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +inv: bsg.InvT<ds, Con{Bk.Def{k0, T, v, o}, rds}, seen, cg>,
  hpd: @+hok:{ok == True{} : Bool} -> {SIC.SIC.nz(seen, k0) == False{} : Bool},
  hpi: @+hok:{ok == True{} : Bool} -> {U32.is_lt(cid, 8192) == True{} : Bool}) ->
  bsg.Inv(ds, rds, Cg.Cg.compile_def.if(ok, k0, v, at, ids, refs, rc, consts, cid, bud, Mc.Img.trie.add(seen, k0, 1), cg, meta, funcs, frs)):
  match ok:
    case False{}:
      bsg.inv.seen(ds, k0, T, v, o, rds, seen, cg, inv)
    case True{}:
      +inv0 = bsg.inv.seen(ds, k0, T, v, o, rds, seen, cg, inv)
      +hdup = hpd({==})
      +hid = hpi({==})
      +dl : List<&2, Bk.Def> = Con{Bk.Def{k0, T, v, o}, rds}
      +gc0 = Mc.Img.trie.get(k0, cg)
      +g1 = bsg.j1(ds, dl, seen, gc0, k0, bsg.at(ds, dl, seen, cg, inv, k0))
      +g2 = bsg.j2(ds, dl, seen, gc0, k0, bsg.at(ds, dl, seen, cg, inv, k0))
      g4 = bsg.j4(ds, dl, seen, gc0, k0, bsg.at(ds, dl, seen, cg, inv, k0))
      +hcg0 = K.bool.case(SIC.SIC.none(Mc.Img.trie.get(k0, cg)), {SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool},
        +ht => ht,
        +hf => K.bool.tf2({SIC.SIC.none(Mc.Img.trie.get(k0, cg)) == True{} : Bool}, SIC.SIC.nz(seen, k0),
          (%hf : {Bool.or(_, SIC.SIC.nz(seen, k0)) == True{} : Bool}; g1), hdup))
      +e4 = g4(hdup)
      +hget : {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>} =
        (%IP.st.tr.name.eq.refl(k0) : {El.Book.get(ds, k0) == El.Book.get.if(_, Bk.Def{k0, T, v, o}, El.Book.get(rds, k0)) : Maybe<Bk.Def>}; e4)
      bsg.inv.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), ds, k0, T, v, o, rds, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs,
        inv0, hcg0, g2, hget, {==}, hid, CPf.sig.ok(v))

def bsg.inv.step(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.Cg.LoopAcc,
  +inv: bsg.Inv(ds, Con{Bk.Def{k0, T, v, o}, rds}, acc)) ->
  bsg.Inv(ds, rds, Cg.Cg.compile_def(k0, v, at, sz, ids, refs, rc, consts, acc)):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs, +frs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k0), 0)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k0), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      +takes = Cg.Cg.takes_term(v)
      +ok = Bool.not(is_dup) && Bool.not(is_prim) && ok_size && takes
      bsg.inv.if(ok, ds, k0, T, v, o, rds, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, inv,
        +hok =>
          +hl = K.bool.and_l((Bool.not(is_dup) && Bool.not(is_prim)) && ok_size, takes, hok)
          +hpair = K.bool.and_l(Bool.not(is_dup) && Bool.not(is_prim), ok_size, hl)
          +hnd = K.bool.and_l(Bool.not(is_dup), Bool.not(is_prim), hpair)
          K.bool.not_t(is_dup, hnd),
        +hok =>
          +hl = K.bool.and_l((Bool.not(is_dup) && Bool.not(is_prim)) && ok_size, takes, hok)
          +hos = K.bool.and_r(Bool.not(is_dup) && Bool.not(is_prim), ok_size, hl)
          +hlt = K.bool.and_r(U32.is_le(sz, 640), U32.is_lt(cid, 8000), hos)
          SL.sl.cid_lt8192(cid, hlt))

def bsg.fin.of(+ds: List<&2, Bk.Def>, +dl: List<&2, Bk.Def>, acc: Cg.Cg.LoopAcc, +inv: bsg.Inv(ds, dl, acc)) -> bsg.Fin(ds, acc):
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, _, _, +frs}:
      bsg.FinT{dl, seen, inv}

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
  bsg.InvT{0n, bsg.W.init{{==}, {==}, {==}}}

def bsg.fin.get(+ds: List<&2, Bk.Def>, acc: Cg.Cg.LoopAcc, +fin: bsg.Fin(ds, acc), +k: List<&2, Word(8n)>) ->
  bsg.A(ds, Mc.Img.trie.get(k, SL.sl.acc.cg(acc)), k):
  match acc:
    case Cg.Cg.LoopAcc{_, _, _, +cg, _, _, +frs}:
      match fin:
        case bsg.FinT{+dl, +seen, +inv}:
          bsg.j3(ds, dl, seen, Mc.Img.trie.get(k, cg), k, bsg.at(ds, dl, seen, cg, inv, k))

# THEOREM: a name with a cg entry w names a def whose body's signature is w's
def bsg.cg_def(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> bsg.A(ds, Mc.Img.trie.get(k, SL.sl.cg(ds)), k):
  +acc0 : Cg.Cg.LoopAcc = Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Hp.CgMeta.prims(ds), Nil{}, Nil{}}
  bsg.fin.get(ds, Hp.CgMeta.accum(ds),
    bsg.inv.defs(ds, Hp.CgMeta.es(ds), ds, Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.rc(ds), Hp.CgMeta.consts(ds),
      acc0, bsg.inv.init(ds)), k)

# =============================================================================
# 2. The walk on a sig.go ok body
# =============================================================================

# Types
# -----

# the quantity that the rebuilt list puts in place of q, and the rest
def bsg.hq(+q: Bk.Quan, qs: List<&2, Bk.Quan>) -> Bk.Quan:
  match qs:
    case Nil{}:
      q
    case Con{+q2, _}:
      q2

def bsg.tq(qs: List<&2, Bk.Quan>) -> List<&2, Bk.Quan>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{_, +r}:
      r

# xs with its quantities replaced by qs
def bsg.re(xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>) -> List<&2, A.Ag>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{A.Ag{+q, +k, +t}, +r}:
      Con{A.Ag{bsg.hq(q, qs), k, t}, bsg.re(r, bsg.tq(qs))}

# each replaced quantity lives as the old one
def bsg.DA(xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{A.Ag{+q, _, _}, +r}:
      El.Quan.lives_as(q, bsg.hq(q, qs)) && bsg.DA(r, bsg.tq(qs))

def bsg.agq(a: A.Ag) -> Bk.Quan:
  match a:
    case A.Ag{+q, _, _}:
      q

# two walks that end the same: none, or a leaf with the same copy and no
# argument left
def bsg.WEq(w1: A.AW, w2: A.AW) -> Type:
  match w1 w2:
    case A.AW.none{} A.AW.none{}:
      Unit
    case A.AW.leaf{+u1, +e1, +x1} A.AW.leaf{+u2, +e2, +x2}:
      {A.AM.copy(u1, e1) == A.AM.copy(u2, e2) : Bk.Term} & {x1 == Nil{} : List<&2, A.Ag>} & {x2 == Nil{} : List<&2, A.Ag>}
    case _ _:
      {False{} == True{} : Bool}

def bsg.WG(+ds: List<&2, Bk.Def>, +t: Bk.Term, +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>) -> Type:
  bsg.WEq(A.AM.walk(ds, t, e, xs), A.AM.walk(ds, t, bsg.re(e, qe), bsg.re(xs, qs)))

def bsg.Out(+w1: A.AW, +w2: A.AW, +p: A.AS, +fs: List<&2, A.AF>) -> Type:
  {Mv.Disp.waits(w2) == False{} : Bool} & {A.AM.call(w2, p, fs) == A.AM.call(w1, p, fs) : A.AO}

# Functions
# ---------

# --- quantities ---

def bsg.la_p1(p: Bk.Quan) -> {El.Quan.lives_as(p, Bk.Quan.Q2{}) == El.Quan.lives_as(p, Bk.Quan.Q1{}) : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def bsg.la_p2(p: Bk.Quan) -> {El.Quan.lives_as(p, Bk.Quan.Q1{}) == El.Quan.lives_as(p, Bk.Quan.Q2{}) : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def bsg.la_eq(+p: Bk.Quan, q: Bk.Quan, q2: Bk.Quan, +h: {El.Quan.lives_as(q, q2) == True{} : Bool}) ->
  {El.Quan.lives_as(p, q2) == El.Quan.lives_as(p, q) : Bool}:
  match q q2:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.ff({El.Quan.lives_as(p, Bk.Quan.Q1{}) == El.Quan.lives_as(p, Bk.Quan.Q0{}) : Bool}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.ff({El.Quan.lives_as(p, Bk.Quan.Q2{}) == El.Quan.lives_as(p, Bk.Quan.Q0{}) : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.lives_as(p, Bk.Quan.Q0{}) == El.Quan.lives_as(p, Bk.Quan.Q1{}) : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      bsg.la_p1(p)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.lives_as(p, Bk.Quan.Q0{}) == El.Quan.lives_as(p, Bk.Quan.Q2{}) : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      bsg.la_p2(p)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def bsg.live_eq(q: Bk.Quan, q2: Bk.Quan, +h: {El.Quan.lives_as(q, q2) == True{} : Bool}) ->
  {El.Quan.live(q2) == El.Quan.live(q) : Bool}:
  match q q2:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q1{}) == El.Quan.live(Bk.Quan.Q0{}) : Bool}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q2{}) == El.Quan.live(Bk.Quan.Q0{}) : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q0{}) == El.Quan.live(Bk.Quan.Q1{}) : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q0{}) == El.Quan.live(Bk.Quan.Q2{}) : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def bsg.binds_eq(+p: Bk.Quan, +q: Bk.Quan, +q2: Bk.Quan, +x: Bk.Term, +h: {El.Quan.lives_as(q, q2) == True{} : Bool}) ->
  {El.Quan.binds(p, q2, x) == El.Quan.binds(p, q, x) : Bool}:
  Equal.cong(Bool, Bool, z => Bool.and(z, El.Quan.fits(p, x)), El.Quan.lives_as(p, q2), El.Quan.lives_as(p, q), bsg.la_eq(p, q, q2, h))

def bsg.fld_la(r: Bk.Quan, +q: Bk.Quan, +q2: Bk.Quan, +h: {El.Quan.lives_as(q, q2) == True{} : Bool}) ->
  {El.Quan.lives_as(El.Quan.fld(r, q), El.Quan.fld(r, q2)) == True{} : Bool}:
  match r:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      {==}

def bsg.la_refl(q: Bk.Quan) -> {El.Quan.lives_as(q, q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def bsg.la_dq(q: Bk.Quan) -> {El.Quan.lives_as(q, Mv.Disp.q(q)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# --- naturals ---

def bsg.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def bsg.sinj(+a: Nat, +b: Nat, +e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => bsg.pred(n), 1n+a, 1n+b, e)

def bsg.z_s(+x: Nat, -G: Type, +e: {0n == 1n+x : Nat}) -> G:
  K.bool.ff(G, (%e : {Nat.is_eq(0n, _) == True{} : Bool}; {==}))

def bsg.s_z(+x: Nat, -G: Type, +e: {1n+x == 0n : Nat}) -> G:
  bsg.z_s(x, G, Equal.sym(Nat, 1n+x, 0n, e))

def bsg.le_self(np: Nat, -G: Type, +h: {Nat.is_le(1n+np, np) == True{} : Bool}) -> G:
  match np:
    case 0n:
      K.bool.ff(G, h)
    case 1n+p:
      bsg.le_self(p, G, h)

def bsg.add_ne(+m: Nat, np: Nat, -G: Type, +e: {1n+Nat.add(m, np) == np : Nat}) -> G:
  match np:
    case 0n:
      bsg.s_z(Nat.add(m, 0n), G, e)
    case 1n+pp:
      +p = pp
      +e1 : {1n+(1n+Nat.add(m, p)) == 1n+p : Nat} = (%TG.tg5.add_succ(m, p) : {1n+_ == 1n+p : Nat}; e)
      bsg.add_ne(m, p, G, bsg.sinj(1n+Nat.add(m, p), p, e1))

def bsg.add0(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, bsg.add0(p))

# --- lists ---

def bsg.terms_re(e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>) -> {A.Ag.terms(bsg.re(e, qe)) == A.Ag.terms(e) : List<&2, Bk.Term>}:
  match e:
    case Nil{}:
      {==}
    case Con{A.Ag{+q, +k, +t}, +r}:
      Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, z => Con{t, z}, A.Ag.terms(bsg.re(r, bsg.tq(qe))), A.Ag.terms(r),
        bsg.terms_re(r, bsg.tq(qe)))

def bsg.local_re(e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +q: Bk.Quan, v: Nat) ->
  {A.AM.local(bsg.re(e, qe), q, v) == A.AM.local(e, q, v) : A.Ag}:
  match e v:
    case Nil{} _:
      {==}
    case Con{A.Ag{_, +k, +t}, _} 0n:
      {==}
    case Con{A.Ag{_, _, _}, +r} 1n+j:
      bsg.local_re(r, bsg.tq(qe), q, j)

def bsg.re_cons(a: A.Ag, +xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>) ->
  {bsg.re(Con{a, xs}, Con{bsg.agq(a), qs}) == Con{a, bsg.re(xs, qs)} : List<&2, A.Ag>}:
  match a:
    case A.Ag{+q, +k, +t}:
      {==}

def bsg.da_cons(a: A.Ag, +xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>, +h: {bsg.DA(xs, qs) == True{} : Bool}) ->
  {bsg.DA(Con{a, xs}, Con{bsg.agq(a), qs}) == True{} : Bool}:
  match a:
    case A.Ag{+q, +k, +t}:
      K.bool.and_i(El.Quan.lives_as(q, q), bsg.DA(xs, qs), bsg.la_refl(q), h)

# --- walk steps ---

def bsg.wif1(b: Bool, +X: A.AW, +Y: A.AW, h: bsg.WEq(X, Y)) -> bsg.WEq(A.AM.walk.if(b, X), A.AM.walk.if(b, Y)):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def bsg.wif(+b1: Bool, +b2: Bool, +X: A.AW, +Y: A.AW, +eb: {b2 == b1 : Bool}, h: bsg.WEq(X, Y)) ->
  bsg.WEq(A.AM.walk.if(b1, X), A.AM.walk.if(b2, Y)):
  (%Equal.sym(Bool, b2, b1, eb) : bsg.WEq(A.AM.walk.if(b1, X), A.AM.walk.if(_, Y)); bsg.wif1(b1, X, Y, h))

def bsg.wpick(c: Bool, +X1: A.AW, +Y1: A.AW, +X2: A.AW, +Y2: A.AW, h1: bsg.WEq(X1, Y1), h2: bsg.WEq(X2, Y2)) ->
  bsg.WEq(A.AM.walk.pick(c, X1, X2), A.AM.walk.pick(c, Y1, Y2)):
  match c:
    case True{}:
      h1
    case False{}:
      h2

def bsg.wapp(+c: Bool, +R1: A.AW, +R2: A.AW, +u: Bk.Term, +e: List<&2, A.Ag>, +e2: List<&2, A.Ag>,
  +ys: List<&2, A.Ag>, +ys2: List<&2, A.Ag>, +ec: {c == True{} : Bool}, h: bsg.WEq(R1, R2)) ->
  bsg.WEq(A.AM.walk.app(c, R1, u, e, ys), A.AM.walk.app(c, R2, u, e2, ys2)):
  (%Equal.sym(Bool, c, True{}, ec) : bsg.WEq(A.AM.walk.app(_, R1, u, e, ys), A.AM.walk.app(_, R2, u, e2, ys2)); h)

def bsg.wapp_f(+c: Bool, +R1: A.AW, +R2: A.AW, +u: Bk.Term, +e: List<&2, A.Ag>, +e2: List<&2, A.Ag>,
  +ys: List<&2, A.Ag>, +ys2: List<&2, A.Ag>, +ec: {c == False{} : Bool}, h: bsg.WEq(A.AW.leaf{u, e, ys}, A.AW.leaf{u, e2, ys2})) ->
  bsg.WEq(A.AM.walk.app(c, R1, u, e, ys), A.AM.walk.app(c, R2, u, e2, ys2)):
  (%Equal.sym(Bool, c, False{}, ec) : bsg.WEq(A.AM.walk.app(_, R1, u, e, ys), A.AM.walk.app(_, R2, u, e2, ys2)); h)

def bsg.at_eq(t: Bk.Term) -> {Cg.Cg.app_takes(t) == El.Term.takes(El.Term.head(t)) : Bool}:
  match t:
    case Bk.Term.App{_, +f, _}:
      bsg.at_eq(f)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# --- the leaf: no argument left ---

def bsg.wk.nil(+u: Bk.Term, +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, A.Ag, xs) == 0n : Nat}) ->
  bsg.WEq(A.AW.leaf{u, e, xs}, A.AW.leaf{u, bsg.re(e, qe), bsg.re(xs, qs)}):
  match xs:
    case Nil{}:
      +hc : {A.AM.copy(u, e) == A.AM.copy(u, bsg.re(e, qe)) : Bk.Term} =
        Equal.cong(List<&2, Bk.Term>, Bk.Term, z => C.Canon.term(El.Term.subst(u, z, 0n), 0n),
          A.Ag.terms(e), A.Ag.terms(bsg.re(e, qe)),
          Equal.sym(List<&2, Bk.Term>, A.Ag.terms(bsg.re(e, qe)), A.Ag.terms(e), bsg.terms_re(e, qe)))
      (hc, ({==}, {==}))
    case Con{+a, +r}:
      bsg.s_z(List.length(&2, A.Ag, r), bsg.WEq(A.AW.leaf{u, e, Con{a, r}}, A.AW.leaf{u, bsg.re(e, qe), bsg.re(Con{a, r}, qs)}), hl)

def bsg.wk.leaf2(+u: Bk.Term, +np: Nat, +ar: Nat, m: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hnp: {np == ar : Nat}, +hl: {List.length(&2, A.Ag, xs) == m : Nat}, +hm: {Nat.add(m, np) == ar : Nat}) ->
  bsg.WEq(A.AW.leaf{u, e, xs}, A.AW.leaf{u, bsg.re(e, qe), bsg.re(xs, qs)}):
  match m:
    case 0n:
      bsg.wk.nil(u, e, qe, xs, qs, hl)
    case 1n+mp:
      bsg.add_ne(mp, np, bsg.WEq(A.AW.leaf{u, e, xs}, A.AW.leaf{u, bsg.re(e, qe), bsg.re(xs, qs)}),
        Equal.trans(Nat, 1n+Nat.add(mp, np), ar, np, hm, Equal.sym(Nat, np, ar, hnp)))

def bsg.wk.leaf(+u: Bk.Term, n: Nat, +np: Nat, +qp: U32, +ar: Nat, +qm: U32, +m: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hg: {TG.tg5.good(Cg.Cg.sig.leaf(n, np, qp), ar, qm) == True{} : Bool},
  +hl: {List.length(&2, A.Ag, xs) == Nat.add(n, m) : Nat}, +hm: {Nat.add(m, np) == ar : Nat}) ->
  bsg.WEq(A.AW.leaf{u, e, xs}, A.AW.leaf{u, bsg.re(e, qe), bsg.re(xs, qs)}):
  match n:
    case 0n:
      TG.tg5.pk(Nat.is_eq(0n, 0n) && Nat.is_ge(np, 1n) && Nat.is_ge(4n, np), Cg.Cg.SigRes.ok{np, qp}, Cg.Cg.SigRes.bad{},
        r => TG.tg5.good(r, ar, qm), bsg.WEq(A.AW.leaf{u, e, xs}, A.AW.leaf{u, bsg.re(e, qe), bsg.re(xs, qs)}), hg,
        +ec => +hx =>
          +hnp = TG.tg5.nat_eq_ok(np, ar, K.bool.and_l(Nat.is_eq(np, ar), U32.is_eq(qp, qm), hx))
          bsg.wk.leaf2(u, np, ar, m, e, qe, xs, qs, hnp, hl, hm),
        +ec => +hy => K.bool.ff(bsg.WEq(A.AW.leaf{u, e, xs}, A.AW.leaf{u, bsg.re(e, qe), bsg.re(xs, qs)}), hy))
    case 1n+_:
      K.bool.ff(bsg.WEq(A.AW.leaf{u, e, xs}, A.AW.leaf{u, bsg.re(e, qe), bsg.re(xs, qs)}), hg)

# --- Prj and Mat on their argument ---

def bsg.prjx(+q: Bk.Quan, +k: Bool, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, A.Ag>) -> List<&2, A.Ag>:
  Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}}

def bsg.prjq(+q2: Bk.Quan, +r: Bk.Quan, +qs: List<&2, Bk.Quan>) -> List<&2, Bk.Quan>:
  Con{El.Quan.fld(r, q2), Con{q2, bsg.tq(qs)}}

def bsg.wk.prj(+ds: List<&2, Bk.Def>, +h: Bk.Term, +q: Bk.Quan, +k: Bool, x: Bk.Term, +rest: List<&2, A.Ag>,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +qs: List<&2, Bk.Quan>,
  +hq: {El.Quan.lives_as(q, bsg.hq(q, qs)) == True{} : Bool},
  ih: @+r:Bk.Quan -> @+a:Bk.Term -> @+b:Bk.Term ->
    bsg.WEq(A.AM.walk(ds, h, e, bsg.prjx(q, k, r, a, b, rest)),
      A.AM.walk(ds, h, bsg.re(e, qe), bsg.re(bsg.prjx(q, k, r, a, b, rest), bsg.prjq(bsg.hq(q, qs), r, qs))))) ->
  bsg.WG(ds, Bk.Term.Prj{h}, e, qe, Con{A.Ag{q, k, x}, rest}, qs):
  match x:
    case Bk.Term.Tup{+r, +a, +b}:
      +q2 = bsg.hq(q, qs)
      bsg.wif(El.Quan.live(q), El.Quan.live(q2),
        A.AM.walk(ds, h, e, bsg.prjx(q, k, r, a, b, rest)),
        A.AM.walk(ds, h, bsg.re(e, qe), bsg.re(bsg.prjx(q, k, r, a, b, rest), bsg.prjq(q2, r, qs))),
        bsg.live_eq(q, q2, hq), ih(r, a, b))
    case Bk.Term.Var{_}:
      Unit{}
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{_, _}:
      Unit{}
    case Bk.Term.Let{_, _, _}:
      Unit{}
    case Bk.Term.Typ{_}:
      Unit{}
    case Bk.Term.Min{_, _}:
      Unit{}
    case Bk.Term.All{_, _, _}:
      Unit{}
    case Bk.Term.Lam{_, _}:
      Unit{}
    case Bk.Term.App{_, _, _}:
      Unit{}
    case Bk.Term.Sig{_, _, _}:
      Unit{}
    case Bk.Term.Prj{_}:
      Unit{}
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Lab{_}:
      Unit{}
    case Bk.Term.Mat{_, _, _}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{_, _, _}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{_, _, _}:
      Unit{}

def bsg.wk.mat(+ds: List<&2, Bk.Def>, +kk: List<&2, Word(8n)>, +h0: Bk.Term, +m0: Bk.Term, +q: Bk.Quan, +kn: Bool, x: Bk.Term,
  +rest: List<&2, A.Ag>, +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +qs: List<&2, Bk.Quan>,
  +hq: {El.Quan.lives_as(q, bsg.hq(q, qs)) == True{} : Bool},
  ih1: bsg.WEq(A.AM.walk(ds, h0, e, rest), A.AM.walk(ds, h0, bsg.re(e, qe), bsg.re(rest, bsg.tq(qs)))),
  ih2: @+j:List<&2, Word(8n)> -> bsg.WG(ds, m0, e, qe, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}, qs)) ->
  bsg.WG(ds, Bk.Term.Mat{kk, h0, m0}, e, qe, Con{A.Ag{q, kn, x}, rest}, qs):
  match x:
    case Bk.Term.Lab{+j}:
      +q2 = bsg.hq(q, qs)
      +e2 = bsg.re(e, qe)
      +r2 = bsg.re(rest, bsg.tq(qs))
      +X1 = A.AM.walk(ds, h0, e, rest)
      +Y1 = A.AM.walk(ds, h0, e2, r2)
      +X2 = A.AM.walk(ds, m0, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})
      +Y2 = A.AM.walk(ds, m0, e2, Con{A.Ag{q2, kn, Bk.Term.Lab{j}}, r2})
      bsg.wif(El.Quan.live(q), El.Quan.live(q2),
        A.AM.walk.pick(Sd.Name.is_eq(j, kk), X1, X2), A.AM.walk.pick(Sd.Name.is_eq(j, kk), Y1, Y2),
        bsg.live_eq(q, q2, hq), bsg.wpick(Sd.Name.is_eq(j, kk), X1, Y1, X2, Y2, ih1, ih2(j)))
    case Bk.Term.Var{_}:
      Unit{}
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{_, _}:
      Unit{}
    case Bk.Term.Let{_, _, _}:
      Unit{}
    case Bk.Term.Typ{_}:
      Unit{}
    case Bk.Term.Min{_, _}:
      Unit{}
    case Bk.Term.All{_, _, _}:
      Unit{}
    case Bk.Term.Lam{_, _}:
      Unit{}
    case Bk.Term.App{_, _, _}:
      Unit{}
    case Bk.Term.Sig{_, _, _}:
      Unit{}
    case Bk.Term.Tup{_, _, _}:
      Unit{}
    case Bk.Term.Prj{_}:
      Unit{}
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Mat{_, _, _}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{_, _, _}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{_, _, _}:
      Unit{}

# a good join: both sides good
def bsg.any_good(r: Cg.Cg.SigRes, +a: Nat, +q: U32, +h: {TG.tg5.isany(r) == True{} : Bool}) -> {TG.tg5.good(r, a, q) == True{} : Bool}:
  match r:
    case Cg.Cg.SigRes.any{}:
      {==}
    case Cg.Cg.SigRes.ok{_, _}:
      K.bool.ff({TG.tg5.good(r, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{}:
      K.bool.ff({TG.tg5.good(r, a, q) == True{} : Bool}, h)

def bsg.jg_l(+x: Cg.Cg.SigRes, +y: Cg.Cg.SigRes, +a: Nat, +q: U32, +h: {TG.tg5.good(Cg.Cg.sig.join(x, y), a, q) == True{} : Bool}) ->
  {TG.tg5.good(x, a, q) == True{} : Bool}:
  TG.tg5.good_split(Cg.Cg.sig.join(x, y), a, q, {TG.tg5.good(x, a, q) == True{} : Bool}, h,
    +h1 => bsg.any_good(x, a, q, TG.tg5.jany_l(x, y, h1)),
    +h1 => TG.tg5.jgood_l(x, y, a, q, h1))

def bsg.jg_r(+x: Cg.Cg.SigRes, +y: Cg.Cg.SigRes, +a: Nat, +q: U32, +h: {TG.tg5.good(Cg.Cg.sig.join(x, y), a, q) == True{} : Bool}) ->
  {TG.tg5.good(y, a, q) == True{} : Bool}:
  TG.tg5.good_split(Cg.Cg.sig.join(x, y), a, q, {TG.tg5.good(y, a, q) == True{} : Bool}, h,
    +h1 => bsg.any_good(y, a, q, TG.tg5.jany_r(x, y, h1)),
    +h1 => TG.tg5.jgood_r(x, y, a, q, h1))

# a nany result that is good is ok, with a param left
def bsg.nany_ok(+r: Cg.Cg.SigRes, +ar: Nat, +qm: U32, -G: Type, +h: {TG.tg5.good(Cg.Cg.sig.nany(r), ar, qm) == True{} : Bool},
  k: @+hr:{TG.tg5.isok(r, ar, qm) == True{} : Bool} -> G) -> G:
  TG.tg5.good_split(Cg.Cg.sig.nany(r), ar, qm, G, h,
    +h1 => TG.tg5.nany_any(r, G, h1),
    +h1 => k(TG.tg5.nany_ok(r, ar, qm, h1)))

# --- Lam ---

def bsg.wk.lamc(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +b: Bk.Term, +q: Bk.Quan, +k: Bool, +x: Bk.Term, +rest: List<&2, A.Ag>,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +qs: List<&2, Bk.Quan>, +hx: {El.Quan.lives_as(q, bsg.hq(q, qs)) && bsg.DA(rest, bsg.tq(qs)) == True{} : Bool},
  ih: bsg.WEq(A.AM.walk(ds, b, Con{A.Ag{q, k, x}, e}, rest),
    A.AM.walk(ds, b, Con{A.Ag{bsg.hq(q, qs), k, x}, bsg.re(e, qe)}, bsg.re(rest, bsg.tq(qs))))) ->
  bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, Con{A.Ag{q, k, x}, rest}, qs):
  +q2 = bsg.hq(q, qs)
  bsg.wif(El.Quan.binds(p, q, x), El.Quan.binds(p, q2, x),
    A.AM.walk(ds, b, Con{A.Ag{q, k, x}, e}, rest),
    A.AM.walk(ds, b, Con{A.Ag{q2, k, x}, bsg.re(e, qe)}, bsg.re(rest, bsg.tq(qs))),
    bsg.binds_eq(p, q, q2, x, K.bool.and_l(El.Quan.lives_as(q, q2), bsg.DA(rest, bsg.tq(qs)), hx)), ih)

def bsg.wk.lam0c(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +b: Bk.Term, +np: Nat, +ar: Nat, +mp: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
    +hl: {List.length(&2, A.Ag, xs) == 1n+mp : Nat}, +hm: {Nat.add(1n+mp, np) == ar : Nat},
  +hx: {bsg.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+k:Bool -> @+x:Bk.Term -> @+rest:List<&2, A.Ag> -> @+mp:Nat ->
    @+hl1:{List.length(&2, A.Ag, rest) == mp : Nat} -> @+hm1:{Nat.add(mp, 1n+np) == ar : Nat} ->
    @+hx1:{bsg.DA(rest, bsg.tq(qs)) == True{} : Bool} ->
    bsg.WEq(A.AM.walk(ds, b, Con{A.Ag{q, k, x}, e}, rest),
      A.AM.walk(ds, b, Con{A.Ag{bsg.hq(q, qs), k, x}, bsg.re(e, qe)}, bsg.re(rest, bsg.tq(qs))))) ->
  bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, xs, qs):
  match xs:
    case Nil{}:
      bsg.z_s(mp, bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, Nil{}, qs), hl)
    case Con{A.Ag{+q, +k, +x}, +rest}:
      +hl1 = bsg.sinj(List.length(&2, A.Ag, rest), mp, hl)
      +hm1 : {Nat.add(mp, 1n+np) == ar : Nat} = Equal.trans(Nat, Nat.add(mp, 1n+np), 1n+Nat.add(mp, np), ar, TG.tg5.add_succ(mp, np), hm)
      +hx1 = K.bool.and_r(El.Quan.lives_as(q, bsg.hq(q, qs)), bsg.DA(rest, bsg.tq(qs)), hx)
      bsg.wk.lamc(ds, p, b, q, k, x, rest, e, qe, qs, hx, ih(q, k, x, rest, mp, hl1, hm1, hx1))

def bsg.wk.lam0(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +b: Bk.Term, +np: Nat, +ar: Nat, m: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hle: {Nat.is_le(1n+np, ar) == True{} : Bool},
  +hl: {List.length(&2, A.Ag, xs) == m : Nat}, +hm: {Nat.add(m, np) == ar : Nat},
  +hx: {bsg.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+k:Bool -> @+x:Bk.Term -> @+rest:List<&2, A.Ag> -> @+mp:Nat ->
    @+hl1:{List.length(&2, A.Ag, rest) == mp : Nat} -> @+hm1:{Nat.add(mp, 1n+np) == ar : Nat} ->
    @+hx1:{bsg.DA(rest, bsg.tq(qs)) == True{} : Bool} ->
    bsg.WEq(A.AM.walk(ds, b, Con{A.Ag{q, k, x}, e}, rest),
      A.AM.walk(ds, b, Con{A.Ag{bsg.hq(q, qs), k, x}, bsg.re(e, qe)}, bsg.re(rest, bsg.tq(qs))))) ->
  bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, xs, qs):
  match m:
    case 0n:
      bsg.le_self(np, bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, xs, qs),
        (%Equal.sym(Nat, np, ar, hm) : {Nat.is_le(1n+np, _) == True{} : Bool}; hle))
    case 1n+mq:
      bsg.wk.lam0c(ds, p, b, np, ar, mq, e, qe, xs, qs, hl, hm, hx, ih)

def bsg.wk.lams(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +b: Bk.Term, +sm: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, A.Ag, xs) == 1n+sm : Nat},
  +hx: {bsg.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+k:Bool -> @+x:Bk.Term -> @+rest:List<&2, A.Ag> ->
    @+hl1:{List.length(&2, A.Ag, rest) == sm : Nat} ->
    @+hx1:{bsg.DA(rest, bsg.tq(qs)) == True{} : Bool} ->
    bsg.WEq(A.AM.walk(ds, b, Con{A.Ag{q, k, x}, e}, rest),
      A.AM.walk(ds, b, Con{A.Ag{bsg.hq(q, qs), k, x}, bsg.re(e, qe)}, bsg.re(rest, bsg.tq(qs))))) ->
  bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, xs, qs):
  match xs:
    case Nil{}:
      bsg.z_s(sm, bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, Nil{}, qs), hl)
    case Con{A.Ag{+q, +k, +x}, +rest}:
      +hl1 = bsg.sinj(List.length(&2, A.Ag, rest), sm, hl)
      +hx1 = K.bool.and_r(El.Quan.lives_as(q, bsg.hq(q, qs)), bsg.DA(rest, bsg.tq(qs)), hx)
      bsg.wk.lamc(ds, p, b, q, k, x, rest, e, qe, qs, hx, ih(q, k, x, rest, hl1, hx1))

# --- Prj ---

def bsg.wk.prj0c(+ds: List<&2, Bk.Def>, +h: Bk.Term, +np: Nat, +ar: Nat, +mp: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
    +hl: {List.length(&2, A.Ag, xs) == 1n+mp : Nat}, +hm: {Nat.add(1n+mp, np) == ar : Nat},
  +hx: {bsg.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+k:Bool -> @+rest:List<&2, A.Ag> -> @+mp:Nat ->
    @+hl1:{List.length(&2, A.Ag, rest) == mp : Nat} -> @+hm1:{Nat.add(mp, 1n+np) == ar : Nat} ->
    @+hx1:{El.Quan.lives_as(q, bsg.hq(q, qs)) && bsg.DA(rest, bsg.tq(qs)) == True{} : Bool} ->
    @+r:Bk.Quan -> @+a:Bk.Term -> @+bb:Bk.Term ->
    bsg.WEq(A.AM.walk(ds, h, e, bsg.prjx(q, k, r, a, bb, rest)),
      A.AM.walk(ds, h, bsg.re(e, qe), bsg.re(bsg.prjx(q, k, r, a, bb, rest), bsg.prjq(bsg.hq(q, qs), r, qs))))) ->
  bsg.WG(ds, Bk.Term.Prj{h}, e, qe, xs, qs):
  match xs:
    case Nil{}:
      bsg.z_s(mp, bsg.WG(ds, Bk.Term.Prj{h}, e, qe, Nil{}, qs), hl)
    case Con{A.Ag{+q, +k, +x}, +rest}:
      +hl1 = bsg.sinj(List.length(&2, A.Ag, rest), mp, hl)
      +hm1 : {Nat.add(mp, 1n+np) == ar : Nat} = Equal.trans(Nat, Nat.add(mp, 1n+np), 1n+Nat.add(mp, np), ar, TG.tg5.add_succ(mp, np), hm)
      bsg.wk.prj(ds, h, q, k, x, rest, e, qe, qs,
        K.bool.and_l(El.Quan.lives_as(q, bsg.hq(q, qs)), bsg.DA(rest, bsg.tq(qs)), hx),
        ih(q, k, rest, mp, hl1, hm1, hx))

def bsg.wk.prj0(+ds: List<&2, Bk.Def>, +h: Bk.Term, +np: Nat, +ar: Nat, m: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hle: {Nat.is_le(1n+np, ar) == True{} : Bool},
  +hl: {List.length(&2, A.Ag, xs) == m : Nat}, +hm: {Nat.add(m, np) == ar : Nat},
  +hx: {bsg.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+k:Bool -> @+rest:List<&2, A.Ag> -> @+mp:Nat ->
    @+hl1:{List.length(&2, A.Ag, rest) == mp : Nat} -> @+hm1:{Nat.add(mp, 1n+np) == ar : Nat} ->
    @+hx1:{El.Quan.lives_as(q, bsg.hq(q, qs)) && bsg.DA(rest, bsg.tq(qs)) == True{} : Bool} ->
    @+r:Bk.Quan -> @+a:Bk.Term -> @+bb:Bk.Term ->
    bsg.WEq(A.AM.walk(ds, h, e, bsg.prjx(q, k, r, a, bb, rest)),
      A.AM.walk(ds, h, bsg.re(e, qe), bsg.re(bsg.prjx(q, k, r, a, bb, rest), bsg.prjq(bsg.hq(q, qs), r, qs))))) ->
  bsg.WG(ds, Bk.Term.Prj{h}, e, qe, xs, qs):
  match m:
    case 0n:
      bsg.le_self(np, bsg.WG(ds, Bk.Term.Prj{h}, e, qe, xs, qs),
        (%Equal.sym(Nat, np, ar, hm) : {Nat.is_le(1n+np, _) == True{} : Bool}; hle))
    case 1n+mq:
      bsg.wk.prj0c(ds, h, np, ar, mq, e, qe, xs, qs, hl, hm, hx, ih)

def bsg.wk.prjs(+ds: List<&2, Bk.Def>, +h: Bk.Term, +sm: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, A.Ag, xs) == 1n+sm : Nat},
  +hx: {bsg.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+k:Bool -> @+rest:List<&2, A.Ag> ->
    @+hl1:{List.length(&2, A.Ag, rest) == sm : Nat} -> @+hx1:{El.Quan.lives_as(q, bsg.hq(q, qs)) && bsg.DA(rest, bsg.tq(qs)) == True{} : Bool} ->
    @+r:Bk.Quan -> @+a:Bk.Term -> @+bb:Bk.Term ->
    bsg.WEq(A.AM.walk(ds, h, e, bsg.prjx(q, k, r, a, bb, rest)),
      A.AM.walk(ds, h, bsg.re(e, qe), bsg.re(bsg.prjx(q, k, r, a, bb, rest), bsg.prjq(bsg.hq(q, qs), r, qs))))) ->
  bsg.WG(ds, Bk.Term.Prj{h}, e, qe, xs, qs):
  match xs:
    case Nil{}:
      bsg.z_s(sm, bsg.WG(ds, Bk.Term.Prj{h}, e, qe, Nil{}, qs), hl)
    case Con{A.Ag{+q, +k, +x}, +rest}:
      +hl1 = bsg.sinj(List.length(&2, A.Ag, rest), sm, hl)
      bsg.wk.prj(ds, h, q, k, x, rest, e, qe, qs,
        K.bool.and_l(El.Quan.lives_as(q, bsg.hq(q, qs)), bsg.DA(rest, bsg.tq(qs)), hx),
        ih(q, k, rest, hl1, hx))

# --- Mat and Efq ---

def bsg.wk.mats(+ds: List<&2, Bk.Def>, +kk: List<&2, Word(8n)>, +h0: Bk.Term, +m0: Bk.Term, +sm: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, A.Ag, xs) == 1n+sm : Nat},
  +hx: {bsg.DA(xs, qs) == True{} : Bool},
  ih1: @+rest:List<&2, A.Ag> -> @+hl1:{List.length(&2, A.Ag, rest) == sm : Nat} -> @+hx1:{bsg.DA(rest, bsg.tq(qs)) == True{} : Bool} ->
    bsg.WG(ds, h0, e, qe, rest, bsg.tq(qs)),
  ih2: @+q:Bk.Quan -> @+kn:Bool -> @+rest:List<&2, A.Ag> -> @+hl0:{1n+List.length(&2, A.Ag, rest) == 1n+sm : Nat} -> @+hx0:{El.Quan.lives_as(q, bsg.hq(q, qs)) && bsg.DA(rest, bsg.tq(qs)) == True{} : Bool} ->
    @+j:List<&2, Word(8n)> -> bsg.WG(ds, m0, e, qe, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}, qs)) ->
  bsg.WG(ds, Bk.Term.Mat{kk, h0, m0}, e, qe, xs, qs):
  match xs:
    case Nil{}:
      bsg.z_s(sm, bsg.WG(ds, Bk.Term.Mat{kk, h0, m0}, e, qe, Nil{}, qs), hl)
    case Con{A.Ag{+q, +kn, +x}, +rest}:
      +hl1 = bsg.sinj(List.length(&2, A.Ag, rest), sm, hl)
      +hx1 = K.bool.and_r(El.Quan.lives_as(q, bsg.hq(q, qs)), bsg.DA(rest, bsg.tq(qs)), hx)
      bsg.wk.mat(ds, kk, h0, m0, q, kn, x, rest, e, qe, qs,
        K.bool.and_l(El.Quan.lives_as(q, bsg.hq(q, qs)), bsg.DA(rest, bsg.tq(qs)), hx),
        ih1(rest, hl1, hx1), ih2(q, kn, rest, hl, hx))

def bsg.wk.efqs(+ds: List<&2, Bk.Def>, +sm: Nat, +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, A.Ag, xs) == 1n+sm : Nat}) ->
  bsg.WG(ds, Bk.Term.Efq{}, e, qe, xs, qs):
  match xs:
    case Nil{}:
      bsg.z_s(sm, bsg.WG(ds, Bk.Term.Efq{}, e, qe, Nil{}, qs), hl)
    case Con{A.Ag{+q, +k, +x}, +rest}:
      Unit{}

# --- App of a Var ---

def bsg.wk.appv(+ds: List<&2, Bk.Def>, +aq: Bk.Quan, +f: Bk.Term, +vi: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +ec: {Cg.Cg.app_takes(f) == True{} : Bool},
  ih: bsg.WEq(A.AM.walk(ds, f, e, Con{A.AM.local(e, aq, vi), xs}),
    A.AM.walk(ds, f, bsg.re(e, qe), bsg.re(Con{A.AM.local(e, aq, vi), xs}, Con{bsg.agq(A.AM.local(e, aq, vi)), qs}))) ) ->
  bsg.WG(ds, Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, qe, xs, qs):
  +Lc = A.AM.local(e, aq, vi)
  +L2 = A.AM.local(bsg.re(e, qe), aq, vi)
  +e2 = bsg.re(e, qe)
  +x2 = bsg.re(xs, qs)
  ih1 : bsg.WEq(A.AM.walk(ds, f, e, Con{Lc, xs}), A.AM.walk(ds, f, e2, Con{Lc, x2})) =
    (%bsg.re_cons(Lc, xs, qs) : bsg.WEq(A.AM.walk(ds, f, e, Con{Lc, xs}), A.AM.walk(ds, f, e2, _)); ih)
  ih2 : bsg.WEq(A.AM.walk(ds, f, e, Con{Lc, xs}), A.AM.walk(ds, f, e2, Con{L2, x2})) =
    (%Equal.sym(A.Ag, L2, Lc, bsg.local_re(e, qe, aq, vi)) : bsg.WEq(A.AM.walk(ds, f, e, Con{Lc, xs}), A.AM.walk(ds, f, e2, Con{_, x2})); ih1)
  +et : {El.Term.takes(El.Term.head(f)) == True{} : Bool} =
    Equal.trans(Bool, El.Term.takes(El.Term.head(f)), Cg.Cg.app_takes(f), True{},
      Equal.sym(Bool, Cg.Cg.app_takes(f), El.Term.takes(El.Term.head(f)), bsg.at_eq(f)), ec)
  bsg.wapp(El.Term.takes(El.Term.head(f)), A.AM.walk(ds, f, e, Con{Lc, xs}), A.AM.walk(ds, f, e2, Con{L2, x2}),
    Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, e2, xs, x2, et, ih2)

def bsg.wk.appl(+ds: List<&2, Bk.Def>, +aq: Bk.Quan, +f: Bk.Term, +vi: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +ec: {Cg.Cg.app_takes(f) == False{} : Bool},
  h: bsg.WEq(A.AW.leaf{Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs}, A.AW.leaf{Bk.Term.App{aq, f, Bk.Term.Var{vi}}, bsg.re(e, qe), bsg.re(xs, qs)})) ->
  bsg.WG(ds, Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, qe, xs, qs):
  +e2 = bsg.re(e, qe)
  +ef : {El.Term.takes(El.Term.head(f)) == False{} : Bool} =
    Equal.trans(Bool, El.Term.takes(El.Term.head(f)), Cg.Cg.app_takes(f), False{},
      Equal.sym(Bool, Cg.Cg.app_takes(f), El.Term.takes(El.Term.head(f)), bsg.at_eq(f)), ec)
  bsg.wapp_f(El.Term.takes(El.Term.head(f)),
    A.AM.walk(ds, f, e, Con{A.AM.local(e, aq, vi), xs}), A.AM.walk(ds, f, e2, Con{A.AM.local(e2, aq, vi), bsg.re(xs, qs)}),
    Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, e2, xs, bsg.re(xs, qs), ef, h)

# --- the walk ---

# THEOREM: on a good signature (ar params, m of them left), the walk with
# the quantities replaced by ones that live alike ends as the walk does
def bsg.wk(+ds: List<&2, Bk.Def>, t: Bk.Term, +n: Nat, +np: Nat, +qp: U32, +ar: Nat, +qm: U32, +m: Nat,
  +e: List<&2, A.Ag>, +qe: List<&2, Bk.Quan>, +xs: List<&2, A.Ag>, +qs: List<&2, Bk.Quan>,
  +hg: {TG.tg5.good(Cg.Cg.sig.go(t, n, np, qp), ar, qm) == True{} : Bool},
  +hl: {List.length(&2, A.Ag, xs) == Nat.add(n, m) : Nat},
  +hm: {Nat.add(m, np) == ar : Nat},
  +hx: {bsg.DA(xs, qs) == True{} : Bool}) ->
  bsg.WG(ds, t, e, qe, xs, qs):
  match t:
    case Bk.Term.Lam{+p, +b}:
      match n:
        case 0n:
          +qp1 = U32.or(qp, Bool.pick(U32, El.Quan.live(p), U32.shln(1, np), 0))
          +R = Cg.Cg.sig.go(b, 0n, 1n+np, qp1)
          TG.tg5.pk(Bool.not(El.Quan.live(p)) && Cg.Cg.free_in(b, 0n), Cg.Cg.SigRes.bad{}, Cg.Cg.sig.nany(R),
            r => TG.tg5.good(r, ar, qm), bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, xs, qs), hg,
            +ec => +hx0 => K.bool.ff(bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, xs, qs), hx0),
            +ec => +hy => bsg.nany_ok(R, ar, qm, bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, xs, qs), hy,
              +hr => bsg.wk.lam0(ds, p, b, np, ar, m, e, qe, xs, qs, TG.tg5.le_of(b, 0n, 1n+np, qp1, ar, qm, hr), hl, hm, hx,
                +q => +k => +x => +rest => +mp => +hl1 => +hm1 => +hx1 =>
                  bsg.wk(ds, b, 0n, 1n+np, qp1, ar, qm, mp, Con{A.Ag{q, k, x}, e}, Con{bsg.hq(q, qs), qe}, rest, bsg.tq(qs),
                    TG.tg5.ok_good(R, ar, qm, hr), hl1, hm1, hx1))))
        case 1n+sm:
          TG.tg5.pk(El.Quan.live(p), Cg.Cg.sig.go(b, sm, np, qp), Cg.Cg.SigRes.bad{},
            r => TG.tg5.good(r, ar, qm), bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, xs, qs), hg,
            +ec => +hgb => bsg.wk.lams(ds, p, b, Nat.add(sm, m), e, qe, xs, qs, hl, hx,
              +q => +k => +x => +rest => +hl1 => +hx1 =>
                bsg.wk(ds, b, sm, np, qp, ar, qm, m, Con{A.Ag{q, k, x}, e}, Con{bsg.hq(q, qs), qe}, rest, bsg.tq(qs),
                  hgb, hl1, hm, hx1)),
            +ec => +hy => K.bool.ff(bsg.WG(ds, Bk.Term.Lam{p, b}, e, qe, xs, qs), hy))
    case Bk.Term.Prj{+h}:
      match n:
        case 0n:
          +qp2 = U32.or(qp, U32.shln(1, np))
          +R = Cg.Cg.sig.go(h, 2n, 1n+np, qp2)
          bsg.nany_ok(R, ar, qm, bsg.WG(ds, Bk.Term.Prj{h}, e, qe, xs, qs), hg,
            +hr => bsg.wk.prj0(ds, h, np, ar, m, e, qe, xs, qs, TG.tg5.le_of(h, 2n, 1n+np, qp2, ar, qm, hr), hl, hm, hx,
              +q => +k => +rest => +mp => +hl1 => +hm1 => +hx1 => +r => +a => +bb =>
                bsg.wk(ds, h, 2n, 1n+np, qp2, ar, qm, mp, e, qe, bsg.prjx(q, k, r, a, bb, rest), bsg.prjq(bsg.hq(q, qs), r, qs),
                  TG.tg5.ok_good(R, ar, qm, hr),
                  Equal.cong(Nat, Nat, z => 2n+z, List.length(&2, A.Ag, rest), mp, hl1), hm1,
                  K.bool.and_i(El.Quan.lives_as(El.Quan.fld(r, q), El.Quan.fld(r, bsg.hq(q, qs))),
                    El.Quan.lives_as(q, bsg.hq(q, qs)) && bsg.DA(rest, bsg.tq(qs)),
                    bsg.fld_la(r, q, bsg.hq(q, qs), K.bool.and_l(El.Quan.lives_as(q, bsg.hq(q, qs)), bsg.DA(rest, bsg.tq(qs)), hx1)),
                    hx1))))
        case 1n+sm:
          bsg.wk.prjs(ds, h, Nat.add(sm, m), e, qe, xs, qs, hl, hx,
            +q => +k => +rest => +hl1 => +hx1 => +r => +a => +bb =>
              bsg.wk(ds, h, 2n+sm, np, qp, ar, qm, m, e, qe, bsg.prjx(q, k, r, a, bb, rest), bsg.prjq(bsg.hq(q, qs), r, qs),
                hg,
                Equal.cong(Nat, Nat, z => 2n+z, List.length(&2, A.Ag, rest), Nat.add(sm, m), hl1), hm,
                K.bool.and_i(El.Quan.lives_as(El.Quan.fld(r, q), El.Quan.fld(r, bsg.hq(q, qs))),
                  El.Quan.lives_as(q, bsg.hq(q, qs)) && bsg.DA(rest, bsg.tq(qs)),
                  bsg.fld_la(r, q, bsg.hq(q, qs), K.bool.and_l(El.Quan.lives_as(q, bsg.hq(q, qs)), bsg.DA(rest, bsg.tq(qs)), hx1)),
                  hx1)))
    case Bk.Term.Mat{+kk, +h0, +m0}:
      match n:
        case 0n:
          K.bool.ff(bsg.WG(ds, Bk.Term.Mat{kk, h0, m0}, e, qe, xs, qs), hg)
        case 1n+sm:
          +R1 = Cg.Cg.sig.go(h0, sm, np, qp)
          +R2 = Cg.Cg.sig.go(m0, 1n+sm, np, qp)
          +g1 = bsg.jg_l(R1, R2, ar, qm, hg)
          +g2 = bsg.jg_r(R1, R2, ar, qm, hg)
          bsg.wk.mats(ds, kk, h0, m0, Nat.add(sm, m), e, qe, xs, qs, hl, hx,
            +rest => +hl1 => +hx1 => bsg.wk(ds, h0, sm, np, qp, ar, qm, m, e, qe, rest, bsg.tq(qs), g1, hl1, hm, hx1),
            +q => +kn => +rest => +hl0 => +hx0 => +j =>
              bsg.wk(ds, m0, 1n+sm, np, qp, ar, qm, m, e, qe, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}, qs, g2, hl0, hm, hx0))
    case Bk.Term.Efq{}:
      match n:
        case 0n:
          K.bool.ff(bsg.WG(ds, Bk.Term.Efq{}, e, qe, xs, qs), hg)
        case 1n+sm:
          bsg.wk.efqs(ds, Nat.add(sm, m), e, qe, xs, qs, hl)
    case Bk.Term.App{+aq, +f, +x}:
      match x:
        case Bk.Term.Var{+vi}:
          +Lc = A.AM.local(e, aq, vi)
          +G0 : Bk.Term = Bk.Term.App{aq, f, Bk.Term.Var{vi}}
          TG.tg5.pk(Cg.Cg.app_takes(f),
            Bool.pick(Cg.Cg.SigRes, El.Quan.live(aq), Cg.Cg.sig.go(f, 1n+n, np, qp), Cg.Cg.SigRes.bad{}),
            Cg.Cg.sig.leaf(n, np, qp),
            r => TG.tg5.good(r, ar, qm), bsg.WG(ds, Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, qe, xs, qs), hg,
            +ec => +hx1 => TG.tg5.pk(El.Quan.live(aq), Cg.Cg.sig.go(f, 1n+n, np, qp), Cg.Cg.SigRes.bad{},
              r => TG.tg5.good(r, ar, qm), bsg.WG(ds, Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, qe, xs, qs), hx1,
              +ec2 => +hgf => bsg.wk.appv(ds, aq, f, vi, e, qe, xs, qs, ec,
                bsg.wk(ds, f, 1n+n, np, qp, ar, qm, m, e, qe, Con{Lc, xs}, Con{bsg.agq(Lc), qs}, hgf,
                  Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A.Ag, xs), Nat.add(n, m), hl), hm,
                  bsg.da_cons(Lc, xs, qs, hx))),
              +ec2 => +hy2 => K.bool.ff(bsg.WG(ds, Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, qe, xs, qs), hy2)),
            +ec => +hy => bsg.wk.appl(ds, aq, f, vi, e, qe, xs, qs, ec, bsg.wk.leaf(G0, n, np, qp, ar, qm, m, e, qe, xs, qs, hy, hl, hm)))
        case Bk.Term.Ref{+r0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Ref{r0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Ann{+a0, +b0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Ann{a0, b0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Let{+q0, +a0, +b0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Let{q0, a0, b0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Typ{+a0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Typ{a0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Min{+a0, +b0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Min{a0, b0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.All{+q0, +a0, +b0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.All{q0, a0, b0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Lam{+q0, +a0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Lam{q0, a0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.App{+q0, +a0, +b0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.App{q0, a0, b0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Sig{+q0, +a0, +b0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Sig{q0, a0, b0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Tup{+q0, +a0, +b0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Tup{q0, a0, b0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Prj{+a0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Prj{a0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Enu{+a0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Enu{a0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Lab{+a0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Lab{a0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Mat{+a0, +b0, +c0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Mat{a0, b0, c0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Efq{}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Efq{}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Eql{+a0, +b0, +c0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Eql{a0, b0, c0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Rfl{}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Rfl{}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
        case Bk.Term.Rwt{+a0, +b0, +c0}:
          bsg.wk.leaf(Bk.Term.App{aq, f, Bk.Term.Rwt{a0, b0, c0}}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Var{+i0}:
      bsg.wk.leaf(Bk.Term.Var{i0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Ref{+r0}:
      bsg.wk.leaf(Bk.Term.Ref{r0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Ann{+a0, +b0}:
      bsg.wk.leaf(Bk.Term.Ann{a0, b0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Let{+q0, +a0, +b0}:
      bsg.wk.leaf(Bk.Term.Let{q0, a0, b0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Typ{+a0}:
      bsg.wk.leaf(Bk.Term.Typ{a0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Min{+a0, +b0}:
      bsg.wk.leaf(Bk.Term.Min{a0, b0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.All{+q0, +a0, +b0}:
      bsg.wk.leaf(Bk.Term.All{q0, a0, b0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Sig{+q0, +a0, +b0}:
      bsg.wk.leaf(Bk.Term.Sig{q0, a0, b0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Tup{+q0, +a0, +b0}:
      bsg.wk.leaf(Bk.Term.Tup{q0, a0, b0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Enu{+a0}:
      bsg.wk.leaf(Bk.Term.Enu{a0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Lab{+a0}:
      bsg.wk.leaf(Bk.Term.Lab{a0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Eql{+a0, +b0, +c0}:
      bsg.wk.leaf(Bk.Term.Eql{a0, b0, c0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Rfl{}:
      bsg.wk.leaf(Bk.Term.Rfl{}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)
    case Bk.Term.Rwt{+a0, +b0, +c0}:
      bsg.wk.leaf(Bk.Term.Rwt{a0, b0, c0}, n, np, qp, ar, qm, m, e, qe, xs, qs, hg, hl, hm)

# --- the root: the BAILOUT's rebuilt arguments ---

def bsg.dqs(ys: List<&2, A.Ag>) -> List<&2, Bk.Quan>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{A.Ag{+q, _, _}, +r}:
      Con{Mv.Disp.q(q), bsg.dqs(r)}

def bsg.ags_re(ys: List<&2, A.Ag>) -> {bsg.re(ys, bsg.dqs(ys)) == Mv.Disp.ags(ys) : List<&2, A.Ag>}:
  match ys:
    case Nil{}:
      {==}
    case Con{A.Ag{+q, +k, +t}, +r}:
      Equal.cong(List<&2, A.Ag>, List<&2, A.Ag>, z => Con{A.Ag{Mv.Disp.q(q), k, t}, z}, bsg.re(r, bsg.dqs(r)), Mv.Disp.ags(r),
        bsg.ags_re(r))

def bsg.ags_da(ys: List<&2, A.Ag>) -> {bsg.DA(ys, bsg.dqs(ys)) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{A.Ag{+q, +k, +t}, +r}:
      K.bool.and_i(El.Quan.lives_as(q, Mv.Disp.q(q)), bsg.DA(r, bsg.dqs(r)), bsg.la_dq(q), bsg.ags_da(r))

def bsg.len_args(ys: List<&2, A.Ag>) -> {List.length(&2, El.Arg, A.Ag.args(ys)) == List.length(&2, A.Ag, ys) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{A.Ag{+q, +k, +t}, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, El.Arg, A.Ag.args(r)), List.length(&2, A.Ag, r), bsg.len_args(r))

def bsg.weq.leaf(+u1: Bk.Term, +e1: List<&2, A.Ag>, +x1: List<&2, A.Ag>, +u2: Bk.Term, +e2: List<&2, A.Ag>, +x2: List<&2, A.Ag>,
  +p: A.AS, +fs: List<&2, A.AF>,
  +hc: {A.AM.copy(u1, e1) == A.AM.copy(u2, e2) : Bk.Term},
  +h1: {x1 == Nil{} : List<&2, A.Ag>}, +h2: {x2 == Nil{} : List<&2, A.Ag>}) ->
  bsg.Out(A.AW.leaf{u1, e1, x1}, A.AW.leaf{u2, e2, x2}, p, fs):
  +c1 = A.AM.copy(u1, e1)
  +c2 = A.AM.copy(u2, e2)
  ({==},
    (%Equal.sym(List<&2, A.Ag>, x2, Nil{}, h2) :
      {A.AO.next{A.AS{False{}, c2, A.AM.frames(_, fs)}} == A.AO.next{A.AS{False{}, c1, A.AM.frames(x1, fs)}} : A.AO};
      (%Equal.sym(List<&2, A.Ag>, x1, Nil{}, h1) :
        {A.AO.next{A.AS{False{}, c2, fs}} == A.AO.next{A.AS{False{}, c1, A.AM.frames(_, fs)}} : A.AO};
        (%Equal.sym(Bk.Term, c1, c2, hc) :
          {A.AO.next{A.AS{False{}, c2, fs}} == A.AO.next{A.AS{False{}, _, fs}} : A.AO};
          {==}))))

def bsg.weq.out(w1: A.AW, w2: A.AW, +p: A.AS, +fs: List<&2, A.AF>, h: bsg.WEq(w1, w2)) -> bsg.Out(w1, w2, p, fs):
  match w1 w2:
    case A.AW.none{} A.AW.none{}:
      ({==}, {==})
    case A.AW.leaf{+u1, +e1, +x1} A.AW.leaf{+u2, +e2, +x2}:
      match h:
        case (hc, (h1, h2)):
          bsg.weq.leaf(u1, e1, x1, u2, e2, x2, p, fs, hc, h1, h2)
    case A.AW.none{} A.AW.leaf{+u2, +e2, +x2}:
      K.bool.ff(bsg.Out(A.AW.none{}, A.AW.leaf{u2, e2, x2}, p, fs), h)
    case A.AW.none{} A.AW.waits{}:
      K.bool.ff(bsg.Out(A.AW.none{}, A.AW.waits{}, p, fs), h)
    case A.AW.leaf{+u1, +e1, +x1} A.AW.none{}:
      K.bool.ff(bsg.Out(A.AW.leaf{u1, e1, x1}, A.AW.none{}, p, fs), h)
    case A.AW.leaf{+u1, +e1, +x1} A.AW.waits{}:
      K.bool.ff(bsg.Out(A.AW.leaf{u1, e1, x1}, A.AW.waits{}, p, fs), h)
    case A.AW.waits{} A.AW.none{}:
      K.bool.ff(bsg.Out(A.AW.waits{}, A.AW.none{}, p, fs), h)
    case A.AW.waits{} A.AW.leaf{+u2, +e2, +x2}:
      K.bool.ff(bsg.Out(A.AW.waits{}, A.AW.leaf{u2, e2, x2}, p, fs), h)
    case A.AW.waits{} A.AW.waits{}:
      K.bool.ff(bsg.Out(A.AW.waits{}, A.AW.waits{}, p, fs), h)

# THEOREM: a body with sig.go ok{ar, qm}, called on ar arguments: the walk on
# the rebuilt arguments never waits, and its call is the walk's call
def bsg.walk_ok(+ds: List<&2, Bk.Def>, +v: Bk.Term, +ar: Nat, +qm: U32, +ys: List<&2, A.Ag>, +p: A.AS, +fs: List<&2, A.AF>,
  +hs: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +hl: {List.length(&2, A.Ag, ys) == ar : Nat}) ->
  bsg.Out(A.AM.walk(ds, v, [], ys), A.AM.walk(ds, v, [], Mv.Disp.ags(ys)), p, fs):
  +hg : {TG.tg5.good(Cg.Cg.sig.go(v, 0n, 0n, 0), ar, qm) == True{} : Bool} =
    (%Equal.sym(Cg.Cg.SigRes, Cg.Cg.sig.go(v, 0n, 0n, 0), Cg.Cg.SigRes.ok{ar, qm}, hs) : {TG.tg5.good(_, ar, qm) == True{} : Bool};
      K.bool.and_i(Nat.is_eq(ar, ar), U32.is_eq(qm, qm), TG.tg5.nat_refl(ar), TG.tg5.u32_refl(qm)))
  w : bsg.WEq(A.AM.walk(ds, v, [], ys), A.AM.walk(ds, v, [], bsg.re(ys, bsg.dqs(ys)))) =
    bsg.wk(ds, v, 0n, 0n, 0, ar, qm, ar, [], [], ys, bsg.dqs(ys), hg, hl, bsg.add0(ar), bsg.ags_da(ys))
  w2 : bsg.WEq(A.AM.walk(ds, v, [], ys), A.AM.walk(ds, v, [], Mv.Disp.ags(ys))) =
    (%bsg.ags_re(ys) : bsg.WEq(A.AM.walk(ds, v, [], ys), A.AM.walk(ds, v, [], _)); w)
  bsg.weq.out(A.AM.walk(ds, v, [], ys), A.AM.walk(ds, v, [], Mv.Disp.ags(ys)), p, fs, w2)

# --- assembly ---

def bsg.bail.d(+ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>, +w: U32, +ys: List<&2, A.Ag>, +p: A.AS, +fs: List<&2, A.AF>,
  +hD: bsg.DS(ds, m, w),
  +hp: {SS.ParamsOk(ds, Cg.Cg.info.arity(w), Cg.Cg.info.qmask(w), A.Ag.args(ys)) == True{} : Bool}) ->
  Mv.Disp.bail(ds, m, Mv.Disp.ags(ys), p, fs, A.AM.body(ds, m, ys, p, fs)):
  match m:
    case None{}:
      Unit{}
    case Some{Bk.Def{_, _, +v, _}}:
      +ar = Cg.Cg.info.arity(w)
      +hn = TG.tg5.nat_eq_ok(List.length(&2, El.Arg, A.Ag.args(ys)), ar,
        K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys)), ar), SS.ArgsMatchMask(ds, A.Ag.args(ys), Cg.Cg.info.qmask(w), 0n), hp))
      +hl : {List.length(&2, A.Ag, ys) == ar : Nat} =
        Equal.trans(Nat, List.length(&2, A.Ag, ys), List.length(&2, El.Arg, A.Ag.args(ys)), ar,
          Equal.sym(Nat, List.length(&2, El.Arg, A.Ag.args(ys)), List.length(&2, A.Ag, ys), bsg.len_args(ys)), hn)
      bsg.walk_ok(ds, v, ar, Cg.Cg.info.qmask(w), ys, p, fs, hD, hl)

def bsg.bail.g(+ds: List<&2, Bk.Def>, gc: Maybe<&2, U32>, +k: List<&2, Word(8n)>, +m0: U32,
  +ys: List<&2, A.Ag>, +p: A.AS, +fs: List<&2, A.AF>,
  +hi: {U32.is_ne(Mv.Disp.id(m0), 0) == True{} : Bool},
  +he: {SIC.SIC.Ent(m0, Mc.Img.trie.find.of(gc)) == True{} : Bool},
  +hp: {SS.ParamsOk(ds, Cg.Cg.info.arity(Mc.Img.trie.find.of(gc)), Cg.Cg.info.qmask(Mc.Img.trie.find.of(gc)), A.Ag.args(ys)) == True{} : Bool},
  +hA: bsg.A(ds, gc, k)) ->
  Mv.Disp.bail(ds, El.Book.get(ds, k), Mv.Disp.ags(ys), p, fs, A.AM.body(ds, El.Book.get(ds, k), ys, p, fs)):
  match gc:
    case None{}:
      +hz = SIC.SIC.ent_zero(m0, K.bool.or_r(U32.is_eq(Mv.Disp.id(m0), 0), SIC.SIC.Ent(m0, 0), he))
      K.bool.ff(Mv.Disp.bail(ds, El.Book.get(ds, k), Mv.Disp.ags(ys), p, fs, A.AM.body(ds, El.Book.get(ds, k), ys, p, fs)),
        (%hz : {Bool.not(_) == True{} : Bool}; hi))
    case Some{+w}:
      bsg.bail.d(ds, El.Book.get(ds, k), w, ys, p, fs, hA, hp)

# THEOREM (rdp.st.bail): a compiled name's BAILOUT, on its arity of
# arguments, calls as the machine does
def bsg.bail(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m0: U32,
  +ys: List<&2, A.Ag>, +p: A.AS, +fs: List<&2, A.AF>,
  +hi: {U32.is_ne(Mv.Disp.id(m0), 0) == True{} : Bool},
  +he: {SIC.SIC.Ent(m0, Mc.Img.trie.find(SL.sl.cg(ds), k)) == True{} : Bool},
  +hp: {SS.ParamsOk(ds, Cg.Cg.info.arity(Mc.Img.trie.find(SL.sl.cg(ds), k)), Cg.Cg.info.qmask(Mc.Img.trie.find(SL.sl.cg(ds), k)), A.Ag.args(ys)) == True{} : Bool}) ->
  Mv.Disp.bail(ds, El.Book.get(ds, k), Mv.Disp.ags(ys), p, fs, A.AM.body(ds, El.Book.get(ds, k), ys, p, fs)):
  bsg.bail.g(ds, Mc.Img.trie.get(k, SL.sl.cg(ds)), k, m0, ys, p, fs, hi, he, hp, bsg.cg_def(ds, k))

# =============================================================================
# 3. The requests of the compile loop: each one's def and signature
# =============================================================================

# the request r names a def whose body's signature is r's
def bsg.RS(+ds: List<&2, Bk.Def>, +r: SL.SL.Req) -> Type:
  &v:Bk.Term -> Pr.HasDef(ds, SL.sl.req.k(r), v) &
    ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{SL.sl.req.ar(r), SL.sl.req.qm(r)} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(SL.sl.req.ar(r), 4n) == True{} : Bool})

def bsg.RA(+ds: List<&2, Bk.Def>, rs: List<&2, SL.SL.Req>) -> Type:
  match rs:
    case Nil{}:
      Unit
    case Con{+r, +rest}:
      bsg.RS(ds, r) & bsg.RA(ds, rest)

def bsg.ra.snoc(+ds: List<&2, Bk.Def>, rs: List<&2, SL.SL.Req>, +r: SL.SL.Req, h: bsg.RA(ds, rs), hs: bsg.RS(ds, r)) ->
  bsg.RA(ds, List.append(&2, SL.SL.Req, rs, Con{r, Nil{}})):
  match rs:
    case Nil{}:
      (hs, Unit{})
    case Con{+x, +rest}:
      match h:
        case (h1, h2):
          (h1, bsg.ra.snoc(ds, rest, r, h2, hs))

def bsg.ra.get(+ds: List<&2, Bk.Def>, rs: List<&2, SL.SL.Req>, j: Nat, +r: SL.SL.Req, h: bsg.RA(ds, rs),
  +hg: {List.get(&2, SL.SL.Req, rs, j) == Some{r} : Maybe<&2, SL.SL.Req>}) -> bsg.RS(ds, r):
  match rs j:
    case Nil{} _:
      K.bool.ff(bsg.RS(ds, r), Equal.cong(Maybe<&2, SL.SL.Req>, Bool, z => SL.sl.maybe.is_some(SL.SL.Req, z), None{}, Some{r}, hg))
    case Con{+x, +rest} 0n:
      match h:
        case (h1, _):
          (%SL.sl.some.inj(SL.SL.Req, x, r, hg) : bsg.RS(ds, _); h1)
    case Con{+x, +rest} 1n+i:
      match h:
        case (_, h2):
          bsg.ra.get(ds, rest, i, r, h2, hg)

def bsg.req.commit(ok: Bool, +ds: List<&2, Bk.Def>, +r: SL.SL.Req, +reqs: List<&2, SL.SL.Req>,
  hr: bsg.RA(ds, reqs), hs: bsg.RS(ds, r)) -> bsg.RA(ds, SL.sl.collect.commit(ok, r, reqs)):
  match ok:
    case False{}:
      hr
    case True{}:
      bsg.ra.snoc(ds, reqs, r, hr, hs)

def bsg.req.built(res: Maybe<&2, Cg.Cg.Out>, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +cid: U32, +bud: U32, +frs: List<&2, Nat>, +reqs: List<&2, SL.SL.Req>, hr: bsg.RA(ds, reqs),
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +hsr: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hqm: {U32.is_lt(qm, 16) == True{} : Bool},
  +htk: {Cg.Cg.takes_term(v) == True{} : Bool}) ->
  bsg.RA(ds, SL.sl.collect.built(res, k0, ar, qm, cid, bud, frs, reqs)):
  match res:
    case None{}:
      hr
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +iqm : {Cg.Cg.info.qmask(info) == qm : U32} = CPf.pack_info.qmask(cid, ar, qm, dp, Bool.not(ue), hnt, hid, h4, hqm)
      +hsig : {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes} =
        (%Equal.sym(U32, Cg.Cg.info.qmask(info), qm, iqm) : {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, _} : Cg.Cg.SigRes}; hsr)
      +nf = Cg.Cg.frames.def(wrapped, frs, Nat.sub(U32.to_nat(cid), 1n))
      bsg.req.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()), ds,
        SL.SL.Req{cid, k0, ar, Cg.Cg.info.qmask(info), ul, body, mr}, reqs, hr, (v, ((k0, (T, (o, hget))), (hsig, (htk, h4)))))

def bsg.req.sig(sr: Cg.Cg.SigRes, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +at: U32, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +reqs: List<&2, SL.SL.Req>, hr: bsg.RA(ds, reqs),
  +hget: {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>},
  +esr: {Cg.Cg.sig.go(v, 0n, 0n, 0) == sr : Cg.Cg.SigRes},
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +hsok: {CS.Sig.ok(sr) == True{} : Bool},
  +htk: {Cg.Cg.takes_term(v) == True{} : Bool}) ->
  bsg.RA(ds, SL.sl.collect.sig(sr, k0, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, reqs)):
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +h14 = K.bool.and_l(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), hsok)
      +hqm = K.bool.and_r(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), hsok)
      +h1 = K.bool.and_l(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +h4 = K.bool.and_r(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k0, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      bsg.req.built(
        Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        ds, k0, T, v, o, ar, qm, cid, bud, frs, reqs, hr, hget, esr, hid, h1, h4, hqm, htk)
    case Cg.Cg.SigRes.bad{}:
      hr
    case Cg.Cg.SigRes.any{}:
      hr

def bsg.req.if(ok: Bool, +ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +seen1: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>, +reqs: List<&2, SL.SL.Req>, hr: bsg.RA(ds, reqs),
  +inv: bsg.InvT<ds, Con{Bk.Def{k0, T, v, o}, rds}, seen, cg>,
  hpd: @+hok:{ok == True{} : Bool} -> {SIC.SIC.nz(seen, k0) == False{} : Bool},
  hpi: @+hok:{ok == True{} : Bool} -> {U32.is_lt(cid, 8192) == True{} : Bool},
  hpt: @+hok:{ok == True{} : Bool} -> {Cg.Cg.takes_term(v) == True{} : Bool}) ->
  bsg.RA(ds, SL.sl.collect.if(ok, k0, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs, reqs)):
  match ok:
    case False{}:
      hr
    case True{}:
      +hdup = hpd({==})
      +hid = hpi({==})
      +dl : List<&2, Bk.Def> = Con{Bk.Def{k0, T, v, o}, rds}
      +gc0 = Mc.Img.trie.get(k0, cg)
      g4 = bsg.j4(ds, dl, seen, gc0, k0, bsg.at(ds, dl, seen, cg, inv, k0))
      +e4 = g4(hdup)
      +hget : {El.Book.get(ds, k0) == Some{Bk.Def{k0, T, v, o}} : Maybe<Bk.Def>} =
        (%IP.st.tr.name.eq.refl(k0) : {El.Book.get(ds, k0) == El.Book.get.if(_, Bk.Def{k0, T, v, o}, El.Book.get(rds, k0)) : Maybe<Bk.Def>}; e4)
      bsg.req.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), ds, k0, T, v, o, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs,
        reqs, hr, hget, {==}, hid, CPf.sig.ok(v), hpt({==}))

def bsg.req.def(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rds: List<&2, Bk.Def>, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.Cg.LoopAcc,
  +inv: bsg.Inv(ds, Con{Bk.Def{k0, T, v, o}, rds}, acc), +reqs: List<&2, SL.SL.Req>, hr: bsg.RA(ds, reqs)) ->
  bsg.RA(ds, SL.sl.collect.def(k0, v, at, sz, ids, refs, rc, consts, acc, reqs)):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs, +frs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k0), 0)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k0), 255), 0)
      +b_pre = Bool.not(is_dup) && Bool.not(is_prim) && U32.is_le(sz, 640)
      +b_lt = U32.is_lt(cid, 8000)
      +b_post = Cg.Cg.takes_term(v)
      bsg.req.if(b_pre && b_lt && b_post, ds, k0, T, v, o, rds, at, ids, refs, rc, consts, cid, bud, seen,
        Mc.Img.trie.add(seen, k0, 1), cg, meta, funcs, frs, reqs, hr, inv,
        +hok =>
          +hl = K.bool.and_l(b_pre && b_lt, b_post, hok)
          +hpre = K.bool.and_l(b_pre, b_lt, hl)
          +hpair = K.bool.and_l(Bool.not(is_dup) && Bool.not(is_prim), U32.is_le(sz, 640), hpre)
          +hnd = K.bool.and_l(Bool.not(is_dup), Bool.not(is_prim), hpair)
          K.bool.not_t(is_dup, hnd),
        +hok =>
          +hl = K.bool.and_l(b_pre && b_lt, b_post, hok)
          +hlt = K.bool.and_r(b_pre, b_lt, hl)
          SL.sl.cid_lt8192(cid, hlt),
        +hok => K.bool.and_r(b_pre && b_lt, b_post, hok))

def bsg.req.fwd(dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>, +ds: List<&2, Bk.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc,
  +inv: bsg.Inv(ds, dl, acc), +reqs: List<&2, SL.SL.Req>, hr: bsg.RA(ds, reqs)) ->
  bsg.RA(ds, SL.sl.collect.fwd(dl, el, ids, refs, rc, consts, acc, reqs)):
  match dl el:
    case Con{Bk.Def{+k, +T, +v, +o}, +rds} Con{Mc.Img.Def{_, +at, +upto}, +res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      +reqs1 = SL.sl.collect.def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, reqs)
      bsg.req.fwd(rds, res, ds, ids, refs, rc, consts, acc1,
        bsg.inv.step(ds, k, T, v, o, rds, at, U32.sub(upto, at), ids, refs, rc, consts, acc, inv), reqs1,
        bsg.req.def(ds, k, T, v, o, rds, at, U32.sub(upto, at), ids, refs, rc, consts, acc, inv, reqs, hr))
    case Con{_, _} Nil{}:
      hr
    case Nil{} _:
      hr

# THEOREM: each request of the compile loop names a def with its signature
def bsg.reqs_ok(+ds: List<&2, Bk.Def>) -> bsg.RA(ds, SL.sl.reqs(ds)):
  bsg.req.fwd(ds, SL.sl.es(ds), ds, SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.rc(ds), SL.sl.consts(ds), SL.sl.init(ds),
    bsg.inv.init(ds), Nil{}, Unit{})

# the def of a cg key k with the request r of its facts (CgTrieOk.at's third part)
def bsg.cgkey(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +info: U32, +r: SL.SL.Req, +j: Nat,
  +hg: {List.get(&2, SL.SL.Req, SL.sl.reqs(ds), j) == Some{r} : Maybe<&2, SL.SL.Req>},
  +har: {Cg.Cg.info.arity(info) == SL.sl.req.ar(r) : Nat},
  +hqm: {Cg.Cg.info.qmask(info) == SL.sl.req.qm(r) : U32},
  +hk: {Sd.Name.is_eq(SL.sl.req.k(r), k) == True{} : Bool}) ->
  &v:Bk.Term -> Pr.HasDef(ds, k, v) &
    ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool}):
  +ek = CP.canon.name.is_eq.ok(SL.sl.req.k(r), k, hk)
  hs = bsg.ra.get(ds, SL.sl.reqs(ds), j, r, bsg.reqs_ok(ds), hg)
  (%ek : &v:Bk.Term -> Pr.HasDef(ds, _, v) &
      ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool});
    (%Equal.sym(Nat, Cg.Cg.info.arity(info), SL.sl.req.ar(r), har) : &v:Bk.Term -> Pr.HasDef(ds, SL.sl.req.k(r), v) &
        ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{_, Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(_, 4n) == True{} : Bool});
      (%Equal.sym(U32, Cg.Cg.info.qmask(info), SL.sl.req.qm(r), hqm) : &v:Bk.Term -> Pr.HasDef(ds, SL.sl.req.k(r), v) &
          ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{SL.sl.req.ar(r), _} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(SL.sl.req.ar(r), 4n) == True{} : Bool});
        hs)))
