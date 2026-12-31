# lanes: what the lane holds after it showed
# ==========================================
#
# The words of the call hold the same trees: first the lane wrote its records behind all its cells (./lanes_records_kept.bend), then all its cells are shown where they are (show of ./lanes_holds.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as Ar
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_watch.bend as Wa
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_kept.bend as Rk

def none() -> S.Lay:
  S.Lay{Nil{}, Nil{}}

# all words of a call
def show.all(+m: H.Mem(), +y: S.Lay, +shown: H.Spots(), zs: Gc.Tree, ws: List<&2, Nt.Wd>, +f: H.Flat.none(m), pure: Ak.Pure(zs), h: S.Holds.all(m, y, shown, zs, ws)) -> S.Holds.all(m, none(), H.Show.of(y, shown), zs, ws):
  match zs ws pure h:
    case Gc.Tree.nil{} Nil{} _ _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{+p, ps} Tuple{a, b}:
      (H.show(m, y, shown, x, w, f, p, a), show.all(m, y, shown, rest, more, f, ps, b))
    case Gc.Tree.nil{} Con{_, _} _ e:
      match e:
    case Gc.Tree.con{_, _} Nil{} _ e:
      match e:
    case Gc.Tree.leaf{_} Nil{} _ e:
      match e:
    case Gc.Tree.leaf{_} Con{_, _} _ e:
      match e:
    case Gc.Tree.cell{_, _, _} Nil{} _ e:
      match e:
    case Gc.Tree.cell{_, _, _} Con{_, _} _ e:
      match e:

# The arrays
# ----------

def far(+k: Nat, +a: Nat, +l: Gc.Le(4n, a)) -> {Nat.is_eq(Nat.add(k, a), Nt.Flat.at()) == False{} : Bool}:
  Wa.ne.above(Nt.Flat.at(), Nat.add(k, a), K.le.trans(2n, 4n, Nat.add(k, a), {==}, K.le.trans(4n, a, Nat.add(k, a), l, K.le.right(k, a))))

def miss.two(vs: List<&2, S.Put>, +ws: List<&2, S.Put>, +b: Nat, h: Wa.Miss(vs, b), g: Wa.Miss(ws, b)) -> Wa.Miss(List.append(&2, S.Put, vs, ws), b):
  match vs h:
    case Nil{} _:
      g
    case Con{S.Put{_, _}, rest} Tuple{a, r}:
      (a, miss.two(rest, ws, b, r, g))

def one.miss(e: Rs.One, +a: Nat, +w: Nt.Wd, +l: Gc.Le(4n, a)) -> Wa.Miss(Rk.One.puts(e, a, w), Nt.Flat.at()):
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      (far(1n, a, l), (far(3n, a, l), (far(4n, a, l), (far(5n, a, l), (far(0n, a, l), Unit{})))))
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      Unit{}
    case Rs.One{False{}, _, _, _, _, _, _}:
      Unit{}

def all.miss(es: Rs.Ones(), +a: Nat, +b: Nat, +m0: H.Mem(), +l: Gc.Le(4n, a)) -> Wa.Miss(Rk.All.puts(es, a, b, m0), Nt.Flat.at()):
  match es:
    case Nil{}:
      Unit{}
    case Con{+e, +rest}:
      +w = Nt.Mem.get(m0, b)
      miss.two(Rk.One.puts(e, a, w), Rk.All.puts(rest, Rs.Next(e, a), 1n+b, m0), Nt.Flat.at(), one.miss(e, a, w, l), all.miss(rest, Rs.Next(e, a), 1n+b, m0, K.le.trans(4n, a, Rs.Next(e, a), l, Rk.next.le(e, a))))

# LEMMA: the records are behind the first four words, so the word of the arrays stays
def flat(+es: Rs.Ones(), +a: Nat, +b: Nat, +m: H.Mem(), +l: Gc.Le(4n, a)) -> {Nt.Mem.get(Ra.All.mem(es, a, b, m, m), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}:
  %Equal.sym(H.Mem(), Ra.All.mem(es, a, b, m, m), S.Puts.on(Rk.All.puts(es, a, b, m), m), Rk.all.is(es, a, b, m, m)) : {Nt.Mem.get(_, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}
  Wa.get.other(Rk.All.puts(es, a, b, m), m, Nt.Flat.at(), all.miss(es, a, b, m, l))

# what is said of this word alone
def flat.none(+m: H.Mem(), +k: H.Mem(), +e: {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, f: H.Flat.none(m)) -> H.Flat.none(k):
  %Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), e) : {Ar.At(Nt.Flat.ws(_), 0n) == Nt.Wd.num{0n} : Nt.Wd}
  f

def flats(+m: H.Mem(), +k: H.Mem(), +max: Nat, +e: {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, f: Ah.Flats(m, max)) -> Ah.Flats(k, max):
  (+ds, h) = f
  (ds, (%Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), e) : Ar.Flat.is(_, ds, max); h))

# LAW: all that the call holds, it holds after the turn. y, shown: before it; keeps: ./lanes_records_kept.bend
def call(+es: Rs.Ones(), +a: Nat, +b: Nat, +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +c: Ssp.Call, +ws: List<&2, Nt.Wd>, +l: Gc.Le(4n, a), +f: H.Flat.none(m), +keeps: H.Keeps(m, y, shown, Ra.All.mem(es, a, b, m, m), y, shown), h: S.Holds.all(m, y, shown, Ssp.Call.trees(c), ws)) ->
  S.Holds.all(Ra.All.mem(es, a, b, m, m), none(), H.Show.of(y, shown), Ssp.Call.trees(c), ws):
  +k = Ra.All.mem(es, a, b, m, m)
  +e = flat(es, a, b, m, l)
  show.all(k, y, shown, Ssp.Call.trees(c), ws, flat.none(m, k, e, f), Rp.call(c), H.keep.all(m, y, shown, k, y, shown, Ssp.Call.trees(c), ws, keeps, Inl{e}, h))
