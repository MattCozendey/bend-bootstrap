# roles: what a main has when its last offer is settled
# =====================================================
#
# Main.has of talk_held.bend with one offer less: with the slot of its value, or with this slot free.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_half.bend as Hf
import ../../../Pair/role.bend as Pr
import ../../../Pair/partner.bend as Pa
import ../main.bend as Ma
import ./slots_table.bend as T
import ./talk_held.bend as H
import ./talk_slots.bend as Ts

def len(ms: List<&2, H.Mine>) -> Nat:
  List.length(&2, H.Mine, ms)

# The offers without an answer
# ----------------------------

def key.differ(b: Bool, +j: U32, +k: U32, +e: {Nat.is_eq(U32.to_nat(j), U32.to_nat(k)) == b : Bool}, +ne: {U32.is_eq(j, k) == False{} : Bool}) -> {Nat.is_eq(U32.to_nat(j), U32.to_nat(k)) == False{} : Bool}:
  match b:
    case False{}: e
    case True{}: K.ff({Nat.is_eq(U32.to_nat(j), U32.to_nat(k)) == False{} : Bool}, (%ne : {_ == True{} : Bool}; Ts.nat.same(j, k, K.eq.nat(U32.to_nat(j), U32.to_nat(k), e))))

def less.one(k: Nat, n: Nat, le: Gc.Le(k, 1n+n), e: {Nat.is_eq(k, 1n+n) == False{} : Bool}) -> Gc.Le(k, n):
  match k n le e:
    case 0n +n _ _: K.le.of_zero(n)
    case 1n 0n _ e: K.ft(Gc.Le(1n, 0n), e)
    case 2n+(+p) 0n le _: K.ff(Gc.Le(2n+p, 0n), le)
    case 1n+(+p) 1n+(+q) le e: less.one(p, q, le, e)

def pick.none(b: Bool, -A: Data, +x: A, -y: Maybe<&2, A>, h: {Bool.pick(Maybe<&2, A>, b, Some{x}, y) == None{} : Maybe<&2, A>}) -> K.P2({b == False{} : Bool}, {y == None{} : Maybe<&2, A>}):
  match b h:
    case True{} h: K.none.some(A, K.P2({True{} == False{} : Bool}, {y == None{} : Maybe<&2, A>}), x, Equal.sym(Maybe<&2, A>, Some{x}, None{}, h))
    case False{} h: ({==}, h)

# FACT: when the last ticket has an answer, all that are open are below it
def opens.less(open: Pr.Table(Pr.Open), +n: Nat, +fit: {U32.to_nat(U32.from_nat(1n+n)) == 1n+n : Nat}, none: {Pr.Table.get(~Pr.Open, open, U32.from_nat(1n+n)) == None{} : Maybe<&2, Pr.Open>}, h: H.Opens.below(open, 1n+n)) -> H.Opens.below(open, n):
  match open none h:
    case Nil{} _ _: Unit{}
    case Con{Pr.Row{+k, +x}, +rest} +none Tuple{Tuple{lo, +hi}, h}:
      +key = U32.from_nat(1n+n)
      +p = {pick.none(U32.is_eq(k, key), Pr.Open, x, Pr.Table.get(~Pr.Open, rest, key), none) : K.P2({U32.is_eq(k, key) == False{} : Bool}, {Pr.Table.get(~Pr.Open, rest, key) == None{} : Maybe<&2, Pr.Open>})}
      +ne = {key.differ(Nat.is_eq(U32.to_nat(k), U32.to_nat(key)), k, key, {==}, L.fst({U32.is_eq(k, key) == False{} : Bool}, {Pr.Table.get(~Pr.Open, rest, key) == None{} : Maybe<&2, Pr.Open>}, p)) : {Nat.is_eq(U32.to_nat(k), U32.to_nat(key)) == False{} : Bool}}
      ((lo, less.one(U32.to_nat(k), n, hi, (%fit : {Nat.is_eq(U32.to_nat(k), _) == False{} : Bool}; ne))), opens.less(rest, n, fit, L.snd({U32.is_eq(k, key) == False{} : Bool}, {Pr.Table.get(~Pr.Open, rest, key) == None{} : Maybe<&2, Pr.Open>}, p), h))

# The slots of the offers below it
# --------------------------------

def even.differ(b: Bool, +i: Nat, +j: Nat, +lt: Gc.Le(1n+j, i), +e: {Nat.is_eq(Nat.mul(2n, i), Nat.mul(2n, j)) == b : Bool}) -> {Nat.is_eq(Nat.mul(2n, i), Nat.mul(2n, j)) == False{} : Bool}:
  match b:
    case False{}: e
    case True{}:
      +q = {Ts.twice.same(i, j, (%Ts.twice.is(i) : {Nat.is_eq(_, Nat.add(j, j)) == True{} : Bool}; %Ts.twice.is(j) : {Nat.is_eq(Nat.mul(2n, i), _) == True{} : Bool}; e)) : {i == j : Nat}}
      K.ff({Nat.is_eq(Nat.mul(2n, i), Nat.mul(2n, j)) == False{} : Bool}, L.le.cycle(j, j, (%q : Gc.Le(1n+j, _); lt), K.le.refl(j)))

def seen.same(+t: Bool, +ss: H.Seens(), +i: Nat, +j: Nat, +lt: {Nat.is_lt(Nat.mul(2n, i), Ts.Len(ss)) == t : Bool}, +le: Gc.Le(1n+j, i)) -> {H.Seens.at(Ts.Free(t, ss, Nat.mul(2n, i)), Nat.mul(2n, j)) == H.Seens.at(ss, Nat.mul(2n, j)) : Maybe<&2, H.Seen>}:
  +a = Nat.mul(2n, i)
  +b = Nat.mul(2n, j)
  Equal.trans(Maybe<&2, H.Seen>, H.Seens.at(Ts.Free(t, ss, a), b), Ts.Pick(Nat.is_eq(a, b), None{}, H.Seens.at(ss, b)), H.Seens.at(ss, b), Ts.at.free(t, ss, a, b, lt),
    (%Equal.sym(Bool, Nat.is_eq(a, b), False{}, even.differ(Nat.is_eq(a, b), i, j, le, {==})) : {Ts.Pick(_, None{}, H.Seens.at(ss, b)) == H.Seens.at(ss, b) : Maybe<&2, H.Seen>}; {==}))

# FACT: they stay when the slot of a later ticket is free
def mines.free(ms: List<&2, H.Mine>, +open: Pr.Table(Pr.Open), +t: Bool, +ss: H.Seens(), +i: Nat, +lt: {Nat.is_lt(Nat.mul(2n, i), Ts.Len(ss)) == t : Bool}, +le: Gc.Le(1n+len(ms), i), h: H.Mines.seen(ms, open, ss)) -> H.Mines.seen(ms, open, Ts.Free(t, ss, Nat.mul(2n, i))):
  match ms le h:
    case Nil{} _ _: Unit{}
    case Con{H.Mine{+o, +n}, +rest} +le Tuple{e, Tuple{g, h}}:
      +j = {1n+len(rest) : Nat}
      (Equal.trans(Maybe<&2, H.Seen>, H.Seens.at(Ts.Free(t, ss, Nat.mul(2n, i)), Nat.mul(2n, j)), H.Seens.at(ss, Nat.mul(2n, j)), Some{H.Now.seen(n)}, seen.same(t, ss, i, j, lt, le), e),
        (g, mines.free(rest, open, t, ss, i, lt, K.le.trans(1n+len(rest), 2n+len(rest), i, L.le.up(1n, 1n+len(rest)), le), h)))

# Main.has
# --------

def Now.is_done(n: H.Now) -> Bool:
  match n:
    case H.Now.open{}: False{}
    case H.Now.local{}: True{}
    case H.Now.value{_}: True{}

def done.none(n: H.Now, +o: Pa.Offer, +g: Maybe<&2, Pr.Open>, d: {Now.is_done(n) == True{} : Bool}, h: {g == H.Now.offer(n, o) : Maybe<&2, Pr.Open>}) -> {g == None{} : Maybe<&2, Pr.Open>}:
  match n d h:
    case H.Now.open{} d _: K.ff({g == None{} : Maybe<&2, Pr.Open>}, d)
    case H.Now.local{} _ h: h
    case H.Now.value{_} _ h: h

def key.back(+n: Nat, +few: Gc.Le(1n+n, Ma.Open.most())) -> {U32.to_nat(U32.from_nat(1n+n)) == 1n+n : Nat}:
  Hf.nat.back(1n+n, Ft.fits.le(1n+n, 64, few))

# FACT: the last offer is over, and its slot stays
def has.kept(t: Pr.Talk, +o: Pa.Offer, +now: H.Now, +ms: List<&2, H.Mine>, +ss: H.Seens(), +m: T.Mem(), +n: T.Mem(), +d: {Now.is_done(now) == True{} : Bool}, +e: {Nt.Mem.get(n, 26n) == Nt.Wd.num{1n+len(ms)} : Nt.Wd}, h: H.Main.has(t, Con{H.Mine{o, now}, ms}, ss, m)) -> H.Main.has(t, ms, ss, n):
  match t h:
    case Pr.Talk{+got, _, _, _, +open, +work, _, _} Tuple{g, Tuple{Tuple{w, +few}, Tuple{_, Tuple{Tuple{_, Tuple{+no, seen}}, +below}}}}:
      +j = len(ms)
      (g, ((w, K.le.trans(j, 1n+j, Ma.Open.most(), L.le.up(1n, j), few)), (e, (seen, opens.less(open, j, key.back(j, few), done.none(now, o, Pr.Table.get(~Pr.Open, open, U32.from_nat(1n+j)), d, no), below)))))

# FACT: and its slot is free
def has.free(t: Pr.Talk, +o: Pa.Offer, +now: H.Now, +ms: List<&2, H.Mine>, +ss: H.Seens(), +m: T.Mem(), +n: T.Mem(), +b: Bool, +lt: {Nat.is_lt(Nat.mul(2n, 1n+len(ms)), Ts.Len(ss)) == b : Bool}, +d: {Now.is_done(now) == True{} : Bool}, +e: {Nt.Mem.get(n, 26n) == Nt.Wd.num{1n+len(ms)} : Nt.Wd}, h: H.Main.has(t, Con{H.Mine{o, now}, ms}, ss, m)) ->
  H.Main.has(t, ms, Ts.Free(b, ss, Nat.mul(2n, 1n+len(ms))), n):
  match t h:
    case Pr.Talk{+got, _, _, _, +open, +work, _, _} Tuple{g, Tuple{Tuple{w, +few}, Tuple{_, Tuple{Tuple{_, Tuple{+no, seen}}, +below}}}}:
      +j = len(ms)
      (Ts.got.free(got, Nil{}, b, ss, Nat.mul(2n, 1n+j), lt, g), ((w, K.le.trans(j, 1n+j, Ma.Open.most(), L.le.up(1n, j), few)), (e, (mines.free(ms, open, b, ss, 1n+j, lt, K.le.refl(1n+j), seen),
        opens.less(open, j, key.back(j, few), done.none(now, o, Pr.Table.get(~Pr.Open, open, U32.from_nat(1n+j)), d, no), below)))))

# FACT: the slot of the next ticket is free
def has.next(t: Pr.Talk, +ms: List<&2, H.Mine>, +ss: H.Seens(), +m: T.Mem(), +n: T.Mem(), +b: Bool, +lt: {Nat.is_lt(Nat.mul(2n, 1n+len(ms)), Ts.Len(ss)) == b : Bool}, +e: {Nt.Mem.get(n, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}, h: H.Main.has(t, ms, ss, m)) -> H.Main.has(t, ms, Ts.Free(b, ss, Nat.mul(2n, 1n+len(ms))), n):
  match t h:
    case Pr.Talk{+got, _, _, _, +open, _, _, _} Tuple{g, Tuple{w, Tuple{k, Tuple{seen, below}}}}:
      +j = len(ms)
      (Ts.got.free(got, Nil{}, b, ss, Nat.mul(2n, 1n+j), lt, g), (w, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{1n+j}, e, k), (mines.free(ms, open, b, ss, 1n+j, lt, K.le.refl(1n+j), seen), below))))
