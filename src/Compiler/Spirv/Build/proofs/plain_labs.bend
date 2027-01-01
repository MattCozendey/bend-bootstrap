# SPIR-V Build: plain-code programs have fewer than 2^24 labels
# =============================================================
#
# Proves Lk.Labels.fit(Lk.Labels.of(all_bs, Lk.Labels.new())) == True{} for any
# plain-code book ds with Pg.Form.size.defs(ds) <= U32.to_nat(66977791), abstracting
# Rt.Layout and Rp.Start.regs() so no checker evaluates large runtime addresses.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Ta
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as H
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Code/impl.bend as Cd0
import ../../../Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as L
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../Face/impl.bend as Fc
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/plain.bend as Pl
import ../../../Flat/proofs/plain_each.bend as Pe
import ../../../Flat/proofs/few_names.bend as N
import ../../../Flat/proofs/few_emit.bend as E
import ../../../Flat/proofs/few_select.bend as S
import ../../../Flat/proofs/few_flat.bend as F
import ../../../Flat/proofs/few_code.bend as C
import ../../../Flat/proofs/few_defs.bend as D
import ../../../Flat/proofs/few_naive.bend as R
import ../../../Flat/proofs/few_terms.bend as T
import ../../../Flat/proofs/few_sums.bend as M
import ../../../Flat/proofs/whole_plain.bend as Who
import ../../../Select/impl.bend as Sl
import ../../../Select/proofs/spec.bend as Ss
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rp
import ../../../Runtime/proofs/gc_num.bend as Gn
import ../../../Build/impl.bend as Bd
import ../../../Build/program.bend as Bp
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ./status.bend as St
import ./walk_ends.bend as We
import ./rt_labs.bend as Rl

# Labels invariant via missing-key potential
# ------------------------------------------

def Labels.num(ls: Lk.Labels) -> U32:
  match ls:
    case Lk.Labels{_, n}:
      n

def Labels.len(ls: Lk.Labels) -> Nat:
  U32.to_nat(Labels.num(ls))

def Labels.fit.at(ls: Lk.Labels, lim: U32) -> Bool:
  match ls:
    case Lk.Labels{_, n}:
      U32.is_lt(n, lim)

def labels.fit.eq(ls: Lk.Labels) -> {Lk.Labels.fit(ls) == Labels.fit.at(ls, 16777216) : Bool}:
  match ls:
    case Lk.Labels{_, _}:
      {==}

# how many entries of xs are not yet in the label trie t
def Miss(xs: N.Keys(), +t: Nm.Trie<U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n), Miss(rest, t))

def pick.le1(b: Bool) -> {Nat.is_le(Bool.pick(Nat, b, 0n, 1n), 1n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def miss.le(xs: N.Keys(), +t: Nm.Trie<U32>) -> {Nat.is_le(Miss(xs, t), M.Len(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +b = Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t))
      L.le([Bool.pick(Nat, b, 0n, 1n), Miss(rest, t), M.Len(rest)], [L.F{L.V{0n}, L.C{1n}}, L.F{L.V{1n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}, (pick.le1(b), (miss.le(rest, t), {==})))

def pick.le(b: Bool) -> {Nat.is_le(0n, Bool.pick(Nat, b, 0n, 1n)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def miss.set.one(eq: Bool, +x: N.Key(), +k: N.Key(), +v: U32, +t: Nm.Trie<U32>,
  heq: {Sd.Name.is_eq(x, k) == eq : Bool}) ->
  {Nat.is_le(Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, Nm.Trie.set(U32, k, Some{v}, t))), 0n, 1n),
             Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n)) == True{} : Bool}:
  match eq:
    case True{}:
      %Np.name.eq(x, k, heq) :
        {Nat.is_le(Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, Nm.Trie.set(U32, _, Some{v}, t))), 0n, 1n),
                   Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n)) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, x, Nm.Trie.set(U32, x, Some{v}, t)), Some{v}, Np.get.same(U32, x, Some{v}, t)) :
        {Nat.is_le(Bool.pick(Nat, Maybe.is_some(&2, U32, _), 0n, 1n),
                   Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n)) == True{} : Bool}
      pick.le(Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)))
    case False{}:
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, x, Nm.Trie.set(U32, k, Some{v}, t)), Nm.Trie.get(U32, x, t), Np.get.other(U32, x, k, Some{v}, t, heq)) :
        {Nat.is_le(Bool.pick(Nat, Maybe.is_some(&2, U32, _), 0n, 1n),
                   Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n)) == True{} : Bool}
      K.le.refl(Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n))

def miss.set.le(xs: N.Keys(), +t: Nm.Trie<U32>, +k: N.Key(), +v: U32) ->
  {Nat.is_le(Miss(xs, Nm.Trie.set(U32, k, Some{v}, t)), Miss(xs, t)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +t2 = Nm.Trie.set(U32, k, Some{v}, t)
      L.le([Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t2)), 0n, 1n),
              Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n),
              Miss(rest, t2), Miss(rest, t)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{3n}}, (miss.set.one(Sd.Name.is_eq(x, k), x, k, v, t, {==}), (miss.set.le(rest, t, k, v), {==})))

def miss.set.if(eq: Bool, +x: N.Key(), +rest: N.Keys(), +t: Nm.Trie<U32>, +k: N.Key(), +v: U32,
  heq: {Sd.Name.is_eq(x, k) == eq : Bool},
  hin: {Bool.or(eq, N.has(rest, k)) == True{} : Bool},
  hnone: {Nm.Trie.get(U32, k, t) == None{} : Maybe<&2, U32>},
  ih: N.In(rest, k) -> {Nat.is_le(1n+Miss(rest, Nm.Trie.set(U32, k, Some{v}, t)), Miss(rest, t)) == True{} : Bool}) ->
  {Nat.is_le(1n+Miss(Con{x, rest}, Nm.Trie.set(U32, k, Some{v}, t)), Miss(Con{x, rest}, t)) == True{} : Bool}:
  match eq:
    case True{}:
      +ex = Np.name.eq(x, k, heq)
      %ex : {Nat.is_le(1n+Miss(Con{x, rest}, Nm.Trie.set(U32, _, Some{v}, t)), Miss(Con{x, rest}, t)) == True{} : Bool}
      +e1 = Np.get.same(U32, x, Some{v}, t)
      +e0 : {Nm.Trie.get(U32, x, t) == None{} : Maybe<&2, U32>} =
        (%Equal.sym(N.Key(), x, k, ex) : {Nm.Trie.get(U32, _, t) == None{} : Maybe<&2, U32>}; hnone)
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, x, Nm.Trie.set(U32, x, Some{v}, t)), Some{v}, e1) :
        {Nat.is_le(1n+Nat.add(Bool.pick(Nat, Maybe.is_some(&2, U32, _), 0n, 1n), Miss(rest, Nm.Trie.set(U32, x, Some{v}, t))),
                   Nat.add(Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n), Miss(rest, t))) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, x, t), None{}, e0) :
        {Nat.is_le(1n+Miss(rest, Nm.Trie.set(U32, x, Some{v}, t)),
                   Nat.add(Bool.pick(Nat, Maybe.is_some(&2, U32, _), 0n, 1n), Miss(rest, t))) == True{} : Bool}
      miss.set.le(rest, t, x, v)
    case False{}:
      +t2 = Nm.Trie.set(U32, k, Some{v}, t)
      +h1 = miss.set.one(False{}, x, k, v, t, heq)
      +h2 = ih(hin)
      L.le([Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t2)), 0n, 1n),
              Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n),
              Miss(rest, t2), Miss(rest, t)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.V{1n}, L.V{3n}}, (h1, (h2, {==})))

def miss.set(xs: N.Keys(), +t: Nm.Trie<U32>, +k: N.Key(), +v: U32,
  hin: N.In(xs, k), +hnone: {Nm.Trie.get(U32, k, t) == None{} : Maybe<&2, U32>}) ->
  {Nat.is_le(1n+Miss(xs, Nm.Trie.set(U32, k, Some{v}, t)), Miss(xs, t)) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({Nat.is_le(1n, 0n) == True{} : Bool}, hin)
    case Con{+x, +rest}:
      miss.set.if(Sd.Name.is_eq(x, k), x, rest, t, k, v, {==}, hin, hnone, h => miss.set(rest, t, k, v, h, hnone))

# labels invariant: n + Miss(xs, t) <= bound (with bound < 2^24)
def Inv(xs: N.Keys(), bound: Nat, ls: Lk.Labels) -> Data:
  match ls:
    case Lk.Labels{t, n}:
      {Nat.is_le(Nat.add(U32.to_nat(n), Miss(xs, t)), bound) == True{} : Bool}

def u32.lt.of(+a: U32, +b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Ta.lt.to(a, b)) : {_ == True{} : Bool}
  h

def labels.add.inv(old: Maybe<&2, U32>, +xs: N.Keys(), +bound: Nat, +lim: U32, +k: N.Key(), +t: Nm.Trie<U32>, +n: U32,
  eold: {Nm.Trie.get(U32, k, t) == old : Maybe<&2, U32>},
  hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  hin: N.In(xs, k),
  +hinv: {Nat.is_le(Nat.add(U32.to_nat(n), Miss(xs, t)), bound) == True{} : Bool}) ->
  Inv(xs, bound, Lk.Labels.add(old, k, t, n)):
  match old eold:
    case Some{_} _:
      hinv
    case None{} enone:
      +hn_lt : {Nat.is_lt(U32.to_nat(n), U32.to_nat(lim)) == True{} : Bool} =
        K.le.lt(U32.to_nat(n), U32.to_nat(lim),
          L.le([U32.to_nat(n), Miss(xs, t), bound, U32.to_nat(lim)], [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}},
             L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, (hinv, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
      +einc = Ta.inc.to(n, lim, u32.lt.of(n, lim, hn_lt))
      +t2 = Nm.Trie.set(U32, k, Some{n}, t)
      %Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc) :
        {Nat.is_le(Nat.add(_, Miss(xs, t2)), bound) == True{} : Bool}
      L.le([U32.to_nat(n), Miss(xs, t2), Miss(xs, t), bound], [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}},
         L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{3n}, (miss.set(xs, t, k, n, hin, enone), (hinv, {==})))

def labels.with.inv(+xs: N.Keys(), +bound: Nat, +lim: U32, ls: Lk.Labels, +k: N.Key(),
  hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  hin: N.In(xs, k), hinv: Inv(xs, bound, ls)) -> Inv(xs, bound, Lk.Labels.with(ls, k)):
  match ls hinv:
    case Lk.Labels{+t, +n} h:
      labels.add.inv(Nm.Trie.get(U32, k, t), xs, bound, lim, k, t, n, {==}, hlim, hin, h)

# Words and Bodies only naming labels in xs
# -----------------------------------------

def W32.only(w: Cd.Word32, +xs: N.Keys()) -> Data:
  match w:
    case Cd.Word32.label{+k}:
      N.In(xs, k)
    case Cd.Word32.high{+k, _}:
      N.In(xs, k)
    case _:
      Unit

def Ws.only(ws: List<&2, Cd.Word32>, +xs: N.Keys()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{w, rest}:
      K.P2(W32.only(w, xs), Ws.only(rest, xs))

def Body.only(b: Cd.Body, +xs: N.Keys()) -> Data:
  match b:
    case Cd.Body{_, _, _, ws}:
      Ws.only(ws, xs)

def Bodies.only(bs: List<&2, Cd.Body>, +xs: N.Keys()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Body.only(b, xs), Bodies.only(rest, xs))

def labels.words.inv(ws: List<&2, Cd.Word32>, +ls: Lk.Labels, +xs: N.Keys(), +bound: Nat, +lim: U32,
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  honly: Ws.only(ws, xs), hinv: Inv(xs, bound, ls)) -> Inv(xs, bound, Lk.Labels.words(ws, ls)):
  match ws honly:
    case Nil{} _:
      hinv
    case Con{Cd.Word32.label{+k}, +rest} Tuple{hk, hr}:
      labels.words.inv(rest, Lk.Labels.with(ls, k), xs, bound, lim, hlim, hr, labels.with.inv(xs, bound, lim, ls, k, hlim, hk, hinv))
    case Con{Cd.Word32.high{+k, _}, +rest} Tuple{hk, hr}:
      labels.words.inv(rest, Lk.Labels.with(ls, k), xs, bound, lim, hlim, hr, labels.with.inv(xs, bound, lim, ls, k, hlim, hk, hinv))
    case Con{Cd.Word32.k{_}, +rest} Tuple{_, hr}:
      labels.words.inv(rest, ls, xs, bound, lim, hlim, hr, hinv)
    case Con{Cd.Word32.fn{_}, +rest} Tuple{_, hr}:
      labels.words.inv(rest, ls, xs, bound, lim, hlim, hr, hinv)

def labels.of.inv(bs: List<&2, Cd.Body>, +ls: Lk.Labels, +xs: N.Keys(), +bound: Nat, +lim: U32,
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  honly: Bodies.only(bs, xs), hinv: Inv(xs, bound, ls)) -> Inv(xs, bound, Lk.Labels.of(bs, ls)):
  match bs honly:
    case Nil{} _:
      hinv
    case Con{Cd.Body{_, _, _, +ws}, +rest} Tuple{hw, hr}:
      labels.of.inv(rest, Lk.Labels.words(ws, ls), xs, bound, lim, hlim, hr, labels.words.inv(ws, ls, xs, bound, lim, hlim, hw, hinv))

def inv.done(xs: N.Keys(), +bound: Nat, ls: Lk.Labels, hinv: Inv(xs, bound, ls)) ->
  {Nat.is_le(Labels.len(ls), bound) == True{} : Bool}:
  match ls hinv:
    case Lk.Labels{+t, +n} h:
      L.le([U32.to_nat(n), Miss(xs, t), bound], [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], L.V{0n}, L.V{2n}, (h, {==}))

def inv.init(+xs: N.Keys(), +bound: Nat, ls: Lk.Labels,
  hle: {Nat.is_le(Nat.add(Labels.len(ls), M.Len(xs)), bound) == True{} : Bool}) -> Inv(xs, bound, ls):
  match ls hle:
    case Lk.Labels{+t, +n} h:
      L.le([U32.to_nat(n), Miss(xs, t), M.Len(xs), bound], [L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}], L.P{L.V{0n}, L.V{1n}}, L.V{3n}, (miss.le(xs, t), (h, {==})))

# Step lemma: bodies naming only labels in xs raise Labels.len by at most Len(xs)
def labels.of.only(+bs: List<&2, Cd.Body>, +ls: Lk.Labels, +xs: N.Keys(), +bound: Nat, +lim: U32,
  hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  honly: Bodies.only(bs, xs),
  hle: {Nat.is_le(Nat.add(Labels.len(ls), M.Len(xs)), bound) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.of(bs, ls)), bound) == True{} : Bool}:
  inv.done(xs, bound, Lk.Labels.of(bs, ls), labels.of.inv(bs, ls, xs, bound, lim, hlim, honly, inv.init(xs, bound, ls, hle)))

# Raw label-occurrence count (for boot, turn, runtime, start)
# -----------------------------------------------------------

def W32.labs(w: Cd.Word32) -> Nat:
  match w:
    case Cd.Word32.label{_}:
      1n
    case Cd.Word32.high{_, _}:
      1n
    case _:
      0n

def Ws.labs(ws: List<&2, Cd.Word32>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{w, rest}:
      Nat.add(W32.labs(w), Ws.labs(rest))

def Bodies.labs(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Nat.add(Ws.labs(ws), Bodies.labs(rest))

def labels.add.one(old: Maybe<&2, U32>, +k: N.Key(), +t: Nm.Trie<U32>, +n: U32, +lim: U32,
  hlt: {Nat.is_lt(U32.to_nat(n), U32.to_nat(lim)) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.add(old, k, t, n)), 1n+U32.to_nat(n)) == True{} : Bool}:
  match old:
    case Some{_}:
      K.le.succ(U32.to_nat(n), U32.to_nat(n), K.le.refl(U32.to_nat(n)))
    case None{}:
      %Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), Ta.inc.to(n, lim, u32.lt.of(n, lim, hlt))) :
        {Nat.is_le(_, 1n+U32.to_nat(n)) == True{} : Bool}
      K.le.refl(1n+U32.to_nat(n))

def labels.with.one(ls: Lk.Labels, +k: N.Key(), +lim: U32,
  hlt: {Nat.is_lt(Labels.len(ls), U32.to_nat(lim)) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.with(ls, k)), 1n+Labels.len(ls)) == True{} : Bool}:
  match ls hlt:
    case Lk.Labels{+t, +n} h:
      labels.add.one(Nm.Trie.get(U32, k, t), k, t, n, lim, h)

def labels.words.count(ws: List<&2, Cd.Word32>, +ls: Lk.Labels, +bound: Nat, +lim: U32,
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(Labels.len(ls), Ws.labs(ws)), bound) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.words(ws, ls)), bound) == True{} : Bool}:
  match ws hle:
    case Nil{} h:
      L.le([Labels.len(ls), bound], [L.F{L.P{L.V{0n}, L.C{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (h, {==}))
    case Con{Cd.Word32.label{+k}, +rest} +h:
      +hlt = K.le.lt(Labels.len(ls), U32.to_nat(lim),
        L.le([Labels.len(ls), Ws.labs(rest), bound, U32.to_nat(lim)], [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}},
           L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
      labels.words.count(rest, Lk.Labels.with(ls, k), bound, lim, hlim,
        L.le([Labels.len(Lk.Labels.with(ls, k)), Labels.len(ls), Ws.labs(rest), bound], [L.F{L.V{0n}, L.P{L.C{1n}, L.V{1n}}},
           L.F{L.P{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}, L.V{3n}}], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, (labels.with.one(ls, k, lim, hlt), (h, {==}))))
    case Con{Cd.Word32.high{+k, _}, +rest} +h:
      +hlt = K.le.lt(Labels.len(ls), U32.to_nat(lim),
        L.le([Labels.len(ls), Ws.labs(rest), bound, U32.to_nat(lim)], [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}},
           L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
      labels.words.count(rest, Lk.Labels.with(ls, k), bound, lim, hlim,
        L.le([Labels.len(Lk.Labels.with(ls, k)), Labels.len(ls), Ws.labs(rest), bound], [L.F{L.V{0n}, L.P{L.C{1n}, L.V{1n}}},
           L.F{L.P{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}, L.V{3n}}], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, (labels.with.one(ls, k, lim, hlt), (h, {==}))))
    case Con{Cd.Word32.k{_}, +rest} h:
      labels.words.count(rest, ls, bound, lim, hlim, h)
    case Con{Cd.Word32.fn{_}, +rest} h:
      labels.words.count(rest, ls, bound, lim, hlim, h)

def labels.of.count(bs: List<&2, Cd.Body>, +ls: Lk.Labels, +bound: Nat, +lim: U32,
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(Labels.len(ls), Bodies.labs(bs)), bound) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.of(bs, ls)), bound) == True{} : Bool}:
  match bs hle:
    case Nil{} h:
      L.le([Labels.len(ls), bound], [L.F{L.P{L.V{0n}, L.C{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (h, {==}))
    case Con{Cd.Body{_, _, _, +ws}, +rest} +h:
      +b1 = Nat.add(Labels.len(ls), Ws.labs(ws))
      +hlim1 : {Nat.is_lt(b1, U32.to_nat(lim)) == True{} : Bool} =
        K.le.lt(b1, U32.to_nat(lim),
          L.le([Labels.len(ls), Ws.labs(ws), Bodies.labs(rest), bound, U32.to_nat(lim)], [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}},
             L.F{L.P{L.C{1n}, L.V{3n}}, L.V{4n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{4n}, (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
      +hw = labels.words.count(ws, ls, b1, lim, hlim1, K.le.refl(b1))
      labels.of.count(rest, Lk.Labels.words(ws, ls), bound, lim, hlim,
        L.le([Labels.len(Lk.Labels.words(ws, ls)), Labels.len(ls), Ws.labs(ws), Bodies.labs(rest), bound], [L.F{L.V{0n}, L.P{L.V{1n}, L.V{2n}}},
           L.F{L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, L.V{4n}}], L.P{L.V{0n}, L.V{3n}}, L.V{4n}, (hw, (h, {==}))))

def labels.of.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +ls: Lk.Labels) ->
  {Lk.Labels.of(List.append(&2, Cd.Body, xs, ys), ls) == Lk.Labels.of(ys, Lk.Labels.of(xs, ls)) : Lk.Labels}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      labels.of.app(rest, ys, Lk.Labels.words(ws, ls))

# SPIR-V Code preserves label membership (Ins.only -> Body.only)
# -----------------------------------------------------------------

def Ref.only(r: Cd.Ref, +xs: N.Keys()) -> Data:
  match r:
    case Cd.Ref.const{lo, hi}:
      K.P2(W32.only(lo, xs), W32.only(hi, xs))
    case _:
      Unit

def Mode.only(m: Cd.Mode, +xs: N.Keys()) -> Data:
  match m:
    case Cd.Mode{_, _, _, ks}:
      Ws.only(ks, xs)

def Instr.only(i: Cd.Instr, +xs: N.Keys()) -> Data:
  match i:
    case Cd.Instr{_, x, y, _, d}:
      K.P2(Ref.only(x, xs), K.P2(Ref.only(y, xs), W32.only(d, xs)))

def Instrs.only(ins: List<&2, Cd.Instr>, +xs: N.Keys()) -> Data:
  match ins:
    case Nil{}:
      Unit
    case Con{i, rest}:
      K.P2(Instr.only(i, xs), Instrs.only(rest, xs))

def Out.only(o: Cd.Out, +xs: N.Keys()) -> Data:
  match o:
    case Cd.Out{_, _, ins}:
      Instrs.only(ins, xs)

def Step.only(st: Cd.Step, +xs: N.Keys()) -> Data:
  match st:
    case Cd.Step.need{_, x, y}:
      K.P2(Ref.only(x, xs), Ref.only(y, xs))
    case Cd.Step.hit{_, x, y}:
      K.P2(Ref.only(x, xs), Ref.only(y, xs))

def Steps.only(ss: List<&2, Cd.Step>, +xs: N.Keys()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{st, rest}:
      K.P2(Step.only(st, xs), Steps.only(rest, xs))

def Calc.only(c: Cd.Calc, +xs: N.Keys()) -> Data:
  match c:
    case Cd.Calc{_, x, y}:
      K.P2(Ref.only(x, xs), Ref.only(y, xs))
    case Cd.Calc.two{_, x, y, _, z}:
      K.P2(Ref.only(x, xs), K.P2(Ref.only(y, xs), Ref.only(z, xs)))

def ws.app.only(a: List<&2, Cd.Word32>, -b: List<&2, Cd.Word32>, -xs: N.Keys(),
  ha: Ws.only(a, xs), hb: Ws.only(b, xs)) -> Ws.only(List.append(&2, Cd.Word32, a, b), xs):
  match a ha:
    case Nil{} _:
      hb
    case Con{_, +rest} Tuple{h1, hr}:
      (h1, ws.app.only(rest, b, xs, hr, hb))

def ws.rev.only(a: List<&2, Cd.Word32>, -acc: List<&2, Cd.Word32>, -xs: N.Keys(),
  ha: Ws.only(a, xs), hacc: Ws.only(acc, xs)) -> Ws.only(List.reverse.go(&2, Cd.Word32, a, acc), xs):
  match a ha:
    case Nil{} _:
      hacc
    case Con{+w, +rest} Tuple{h1, hr}:
      ws.rev.only(rest, Con{w, acc}, xs, hr, (h1, hacc))

def ref.mode.only(r: Cd.Ref, +at: U32, -xs: N.Keys(), h: Ref.only(r, xs)) -> Mode.only(Cd.Ref.mode(r, at), xs):
  match r h:
    case Cd.Ref.local{_} _:
      Unit{}
    case Cd.Ref.const{_, _} Tuple{h1, h2}:
      (h1, (h2, Unit{}))
    case Cd.Ref.cell{_, _} _:
      Unit{}
    case Cd.Ref.reg{_} _:
      Unit{}
    case Cd.Ref.any{} _:
      Unit{}

def mode.words.only(m: Cd.Mode, -r: List<&2, Cd.Word32>, -xs: N.Keys(),
  hm: Mode.only(m, xs), hr: Ws.only(r, xs)) -> Ws.only(Cd.Mode.words(m, r), xs):
  match m hm:
    case Cd.Mode{_, _, _, +ks} hk:
      ws.app.only(ks, r, xs, hk, hr)

def modes.instr.only(x: Cd.Mode, y: Cd.Mode, +o: U32, +e: U32, -d: Cd.Word32, -r: List<&2, Cd.Word32>, -xs: N.Keys(),
  hd: W32.only(d, xs), hr: Ws.only(r, xs)) -> Ws.only(Cd.Modes.instr(x, y, o, e, d, r), xs):
  match x y:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      (Unit{}, (Unit{}, (Unit{}, (hd, hr))))

def instrs.words.only(ins: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, -xs: N.Keys(),
  hi: Instrs.only(ins, xs), hk: Ws.only(ks, xs)) -> Ws.only(Cd.Instrs.words(ins, at, ks), xs):
  match ins hi:
    case Nil{} _:
      ws.rev.only(ks, Nil{}, xs, hk, Unit{})
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest} Tuple{Tuple{hx, Tuple{hy, hd}}, hr}:
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +mw = Cd.Mode.words(m, Cd.Mode.words(l, Nil{}))
      +hmw = mode.words.only(m, Cd.Mode.words(l, Nil{}), xs, ref.mode.only(x, at, xs, hx),
        mode.words.only(l, Nil{}, xs, ref.mode.only(y, a2, xs, hy), Unit{}))
      modes.instr.only(m, l, Ma.Op.number(o), e, d,
        Cd.Instrs.words(rest, U32.sub(U32.add(a2, Cd.Mode.size(l)), 4), List.reverse.go(&2, Cd.Word32, mw, ks)), xs,
        hd, instrs.words.only(rest, U32.sub(U32.add(a2, Cd.Mode.size(l)), 4), List.reverse.go(&2, Cd.Word32, mw, ks), xs, hr,
          ws.rev.only(mw, ks, xs, hmw, hk)))

def out.body.only(o: Cd.Out, +f: Nt.Fn, +k: Nat, -xs: N.Keys(), h: Out.only(o, xs)) -> Body.only(Cd.Out.body(o, f, k), xs):
  match o h:
    case Cd.Out{+n, _, +ins} hi:
      (Unit{}, instrs.words.only(ins, U32.shln(n, 2n), Nil{}, xs, hi, Unit{}))

# Native -> SPIR-V Out label preservation
# ---------------------------------------

def ptr.high.only(t: Nt.Cell, +d: Bool, +u: Bool, -xs: N.Keys(), h: E.Cell.only(t, xs)) -> W32.only(Cd.Ptr.high(t, d, u), xs):
  match t h:
    case Nt.Cell.ctor{_, _} hk:
      hk
    case Nt.Cell.pair{_} _:
      Unit{}
    case Nt.Cell.con{} _:
      Unit{}
    case Nt.Cell.fun{} _:
      Unit{}
    case Nt.Cell.exp{} _:
      Unit{}
    case Nt.Cell.frame{} _:
      Unit{}

def wd.ref.only(w: Nt.Wd, -xs: N.Keys(), h: E.Wd.only(w, xs)) -> Ref.only(Cd.Wd.ref(w), xs):
  match w h:
    case Nt.Wd.ptr{+t, +d, _, +u} ht:
      (Unit{}, ptr.high.only(t, d, u, xs, ht))
    case Nt.Wd.ctor{_} hk:
      (Unit{}, hk)
    case Nt.Wd.odd{_} hk:
      (Unit{}, hk)
    case Nt.Wd.lab{_} hk:
      (hk, Unit{})
    case Nt.Wd.rfl{} _:
      (Unit{}, Unit{})
    case Nt.Wd.opq{} _:
      (Unit{}, Unit{})
    case Nt.Wd.nil{} _:
      (Unit{}, Unit{})
    case Nt.Wd.nat{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.word{_, _} _:
      (Unit{}, Unit{})
    case Nt.Wd.u32{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.fun{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.exp{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.none{} _:
      (Unit{}, Unit{})
    case Nt.Wd.hdr{_, _} _:
      (Unit{}, Unit{})
    case Nt.Wd.fwd{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.adr{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.num{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.slot{_, _} _:
      (Unit{}, Unit{})
    case Nt.Wd.arr{_, _, _, _} _:
      (Unit{}, Unit{})
    case Nt.Wd.flat{_, _} _:
      (Unit{}, Unit{})
    case Nt.Wd.raw{_} _:
      (Unit{}, Unit{})

def out.ins.only(o: Cd.Out, -i: Cd.Instr, -xs: N.Keys(), hi: Instr.only(i, xs), ho: Out.only(o, xs)) -> Out.only(Cd.Out.ins(o, i), xs):
  match o ho:
    case Cd.Out{_, _, _} h:
      (hi, h)

def out.uses.only(o: Cd.Out, +d: Nat, -xs: N.Keys(), ho: Out.only(o, xs)) -> Out.only(Cd.Out.uses(o, d), xs):
  match o ho:
    case Cd.Out{_, _, _} h:
      h

def put.only(+o: Ma.Op, -x: Cd.Ref, -y: Cd.Ref, +d: Nat, +r: Cd.Out, -xs: N.Keys(),
  hx: Ref.only(x, xs), hy: Ref.only(y, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Put(o, x, y, d, r), xs):
  out.ins.only(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, xs, (hx, (hy, Unit{})), hr)

def give.only(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, -xs: N.Keys(),
  hx: Ref.only(x, xs), hy: Ref.only(y, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Give(o, x, y, d, r), xs):
  out.uses.only(Cd.Put(o, x, y, d, r), d, xs, put.only(o, x, y, d, r, xs, hx, hy, hr))

def test.only(+o: Ma.Op, -x: Cd.Ref, -y: Cd.Ref, +k: U32, +r: Cd.Out, -xs: N.Keys(),
  hx: Ref.only(x, xs), hy: Ref.only(y, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Test(o, x, y, k, r), xs):
  out.ins.only(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)}, xs, (hx, (hy, Unit{})), hr)

def go.only(+k: U32, +r: Cd.Out, -xs: N.Keys(), hr: Out.only(r, xs)) -> Out.only(Cd.Go(k, r), xs):
  out.ins.only(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)}, xs, (Unit{}, (Unit{}, Unit{})), hr)

def last.only(+o: Ma.Op, -x: Cd.Ref, -y: Cd.Ref, +i: Nat, -d: Cd.Word32, +r: Cd.Out, -xs: N.Keys(),
  hx: Ref.only(x, xs), hy: Ref.only(y, xs), hd: W32.only(d, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Last(o, x, y, i, d, r), xs):
  out.ins.only(r, Cd.Instr{o, x, y, U32.from_nat(i), d}, xs, (hx, (hy, hd)), hr)

def steps.join.only(a: List<&2, Cd.Step>, -b: List<&2, Cd.Step>, -xs: N.Keys(),
  ha: Steps.only(a, xs), hb: Steps.only(b, xs)) -> Steps.only(Cd.Steps.join(a, b), xs):
  match a ha:
    case Nil{} _:
      hb
    case Con{_, +rest} Tuple{h1, hr}:
      (h1, steps.join.only(rest, b, xs, hr, hb))

def pick.steps.only(b: Bool, -a: List<&2, Cd.Step>, -c: List<&2, Cd.Step>, -xs: N.Keys(),
  ha: Steps.only(a, xs), hc: Steps.only(c, xs)) -> Steps.only(Bool.pick(List<&2, Cd.Step>, b, a, c), xs):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def pick.step.only(b: Bool, -a: Cd.Step, -c: Cd.Step, -xs: N.Keys(),
  ha: Step.only(a, xs), hc: Step.only(c, xs)) -> Step.only(Bool.pick(Cd.Step, b, a, c), xs):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def pick.out.only(b: Bool, -a: Cd.Out, -c: Cd.Out, -xs: N.Keys(),
  ha: Out.only(a, xs), hc: Out.only(c, xs)) -> Out.only(Bool.pick(Cd.Out, b, a, c), xs):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def special.is.only(s: Nt.Special, -x: Cd.Ref, -xs: N.Keys(), hx: Ref.only(x, xs)) -> Steps.only(Cd.Special.is(s, x), xs):
  match s:
    case Nt.Special.zero{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.succ{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.wnil{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.wcon{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.u32{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.none{}:
      Unit{}

def count.is.only(n: Nat, +x: Cd.Ref, -xs: N.Keys(), +hx: Ref.only(x, xs)) -> Steps.only(Cd.Count.is(n, x), xs):
  match n:
    case 0n:
      ((hx, (Unit{}, Unit{})), Unit{})
    case 1n++p:
      pick.steps.only(Nat.is_lt(p, 15n),
        [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}],
        Cd.Never(x), xs, ((hx, (Unit{}, Unit{})), Unit{}), ((hx, (Unit{}, Unit{})), Unit{}))

def fields.is.only(s: Nt.Special, +n: Nat, +x: Cd.Ref, -xs: N.Keys(), +hx: Ref.only(x, xs)) -> Steps.only(Cd.Fields.is(s, n, x), xs):
  match s:
    case Nt.Special.none{}:
      count.is.only(n, x, xs, hx)
    case Nt.Special.zero{}:
      (pick.step.only(Nat.is_eq(Cd.Special.count(Nt.Special.zero{}), n),
         Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}, xs,
         (hx, (Unit{}, Unit{})), (hx, (Unit{}, Unit{}))), count.is.only(n, x, xs, hx))
    case Nt.Special.succ{}:
      (pick.step.only(Nat.is_eq(Cd.Special.count(Nt.Special.succ{}), n),
         Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}, xs,
         (hx, (Unit{}, Unit{})), (hx, (Unit{}, Unit{}))), count.is.only(n, x, xs, hx))
    case Nt.Special.wnil{}:
      (pick.step.only(Nat.is_eq(Cd.Special.count(Nt.Special.wnil{}), n),
         Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}, xs,
         (hx, (Unit{}, Unit{})), (hx, (Unit{}, Unit{}))), count.is.only(n, x, xs, hx))
    case Nt.Special.wcon{}:
      (pick.step.only(Nat.is_eq(Cd.Special.count(Nt.Special.wcon{}), n),
         Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}, xs,
         (hx, (Unit{}, Unit{})), (hx, (Unit{}, Unit{}))), count.is.only(n, x, xs, hx))
    case Nt.Special.u32{}:
      (pick.step.only(Nat.is_eq(Cd.Special.count(Nt.Special.u32{}), n),
         Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}, xs,
         (hx, (Unit{}, Unit{})), (hx, (Unit{}, Unit{}))), count.is.only(n, x, xs, hx))

def cell.is.only(n: Nat, +k: N.Key(), +x: Cd.Ref, -xs: N.Keys(), hk: N.In(xs, k), +hx: Ref.only(x, xs)) -> Steps.only(Cd.Cell.is(n, k, x), xs):
  match n:
    case 0n:
      ((hx, (Unit{}, hk)), Unit{})
    case 1n++p:
      pick.steps.only(Nat.is_lt(p, 15n),
        [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}],
        Cd.Never(x), xs, ((hx, (Unit{}, hk)), Unit{}), ((hx, (Unit{}, Unit{})), Unit{}))

def rel.steps.only(r: Nt.Rel, -x: Cd.Ref, -y: Cd.Ref, -xs: N.Keys(),
  hx: Ref.only(x, xs), hy: Ref.only(y, xs)) -> Steps.only(Cd.Rel.steps(r, x, y), xs):
  match r:
    case Nt.Rel.eq{}:
      ((hx, hy), Unit{})
    case Nt.Rel.lt{}:
      ((hx, hy), Unit{})
    case Nt.Rel.bit{}:
      ((hx, (Unit{}, Unit{})), Unit{})

def test.steps.only(o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref, -xs: N.Keys(),
  ho: E.Test.only(o, xs), +hx: Ref.only(x, xs), +hy: Ref.only(y, xs)) -> Steps.only(Cd.Test.steps(o, x, y), xs):
  match o ho:
    case Nt.Test.eq{} _:
      ((hx, hy), Unit{})
    case Nt.Test.lt{} _:
      ((hx, hy), Unit{})
    case Nt.Test.is_ctor{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.ctor{+k} hk:
      steps.join.only(Cd.Special.is(Nt.Special.of(k), x), [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}], xs,
        special.is.only(Nt.Special.of(k), x, xs, hx), ((hx, (hk, Unit{})), Unit{}))
    case Nt.Test.count{+k, +n} _:
      fields.is.only(Nt.Special.of(k), n, x, xs, hx)
    case Nt.Test.exact{+k, +n} hk:
      +s = Nt.Special.of(k)
      steps.join.only(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{}),
        Cd.Cell.is(n, k, x), xs,
        pick.steps.only(Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{}, xs, special.is.only(s, x, xs, hx), Unit{}),
        cell.is.only(n, k, x, xs, hk, hx))
    case Nt.Test.is_pair{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.pair{_} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.live{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.fun{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.exp{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.is_lab{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.lab{_} hk:
      ((hx, (hk, Unit{})), Unit{})
    case Nt.Test.same{} _:
      ((hx, hy), Unit{})
    case Nt.Test.rfl{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.nil{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.con{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.none{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.small{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.bits{} _:
      ((hx, (Unit{}, Unit{})), ((hy, (Unit{}, Unit{})), Unit{}))
    case Nt.Test.num{_} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.rel{+r} _:
      rel.steps.only(r, x, y, xs, hx, hy)
    case Nt.Test.ptr{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.data{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.fwd{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.arr{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.unique{} _:
      ((hx, (Unit{}, Unit{})), Unit{})

def steps.put.only(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out, -xs: N.Keys(),
  hs: Steps.only(ss, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Steps.put(ss, h, k, r), xs):
  match ss hs:
    case Nil{} _:
      hr
    case Con{Cd.Step.need{+o, +x, +y}, +rest} Tuple{Tuple{hx, hy}, hrest}:
      test.only(o, x, y, k, Cd.Steps.put(rest, h, k, r), xs, hx, hy, steps.put.only(rest, h, k, r, xs, hrest, hr))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest} Tuple{Tuple{hx, hy}, hrest}:
      test.only(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r), xs, hx, hy, steps.put.only(rest, h, k, r, xs, hrest, hr))

def load.ref.only(ok: Bool, e: Nt.Exp, +i: Nat, +t: Nat, -xs: N.Keys()) ->
  Ref.only(Maybe.default(&2, Cd.Ref, Cd.Load.ref(ok, e, i), Cd.Ref.local{t}), xs):
  match ok e:
    case True{} Nt.Exp.loc{_}:
      Unit{}
    case True{} Nt.Exp.imm{_}:
      Unit{}
    case True{} Nt.Exp.reg{_}:
      Unit{}
    case True{} Nt.Exp.load{_, _}:
      Unit{}
    case True{} Nt.Exp.field{_, _, _}:
      Unit{}
    case True{} Nt.Exp.byte{_, _}:
      Unit{}
    case True{} Nt.Exp.op{_, _, _}:
      Unit{}
    case True{} Nt.Exp.if{_, _, _, _, _}:
      Unit{}
    case False{} _:
      Unit{}

def exp.ref.only(e: Nt.Exp, +ok: Bool, +t: Nat, -xs: N.Keys(), he: E.Exp.only(e, xs)) ->
  Ref.only(Cd.Exp.ref(e, ok, t), xs):
  match e he:
    case Nt.Exp.loc{_} _:
      Unit{}
    case Nt.Exp.imm{+w} hw:
      wd.ref.only(w, xs, hw)
    case Nt.Exp.reg{_} _:
      Unit{}
    case Nt.Exp.load{+x, +i} _:
      load.ref.only(ok && Nat.is_lt(i, 1000n), x, i, t, xs)
    case Nt.Exp.field{_, _, _} _:
      Unit{}
    case Nt.Exp.byte{_, _} _:
      Unit{}
    case Nt.Exp.op{_, _, _} _:
      Unit{}
    case Nt.Exp.if{_, _, _, _, _} _:
      Unit{}

def prim.calc.only(p: Nt.Prim, +x: Cd.Ref, +y: Cd.Ref, -xs: N.Keys(),
  +hx: Ref.only(x, xs), +hy: Ref.only(y, xs)) -> Calc.only(Cd.Prim.calc(p, x, y), xs):
  match p:
    case Nt.Prim.nat_add{}:
      (hx, hy)
    case Nt.Prim.nat_sub{}:
      (hx, hy)
    case Nt.Prim.nat_mul{}:
      (hx, hy)
    case Nt.Prim.nat_double{}:
      (hx, hx)
    case Nt.Prim.nat_pred{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.nat_div{}:
      (hx, hy)
    case Nt.Prim.nat_mod{}:
      (hx, hy)
    case Nt.Prim.u32_add{}:
      (hx, hy)
    case Nt.Prim.u32_sub{}:
      (hx, hy)
    case Nt.Prim.u32_mul{}:
      (hx, hy)
    case Nt.Prim.u32_div{}:
      (hx, hy)
    case Nt.Prim.u32_mod{}:
      (hx, hy)
    case Nt.Prim.u32_and{}:
      (hx, hy)
    case Nt.Prim.u32_or{}:
      (hx, hy)
    case Nt.Prim.u32_xor{}:
      (hx, hy)
    case Nt.Prim.u32_not{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_inc{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_shl{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_shr{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_shln{}:
      (hx, hy)
    case Nt.Prim.u32_shrn{}:
      (hx, hy)
    case Nt.Prim.u32_to_nat{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_count{_}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_from_nat{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_fit{_}:
      (hx, ((Unit{}, Unit{}), (Unit{}, Unit{})))
    case Nt.Prim.word_u32{_}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.word_nat{_}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_word{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.word_tail{_}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.f32{_}:
      (hx, hy)

def op.calc.only(o: Nt.Op, +x: Cd.Ref, +y: Cd.Ref, -xs: N.Keys(),
  +hx: Ref.only(x, xs), +hy: Ref.only(y, xs)) -> Calc.only(Cd.Op.calc(o, x, y), xs):
  match o:
    case Nt.Op.q1{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.succ{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.cons{}:
      (hx, hy)
    case Nt.Op.snoc{}:
      (hx, hy)
    case Nt.Op.to_u32{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.label{}:
      (hx, Unit{})
    case Nt.Op.build{}:
      (hx, hy)
    case Nt.Op.odd{}:
      (hx, Unit{})
    case Nt.Op.data{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.prim{+p}:
      prim.calc.only(p, x, y, xs, hx, hy)
    case Nt.Op.move{}:
      (hx, hy)
    case Nt.Op.adr{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.fwd{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.size{}:
      (hx, hy)
    case Nt.Op.plus{}:
      (hx, hy)
    case Nt.Op.minus{}:
      (hx, hy)
    case Nt.Op.at{}:
      (hx, hy)
    case Nt.Op.span{}:
      (hx, hy)
    case Nt.Op.add{}:
      (hx, hy)
    case Nt.Op.sub{}:
      (hx, hy)
    case Nt.Op.half{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.words{}:
      (hx, Unit{})
    case Nt.Op.slot{}:
      (hx, hy)
    case Nt.Op.left{}:
      (hx, Unit{})
    case Nt.Op.right{}:
      (hx, Unit{})
    case Nt.Op.from{}:
      (hx, Unit{})
    case Nt.Op.count{}:
      (hx, Unit{})
    case Nt.Op.arr{}:
      (hx, hy)
    case Nt.Op.num{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.mul{}:
      (hx, hy)
    case Nt.Op.u32_of_num{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.share{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.keep{}:
      (hx, hy)
    case Nt.Op.own{}:
      (hx, hy)
    case Nt.Op.fresh{}:
      (hx, (Unit{}, Unit{}))

def calc.put.only(c: Cd.Calc, +d: Nat, +r: Cd.Out, -xs: N.Keys(),
  hc: Calc.only(c, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Calc.put(c, d, r), xs):
  match c hc:
    case Cd.Calc{+o, +x, +y} Tuple{hx, hy}:
      give.only(o, x, y, d, r, xs, hx, hy, hr)
    case Cd.Calc.two{+o, +x, +y, +p, +z} Tuple{hx, Tuple{hy, hz}}:
      give.only(o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r), xs, hx, hy,
        give.only(p, Cd.Ref.local{d}, z, d, r, xs, Unit{}, hz, hr))

def special.field.only(s: Nt.Special, i: Nat, +x: Cd.Ref, -xs: N.Keys(), +hx: Ref.only(x, xs)) ->
  Calc.only(Cd.Special.field(s, i, x), xs):
  match s i:
    case Nt.Special.succ{} _:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.wcon{} 0n:
      (hx, Unit{})
    case Nt.Special.wcon{} 1n+_:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.zero{} _:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.wnil{} _:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.u32{} _:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.none{} _:
      (hx, (Unit{}, Unit{}))

def field.put.non(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hx: Ref.only(x, xs), hr: Out.only(r, xs)) ->
  Out.only(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r)))), xs):
  +cell = Cd.Load.put(x, i, d, r)
  +hcell = give.only(Ma.Op.load{}, x, Cd.Num(i), d, r, xs, hx, (Unit{}, Unit{}), hr)
  test.only(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell)), xs,
    hx, (Unit{}, Unit{}), calc.put.only(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell), xs,
      special.field.only(s0, i, x, xs, hx), go.only(Cd.Out.count(r), cell, xs, hcell)))

def field.put.only(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hx: Ref.only(x, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Field.put(s, i, x, d, r), xs):
  match s:
    case Nt.Special.none{}:
      give.only(Ma.Op.load{}, x, Cd.Num(i), d, r, xs, hx, (Unit{}, Unit{}), hr)
    case Nt.Special.zero{}:
      field.put.non(Nt.Special.zero{}, i, x, d, r, xs, hx, hr)
    case Nt.Special.succ{}:
      field.put.non(Nt.Special.succ{}, i, x, d, r, xs, hx, hr)
    case Nt.Special.wnil{}:
      field.put.non(Nt.Special.wnil{}, i, x, d, r, xs, hx, hr)
    case Nt.Special.wcon{}:
      field.put.non(Nt.Special.wcon{}, i, x, d, r, xs, hx, hr)
    case Nt.Special.u32{}:
      field.put.non(Nt.Special.u32{}, i, x, d, r, xs, hx, hr)

def exp.put.only(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  he: E.Exp.only(e, xs), +hr: Out.only(r, xs)) -> Out.only(Cd.Exp.put(e, d, t, r), xs):
  match e he:
    case Nt.Exp.loc{+i} _:
      give.only(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, xs, Unit{}, Unit{}, hr)
    case Nt.Exp.imm{+w} hw:
      give.only(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, xs, wd.ref.only(w, xs, hw), Unit{}, hr)
    case Nt.Exp.reg{+i} _:
      give.only(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, xs, Unit{}, Unit{}, hr)
    case Nt.Exp.load{+x, +i} +hx:
      +o1 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +o2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o1, Cd.Exp.put(x, t, t, o2)), xs,
        give.only(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, xs, exp.ref.only(Nt.Exp.load{x, i}, True{}, t, xs, hx), Unit{}, hr),
        pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o1, Cd.Exp.put(x, t, t, o2), xs,
          give.only(Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r, xs, exp.ref.only(x, False{}, t, xs, hx), (Unit{}, Unit{}), hr),
          exp.put.only(x, t, t, o2, xs, hx, give.only(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(i), d, r, xs, Unit{}, (Unit{}, Unit{}), hr))))
    case Nt.Exp.field{+k, +x, +i} Tuple{_, +hx}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ho = field.put.only(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, xs, exp.ref.only(x, False{}, t, xs, hx), hr)
      pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), xs, ho, exp.put.only(x, t, t, o, xs, hx, ho))
    case Nt.Exp.byte{+x, +y} hn:
      K.ff(Out.only(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r), xs), hn)
    case Nt.Exp.op{+op, +x, +y} Tuple{_, Tuple{+hx, +hy}}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +hq = calc.put.only(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r, xs,
        op.calc.only(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), xs, exp.ref.only(x, True{}, t, xs, hx), exp.ref.only(y, ok, u, xs, hy)), hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), xs, hq, exp.put.only(y, u, u, q, xs, hy, hq))
      pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), xs, hp, exp.put.only(x, t, t, p, xs, hx, hp))
    case Nt.Exp.if{+op, +x, +y, +a, +b} Tuple{hop, Tuple{+hx, Tuple{+hy, Tuple{ha, hb}}}}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +hm = exp.put.only(b, d, t, r, xs, hb, hr)
      +h = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m))
      +hh = exp.put.only(a, d, t, Cd.Go(Cd.Out.count(r), m), xs, ha, go.only(Cd.Out.count(r), m, xs, hm))
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hq = steps.put.only(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, xs,
        test.steps.only(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), xs, hop, exp.ref.only(x, True{}, t, xs, hx), exp.ref.only(y, ok, u, xs, hy)), hh)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), xs, hq, exp.put.only(y, u, u, q, xs, hy, hq))
      pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), xs, hp, exp.put.only(x, t, t, p, xs, hx, hp))

def exp.need.only(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  he: E.Exp.only(e, xs), +hr: Out.only(r, xs)) -> Out.only(Cd.Exp.need(e, ok, t, r), xs):
  pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), xs, hr, exp.put.only(e, t, t, r, xs, he, hr))

def args.one.only(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hx: E.Exp.only(x, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Args.one(one, x, i, t, r), xs):
  exp.need.only(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), xs, hx,
    put.only(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, xs, exp.ref.only(x, True{}, t, xs, hx), Unit{}, hr))

def args.two.only(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hx: E.Exp.only(x, xs), +hy: E.Exp.only(y, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Args.two(two, x, y, i, t, r), xs):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  exp.need.only(x, True{}, t, Cd.Exp.need(y, ok, u, o), xs, hx,
    exp.need.only(y, ok, u, o, xs, hy, put.only(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r, xs,
      exp.ref.only(x, True{}, t, xs, hx), exp.ref.only(y, ok, u, xs, hy), hr)))

def jump.put.only(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hf: W32.only(f, xs), hes: E.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Jump.put(es, f, i, t, r), xs):
  match es hes:
    case Nil{} _:
      last.only(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r, xs, Unit{}, Unit{}, hf, hr)
    case Con{+x, Nil{}} Tuple{+hx, _}:
      exp.need.only(x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r), xs, hx,
        last.only(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, xs, exp.ref.only(x, False{}, t, xs, hx), Unit{}, hf, hr))
    case Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      +u = Cd.Exp.next(x, False{}, t)
      +o = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      exp.need.only(x, False{}, t, Cd.Exp.need(y, False{}, u, o), xs, hx,
        exp.need.only(y, False{}, u, o, xs, hy,
          last.only(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, xs,
            exp.ref.only(x, False{}, t, xs, hx), exp.ref.only(y, False{}, u, xs, hy), hf, hr)))
    case Con{+x, Con{+y, Con{+z, +rest}}} Tuple{+hx, Tuple{+hy, hzr}}:
      args.two.only(Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r), xs, hx, hy,
        jump.put.only(Con{z, rest}, f, 2n+i, t, r, xs, hf, hzr, hr))

def goto.put.only(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hg: E.Exp.only(g, xs), +hn: W32.only(n, xs), hes: E.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Goto.put(es, g, n, i, t, r), xs):
  match es hes:
    case Nil{} _:
      exp.need.only(g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r), xs, hg,
        last.only(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r, xs, exp.ref.only(g, False{}, t, xs, hg), Unit{}, hn, hr))
    case Con{+y, Nil{}} Tuple{+hy, _}:
      +u = Cd.Exp.next(g, False{}, t)
      +o = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      exp.need.only(g, False{}, t, Cd.Exp.need(y, False{}, u, o), xs, hg,
        exp.need.only(y, False{}, u, o, xs, hy,
          last.only(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r, xs,
            exp.ref.only(g, False{}, t, xs, hg), exp.ref.only(y, False{}, u, xs, hy), hn, hr)))
    case Con{+x, Con{+y, Nil{}}} Tuple{+hx, hy}:
      args.one.only(Ma.Op.arg{}, x, i, t, Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r), xs, hx,
        goto.put.only(Con{y, Nil{}}, g, n, 1n+i, t, r, xs, hg, hn, hy, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}} Tuple{+hx, Tuple{+hy, hzr}}:
      args.two.only(Ma.Op.arg_two{}, x, y, i, t, Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r), xs, hx, hy,
        goto.put.only(Con{z, rest}, g, n, 2n+i, t, r, xs, hg, hn, hzr, hr))

def call.put.only(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hf: Ref.only(f, xs), hes: E.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Call.put(es, f, d, i, t, r), xs):
  match es hes:
    case Nil{} _:
      out.uses.only(Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d, xs,
        last.only(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r, xs, Unit{}, hf, Unit{}, hr))
    case Con{+x, Nil{}} Tuple{+hx, _}:
      +o = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d)
      exp.need.only(x, False{}, t, o, xs, hx,
        out.uses.only(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d, xs,
          last.only(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r, xs,
            exp.ref.only(x, False{}, t, xs, hx), hf, Unit{}, hr)))
    case Con{+x, Con{+y, Nil{}}} Tuple{+hx, hy}:
      args.one.only(Ma.Op.call_arg{}, x, i, t, Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r), xs, hx,
        call.put.only(Con{y, Nil{}}, f, d, 1n+i, t, r, xs, hf, hy, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}} Tuple{+hx, Tuple{+hy, hzr}}:
      args.two.only(Ma.Op.call_arg_two{}, x, y, i, t, Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r), xs, hx, hy,
        call.put.only(Con{z, rest}, f, d, 2n+i, t, r, xs, hf, hzr, hr))

def exps.need.only(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  hes: E.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Exps.need(es, t, r), xs):
  match es hes:
    case Nil{} _:
      hr
    case Con{+e, +rest} Tuple{he, hrest}:
      exp.need.only(e, False{}, t, Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r), xs, he,
        exps.need.only(rest, Cd.Exp.next(e, False{}, t), r, xs, hrest, hr))

def fields.put.only(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  hes: E.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Fields.put(es, i, t, r), xs):
  match es hes:
    case Nil{} _:
      hr
    case Con{+x, Nil{}} Tuple{hx, _}:
      put.only(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r, xs, exp.ref.only(x, False{}, t, xs, hx), Unit{}, hr)
    case Con{+x, Con{+y, +rest}} Tuple{+hx, Tuple{+hy, hrest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      put.only(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r), xs,
        exp.ref.only(x, False{}, t, xs, hx), exp.ref.only(y, False{}, u, xs, hy),
        fields.put.only(rest, 2n+i, v, r, xs, hrest, hr))

def cell.fields.two.other(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hx: E.Exp.only(x, xs), +hy: E.Exp.only(y, xs), hr: Out.only(r, xs)) ->
  Out.only(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r))), xs):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  exp.need.only(x, True{}, i, Cd.Exp.need(y, ok, u, o), xs, hx,
    exp.need.only(y, ok, u, o, xs, hy, put.only(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, xs,
      exp.ref.only(x, True{}, i, xs, hx), exp.ref.only(y, ok, u, xs, hy), hr)))

def cell.fields.only(ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, -xs: N.Keys(),
  hes: E.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Cell.fields(ty, es, i, r), xs):
  match ty es hes:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      +u = Cd.Exp.next(x, False{}, i)
      +o1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +o2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1)
      exp.need.only(x, False{}, i, Cd.Exp.need(y, True{}, u, o2), xs, hx,
        exp.need.only(y, True{}, u, o2, xs, hy,
          put.only(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1, xs, exp.ref.only(y, True{}, u, xs, hy), Unit{},
            put.only(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r, xs, Unit{}, exp.ref.only(x, False{}, i, xs, hx), hr))))
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      cell.fields.two.other(x, y, i, r, xs, hx, hy, hr)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      cell.fields.two.other(x, y, i, r, xs, hx, hy, hr)
    case Nt.Cell.ctor{_, _} Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      cell.fields.two.other(x, y, i, r, xs, hx, hy, hr)
    case Nt.Cell.con{} Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      cell.fields.two.other(x, y, i, r, xs, hx, hy, hr)
    case Nt.Cell.fun{} Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      cell.fields.two.other(x, y, i, r, xs, hx, hy, hr)
    case Nt.Cell.exp{} Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      cell.fields.two.other(x, y, i, r, xs, hx, hy, hr)
    case Nt.Cell.frame{} Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      cell.fields.two.other(x, y, i, r, xs, hx, hy, hr)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{} _:
      hr
    case Nt.Cell.pair{Bk.Quan.Q1{}} Nil{} _:
      hr
    case Nt.Cell.pair{Bk.Quan.Q2{}} Nil{} _:
      hr
    case Nt.Cell.ctor{_, _} Nil{} _:
      hr
    case Nt.Cell.con{} Nil{} _:
      hr
    case Nt.Cell.fun{} Nil{} _:
      hr
    case Nt.Cell.exp{} Nil{} _:
      hr
    case Nt.Cell.frame{} Nil{} _:
      hr
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Nil{}} +h:
      exps.need.only(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), xs, h, fields.put.only(Con{x, Nil{}}, 0n, i, r, xs, h, hr))
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Nil{}} +h:
      exps.need.only(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), xs, h, fields.put.only(Con{x, Nil{}}, 0n, i, r, xs, h, hr))
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Nil{}} +h:
      exps.need.only(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), xs, h, fields.put.only(Con{x, Nil{}}, 0n, i, r, xs, h, hr))
    case Nt.Cell.ctor{_, _} Con{+x, Nil{}} +h:
      exps.need.only(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), xs, h, fields.put.only(Con{x, Nil{}}, 0n, i, r, xs, h, hr))
    case Nt.Cell.con{} Con{+x, Nil{}} +h:
      exps.need.only(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), xs, h, fields.put.only(Con{x, Nil{}}, 0n, i, r, xs, h, hr))
    case Nt.Cell.fun{} Con{+x, Nil{}} +h:
      exps.need.only(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), xs, h, fields.put.only(Con{x, Nil{}}, 0n, i, r, xs, h, hr))
    case Nt.Cell.exp{} Con{+x, Nil{}} +h:
      exps.need.only(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), xs, h, fields.put.only(Con{x, Nil{}}, 0n, i, r, xs, h, hr))
    case Nt.Cell.frame{} Con{+x, Nil{}} +h:
      exps.need.only(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), xs, h, fields.put.only(Con{x, Nil{}}, 0n, i, r, xs, h, hr))
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Con{+z, +rest}}} +h:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      exps.need.only(es0, i, Cd.Fields.put(es0, 0n, i, r), xs, h, fields.put.only(es0, 0n, i, r, xs, h, hr))
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Con{+y, Con{+z, +rest}}} +h:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      exps.need.only(es0, i, Cd.Fields.put(es0, 0n, i, r), xs, h, fields.put.only(es0, 0n, i, r, xs, h, hr))
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Con{+y, Con{+z, +rest}}} +h:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      exps.need.only(es0, i, Cd.Fields.put(es0, 0n, i, r), xs, h, fields.put.only(es0, 0n, i, r, xs, h, hr))
    case Nt.Cell.ctor{_, _} Con{+x, Con{+y, Con{+z, +rest}}} +h:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      exps.need.only(es0, i, Cd.Fields.put(es0, 0n, i, r), xs, h, fields.put.only(es0, 0n, i, r, xs, h, hr))
    case Nt.Cell.con{} Con{+x, Con{+y, Con{+z, +rest}}} +h:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      exps.need.only(es0, i, Cd.Fields.put(es0, 0n, i, r), xs, h, fields.put.only(es0, 0n, i, r, xs, h, hr))
    case Nt.Cell.fun{} Con{+x, Con{+y, Con{+z, +rest}}} +h:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      exps.need.only(es0, i, Cd.Fields.put(es0, 0n, i, r), xs, h, fields.put.only(es0, 0n, i, r, xs, h, hr))
    case Nt.Cell.exp{} Con{+x, Con{+y, Con{+z, +rest}}} +h:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      exps.need.only(es0, i, Cd.Fields.put(es0, 0n, i, r), xs, h, fields.put.only(es0, 0n, i, r, xs, h, hr))
    case Nt.Cell.frame{} Con{+x, Con{+y, Con{+z, +rest}}} +h:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      exps.need.only(es0, i, Cd.Fields.put(es0, 0n, i, r), xs, h, fields.put.only(es0, 0n, i, r, xs, h, hr))

# a test of x and y, then h or m
def ask.only(+op: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +n: Nat, +m: Cd.Out, +h: Cd.Out, -xs: N.Keys(), hop: E.Test.only(op, xs),
  +rx: Ref.only(Cd.Exp.ref(x, True{}, n), xs), +ry: Ref.only(Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, n), Cd.Exp.next(x, True{}, n)), xs),
  px: @+o: Cd.Out -> Out.only(o, xs) -> Out.only(Cd.Exp.need(x, True{}, n, o), xs),
  py: @+o: Cd.Out -> Out.only(o, xs) -> Out.only(Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, n), Cd.Exp.next(x, True{}, n), o), xs), hh: Out.only(h, xs)) ->
  Out.only(Cd.Exp.need(x, True{}, n, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, n), Cd.Exp.next(x, True{}, n),
    Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, n), Cd.Exp.next(x, True{}, n))), Cd.Out.count(h), Cd.Out.count(m), h))), xs):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +ss = Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u))
  +st = Cd.Steps.put(ss, Cd.Out.count(h), Cd.Out.count(m), h)
  px(Cd.Exp.need(y, ok, u, st), py(st, steps.put.only(ss, Cd.Out.count(h), Cd.Out.count(m), h, xs, test.steps.only(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), xs, hop, rx, ry), hh)))

def ask.of(+op: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +n: Nat, +m: Cd.Out, +h: Cd.Out, -xs: N.Keys(), hop: E.Test.only(op, xs), +hx: E.Exp.only(x, xs), +hy: E.Exp.only(y, xs), hh: Out.only(h, xs)) ->
  Out.only(Cd.Exp.need(x, True{}, n, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, n), Cd.Exp.next(x, True{}, n),
    Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, n), Cd.Exp.next(x, True{}, n))), Cd.Out.count(h), Cd.Out.count(m), h))), xs):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  ask.only(op, x, y, n, m, h, xs, hop, exp.ref.only(x, True{}, n, xs, hx), exp.ref.only(y, ok, u, xs, hy),
    +o => ho => exp.need.only(x, True{}, n, o, xs, hx, ho), +o => ho => exp.need.only(y, ok, u, o, xs, hy, ho), hh)

def ins.code.only(c: Nt.Ins, +n: Nat, +r: Cd.Out, -xs: N.Keys(),
  hc: E.Ins.only(c, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Ins.code(c, n, r), xs):
  match c hc:
    case Nt.Ins.let{+e, +d} Tuple{he, hd}:
      exp.put.only(e, n, n, Cd.Ins.code(d, 1n+n, r), xs, he, ins.code.only(d, 1n+n, r, xs, hd, hr))
    case Nt.Ins.if{+op, +x, +y, +a, +b} Tuple{hop, Tuple{+hx, Tuple{+hy, Tuple{ha, hb}}}}:
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      ask.of(op, x, y, n, m, h, xs, hop, hx, hy, ins.code.only(a, n, m, xs, ha, ins.code.only(b, n, r, xs, hb, hr)))
    case Nt.Ins.cell{+ty, +es, +d} Tuple{hty, Tuple{hes, hd}}:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, Cd.Ins.code(d, 1n+n, r))
      cell.fields.only(ty, es, n, g, xs, hes,
        give.only(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, Cd.Ins.code(d, 1n+n, r), xs,
          (Unit{}, Unit{}), (Unit{}, ptr.high.only(ty, False{}, True{}, xs, hty)), ins.code.only(d, 1n+n, r, xs, hd, hr)))
    case Nt.Ins.call{+u, +es, +d} Tuple{hes, hd}:
      call.put.only(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, Cd.Ins.code(d, 1n+n, r), xs,
        (Unit{}, Unit{}), hes, ins.code.only(d, 1n+n, r, xs, hd, hr))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d} Tuple{hop, Tuple{+hx, Tuple{+hy, Tuple{ha, Tuple{hes, hd}}}}}:
      +q = Cd.Ins.code(d, 1n+n, r)
      +hq = ins.code.only(d, 1n+n, r, xs, hd, hr)
      +m0 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q))
      +hm0 = test.only(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q), xs,
        Unit{}, (Unit{}, Unit{}), put.only(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q, xs, (Unit{}, Unit{}), Unit{}, hq))
      +m = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, m0)
      +hm = call.put.only(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, m0, xs, (Unit{}, Unit{}), hes, hm0)
      +h = Cd.Exp.put(a, n, n, Cd.Go(Cd.Out.count(q), m))
      +hh = exp.put.only(a, n, n, Cd.Go(Cd.Out.count(q), m), xs, ha, go.only(Cd.Out.count(q), m, xs, hm))
      ask.of(op, x, y, n, m, h, xs, hop, hx, hy, hh)
    case Nt.Ins.store{+a, +i, +e, +d} hn:
      K.ff(Out.only(Cd.Ins.code(Nt.Ins.store{a, i, e, d}, n, r), xs), hn)
    case Nt.Ins.set{+i, +e, +d} hn:
      K.ff(Out.only(Cd.Ins.code(Nt.Ins.set{i, e, d}, n, r), xs), hn)
    case Nt.Ins.put{+a, +x, +e, +d} hn:
      K.ff(Out.only(Cd.Ins.code(Nt.Ins.put{a, x, e, d}, n, r), xs), hn)
    case Nt.Ins.grow{+e, +d} hn:
      K.ff(Out.only(Cd.Ins.code(Nt.Ins.grow{e, d}, n, r), xs), hn)
    case Nt.Ins.flat_get{+e, +d} hn:
      K.ff(Out.only(Cd.Ins.code(Nt.Ins.flat_get{e, d}, n, r), xs), hn)
    case Nt.Ins.flat_set{+a, +e, +d} hn:
      K.ff(Out.only(Cd.Ins.code(Nt.Ins.flat_set{a, e, d}, n, r), xs), hn)
    case Nt.Ins.flat_grow{+e, +d} hn:
      K.ff(Out.only(Cd.Ins.code(Nt.Ins.flat_grow{e, d}, n, r), xs), hn)
    case Nt.Ins.jump{+f, +es} Tuple{_, hes}:
      jump.put.only(es, Cd.Word32.fn{f}, 0n, n, r, xs, Unit{}, hes, hr)
    case Nt.Ins.goto{+e, +es} Tuple{he, hes}:
      goto.put.only(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, xs, he, Unit{}, hes, hr)
    case Nt.Ins.ret{+e} +he:
      exp.need.only(e, True{}, n, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r), xs, he,
        put.only(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r, xs, exp.ref.only(e, True{}, n, xs, he), Unit{}, hr))
    case Nt.Ins.trap{} _:
      out.ins.only(r, Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, xs, (Unit{}, (Unit{}, Unit{})), hr)

# A function of plain code, and its test for room
# -----------------------------------------------

def fun.of.only(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, -xs: N.Keys(), h: E.Ins.only(c, xs)) -> Body.only(Cd.Fun.body(Sl.Fun.of(m, f, n, c)), xs):
  match m:
    case 0n:
      out.body.only(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), f, n, xs, ins.code.only(c, n, Cd.Out{0, n, Nil{}}, xs, h, Unit{}))
    case 1n+(+p):
      +ls = {[Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}] : List<&2, Nt.Exp>}
      +a = {Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, ls)} : Nt.Ins}
      +x = {Nt.Exp.reg{Nt.Reg.lim()} : Nt.Exp}
      +y = {Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+p}}} : Nt.Exp}
      +r = {Cd.Out{0, n, Nil{}} : Cd.Out}
      +m0 = Cd.Ins.code(c, n, r)
      +h0 = Cd.Ins.code(a, n, m0)
      out.body.only(Cd.Ins.code(Nt.Ins.if{Nt.Test.lt{}, x, y, a, c}, n, r), f, n, xs,
        ask.only(Nt.Test.lt{}, x, y, n, m0, h0, xs, Unit{}, Unit{}, Unit{}, +o => ho => ho,
          +o => ho => calc.put.only(Cd.Op.calc(Nt.Op.plus{}, Cd.Exp.ref(Nt.Exp.reg{Nt.Reg.hp()}, True{}, n), Cd.Exp.ref(Nt.Exp.imm{Nt.Wd.num{1n+p}}, True{}, n)), n, o, xs, (Unit{}, (Unit{}, Unit{})), ho),
          ins.code.only(a, n, m0, xs, (Unit{}, S.locs(n, 0n, ls, xs, (Unit{}, (Unit{}, Unit{})))), ins.code.only(c, n, r, xs, h, Unit{}))))

def blocks.only(bs: List<&2, Fl.Block>, -xs: N.Keys(), h: S.Blocks.only(bs, xs)) ->
  Bodies.only(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), xs):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest} Tuple{h1, hr}:
      (S.block(g => Body.only(Cd.Fun.body(g), xs), f, w, n, c, xs, h1, m => +j => +i => hi => fun.of.only(m, f, j, i, xs, hi)), blocks.only(rest, xs, hr))

# Plain sides of a def: label keys and bounds
# -------------------------------------------

def Quans() -> N.Keys():
  [Cd0.Name.quan(True{}), Cd0.Name.quan(False{})]

def Names(+v: Bk.Term) -> N.Keys():
  Con{Cd0.Name.quan(True{}), Con{Cd0.Name.quan(False{}), M.Term.names(v, Nil{})}}

def names.quans(+v: Bk.Term) -> S.Quans(Names(v)):
  Tuple{{==}, {==}}

def names.only(+v: Bk.Term) -> T.Term.only(v, Names(v)):
  +xs = M.Term.names(v, Nil{})
  +q1 = Cd0.Name.quan(True{})
  +q2 = Cd0.Name.quan(False{})
  K.p2.fst(T.Term.only(v, Names(v)), N.Sub(Nil{}, Names(v)), M.only(v, Nil{}, Names(v), N.sub.more(xs, q1, Con{q2, xs}, N.sub.more(xs, q2, xs, N.sub.refl(xs)))))

def out.code(o: Nv.Out, -ds: List<&2, Nv.Pend>, -xs: N.Keys(), -cap: Nat, h: R.Res(o, ds, xs, cap)) -> R.Good(Nv.Out.code(o), xs, Nat.add(R.Wait(ds), cap)):
  match o:
    case Nv.Out{_, _, _, _, _}:
      (i, _) = h
      i

def Body(+sg: Nm.Trie<Nv.Sig>, +k: N.Key(), +v: Bk.Term, +ds: List<&2, Nv.Pend>) -> Cd0.Code:
  Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds))

def body.only(+sg: Nm.Trie<Nv.Sig>, +k: N.Key(), +v: Bk.Term, +ds: List<&2, Nv.Pend>) -> F.Code.only(Body(sg, k, v, ds), Names(v)):
  +c = Body(sg, k, v, ds)
  +f = F.Code.funs(c)
  +b = out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds), ds, Names(v), T.Cap(v), T.term(sg, v, Nil{}, Some{k}, None{}, ds, Names(v), names.quans(v), names.only(v)))
  K.p2.fst(F.Code.only(c, Names(v)), {Nat.is_le(1n+Nat.add(f, f), Nat.add(R.Wait(ds), T.Cap(v))) == True{} : Bool}, b)

def code.only.with(fd: Bool, +c: Cd0.Code, +xs: N.Keys(), h: F.Code.only(c, xs)) -> F.Code.only(Who.Code.with(fd, c), xs):
  match fd:
    case True{}:
      Who.code.only.whole(c, xs, h)
    case False{}:
      h

def def.code.with(fd: Bool, +sg: Nm.Trie<Nv.Sig>, +d: Bk.Def) ->
  {Bd.Def.code(fd, sg, d) == Who.Def.with(fd, Nv.Def.code(sg, d)) : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def Side.keys.of(takes: Bool, s: Nt.Side, +v: Bk.Term) -> N.Keys():
  match takes s:
    case True{} Nt.Side.call{}:
      Quans()
    case True{} Nt.Side.value{}:
      Quans()
    case True{} Nt.Side.tree{}:
      Names(v)
    case False{} Nt.Side.call{}:
      Names(v)
    case False{} Nt.Side.value{}:
      Quans()
    case False{} Nt.Side.tree{}:
      Nil{}

def Side.keys(s: Nt.Side, d: Bk.Def) -> N.Keys():
  match d:
    case Bk.Def{_, _, +v, _}:
      Side.keys.of(Nv.Term.is_fun(v), s, v)

def def.with.fun(fd: Bool, +k: N.Key(), +dead: Bool, +c0: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.fun{k, dead, Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], c0}}) ==
   Cd0.Def.fun{k, dead, Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def fun.side.only(s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +k: N.Key(), +v: Bk.Term, +g: Nat) ->
  S.Blocks.only(Pl.Side.blocks(s, ns, ds, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v))), Side.keys.of(True{}, s, v)):
  match s:
    case Nt.Side.call{}:
      +dead = Nv.Term.is_dead_fun(v)
      +c0 = Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, def.with.fun(fd, k, dead, c0)) :
        S.Blocks.only(Fa.Def.call(ns, ds, _), Quans())
      K.p2.fst(S.Blocks.only(Fa.Def.call(ns, ds, dw), Quans()), {Nat.is_le(C.Len(Fa.Def.call(ns, ds, dw)), 1n) == True{} : Bool},
        D.call(ns, ds, k, dead, w, Quans(), D.quans(ds, Quans(), ({==}, {==}))))
    case Nt.Side.value{}:
      +dead = Nv.Term.is_dead_fun(v)
      +c0 = Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, def.with.fun(fd, k, dead, c0)) :
        S.Blocks.only(Fa.Def.value(ds, _), Quans())
      D.value.only(ds, k, 0n, ds, Quans(), D.quans(ds, Quans(), ({==}, {==})))
    case Nt.Side.tree{}:
      +dead = Nv.Term.is_dead_fun(v)
      +c0 = Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, def.with.fun(fd, k, dead, c0)) :
        S.Blocks.only(Fa.Def.tree(ns, _), Names(v))
      +oc = code.only.with(fd, c0, Names(v), body.only(sg, k, v, [Nv.Pend.arg{False{}}]))
      K.p2.fst(S.Blocks.only(Fa.Def.tree(ns, dw), Names(v)), {Nat.is_le(C.Len(Fa.Def.tree(ns, dw)), Nat.add(4n, F.Code.funs(w))) == True{} : Bool},
        D.tree(ns, k, dead, w, Names(v), names.quans(v), oc))

def def.with.run(fd: Bool, +k: N.Key(), +c0: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.run{k, Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], c0}}) ==
   Cd0.Def.run{k, Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def run.side.only(s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +k: N.Key(), +v: Bk.Term) ->
  S.Blocks.only(Pl.Side.blocks(s, ns, ds, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v))), Side.keys.of(False{}, s, v)):
  match s:
    case Nt.Side.call{}:
      +c0 = Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, def.with.run(fd, k, c0)) :
        S.Blocks.only(Fa.Def.call(ns, ds, _), Names(v))
      +oc = code.only.with(fd, c0, Names(v), body.only(sg, k, v, Nil{}))
      K.p2.fst(S.Blocks.only(Fa.Def.call(ns, Nil{}, dw), Names(v)), {Nat.is_le(C.Len(Fa.Def.call(ns, Nil{}, dw)), 1n+F.Code.funs(w)) == True{} : Bool},
        D.run(ns, k, w, Names(v), oc))
    case Nt.Side.value{}:
      +c0 = Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, def.with.run(fd, k, c0)) :
        S.Blocks.only(Fa.Def.value(ds, _), Quans())
      D.value.only(ds, k, 0n, ds, Quans(), D.quans(ds, Quans(), ({==}, {==})))
    case Nt.Side.tree{}:
      +c0 = Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, def.with.run(fd, k, c0)) :
        S.Blocks.only(Fa.Def.tree(ns, _), Nil{})
      Unit{}

def any.side.only(takes: Bool, a: Maybe<&2, Nat>, +s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +k: N.Key(), +v: Bk.Term) ->
  S.Blocks.only(Pl.Side.blocks(s, ns, ds, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v))), Side.keys.of(takes, s, v)):
  match takes a:
    case True{} Some{1n++m}:
      fun.side.only(s, fd, sg, ns, ds, k, v, Nat.min(1n+m, Nv.Sig.limit()))
    case True{} Some{0n}:
      fun.side.only(s, fd, sg, ns, ds, k, v, 1n)
    case True{} None{}:
      fun.side.only(s, fd, sg, ns, ds, k, v, 1n)
    case False{} _:
      run.side.only(s, fd, sg, ns, ds, k, v)

def def.blocks.ns(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +cd: Cd0.Def) -> Nm.Trie<Fc.Info>:
  match s:
    case Nt.Side.call{}:
      Nm.Trie.set(Fc.Info, Cd0.Def.name(cd), Some{i}, ns)
    case Nt.Side.value{}:
      ns
    case Nt.Side.tree{}:
      ns

def Info.args(i: Fc.Info) -> List<&2, Bool>:
  match i:
    case Fc.Info{ds, _, _, _, _}:
      ds

def side.opt.plain(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +cd: Cd0.Def) ->
  {Bp.Opt.blocks(Bd.Side.opt(s, 0n, ns, i, cd)) == Pl.Side.blocks(s, def.blocks.ns(s, ns, i, cd), Info.args(i), cd) : List<&2, Fl.Block>}:
  match s i:
    case Nt.Side.call{} Fc.Info{_, _, _, _, _}:
      {==}
    case Nt.Side.value{} Fc.Info{_, _, _, _, _}:
      {==}
    case Nt.Side.tree{} Fc.Info{_, _, _, _, _}:
      {==}

def def.bodies.only(+sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +s: Nt.Side, d: Bk.Def) ->
  Bodies.only(Ls.Funs.bodies(Sl.Home.funs(Bp.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d)), Nil{}), Side.keys(s, d)):
  match d:
    case Bk.Def{+k, +T1, +v, +o}:
      +d0 : Bk.Def = Bk.Def{k, T1, v, o}
      +ns0 = Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d0), ifs))
      +i0 = Bd.Iface.info(Nm.Trie.get(Bd.Iface, k, ifs))
      +cd = Who.Def.with(fd, Nv.Def.code(sg, d0))
      +ns = def.blocks.ns(s, ns0, i0, cd)
      +ds0 = Info.args(i0)
      +bs = Pl.Side.blocks(s, ns, ds0, cd)
      +eb : {Bp.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d0) == bs : List<&2, Fl.Block>} =
        Equal.trans(List<&2, Fl.Block>,
          Bp.Opt.blocks(Bd.Side.opt(s, 0n, ns0, i0, Bd.Def.code(fd, sg, d0))),
          Bp.Opt.blocks(Bd.Side.opt(s, 0n, ns0, i0, cd)),
          bs,
          Equal.cong(Cd0.Def, List<&2, Fl.Block>, c => Bp.Opt.blocks(Bd.Side.opt(s, 0n, ns0, i0, c)),
            Bd.Def.code(fd, sg, d0), cd, def.code.with(fd, sg, d0)),
          side.opt.plain(s, ns0, i0, cd))
      %Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d0), bs, eb) :
        Bodies.only(Ls.Funs.bodies(Sl.Home.funs(_), Nil{}), Side.keys(s, d0))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.side(s, ns, ds0, cd)) :
        Bodies.only(Ls.Funs.bodies(_, Nil{}), Side.keys(s, d0))
      blocks.only(bs, Side.keys(s, d0), any.side.only(Nv.Term.is_fun(v), Nv.Term.arity(v), s, fd, sg, ns, ds0, k, v))

# Sum of label budgets across distinct homes <= Form.size.defs(ds) / 4
# --------------------------------------------------------------------

def Maybe.budget(s: Nt.Side, m: Maybe<&2, Bk.Def>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{d}:
      M.Len(Side.keys(s, d))

def Home.budget(h: Nt.Home, t: Nm.Trie<Bk.Def>) -> Nat:
  match h:
    case Nt.Home.rt{}:
      0n
    case Nt.Home.def{s, k}:
      Maybe.budget(s, Nm.Trie.get(Bk.Def, k, t))

def Homes.budget(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>) -> Nat:
  match hs:
    case Nil{}:
      0n
    case Con{h, rest}:
      Nat.add(Home.budget(h, t), Homes.budget(rest, t))

def Three.budget(+d: Bk.Def) -> Nat:
  Nat.add(M.Len(Side.keys(Nt.Side.call{}, d)),
    Nat.add(M.Len(Side.keys(Nt.Side.value{}, d)), M.Len(Side.keys(Nt.Side.tree{}, d))))

def Defs.budget(ds: List<&2, Bk.Def>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, rest}:
      Nat.add(Three.budget(d), Defs.budget(rest))

# 4 * Three.budget(d) <= Def.size(d)
def def.three.le.of(takes: Bool, +k: N.Key(), +T1: Bk.Term, +v: Bk.Term, +o: Bool) ->
  {Nat.is_le(Nat.mul(4n, Nat.add(M.Len(Side.keys.of(takes, Nt.Side.call{}, v)),
    Nat.add(M.Len(Side.keys.of(takes, Nt.Side.value{}, v)), M.Len(Side.keys.of(takes, Nt.Side.tree{}, v))))),
    Pl.Def.nodes(Bk.Def{k, T1, v, o})) == True{} : Bool}:
  match takes:
    case True{}:
      +l = M.Len(M.Term.names(v, Nil{}))
      +s = M.Size(v)
      +n = Pl.Def.nodes(Bk.Def{k, T1, v, o})
      L.le([l, s, n], [L.F{L.P{L.C{3n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, L.P{L.V{1n}, L.C{0n}}},
         L.F{L.P{L.C{21n}, L.V{1n}}, L.V{2n}}], L.M{4n, L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{2n}, L.V{0n}}}}}, L.V{2n}, (M.room(v, Nil{}), (M.nodes(k, T1, v, o), {==})))
    case False{}:
      +l = M.Len(M.Term.names(v, Nil{}))
      +s = M.Size(v)
      +n = Pl.Def.nodes(Bk.Def{k, T1, v, o})
      L.le([l, s, n], [L.F{L.P{L.C{3n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, L.P{L.V{1n}, L.C{0n}}},
         L.F{L.P{L.C{21n}, L.V{1n}}, L.V{2n}}], L.M{4n, L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{2n}, L.C{0n}}}}, L.V{2n}, (M.room(v, Nil{}), (M.nodes(k, T1, v, o), {==})))

def def.three.le(d: Bk.Def) -> {Nat.is_le(Nat.mul(4n, Three.budget(d)), Pl.Def.nodes(d)) == True{} : Bool}:
  match d:
    case Bk.Def{+k, +T1, +v, +o}:
      def.three.le.of(Nv.Term.is_fun(v), k, T1, v, o)

def defs.budget.le(ds: List<&2, Bk.Def>) ->
  {Nat.is_le(Nat.mul(4n, Defs.budget(ds)), Pg.Form.size.defs(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T1, +v, +o}, +rest}:
      +d0 : Bk.Def = Bk.Def{k, T1, v, o}
      +a = Three.budget(d0)
      +b = Defs.budget(rest)
      +r = Pg.Form.size.defs(rest)
      +x = Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(T1), Pg.Form.size.term(v)))
      L.le([a, b, r, x], [L.F{L.M{4n, L.V{0n}}, L.P{L.C{12n}, L.P{L.V{3n}, L.C{3n}}}},
         L.F{L.M{4n, L.V{1n}}, L.V{2n}}], L.M{4n, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{15n}, L.P{L.V{3n}, L.V{2n}}}, (def.three.le(d0), (defs.budget.le(rest), {==})))

# Filtering homes with key k0 out of hs
def Rem(hs: List<&2, Nt.Home>, +k0: N.Key()) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{Nt.Home.rt{}, rest}:
      Con{Nt.Home.rt{}, Rem(rest, k0)}
    case Con{Nt.Home.def{s, +k}, +rest}:
      Bool.pick(List<&2, Nt.Home>, Sd.Name.is_eq(k, k0), Rem(rest, k0), Con{Nt.Home.def{s, k}, Rem(rest, k0)})

def rem.has.if(b: Bool, +s: Nt.Side, +k: N.Key(), +rest: List<&2, Nt.Home>, +k0: N.Key(), +h: Nt.Home,
  +hn: {Bool.or(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h)) == False{} : Bool},
  ih: {Bp.Homes.has(rest, h) == False{} : Bool} -> {Bp.Homes.has(Rem(rest, k0), h) == False{} : Bool}) ->
  {Bp.Homes.has(Bool.pick(List<&2, Nt.Home>, b, Rem(rest, k0), Con{Nt.Home.def{s, k}, Rem(rest, k0)}), h) == False{} : Bool}:
  match b:
    case True{}:
      ih(We.or.false.r(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h), hn))
    case False{}:
      +h1 = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h), hn)
      +h2 = ih(We.or.false.r(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h), hn))
      %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s, k}, h), False{}, h1) : {Bool.or(_, Bp.Homes.has(Rem(rest, k0), h)) == False{} : Bool}
      h2

def rem.not.has(hs: List<&2, Nt.Home>, +k0: N.Key(), +h: Nt.Home,
  +hn: {Bp.Homes.has(hs, h) == False{} : Bool}) -> {Bp.Homes.has(Rem(hs, k0), h) == False{} : Bool}:
  match hs hn:
    case Nil{} _:
      {==}
    case Con{Nt.Home.rt{}, +rest} +h0:
      +h1 = We.or.false.l(Nt.Home.is_eq(Nt.Home.rt{}, h), Bp.Homes.has(rest, h), h0)
      +h2 = rem.not.has(rest, k0, h, We.or.false.r(Nt.Home.is_eq(Nt.Home.rt{}, h), Bp.Homes.has(rest, h), h0))
      %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.rt{}, h), False{}, h1) : {Bool.or(_, Bp.Homes.has(Rem(rest, k0), h)) == False{} : Bool}
      h2
    case Con{Nt.Home.def{+s, +k}, +rest} h0:
      rem.has.if(Sd.Name.is_eq(k, k0), s, k, rest, k0, h, h0, h1 => rem.not.has(rest, k0, h, h1))

def rem.once.if(b: Bool, +s: Nt.Side, +k: N.Key(), +rest: List<&2, Nt.Home>, +k0: N.Key(),
  hn: {Bp.Homes.has(rest, Nt.Home.def{s, k}) == False{} : Bool},
  ih: {Bp.Homes.are_once(Rem(rest, k0)) == True{} : Bool}) ->
  {Bp.Homes.are_once(Bool.pick(List<&2, Nt.Home>, b, Rem(rest, k0), Con{Nt.Home.def{s, k}, Rem(rest, k0)})) == True{} : Bool}:
  match b:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Bool, Bp.Homes.has(Rem(rest, k0), Nt.Home.def{s, k}), False{}, rem.not.has(rest, k0, Nt.Home.def{s, k}, hn)) :
        {Bool.and(Bool.not(_), Bp.Homes.are_once(Rem(rest, k0))) == True{} : Bool}
      ih

def rem.once(hs: List<&2, Nt.Home>, +k0: N.Key(),
  +once: {Bp.Homes.are_once(hs) == True{} : Bool}) -> {Bp.Homes.are_once(Rem(hs, k0)) == True{} : Bool}:
  match hs once:
    case Nil{} _:
      {==}
    case Con{Nt.Home.rt{}, +rest} +h0:
      +hn = We.not.false(Bp.Homes.has(rest, Nt.Home.rt{}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0))
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0)
      %Equal.sym(Bool, Bp.Homes.has(Rem(rest, k0), Nt.Home.rt{}), False{}, rem.not.has(rest, k0, Nt.Home.rt{}, hn)) :
        {Bool.and(Bool.not(_), Bp.Homes.are_once(Rem(rest, k0))) == True{} : Bool}
      rem.once(rest, k0, hr)
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hn = We.not.false(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0)
      rem.once.if(Sd.Name.is_eq(k, k0), s, k, rest, k0, hn, rem.once(rest, k0, hr))

# Available budget for the 3 sides of k0
def Avail(bc: Bool, bv: Bool, bt: Bool, +d: Bk.Def) -> Nat:
  Nat.add(Bool.pick(Nat, bc, M.Len(Side.keys(Nt.Side.call{}, d)), 0n),
    Nat.add(Bool.pick(Nat, bv, M.Len(Side.keys(Nt.Side.value{}, d)), 0n),
      Bool.pick(Nat, bt, M.Len(Side.keys(Nt.Side.tree{}, d)), 0n)))

def HasOk.one(b: Bool, hs: List<&2, Nt.Home>, h: Nt.Home) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      {Bp.Homes.has(hs, h) == False{} : Bool}

def HasOk(hs: List<&2, Nt.Home>, +k0: N.Key(), bc: Bool, bv: Bool, bt: Bool) -> Data:
  K.P2(HasOk.one(bc, hs, Nt.Home.def{Nt.Side.call{}, k0}),
    K.P2(HasOk.one(bv, hs, Nt.Home.def{Nt.Side.value{}, k0}),
      HasOk.one(bt, hs, Nt.Home.def{Nt.Side.tree{}, k0})))

def has.ok.tail(b: Bool, +x: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home,
  hk: HasOk.one(b, Con{x, rest}, h)) -> HasOk.one(b, rest, h):
  match b hk:
    case True{} _:
      Unit{}
    case False{} h0:
      We.or.false.r(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h), h0)

def has.ok.drop(+x: Nt.Home, +rest: List<&2, Nt.Home>, +k0: N.Key(), +bc: Bool, +bv: Bool, +bt: Bool,
  ho: HasOk(Con{x, rest}, k0, bc, bv, bt)) -> HasOk(rest, k0, bc, bv, bt):
  (hc, (hv, ht)) = ho
  (has.ok.tail(bc, x, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc),
    (has.ok.tail(bv, x, rest, Nt.Home.def{Nt.Side.value{}, k0}, hv),
      has.ok.tail(bt, x, rest, Nt.Home.def{Nt.Side.tree{}, k0}, ht)))

def split.side.go(s: Nt.Side, +k0: N.Key(), +d0: Bk.Def, +t: Nm.Trie<Bk.Def>, +rest: List<&2, Nt.Home>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  hc: HasOk.one(bc, Con{Nt.Home.def{s, k0}, rest}, Nt.Home.def{Nt.Side.call{}, k0}),
  hv: HasOk.one(bv, Con{Nt.Home.def{s, k0}, rest}, Nt.Home.def{Nt.Side.value{}, k0}),
  ht: HasOk.one(bt, Con{Nt.Home.def{s, k0}, rest}, Nt.Home.def{Nt.Side.tree{}, k0}),
  hn: {Bp.Homes.has(rest, Nt.Home.def{s, k0}) == False{} : Bool},
  ih: @+bc2: Bool -> @+bv2: Bool -> @+bt2: Bool -> HasOk(rest, k0, bc2, bv2, bt2) ->
    {Nat.is_le(Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(Avail(bc2, bv2, bt2, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(M.Len(Side.keys(s, d0)), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
             Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}:
  match s bc bv bt hc hv ht:
    case Nt.Side.call{} True{} _ _ _ _ _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wc = M.Len(Side.keys(Nt.Side.call{}, d0))
      +wv = M.Len(Side.keys(Nt.Side.value{}, d0))
      +wt = M.Len(Side.keys(Nt.Side.tree{}, d0))
      +h = ih(False{}, bv, bt, (hn, (has.ok.tail(bv, Nt.Home.def{Nt.Side.call{}, k0}, rest, Nt.Home.def{Nt.Side.value{}, k0}, hv), has.ok.tail(bt, Nt.Home.def{Nt.Side.call{}, k0}, rest, Nt.Home.def{Nt.Side.tree{}, k0}, ht))))
      +av = Nat.add(Bool.pick(Nat, bv, wv, 0n), Bool.pick(Nat, bt, wt, 0n))
      L.le([wc, r, av, m], [L.F{L.V{1n}, L.P{L.P{L.C{0n}, L.V{2n}}, L.V{3n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, (h, {==}))
    case Nt.Side.call{} False{} _ _ hcf _ _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wc = M.Len(Side.keys(Nt.Side.call{}, d0))
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.call{}, k0}), hcf)
      K.ft({Nat.is_le(Nat.add(wc, r), Nat.add(Avail(False{}, bv, bt, d0), m)) == True{} : Bool},
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), True{}, We.home.refl(Nt.Home.def{Nt.Side.call{}, k0})), hself))
    case Nt.Side.value{} _ True{} _ _ _ _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wc = M.Len(Side.keys(Nt.Side.call{}, d0))
      +wv = M.Len(Side.keys(Nt.Side.value{}, d0))
      +wt = M.Len(Side.keys(Nt.Side.tree{}, d0))
      +h = ih(bc, False{}, bt, (has.ok.tail(bc, Nt.Home.def{Nt.Side.value{}, k0}, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc), (hn, has.ok.tail(bt, Nt.Home.def{Nt.Side.value{}, k0}, rest, Nt.Home.def{Nt.Side.tree{}, k0}, ht))))
      +ac = Bool.pick(Nat, bc, wc, 0n)
      +at = Bool.pick(Nat, bt, wt, 0n)
      L.le([wv, r, ac, at, m], [L.F{L.V{1n}, L.P{L.P{L.V{2n}, L.P{L.C{0n}, L.V{3n}}}, L.V{4n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.V{2n}, L.P{L.V{0n}, L.V{3n}}}, L.V{4n}}, (h, {==}))
    case Nt.Side.value{} _ False{} _ _ hvf _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wv = M.Len(Side.keys(Nt.Side.value{}, d0))
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.value{}, k0}), hvf)
      K.ft({Nat.is_le(Nat.add(wv, r), Nat.add(Avail(bc, False{}, bt, d0), m)) == True{} : Bool},
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), True{}, We.home.refl(Nt.Home.def{Nt.Side.value{}, k0})), hself))
    case Nt.Side.tree{} _ _ True{} _ _ _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wc = M.Len(Side.keys(Nt.Side.call{}, d0))
      +wv = M.Len(Side.keys(Nt.Side.value{}, d0))
      +wt = M.Len(Side.keys(Nt.Side.tree{}, d0))
      +h = ih(bc, bv, False{}, (has.ok.tail(bc, Nt.Home.def{Nt.Side.tree{}, k0}, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc), (has.ok.tail(bv, Nt.Home.def{Nt.Side.tree{}, k0}, rest, Nt.Home.def{Nt.Side.value{}, k0}, hv), hn)))
      +ac = Bool.pick(Nat, bc, wc, 0n)
      +av = Bool.pick(Nat, bv, wv, 0n)
      L.le([wt, r, ac, av, m], [L.F{L.V{1n}, L.P{L.P{L.V{2n}, L.P{L.V{3n}, L.C{0n}}}, L.V{4n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.V{2n}, L.P{L.V{3n}, L.V{0n}}}, L.V{4n}}, (h, {==}))
    case Nt.Side.tree{} _ _ False{} _ _ htf:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wt = M.Len(Side.keys(Nt.Side.tree{}, d0))
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.tree{}, k0}), htf)
      K.ft({Nat.is_le(Nat.add(wt, r), Nat.add(Avail(bc, bv, False{}, d0), m)) == True{} : Bool},
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), True{}, We.home.refl(Nt.Home.def{Nt.Side.tree{}, k0})), hself))

def split.side(+s: Nt.Side, +k0: N.Key(), +d0: Bk.Def, +t: Nm.Trie<Bk.Def>, +rest: List<&2, Nt.Home>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  hn: {Bp.Homes.has(rest, Nt.Home.def{s, k0}) == False{} : Bool},
  ho: HasOk(Con{Nt.Home.def{s, k0}, rest}, k0, bc, bv, bt),
  ih: @+bc2: Bool -> @+bv2: Bool -> @+bt2: Bool -> HasOk(rest, k0, bc2, bv2, bt2) ->
    {Nat.is_le(Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(Avail(bc2, bv2, bt2, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(M.Len(Side.keys(s, d0)), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
             Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}:
  (hc, (hv, ht)) = ho
  split.side.go(s, k0, d0, t, rest, bc, bv, bt, hc, hv, ht, hn, ih)

def homes.budget.set.if(eq: Bool, +s: Nt.Side, +k: N.Key(), +rest: List<&2, Nt.Home>, +k0: N.Key(), +d0: Bk.Def, +t: Nm.Trie<Bk.Def>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  heq: {Sd.Name.is_eq(k, k0) == eq : Bool},
  hn: {Bp.Homes.has(rest, Nt.Home.def{s, k}) == False{} : Bool},
  ho: HasOk(Con{Nt.Home.def{s, k}, rest}, k0, bc, bv, bt),
  ih: @+bc2: Bool -> @+bv2: Bool -> @+bt2: Bool -> HasOk(rest, k0, bc2, bv2, bt2) ->
    {Nat.is_le(Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(Avail(bc2, bv2, bt2, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Home.budget(Nt.Home.def{s, k}, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
             Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Bool.pick(List<&2, Nt.Home>, eq, Rem(rest, k0), Con{Nt.Home.def{s, k}, Rem(rest, k0)}), t))) == True{} : Bool}:
  match eq:
    case True{}:
      +ek = Np.name.eq(k, k0, heq)
      +hn0 : {Bp.Homes.has(rest, Nt.Home.def{s, k0}) == False{} : Bool} =
        (%ek : {Bp.Homes.has(rest, Nt.Home.def{s, _}) == False{} : Bool}; hn)
      +ho0 : HasOk(Con{Nt.Home.def{s, k0}, rest}, k0, bc, bv, bt) =
        (%ek : HasOk(Con{Nt.Home.def{s, _}, rest}, k0, bc, bv, bt); ho)
      %Equal.sym(N.Key(), k, k0, ek) : {Nat.is_le(Nat.add(Home.budget(Nt.Home.def{s, _}, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))), Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k0, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Some{d0}, Np.get.same(Bk.Def, k0, Some{d0}, t)) :
        {Nat.is_le(Nat.add(Maybe.budget(s, _), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))), Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}
      split.side(s, k0, d0, t, rest, bc, bv, bt, hn0, ho0, ih)
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nm.Trie.get(Bk.Def, k, t), Np.get.other(Bk.Def, k, k0, Some{d0}, t, heq)) :
        {Nat.is_le(Nat.add(Maybe.budget(s, _), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
                   Nat.add(Avail(bc, bv, bt, d0), Nat.add(Home.budget(Nt.Home.def{s, k}, t), Homes.budget(Rem(rest, k0), t)))) == True{} : Bool}
      +w = Home.budget(Nt.Home.def{s, k}, t)
      +h = ih(bc, bv, bt, has.ok.drop(Nt.Home.def{s, k}, rest, k0, bc, bv, bt, ho))
      L.le([w, Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t)], [L.F{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.P{L.V{0n}, L.V{3n}}}, (h, {==}))

def homes.budget.set(hs: List<&2, Nt.Home>, +k0: N.Key(), +d0: Bk.Def, +t: Nm.Trie<Bk.Def>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  ho: HasOk(hs, k0, bc, bv, bt)) ->
  {Nat.is_le(Homes.budget(hs, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(hs, k0), t))) == True{} : Bool}:
  match hs once:
    case Nil{} _:
      K.le.of_zero(Nat.add(Avail(bc, bv, bt, d0), 0n))
    case Con{Nt.Home.rt{}, +rest} h0:
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0)
      homes.budget.set(rest, k0, d0, t, bc, bv, bt, hr, has.ok.drop(Nt.Home.rt{}, rest, k0, bc, bv, bt, ho))
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hn = We.not.false(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0)
      homes.budget.set.if(Sd.Name.is_eq(k, k0), s, k, rest, k0, d0, t, bc, bv, bt, {==}, hn, ho,
        +bc2 => +bv2 => +bt2 => ho2 => homes.budget.set(rest, k0, d0, t, bc2, bv2, bt2, hr, ho2))

def homes.budget.empty(hs: List<&2, Nt.Home>) -> {Homes.budget(hs, Nm.Trie.empty{}) == 0n : Nat}:
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.rt{}, +rest}:
      homes.budget.empty(rest)
    case Con{Nt.Home.def{_, _}, +rest}:
      homes.budget.empty(rest)

def core.three(d: Bk.Def) -> {Three.budget(Bd.Def.core(d)) == Three.budget(d) : Nat}:
  match d:
    case Bk.Def{_, _, _, _}:
      {==}

def homes.budget.le(ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool}) ->
  {Nat.is_le(Homes.budget(hs, Bd.Defs.of(ds)), Defs.budget(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      %Equal.sym(Nat, Homes.budget(hs, Nm.Trie.empty{}), 0n, homes.budget.empty(hs)) : {Nat.is_le(_, 0n) == True{} : Bool}
      {==}
    case Con{+d0, +rest}:
      +k0 = Bd.Def.name(d0)
      +c0 = Bd.Def.core(d0)
      +h1 = homes.budget.set(hs, k0, c0, Bd.Defs.of(rest), True{}, True{}, True{}, once, (Unit{}, (Unit{}, Unit{})))
      +h2 = homes.budget.le(rest, Rem(hs, k0), rem.once(hs, k0, once))
      %core.three(d0) : {Nat.is_le(Homes.budget(hs, Bd.Defs.of(Con{d0, rest})), Nat.add(_, Defs.budget(rest))) == True{} : Bool}
      L.le([Homes.budget(hs, Nm.Trie.set(Bk.Def, k0, Some{c0}, Bd.Defs.of(rest))), Three.budget(c0), Homes.budget(Rem(hs, k0), Bd.Defs.of(rest)), Defs.budget(rest)], [L.F{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.V{2n}, L.V{3n}}], L.V{0n}, L.P{L.V{1n}, L.V{3n}}, (h1, (h2, {==})))

# Labels.of over Parts.bodies bounded by Homes.budget
# ---------------------------------------------------

def funs.bodies.app(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) ->
  {Ls.Funs.bodies(fs, r) == List.append(&2, Cd.Body, Ls.Funs.bodies(fs, Nil{}), r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs},
        Ls.Funs.bodies(rest, r), List.append(&2, Cd.Body, Ls.Funs.bodies(rest, Nil{}), r), funs.bodies.app(rest, r))

def parts.step(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: N.Key(), +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool,
  +ps: List<&2, Fs.Part>, +base: List<&2, Cd.Body>, +ls: Lk.Labels, +bound: Nat, +rb: Nat, +lim: U32,
  hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(Labels.len(ls), Nat.add(Maybe.budget(s, m), rb)), bound) == True{} : Bool},
  ih: @+ls2: Lk.Labels -> {Nat.is_le(Nat.add(Labels.len(ls2), rb), bound) == True{} : Bool} ->
    {Nat.is_le(Labels.len(Lk.Labels.of(Ls.Parts.bodies(Ss.Parts.native(ps), base), ls2)), bound) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.of(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known{0n, sg, ifs, fd}, ps)), base), ls)), bound) == True{} : Bool}:
  match m hle:
    case None{} h:
      ih(ls, h)
    case Some{+d0} +h:
      +fs = Sl.Home.funs(Bp.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d0))
      +bs1 = Ls.Funs.bodies(fs, Nil{})
      +bs2 = Ls.Parts.bodies(Ss.Parts.native(ps), base)
      +xs = Side.keys(s, d0)
      +b1 = Nat.add(Labels.len(ls), M.Len(xs))
      +hlim1 : {Nat.is_lt(b1, U32.to_nat(lim)) == True{} : Bool} =
        K.le.lt(b1, U32.to_nat(lim),
          L.le([Labels.len(ls), M.Len(xs), rb, bound, U32.to_nat(lim)], [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}},
             L.F{L.P{L.C{1n}, L.V{3n}}, L.V{4n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{4n}, (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
      +h1 = labels.of.only(bs1, ls, xs, b1, lim, hlim1, def.bodies.only(sg, ifs, fd, s, d0), K.le.refl(b1))
      +eapp = Equal.trans(Lk.Labels,
        Lk.Labels.of(Ls.Funs.bodies(fs, bs2), ls),
        Lk.Labels.of(List.append(&2, Cd.Body, bs1, bs2), ls),
        Lk.Labels.of(bs2, Lk.Labels.of(bs1, ls)),
        Equal.cong(List<&2, Cd.Body>, Lk.Labels, cs => Lk.Labels.of(cs, ls), Ls.Funs.bodies(fs, bs2), List.append(&2, Cd.Body, bs1, bs2), funs.bodies.app(fs, bs2)),
        labels.of.app(bs1, bs2, ls))
      %Equal.sym(Lk.Labels, Lk.Labels.of(Ls.Funs.bodies(fs, bs2), ls), Lk.Labels.of(bs2, Lk.Labels.of(bs1, ls)), eapp) :
        {Nat.is_le(Labels.len(_), bound) == True{} : Bool}
      ih(Lk.Labels.of(bs1, ls),
        L.le([Labels.len(Lk.Labels.of(bs1, ls)), Labels.len(ls), M.Len(xs), rb, bound], [L.F{L.V{0n}, L.P{L.V{1n}, L.V{2n}}},
           L.F{L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, L.V{4n}}], L.P{L.V{0n}, L.V{3n}}, L.V{4n}, (h1, (h, {==}))))

def parts.labs.le(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool,
  +base: List<&2, Cd.Body>, +ls: Lk.Labels, +bound: Nat, +bb: Nat, +lim: U32,
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  hbase: @+ls0: Lk.Labels -> {Nat.is_le(Nat.add(Labels.len(ls0), bb), bound) == True{} : Bool} -> {Nat.is_le(Labels.len(Lk.Labels.of(base, ls0)), bound) == True{} : Bool},
  hle: {Nat.is_le(Nat.add(Labels.len(ls), Nat.add(Homes.budget(hs, t), bb)), bound) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.of(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, t, Bd.Known{0n, sg, ifs, fd})), base), ls)), bound) == True{} : Bool}:
  match hs hle:
    case Nil{} h:
      hbase(ls, h)
    case Con{Nt.Home.rt{}, +rest} h:
      parts.labs.le(rest, t, sg, ifs, fd, base, ls, bound, bb, lim, hlim, hbase, h)
    case Con{Nt.Home.def{+s, +k}, +rest} h:
      +rb = Nat.add(Homes.budget(rest, t), bb)
      +h2 : {Nat.is_le(Nat.add(Labels.len(ls), Nat.add(Home.budget(Nt.Home.def{s, k}, t), rb)), bound) == True{} : Bool} =
        L.le([Labels.len(ls), Home.budget(Nt.Home.def{s, k}, t), Homes.budget(rest, t), bb, bound], [L.F{L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}}, L.V{4n}}], L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}}, L.V{4n}, (h, {==}))
      parts.step(Nm.Trie.get(Bk.Def, k, t), s, k, sg, ifs, fd, Bp.Homes.parts(rest, t, Bd.Known{0n, sg, ifs, fd}), base, ls, bound, rb, lim, hlim, h2,
        +ls2 => hl2 => parts.labs.le(rest, t, sg, ifs, fd, base, ls2, bound, bb, lim, hlim, hbase, hl2))

# Start, Boot, Turn, Runtime label counts (abstracting Rt.Layout and Regs8)
# -------------------------------------------------------------------------

def ref.only(g: Maybe<&2, Nv.Sig>, +k: N.Key()) -> F.Code.only(Nv.Out.code(Nv.Ref.out(k, g)), Nil{}):
  match g:
    case Some{Nv.Sig.fun{_}}:
      Unit{}
    case Some{Nv.Sig.run{}}:
      Unit{}
    case None{}:
      Unit{}

def start.bodies.only(+sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool) ->
  Bodies.only(Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{}), Nil{}):
  +ns = Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], ifs))
  +c = Nv.Book.start(sg, Pg.Program.name.main())
  +bs = Fa.Start.flat(Rt.Rt.start(), ns, c)
  +hc : F.Code.only(c, Nil{}) = (Unit{}, ref.only(Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), sg), Pg.Program.name.main()))
  +hb : S.Blocks.only(bs, Nil{}) =
    K.p2.fst(S.Blocks.only(bs, Nil{}), {Nat.is_le(C.Len(bs), 1n+Nat.add(0n, F.Code.funs(c))) == True{} : Bool},
      D.blocks(Fa.Code.flat(c, Fa.Place{Nt.Home.rt{}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 1n+Rt.Rt.start()), Nt.Fn.rt{Rt.Rt.start()}, 1n, Nil{}, Nil{}, F.Code.funs(c), 0n,
        C.flat(c, Nt.Home.rt{}, ns, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 1n+Rt.Rt.start(), Nil{}, 0n, F.Code.funs(c), hc, F.env.of([Fl.Atom.loc{0n}], Nil{}, (Unit{}, Unit{})), (Unit{}, {==}),
          L.le([F.Code.funs(c)], Nil{}, L.P{L.V{0n}, L.C{0n}}, L.V{0n}, {==})),
        (Unit{}, {==})))
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.start(Rt.Rt.start(), ns, c)) :
    Bodies.only(Ls.Funs.bodies(_, Nil{}), Nil{})
  blocks.only(bs, Nil{}, hb)

def w32.labs.eq(w: Cd.Word32) -> {W32.labs(w) == Rl.W32.labs(w) : Nat}:
  match w:
    case Cd.Word32.k{_}:
      {==}
    case Cd.Word32.label{_}:
      {==}
    case Cd.Word32.high{_, _}:
      {==}
    case Cd.Word32.fn{_}:
      {==}

def ws.labs.eq(ws: List<&2, Cd.Word32>) -> {Ws.labs(ws) == Rl.Ws.labs(ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Nat, Nat.add(W32.labs(w), Ws.labs(rest)), Nat.add(Rl.W32.labs(w), Ws.labs(rest)), Nat.add(Rl.W32.labs(w), Rl.Ws.labs(rest)),
        Equal.cong(Nat, Nat, a => Nat.add(a, Ws.labs(rest)), W32.labs(w), Rl.W32.labs(w), w32.labs.eq(w)),
        Equal.cong(Nat, Nat, b => Nat.add(Rl.W32.labs(w), b), Ws.labs(rest), Rl.Ws.labs(rest), ws.labs.eq(rest)))

def bodies.labs.eq(bs: List<&2, Cd.Body>) -> {Bodies.labs(bs) == Rl.Bodies.labs(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.trans(Nat, Nat.add(Ws.labs(ws), Bodies.labs(rest)), Nat.add(Rl.Ws.labs(ws), Bodies.labs(rest)), Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)),
        Equal.cong(Nat, Nat, a => Nat.add(a, Bodies.labs(rest)), Ws.labs(ws), Rl.Ws.labs(ws), ws.labs.eq(ws)),
        Equal.cong(Nat, Nat, b => Nat.add(Rl.Ws.labs(ws), b), Bodies.labs(rest), Rl.Bodies.labs(rest), bodies.labs.eq(rest)))

def body.labs.zero(b: Cd.Body, h: {Rl.Body.labs(b) == 0n : Nat}) -> {Bodies.labs([b]) == 0n : Nat}:
  match b h:
    case Cd.Body{_, _, _, +ws} hw:
      Equal.trans(Nat, Nat.add(Ws.labs(ws), 0n), Ws.labs(ws), 0n,
        K.add.zero(Ws.labs(ws)),
        Equal.trans(Nat, Ws.labs(ws), Rl.Ws.labs(ws), 0n, ws.labs.eq(ws), hw))

def boot.labs.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +m: U32, +n: U32) ->
  {Bodies.labs([Cd.Out.body(Bool.pick(Cd.Out, b,
    Lk.Pages.ask(0, m, n,
      Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
      Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
        Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
          Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Fn.boot(), 0n)]) == 0n : Nat}:
  match b:
    case True{}:
      +o = Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))
      body.labs.zero(Cd.Out.body(Bool.pick(Cd.Out, True{}, Lk.Pages.ask(0, m, n, o), o), Lk.Fn.boot(), 0n),
        St.boot.labs.if(True{}, r0, r1, r2, r3, r4, r5, r6, m, n))
    case False{}:
      +o = Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))
      body.labs.zero(Cd.Out.body(Bool.pick(Cd.Out, False{}, Lk.Pages.ask(0, m, n, o), o), Lk.Fn.boot(), 0n),
        St.boot.labs.if(False{}, r0, r1, r2, r3, r4, r5, r6, m, n))

def boot.labs(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +n: U32) ->
  {Bodies.labs([Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), n), Lk.Fn.boot(), 0n)]) == 0n : Nat}:
  boot.labs.if(U32.is_lt(1, n), r0, r1, r2, r3, r4, r5, r6, U32.sub(n, 1), n)

def turn.labs() -> {Bodies.labs([Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)]) == 0n : Nat}:
  body.labs.zero(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), St.turn.labs.eq())

def rt.labs.le.of(+bs: List<&2, Cd.Body>, h: {Nat.is_le(Rl.Bodies.labs(bs), 2000n) == True{} : Bool}) ->
  {Nat.is_le(Bodies.labs(bs), 2000n) == True{} : Bool}:
  %Equal.sym(Nat, Bodies.labs(bs), Rl.Bodies.labs(bs), bodies.labs.eq(bs)) : {Nat.is_le(_, 2000n) == True{} : Bool}
  h

def rt.labs.le(+y: Rt.Layout) ->
  {Nat.is_le(Bodies.labs(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), 2000n) == True{} : Bool}:
  rt.labs.le.of(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), Rl.rt.labs.le(y))

# Final arithmetic: 4 * (66 + 2000 + b) <= 8264 + 66977791 < 4 * 16777216
# -----------------------------------------------------------------------

def cancel4.lt.if(c: Bool, +a: Nat, +b: Nat, ec: {Nat.is_lt(a, b) == c : Bool},
  h: {Nat.is_lt(Nat.mul(4n, a), Nat.mul(4n, b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match c ec:
    case True{} e:
      e
    case False{} e:
      K.ff({Nat.is_lt(a, b) == True{} : Bool},
        L.le([a, b], [L.W{4n, L.V{1n}, L.V{0n}},
           L.F{L.P{L.C{1n}, L.M{4n, L.V{0n}}}, L.M{4n, L.V{1n}}}], L.C{1n}, L.C{0n}, (K.lt.not(a, b, e), (K.lt.le(Nat.mul(4n, a), Nat.mul(4n, b), h), {==}))))

def cancel4.lt(+a: Nat, +b: Nat, h: {Nat.is_lt(Nat.mul(4n, a), Nat.mul(4n, b)) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  cancel4.lt.if(Nat.is_lt(a, b), a, b, {==}, h)

def bound.lt.of(+a: U32, +b: U32, +c: U32, +d: U32, +lim: U32, +s: Nat, +x: Nat,
  ea: {U32.to_nat(a) == 8264n : Nat},
  h4: {Nat.is_le(Nat.mul(4n, x), s) == True{} : Bool},
  hs: {Nat.is_le(s, U32.to_nat(b)) == True{} : Bool},
  hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  hlt: {U32.is_lt(c, d) == True{} : Bool},
  hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat}) ->
  {Nat.is_lt(Nat.add(66n, Nat.add(x, 2000n)), U32.to_nat(lim)) == True{} : Bool}:
  +h4x : {Nat.is_lt(Nat.mul(4n, Nat.add(66n, Nat.add(x, 2000n))), Nat.mul(4n, U32.to_nat(lim))) == True{} : Bool} =
    %Equal.sym(Nat, Nat.mul(4n, U32.to_nat(lim)), U32.to_nat(d), hmul) : {Nat.is_lt(Nat.mul(4n, Nat.add(66n, Nat.add(x, 2000n))), _) == True{} : Bool}
    K.le.lt(Nat.mul(4n, Nat.add(66n, Nat.add(x, 2000n))), U32.to_nat(d),
      L.le([x, s, U32.to_nat(b), U32.to_nat(c), U32.to_nat(d)], [L.F{L.M{4n, L.V{0n}}, L.V{1n}},
         L.F{L.V{1n}, L.V{2n}},
         L.F{L.P{L.C{8264n}, L.V{2n}}, L.V{3n}},
         L.F{L.P{L.C{1n}, L.V{3n}}, L.V{4n}}], L.P{L.C{1n}, L.M{4n, L.P{L.C{66n}, L.P{L.V{0n}, L.C{2000n}}}}}, L.V{4n}, (h4, (hs, ((%ea : {Nat.is_le(Nat.add(_, U32.to_nat(b)), U32.to_nat(c)) == True{} : Bool};
          %hadd : {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(b)), _) == True{} : Bool}; K.le.refl(Nat.add(U32.to_nat(a), U32.to_nat(b)))),
          (K.lt.le(U32.to_nat(c), U32.to_nat(d), Q.lt.nat(c, d, hlt)), {==}))))))
  cancel4.lt(Nat.add(66n, Nat.add(x, 2000n)), U32.to_nat(lim), h4x)

def add.lit(+a: U32, +b: U32, +c: U32, hc: {H.carry(a, b) == False{} : Bool}, he: {U32.add(a, b) == c : U32}) ->
  {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat}:
  %he : {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(_) : Nat}
  Gn.lit.add(a, b, hc)

def labels.fit.of(ls: Lk.Labels, +bound: Nat, +lim: U32,
  hle: {Nat.is_le(Labels.len(ls), bound) == True{} : Bool},
  hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool}) ->
  {Labels.fit.at(ls, lim) == True{} : Bool}:
  match ls hle:
    case Lk.Labels{_, +n} h:
      u32.lt.of(n, lim, K.le.lt(U32.to_nat(n), U32.to_nat(lim),
        L.le([U32.to_nat(n), bound, U32.to_nat(lim)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==})))))

# Main theorems (abstracting Rt.Layout, Start.regs, and U32 limits)
# -----------------------------------------------------------------

def base.labs.le.of(+rs: List<&2, Nt.Fun>, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +ls0: Lk.Labels, +bound: Nat, +lim: U32,
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  hrt_le: {Nat.is_le(Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool},
  hle: {Nat.is_le(Nat.add(Labels.len(ls0), 2000n), bound) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.of(Ls.Funs.bodies(rs, Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{})), ls0)), bound) == True{} : Bool}:
  +st = Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{})
  +bs_rt = Ls.Funs.bodies(rs, Nil{})
  +eapp = Equal.trans(Lk.Labels,
    Lk.Labels.of(Ls.Funs.bodies(rs, st), ls0),
    Lk.Labels.of(List.append(&2, Cd.Body, bs_rt, st), ls0),
    Lk.Labels.of(st, Lk.Labels.of(bs_rt, ls0)),
    Equal.cong(List<&2, Cd.Body>, Lk.Labels, cs => Lk.Labels.of(cs, ls0), Ls.Funs.bodies(rs, st), List.append(&2, Cd.Body, bs_rt, st), funs.bodies.app(rs, st)),
    labels.of.app(bs_rt, st, ls0))
  %Equal.sym(Lk.Labels, Lk.Labels.of(Ls.Funs.bodies(rs, st), ls0), Lk.Labels.of(st, Lk.Labels.of(bs_rt, ls0)), eapp) :
    {Nat.is_le(Labels.len(_), bound) == True{} : Bool}
  +hrt = labels.of.count(bs_rt, ls0, bound, lim, hlim,
    L.le([Labels.len(ls0), Bodies.labs(bs_rt), bound, 2000n], [L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.V{0n}, L.V{3n}}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (hrt_le, (hle, {==}))))
  labels.of.only(st, Lk.Labels.of(bs_rt, ls0), Nil{}, bound, lim, hlim, start.bodies.only(sg, ifs, fd),
    L.le([Labels.len(Lk.Labels.of(bs_rt, ls0)), bound], [L.F{L.V{0n}, L.V{1n}}], L.P{L.V{0n}, L.C{0n}}, L.V{1n}, (hrt, {==})))

def base.labs.le(+y: Rt.Layout, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +ls0: Lk.Labels, +bound: Nat, +lim: U32,
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  hle: {Nat.is_le(Nat.add(Labels.len(ls0), 2000n), bound) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.of(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{})), ls0)), bound) == True{} : Bool}:
  base.labs.le.of(Rt.Runtime.funs.of(y), sg, ifs, fd, ls0, bound, lim, hlim, rt.labs.le(y), hle)

def known.eta(kn: Bd.Known, +h: {Bd.Known.fuel(kn) == 0n : Nat}) ->
  {kn == Bd.Known{0n, Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)} : Bd.Known}:
  match kn h:
    case Bd.Known{f, sg, ifs, fd} e:
      %Equal.sym(Nat, f, 0n, e) : {Bd.Known{_, sg, ifs, fd} == Bd.Known{0n, sg, ifs, fd} : Bd.Known}
      {==}

def two.bodies.fit(+b1: Cd.Body, +b2: Cd.Body, +bs0: List<&2, Cd.Body>, +bound: Nat, +lim: U32,
  +hb1: {Bodies.labs([b1]) == 0n : Nat},
  +hb2: {Bodies.labs([b2]) == 0n : Nat},
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  +h66: {Nat.is_le(66n, bound) == True{} : Bool},
  hrest: @+ls2: Lk.Labels -> {Nat.is_le(Labels.len(ls2), 66n) == True{} : Bool} ->
    {Nat.is_le(Labels.len(Lk.Labels.of(bs0, ls2)), bound) == True{} : Bool}) ->
  {Labels.fit.at(Lk.Labels.of(Con{b1, Con{b2, bs0}}, Lk.Labels.new()), lim) == True{} : Bool}:
  +ls1 = Lk.Labels.of([b1], Lk.Labels.new())
  +ls2 = Lk.Labels.of([b2], ls1)
  +hlim66 : {Nat.is_lt(66n, U32.to_nat(lim)) == True{} : Bool} =
    K.le.lt(66n, U32.to_nat(lim),
      L.le([bound, U32.to_nat(lim)], [L.F{L.C{66n}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.C{67n}, L.V{1n}, (h66, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
  +hl1 : {Nat.is_le(Labels.len(ls1), 66n) == True{} : Bool} =
    labels.of.count([b1], Lk.Labels.new(), 66n, lim, hlim66,
      (%Equal.sym(Nat, Bodies.labs([b1]), 0n, hb1) : {Nat.is_le(Nat.add(66n, _), 66n) == True{} : Bool}; {==}))
  +hl2 : {Nat.is_le(Labels.len(ls2), 66n) == True{} : Bool} =
    labels.of.count([b2], ls1, 66n, lim, hlim66,
      (%Equal.sym(Nat, Bodies.labs([b2]), 0n, hb2) : {Nat.is_le(Nat.add(Labels.len(ls1), _), 66n) == True{} : Bool};
       L.le([Labels.len(ls1)], [L.F{L.V{0n}, L.C{66n}}], L.P{L.V{0n}, L.C{0n}}, L.C{66n}, (hl1, {==}))))
  +els = Equal.trans(Lk.Labels,
    Lk.Labels.of(Con{b1, Con{b2, bs0}}, Lk.Labels.new()),
    Lk.Labels.of(Con{b2, bs0}, ls1),
    Lk.Labels.of(bs0, ls2),
    labels.of.app([b1], Con{b2, bs0}, Lk.Labels.new()),
    labels.of.app([b2], bs0, ls1))
  %Equal.sym(Lk.Labels, Lk.Labels.of(Con{b1, Con{b2, bs0}}, Lk.Labels.new()), Lk.Labels.of(bs0, ls2), els) :
    {Labels.fit.at(_, lim) == True{} : Bool}
  labels.fit.of(Lk.Labels.of(bs0, ls2), bound, lim, hrest(ls2, hl2), hlim)

def source.labs.kn(+b1: Cd.Body, +b2: Cd.Body, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  +a: U32, +b: U32, +c: U32, +d: U32, +lim: U32,
  +hb1: {Bodies.labs([b1]) == 0n : Nat},
  +hb2: {Bodies.labs([b2]) == 0n : Nat},
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(b)) == True{} : Bool},
  +ea: {U32.to_nat(a) == 8264n : Nat},
  +hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  +hlt: {U32.is_lt(c, d) == True{} : Bool},
  +hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat}) ->
  {Labels.fit.at(Lk.Labels.of(
    Con{b1, Con{b2,
      Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})}},
    Lk.Labels.new()), lim) == True{} : Bool}:
  +kn = Bd.Known.of(0n, ds)
  +sg = Bd.Known.sigs(kn)
  +ifs = Bd.Known.ifaces(kn)
  +fd = Bd.Known.found(kn)
  +ekn : {kn == Bd.Known{0n, sg, ifs, fd} : Bd.Known} = known.eta(kn, {==})
  +t = Bd.Defs.of(ds)
  +hb = Homes.budget(hs, t)
  +bound = Nat.add(66n, Nat.add(hb, 2000n))
  +h4 : {Nat.is_le(Nat.mul(4n, hb), Pg.Form.size.defs(ds)) == True{} : Bool} =
    L.le([hb, Defs.budget(ds), Pg.Form.size.defs(ds)], [L.W{4n, L.V{0n}, L.V{1n}}, L.F{L.M{4n, L.V{1n}}, L.V{2n}}], L.M{4n, L.V{0n}}, L.V{2n}, (homes.budget.le(ds, hs, once), (defs.budget.le(ds), {==})))
  +hlim = bound.lt.of(a, b, c, d, lim, Pg.Form.size.defs(ds), hb, ea, h4, few, hadd, hlt, hmul)
  +h66 : {Nat.is_le(66n, bound) == True{} : Bool} =
    L.le([hb], Nil{}, L.C{66n}, L.P{L.C{66n}, L.P{L.V{0n}, L.C{2000n}}}, {==})
  +base = Ls.Funs.bodies(Rt.Runtime.funs.of(y), Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{}))
  +bs0 = Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, t, Bd.Known{0n, sg, ifs, fd})), base)
  %Equal.sym(Bd.Known, kn, Bd.Known{0n, sg, ifs, fd}, ekn) :
    {Labels.fit.at(Lk.Labels.of(Con{b1, Con{b2, Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(_)), Ss.Parts.native(Bp.Homes.parts(hs, t, _))})}}, Lk.Labels.new()), lim) == True{} : Bool}
  two.bodies.fit(b1, b2, bs0, bound, lim, hb1, hb2, hlim, h66,
    +ls2 => hl2 => parts.labs.le(hs, t, sg, ifs, fd, base, ls2, bound, 2000n, lim, hlim,
      +ls0 => hl0 => base.labs.le(y, sg, ifs, fd, ls0, bound, lim, hlim, hl0),
      L.le([Labels.len(ls2), hb], [L.F{L.V{0n}, L.C{66n}}], L.P{L.V{0n}, L.P{L.V{1n}, L.C{2000n}}}, L.P{L.C{66n}, L.P{L.V{1n}, L.C{2000n}}}, (hl2, {==}))))

def source.labs.at(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +pages: U32,
  +a: U32, +b: U32, +c: U32, +d: U32, +lim: U32,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(b)) == True{} : Bool},
  +ea: {U32.to_nat(a) == 8264n : Nat},
  +hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  +hlt: {U32.is_lt(c, d) == True{} : Bool},
  +hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat}) ->
  {Labels.fit.at(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})}},
    Lk.Labels.new()), lim) == True{} : Bool}:
  source.labs.kn(
    Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
    y, ds, hs, a, b, c, d, lim,
    boot.labs(r0, r1, r2, r3, r4, r5, r6, pages), turn.labs(),
    once, few, ea, hadd, hlt, hmul)
