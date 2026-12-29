# SPIR-V Build: plain-code programs have fewer than 2^24 labels
# =============================================================
#
# Proves Lk.Labels.fit(Lk.Labels.of(all_bs, Lk.Labels.new())) == True{} for any
# plain-code book ds with Pg.Form.size.defs(ds) <= U32.to_nat(66977791), abstracting
# Rt.Layout and Rp.Start.regs() so no checker evaluates large runtime addresses.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/nat.bend as Ta
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as H
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Code/impl.bend as Cd0
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/plain_each.bend as Pe
import ../../../../Compiler/Flat/proofs/few_names.bend as N
import ../../../../Compiler/Flat/proofs/few_emit.bend as E
import ../../../../Compiler/Flat/proofs/few_select.bend as S
import ../../../../Compiler/Flat/proofs/few_flat.bend as F
import ../../../../Compiler/Flat/proofs/few_code.bend as C
import ../../../../Compiler/Flat/proofs/few_defs.bend as D
import ../../../../Compiler/Flat/proofs/few_naive.bend as R
import ../../../../Compiler/Flat/proofs/few_terms.bend as T
import ../../../../Compiler/Flat/proofs/few_sums.bend as M
import ../../../../Compiler/Flat/proofs/whole_plain.bend as Who
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as Se
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Gn
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../impl.bend as Sb
import ./status.bend as St
import ../../../shared/proofs/walk_homes.bend as We
import ./walk_prog.bend as Wp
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
      Li.lin([Bool.pick(Nat, b, 0n, 1n), Miss(rest, t), M.Len(rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, {==},
        (pick.le1(b), (miss.le(rest, t), {==})))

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
      Li.lin([Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t2)), 0n, 1n),
              Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n),
              Miss(rest, t2), Miss(rest, t)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==},
        (miss.set.one(Sd.Name.is_eq(x, k), x, k, v, t, {==}), (miss.set.le(rest, t, k, v), {==})))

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
      Li.lin([Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t2)), 0n, 1n),
              Bool.pick(Nat, Maybe.is_some(&2, U32, Nm.Trie.get(U32, x, t)), 0n, 1n),
              Miss(rest, t2), Miss(rest, t)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==},
        (h1, (h2, {==})))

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
          Li.lin([U32.to_nat(n), Miss(xs, t), bound, U32.to_nat(lim)],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
             Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==},
            (hinv, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
      +einc = Ta.inc.to(n, lim, u32.lt.of(n, lim, hn_lt))
      +t2 = Nm.Trie.set(U32, k, Some{n}, t)
      %Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc) :
        {Nat.is_le(Nat.add(_, Miss(xs, t2)), bound) == True{} : Bool}
      Li.lin([U32.to_nat(n), Miss(xs, t2), Miss(xs, t), bound],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{3n}, {==},
        (miss.set(xs, t, k, n, hin, enone), (hinv, {==})))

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
      Li.lin([U32.to_nat(n), Miss(xs, t), bound],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
        Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (h, {==}))

def inv.init(+xs: N.Keys(), +bound: Nat, ls: Lk.Labels,
  hle: {Nat.is_le(Nat.add(Labels.len(ls), M.Len(xs)), bound) == True{} : Bool}) -> Inv(xs, bound, ls):
  match ls hle:
    case Lk.Labels{+t, +n} h:
      Li.lin([U32.to_nat(n), Miss(xs, t), M.Len(xs), bound],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}, {==}, (miss.le(xs, t), (h, {==})))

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
      Li.lin([Labels.len(ls), bound], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}],
        Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (h, {==}))
    case Con{Cd.Word32.label{+k}, +rest} +h:
      +hlt = K.le.lt(Labels.len(ls), U32.to_nat(lim),
        Li.lin([Labels.len(ls), Ws.labs(rest), bound, U32.to_nat(lim)],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==},
          (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
      labels.words.count(rest, Lk.Labels.with(ls, k), bound, lim, hlim,
        Li.lin([Labels.len(Lk.Labels.with(ls, k)), Labels.len(ls), Ws.labs(rest), bound],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==},
          (labels.with.one(ls, k, lim, hlt), (h, {==}))))
    case Con{Cd.Word32.high{+k, _}, +rest} +h:
      +hlt = K.le.lt(Labels.len(ls), U32.to_nat(lim),
        Li.lin([Labels.len(ls), Ws.labs(rest), bound, U32.to_nat(lim)],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==},
          (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
      labels.words.count(rest, Lk.Labels.with(ls, k), bound, lim, hlim,
        Li.lin([Labels.len(Lk.Labels.with(ls, k)), Labels.len(ls), Ws.labs(rest), bound],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==},
          (labels.with.one(ls, k, lim, hlt), (h, {==}))))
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
      Li.lin([Labels.len(ls), bound], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}],
        Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (h, {==}))
    case Con{Cd.Body{_, _, _, +ws}, +rest} +h:
      +b1 = Nat.add(Labels.len(ls), Ws.labs(ws))
      +hlim1 : {Nat.is_lt(b1, U32.to_nat(lim)) == True{} : Bool} =
        K.le.lt(b1, U32.to_nat(lim),
          Li.lin([Labels.len(ls), Ws.labs(ws), Bodies.labs(rest), bound, U32.to_nat(lim)],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}},
             Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}],
            Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}, {==},
            (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
      +hw = labels.words.count(ws, ls, b1, lim, hlim1, K.le.refl(b1))
      labels.of.count(rest, Lk.Labels.words(ws, ls), bound, lim, hlim,
        Li.lin([Labels.len(Lk.Labels.words(ws, ls)), Labels.len(ls), Ws.labs(ws), Bodies.labs(rest), bound],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hw, (h, {==}))))

def labels.of.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +ls: Lk.Labels) ->
  {Lk.Labels.of(List.append(&2, Cd.Body, xs, ys), ls) == Lk.Labels.of(ys, Lk.Labels.of(xs, ls)) : Lk.Labels}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      labels.of.app(rest, ys, Lk.Labels.words(ws, ls))

# SPIR-V Code preserves label membership (Sp.Ins.only -> Body.only)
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

def Sp.Test.only(o: Nt.Test, +xs: N.Keys()) -> Data:
  match o:
    case Nt.Test.ctor{+k}:
      N.In(xs, k)
    case Nt.Test.exact{+k, _}:
      N.In(xs, k)
    case Nt.Test.lab{+k}:
      N.In(xs, k)
    case _:
      Unit

def Sp.Exp.only(e: Nt.Exp, +xs: N.Keys()) -> Data:
  match e:
    case Nt.Exp.imm{w}:
      E.Wd.only(w, xs)
    case Nt.Exp.load{x, _}:
      Sp.Exp.only(x, xs)
    case Nt.Exp.field{_, x, _}:
      Sp.Exp.only(x, xs)
    case Nt.Exp.byte{x, y}:
      K.P2(Sp.Exp.only(x, xs), Sp.Exp.only(y, xs))
    case Nt.Exp.op{_, x, y}:
      K.P2(Sp.Exp.only(x, xs), Sp.Exp.only(y, xs))
    case Nt.Exp.if{o, x, y, a, b}:
      K.P2(Sp.Test.only(o, xs), K.P2(Sp.Exp.only(x, xs), K.P2(Sp.Exp.only(y, xs), K.P2(Sp.Exp.only(a, xs), Sp.Exp.only(b, xs)))))
    case _:
      Unit

def Sp.Exps.only(es: List<&2, Nt.Exp>, +xs: N.Keys()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      K.P2(Sp.Exp.only(e, xs), Sp.Exps.only(rest, xs))

def Sp.Ins.only(c: Nt.Ins, +xs: N.Keys()) -> Data:
  match c:
    case Nt.Ins.let{e, d}:
      K.P2(Sp.Exp.only(e, xs), Sp.Ins.only(d, xs))
    case Nt.Ins.if{o, x, y, h, m}:
      K.P2(Sp.Test.only(o, xs), K.P2(Sp.Exp.only(x, xs), K.P2(Sp.Exp.only(y, xs), K.P2(Sp.Ins.only(h, xs), Sp.Ins.only(m, xs)))))
    case Nt.Ins.cell{t, es, d}:
      K.P2(E.Cell.only(t, xs), K.P2(Sp.Exps.only(es, xs), Sp.Ins.only(d, xs)))
    case Nt.Ins.call{_, es, d}:
      K.P2(Sp.Exps.only(es, xs), Sp.Ins.only(d, xs))
    case Nt.Ins.fix{o, x, y, a, _, es, d}:
      K.P2(Sp.Test.only(o, xs), K.P2(Sp.Exp.only(x, xs), K.P2(Sp.Exp.only(y, xs), K.P2(Sp.Exp.only(a, xs), K.P2(Sp.Exps.only(es, xs), Sp.Ins.only(d, xs))))))
    case Nt.Ins.jump{_, es}:
      Sp.Exps.only(es, xs)
    case Nt.Ins.goto{e, es}:
      K.P2(Sp.Exp.only(e, xs), Sp.Exps.only(es, xs))
    case Nt.Ins.ret{e}:
      Sp.Exp.only(e, xs)
    case Nt.Ins.trap{}:
      Unit
    case Nt.Ins.store{a, _, e, d}:
      K.P2(Sp.Exp.only(a, xs), K.P2(Sp.Exp.only(e, xs), Sp.Ins.only(d, xs)))
    case Nt.Ins.set{_, e, d}:
      K.P2(Sp.Exp.only(e, xs), Sp.Ins.only(d, xs))
    case Nt.Ins.put{a, x, e, d}:
      K.P2(Sp.Exp.only(a, xs), K.P2(Sp.Exp.only(x, xs), K.P2(Sp.Exp.only(e, xs), Sp.Ins.only(d, xs))))
    case Nt.Ins.grow{e, d}:
      K.P2(Sp.Exp.only(e, xs), Sp.Ins.only(d, xs))
    case Nt.Ins.flat_get{e, d}:
      K.P2(Sp.Exp.only(e, xs), Sp.Ins.only(d, xs))
    case Nt.Ins.flat_set{a, e, d}:
      K.P2(Sp.Exp.only(a, xs), K.P2(Sp.Exp.only(e, xs), Sp.Ins.only(d, xs)))
    case Nt.Ins.flat_grow{e, d}:
      K.P2(Sp.Exp.only(e, xs), Sp.Ins.only(d, xs))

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
  ho: Sp.Test.only(o, xs), +hx: Ref.only(x, xs), +hy: Ref.only(y, xs)) -> Steps.only(Cd.Test.steps(o, x, y), xs):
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

def exp.ref.only(e: Nt.Exp, +ok: Bool, +t: Nat, -xs: N.Keys(), he: Sp.Exp.only(e, xs)) ->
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
  he: Sp.Exp.only(e, xs), +hr: Out.only(r, xs)) -> Out.only(Cd.Exp.put(e, d, t, r), xs):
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
    case Nt.Exp.field{+k, +x, +i} +hx:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ho = field.put.only(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, xs, exp.ref.only(x, False{}, t, xs, hx), hr)
      pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), xs, ho, exp.put.only(x, t, t, o, xs, hx, ho))
    case Nt.Exp.byte{+x, +y} Tuple{+hx, +hy}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +ho = give.only(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, xs, exp.ref.only(x, True{}, t, xs, hx), exp.ref.only(y, ok, u, xs, hy), hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +hp = pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), xs, ho, exp.put.only(y, u, u, o, xs, hy, ho))
      pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), xs, hp, exp.put.only(x, t, t, p, xs, hx, hp))
    case Nt.Exp.op{+op, +x, +y} Tuple{+hx, +hy}:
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
  he: Sp.Exp.only(e, xs), +hr: Out.only(r, xs)) -> Out.only(Cd.Exp.need(e, ok, t, r), xs):
  pick.out.only(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), xs, hr, exp.put.only(e, t, t, r, xs, he, hr))

def args.one.only(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hx: Sp.Exp.only(x, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Args.one(one, x, i, t, r), xs):
  exp.need.only(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), xs, hx,
    put.only(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, xs, exp.ref.only(x, True{}, t, xs, hx), Unit{}, hr))

def args.two.only(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hx: Sp.Exp.only(x, xs), +hy: Sp.Exp.only(y, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Args.two(two, x, y, i, t, r), xs):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  exp.need.only(x, True{}, t, Cd.Exp.need(y, ok, u, o), xs, hx,
    exp.need.only(y, ok, u, o, xs, hy, put.only(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r, xs,
      exp.ref.only(x, True{}, t, xs, hx), exp.ref.only(y, ok, u, xs, hy), hr)))

def jump.put.only(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hf: W32.only(f, xs), hes: Sp.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Jump.put(es, f, i, t, r), xs):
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
  +hg: Sp.Exp.only(g, xs), +hn: W32.only(n, xs), hes: Sp.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Goto.put(es, g, n, i, t, r), xs):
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
  +hf: Ref.only(f, xs), hes: Sp.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Call.put(es, f, d, i, t, r), xs):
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
  hes: Sp.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Exps.need(es, t, r), xs):
  match es hes:
    case Nil{} _:
      hr
    case Con{+e, +rest} Tuple{he, hrest}:
      exp.need.only(e, False{}, t, Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r), xs, he,
        exps.need.only(rest, Cd.Exp.next(e, False{}, t), r, xs, hrest, hr))

def fields.put.only(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  hes: Sp.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Fields.put(es, i, t, r), xs):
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
  +hx: Sp.Exp.only(x, xs), +hy: Sp.Exp.only(y, xs), hr: Out.only(r, xs)) ->
  Out.only(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r))), xs):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  exp.need.only(x, True{}, i, Cd.Exp.need(y, ok, u, o), xs, hx,
    exp.need.only(y, ok, u, o, xs, hy, put.only(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, xs,
      exp.ref.only(x, True{}, i, xs, hx), exp.ref.only(y, ok, u, xs, hy), hr)))

def cell.fields.only(ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, -xs: N.Keys(),
  hes: Sp.Exps.only(es, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Cell.fields(ty, es, i, r), xs):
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

def grow.put.only(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out, -xs: N.Keys(),
  +hx: Ref.only(x, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Grow.put(b, x, d, t, r), xs):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +hno = give.only(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r, xs, (Unit{}, Unit{}), Unit{}, hr)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +hyes = give.only(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)), xs, Unit{}, Unit{},
    out.ins.only(Cd.Go(Cd.Out.count(r), no), Cd.Instr{Ma.Op.set{}, l, Cd.Ref.any{}, 0, Cd.Word32.k{p}}, xs, (Unit{}, (Unit{}, Unit{})),
      go.only(Cd.Out.count(r), no, xs, hno)))
  +n = Cd.Out.count(no)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)))
  +hask = out.ins.only(Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes)),
    Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}, xs, ((Unit{}, Unit{}), (Unit{}, Unit{})),
    out.ins.only(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes),
      Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}}, xs, (Unit{}, (Unit{}, Unit{})),
      test.only(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n, yes, xs, Unit{}, Unit{}, hyes)))
  test.only(Ma.Op.lt{}, x, Cd.Const(65536, 0), n,
    Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n,
      Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)))), xs,
    hx, (Unit{}, Unit{}),
    give.only(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n,
      Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask))), xs,
      Unit{}, hx,
      test.only(Ma.Op.lt{}, l, Cd.Const(65536, 0), n,
        Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)), xs,
        Unit{}, (Unit{}, Unit{}),
        test.only(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask), xs,
          Unit{}, Unit{}, give.only(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask, xs, Unit{}, Unit{}, hask)))))

def ins.code.only(c: Nt.Ins, +n: Nat, +r: Cd.Out, -xs: N.Keys(),
  hc: Sp.Ins.only(c, xs), hr: Out.only(r, xs)) -> Out.only(Cd.Ins.code(c, n, r), xs):
  match c hc:
    case Nt.Ins.let{+e, +d} Tuple{he, hd}:
      exp.put.only(e, n, n, Cd.Ins.code(d, 1n+n, r), xs, he, ins.code.only(d, 1n+n, r, xs, hd, hr))
    case Nt.Ins.if{+op, +x, +y, +a, +b} Tuple{hop, Tuple{+hx, Tuple{+hy, Tuple{ha, hb}}}}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +hm = ins.code.only(b, n, r, xs, hb, hr)
      +h = Cd.Ins.code(a, n, m)
      +hh = ins.code.only(a, n, m, xs, ha, hm)
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hst = steps.put.only(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, xs,
        test.steps.only(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), xs, hop, exp.ref.only(x, True{}, n, xs, hx), exp.ref.only(y, ok, u, xs, hy)), hh)
      exp.need.only(x, True{}, n, Cd.Exp.need(y, ok, u, st), xs, hx, exp.need.only(y, ok, u, st, xs, hy, hst))
    case Nt.Ins.cell{+ty, +es, +d} Tuple{hty, Tuple{hes, hd}}:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, Cd.Ins.code(d, 1n+n, r))
      cell.fields.only(ty, es, n, g, xs, hes,
        give.only(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, Cd.Ins.code(d, 1n+n, r), xs,
          (Unit{}, Unit{}), (Unit{}, ptr.high.only(ty, False{}, True{}, xs, hty)), ins.code.only(d, 1n+n, r, xs, hd, hr)))
    case Nt.Ins.call{+u, +es, +d} Tuple{hes, hd}:
      call.put.only(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, Cd.Ins.code(d, 1n+n, r), xs,
        (Unit{}, Unit{}), hes, ins.code.only(d, 1n+n, r, xs, hd, hr))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d} Tuple{hop, Tuple{+hx, Tuple{+hy, Tuple{ha, Tuple{hes, hd}}}}}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +hq = ins.code.only(d, 1n+n, r, xs, hd, hr)
      +m0 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q))
      +hm0 = test.only(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q), xs,
        Unit{}, (Unit{}, Unit{}), put.only(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q, xs, (Unit{}, Unit{}), Unit{}, hq))
      +m = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, m0)
      +hm = call.put.only(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, m0, xs, (Unit{}, Unit{}), hes, hm0)
      +h = Cd.Exp.put(a, n, n, Cd.Go(Cd.Out.count(q), m))
      +hh = exp.put.only(a, n, n, Cd.Go(Cd.Out.count(q), m), xs, ha, go.only(Cd.Out.count(q), m, xs, hm))
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hst = steps.put.only(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, xs,
        test.steps.only(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), xs, hop, exp.ref.only(x, True{}, n, xs, hx), exp.ref.only(y, ok, u, xs, hy)), hh)
      exp.need.only(x, True{}, n, Cd.Exp.need(y, ok, u, st), xs, hx, exp.need.only(y, ok, u, st, xs, hy, hst))
    case Nt.Ins.store{+a, +i, +e, +d} Tuple{+ha, Tuple{+he, hd}}:
      +u = Cd.Exp.next(a, False{}, n)
      +o = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r))
      exp.need.only(a, False{}, n, Cd.Exp.need(e, True{}, u, o), xs, ha,
        exp.need.only(e, True{}, u, o, xs, he,
          put.only(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r), xs,
            exp.ref.only(a, False{}, n, xs, ha), exp.ref.only(e, True{}, u, xs, he), ins.code.only(d, n, r, xs, hd, hr))))
    case Nt.Ins.set{+i, +e, +d} Tuple{+he, hd}:
      +o = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), Cd.Ins.code(d, n, r))
      exp.need.only(e, True{}, n, o, xs, he,
        out.ins.only(Cd.Ins.code(d, n, r), Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}, xs,
          (exp.ref.only(e, True{}, n, xs, he), (Unit{}, Unit{})), ins.code.only(d, n, r, xs, hd, hr)))
    case Nt.Ins.put{+a, +x, +e, +d} Tuple{+ha, Tuple{+hx, Tuple{+he, hd}}}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +o1 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r))
      +ho1 = put.only(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r), xs,
        Unit{}, exp.ref.only(e, True{}, 1n+n, xs, he), ins.code.only(d, n, r, xs, hd, hr))
      +o2 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, Cd.Exp.need(e, True{}, 1n+n, o1))
      +ho2 = give.only(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, Cd.Exp.need(e, True{}, 1n+n, o1), xs,
        exp.ref.only(a, True{}, n, xs, ha), exp.ref.only(x, ok, u, xs, hx), exp.need.only(e, True{}, 1n+n, o1, xs, he, ho1))
      exp.need.only(a, True{}, n, Cd.Exp.need(x, ok, u, o2), xs, ha, exp.need.only(x, ok, u, o2, xs, hx, ho2))
    case Nt.Ins.grow{+e, +d} Tuple{+he, hd}:
      exp.need.only(e, False{}, n, Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r)), xs, he,
        grow.put.only(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r), xs, exp.ref.only(e, False{}, n, xs, he), ins.code.only(d, 1n+n, r, xs, hd, hr)))
    case Nt.Ins.flat_get{+e, +d} Tuple{+he, hd}:
      +o = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r))
      exp.need.only(e, True{}, n, o, xs, he,
        give.only(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r), xs,
          exp.ref.only(e, True{}, n, xs, he), Unit{}, ins.code.only(d, 1n+n, r, xs, hd, hr)))
    case Nt.Ins.flat_set{+a, +e, +d} Tuple{+ha, Tuple{+he, hd}}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +o = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r))
      exp.need.only(a, True{}, n, Cd.Exp.need(e, ok, u, o), xs, ha,
        exp.need.only(e, ok, u, o, xs, he,
          put.only(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r), xs,
            exp.ref.only(a, True{}, n, xs, ha), exp.ref.only(e, ok, u, xs, he), ins.code.only(d, n, r, xs, hd, hr))))
    case Nt.Ins.flat_grow{+e, +d} Tuple{+he, hd}:
      exp.need.only(e, False{}, n, Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r)), xs, he,
        grow.put.only(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r), xs, exp.ref.only(e, False{}, n, xs, he), ins.code.only(d, 1n+n, r, xs, hd, hr)))
    case Nt.Ins.jump{+f, +es} hes:
      jump.put.only(es, Cd.Word32.fn{f}, 0n, n, r, xs, Unit{}, hes, hr)
    case Nt.Ins.goto{+e, +es} Tuple{he, hes}:
      goto.put.only(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, xs, he, Unit{}, hes, hr)
    case Nt.Ins.ret{+e} +he:
      exp.need.only(e, True{}, n, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r), xs, he,
        put.only(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r, xs, exp.ref.only(e, True{}, n, xs, he), Unit{}, hr))
    case Nt.Ins.trap{} _:
      out.ins.only(r, Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, xs, (Unit{}, (Unit{}, Unit{})), hr)

def Fun.ins(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

def fun.body.only(f: Nt.Fun, -xs: N.Keys(), hf: Sp.Ins.only(Fun.ins(f), xs)) ->
  Body.only(Cd.Fun.body(f), xs):
  match f hf:
    case Nt.Fun{+g, +n, +c} hc:
      out.body.only(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n, xs, ins.code.only(c, n, Cd.Out{0, n, Nil{}}, xs, hc, Unit{}))

# Select preserves label membership (S.Blocks.only -> Bodies.only)
# ----------------------------------------------------------------

def Sp.Opt.only(m: Maybe<&2, Nt.Exp>, +xs: N.Keys()) -> Data:
  match m:
    case Some{e}:
      Sp.Exp.only(e, xs)
    case None{}:
      Unit

def sp.or.any(m: Maybe<&2, Nt.Exp>, -xs: N.Keys(), h: Sp.Opt.only(m, xs)) -> Sp.Exp.only(Sl.Exp.or(m), xs):
  match m h:
    case Some{_} he:
      he
    case None{} _:
      Unit{}

def sp.get(es: List<&2, Nt.Exp>, i: Nat, -xs: N.Keys(), h: Sp.Exps.only(es, xs)) -> Sp.Opt.only(List.get(&2, Nt.Exp, es, i), xs):
  match es i h:
    case Nil{} 0n _:
      Unit{}
    case Nil{} 1n+_ _:
      Unit{}
    case Con{_, _} 0n Tuple{a, _}:
      a
    case Con{_, +rest} 1n+p Tuple{_, b}:
      sp.get(rest, p, xs, b)

def Sp.Env.only(env: Sl.Env, +xs: N.Keys()) -> Data:
  match env:
    case Sl.Env{_, es}:
      Sp.Exps.only(es, xs)

def sp.at(env: Sl.Env, +i: Nat, -xs: N.Keys(), h: Sp.Env.only(env, xs)) -> Sp.Exp.only(Sl.Env.at(env, i), xs):
  match env h:
    case Sl.Env{+n, +es} hes:
      sp.or.any(List.get(&2, Nt.Exp, es, Nat.sub(n, 1n+i)), xs, sp.get(es, Nat.sub(n, 1n+i), xs, hes))

def sp.snoc(env: Sl.Env, -e: Nt.Exp, -xs: N.Keys(), h: Sp.Env.only(env, xs), g: Sp.Exp.only(e, xs)) -> Sp.Env.only(Sl.Env.snoc(env, e), xs):
  match env h:
    case Sl.Env{_, _} hes:
      (g, hes)

def sp.with(es: List<&2, Nt.Exp>, +env: Sl.Env, -xs: N.Keys(), a: Sp.Exps.only(es, xs), h: Sp.Env.only(env, xs)) -> Sp.Env.only(Sl.Env.with(es, env), xs):
  match es a:
    case Nil{} _:
      h
    case Con{+e, +rest} Tuple{i, j}:
      sp.with(rest, Sl.Env.snoc(env, e), xs, j, sp.snoc(env, e, xs, h, i))

def sp.env.of(+es: List<&2, Nt.Exp>, -xs: N.Keys(), a: Sp.Exps.only(es, xs)) -> Sp.Env.only(Sl.Env.of(es), xs):
  sp.with(es, Sl.Env{0n, Nil{}}, xs, a, Unit{})

def sp.atom(+env: Sl.Env, a: Fl.Atom, -xs: N.Keys(), h: Sp.Env.only(env, xs), g: S.Atom.only(a, xs)) -> Sp.Exp.only(Sl.Atom.exp(env, a), xs):
  match a g:
    case Fl.Atom.loc{+i} _:
      sp.at(env, i, xs, h)
    case Fl.Atom.imm{+v} hv:
      S.wd(v, xs, hv)

def sp.atoms(+env: Sl.Env, as: List<&2, Fl.Atom>, -xs: N.Keys(), +h: Sp.Env.only(env, xs), g: S.Atoms.only(as, xs)) -> Sp.Exps.only(Sl.Atom.exps(env, as), xs):
  match as g:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{i, j}:
      (sp.atom(env, a, xs, h, i), sp.atoms(env, rest, xs, h, j))

def sp.app(es: List<&2, Nt.Exp>, -fs: List<&2, Nt.Exp>, -xs: N.Keys(), h: Sp.Exps.only(es, xs), g: Sp.Exps.only(fs, xs)) -> Sp.Exps.only(List.append(&2, Nt.Exp, es, fs), xs):
  match es h:
    case Nil{} _:
      g
    case Con{_, +rest} Tuple{i, j}:
      (i, sp.app(rest, fs, xs, j, g))

def sp.locs(n: Nat, +i: Nat, -es: List<&2, Nt.Exp>, -xs: N.Keys(), h: Sp.Exps.only(es, xs)) -> Sp.Exps.only(Sl.Exp.locs(n, i, es), xs):
  match n:
    case 0n:
      h
    case 1n+p:
      (Unit{}, sp.locs(p, 1n+i, es, xs, h))

def sp.loads(n: Nat, +l: Nat, +i: Nat, -xs: N.Keys()) -> Sp.Exps.only(Sl.Exp.loads(n, l, i), xs):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (Unit{}, sp.loads(p, l, 1n+i, xs))

def sp.held(n: Nat, -x: Nt.Exp, +l: Nat, +i: Nat, -xs: N.Keys(), h: Sp.Exp.only(x, xs)) -> Sp.Exps.only(Sl.Held.env(n, x, l, i), xs):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (h, sp.loads(p, l, i, xs))

def sp.exp.code(-e: Nt.Exp, -xs: N.Keys(), +h: Sp.Exp.only(e, xs)) -> Sp.Exp.only(Sl.Exp.code(e), xs):
  (Unit{}, (h, (Unit{}, (h, h))))

def sp.give(-e: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), h: Sp.Exp.only(e, xs), +g: Sp.Exp.only(k, xs)) -> Sp.Ins.only(Sl.Ins.give(e, k), xs):
  (g, (h, (g, Unit{})))

def sp.words(d: Bool, -f: Nt.Exp, -x: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), hf: Sp.Exp.only(f, xs), hx: Sp.Exp.only(x, xs), hk: Sp.Exp.only(k, xs)) -> Sp.Exps.only(Sl.Call.words(d, f, x, k), xs):
  match d:
    case False{}:
      (hf, (hx, (hk, Unit{})))
    case True{}:
      (hf, (hx, (hk, (Unit{}, Unit{}))))

def sp.app.any(+d: Bool, -f: Nt.Exp, -x: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), +hf: Sp.Exp.only(f, xs), hx: Sp.Exp.only(x, xs), hk: Sp.Exp.only(k, xs)) ->
  Sp.Ins.only(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, k)}, Sl.Ins.stuck()}, xs):
  (Unit{}, (hf, (Unit{}, ((sp.exp.code(f, xs, hf), sp.words(d, f, x, k, xs, hf, hx, hk)), Unit{}))))

def sp.ins.app(+d: Bool, f: Nt.Exp, -x: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), hf: Sp.Exp.only(f, xs), hx: Sp.Exp.only(x, xs), hk: Sp.Exp.only(k, xs)) -> Sp.Ins.only(Sl.Ins.app(d, f, x, k), xs):
  match f:
    case Nt.Exp.imm{Nt.Wd.fun{+g}}:
      (Unit{}, sp.words(d, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k, xs, Unit{}, hx, hk))
    case Nt.Exp.loc{+a}:
      sp.app.any(d, Nt.Exp.loc{a}, x, k, xs, hf, hx, hk)
    case Nt.Exp.reg{+a}:
      sp.app.any(d, Nt.Exp.reg{a}, x, k, xs, hf, hx, hk)
    case Nt.Exp.load{+a, +b}:
      sp.app.any(d, Nt.Exp.load{a, b}, x, k, xs, hf, hx, hk)
    case Nt.Exp.field{+a, +b, +c}:
      sp.app.any(d, Nt.Exp.field{a, b, c}, x, k, xs, hf, hx, hk)
    case Nt.Exp.byte{+a, +b}:
      sp.app.any(d, Nt.Exp.byte{a, b}, x, k, xs, hf, hx, hk)
    case Nt.Exp.op{+a, +b, +c}:
      sp.app.any(d, Nt.Exp.op{a, b, c}, x, k, xs, hf, hx, hk)
    case Nt.Exp.if{+a, +b, +c, +i, +j}:
      sp.app.any(d, Nt.Exp.if{a, b, c, i, j}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.ptr{+a, +b, +c, +uw}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.ptr{a, b, c, uw}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.ctor{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.ctor{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.odd{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.odd{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.lab{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.lab{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.rfl{}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.opq{}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.nil{}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.nat{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.nat{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.word{+a, +b}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.word{a, b}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.u32{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.u32{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.exp{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.exp{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.none{}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.none{}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.hdr{+a, +b}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.hdr{a, b}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.fwd{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.fwd{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.adr{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.adr{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.num{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.num{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.slot{+a, +b}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.slot{a, b}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.raw{+a}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.raw{a}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, x, k, xs, hf, hx, hk)
    case Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw}}:
      sp.app.any(d, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw}}, x, k, xs, hf, hx, hk)

def sp.eval(-e: Nt.Exp, -k: Nt.Exp, -xs: N.Keys(), +h: Sp.Exp.only(e, xs), +g: Sp.Exp.only(k, xs)) -> Sp.Ins.only(Sl.Ins.eval(e, k), xs):
  (Unit{}, (h, (Unit{}, (sp.give(e, k, xs, h, g), (Unit{}, (h, (Unit{}, ((sp.exp.code(e, xs, h), (h, (g, Unit{}))), (h, (g, Unit{}))))))))))

def sp.pair(-e: Nt.Exp, -c: Nt.Ins, -xs: N.Keys(), +h: Sp.Exp.only(e, xs), g: Sp.Ins.only(c, xs)) -> Sp.Ins.only(Sl.Ins.pair(e, c), xs):
  (Unit{}, (h, (Unit{}, (h, ((h, Unit{}), g)))))

def sp.norm(-e: Nt.Exp, -c: Nt.Ins, -xs: N.Keys(), +h: Sp.Exp.only(e, xs), g: Sp.Ins.only(c, xs)) -> Sp.Ins.only(Sl.Ins.norm(e, c), xs):
  (Unit{}, (h, (Unit{}, (h, ((h, Unit{}), g)))))

def sp.first(d: Bool, -xs: N.Keys()) -> Sp.Test.only(Sl.Test.first(d), xs):
  match d:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def sp.fields(n: Nat, +k: N.Key(), -e: Nt.Exp, +i: Nat, -c: Nt.Ins, -xs: N.Keys(), +h: Sp.Exp.only(e, xs), g: Sp.Ins.only(c, xs)) -> Sp.Ins.only(Sl.Ins.fields(n, k, e, i, c), xs):
  match n:
    case 0n:
      g
    case 1n+p:
      (h, sp.fields(p, k, e, 1n+i, c, xs, h, g))

def sp.hold(es: List<&2, Nt.Exp>, -w: Nt.Wd, -t: Nt.Cell, -f: Nt.Fn, -c: Nt.Ins, -xs: N.Keys(), h: Sp.Exps.only(es, xs), a: E.Wd.only(w, xs), b: E.Cell.only(t, xs), g: Sp.Ins.only(c, xs)) -> Sp.Ins.only(Sl.Hold.cell(es, w, t, f, c), xs):
  match es:
    case Nil{}:
      (a, g)
    case Con{_, _}:
      (b, ((Unit{}, h), g))

def sp.op(o: Fl.Op, +env: Sl.Env, +l: Nat, -c: Nt.Ins, -xs: N.Keys(), +h: Sp.Env.only(env, xs), a: S.Op.only(o, xs), g: Sp.Ins.only(c, xs)) -> Sp.Ins.only(Sl.Op.ins(o, env, l, c), xs):
  match o a:
    case Fl.Op.tup{_, +x, +y} Tuple{i, j}:
      (Unit{}, ((sp.atom(env, x, xs, h, i), (sp.atom(env, y, xs, h, j), Unit{})), g))
    case Fl.Op.con{+x, +y} Tuple{i, j}:
      ((sp.atom(env, x, xs, h, i), (sp.atom(env, y, xs, h, j), Unit{})), g)
    case Fl.Op.fun{+f, +as} ha:
      sp.hold(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, xs, sp.atoms(env, as, xs, h, ha), Unit{}, Unit{}, g)
    case Fl.Op.exp{+f, +as} ha:
      sp.hold(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, xs, sp.atoms(env, as, xs, h, ha), Unit{}, Unit{}, g)
    case Fl.Op.ctor{+k, +as} ha:
      K.ff(Sp.Ins.only(Sl.Op.ins(Fl.Op.ctor{k, as}, env, l, c), xs), ha)
    case Fl.Op.prim{+p, +x, +y} ha:
      K.ff(Sp.Ins.only(Sl.Op.ins(Fl.Op.prim{p, x, y}, env, l, c), xs), ha)
    case Fl.Op.pick{+r, +x, +y, +u, +v} ha:
      K.ff(Sp.Ins.only(Sl.Op.ins(Fl.Op.pick{r, x, y, u, v}, env, l, c), xs), ha)
    case Fl.Op.whole{+x} ha:
      +ax = sp.atom(env, x, xs, h, ha)
      (Unit{}, (((Unit{}, (ax, (Unit{}, (ax, ax)))), ((Unit{}, (ax, (Unit{}, (ax, ax)))), Unit{})), ((Unit{}, (ax, (Unit{}, (Unit{}, ax)))), g)))

def Sp.Gen.only(g: Sl.Gen, +xs: N.Keys()) -> Data:
  match g:
    case Sl.Gen{c, _}:
      Sp.Ins.only(c, xs)

def sp.gen.with(g: Sl.Gen, -m: Nat, -f: Nt.Ins -> Nt.Ins, -xs: N.Keys(), h: Sp.Gen.only(g, xs), k: @+c: Nt.Ins -> Sp.Ins.only(c, xs) -> Sp.Ins.only(f(c), xs)) -> Sp.Gen.only(Sl.Gen.with(g, m, f), xs):
  match g h:
    case Sl.Gen{+c, _} hc:
      k(c, hc)

def sp.gen.twice(-m: Nat, g: Sl.Gen, -f: Nt.Ins -> Nt.Ins, -d: Nt.Ins -> Nt.Ins, -xs: N.Keys(), h: Sp.Gen.only(g, xs), k: @+c: Nt.Ins -> Sp.Ins.only(c, xs) -> Sp.Ins.only(d(f(c)), xs)) -> Sp.Gen.only(Sl.Gen.with(Sl.Gen.with(g, m, f), 0n, d), xs):
  match g h:
    case Sl.Gen{+c, _} hc:
      k(c, hc)

def sp.gen.or(g: Sl.Gen, h: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, -xs: N.Keys(), a: Sp.Gen.only(g, xs), b: Sp.Gen.only(h, xs), k: @+c: Nt.Ins -> @+d: Nt.Ins -> Sp.Ins.only(c, xs) -> Sp.Ins.only(d, xs) -> Sp.Ins.only(f(c, d), xs)) -> Sp.Gen.only(Sl.Gen.or(g, h, f), xs):
  match g h a b:
    case Sl.Gen{+c, _} Sl.Gen{+d, _} hc hd:
      k(c, d, hc, hd)

def sp.gen.or3(g: Sl.Gen, h: Sl.Gen, i: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, -xs: N.Keys(), a: Sp.Gen.only(g, xs), b: Sp.Gen.only(h, xs), c: Sp.Gen.only(i, xs),
  k: @+x: Nt.Ins -> @+y: Nt.Ins -> @+z: Nt.Ins -> Sp.Ins.only(x, xs) -> Sp.Ins.only(y, xs) -> Sp.Ins.only(z, xs) -> Sp.Ins.only(f(x, y, z), xs)) -> Sp.Gen.only(Sl.Gen.or3(g, h, i, f), xs):
  match g h i a b c:
    case Sl.Gen{+x, _} Sl.Gen{+y, _} Sl.Gen{+z, _} hx hy hz:
      k(x, y, z, hx, hy, hz)

def sp.arm.let(+r: Nat, +k: N.Key(), +e: Nt.Exp, +n: Nat, +env: Sl.Env, go: S.Go(), -xs: N.Keys(), h: Sp.Env.only(env, xs), he: Sp.Exp.only(e, xs), hg: @+v: Sl.Env -> @+m: Nat -> Sp.Env.only(v, xs) -> Sp.Gen.only(go(v, m), xs)) ->
  Sp.Gen.only(Sl.Gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e, 0n, c)), xs):
  +v = Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env)
  sp.gen.with(go(v, Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e, 0n, c), xs, hg(v, Nat.add(r, n), sp.with(Sl.Exp.locs(r, n, Nil{}), env, xs, sp.locs(r, n, Nil{}, xs, Unit{}), h)), +c => g => sp.fields(r, k, e, 0n, c, xs, he, g))

def sp.arm.none(s: Sl.Fields, +r: Nat, +k: N.Key(), e: Nt.Exp, +n: Nat, +env: Sl.Env, go: S.Go(), -xs: N.Keys(), h: Sp.Env.only(env, xs), he: Sp.Exp.only(e, xs), hg: @+v: Sl.Env -> @+m: Nat -> Sp.Env.only(v, xs) -> Sp.Gen.only(go(v, m), xs)) ->
  Sp.Gen.only(Sl.Arm.gen(s, Sl.Tree.none{}, r, k, e, n, env, go), xs):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      hg(Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), n, sp.with(Sl.Exp.loads(r, l, 0n), env, xs, sp.loads(r, l, 0n, xs), h))
    case Sl.Fields.load{} Nt.Exp.reg{+a}:
      sp.arm.let(r, k, Nt.Exp.reg{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.load{+a, +b}:
      sp.arm.let(r, k, Nt.Exp.load{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.field{+a, +b, +c}:
      sp.arm.let(r, k, Nt.Exp.field{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.byte{+a, +b}:
      sp.arm.let(r, k, Nt.Exp.byte{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.op{+a, +b, +c}:
      sp.arm.let(r, k, Nt.Exp.op{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      sp.arm.let(r, k, Nt.Exp.if{a, b, c, i, j}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.imm{+a}:
      sp.arm.let(r, k, Nt.Exp.imm{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} +e0:
      sp.arm.let(r, k, e0, n, env, go, xs, h, he, hg)

def sp.half(d: Bool, +l: Nat, -xs: N.Keys()) -> Sp.Exp.only(Sl.Exp.half(l, d), xs):
  match d:
    case True{}:
      (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))))
    case False{}:
      (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))))

def sp.env.two(+env: Sl.Env, +n: Nat, -xs: N.Keys(), h: Sp.Env.only(env, xs)) -> Sp.Env.only(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), xs):
  sp.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env, xs, (Unit{}, (Unit{}, Unit{})), h)

def sp.arm.node.any(+a: Nt.Exp, +n: Nat, +env: Sl.Env, go: S.Go(), -xs: N.Keys(), h: Sp.Env.only(env, xs), he: Sp.Exp.only(a, xs),
  hg: @+v: Sl.Env -> @+m: Nat -> Sp.Env.only(v, xs) -> Sp.Gen.only(go(v, m), xs)) ->
  Sp.Gen.only(Sl.Gen.with(Sl.Gen.with(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), 0n, S.Halves(n)), 0n, c0 => Nt.Ins.let{a, c0}), xs):
  sp.gen.twice(0n, go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), S.Halves(n), c0 => Nt.Ins.let{a, c0}, xs,
    hg(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, sp.env.two(env, 1n+n, xs, h)),
    +c0 => g => (he, (sp.half(True{}, n, xs), (sp.half(False{}, n, xs), g))))

def sp.arm.node(s: Sl.Fields, +r: Nat, +k: N.Key(), e: Nt.Exp, +n: Nat, +env: Sl.Env, go: S.Go(), -xs: N.Keys(), h: Sp.Env.only(env, xs), he: Sp.Exp.only(e, xs), hg: @+v: Sl.Env -> @+m: Nat -> Sp.Env.only(v, xs) -> Sp.Gen.only(go(v, m), xs)) ->
  Sp.Gen.only(Sl.Arm.gen(s, Sl.Tree.node{}, r, k, e, n, env, go), xs):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      sp.gen.with(go(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n), 0n, S.Halves(l), xs, hg(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n, sp.env.two(env, n, xs, h)), +c => g => (sp.half(True{}, l, xs), (sp.half(False{}, l, xs), g)))
    case Sl.Fields.load{} Nt.Exp.imm{+a}:
      sp.arm.node.any(Nt.Exp.imm{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.reg{+a}:
      sp.arm.node.any(Nt.Exp.reg{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.load{+a, +b}:
      sp.arm.node.any(Nt.Exp.load{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.field{+a, +b, +c}:
      sp.arm.node.any(Nt.Exp.field{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.byte{+a, +b}:
      sp.arm.node.any(Nt.Exp.byte{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.op{+a, +b, +c}:
      sp.arm.node.any(Nt.Exp.op{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      sp.arm.node.any(Nt.Exp.if{a, b, c, i, j}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      sp.gen.with(go(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n), 0n, S.Halves(l), xs, hg(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n, sp.env.two(env, n, xs, h)), +c => g => (sp.half(True{}, l, xs), (sp.half(False{}, l, xs), g)))
    case Sl.Fields.let{} Nt.Exp.imm{+a}:
      sp.arm.node.any(Nt.Exp.imm{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.reg{+a}:
      sp.arm.node.any(Nt.Exp.reg{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.load{+a, +b}:
      sp.arm.node.any(Nt.Exp.load{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.field{+a, +b, +c}:
      sp.arm.node.any(Nt.Exp.field{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.byte{+a, +b}:
      sp.arm.node.any(Nt.Exp.byte{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.op{+a, +b, +c}:
      sp.arm.node.any(Nt.Exp.op{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      sp.arm.node.any(Nt.Exp.if{a, b, c, i, j}, n, env, go, xs, h, he, hg)

def sp.arm.leaf.any(+a: Nt.Exp, +n: Nat, +env: Sl.Env, go: S.Go(), -xs: N.Keys(), h: Sp.Env.only(env, xs), he: Sp.Exp.only(a, xs),
  hg: @+v: Sl.Env -> @+m: Nat -> Sp.Env.only(v, xs) -> Sp.Gen.only(go(v, m), xs)) ->
  Sp.Gen.only(Sl.Gen.with(Sl.Gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Sl.Row.most(), S.Leaf(n)), 0n, c0 => Nt.Ins.let{a, c0}), xs):
  sp.gen.twice(Sl.Row.most(), go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), S.Leaf(n), c0 => Nt.Ins.let{a, c0}, xs,
    hg(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, sp.snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{})),
    +c0 => g => (he, (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g)))))))

def sp.arm.leaf(s: Sl.Fields, +r: Nat, +k: N.Key(), e: Nt.Exp, +n: Nat, +env: Sl.Env, go: S.Go(), -xs: N.Keys(), h: Sp.Env.only(env, xs), he: Sp.Exp.only(e, xs), hg: @+v: Sl.Env -> @+m: Nat -> Sp.Env.only(v, xs) -> Sp.Gen.only(go(v, m), xs)) ->
  Sp.Gen.only(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, k, e, n, env, go), xs):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      sp.gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n), Sl.Row.most(), S.Leaf(l), xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{})), +c => g => (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g))))))
    case Sl.Fields.load{} Nt.Exp.imm{+a}:
      sp.arm.leaf.any(Nt.Exp.imm{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.reg{+a}:
      sp.arm.leaf.any(Nt.Exp.reg{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.load{+a, +b}:
      sp.arm.leaf.any(Nt.Exp.load{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.field{+a, +b, +c}:
      sp.arm.leaf.any(Nt.Exp.field{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.byte{+a, +b}:
      sp.arm.leaf.any(Nt.Exp.byte{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.op{+a, +b, +c}:
      sp.arm.leaf.any(Nt.Exp.op{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.load{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      sp.arm.leaf.any(Nt.Exp.if{a, b, c, i, j}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      sp.gen.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n), Sl.Row.most(), S.Leaf(l), xs, hg(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{})), +c => g => (Unit{}, (Unit{}, (Unit{}, (Unit{}, ((Unit{}, Unit{}), g))))))
    case Sl.Fields.let{} Nt.Exp.imm{+a}:
      sp.arm.leaf.any(Nt.Exp.imm{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.reg{+a}:
      sp.arm.leaf.any(Nt.Exp.reg{a}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.load{+a, +b}:
      sp.arm.leaf.any(Nt.Exp.load{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.field{+a, +b, +c}:
      sp.arm.leaf.any(Nt.Exp.field{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.byte{+a, +b}:
      sp.arm.leaf.any(Nt.Exp.byte{a, b}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.op{+a, +b, +c}:
      sp.arm.leaf.any(Nt.Exp.op{a, b, c}, n, env, go, xs, h, he, hg)
    case Sl.Fields.let{} Nt.Exp.if{+a, +b, +c, +i, +j}:
      sp.arm.leaf.any(Nt.Exp.if{a, b, c, i, j}, n, env, go, xs, h, he, hg)

def sp.arm(t: Sl.Tree, +s: Sl.Fields, +r: Nat, +k: N.Key(), e: Nt.Exp, +n: Nat, +env: Sl.Env, go: S.Go(), -xs: N.Keys(), h: Sp.Env.only(env, xs), he: Sp.Exp.only(e, xs), hg: @+v: Sl.Env -> @+m: Nat -> Sp.Env.only(v, xs) -> Sp.Gen.only(go(v, m), xs)) ->
  Sp.Gen.only(Sl.Arm.gen(s, t, r, k, e, n, env, go), xs):
  match t:
    case Sl.Tree.none{}:
      sp.arm.none(s, r, k, e, n, env, go, xs, h, he, hg)
    case Sl.Tree.node{}:
      sp.arm.node(s, r, k, e, n, env, go, xs, h, he, hg)
    case Sl.Tree.leaf{}:
      sp.arm.leaf(s, r, k, e, n, env, go, xs, h, he, hg)

def sp.seen(t: Sl.Tree, +e: Nt.Exp, -xs: N.Keys(), h: S.Seen.only(t, xs), +he: Sp.Exp.only(e, xs)) -> Sp.Exp.only(Sl.Exp.seen(t, e), xs):
  match t h:
    case Sl.Tree.none{} _:
      he
    case Sl.Tree.leaf{} Tuple{a, b}:
      (Unit{}, (he, (Unit{}, ((Unit{}, ((he, Unit{}), (Unit{}, (a, b)))), he))))
    case Sl.Tree.node{} Tuple{a, b}:
      (Unit{}, (he, (Unit{}, ((Unit{}, ((he, Unit{}), (Unit{}, (a, b)))), he))))

def sp.arm.ins(only: Bool, -k: N.Key(), -n: Nat, -e: Nt.Exp, -a: Nt.Ins, -b: Nt.Ins, -c: Nt.Ins, -xs: N.Keys(), +hk: N.In(xs, k), +he: Sp.Exp.only(e, xs), ha: Sp.Ins.only(a, xs), hb: Sp.Ins.only(b, xs), hc: Sp.Ins.only(c, xs)) -> Sp.Ins.only(Sl.Arm.ins(only, k, n, e, a, b, c), xs):
  match only:
    case True{}:
      (hk, (he, (Unit{}, (ha, hc))))
    case False{}:
      (hk, (he, (Unit{}, ((Unit{}, (he, (Unit{}, (ha, hb)))), hc))))

def sp.code(c: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +n: Nat, -xs: N.Keys(), +h: Sp.Env.only(env, xs), +hk: Sp.Exp.only(k, xs), g: S.Code.only(c, xs)) -> Sp.Gen.only(Sl.Code.gen(c, env, k, n), xs):
  match c g:
    case Fl.Code.op{Fl.Op.whole{+x}, +d} Tuple{a, b}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{1n+n})
      sp.gen.with(Sl.Code.gen(d, env2, k, 2n+n), 2n, i => Sl.Whole.ins(Sl.Atom.exp(env, x), n, i), xs, sp.code(d, env2, k, 2n+n, xs, sp.snoc(env, Nt.Exp.loc{1n+n}, xs, h, Unit{}), hk, b), +i => j => sp.op(Fl.Op.whole{x}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.tup{+q_o, +a_o, +b_o}, +d} Tuple{a, b}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.tup{q_o, a_o, b_o}), i => Sl.Op.ins(Fl.Op.tup{q_o, a_o, b_o}, env, n, i), xs, sp.code(d, env2, k, 1n+n, xs, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => sp.op(Fl.Op.tup{q_o, a_o, b_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.con{+a_o, +b_o}, +d} Tuple{a, b}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.con{a_o, b_o}), i => Sl.Op.ins(Fl.Op.con{a_o, b_o}, env, n, i), xs, sp.code(d, env2, k, 1n+n, xs, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => sp.op(Fl.Op.con{a_o, b_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.ctor{+k_o, +as_o}, +d} Tuple{a, b}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.ctor{k_o, as_o}), i => Sl.Op.ins(Fl.Op.ctor{k_o, as_o}, env, n, i), xs, sp.code(d, env2, k, 1n+n, xs, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => sp.op(Fl.Op.ctor{k_o, as_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.fun{+f_o, +as_o}, +d} Tuple{a, b}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.fun{f_o, as_o}), i => Sl.Op.ins(Fl.Op.fun{f_o, as_o}, env, n, i), xs, sp.code(d, env2, k, 1n+n, xs, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => sp.op(Fl.Op.fun{f_o, as_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.exp{+f_o, +as_o}, +d} Tuple{a, b}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.exp{f_o, as_o}), i => Sl.Op.ins(Fl.Op.exp{f_o, as_o}, env, n, i), xs, sp.code(d, env2, k, 1n+n, xs, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => sp.op(Fl.Op.exp{f_o, as_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.prim{+p_o, +a_o, +b_o}, +d} Tuple{a, b}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.prim{p_o, a_o, b_o}), i => Sl.Op.ins(Fl.Op.prim{p_o, a_o, b_o}, env, n, i), xs, sp.code(d, env2, k, 1n+n, xs, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => sp.op(Fl.Op.prim{p_o, a_o, b_o}, env, n, i, xs, h, a, j))
    case Fl.Code.op{Fl.Op.pick{+r_o, +a_o, +b_o, +x_o, +y_o}, +d} Tuple{a, b}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Op.room(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}), i => Sl.Op.ins(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, i), xs, sp.code(d, env2, k, 1n+n, xs, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => sp.op(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, i, xs, h, a, j))
    case Fl.Code.push{+f, +as, +d} Tuple{a, b}:
      +m = Nat.add(2n, List.length(&2, Fl.Atom, as))
      sp.gen.with(Sl.Code.gen(d, env, Nt.Exp.loc{n}, 1n+n), m, i => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{m, f}}, Con{k, Sl.Atom.exps(env, as)}}, i}, xs, sp.code(d, env, Nt.Exp.loc{n}, 1n+n, xs, h, Unit{}, b),
        +i => j => (Unit{}, ((Unit{}, (hk, sp.atoms(env, as, xs, h, a))), j)))
    case Fl.Code.open{+a, +d} Tuple{a1, b}:
      +e = Sl.Atom.exp(env, a)
      +he = sp.atom(env, a, xs, h, a1)
      +env2 = Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env)
      sp.gen.with(Sl.Code.gen(d, env2, k, 2n+n), 0n, i => Nt.Ins.call{Sl.Rt.head(), [e], Nt.Ins.call{Sl.Rt.tail(), [e], i}}, xs, sp.code(d, env2, k, 2n+n, xs, sp.with(Sl.Exp.locs(2n, n, Nil{}), env, xs, sp.locs(2n, n, Nil{}, xs, Unit{}), h), hk, b),
        +i => j => ((he, Unit{}), ((he, Unit{}), j)))
    case Fl.Code.more{+a, +c1, +c2} Tuple{a1, Tuple{b1, b2}}:
      sp.gen.or(Sl.Code.gen(c1, env, k, n), Sl.Code.gen(c2, env, k, n), i => j => Nt.Ins.if{Nt.Test.nil{}, Sl.Atom.exp(env, a), Sl.Exp.any(), j, i}, xs, sp.code(c1, env, k, n, xs, h, hk, b1), sp.code(c2, env, k, n, xs, h, hk, b2),
        +i => +j => p => q => (Unit{}, (sp.atom(env, a, xs, h, a1), (Unit{}, (q, p)))))
    case Fl.Code.split{+q, +a, +d} Tuple{a1, b}:
      +env2 = Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env)
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}), xs, sp.code(d, env2, k, 1n+n, xs, sp.with(Sl.Exp.loads(2n, n, 0n), env, xs, sp.loads(2n, n, 0n, xs), h), hk, b),
        +i => j => sp.pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}, xs, sp.atom(env, a, xs, h, a1), (sp.first(q, xs), (Unit{}, (Unit{}, (j, Unit{}))))))
    case Fl.Code.unpair{+a, +d} Tuple{Tuple{q0, q1}, Tuple{a1, b}}:
      +ls = {Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)} : List<&2, Nt.Exp>}
      +env2 = Sl.Env.with(ls, env)
      sp.gen.with(Sl.Code.gen(d, env2, k, 2n+n), Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), i}), xs, sp.code(d, env2, k, 2n+n, xs, sp.with(ls, env, xs, (Unit{}, sp.loads(2n, n, 0n, xs)), h), hk, b),
        +i => j => sp.pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), i}, xs, sp.atom(env, a, xs, h, a1), ((Unit{}, (Unit{}, (Unit{}, (q0, q1)))), j)))
    case Fl.Code.pair{+q, +a, +d} Tuple{a1, b}:
      +env2 = Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env)
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), 0n, i => Nt.Ins.let{Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}}, xs, sp.code(d, env2, k, 1n+n, xs, sp.with(Sl.Exp.loads(2n, n, 0n), env, xs, sp.loads(2n, n, 0n, xs), h), hk, b),
        +i => j => (sp.atom(env, a, xs, h, a1), (sp.first(q, xs), (Unit{}, (Unit{}, (j, Unit{}))))))
    case Fl.Code.data{+a, +d} Tuple{a1, b}:
      sp.gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(env, a), Sl.Exp.any(), i, Sl.Ins.stuck()}, xs, sp.code(d, env, k, n, xs, h, hk, b), +i => j => (Unit{}, (sp.atom(env, a, xs, h, a1), (Unit{}, (j, Unit{})))))
    case Fl.Code.rfl{+a, +d} Tuple{a1, b}:
      sp.gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(env, a), Sl.Exp.any(), i, Sl.Ins.stuck()}, xs, sp.code(d, env, k, n, xs, h, hk, b), +i => j => (Unit{}, (sp.atom(env, a, xs, h, a1), (Unit{}, (j, Unit{})))))
    case Fl.Code.mat{+a, +l, +c1, +c2} Tuple{a1, Tuple{hl, Tuple{b1, b2}}}:
      +e = Sl.Atom.exp(env, a)
      +he = sp.atom(env, a, xs, h, a1)
      sp.gen.or(Sl.Code.gen(c1, env, k, n), Sl.Code.gen(c2, env, k, n), i => j => Nt.Ins.if{Nt.Test.lab{l}, e, Sl.Exp.any(), i, Nt.Ins.if{Nt.Test.is_lab{}, e, Sl.Exp.any(), j, Sl.Ins.stuck()}}, xs, sp.code(c1, env, k, n, xs, h, hk, b1), sp.code(c2, env, k, n, xs, h, hk, b2),
        +i => +j => p => q => (hl, (he, (Unit{}, (p, (Unit{}, (he, (Unit{}, (q, Unit{})))))))))
    case Fl.Code.norm{+a, +d} Tuple{a1, b}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      sp.gen.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Norm.room(), i => Sl.Ins.norm(Sl.Atom.exp(env, a), i), xs, sp.code(d, env2, k, 1n+n, xs, sp.snoc(env, Nt.Exp.loc{n}, xs, h, Unit{}), hk, b), +i => j => sp.norm(Sl.Atom.exp(env, a), i, xs, sp.atom(env, a, xs, h, a1), j))
    case Fl.Code.arm{+a, +l, +r, +c1, +c2, +c3} Tuple{a1, Tuple{hl, Tuple{Tuple{_, ht}, Tuple{b1, Tuple{b2, b3}}}}}:
      +e = Sl.Atom.exp(env, a)
      +he = sp.atom(env, a, xs, h, a1)
      +e2 = Sl.Exp.seen(Sl.Tree.named(l), e)
      +only = Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(l)), c2, c3, a, l, r)
      sp.gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(l)), Sl.Tree.of(l, r), r, l, e, n, env, v => m => Sl.Code.gen(c1, v, k, m)), Sl.Code.gen(c2, env, k, n), Sl.Code.gen(c3, env, k, n), i => j => m => Sl.Arm.ins(only, l, r, e2, i, j, m), xs,
        sp.arm(Sl.Tree.of(l, r), Sl.Fields.of(Nt.Special.of(l)), r, l, e, n, env, v => m => Sl.Code.gen(c1, v, k, m), xs, h, he, +v => +m => hv => sp.code(c1, v, k, m, xs, hv, hk, b1)), sp.code(c2, env, k, n, xs, h, hk, b2), sp.code(c3, env, k, n, xs, h, hk, b3),
        +i => +j => +m => p => q => s => sp.arm.ins(only, l, r, e2, i, j, m, xs, hl, sp.seen(Sl.Tree.named(l), e, xs, ht, he), p, q, s))
    case Fl.Code.num{+t, +a, +c1, +c2} hn:
      K.ff(Sp.Gen.only(Sl.Code.gen(Fl.Code.num{t, a, c1, c2}, env, k, n), xs), hn)
    case Fl.Code.test{+r, +a, +b, +c1, +c2} hn:
      K.ff(Sp.Gen.only(Sl.Code.gen(Fl.Code.test{r, a, b, c1, c2}, env, k, n), xs), hn)
    case Fl.Code.len{+za, +zx, +zy} hn:
      K.ff(Sp.Gen.only(Sl.Code.gen(Fl.Code.len{za, zx, zy}, env, k, n), xs), hn)
    case Fl.Code.at{+za, +zv, +zi, +zx, +zy} hn:
      K.ff(Sp.Gen.only(Sl.Code.gen(Fl.Code.at{za, zv, zi, zx, zy}, env, k, n), xs), hn)
    case Fl.Code.put{+za, +zv, +zi, +zw, +zx, +zy} hn:
      K.ff(Sp.Gen.only(Sl.Code.gen(Fl.Code.put{za, zv, zi, zw, zx, zy}, env, k, n), xs), hn)
    case Fl.Code.ret{+a} ha:
      sp.give(Sl.Atom.exp(env, a), k, xs, sp.atom(env, a, xs, h, ha), hk)
    case Fl.Code.eval{+a} ha:
      sp.eval(Sl.Atom.exp(env, a), k, xs, sp.atom(env, a, xs, h, ha), hk)
    case Fl.Code.app{+d, +f, +x} Tuple{i, j}:
      sp.ins.app(d, Sl.Atom.exp(env, f), Sl.Atom.exp(env, x), k, xs, sp.atom(env, f, xs, h, i), sp.atom(env, x, xs, h, j), hk)
    case Fl.Code.apply{_, +f, +p} Tuple{i, j}:
      (sp.atom(env, f, xs, h, i), (sp.atom(env, p, xs, h, j), (hk, Unit{})))
    case Fl.Code.min{+a, +b} Tuple{i, j}:
      ((sp.atom(env, a, xs, h, i), (sp.atom(env, b, xs, h, j), Unit{})), (Unit{}, (Unit{}, (Unit{}, (Unit{}, sp.give(Nt.Exp.loc{n}, k, xs, Unit{}, hk))))))
    case Fl.Code.jump{_, +as} Tuple{_, j}:
      sp.app(Sl.Atom.exps(env, as), [k], xs, sp.atoms(env, as, xs, h, j), (hk, Unit{}))
    case Fl.Code.stuck{} _:
      Unit{}

def sp.fun.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, -xs: N.Keys(), h: Sp.Ins.only(c, xs)) ->
  Body.only(Cd.Fun.body(Sl.Fun.of(m, f, n, c)), xs):
  match m:
    case 0n:
      fun.body.only(Nt.Fun{f, n, c}, xs, h)
    case 1n++p:
      +ls = {[Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}] : List<&2, Nt.Exp>}
      fun.body.only(Sl.Fun.of(1n+p, f, n, c), xs,
        (Unit{}, (Unit{}, ((Unit{}, Unit{}), (sp.locs(n, 0n, ls, xs, (Unit{}, (Unit{}, Unit{}))), h)))))

def sp.gen.fun(g: Sl.Gen, +f: Nt.Fn, +n: Nat, -xs: N.Keys(), h: Sp.Gen.only(g, xs)) ->
  Body.only(Cd.Fun.body(Sl.Gen.fun(g, f, n)), xs):
  match g h:
    case Sl.Gen{+c, +m} hc:
      sp.fun.of(m, f, n, c, xs, hc)

def sp.block(+f: Nt.Fn, w: Fl.Way, +n: Nat, +c: Fl.Code, -xs: N.Keys(), h: S.Code.only(c, xs)) ->
  Body.only(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, w, n, c})), xs):
  match w:
    case Fl.Way.run{}:
      +es = Sl.Exp.locs(n, 0n, Nil{})
      sp.gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n), f, 1n+n, xs, sp.code(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n, xs, sp.env.of(es, xs, sp.locs(n, 0n, Nil{}, xs, Unit{})), Unit{}, h))
    case Fl.Way.fun{+d}:
      +es = Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)
      +m = Sl.Fun.words(d)
      sp.gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m), f, m, xs, sp.code(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m, xs, sp.env.of(es, xs, sp.held(n, Nt.Exp.loc{1n}, 0n, 1n, xs, Unit{})), Unit{}, h))
    case Fl.Way.exp{}:
      +es = Sl.Exp.loads(n, 0n, 1n)
      sp.gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n), f, 2n, xs, sp.code(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n, xs, sp.env.of(es, xs, sp.loads(n, 0n, 1n, xs)), Unit{}, h))
    case Fl.Way.frame{}:
      +es = Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)
      +k = {Nt.Exp.load{Nt.Exp.loc{1n}, 1n} : Nt.Exp}
      sp.gen.fun(Sl.Code.gen(c, Sl.Env.of(es), k, 2n), f, 2n, xs, sp.code(c, Sl.Env.of(es), k, 2n, xs, sp.env.of(es, xs, sp.held(n, Nt.Exp.loc{0n}, 1n, 2n, xs, Unit{})), Unit{}, h))

def sp.blocks(bs: List<&2, Fl.Block>, -xs: N.Keys(), h: S.Blocks.only(bs, xs)) ->
  Bodies.only(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), xs):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest} Tuple{h1, hr}:
      (sp.block(f, w, n, c, xs, h1), sp.blocks(rest, xs, hr))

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
      sp.blocks(bs, Side.keys(s, d0), any.side.only(Nv.Term.is_fun(v), Nv.Term.arity(v), s, fd, sg, ns, ds0, k, v))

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
      Li.lin([l, s, n],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.k{21n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
        Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}, Li.Ex.v{2n}, {==}, (M.room(v, Nil{}), (M.nodes(k, T1, v, o), {==})))
    case False{}:
      +l = M.Len(M.Term.names(v, Nil{}))
      +s = M.Size(v)
      +n = Pl.Def.nodes(Bk.Def{k, T1, v, o})
      Li.lin([l, s, n],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.k{21n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
        Li.Ex.mul{4n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}}}, Li.Ex.v{2n}, {==}, (M.room(v, Nil{}), (M.nodes(k, T1, v, o), {==})))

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
      Li.lin([a, b, r, x],
        [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{3n}}}},
         Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
        Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}},
        Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, {==},
        (def.three.le(d0), (defs.budget.le(rest), {==})))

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
      +hn = K.not.t(Bp.Homes.has(rest, Nt.Home.rt{}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0))
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0)
      %Equal.sym(Bool, Bp.Homes.has(Rem(rest, k0), Nt.Home.rt{}), False{}, rem.not.has(rest, k0, Nt.Home.rt{}, hn)) :
        {Bool.and(Bool.not(_), Bp.Homes.are_once(Rem(rest, k0))) == True{} : Bool}
      rem.once(rest, k0, hr)
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hn = K.not.t(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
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
      Li.lin([wc, r, av, m], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (h, {==}))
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
      Li.lin([wv, r, ac, at, m], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (h, {==}))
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
      Li.lin([wt, r, ac, av, m], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}}, {==}, (h, {==}))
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
      Li.lin([w, Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, {==}, (h, {==}))

def homes.budget.set(hs: List<&2, Nt.Home>, +k0: N.Key(), +d0: Bk.Def, +t: Nm.Trie<Bk.Def>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  ho: HasOk(hs, k0, bc, bv, bt)) ->
  {Nat.is_le(Homes.budget(hs, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(hs, k0), t))) == True{} : Bool}:
  match hs once:
    case Nil{} _:
      Li.le.zero(Nat.add(Avail(bc, bv, bt, d0), 0n))
    case Con{Nt.Home.rt{}, +rest} h0:
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0)
      homes.budget.set(rest, k0, d0, t, bc, bv, bt, hr, has.ok.drop(Nt.Home.rt{}, rest, k0, bc, bv, bt, ho))
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hn = K.not.t(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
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
      Li.lin([Homes.budget(hs, Nm.Trie.set(Bk.Def, k0, Some{c0}, Bd.Defs.of(rest))), Three.budget(c0), Homes.budget(Rem(hs, k0), Bd.Defs.of(rest)), Defs.budget(rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (h1, (h2, {==})))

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
          Li.lin([Labels.len(ls), M.Len(xs), rb, bound, U32.to_nat(lim)],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}},
             Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}],
            Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}, {==},
            (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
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
        Li.lin([Labels.len(Lk.Labels.of(bs1, ls)), Labels.len(ls), M.Len(xs), rb, bound],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (h1, (h, {==}))))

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
        Li.lin([Labels.len(ls), Home.budget(Nt.Home.def{s, k}, t), Homes.budget(rest, t), bb, bound],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}, {==}, (h, {==}))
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
          Li.lin([F.Code.funs(c)], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}, {==}, {==})),
        (Unit{}, {==})))
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.start(Rt.Rt.start(), ns, c)) :
    Bodies.only(Ls.Funs.bodies(_, Nil{}), Nil{})
  sp.blocks(bs, Nil{}, hb)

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
        Li.lin([a, b],
          [Li.Hy{4n, Li.Ex.v{1n}, Li.Ex.v{0n}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}],
          Li.Ex.k{1n}, Li.Ex.k{0n}, {==},
          (K.lt.not(a, b, e), (K.lt.le(Nat.mul(4n, a), Nat.mul(4n, b), h), {==}))))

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
      Li.lin([x, s, U32.to_nat(b), U32.to_nat(c), U32.to_nat(d)],
        [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.k{8264n}, Li.Ex.v{2n}}, Li.Ex.v{3n}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2000n}}}}},
        Li.Ex.v{4n}, {==},
        (h4, (hs, ((%ea : {Nat.is_le(Nat.add(_, U32.to_nat(b)), U32.to_nat(c)) == True{} : Bool};
          %hadd : {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(b)), _) == True{} : Bool}; K.le.refl(Nat.add(U32.to_nat(a), U32.to_nat(b)))),
          (K.lt.le(U32.to_nat(c), U32.to_nat(d), Q.lt.nat(c, d, hlt)), {==}))))))
  cancel4.lt(Nat.add(66n, Nat.add(x, 2000n)), U32.to_nat(lim), h4x)

def add.lit(+a: U32, +b: U32, +c: U32, hc: {H.carry(a, b) == False{} : Bool}, he: {U32.add(a, b) == c : U32}) ->
  {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat}:
  %he : {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(_) : Nat}
  Gn.lit.add(a, b, hc)

def mul.lit(+n: Nat, +a: U32, +b: U32, hf: {Gn.Times.fits(n, a) == True{} : Bool}, he: {Gn.Times(n, a) == b : U32}) ->
  {Nat.mul(n, U32.to_nat(a)) == U32.to_nat(b) : Nat}:
  %he : {Nat.mul(n, U32.to_nat(a)) == U32.to_nat(_) : Nat}
  Gn.lit.mul(n, a, hf)

def labels.fit.of(ls: Lk.Labels, +bound: Nat, +lim: U32,
  hle: {Nat.is_le(Labels.len(ls), bound) == True{} : Bool},
  hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool}) ->
  {Labels.fit.at(ls, lim) == True{} : Bool}:
  match ls hle:
    case Lk.Labels{_, +n} h:
      u32.lt.of(n, lim, K.le.lt(U32.to_nat(n), U32.to_nat(lim),
        Li.lin([U32.to_nat(n), bound, U32.to_nat(lim)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (h, (K.lt.le(bound, U32.to_nat(lim), hlim), {==})))))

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
    Li.lin([Labels.len(ls0), Bodies.labs(bs_rt), bound, 2000n],
      [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.v{2n}}],
      Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hrt_le, (hle, {==}))))
  labels.of.only(st, Lk.Labels.of(bs_rt, ls0), Nil{}, bound, lim, hlim, start.bodies.only(sg, ifs, fd),
    Li.lin([Labels.len(Lk.Labels.of(bs_rt, ls0)), bound],
      [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}, {==}, (hrt, {==})))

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
      Li.lin([bound, U32.to_nat(lim)],
        [Li.Hy{1n, Li.Ex.k{66n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}],
        Li.Ex.k{67n}, Li.Ex.v{1n}, {==}, (h66, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))
  +hl1 : {Nat.is_le(Labels.len(ls1), 66n) == True{} : Bool} =
    labels.of.count([b1], Lk.Labels.new(), 66n, lim, hlim66,
      (%Equal.sym(Nat, Bodies.labs([b1]), 0n, hb1) : {Nat.is_le(Nat.add(66n, _), 66n) == True{} : Bool}; {==}))
  +hl2 : {Nat.is_le(Labels.len(ls2), 66n) == True{} : Bool} =
    labels.of.count([b2], ls1, 66n, lim, hlim66,
      (%Equal.sym(Nat, Bodies.labs([b2]), 0n, hb2) : {Nat.is_le(Nat.add(Labels.len(ls1), _), 66n) == True{} : Bool};
       Li.lin([Labels.len(ls1)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{66n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.k{66n}, {==}, (hl1, {==}))))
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
    Li.lin([hb, Defs.budget(ds), Pg.Form.size.defs(ds)],
      [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
      Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (homes.budget.le(ds, hs, once), (defs.budget.le(ds), {==})))
  +hlim = bound.lt.of(a, b, c, d, lim, Pg.Form.size.defs(ds), hb, ea, h4, few, hadd, hlt, hmul)
  +h66 : {Nat.is_le(66n, bound) == True{} : Bool} =
    Li.lin([hb], Nil{}, Li.Ex.k{66n}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2000n}}}, {==}, {==})
  +base = Ls.Funs.bodies(Rt.Runtime.funs.of(y), Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{}))
  +bs0 = Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, t, Bd.Known{0n, sg, ifs, fd})), base)
  %Equal.sym(Bd.Known, kn, Bd.Known{0n, sg, ifs, fd}, ekn) :
    {Labels.fit.at(Lk.Labels.of(Con{b1, Con{b2, Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(_)), Ss.Parts.native(Bp.Homes.parts(hs, t, _))})}}, Lk.Labels.new()), lim) == True{} : Bool}
  two.bodies.fit(b1, b2, bs0, bound, lim, hb1, hb2, hlim, h66,
    +ls2 => hl2 => parts.labs.le(hs, t, sg, ifs, fd, base, ls2, bound, 2000n, lim, hlim,
      +ls0 => hl0 => base.labs.le(y, sg, ifs, fd, ls0, bound, lim, hlim, hl0),
      Li.lin([Labels.len(ls2), hb], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{66n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2000n}}}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2000n}}}, {==}, (hl2, {==}))))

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

def book.labs.go(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +pages: U32,
  +a: U32, +b: U32, +c: U32, +d: U32, +lim: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(b)) == True{} : Bool},
  +ea: {U32.to_nat(a) == 8264n : Nat},
  +hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  +hlt: {U32.is_lt(c, d) == True{} : Bool},
  +hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat},
  w: Wp.WalkFrom(Rt.Runtime.funs.of(y), 0n, ds)) ->
  {Labels.fit.at(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}},
    Lk.Labels.new()), lim) == True{} : Bool}:
  (+hs, (+ok, +eb)) = w
  +once = K.and.l(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(0n, ds, hs), Bd.Defs.of(ds)), ok)
  %Equal.sym(List<&2, Cd.Body>,
    Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)),
    Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))}), eb) :
    {Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), _}}, Lk.Labels.new()), lim) == True{} : Bool}
  source.labs.at(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, pages, a, b, c, d, lim, once, few, ea, hadd, hlt, hmul)

def book.labs.at(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +pages: U32,
  +a: U32, +b: U32, +c: U32, +d: U32, +lim: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(b)) == True{} : Bool},
  +ea: {U32.to_nat(a) == 8264n : Nat},
  +hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  +hlt: {U32.is_lt(c, d) == True{} : Bool},
  +hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat}) ->
  {Labels.fit.at(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}},
    Lk.Labels.new()), lim) == True{} : Bool}:
  book.labs.go(r0, r1, r2, r3, r4, r5, r6, y, ds, pages, a, b, c, d, lim, few, ea, hadd, hlt, hmul, Wp.walk.from(Rt.Runtime.funs.of(y), 0n, ds))

def book.labs.step(+w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd,
  +y: Rt.Layout, +ds: List<&2, Bk.Def>, +pages: U32,
  +a: U32, +b: U32, +c: U32, +d: U32, +lim: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(b)) == True{} : Bool},
  +ea: {U32.to_nat(a) == 8264n : Nat},
  +hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  +hlt: {U32.is_lt(c, d) == True{} : Bool},
  +hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat},
  h0: {St.Wd.is_adr(w0) == True{} : Bool}, h1: {St.Wd.is_adr(w1) == True{} : Bool}, h2: {St.Wd.is_adr(w2) == True{} : Bool},
  h3: {St.Wd.is_adr(w3) == True{} : Bool}, h4: {St.Wd.is_adr(w4) == True{} : Bool}, h5: {St.Wd.is_adr(w5) == True{} : Bool},
  h6: {St.Wd.is_adr(w6) == True{} : Bool}, h7: {St.Wd.is_nil(w7) == True{} : Bool}) ->
  {Labels.fit.at(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of([w0, w1, w2, w3, w4, w5, w6, w7], pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}},
    Lk.Labels.new()), lim) == True{} : Bool}:
  Goal = {Labels.fit.at(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of([w0, w1, w2, w3, w4, w5, w6, w7], pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}},
    Lk.Labels.new()), lim) == True{} : Bool}
  St.with.adr(w0, h0, Goal, +r0 => e0 =>
    St.with.adr(w1, h1, Goal, +r1 => e1 =>
      St.with.adr(w2, h2, Goal, +r2 => e2 =>
        St.with.adr(w3, h3, Goal, +r3 => e3 =>
          St.with.adr(w4, h4, Goal, +r4 => e4 =>
            St.with.adr(w5, h5, Goal, +r5 => e5 =>
              St.with.adr(w6, h6, Goal, +r6 => e6 =>
                (%Equal.sym(List<&2, Nt.Wd>, [w0, w1, w2, w3, w4, w5, w6, w7], St.Regs8(r0, r1, r2, r3, r4, r5, r6),
                  St.con.eq(Nt.Wd, w0, Nt.Wd.adr{r0}, [w1, w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r1}, Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e0,
                    St.con.eq(Nt.Wd, w1, Nt.Wd.adr{r1}, [w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e1,
                      St.con.eq(Nt.Wd, w2, Nt.Wd.adr{r2}, [w3, w4, w5, w6, w7], [Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e2,
                        St.con.eq(Nt.Wd, w3, Nt.Wd.adr{r3}, [w4, w5, w6, w7], [Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e3,
                          St.con.eq(Nt.Wd, w4, Nt.Wd.adr{r4}, [w5, w6, w7], [Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e4,
                            St.con.eq(Nt.Wd, w5, Nt.Wd.adr{r5}, [w6, w7], [Nt.Wd.adr{r6}, Nt.Wd.nil{}], e5,
                              St.con.eq(Nt.Wd, w6, Nt.Wd.adr{r6}, [w7], [Nt.Wd.nil{}], e6,
                                St.con.eq(Nt.Wd, w7, Nt.Wd.nil{}, Nil{}, Nil{}, St.wd.nil.of(w7, h7), {==}))))))))) :
                  {Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of(_, pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool};
                book.labs.at(r0, r1, r2, r3, r4, r5, r6, y, ds, pages, a, b, c, d, lim, few, ea, hadd, hlt, hmul)))))))))

def book.labs.regs(xs: List<&2, Nt.Wd>, +y: Rt.Layout, +ds: List<&2, Bk.Def>, +pages: U32,
  +a: U32, +b: U32, +c: U32, +d: U32, +lim: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(b)) == True{} : Bool},
  +ea: {U32.to_nat(a) == 8264n : Nat},
  +hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  +hlt: {U32.is_lt(c, d) == True{} : Bool},
  +hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat},
  +h: {St.Regs.ok(xs) == True{} : Bool}) ->
  {Labels.fit.at(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of(xs, pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}},
    Lk.Labels.new()), lim) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of(Nil{}, pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool}, h)
    case Con{w0, Nil{}}:
      K.ff({Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of([w0], pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool}, h)
    case Con{w0, Con{w1, Nil{}}}:
      K.ff({Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of([w0, w1], pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool}, h)
    case Con{w0, Con{w1, Con{w2, Nil{}}}}:
      K.ff({Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of([w0, w1, w2], pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool}, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Nil{}}}}}:
      K.ff({Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of([w0, w1, w2, w3], pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool}, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Nil{}}}}}}:
      K.ff({Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of([w0, w1, w2, w3, w4], pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool}, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Nil{}}}}}}}:
      K.ff({Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of([w0, w1, w2, w3, w4, w5], pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool}, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Nil{}}}}}}}}:
      K.ff({Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of([w0, w1, w2, w3, w4, w5, w6], pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool}, h)
    case Con{+w0, Con{+w1, Con{+w2, Con{+w3, Con{+w4, Con{+w5, Con{+w6, Con{+w7, Nil{}}}}}}}}}:
      +p1 = K.and.r(St.Wd.is_adr(w0), Bool.and(St.Wd.is_adr(w1), Bool.and(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))))))), h)
      +p2 = K.and.r(St.Wd.is_adr(w1), Bool.and(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)))))), p1)
      +p3 = K.and.r(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))))), p2)
      +p4 = K.and.r(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)))), p3)
      +p5 = K.and.r(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))), p4)
      +p6 = K.and.r(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)), p5)
      book.labs.step(w0, w1, w2, w3, w4, w5, w6, w7, y, ds, pages, a, b, c, d, lim, few, ea, hadd, hlt, hmul,
        K.and.l(St.Wd.is_adr(w0), Bool.and(St.Wd.is_adr(w1), Bool.and(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))))))), h),
        K.and.l(St.Wd.is_adr(w1), Bool.and(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)))))), p1),
        K.and.l(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))))), p2),
        K.and.l(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)))), p3),
        K.and.l(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))), p4),
        K.and.l(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)), p5),
        K.and.l(St.Wd.is_adr(w6), St.Wd.is_nil(w7), p6),
        K.and.r(St.Wd.is_adr(w6), St.Wd.is_nil(w7), p6))
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}}:
      K.ff({Labels.fit.at(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of(Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}}, pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new()), lim) == True{} : Bool}, h)

# FACT: any plain-code book with at most 2^26 - 2^17 - 1 nodes fits under 2^24 labels (for any boot pages)
def plain.labs.book(+ds: List<&2, Bk.Def>, +pages: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(66977791)) == True{} : Bool}) ->
  {Lk.Labels.fit(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of(Rp.Start.regs(), pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}},
    Lk.Labels.new())) == True{} : Bool}:
  +all : List<&2, Cd.Body> = Con{Cd.Out.body(Lk.Boot.out.of(Rp.Start.regs(), pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Sb.Book.bodies.of(Rt.Runtime.funs.of(Rt.Layout.main()), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}
  %Equal.sym(List<&2, Nt.Fun>, Rt.Runtime.funs(), Rt.Runtime.funs.of(Rt.Layout.main()), Se.runtime.eq()) :
    {Lk.Labels.fit(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of(Rp.Start.regs(), pages), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Sb.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.of(0n, ds))}}, Lk.Labels.new())) == True{} : Bool}
  %Equal.sym(Bool, Lk.Labels.fit(Lk.Labels.of(all, Lk.Labels.new())), Labels.fit.at(Lk.Labels.of(all, Lk.Labels.new()), 16777216), labels.fit.eq(Lk.Labels.of(all, Lk.Labels.new()))) :
    {_ == True{} : Bool}
  book.labs.regs(Rp.Start.regs(), Rt.Layout.main(), ds, pages, 8264, 66977791, 66986055, 67108864, 16777216, few, {==},
    add.lit(8264, 66977791, 66986055, {==}, {==}), {==}, mul.lit(4n, 16777216, 67108864, {==}, {==}), {==})

# FACT: Labels.fit for the exact linked body list of plain-code compilation
def plain.labs.fit(+ds: List<&2, Bk.Def>,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(66977791)) == True{} : Bool}) ->
  {Lk.Labels.fit(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of(Rp.Start.regs(), Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), 8n)))), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds))}},
    Lk.Labels.new())) == True{} : Bool}:
  plain.labs.book(ds, Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), 8n))), few)
