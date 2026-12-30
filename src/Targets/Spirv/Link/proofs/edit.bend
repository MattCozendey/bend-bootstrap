# Incremental SPIR-V linker proofs
# ================================
#
# Slot updates, lookup, and patch application in Targets/Spirv/Link/edit.bend.
#   1. Short-circuiting helpers (Words.names, Bodies.names, Slots.lack.dirty, Tree.lack,
#      Runtime.homes) match their boolean-or / append specifications.
#   2. MonTree Bodies.top computes the exact max locals (>= 8) in O(1) and preserves
#      slot get/set/other semantics across updates.
#   3. Applying Code.patches, full Patches.of(True{}, ...), or minimal incremental
#      Patches.of(False{}, ...) to a synced Host yields the exact same SPIR-V code words
#      and program bytes as fresh linking (Lk.Bodies.link / Spc.Code.bytes.box).

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Code/impl.bend as Cd
import ../../Build/impl.bend as Bui
import ../impl.bend as Lk
import ../spec.bend as Spc
import ../edit.bend as Ed

# 1. Short-circuiting helper equivalences
# ---------------------------------------

def words.homes.app(ws: List<&2, Cd.Word32>, +r: List<&2, Nt.Home>) ->
  {Bui.Words.homes(ws, r) == K.app(Nt.Home, Bui.Words.homes(ws, Nil{}), r) : List<&2, Nt.Home>}:
  match ws:
    case Nil{}: {==}
    case Con{Cd.Word32.fn{Nt.Fn.def{+s, +k, _}}, +rest}:
      Equal.cong(List<&2, Nt.Home>, List<&2, Nt.Home>, xs => Con{Nt.Home.def{s, k}, xs},
        Bui.Words.homes(rest, r), K.app(Nt.Home, Bui.Words.homes(rest, Nil{}), r), words.homes.app(rest, r))
    case Con{Cd.Word32.fn{Nt.Fn.rt{_}}, +rest}: words.homes.app(rest, r)
    case Con{Cd.Word32.k{_}, +rest}: words.homes.app(rest, r)
    case Con{Cd.Word32.label{_}, +rest}: words.homes.app(rest, r)
    case Con{Cd.Word32.high{_, _}, +rest}: words.homes.app(rest, r)

def bodies.homes.onto.eq(bs: List<&2, Cd.Body>, +r: List<&2, Nt.Home>) ->
  {Ed.Bodies.homes.onto(bs, r) == K.app(Nt.Home, Bui.Bodies.homes(bs), r) : List<&2, Nt.Home>}:
  match bs:
    case Nil{}: {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %Equal.sym(List<&2, Nt.Home>, Bui.Words.homes(ws, Ed.Bodies.homes.onto(rest, r)), K.app(Nt.Home, Bui.Words.homes(ws, Nil{}), Ed.Bodies.homes.onto(rest, r)), words.homes.app(ws, Ed.Bodies.homes.onto(rest, r))) :
        {_ == K.app(Nt.Home, Bui.Words.homes(ws, Bui.Bodies.homes(rest)), r) : List<&2, Nt.Home>}
      %Equal.sym(List<&2, Nt.Home>, Bui.Words.homes(ws, Bui.Bodies.homes(rest)), K.app(Nt.Home, Bui.Words.homes(ws, Nil{}), Bui.Bodies.homes(rest)), words.homes.app(ws, Bui.Bodies.homes(rest))) :
        {K.app(Nt.Home, Bui.Words.homes(ws, Nil{}), Ed.Bodies.homes.onto(rest, r)) == K.app(Nt.Home, _, r) : List<&2, Nt.Home>}
      %Equal.sym(List<&2, Nt.Home>, K.app(Nt.Home, K.app(Nt.Home, Bui.Words.homes(ws, Nil{}), Bui.Bodies.homes(rest)), r), K.app(Nt.Home, Bui.Words.homes(ws, Nil{}), K.app(Nt.Home, Bui.Bodies.homes(rest), r)), K.app.assoc(Nt.Home, Bui.Words.homes(ws, Nil{}), Bui.Bodies.homes(rest), r)) :
        {K.app(Nt.Home, Bui.Words.homes(ws, Nil{}), Ed.Bodies.homes.onto(rest, r)) == _ : List<&2, Nt.Home>}
      Equal.cong(List<&2, Nt.Home>, List<&2, Nt.Home>, xs => K.app(Nt.Home, Bui.Words.homes(ws, Nil{}), xs),
        Ed.Bodies.homes.onto(rest, r), K.app(Nt.Home, Bui.Bodies.homes(rest), r), bodies.homes.onto.eq(rest, r))

def app.eq(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) -> {K.app(A, xs, ys) == List.append(&2, A, xs, ys) : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(List<&2, A>, List<&2, A>, zs => Con{x, zs}, K.app(A, rest, ys), List.append(&2, A, rest, ys), app.eq(A, rest, ys))

def runtime.homes.eq(r: Ed.Runtime) ->
  {Ed.Runtime.homes(r) == List.append(&2, Nt.Home, Bui.Bodies.homes(Ed.Runtime.rt(r)), Bui.Bodies.homes(Ed.Runtime.start(r))) : List<&2, Nt.Home>}:
  match r:
    case Ed.Runtime{_, +rt, +st}:
      Equal.trans(List<&2, Nt.Home>, Ed.Bodies.homes.onto(rt, Bui.Bodies.homes(st)), K.app(Nt.Home, Bui.Bodies.homes(rt), Bui.Bodies.homes(st)), List.append(&2, Nt.Home, Bui.Bodies.homes(rt), Bui.Bodies.homes(st)),
        bodies.homes.onto.eq(rt, Bui.Bodies.homes(st)), app.eq(Nt.Home, Bui.Bodies.homes(rt), Bui.Bodies.homes(st)))

def Words.names.spec(ws: List<&2, Cd.Word32>, +h: Nt.Home) -> Bool:
  match ws:
    case Nil{}: False{}
    case Con{w, rest}: Ed.Word.names(w, h) || Words.names.spec(rest, h)

def words.names.go.eq(ws: List<&2, Cd.Word32>, hit: Bool, +h: Nt.Home) ->
  {Ed.Words.names.go(ws, hit, h) == (hit || Words.names.spec(ws, h)) : Bool}:
  match ws hit:
    case Nil{} False{}: {==}
    case Nil{} True{}: {==}
    case Con{_, _} True{}: {==}
    case Con{+w, +rest} False{}: words.names.go.eq(rest, Ed.Word.names(w, h), h)

def words.names.eq(+ws: List<&2, Cd.Word32>, +h: Nt.Home) -> {Ed.Words.names(ws, h) == Words.names.spec(ws, h) : Bool}:
  words.names.go.eq(ws, False{}, h)

def Bodies.names.spec(bs: List<&2, Cd.Body>, +h: Nt.Home) -> Bool:
  match bs:
    case Nil{}: False{}
    case Con{Cd.Body{_, _, _, ws}, rest}: Words.names.spec(ws, h) || Bodies.names.spec(rest, h)

def bodies.names.go.eq(bs: List<&2, Cd.Body>, hit: Bool, +h: Nt.Home) ->
  {Ed.Bodies.names.go(bs, hit, h) == (hit || Bodies.names.spec(bs, h)) : Bool}:
  match bs hit:
    case Nil{} False{}: {==}
    case Nil{} True{}: {==}
    case Con{_, _} True{}: {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest} False{}:
      %Equal.sym(Bool, Ed.Words.names(ws, h), Words.names.spec(ws, h), words.names.eq(ws, h)) :
        {Ed.Bodies.names.go(rest, _, h) == (Words.names.spec(ws, h) || Bodies.names.spec(rest, h)) : Bool}
      bodies.names.go.eq(rest, Words.names.spec(ws, h), h)

def bodies.names.eq(+bs: List<&2, Cd.Body>, +h: Nt.Home) -> {Ed.Bodies.names(bs, h) == Bodies.names.spec(bs, h) : Bool}:
  bodies.names.go.eq(bs, False{}, h)

def Slots.lack.spec(js: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places) -> Bool:
  match js:
    case Nil{}: False{}
    case Con{j, rest}: Ed.Body.lack(Ed.Bodies.get(bs, j), bs, ps) || Slots.lack.spec(rest, bs, ps)

def slots.lack.go.eq(js: List<&2, Nat>, hit: Bool, +bs: Ed.Bodies.Tree(), +ps: Pl.Places) ->
  {Ed.Slots.lack.go(js, hit, bs, ps) == (hit || Slots.lack.spec(js, bs, ps)) : Bool}:
  match js hit:
    case Nil{} False{}: {==}
    case Nil{} True{}: {==}
    case Con{_, _} True{}: {==}
    case Con{+j, +rest} False{}: slots.lack.go.eq(rest, Ed.Body.lack(Ed.Bodies.get(bs, j), bs, ps), bs, ps)

def slots.lack.eq(+js: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places) ->
  {Ed.Slots.lack.dirty(js, bs, ps) == Slots.lack.spec(js, bs, ps) : Bool}:
  slots.lack.go.eq(js, False{}, bs, ps)

def Tree.lack.spec.at(t: Ed.Bodies.Tree(), +bs: Ed.Bodies.Tree(), +ps: Pl.Places) -> Bool:
  match t:
    case Bt.MonTree.none{}: False{}
    case Bt.MonTree.leaf{s}: Ed.Body.lack(Ed.Slot.body(s), bs, ps)
    case Bt.MonTree.node{_, lo, hi}: Tree.lack.spec.at(lo, bs, ps) || Tree.lack.spec.at(hi, bs, ps)

def Tree.lack.spec(+t: Ed.Bodies.Tree(), +ps: Pl.Places) -> Bool:
  Tree.lack.spec.at(t, t, ps)

def tree.lack.go.eq(t: Ed.Bodies.Tree(), hit: Bool, +bs: Ed.Bodies.Tree(), +ps: Pl.Places) ->
  {Ed.Tree.lack.go(t, hit, bs, ps) == (hit || Tree.lack.spec.at(t, bs, ps)) : Bool}:
  match t hit:
    case Bt.MonTree.none{} False{}: {==}
    case Bt.MonTree.none{} True{}: {==}
    case Bt.MonTree.leaf{_} True{}: {==}
    case Bt.MonTree.leaf{_} False{}: {==}
    case Bt.MonTree.node{_, _, _} True{}: {==}
    case Bt.MonTree.node{_, +lo, +hi} False{}:
      %Equal.sym(Bool, Ed.Tree.lack.go(lo, False{}, bs, ps), Tree.lack.spec.at(lo, bs, ps), tree.lack.go.eq(lo, False{}, bs, ps)) :
        {Ed.Tree.lack.go(hi, _, bs, ps) == (Tree.lack.spec.at(lo, bs, ps) || Tree.lack.spec.at(hi, bs, ps)) : Bool}
      tree.lack.go.eq(hi, Tree.lack.spec.at(lo, bs, ps), bs, ps)

def tree.lack.eq(+t: Ed.Bodies.Tree(), +ps: Pl.Places) -> {Ed.Tree.lack(t, ps) == Tree.lack.spec(t, ps) : Bool}:
  tree.lack.go.eq(t, False{}, t, ps)

# 2. MonTree Bodies store & O(1) top invariant
# --------------------------------------------

def TreeOk(t: Ed.Bodies.Tree()) -> Data:
  Btp.MonValid(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(a => b => Ed.Measure.join(a, b)), t)

def tree.ok.empty() -> TreeOk(Bt.MonTree.none{}):
  Unit{}

def tree.ok.set.u32(+t: Ed.Bodies.Tree(), k: U32, +b: Maybe<&2, Cd.Body>, hv: TreeOk(t)) -> TreeOk(Ed.Bodies.set.u32(t, k, b)):
  match k:
    case U32{w}: Btp.mon.valid.set(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(a => b => Ed.Measure.join(a, b)), 32n, w, Ed.Slot.of(b), t, hv)

def tree.ok.set(+t: Ed.Bodies.Tree(), +j: Nat, +b: Maybe<&2, Cd.Body>, hv: TreeOk(t)) -> TreeOk(Ed.Bodies.set(t, j, b)):
  tree.ok.set.u32(t, U32.from_nat(j), b, hv)

def bodies.get.none.u32(k: U32) -> {Ed.Bodies.get.u32(Bt.MonTree.none{}, k) == None{} : Maybe<&2, Cd.Body>}:
  match k:
    case U32{w}:
      Equal.cong(Maybe<&2, Ed.Slot>, Maybe<&2, Cd.Body>, m => Ed.May.flat(m),
        Bt.MonTree.get(Ed.Measure, Ed.Slot, 32n, w, Bt.MonTree.none{}), None{},
        Btp.mon.get.none(Ed.Measure, Ed.Slot, 32n, w))

def bodies.get.set.u32(+t: Ed.Bodies.Tree(), k: U32, +b: Maybe<&2, Cd.Body>) ->
  {Ed.Bodies.get.u32(Ed.Bodies.set.u32(t, k, b), k) == b : Maybe<&2, Cd.Body>}:
  match k:
    case U32{w}:
      Equal.cong(Maybe<&2, Ed.Slot>, Maybe<&2, Cd.Body>, m => Ed.May.flat(m),
        Bt.MonTree.get(Ed.Measure, Ed.Slot, 32n, w, Bt.MonTree.set(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(a => b => Ed.Measure.join(a, b)), 32n, w, Ed.Slot.of(b), t)),
        Some{Ed.Slot.of(b)},
        Btp.mon.get.set(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(a => b => Ed.Measure.join(a, b)), 32n, w, Ed.Slot.of(b), t))

def bodies.get.set(+t: Ed.Bodies.Tree(), +j: Nat, +b: Maybe<&2, Cd.Body>) ->
  {Ed.Bodies.get(Ed.Bodies.set(t, j, b), j) == b : Maybe<&2, Cd.Body>}:
  bodies.get.set.u32(t, U32.from_nat(j), b)

def bodies.get.other.u32(+t: Ed.Bodies.Tree(), i: U32, j: U32, +b: Maybe<&2, Cd.Body>, hne: {U32.is_eq(i, j) == False{} : Bool}) ->
  {Ed.Bodies.get.u32(Ed.Bodies.set.u32(t, j, b), i) == Ed.Bodies.get.u32(t, i) : Maybe<&2, Cd.Body>}:
  match i j:
    case U32{wi} U32{wj}:
      Equal.cong(Maybe<&2, Ed.Slot>, Maybe<&2, Cd.Body>, m => Ed.May.flat(m),
        Bt.MonTree.get(Ed.Measure, Ed.Slot, 32n, wi, Bt.MonTree.set(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(a => b => Ed.Measure.join(a, b)), 32n, wj, Ed.Slot.of(b), t)),
        Bt.MonTree.get(Ed.Measure, Ed.Slot, 32n, wi, t),
        Btp.mon.get.other(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(a => b => Ed.Measure.join(a, b)), 32n, wi, wj, Ed.Slot.of(b), t, hne))

def bodies.get.other(+t: Ed.Bodies.Tree(), +i: Nat, +j: Nat, +b: Maybe<&2, Cd.Body>,
  hne: {U32.is_eq(U32.from_nat(i), U32.from_nat(j)) == False{} : Bool}) ->
  {Ed.Bodies.get(Ed.Bodies.set(t, j, b), i) == Ed.Bodies.get(t, i) : Maybe<&2, Cd.Body>}:
  bodies.get.other.u32(t, U32.from_nat(i), U32.from_nat(j), b, hne)

# Nat.max algebra for MonTree measure == Lk.Bodies.top
def nat.le.trans(a: Nat, b: Nat, c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c h1 h2:
    case 0n _ 0n _ _: {==}
    case 0n _ 1n+_ _ _: {==}
    case 1n+p 0n _ h10 _: K.ff({Nat.is_le(1n+p, c) == True{} : Bool}, h10)
    case 1n+p 1n+q 0n _ h20: K.ff({Nat.is_le(1n+p, 0n) == True{} : Bool}, h20)
    case 1n+p 1n+q 1n+r h10 h20: nat.le.trans(p, q, r, h10, h20)

def nat.max.le.l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+p 0n: K.le.refl(p)
    case 1n+p 1n+q: nat.max.le.l(p, q)

def nat.max.le.r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case _ 0n: {==}
    case 0n 1n+q: K.le.refl(q)
    case 1n+p 1n+q: nat.max.le.r(p, q)

def nat.max.lub(a: Nat, b: Nat, c: Nat, ha: {Nat.is_le(a, c) == True{} : Bool}, hb: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b c ha hb:
    case 0n _ _ _ hb0: hb0
    case 1n+p 0n _ ha0 _: ha0
    case 1n+p 1n+q 0n ha0 _: K.ff({Nat.is_le(1n+Nat.max(p, q), 0n) == True{} : Bool}, ha0)
    case 1n+p 1n+q 1n+r ha0 hb0: nat.max.lub(p, q, r, ha0, hb0)

def nat.le.antisym(a: Nat, b: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, a) == True{} : Bool}) -> {a == b : Nat}:
  match a b h1 h2:
    case 0n 0n _ _: {==}
    case 0n 1n+q _ h20: K.ff({0n == 1n+q : Nat}, h20)
    case 1n+p 0n h10 _: K.ff({1n+p == 0n : Nat}, h10)
    case 1n+p 1n+q h10 h20: Equal.cong(Nat, Nat, x => 1n+x, p, q, nat.le.antisym(p, q, h10, h20))

def body.top8.ge8(b: Maybe<&2, Cd.Body>) -> {Nat.is_le(8n, Ed.Body.top8(b)) == True{} : Bool}:
  match b:
    case Some{Cd.Body{_, k, _, _}}: nat.max.le.r(k, 8n)
    case None{}: {==}

def tree.top.ge8(t: Ed.Bodies.Tree(), hv: TreeOk(t)) -> {Nat.is_le(8n, Ed.Bodies.top(t)) == True{} : Bool}:
  match t hv:
    case Bt.MonTree.none{} _: {==}
    case Bt.MonTree.leaf{b} _: body.top8.ge8(Ed.Slot.body(b))
    case Bt.MonTree.node{+m, +lo, +hi} Tuple{em, Tuple{hl, _}}:
      %Equal.sym(Ed.Measure, m, Ed.Measure.join(Ed.Bodies.measure(lo), Ed.Bodies.measure(hi)), em) : {Nat.is_le(8n, Ed.Measure.top(_)) == True{} : Bool}
      nat.le.trans(8n, Ed.Bodies.top(lo), Nat.max(Ed.Bodies.top(lo), Ed.Bodies.top(hi)), tree.top.ge8(lo, hl), nat.max.le.l(Ed.Bodies.top(lo), Ed.Bodies.top(hi)))

def tree.top.ge_at(d: Nat, w: Word(d), t: Ed.Bodies.Tree(), hv: TreeOk(t)) ->
  {Nat.is_le(Ed.Body.top8(Ed.May.flat(Bt.MonTree.get(Ed.Measure, Ed.Slot, d, w, t))), Ed.Bodies.top(t)) == True{} : Bool}:
  match d w t hv:
    case 0n WNil{} Bt.MonTree.none{} _: {==}
    case 0n WNil{} Bt.MonTree.leaf{b} _: K.le.refl(Ed.Body.top8(Ed.Slot.body(b)))
    case 0n WNil{} Bt.MonTree.node{+m, +lo, +hi} hv0: tree.top.ge8(Bt.MonTree.node{m, lo, hi}, hv0)
    case 1n++p WCon{False{}, +r} Bt.MonTree.node{+m, +lo, +hi} Tuple{em, Tuple{hl, _}}:
      %Equal.sym(Ed.Measure, m, Ed.Measure.join(Ed.Bodies.measure(lo), Ed.Bodies.measure(hi)), em) : {Nat.is_le(Ed.Body.top8(Ed.May.flat(Bt.MonTree.get(Ed.Measure, Ed.Slot, p, r, lo))), Ed.Measure.top(_)) == True{} : Bool}
      nat.le.trans(Ed.Body.top8(Ed.May.flat(Bt.MonTree.get(Ed.Measure, Ed.Slot, p, r, lo))), Ed.Bodies.top(lo), Nat.max(Ed.Bodies.top(lo), Ed.Bodies.top(hi)),
        tree.top.ge_at(p, r, lo, hl), nat.max.le.l(Ed.Bodies.top(lo), Ed.Bodies.top(hi)))
    case 1n++p WCon{True{}, +r} Bt.MonTree.node{+m, +lo, +hi} Tuple{em, Tuple{_, hr}}:
      %Equal.sym(Ed.Measure, m, Ed.Measure.join(Ed.Bodies.measure(lo), Ed.Bodies.measure(hi)), em) : {Nat.is_le(Ed.Body.top8(Ed.May.flat(Bt.MonTree.get(Ed.Measure, Ed.Slot, p, r, hi))), Ed.Measure.top(_)) == True{} : Bool}
      nat.le.trans(Ed.Body.top8(Ed.May.flat(Bt.MonTree.get(Ed.Measure, Ed.Slot, p, r, hi))), Ed.Bodies.top(hi), Nat.max(Ed.Bodies.top(lo), Ed.Bodies.top(hi)),
        tree.top.ge_at(p, r, hi, hr), nat.max.le.r(Ed.Bodies.top(lo), Ed.Bodies.top(hi)))
    case 1n+_ WCon{_, _} Bt.MonTree.none{} _: {==}
    case 1n+_ WCon{_, _} Bt.MonTree.leaf{b} _: body.top8.ge8(Ed.Slot.body(b))

def bodies.top.ge_at.u32(+t: Ed.Bodies.Tree(), hv: TreeOk(t), k: U32) ->
  {Nat.is_le(Ed.Body.top8(Ed.Bodies.get.u32(t, k)), Ed.Bodies.top(t)) == True{} : Bool}:
  match k:
    case U32{w}: tree.top.ge_at(32n, w, t, hv)

def bodies.top.ge_at(+t: Ed.Bodies.Tree(), hv: TreeOk(t), +j: Nat) ->
  {Nat.is_le(Ed.Body.top8(Ed.Bodies.get(t, j)), Ed.Bodies.top(t)) == True{} : Bool}:
  bodies.top.ge_at.u32(t, hv, U32.from_nat(j))

def TreeAllLe(t: Ed.Bodies.Tree(), +bound: Nat) -> Data:
  match t:
    case Bt.MonTree.none{}: Unit
    case Bt.MonTree.leaf{b}: {Nat.is_le(Ed.Body.top8(Ed.Slot.body(b)), bound) == True{} : Bool}
    case Bt.MonTree.node{_, lo, hi}: K.P2(TreeAllLe(lo, bound), TreeAllLe(hi, bound))

def bodies.top.le_bound(t: Ed.Bodies.Tree(), hv: TreeOk(t), +bound: Nat, +h8: {Nat.is_le(8n, bound) == True{} : Bool}, hall: TreeAllLe(t, bound)) ->
  {Nat.is_le(Ed.Bodies.top(t), bound) == True{} : Bool}:
  match t hv hall:
    case Bt.MonTree.none{} _ _: h8
    case Bt.MonTree.leaf{_} _ hb: hb
    case Bt.MonTree.node{+m, +lo, +hi} Tuple{em, Tuple{hl, hr}} Tuple{al, ar}:
      %Equal.sym(Ed.Measure, m, Ed.Measure.join(Ed.Bodies.measure(lo), Ed.Bodies.measure(hi)), em) : {Nat.is_le(Ed.Measure.top(_), bound) == True{} : Bool}
      nat.max.lub(Ed.Bodies.top(lo), Ed.Bodies.top(hi), bound, bodies.top.le_bound(lo, hl, bound, h8, al), bodies.top.le_bound(hi, hr, bound, h8, ar))

# Active body list extracted from slots 0..count-1
def ConsMay(mb: Maybe<&2, Cd.Body>, rest: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match mb:
    case Some{b}: Con{b, rest}
    case None{}: rest

def Slots.bodies(n: Nat, +i: Nat, +bs: Ed.Bodies.Tree()) -> List<&2, Cd.Body>:
  match n:
    case 0n: Nil{}
    case 1n+m: ConsMay(Ed.Bodies.get(bs, i), Slots.bodies(m, 1n+i, bs))

def lk.top.ge_init(bs: List<&2, Cd.Body>, +m: Nat) -> {Nat.is_le(m, Lk.Bodies.top(bs, m)) == True{} : Bool}:
  match bs:
    case Nil{}: K.le.refl(m)
    case Con{Cd.Body{_, +k, _, _}, +rest}:
      nat.le.trans(m, Nat.max(k, m), Lk.Bodies.top(rest, Nat.max(k, m)), nat.max.le.r(k, m), lk.top.ge_init(rest, Nat.max(k, m)))

def slots.bodies.top.step(mb: Maybe<&2, Cd.Body>, +rest: List<&2, Cd.Body>, +bound: Nat, +m: Nat,
  hm: {Nat.is_le(m, bound) == True{} : Bool}, hb: {Nat.is_le(Ed.Body.top8(mb), bound) == True{} : Bool},
  rec: @+m0: Nat -> {Nat.is_le(m0, bound) == True{} : Bool} -> {Nat.is_le(Lk.Bodies.top(rest, m0), bound) == True{} : Bool}) ->
  {Nat.is_le(Lk.Bodies.top(ConsMay(mb, rest), m), bound) == True{} : Bool}:
  match mb hb:
    case None{} _: rec(m, hm)
    case Some{Cd.Body{_, +k, _, _}} +hb0:
      +hk = nat.le.trans(k, Nat.max(k, 8n), bound, nat.max.le.l(k, 8n), hb0)
      rec(Nat.max(k, m), nat.max.lub(k, m, bound, hk, hm))

def slots.bodies.top.le(n: Nat, +i: Nat, +bs: Ed.Bodies.Tree(), +hv: TreeOk(bs), +m: Nat, hm: {Nat.is_le(m, Ed.Bodies.top(bs)) == True{} : Bool}) ->
  {Nat.is_le(Lk.Bodies.top(Slots.bodies(n, i, bs), m), Ed.Bodies.top(bs)) == True{} : Bool}:
  match n:
    case 0n: hm
    case 1n++p:
      slots.bodies.top.step(Ed.Bodies.get(bs, i), Slots.bodies(p, 1n+i, bs), Ed.Bodies.top(bs), m, hm,
        bodies.top.ge_at(bs, hv, i), m0 => hm0 => slots.bodies.top.le(p, 1n+i, bs, hv, m0, hm0))

# LAW: When all leaves in bs are within the active list's max, Ed.Bodies.top == Lk.Bodies.top
def bodies.top.eq_list(+count: Nat, +bs: Ed.Bodies.Tree(), +hv: TreeOk(bs),
  hall: TreeAllLe(bs, Lk.Bodies.top(Slots.bodies(count, 0n, bs), 8n))) ->
  {Ed.Bodies.top(bs) == Lk.Bodies.top(Slots.bodies(count, 0n, bs), 8n) : Nat}:
  nat.le.antisym(Ed.Bodies.top(bs), Lk.Bodies.top(Slots.bodies(count, 0n, bs), 8n),
    bodies.top.le_bound(bs, hv, Lk.Bodies.top(Slots.bodies(count, 0n, bs), 8n), lk.top.ge_init(Slots.bodies(count, 0n, bs), 8n), hall),
    slots.bodies.top.le(count, 0n, bs, hv, 8n, tree.top.ge8(bs, hv)))

# 3. Host piece assembly model & Patch soundness
# ----------------------------------------------

type Host is Data:
  Host{machine: List<&2, U32>, header: List<&2, U32>, slots: Bt.BitTree<List<&2, U32>>, count: Nat}

def Host.apply(p: Ed.Patch, h: Host) -> Host:
  match p h:
    case Ed.Patch{+kind, +idx, +ws} Host{+ms, +hd, +sl, +cnt}:
      Bool.pick(Host, U32.is_eq(kind, 77), Host{ws, hd, sl, cnt},
      Bool.pick(Host, U32.is_eq(kind, 72), Host{ms, ws, sl, cnt},
      Bool.pick(Host, U32.is_eq(kind, 70), Host{ms, hd, Bt.BitTree.set32(List<&2, U32>, sl, idx, ws), cnt},
      Bool.pick(Host, U32.is_eq(kind, 78), Host{ms, hd, sl, U32.to_nat(idx)},
        Host{ms, hd, sl, cnt}))))

def Host.applies(ps: List<&2, Ed.Patch>, h: Host) -> Host:
  match ps:
    case Nil{}: h
    case Con{p, rest}: Host.applies(rest, Host.apply(p, h))

def Host.slot(sl: Bt.BitTree<List<&2, U32>>, i: Nat) -> List<&2, U32>:
  Maybe.default(&2, List<&2, U32>, Bt.BitTree.get32(List<&2, U32>, sl, U32.from_nat(i)), Nil{})

def Host.slots.words(n: Nat, +i: Nat, +sl: Bt.BitTree<List<&2, U32>>) -> List<&2, U32>:
  match n:
    case 0n: Nil{}
    case 1n+m: K.app(U32, Host.slot(sl, i), Host.slots.words(m, 1n+i, sl))

def Host.code(h: Host) -> List<&2, U32>:
  match h:
    case Host{_, hd, sl, cnt}: K.app(U32, hd, Host.slots.words(cnt, 0n, sl))

def Host.bytes(h: Host) -> List<&2, Word(8n)>:
  match h:
    case Host{ms, hd, sl, cnt}: Spc.Words.bytes(K.app(U32, ms, K.app(U32, hd, Host.slots.words(cnt, 0n, sl))), Nil{})

def words.bytes.app(xs: List<&2, U32>, +ys: List<&2, U32>, +r: List<&2, Word(8n)>) ->
  {Spc.Words.bytes(K.app(U32, xs, ys), r) == Spc.Words.bytes(xs, Spc.Words.bytes(ys, r)) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, bs => Spc.U32.bytes(x, bs),
      Spc.Words.bytes(K.app(U32, rest, ys), r), Spc.Words.bytes(rest, Spc.Words.bytes(ys, r)), words.bytes.app(rest, ys, r))

def code.bytes.eq(+b: Lk.Box, code: List<&2, U32>) ->
  {Spc.U32.bytes(1, Spc.U32.bytes(U32.from_nat(List.length(&2, U32, Lk.Box.words(b))), Spc.Words.bytes(Lk.Box.words(b), Spc.Words.bytes(code, Nil{})))) == Spc.Code.bytes.box(b, code) : List<&2, Word(8n)>}:
  match code:
    case Nil{}: {==}
    case Con{_, _}: {==}

def host.bytes.is(+b: Lk.Box, +code: List<&2, U32>, +sl: Bt.BitTree<List<&2, U32>>, +hd: List<&2, U32>, +cnt: Nat,
  ec: {K.app(U32, hd, Host.slots.words(cnt, 0n, sl)) == code : List<&2, U32>}) ->
  {Host.bytes(Host{Con{1, Con{U32.from_nat(List.length(&2, U32, Lk.Box.words(b))), Lk.Box.words(b)}}, hd, sl, cnt}) == Spc.Code.bytes.box(b, code) : List<&2, Word(8n)>}:
  %Equal.sym(List<&2, U32>, K.app(U32, hd, Host.slots.words(cnt, 0n, sl)), code, ec) :
    {Spc.Words.bytes(Con{1, Con{U32.from_nat(List.length(&2, U32, Lk.Box.words(b))), K.app(U32, Lk.Box.words(b), _)}}, Nil{}) == Spc.Code.bytes.box(b, code) : List<&2, Word(8n)>}
  %Equal.sym(List<&2, Word(8n)>, Spc.Words.bytes(K.app(U32, Lk.Box.words(b), code), Nil{}), Spc.Words.bytes(Lk.Box.words(b), Spc.Words.bytes(code, Nil{})), words.bytes.app(Lk.Box.words(b), code, Nil{})) :
    {Spc.U32.bytes(1, Spc.U32.bytes(U32.from_nat(List.length(&2, U32, Lk.Box.words(b))), _)) == Spc.Code.bytes.box(b, code) : List<&2, Word(8n)>}
  code.bytes.eq(b, code)

# LAW: Code.patches (used by Plain.patches fallback ladder) reproduces exact Spirv/Link/spec.bend bytes
def code.patches.sound(+b: Lk.Box, +w0: U32, +w1: U32, +w2: U32, +w3: U32, +w4: U32, +rest: List<&2, U32>, h: Host) ->
  K.P2({Host.code(Host.applies(Ed.Code.patches(b, Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, rest}}}}}), h)) == Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, rest}}}}} : List<&2, U32>},
       {Host.bytes(Host.applies(Ed.Code.patches(b, Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, rest}}}}}), h)) == Spc.Code.bytes.box(b, Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, rest}}}}}) : List<&2, Word(8n)>}):
  match h:
    case Host{_, _, +sl, _}:
      +eslot : {Host.slot(Bt.BitTree.set32(List<&2, U32>, sl, 0, rest), 0n) == rest : List<&2, U32>} =
        Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>, m => Maybe.default(&2, List<&2, U32>, m, Nil{}),
          Bt.BitTree.get32(List<&2, U32>, Bt.BitTree.set32(List<&2, U32>, sl, 0, rest), 0), Some{rest},
          Btp.get32.set(List<&2, U32>, 0, rest, sl))
      +ec : {K.app(U32, [w0, w1, w2, w3, w4], K.app(U32, Host.slot(Bt.BitTree.set32(List<&2, U32>, sl, 0, rest), 0n), Nil{})) == Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, rest}}}}} : List<&2, U32>} =
        (%Equal.sym(List<&2, U32>, Host.slot(Bt.BitTree.set32(List<&2, U32>, sl, 0, rest), 0n), rest, eslot) :
          {Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, K.app(U32, _, Nil{})}}}}} == Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, rest}}}}} : List<&2, U32>};
         Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, xs}}}}}, K.app(U32, rest, Nil{}), rest, K.app.nil(U32, rest)))
      (ec, host.bytes.is(b, Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, rest}}}}}, Bt.BitTree.set32(List<&2, U32>, sl, 0, rest), [w0, w1, w2, w3, w4], 1n, ec))

# Slot-level equivalence between Host.slots and linked Ed.Bodies.Tree()
def SlotsMatch(n: Nat, +i: Nat, +sl: Bt.BitTree<List<&2, U32>>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels) -> Data:
  match n:
    case 0n: Unit
    case 1n+m: K.P2({Host.slot(sl, i) == Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls) : List<&2, U32>}, SlotsMatch(m, 1n+i, sl, bs, ps, ls))

def words.link.app(ws: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>) ->
  {Lk.Words.link(ws, ps, ls, r) == K.app(U32, Lk.Words.link(ws, ps, ls, Nil{}), r) : List<&2, U32>}:
  match ws:
    case Nil{}: {==}
    case Con{+w, +rest}: Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{Lk.Word32.number(w, ps, ls), xs},
      Lk.Words.link(rest, ps, ls, r), K.app(U32, Lk.Words.link(rest, ps, ls, Nil{}), r), words.link.app(rest, ps, ls, r))

def slot.link.body(mb: Maybe<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>, +rest_bs: List<&2, Cd.Body>,
  er: {r == Lk.Bodies.link(rest_bs, ps, ls) : List<&2, U32>}) ->
  {K.app(U32, Ed.Slot.words(mb, ps, ls), r) == Lk.Bodies.link(ConsMay(mb, rest_bs), ps, ls) : List<&2, U32>}:
  match mb:
    case None{}: er
    case Some{Cd.Body{_, _, _, +ws}}:
      %Equal.sym(List<&2, U32>, r, Lk.Bodies.link(rest_bs, ps, ls), er) :
        {K.app(U32, Lk.Words.link(ws, ps, ls, Nil{}), _) == Lk.Words.link(ws, ps, ls, Lk.Bodies.link(rest_bs, ps, ls)) : List<&2, U32>}
      Equal.sym(List<&2, U32>, Lk.Words.link(ws, ps, ls, Lk.Bodies.link(rest_bs, ps, ls)), K.app(U32, Lk.Words.link(ws, ps, ls, Nil{}), Lk.Bodies.link(rest_bs, ps, ls)),
        words.link.app(ws, ps, ls, Lk.Bodies.link(rest_bs, ps, ls)))

def slots.words.eq_link(n: Nat, +i: Nat, +sl: Bt.BitTree<List<&2, U32>>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  hm: SlotsMatch(n, i, sl, bs, ps, ls)) ->
  {Host.slots.words(n, i, sl) == Lk.Bodies.link(Slots.bodies(n, i, bs), ps, ls) : List<&2, U32>}:
  match n hm:
    case 0n _: {==}
    case 1n++m Tuple{e0, hrest}:
      %Equal.sym(List<&2, U32>, Host.slot(sl, i), Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls), e0) :
        {K.app(U32, _, Host.slots.words(m, 1n+i, sl)) == Lk.Bodies.link(Slots.bodies(1n+m, i, bs), ps, ls) : List<&2, U32>}
      slot.link.body(Ed.Bodies.get(bs, i), ps, ls, Host.slots.words(m, 1n+i, sl), Slots.bodies(m, 1n+i, bs), slots.words.eq_link(m, 1n+i, sl, bs, ps, ls, hrest))

# LAW: Any Host whose slots 0..count-1 match Ed.Slot.words has Host.slots.words == Lk.Bodies.link
def host.slots.eq_link(+count: Nat, +sl: Bt.BitTree<List<&2, U32>>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  hm: SlotsMatch(count, 0n, sl, bs, ps, ls)) ->
  {Host.slots.words(count, 0n, sl) == Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls) : List<&2, U32>}:
  slots.words.eq_link(count, 0n, sl, bs, ps, ls, hm)

# Unchanged word-linking lemma: if places and labels agree on a body's words, Slot.words is identical
def Word.agree(w: Cd.Word32, +ps0: Pl.Places, +ps1: Pl.Places, +ls0: Lb.Labels, +ls1: Lb.Labels) -> Data:
  match w:
    case Cd.Word32.k{_}: Unit
    case Cd.Word32.label{k}: {Lk.Label.of(k, ls0) == Lk.Label.of(k, ls1) : U32}
    case Cd.Word32.high{k, _}: {Lk.Label.of(k, ls0) == Lk.Label.of(k, ls1) : U32}
    case Cd.Word32.fn{f}: {Pl.Places.get(ps0, Lk.Fn.key(f), 5) == Pl.Places.get(ps1, Lk.Fn.key(f), 5) : Maybe<&2, U32>}

def Words.agree(ws: List<&2, Cd.Word32>, +ps0: Pl.Places, +ps1: Pl.Places, +ls0: Lb.Labels, +ls1: Lb.Labels) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{w, rest}: K.P2(Word.agree(w, ps0, ps1, ls0, ls1), Words.agree(rest, ps0, ps1, ls0, ls1))

def MayWordsAgree(mb: Maybe<&2, Cd.Body>, +ps0: Pl.Places, +ps1: Pl.Places, +ls0: Lb.Labels, +ls1: Lb.Labels) -> Data:
  match mb:
    case Some{Cd.Body{_, _, _, ws}}: Words.agree(ws, ps0, ps1, ls0, ls1)
    case None{}: Unit

def word.number.same(w: Cd.Word32, +ps0: Pl.Places, +ps1: Pl.Places, +ls0: Lb.Labels, +ls1: Lb.Labels,
  ha: Word.agree(w, ps0, ps1, ls0, ls1)) -> {Lk.Word32.number(w, ps0, ls0) == Lk.Word32.number(w, ps1, ls1) : U32}:
  match w ha:
    case Cd.Word32.k{_} _: {==}
    case Cd.Word32.label{_} el: el
    case Cd.Word32.high{+k, +fl} el: Equal.cong(U32, U32, x => U32.or(U32.shln(x, 7n), fl), Lk.Label.of(k, ls0), Lk.Label.of(k, ls1), el)
    case Cd.Word32.fn{+f} ef: Equal.cong(Maybe<&2, U32>, U32, m => Lk.Found(m), Pl.Places.get(ps0, Lk.Fn.key(f), 5), Pl.Places.get(ps1, Lk.Fn.key(f), 5), ef)

def words.link.same(ws: List<&2, Cd.Word32>, +ps0: Pl.Places, +ps1: Pl.Places, +ls0: Lb.Labels, +ls1: Lb.Labels, +r: List<&2, U32>,
  ha: Words.agree(ws, ps0, ps1, ls0, ls1)) -> {Lk.Words.link(ws, ps0, ls0, r) == Lk.Words.link(ws, ps1, ls1, r) : List<&2, U32>}:
  match ws ha:
    case Nil{} _: {==}
    case Con{+w, +rest} Tuple{hw, hrest}:
      %Equal.sym(U32, Lk.Word32.number(w, ps0, ls0), Lk.Word32.number(w, ps1, ls1), word.number.same(w, ps0, ps1, ls0, ls1, hw)) :
        {Con{_, Lk.Words.link(rest, ps0, ls0, r)} == Con{Lk.Word32.number(w, ps1, ls1), Lk.Words.link(rest, ps1, ls1, r)} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{Lk.Word32.number(w, ps1, ls1), xs},
        Lk.Words.link(rest, ps0, ls0, r), Lk.Words.link(rest, ps1, ls1, r), words.link.same(rest, ps0, ps1, ls0, ls1, r, hrest))

def slot.words.same(mb: Maybe<&2, Cd.Body>, +ps0: Pl.Places, +ps1: Pl.Places, +ls0: Lb.Labels, +ls1: Lb.Labels,
  ha: MayWordsAgree(mb, ps0, ps1, ls0, ls1)) ->
  {Ed.Slot.words(mb, ps0, ls0) == Ed.Slot.words(mb, ps1, ls1) : List<&2, U32>}:
  match mb ha:
    case None{} _: {==}
    case Some{Cd.Body{_, _, _, +ws}} hws: words.link.same(ws, ps0, ps1, ls0, ls1, Nil{}, hws)

# Applying Slots.all.go and Slots.dirty to Host
def nat.ne.u32(+i: Nat, +j: Nat, hi: {N.fits(32n, i) == True{} : Bool}, hj: {N.fits(32n, j) == True{} : Bool},
  hne: {Nat.is_eq(i, j) == False{} : Bool}) -> {U32.is_eq(U32.from_nat(i), U32.from_nat(j)) == False{} : Bool}:
  %Equal.sym(U32, U32.from_nat(i), U32{N.from(32n, i)}, N.u32.from(i)) : {U32.is_eq(_, U32.from_nat(j)) == False{} : Bool}
  %Equal.sym(U32, U32.from_nat(j), U32{N.from(32n, j)}, N.u32.from(j)) : {U32.is_eq(U32{N.from(32n, i)}, _) == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, N.from(32n, i), N.from(32n, j)), Nat.cmp(i, j), Q.cmp(32n, i, j, hi, hj)) : {Cmp.is_eq(_) == False{} : Bool}
  hne

def nat.lt.ne(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b h:
    case 0n 0n h0: K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h0)
    case 0n 1n+_ _: {==}
    case 1n+p 0n h0: K.ff({Nat.is_eq(1n+p, 0n) == False{} : Bool}, h0)
    case 1n+p 1n+q h0: nat.lt.ne(p, q, h0)

def slots.all.step(n: Nat, +i: Nat, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, Ed.Patch>,
  +ms: List<&2, U32>, +hd: List<&2, U32>, +sl: Bt.BitTree<List<&2, U32>>, +cnt: Nat) ->
  {Host.applies(Ed.Slots.all.go(n, i, bs, ps, ls, r), Host{ms, hd, sl, cnt}) ==
   Host.applies(r, Host.applies(Ed.Slots.all.go(n, i, bs, ps, ls, Nil{}), Host{ms, hd, sl, cnt})) : Host}:
  match n:
    case 0n: {==}
    case 1n+m:
      slots.all.step(m, 1n+i, bs, ps, ls, r, ms, hd, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(i), Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls)), cnt)

def Slots.put_all(n: Nat, +i: Nat, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, sl: Bt.BitTree<List<&2, U32>>) -> Bt.BitTree<List<&2, U32>>:
  match n:
    case 0n: sl
    case 1n+m: Slots.put_all(m, 1n+i, bs, ps, ls, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(i), Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls)))

def slots.all.host(n: Nat, +i: Nat, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  +ms: List<&2, U32>, +hd: List<&2, U32>, +sl: Bt.BitTree<List<&2, U32>>, +cnt: Nat) ->
  {Host.applies(Ed.Slots.all.go(n, i, bs, ps, ls, Nil{}), Host{ms, hd, sl, cnt}) == Host{ms, hd, Slots.put_all(n, i, bs, ps, ls, sl), cnt} : Host}:
  match n:
    case 0n: {==}
    case 1n+m: slots.all.host(m, 1n+i, bs, ps, ls, ms, hd, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(i), Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls)), cnt)

def host.slot.set(+sl: Bt.BitTree<List<&2, U32>>, +i: Nat, +ws: List<&2, U32>) ->
  {Host.slot(Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(i), ws), i) == ws : List<&2, U32>}:
  Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>, x => Maybe.default(&2, List<&2, U32>, x, Nil{}),
    Bt.BitTree.get32(List<&2, U32>, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(i), ws), U32.from_nat(i)), Some{ws},
    Btp.get32.set(List<&2, U32>, U32.from_nat(i), ws, sl))

def host.slot.other(+sl: Bt.BitTree<List<&2, U32>>, +k: Nat, +i: Nat, +ws: List<&2, U32>,
  hfk: {N.fits(32n, k) == True{} : Bool}, hfi: {N.fits(32n, i) == True{} : Bool}, hne: {Nat.is_eq(k, i) == False{} : Bool}) ->
  {Host.slot(Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(i), ws), k) == Host.slot(sl, k) : List<&2, U32>}:
  Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>, x => Maybe.default(&2, List<&2, U32>, x, Nil{}),
    Bt.BitTree.get32(List<&2, U32>, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(i), ws), U32.from_nat(k)),
    Bt.BitTree.get32(List<&2, U32>, sl, U32.from_nat(k)),
    Btp.get32.other(List<&2, U32>, U32.from_nat(k), U32.from_nat(i), ws, sl, nat.ne.u32(k, i, hfk, hfi, hne)))

def nat.lt.self(i: Nat) -> {Nat.is_lt(i, 1n+i) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+p: nat.lt.self(p)

def slots.all.lt(n: Nat, +i: Nat, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, +sl: Bt.BitTree<List<&2, U32>>, +k: Nat,
  +hf: {N.fits(32n, Nat.add(i, n)) == True{} : Bool}, +hk: {Nat.is_lt(k, i) == True{} : Bool}) ->
  {Host.slot(Slots.put_all(n, i, bs, ps, ls, sl), k) == Host.slot(sl, k) : List<&2, U32>}:
  match n:
    case 0n: {==}
    case 1n++m:
      +sl0 = Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(i), Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls))
      +hf1 : {N.fits(32n, Nat.add(1n+i, m)) == True{} : Bool} = (%K.add.succ(i, m) : {N.fits(32n, _) == True{} : Bool}; hf)
      +hfi = N.fits.le(32n, i, Nat.add(i, 1n+m), K.le.add(i, 1n+m), hf)
      +hfk = N.fits.le(32n, k, i, K.lt.weak(k, i, hk), hfi)
      Equal.trans(List<&2, U32>, Host.slot(Slots.put_all(m, 1n+i, bs, ps, ls, sl0), k), Host.slot(sl0, k), Host.slot(sl, k),
        slots.all.lt(m, 1n+i, bs, ps, ls, sl0, k, hf1, K.lt.succ(k, i, hk)),
        host.slot.other(sl, k, i, Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls), hfk, hfi, nat.lt.ne(k, i, hk)))

def Machine.words(+b: Lk.Box) -> List<&2, U32>:
  Con{1, Con{U32.from_nat(List.length(&2, U32, Lk.Box.words(b))), Lk.Box.words(b)}}

def patches.full.fin(send_m: Bool, +top_changed: Bool, +count_changed: Bool, +b: Lk.Box, +top: U32, +count: Nat,
  +dirty: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  +ms0: List<&2, U32>, +hd0: List<&2, U32>, +sl0: Bt.BitTree<List<&2, U32>>, +cnt0: Nat,
  ecnt: {U32.to_nat(U32.from_nat(count)) == count : Nat}) ->
  {Host.applies(Ed.Patches.of(True{}, send_m, top_changed, count_changed, b, top, count, dirty, bs, ps, ls), Host{ms0, hd0, sl0, cnt0}) ==
   Host{Bool.pick(List<&2, U32>, send_m, Machine.words(b), ms0), Ed.Header.words(top), Slots.put_all(count, 0n, bs, ps, ls, sl0), count} : Host}:
  match send_m:
    case True{}:
      +ms1 = Machine.words(b)
      +sl1 = Slots.put_all(count, 0n, bs, ps, ls, sl0)
      %Equal.sym(Host, Host.applies(Ed.Slots.all.go(count, 0n, bs, ps, ls, [Ed.Patch{78, U32.from_nat(count), Nil{}}]), Host{ms1, Ed.Header.words(top), sl0, cnt0}),
        Host.applies([Ed.Patch{78, U32.from_nat(count), Nil{}}], Host.applies(Ed.Slots.all.go(count, 0n, bs, ps, ls, Nil{}), Host{ms1, Ed.Header.words(top), sl0, cnt0})),
        slots.all.step(count, 0n, bs, ps, ls, [Ed.Patch{78, U32.from_nat(count), Nil{}}], ms1, Ed.Header.words(top), sl0, cnt0)) : {_ == Host{ms1, Ed.Header.words(top), sl1, count} : Host}
      %Equal.sym(Host, Host.applies(Ed.Slots.all.go(count, 0n, bs, ps, ls, Nil{}), Host{ms1, Ed.Header.words(top), sl0, cnt0}), Host{ms1, Ed.Header.words(top), sl1, cnt0},
        slots.all.host(count, 0n, bs, ps, ls, ms1, Ed.Header.words(top), sl0, cnt0)) :
        {Host.applies([Ed.Patch{78, U32.from_nat(count), Nil{}}], _) == Host{ms1, Ed.Header.words(top), sl1, count} : Host}
      Equal.cong(Nat, Host, c => Host{ms1, Ed.Header.words(top), sl1, c}, U32.to_nat(U32.from_nat(count)), count, ecnt)
    case False{}:
      +sl1 = Slots.put_all(count, 0n, bs, ps, ls, sl0)
      %Equal.sym(Host, Host.applies(Ed.Slots.all.go(count, 0n, bs, ps, ls, [Ed.Patch{78, U32.from_nat(count), Nil{}}]), Host{ms0, Ed.Header.words(top), sl0, cnt0}),
        Host.applies([Ed.Patch{78, U32.from_nat(count), Nil{}}], Host.applies(Ed.Slots.all.go(count, 0n, bs, ps, ls, Nil{}), Host{ms0, Ed.Header.words(top), sl0, cnt0})),
        slots.all.step(count, 0n, bs, ps, ls, [Ed.Patch{78, U32.from_nat(count), Nil{}}], ms0, Ed.Header.words(top), sl0, cnt0)) : {_ == Host{ms0, Ed.Header.words(top), sl1, count} : Host}
      %Equal.sym(Host, Host.applies(Ed.Slots.all.go(count, 0n, bs, ps, ls, Nil{}), Host{ms0, Ed.Header.words(top), sl0, cnt0}), Host{ms0, Ed.Header.words(top), sl1, cnt0},
        slots.all.host(count, 0n, bs, ps, ls, ms0, Ed.Header.words(top), sl0, cnt0)) :
        {Host.applies([Ed.Patch{78, U32.from_nat(count), Nil{}}], _) == Host{ms0, Ed.Header.words(top), sl1, count} : Host}
      Equal.cong(Nat, Host, c => Host{ms0, Ed.Header.words(top), sl1, c}, U32.to_nat(U32.from_nat(count)), count, ecnt)

def slots.all.match(n: Nat, +i: Nat, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, +sl: Bt.BitTree<List<&2, U32>>,
  +hf: {N.fits(32n, Nat.add(i, n)) == True{} : Bool}) ->
  SlotsMatch(n, i, Slots.put_all(n, i, bs, ps, ls, sl), bs, ps, ls):
  match n:
    case 0n: Unit{}
    case 1n++m:
      +sl0 = Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(i), Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls))
      +hf1 : {N.fits(32n, Nat.add(1n+i, m)) == True{} : Bool} = (%K.add.succ(i, m) : {N.fits(32n, _) == True{} : Bool}; hf)
      (Equal.trans(List<&2, U32>, Host.slot(Slots.put_all(m, 1n+i, bs, ps, ls, sl0), i), Host.slot(sl0, i), Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls),
         slots.all.lt(m, 1n+i, bs, ps, ls, sl0, i, hf1, nat.lt.self(i)),
         host.slot.set(sl, i, Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls))),
       slots.all.match(m, 1n+i, bs, ps, ls, sl0, hf1))

# LAW: Full patch emission reproduces exact Lk.Bodies.link code words
def patches.full.code(+send_m: Bool, +top_changed: Bool, +count_changed: Bool, +b: Lk.Box, +top: U32, +count: Nat,
  +dirty: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  +hcnt: {Nt.Nat.fits(count) == True{} : Bool}, h: Host) ->
  {Host.code(Host.applies(Ed.Patches.of(True{}, send_m, top_changed, count_changed, b, top, count, dirty, bs, ps, ls), h)) ==
   K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls)) : List<&2, U32>}:
  match h:
    case Host{+ms0, +hd0, +sl0, +cnt0}:
      +hf32 : {N.fits(32n, count) == True{} : Bool} = (%N.u32.from(count) : {Nat.is_eq(U32.to_nat(_), count) == True{} : Bool}; hcnt)
      +ecnt : {U32.to_nat(U32.from_nat(count)) == count : Nat} = U321.to.from(count, hf32)
      +ms1 = Bool.pick(List<&2, U32>, send_m, Machine.words(b), ms0)
      +sl1 = Slots.put_all(count, 0n, bs, ps, ls, sl0)
      +hfin = patches.full.fin(send_m, top_changed, count_changed, b, top, count, dirty, bs, ps, ls, ms0, hd0, sl0, cnt0, ecnt)
      %Equal.sym(Host, Host.applies(Ed.Patches.of(True{}, send_m, top_changed, count_changed, b, top, count, dirty, bs, ps, ls), Host{ms0, hd0, sl0, cnt0}), Host{ms1, Ed.Header.words(top), sl1, count}, hfin) :
        {Host.code(_) == K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => K.app(U32, Ed.Header.words(top), xs), Host.slots.words(count, 0n, sl1), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls),
        host.slots.eq_link(count, sl1, bs, ps, ls, slots.all.match(count, 0n, bs, ps, ls, sl0, hf32)))

# LAW: Full patch emission with send_m == True reproduces exact Spc.Code.bytes.box program bytes
def patches.full.bytes(+top_changed: Bool, +count_changed: Bool, +b: Lk.Box, +top: U32, +count: Nat,
  +dirty: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  +hcnt: {Nt.Nat.fits(count) == True{} : Bool}, h: Host) ->
  {Host.bytes(Host.applies(Ed.Patches.of(True{}, True{}, top_changed, count_changed, b, top, count, dirty, bs, ps, ls), h)) ==
   Spc.Code.bytes.box(b, K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls))) : List<&2, Word(8n)>}:
  match h:
    case Host{+ms0, +hd0, +sl0, +cnt0}:
      +hf32 : {N.fits(32n, count) == True{} : Bool} = (%N.u32.from(count) : {Nat.is_eq(U32.to_nat(_), count) == True{} : Bool}; hcnt)
      +ecnt : {U32.to_nat(U32.from_nat(count)) == count : Nat} = U321.to.from(count, hf32)
      +sl1 = Slots.put_all(count, 0n, bs, ps, ls, sl0)
      +hfin = patches.full.fin(True{}, top_changed, count_changed, b, top, count, dirty, bs, ps, ls, ms0, hd0, sl0, cnt0, ecnt)
      +ecode : {K.app(U32, Ed.Header.words(top), Host.slots.words(count, 0n, sl1)) == K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls)) : List<&2, U32>} =
        Equal.cong(List<&2, U32>, List<&2, U32>, xs => K.app(U32, Ed.Header.words(top), xs), Host.slots.words(count, 0n, sl1), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls),
          host.slots.eq_link(count, sl1, bs, ps, ls, slots.all.match(count, 0n, bs, ps, ls, sl0, hf32)))
      %Equal.sym(Host, Host.applies(Ed.Patches.of(True{}, True{}, top_changed, count_changed, b, top, count, dirty, bs, ps, ls), Host{ms0, hd0, sl0, cnt0}), Host{Machine.words(b), Ed.Header.words(top), sl1, count}, hfin) :
        {Host.bytes(_) == Spc.Code.bytes.box(b, K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls))) : List<&2, Word(8n)>}
      host.bytes.is(b, K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls)), sl1, Ed.Header.words(top), count, ecode)

# Minimal incremental patches (Slots.dirty) preserve SlotsMatch & match fresh Lk.Bodies.link
def InDirty(js: List<&2, Nat>, +k: Nat) -> Bool:
  match js:
    case Nil{}: False{}
    case Con{j, rest}: Nat.is_eq(k, j) || InDirty(rest, k)

def Slots.put_dirty(js: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, sl: Bt.BitTree<List<&2, U32>>) -> Bt.BitTree<List<&2, U32>>:
  match js:
    case Nil{}: sl
    case Con{+j, rest}: Slots.put_dirty(rest, bs, ps, ls, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(j), Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls)))

def slots.dirty.host(js: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  +ms: List<&2, U32>, +hd: List<&2, U32>, +sl: Bt.BitTree<List<&2, U32>>, +cnt: Nat) ->
  {Host.applies(Ed.Slots.dirty(js, bs, ps, ls, Nil{}), Host{ms, hd, sl, cnt}) == Host{ms, hd, Slots.put_dirty(js, bs, ps, ls, sl), cnt} : Host}:
  match js:
    case Nil{}: {==}
    case Con{+j, rest}: slots.dirty.host(rest, bs, ps, ls, ms, hd, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(j), Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls)), cnt)

def slots.dirty.step(js: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, Ed.Patch>,
  +ms: List<&2, U32>, +hd: List<&2, U32>, +sl: Bt.BitTree<List<&2, U32>>, +cnt: Nat) ->
  {Host.applies(Ed.Slots.dirty(js, bs, ps, ls, r), Host{ms, hd, sl, cnt}) ==
   Host.applies(r, Host.applies(Ed.Slots.dirty(js, bs, ps, ls, Nil{}), Host{ms, hd, sl, cnt})) : Host}:
  match js:
    case Nil{}: {==}
    case Con{+j, +rest}:
      slots.dirty.step(rest, bs, ps, ls, r, ms, hd, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(j), Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls)), cnt)

def dirty.all_fit(js: List<&2, Nat>) -> Data:
  match js:
    case Nil{}: Unit
    case Con{j, rest}: K.P2({N.fits(32n, j) == True{} : Bool}, dirty.all_fit(rest))

def slots.dirty.out(js: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, +sl: Bt.BitTree<List<&2, U32>>, +k: Nat,
  hfit: dirty.all_fit(js), +hfk: {N.fits(32n, k) == True{} : Bool}, +hout: {InDirty(js, k) == False{} : Bool}) ->
  {Host.slot(Slots.put_dirty(js, bs, ps, ls, sl), k) == Host.slot(sl, k) : List<&2, U32>}:
  match js hfit:
    case Nil{} _: {==}
    case Con{+j, +rest} Tuple{+hfj, hfr}:
      +ws_j = Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls)
      +sl0 = Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(j), ws_j)
      +hne = Bls.or.f.l(Nat.is_eq(k, j), InDirty(rest, k), hout)
      +hnr = Bls.or.f.r(Nat.is_eq(k, j), InDirty(rest, k), hout)
      Equal.trans(List<&2, U32>, Host.slot(Slots.put_dirty(rest, bs, ps, ls, sl0), k), Host.slot(sl0, k), Host.slot(sl, k),
        slots.dirty.out(rest, bs, ps, ls, sl0, k, hfr, hfk, hnr),
        host.slot.other(sl, k, j, ws_j, hfk, hfj, hne))

def dirty.in.step(+rest: List<&2, Nat>, +k: Nat, +j: Nat, eq: Bool, eeq: {Nat.is_eq(k, j) == eq : Bool}, inr: Bool, einr: {InDirty(rest, k) == inr : Bool},
  +sl: Bt.BitTree<List<&2, U32>>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  hfr: dirty.all_fit(rest), hfk: {N.fits(32n, k) == True{} : Bool}, hi: {(Nat.is_eq(k, j) || InDirty(rest, k)) == True{} : Bool},
  rec: {InDirty(rest, k) == True{} : Bool} ->
    {Host.slot(Slots.put_dirty(rest, bs, ps, ls, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(j), Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls))), k) == Ed.Slot.words(Ed.Bodies.get(bs, k), ps, ls) : List<&2, U32>}) ->
  {Host.slot(Slots.put_dirty(rest, bs, ps, ls, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(j), Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls))), k) == Ed.Slot.words(Ed.Bodies.get(bs, k), ps, ls) : List<&2, U32>}:
  match eq eeq inr einr:
    case _ _ True{} einr0: rec(einr0)
    case True{} eeq0 False{} einr0:
      +ekj = K.eq.nat(k, j, eeq0)
      +sl0 = Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(j), Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls))
      +es1 = slots.dirty.out(rest, bs, ps, ls, sl0, k, hfr, hfk, einr0)
      %Equal.sym(Nat, k, j, ekj) : {Host.slot(Slots.put_dirty(rest, bs, ps, ls, sl0), _) == Ed.Slot.words(Ed.Bodies.get(bs, _), ps, ls) : List<&2, U32>}
      Equal.trans(List<&2, U32>, Host.slot(Slots.put_dirty(rest, bs, ps, ls, sl0), j), Host.slot(sl0, j), Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls),
        (%ekj : {Host.slot(Slots.put_dirty(rest, bs, ps, ls, sl0), _) == Host.slot(sl0, _) : List<&2, U32>}; es1),
        host.slot.set(sl, j, Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls)))
    case False{} eeq0 False{} einr0:
      +h1 : {InDirty(rest, k) == True{} : Bool} = (%eeq0 : {(_ || InDirty(rest, k)) == True{} : Bool}; hi)
      +h0 : {False{} == True{} : Bool} = (%einr0 : {_ == True{} : Bool}; h1)
      K.ff({Host.slot(Slots.put_dirty(rest, bs, ps, ls, Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(j), Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls))), k) == Ed.Slot.words(Ed.Bodies.get(bs, k), ps, ls) : List<&2, U32>}, h0)

def slots.dirty.in(js: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, +sl: Bt.BitTree<List<&2, U32>>, +k: Nat,
  hfit: dirty.all_fit(js), +hfk: {N.fits(32n, k) == True{} : Bool}, hin: {InDirty(js, k) == True{} : Bool}) ->
  {Host.slot(Slots.put_dirty(js, bs, ps, ls, sl), k) == Ed.Slot.words(Ed.Bodies.get(bs, k), ps, ls) : List<&2, U32>}:
  match js hfit:
    case Nil{} _: K.ff({Host.slot(sl, k) == Ed.Slot.words(Ed.Bodies.get(bs, k), ps, ls) : List<&2, U32>}, hin)
    case Con{+j, +rest} Tuple{_, +hfr}:
      +sl0 = Bt.BitTree.set32(List<&2, U32>, sl, U32.from_nat(j), Ed.Slot.words(Ed.Bodies.get(bs, j), ps, ls))
      dirty.in.step(rest, k, j, Nat.is_eq(k, j), {==}, InDirty(rest, k), {==}, sl, bs, ps, ls, hfr, hfk, hin,
        hr => slots.dirty.in(rest, bs, ps, ls, sl0, k, hfr, hfk, hr))

def CleanSlot(b: Bool, +i: Nat, +sl0: Bt.BitTree<List<&2, U32>>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels) -> Data:
  match b:
    case True{}: Unit
    case False{}: {Host.slot(sl0, i) == Ed.Slot.words(Ed.Bodies.get(bs, i), ps, ls) : List<&2, U32>}

def CleanMatch(n: Nat, +i: Nat, +dirty: List<&2, Nat>, +sl0: Bt.BitTree<List<&2, U32>>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels) -> Data:
  match n:
    case 0n: Unit
    case 1n+m: K.P2(CleanSlot(InDirty(dirty, i), i, sl0, bs, ps, ls), CleanMatch(m, 1n+i, dirty, sl0, bs, ps, ls))

def patches.inc.slot(+dirty: List<&2, Nat>, +k: Nat, b: Bool, eb: {InDirty(dirty, k) == b : Bool},
  +sl0: Bt.BitTree<List<&2, U32>>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  hfit: dirty.all_fit(dirty), hfk: {N.fits(32n, k) == True{} : Bool},
  hc: CleanSlot(b, k, sl0, bs, ps, ls)) ->
  {Host.slot(Slots.put_dirty(dirty, bs, ps, ls, sl0), k) == Ed.Slot.words(Ed.Bodies.get(bs, k), ps, ls) : List<&2, U32>}:
  match b eb hc:
    case True{} eb0 _: slots.dirty.in(dirty, bs, ps, ls, sl0, k, hfit, hfk, eb0)
    case False{} eb0 hc0:
      Equal.trans(List<&2, U32>, Host.slot(Slots.put_dirty(dirty, bs, ps, ls, sl0), k), Host.slot(sl0, k), Ed.Slot.words(Ed.Bodies.get(bs, k), ps, ls),
        slots.dirty.out(dirty, bs, ps, ls, sl0, k, hfit, hfk, eb0), hc0)

def slots.dirty.match(n: Nat, +i: Nat, +dirty: List<&2, Nat>, +sl0: Bt.BitTree<List<&2, U32>>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  +hf: {N.fits(32n, Nat.add(i, n)) == True{} : Bool}, +hfit: dirty.all_fit(dirty), hc: CleanMatch(n, i, dirty, sl0, bs, ps, ls)) ->
  SlotsMatch(n, i, Slots.put_dirty(dirty, bs, ps, ls, sl0), bs, ps, ls):
  match n hc:
    case 0n _: Unit{}
    case 1n++m Tuple{h0, hrest}:
      +hfi = N.fits.le(32n, i, Nat.add(i, 1n+m), K.le.add(i, 1n+m), hf)
      +hf1 : {N.fits(32n, Nat.add(1n+i, m)) == True{} : Bool} = (%K.add.succ(i, m) : {N.fits(32n, _) == True{} : Bool}; hf)
      (patches.inc.slot(dirty, i, InDirty(dirty, i), {==}, sl0, bs, ps, ls, hfit, hfi, h0),
       slots.dirty.match(m, 1n+i, dirty, sl0, bs, ps, ls, hf1, hfit, hrest))

def patches.inc.fin(top_changed: Bool, count_changed: Bool, +b: Lk.Box, +top: U32, +count: Nat,
  +dirty: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  +ms: List<&2, U32>, +hd0: List<&2, U32>, +sl0: Bt.BitTree<List<&2, U32>>, +cnt0: Nat,
  ecnt: {U32.to_nat(U32.from_nat(count)) == count : Nat},
  hhd: {top_changed == False{} : Bool} -> {hd0 == Ed.Header.words(top) : List<&2, U32>},
  hcc: {count_changed == False{} : Bool} -> {cnt0 == count : Nat}) ->
  {Host.applies(Ed.Patches.of(False{}, False{}, top_changed, count_changed, b, top, count, dirty, bs, ps, ls), Host{ms, hd0, sl0, cnt0}) ==
   Host{ms, Ed.Header.words(top), Slots.put_dirty(dirty, bs, ps, ls, sl0), count} : Host}:
  match top_changed count_changed:
    case True{} True{}:
      +sl1 = Slots.put_dirty(dirty, bs, ps, ls, sl0)
      +esl = slots.dirty.host(dirty, bs, ps, ls, ms, Ed.Header.words(top), sl0, cnt0)
      %Equal.sym(Host, Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, [Ed.Patch{78, U32.from_nat(count), Nil{}}]), Host{ms, Ed.Header.words(top), sl0, cnt0}),
        Host.applies([Ed.Patch{78, U32.from_nat(count), Nil{}}], Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, Nil{}), Host{ms, Ed.Header.words(top), sl0, cnt0})),
        slots.dirty.step(dirty, bs, ps, ls, [Ed.Patch{78, U32.from_nat(count), Nil{}}], ms, Ed.Header.words(top), sl0, cnt0)) : {_ == Host{ms, Ed.Header.words(top), sl1, count} : Host}
      %Equal.sym(Host, Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, Nil{}), Host{ms, Ed.Header.words(top), sl0, cnt0}), Host{ms, Ed.Header.words(top), sl1, cnt0}, esl) :
        {Host.applies([Ed.Patch{78, U32.from_nat(count), Nil{}}], _) == Host{ms, Ed.Header.words(top), sl1, count} : Host}
      Equal.cong(Nat, Host, c => Host{ms, Ed.Header.words(top), sl1, c}, U32.to_nat(U32.from_nat(count)), count, ecnt)
    case True{} False{}:
      +sl1 = Slots.put_dirty(dirty, bs, ps, ls, sl0)
      +esl = slots.dirty.host(dirty, bs, ps, ls, ms, Ed.Header.words(top), sl0, cnt0)
      %Equal.sym(Host, Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, Nil{}), Host{ms, Ed.Header.words(top), sl0, cnt0}), Host{ms, Ed.Header.words(top), sl1, cnt0}, esl) : {_ == Host{ms, Ed.Header.words(top), sl1, count} : Host}
      Equal.cong(Nat, Host, c => Host{ms, Ed.Header.words(top), sl1, c}, cnt0, count, hcc({==}))
    case False{} True{}:
      +sl1 = Slots.put_dirty(dirty, bs, ps, ls, sl0)
      +esl = slots.dirty.host(dirty, bs, ps, ls, ms, Ed.Header.words(top), sl0, cnt0)
      %Equal.sym(List<&2, U32>, hd0, Ed.Header.words(top), hhd({==})) : {Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, [Ed.Patch{78, U32.from_nat(count), Nil{}}]), Host{ms, _, sl0, cnt0}) == Host{ms, Ed.Header.words(top), sl1, count} : Host}
      %Equal.sym(Host, Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, [Ed.Patch{78, U32.from_nat(count), Nil{}}]), Host{ms, Ed.Header.words(top), sl0, cnt0}),
        Host.applies([Ed.Patch{78, U32.from_nat(count), Nil{}}], Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, Nil{}), Host{ms, Ed.Header.words(top), sl0, cnt0})),
        slots.dirty.step(dirty, bs, ps, ls, [Ed.Patch{78, U32.from_nat(count), Nil{}}], ms, Ed.Header.words(top), sl0, cnt0)) : {_ == Host{ms, Ed.Header.words(top), sl1, count} : Host}
      %Equal.sym(Host, Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, Nil{}), Host{ms, Ed.Header.words(top), sl0, cnt0}), Host{ms, Ed.Header.words(top), sl1, cnt0}, esl) :
        {Host.applies([Ed.Patch{78, U32.from_nat(count), Nil{}}], _) == Host{ms, Ed.Header.words(top), sl1, count} : Host}
      Equal.cong(Nat, Host, c => Host{ms, Ed.Header.words(top), sl1, c}, U32.to_nat(U32.from_nat(count)), count, ecnt)
    case False{} False{}:
      +sl1 = Slots.put_dirty(dirty, bs, ps, ls, sl0)
      +esl = slots.dirty.host(dirty, bs, ps, ls, ms, Ed.Header.words(top), sl0, cnt0)
      %Equal.sym(List<&2, U32>, hd0, Ed.Header.words(top), hhd({==})) : {Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, Nil{}), Host{ms, _, sl0, cnt0}) == Host{ms, Ed.Header.words(top), sl1, count} : Host}
      %Equal.sym(Host, Host.applies(Ed.Slots.dirty(dirty, bs, ps, ls, Nil{}), Host{ms, Ed.Header.words(top), sl0, cnt0}), Host{ms, Ed.Header.words(top), sl1, cnt0}, esl) : {_ == Host{ms, Ed.Header.words(top), sl1, count} : Host}
      Equal.cong(Nat, Host, c => Host{ms, Ed.Header.words(top), sl1, c}, cnt0, count, hcc({==}))

# LAW: Minimal incremental patches (full == False{}) on a synced Host yield the EXACT same
# SPIR-V code words and program bytes as fresh full linking (Lk.Bodies.link / Spc.Code.bytes.box)
def patches.inc.sound(top_changed: Bool, count_changed: Bool, +b: Lk.Box, +top: U32, +count: Nat,
  +dirty: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels,
  +sl0: Bt.BitTree<List<&2, U32>>, +hd0: List<&2, U32>, +cnt0: Nat,
  +hcnt: {Nt.Nat.fits(count) == True{} : Bool}, +hfit: dirty.all_fit(dirty),
  hhd: {top_changed == False{} : Bool} -> {hd0 == Ed.Header.words(top) : List<&2, U32>},
  hcc: {count_changed == False{} : Bool} -> {cnt0 == count : Nat},
  hclean: CleanMatch(count, 0n, dirty, sl0, bs, ps, ls)) ->
  K.P2({Host.code(Host.applies(Ed.Patches.of(False{}, False{}, top_changed, count_changed, b, top, count, dirty, bs, ps, ls),
          Host{Machine.words(b), hd0, sl0, cnt0})) ==
        K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls)) : List<&2, U32>},
       {Host.bytes(Host.applies(Ed.Patches.of(False{}, False{}, top_changed, count_changed, b, top, count, dirty, bs, ps, ls),
          Host{Machine.words(b), hd0, sl0, cnt0})) ==
        Spc.Code.bytes.box(b, K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls))) : List<&2, Word(8n)>}):
  +ms = Machine.words(b)
  +hf32 : {N.fits(32n, count) == True{} : Bool} = (%N.u32.from(count) : {Nat.is_eq(U32.to_nat(_), count) == True{} : Bool}; hcnt)
  +ecnt : {U32.to_nat(U32.from_nat(count)) == count : Nat} = U321.to.from(count, hf32)
  +sl1 = Slots.put_dirty(dirty, bs, ps, ls, sl0)
  +hfin = patches.inc.fin(top_changed, count_changed, b, top, count, dirty, bs, ps, ls, ms, hd0, sl0, cnt0, ecnt, hhd, hcc)
  +ecode : {Host.code(Host{ms, Ed.Header.words(top), sl1, count}) == K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls)) : List<&2, U32>} =
    Equal.cong(List<&2, U32>, List<&2, U32>, xs => K.app(U32, Ed.Header.words(top), xs), Host.slots.words(count, 0n, sl1), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls),
      host.slots.eq_link(count, sl1, bs, ps, ls, slots.dirty.match(count, 0n, dirty, sl0, bs, ps, ls, hf32, hfit, hclean)))
  ((%Equal.sym(Host, Host.applies(Ed.Patches.of(False{}, False{}, top_changed, count_changed, b, top, count, dirty, bs, ps, ls), Host{ms, hd0, sl0, cnt0}), Host{ms, Ed.Header.words(top), sl1, count}, hfin) :
      {Host.code(_) == K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls)) : List<&2, U32>}; ecode),
   (%Equal.sym(Host, Host.applies(Ed.Patches.of(False{}, False{}, top_changed, count_changed, b, top, count, dirty, bs, ps, ls), Host{ms, hd0, sl0, cnt0}), Host{ms, Ed.Header.words(top), sl1, count}, hfin) :
      {Host.bytes(_) == Spc.Code.bytes.box(b, K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls))) : List<&2, Word(8n)>};
    host.bytes.is(b, K.app(U32, Ed.Header.words(top), Lk.Bodies.link(Slots.bodies(count, 0n, bs), ps, ls)), sl1, Ed.Header.words(top), count, ecode)))
