# Incremental SPIR-V linker
# =========================
#
# Per-def incremental linking and patching on top of Targets/shared/{place,label,homes,walk,build,backend}.
# Maintains stable function slots in Pl.Places (O(log N) size & prefix-sum updates), reference-counted
# order-independent labels in Lb.Labels, and active bodies in a MonTree<Nat, Maybe<Cd.Body>> caching
# max locals per subtree (O(1) top query, O(log N) updates, zero O(N) top rescan). Same-size edits
# with unchanged colliding labels and unchanged max locals relink and emit patches for ONLY the edited
# slots; size/label/top changes relink active slots without recompiling untouched defs and without
# resending the machine shader.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/ctrl.bend as Ct
import ../../../Shared/wire.bend as Wi
import ../../../Shared/bittree.bend as Bt
import ../../../Book/impl.bend as Bk
import ../../../Book/Same/impl.bend as Sm
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../shared/place.bend as Pl
import ../../shared/label.bend as Lb
import ../../shared/build.bend as Tb
import ../../shared/backend.bend as Be
import ../Machine/impl.bend as Ma
import ../Code/impl.bend as Cd
import ./impl.bend as Lk
import ../Build/impl.bend as Bui

# Objects & runtime
# -----------------

# runtime handle kept by the incremental engine: opaque box, compiled runtime bodies, and start bodies
type Runtime is Data:
  Runtime{box: Lk.Box, rt: List<&2, Cd.Body>, start: List<&2, Cd.Body>}

def Runtime.own(b: Lk.Box, o: Bd.Own) -> Runtime:
  Runtime{b, Bui.Obj.of(Bd.Own.funs(o)), Nil{}}

def Runtime.with(r: Runtime, fs: List<&2, Nt.Fun>) -> Runtime:
  match r:
    case Runtime{b, rt, _}:
      Runtime{b, rt, Bui.Obj.of(fs)}

def Runtime.box(r: Runtime) -> Lk.Box:
  match r:
    case Runtime{b, _, _}:
      b

def Runtime.rt(r: Runtime) -> List<&2, Cd.Body>:
  match r:
    case Runtime{_, rt, _}:
      rt

def Runtime.start(r: Runtime) -> List<&2, Cd.Body>:
  match r:
    case Runtime{_, _, st}:
      st

def Bodies.homes.onto(bs: List<&2, Cd.Body>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match bs:
    case Nil{}:
      r
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Bui.Words.homes(ws, Bodies.homes.onto(rest, r))

def Runtime.homes(r: Runtime) -> List<&2, Nt.Home>:
  match r:
    case Runtime{_, rt, st}:
      Bodies.homes.onto(rt, Bui.Bodies.homes(st))

def Word.names(w: Cd.Word32, h: Nt.Home) -> Bool:
  match w:
    case Cd.Word32.fn{Nt.Fn.def{s, k, _}}:
      Be.Home.is_eq(Nt.Home.def{s, k}, h)
    case _:
      False{}

def Words.names.go(ws: List<&2, Cd.Word32>, hit: Bool, +h: Nt.Home) -> Bool:
  match ws:
    case Nil{}:
      hit
    case Con{w, rest}:
      match hit:
        case True{}:
          True{}
        case False{}:
          Words.names.go(rest, Word.names(w, h), h)

def Words.names(ws: List<&2, Cd.Word32>, +h: Nt.Home) -> Bool:
  Words.names.go(ws, False{}, h)

def Bodies.names.go(bs: List<&2, Cd.Body>, hit: Bool, +h: Nt.Home) -> Bool:
  match bs:
    case Nil{}:
      hit
    case Con{Cd.Body{_, _, _, ws}, rest}:
      match hit:
        case True{}:
          True{}
        case False{}:
          Bodies.names.go(rest, Words.names(ws, h), h)

# whether any body in bs references the home h
def Bodies.names(bs: List<&2, Cd.Body>, +h: Nt.Home) -> Bool:
  Bodies.names.go(bs, False{}, h)

# total byte size of the bodies bs (4 bytes per 32-bit word)
def Bodies.size(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, n, _}, rest}:
      Nat.add(Nat.mul(4n, U32.to_nat(n)), Bodies.size(rest))

# Incremental labels (add / remove)
# ---------------------------------

def Labels.words.less(ws: List<&2, Cd.Word32>, ls: Lb.Labels) -> Lb.Labels:
  match ws:
    case Nil{}:
      ls
    case Con{Cd.Word32.label{+k}, rest}:
      Labels.words.less(rest, Lb.Label.less(Lb.Label.cell(Nm.Name.hash(k)), k, ls))
    case Con{Cd.Word32.high{+k, _}, rest}:
      Labels.words.less(rest, Lb.Label.less(Lb.Label.cell(Nm.Name.hash(k)), k, ls))
    case Con{_, rest}:
      Labels.words.less(rest, ls)

def Labels.drop(bs: List<&2, Cd.Body>, ls: Lb.Labels) -> Lb.Labels:
  match bs:
    case Nil{}:
      ls
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Labels.drop(rest, Labels.words.less(ws, ls))

# Patches
# -------
#
# Host piece wire format (matching Session/Server):
#   kind byte (M=77 machine shader, H=72 5-word code header, F=70 function slot, N=78 slot count)
#   index (u32 LE), byte length (u32 LE), payload bytes.
# Joining M[0] ++ H[0] ++ F[0] ++ ... ++ F[N-1] produces the exact SPIR-V program bytes.

type Patch is Data:
  Patch{kind: U32, index: U32, words: List<&2, U32>}

def Patch.room(p: Patch) -> Nat:
  match p:
    case Patch{_, _, ws}:
      Nat.add(9n, Nat.mul(4n, List.length(&2, U32, ws)))

def Patch.put(p: Patch, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Patch{kind, index, +ws}:
      +n = U32.mul(4, U32.from_nat(List.length(&2, U32, ws)))
      Wi.Put(kind, Wi.Put.u32(index, Wi.Put.u32(n, Bui.Words.bytes(ws, r))))

# Slot body store (MonTree caching max locals >= 8 in O(1))
# ---------------------------------------------------------

def Places.slot(p: Pl.Places, k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  match p:
    case Pl.Places{ks, _}:
      Nm.Trie.get(Nat, k, ks)

def Places.count(p: Pl.Places) -> Nat:
  match p:
    case Pl.Places{_, s}:
      Pl.Sums.count(s)

def Places.total(p: Pl.Places) -> U32:
  match p:
    case Pl.Places{_, s}:
      Pl.Sums.total(s)

def Body.size(b: Maybe<&2, Cd.Body>) -> U32:
  match b:
    case Some{Cd.Body{_, _, n, _}}:
      n
    case None{}:
      0

def Body.top8(b: Maybe<&2, Cd.Body>) -> Nat:
  match b:
    case Some{Cd.Body{_, k, _, _}}:
      Nat.max(k, 8n)
    case None{}:
      8n

def Bodies.Tree() -> Data:
  Bt.MonTree<Nat, Maybe<&2, Cd.Body>>

def May.flat(m: Maybe<&2, Maybe<&2, Cd.Body>>) -> Maybe<&2, Cd.Body>:
  match m:
    case Some{x}:
      x
    case None{}:
      None{}

def Bodies.get.u32(t: Bodies.Tree(), k: U32) -> Maybe<&2, Cd.Body>:
  match k:
    case U32{w}:
      May.flat(Bt.MonTree.get(Nat, Maybe<&2, Cd.Body>, 32n, w, t))

def Bodies.get(t: Bodies.Tree(), j: Nat) -> Maybe<&2, Cd.Body>:
  Bodies.get.u32(t, U32.from_nat(j))

def Top.max(a: Nat, b: Nat) -> Nat:
  Nat.max(a, b)

def Bodies.set.u32(t: Bodies.Tree(), k: U32, b: Maybe<&2, Cd.Body>) -> Bodies.Tree():
  match k:
    case U32{w}:
      Bt.MonTree.set(~Nat, ~Maybe<&2, Cd.Body>, ~8n, ~Body.top8, ~Top.max, 32n, w, b, t)

def Bodies.set(t: Bodies.Tree(), j: Nat, b: Maybe<&2, Cd.Body>) -> Bodies.Tree():
  Bodies.set.u32(t, U32.from_nat(j), b)

def Bodies.top(t: Bodies.Tree()) -> Nat:
  Bt.MonTree.measure(~Nat, ~Maybe<&2, Cd.Body>, ~8n, ~Body.top8, t)

# Linked state
# ------------

type Linked is Data:
  Linked{
    ps: Pl.Places,
    ls: Lb.Labels,
    bs: Bodies.Tree(),
    top: Nat,
    start: List<&2, Cd.Body>,
    has_rt: Bool,
    box: Lk.Box}

def Linked.empty(b: Lk.Box) -> Linked:
  Linked{Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, 8n, Nil{}, False{}, b}

# Incremental body updates
# ------------------------

type Delta is Data:
  Delta{
    ps: Pl.Places,
    ls: Lb.Labels,
    bs: Bodies.Tree(),
    shifted: Bool,
    dirty: List<&2, Nat>}

# The slot was resolved once by Places.slot. Only a change in length moves the following slots.
def Places.resize(same: Bool, ps: Pl.Places, j: Nat, n: U32) -> Pl.Places:
  match same:
    case True{}:
      ps
    case False{}:
      match ps:
        case Pl.Places{ks, sums}:
          Pl.Places.sized(Some{j}, ks, sums, n)

def Delta.write(+j: Nat, +b: Maybe<&2, Cd.Body>, d: Delta) -> Delta:
  match d:
    case Delta{ps, ls, +bs, shifted, dirty}:
      +n = Body.size(b)
      +same = U32.is_eq(Body.size(Bodies.get(bs, j)), n)
      Delta{Places.resize(same, ps, j, n), ls, Bodies.set(bs, j, b), Bool.or(shifted, Bool.not(same)), Con{j, dirty}}

def Delta.put.at(slot: Maybe<&2, Nat>, key: List<&2, Word(8n)>, b: Cd.Body, n: U32, d: Delta) -> Delta:
  match slot:
    case Some{j}:
      Delta.write(j, Some{b}, d)
    case None{}:
      match d:
        case Delta{+ps, ls, bs, shifted, dirty}:
          +j = Places.count(ps)
          Delta{Pl.Places.add(ps, key, n), ls, Bodies.set(bs, j, Some{b}), shifted, Con{j, dirty}}

def Delta.put.body(b: Cd.Body, d: Delta) -> Delta:
  match b d:
    case Cd.Body{+f, +k, +n, +ws} Delta{+ps, ls, bs, shifted, dirty}:
      +key = Lk.Fn.key(f)
      Delta.put.at(Places.slot(ps, key), key, Cd.Body{f, k, n, ws}, n,
        Delta{ps, Lk.Labels.words(ws, ls), bs, shifted, dirty})

def Delta.put.bodies(bs: List<&2, Cd.Body>, d: Delta) -> Delta:
  match bs:
    case Nil{}:
      d
    case Con{b, rest}:
      Delta.put.bodies(rest, Delta.put.body(b, d))

def Delta.drop.at(slot: Maybe<&2, Nat>, d: Delta) -> Delta:
  match slot:
    case Some{j}:
      Delta.write(j, None{}, d)
    case None{}:
      d

def Delta.drop.body(b: Cd.Body, d: Delta) -> Delta:
  match b d:
    case Cd.Body{f, _, _, ws} Delta{+ps, ls, bs, shifted, dirty}:
      Delta.drop.at(Places.slot(ps, Lk.Fn.key(f)), Delta{ps, Labels.words.less(ws, ls), bs, shifted, dirty})

def Delta.drop.bodies(bs: List<&2, Cd.Body>, d: Delta) -> Delta:
  match bs:
    case Nil{}:
      d
    case Con{b, rest}:
      Delta.drop.bodies(rest, Delta.drop.body(b, d))

# A replacement at the same function keys must compare sizes with the old slots.
# Clearing those slots to zero first would force a full relink on every edit.
def Bodies.same_keys(old: List<&2, Cd.Body>, new: List<&2, Cd.Body>, same: Bool) -> Bool:
  match old new:
    case Nil{} Nil{}:
      same
    case Con{Cd.Body{f, _, _, _}, os} Con{Cd.Body{g, _, _, _}, ns}:
      match same:
        case True{}:
          Bodies.same_keys(os, ns, Nt.Fn.is_eq(f, g))
        case False{}:
          False{}
    case _ _:
      False{}

def Delta.clear(same: Bool, old: List<&2, Cd.Body>, d: Delta) -> Delta:
  match same:
    case True{}:
      match d:
        case Delta{ps, ls, bs, shifted, dirty}:
          Delta{ps, Labels.drop(old, ls), bs, shifted, dirty}
    case False{}:
      Delta.drop.bodies(old, d)

def Delta.replace(+old: List<&2, Cd.Body>, +new: List<&2, Cd.Body>, d: Delta) -> Delta:
  Delta.put.bodies(new, Delta.clear(Bodies.same_keys(old, new, True{}), old, d))

def Delta.edit(e: Be.Edit<List<&2, Cd.Body>>, d: Delta) -> Delta:
  match e:
    case Be.Edit{_, None{}, None{}}:
      d
    case Be.Edit{_, Some{old}, None{}}:
      Delta.drop.bodies(old, d)
    case Be.Edit{_, None{}, Some{new}}:
      Delta.put.bodies(new, d)
    case Be.Edit{_, Some{old}, Some{new}}:
      Delta.replace(old, new, d)

def Delta.edits(es: List<&2, Be.Edit<List<&2, Cd.Body>>>, d: Delta) -> Delta:
  match es:
    case Nil{}:
      d
    case Con{e, rest}:
      Delta.edits(rest, Delta.edit(e, d))

# Patch emission
# --------------

def Header.words(top: U32) -> List<&2, U32>:
  [U32.or(Ma.Op.number(Ma.Op.go{}), 1280), 0, 0, 6, U32.mul(2, top)]

def Machine.patch(b: Lk.Box) -> Patch:
  +ms = Lk.Box.words(b)
  Patch{77, 0, Con{1, Con{U32.from_nat(List.length(&2, U32, ms)), ms}}}

def Slot.words(m: Maybe<&2, Cd.Body>, ps: Pl.Places, ls: Lb.Labels) -> List<&2, U32>:
  match m:
    case Some{Cd.Body{_, _, _, ws}}:
      Lk.Words.link(ws, ps, ls, Nil{})
    case None{}:
      Nil{}

def Slots.all.go(n: Nat, +i: Nat, +bs: Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, r: List<&2, Patch>) -> List<&2, Patch>:
  match n:
    case 0n:
      r
    case 1n+m:
      Con{Patch{70, U32.from_nat(i), Slot.words(Bodies.get(bs, i), ps, ls)},
        Slots.all.go(m, 1n+i, bs, ps, ls, r)}

def Slots.dirty(js: List<&2, Nat>, +bs: Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, r: List<&2, Patch>) -> List<&2, Patch>:
  match js:
    case Nil{}:
      r
    case Con{+j, rest}:
      Con{Patch{70, U32.from_nat(j), Slot.words(Bodies.get(bs, j), ps, ls)},
        Slots.dirty(rest, bs, ps, ls, r)}

def Body.lack(m: Maybe<&2, Cd.Body>, ps: Pl.Places) -> Bool:
  match m:
    case Some{Cd.Body{_, _, _, ws}}:
      Lk.Words.lack(ws, ps)
    case None{}:
      False{}

def Slots.lack.go(js: List<&2, Nat>, hit: Bool, +bs: Bodies.Tree(), +ps: Pl.Places) -> Bool:
  match js:
    case Nil{}:
      hit
    case Con{j, rest}:
      match hit:
        case True{}:
          True{}
        case False{}:
          Slots.lack.go(rest, Body.lack(Bodies.get(bs, j), ps), bs, ps)

def Slots.lack.dirty(js: List<&2, Nat>, +bs: Bodies.Tree(), +ps: Pl.Places) -> Bool:
  Slots.lack.go(js, False{}, bs, ps)

def Tree.lack.go(t: Bodies.Tree(), hit: Bool, +ps: Pl.Places) -> Bool:
  match t:
    case Bt.MonTree.none{}:
      hit
    case Bt.MonTree.leaf{b}:
      match hit:
        case True{}:
          True{}
        case False{}:
          Body.lack(b, ps)
    case Bt.MonTree.node{_, lo, hi}:
      match hit:
        case True{}:
          True{}
        case False{}:
          Tree.lack.go(hi, Tree.lack.go(lo, False{}, ps), ps)

def Tree.lack(t: Bodies.Tree(), +ps: Pl.Places) -> Bool:
  Tree.lack.go(t, False{}, ps)

def Patches.of(+full: Bool, send_m: Bool, top_changed: Bool, count_changed: Bool, b: Lk.Box, +top: U32, +count: Nat,
  +dirty: List<&2, Nat>, +bs: Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels) -> List<&2, Patch>:
  +tail = Ct.If(~List<&2, Patch>, Bool.or(full, count_changed), u => [Patch{78, U32.from_nat(count), Nil{}}], u => Nil{})
  +body = Ct.If(~List<&2, Patch>, full,
    u => Slots.all.go(count, 0n, bs, ps, ls, tail),
    u => Slots.dirty(dirty, bs, ps, ls, tail))
  +hdr = Ct.If(~List<&2, Patch>, Bool.or(full, top_changed), u => Con{Patch{72, 0, Header.words(top)}, body}, u => body)
  Ct.If(~List<&2, Patch>, send_m, u => Con{Machine.patch(b), hdr}, u => hdr)

def Boot.body(b: Lk.Box, n: U32) -> Cd.Body:
  Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(b), Lk.Frames.pages(n)), Lk.Fn.boot(), 0n)

def Turn.body() -> Cd.Body:
  Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)

def Step.emit(d: Delta, +top: Nat, +old_count: Nat, +old_others: List<&2, List<&2, Word(8n)>>, +was_empty: Bool, +top_changed: Bool,
  +b: Lk.Box, start: List<&2, Cd.Body>, +most: U32) -> Be.LinkOut<Linked, Patch>:
  match d:
    case Delta{+ps, +ls, +bs, +shifted, +dirty}:
      +count = Places.count(ps)
      +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
      +full = Ct.Or.then(Bool.or(was_empty, shifted), u => Bool.not(Sm.Names.same(old_others, Lb.Labels.others(ls))))
      +room = Nt.Nat.fits(count) && Nat.is_le(top, U32.to_nat(cap)) &&
        Nat.is_le(Nat.add(5n, U32.to_nat(Places.total(ps))), U32.to_nat(Lk.Box.limit(b)))
      +fits = Ct.And.then(room, u => Ct.And.then(Lk.Labels.fit(ls),
        v => Bool.not(Ct.If(~Bool, full, w => Tree.lack(bs, ps), w => Slots.lack.dirty(dirty, bs, ps)))))
      +patches = Ct.If(~List<&2, Patch>, fits,
        u => Patches.of(full, was_empty, top_changed, Bool.not(Nat.is_eq(count, old_count)), b, U32.from_nat(top), count, dirty, bs, ps, ls),
        u => Nil{})
      Be.LinkOut{patches, Linked{ps, ls, bs, top, start, True{}, b}, Nil{}, fits}

def Step.finish(d: Delta, +old_top: Nat, +old_count: Nat, +old_others: List<&2, List<&2, Word(8n)>>, +was_empty: Bool,
  +b: Lk.Box, start: List<&2, Cd.Body>, +most: U32) -> Be.LinkOut<Linked, Patch>:
  match d:
    case Delta{+ps0, +ls0, +bs0, +shifted0, +dirty0}:
      +top1 = Bodies.top(bs0)
      +top_changed = Bool.or(was_empty, Bool.not(Nat.is_eq(top1, old_top)))
      Step.emit(Ct.If(~Delta, top_changed,
        u => Delta.put.body(Boot.body(b, U32.from_nat(top1)), Delta{ps0, ls0, bs0, shifted0, dirty0}),
        u => Delta{ps0, ls0, bs0, shifted0, dirty0}),
        top1, old_count, old_others, was_empty, top_changed, b, start, most)

def Delta.init(ps: Pl.Places, ls: Lb.Labels, bs: Bodies.Tree()) -> Delta:
  Delta{ps, ls, bs, False{}, Nil{}}

# Incremental step from old linked state with started runtime r and per-home edits es
def Linked.step(old: Linked, +r: Runtime, es: List<&2, Be.Edit<List<&2, Cd.Body>>>, most: U32) -> Be.LinkOut<Linked, Patch>:
  match old:
    case Linked{+ps0, +ls0, bs0, +top0, old_start, +has_rt, +b}:
      +was_empty = Bool.not(has_rt)
      +old_count = Places.count(ps0)
      +old_others = Lb.Labels.others(ls0)
      +d0 = Delta.init(ps0, ls0, bs0)
      +d1 = Ct.If(~Delta, was_empty,
        u => Delta.put.bodies(Runtime.rt(r), Delta.put.body(Turn.body(), Delta.put.body(Boot.body(b, U32.from_nat(top0)), d0))),
        u => d0)
      +d2 = Delta.edits(es, Delta.replace(old_start, Runtime.start(r), d1))
      Step.finish(d2, top0, old_count, old_others, was_empty, b, Runtime.start(r), most)

# Full-program patches from raw linked code words (used by plain/status fallback ladder)
def Code.patches(+b: Lk.Box, ws: List<&2, U32>) -> List<&2, Patch>:
  match ws:
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, rest}}}}}:
      [Machine.patch(b), Patch{72, 0, [w0, w1, w2, w3, w4]}, Patch{70, 0, rest}, Patch{78, 1, Nil{}}]
    case _:
      [Machine.patch(b), Patch{72, 0, Nil{}}, Patch{78, 0, Nil{}}]

def Plain.of(m: Maybe<&2, List<&2, U32>>, +b: Lk.Box, rt: List<&2, Cd.Body>) -> List<&2, Patch>:
  match m:
    case Some{ws}:
      Code.patches(b, ws)
    case None{}:
      Code.patches(b, Maybe.default(&2, List<&2, U32>, Lk.Program.code.box(b, List.append(&2, Cd.Body, rt, Bui.Obj.of(Tb.Status.funs(Nt.Status.memory()))), Bui.Locals.few()), Nil{}))

# Fallback ladder: plain code with Locals.most, or status memory error if even plain does not fit
def Plain.patches(+r: Runtime, ds: Nm.Trie<Bk.Def>, kn: Bd.Known) -> List<&2, Patch>:
  +b = Runtime.box(r)
  +pkn = Bd.Known.plain(kn)
  Plain.of(Lk.Program.code.box(b, Bui.Start.bodies(List.append(&2, Cd.Body, Runtime.rt(r), Bui.Obj.of(Bd.Start.funs(pkn))), Bd.Book{ds, pkn}), Bui.Locals.most.of(b)), b, Runtime.rt(r))
