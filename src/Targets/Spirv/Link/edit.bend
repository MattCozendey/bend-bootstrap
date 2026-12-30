# Incremental SPIR-V linker
# =========================
#
# Per-def incremental linking and patching on top of Targets/shared/{place,label,homes,walk,build,backend}.
# Maintains stable function slots in Pl.Places (O(log N) size & prefix-sum updates) and reference-counted
# order-independent labels in Lb.Labels. Same-size edits with unchanged colliding labels and unchanged max
# locals relink and emit patches for ONLY the edited slots (O(|edited| log N)); size/label/top changes
# relink active slots without recompiling untouched defs and without resending the machine shader.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/ctrl.bend as Ct
import ../../../Shared/wire.bend as Wi
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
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

def Runtime.homes(r: Runtime) -> List<&2, Nt.Home>:
  match r:
    case Runtime{_, rt, st}:
      List.append(&2, Nt.Home, Bui.Bodies.homes(rt), Bui.Bodies.homes(st))

def Words.names(ws: List<&2, Cd.Word32>, +h: Nt.Home) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Cd.Word32.fn{Nt.Fn.def{s, k, _}}, rest}:
      Be.Home.is_eq(Nt.Home.def{s, k}, h) || Words.names(rest, h)
    case Con{_, rest}:
      Words.names(rest, h)

# whether any body in bs references the home h
def Bodies.names(bs: List<&2, Cd.Body>, +h: Nt.Home) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Words.names(ws, h) || Bodies.names(rest, h)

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

# Linked state
# ------------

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

def Body.top(b: Maybe<&2, Cd.Body>) -> Nat:
  match b:
    case Some{Cd.Body{_, k, _, _}}:
      k
    case None{}:
      0n

def Tree.top(t: Tr.Tree<Maybe<&2, Cd.Body>>, m: Nat) -> Nat:
  match t:
    case Tr.Tree.none{}:
      m
    case Tr.Tree.node{b, lo, hi}:
      Tree.top(hi, Tree.top(lo, Nat.max(Body.top(b), m)))

type Linked is Data:
  Linked{
    ps: Pl.Places,
    ls: Lb.Labels,
    bs: Tr.Tree<Maybe<&2, Cd.Body>>,
    top: Nat,
    start: List<&2, Cd.Body>,
    has_rt: Bool,
    box: Lk.Box}

def Linked.empty(b: Lk.Box) -> Linked:
  Linked{Pl.Places.none(), Lb.Labels.none(), Tr.Tree.none{}, 8n, Nil{}, False{}, b}

# Incremental body updates
# ------------------------

type Delta is Data:
  Delta{
    ps: Pl.Places,
    ls: Lb.Labels,
    bs: Tr.Tree<Maybe<&2, Cd.Body>>,
    top: Nat,
    drop_top: Bool,
    shifted: Bool,
    dirty: List<&2, Nat>,
    lack: Bool}

def Delta.put.at(slot: Maybe<&2, Nat>, +key: List<&2, Word(8n)>, +b: Cd.Body, +n: U32, +k: Nat, d: Delta) -> Delta:
  match slot d:
    case Some{+j} Delta{ps, ls, +bs, +top, drop_top, shifted, dirty, lack}:
      +old = Tn.Tree.nat.get(~Cd.Body, bs, j)
      +sh = Bool.or(shifted, Bool.not(U32.is_eq(Body.size(old), n)))
      +dt = Bool.or(drop_top, Bool.and(Nat.is_eq(Body.top(old), top), Nat.is_lt(k, top)))
      Delta{Pl.Places.set(ps, key, n), ls, Tn.Tree.nat.add(~Cd.Body, bs, j, b), Nat.max(k, top), dt, sh, Con{j, dirty}, lack}
    case None{} Delta{+ps, ls, bs, top, drop_top, shifted, dirty, lack}:
      +j = Places.count(ps)
      Delta{Pl.Places.add(ps, key, n), ls, Tn.Tree.nat.add(~Cd.Body, bs, j, b), Nat.max(k, top), drop_top, shifted, Con{j, dirty}, lack}

def Delta.put.body(b: Cd.Body, d: Delta) -> Delta:
  match b d:
    case Cd.Body{+f, +k, +n, +ws} Delta{+ps, ls, bs, top, drop_top, shifted, dirty, lack}:
      +key = Lk.Fn.key(f)
      Delta.put.at(Places.slot(ps, key), key, Cd.Body{f, k, n, ws}, n, k,
        Delta{ps, Lk.Labels.words(ws, ls), bs, top, drop_top, shifted, dirty, lack})

def Delta.put.bodies(bs: List<&2, Cd.Body>, d: Delta) -> Delta:
  match bs:
    case Nil{}:
      d
    case Con{b, rest}:
      Delta.put.bodies(rest, Delta.put.body(b, d))

def Delta.drop.at(slot: Maybe<&2, Nat>, +key: List<&2, Word(8n)>, d: Delta) -> Delta:
  match slot d:
    case Some{+j} Delta{ps, ls, +bs, +top, drop_top, shifted, dirty, lack}:
      +old = Tn.Tree.nat.get(~Cd.Body, bs, j)
      +sh = Bool.or(shifted, Bool.not(U32.is_eq(Body.size(old), 0)))
      +dt = Bool.or(drop_top, Nat.is_eq(Body.top(old), top))
      Delta{Pl.Places.set(ps, key, 0), ls, Tn.Tree.nat.set(~Maybe<&2, Cd.Body>, ~None{}, bs, j, None{}), top, dt, sh, Con{j, dirty}, lack}
    case None{} d0:
      d0

def Delta.drop.body(b: Cd.Body, d: Delta) -> Delta:
  match b d:
    case Cd.Body{+f, _, _, +ws} Delta{+ps, ls, bs, top, drop_top, shifted, dirty, lack}:
      +key = Lk.Fn.key(f)
      Delta.drop.at(Places.slot(ps, key), key,
        Delta{ps, Labels.words.less(ws, ls), bs, top, drop_top, shifted, dirty, lack})

def Delta.drop.bodies(bs: List<&2, Cd.Body>, d: Delta) -> Delta:
  match bs:
    case Nil{}:
      d
    case Con{b, rest}:
      Delta.drop.bodies(rest, Delta.drop.body(b, d))

def Delta.edit(e: Be.Edit<List<&2, Cd.Body>>, d: Delta) -> Delta:
  match e:
    case Be.Edit{_, None{}, None{}}:
      d
    case Be.Edit{_, Some{old}, None{}}:
      Delta.drop.bodies(old, d)
    case Be.Edit{_, None{}, Some{new}}:
      Delta.put.bodies(new, d)
    case Be.Edit{_, Some{old}, Some{new}}:
      Delta.put.bodies(new, Delta.drop.bodies(old, d))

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

def Slots.all.go(n: Nat, +i: Nat, +bs: Tr.Tree<Maybe<&2, Cd.Body>>, +ps: Pl.Places, +ls: Lb.Labels, r: List<&2, Patch>) -> List<&2, Patch>:
  match n:
    case 0n:
      r
    case 1n+m:
      Con{Patch{70, U32.from_nat(i), Slot.words(Tn.Tree.nat.get(~Cd.Body, bs, i), ps, ls)},
        Slots.all.go(m, 1n+i, bs, ps, ls, r)}

def Slots.dirty(js: List<&2, Nat>, +bs: Tr.Tree<Maybe<&2, Cd.Body>>, +ps: Pl.Places, +ls: Lb.Labels, r: List<&2, Patch>) -> List<&2, Patch>:
  match js:
    case Nil{}:
      r
    case Con{+j, rest}:
      Con{Patch{70, U32.from_nat(j), Slot.words(Tn.Tree.nat.get(~Cd.Body, bs, j), ps, ls)},
        Slots.dirty(rest, bs, ps, ls, r)}

def Body.lack(m: Maybe<&2, Cd.Body>, ps: Pl.Places) -> Bool:
  match m:
    case Some{Cd.Body{_, _, _, ws}}:
      Lk.Words.lack(ws, ps)
    case None{}:
      False{}

def Slots.lack.dirty(js: List<&2, Nat>, +bs: Tr.Tree<Maybe<&2, Cd.Body>>, +ps: Pl.Places) -> Bool:
  match js:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Body.lack(Tn.Tree.nat.get(~Cd.Body, bs, j), ps) || Slots.lack.dirty(rest, bs, ps)

def Tree.lack(t: Tr.Tree<Maybe<&2, Cd.Body>>, +ps: Pl.Places) -> Bool:
  match t:
    case Tr.Tree.none{}:
      False{}
    case Tr.Tree.node{b, lo, hi}:
      Body.lack(b, ps) || Tree.lack(lo, ps) || Tree.lack(hi, ps)

def Top.resolve(drop_top: Bool, top: Nat, bs: Tr.Tree<Maybe<&2, Cd.Body>>) -> Nat:
  match drop_top:
    case True{}:
      Tree.top(bs, 8n)
    case False{}:
      top

def Patches.of(+full: Bool, send_m: Bool, top_changed: Bool, count_changed: Bool, b: Lk.Box, +top: U32, +count: Nat,
  +dirty: List<&2, Nat>, +bs: Tr.Tree<Maybe<&2, Cd.Body>>, +ps: Pl.Places, +ls: Lb.Labels) -> List<&2, Patch>:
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

def Step.emit(d: Delta, +old_count: Nat, +old_others: List<&2, List<&2, Word(8n)>>, +was_empty: Bool, +top_changed: Bool,
  +b: Lk.Box, start: List<&2, Cd.Body>, +most: U32) -> Be.LinkOut<Linked, Patch>:
  match d:
    case Delta{+ps, +ls, +bs, +top, _, +shifted, +dirty, _}:
      +count = Places.count(ps)
      +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
      +same_labs = Sm.Names.same(old_others, Lb.Labels.others(ls))
      +full = Bool.or(was_empty, Bool.or(shifted, Bool.not(same_labs)))
      +lack = Ct.If(~Bool, full, u => Tree.lack(bs, ps), u => Slots.lack.dirty(dirty, bs, ps))
      +fits = Bool.not(lack) && Nat.is_le(top, U32.to_nat(cap)) && Lk.Labels.fit(ls) && Nat.is_le(Nat.add(5n, U32.to_nat(Places.total(ps))), U32.to_nat(Lk.Box.limit(b)))
      +patches = Ct.If(~List<&2, Patch>, fits,
        u => Patches.of(full, was_empty, top_changed, Bool.not(Nat.is_eq(count, old_count)), b, U32.from_nat(top), count, dirty, bs, ps, ls),
        u => Nil{})
      Be.LinkOut{patches, Linked{ps, ls, bs, top, start, True{}, b}, Nil{}, fits}

def Step.finish(d: Delta, +old_top: Nat, +old_count: Nat, +old_others: List<&2, List<&2, Word(8n)>>, +was_empty: Bool,
  +b: Lk.Box, start: List<&2, Cd.Body>, +most: U32) -> Be.LinkOut<Linked, Patch>:
  match d:
    case Delta{+ps0, +ls0, +bs0, +top0, drop_top, +shifted0, +dirty0, _}:
      +top1 = Top.resolve(drop_top, top0, bs0)
      +top_changed = Bool.or(was_empty, Bool.not(Nat.is_eq(top1, old_top)))
      Step.emit(Ct.If(~Delta, top_changed,
        u => Delta.put.body(Boot.body(b, U32.from_nat(top1)), Delta{ps0, ls0, bs0, top1, False{}, shifted0, dirty0, False{}}),
        u => Delta{ps0, ls0, bs0, top1, False{}, shifted0, dirty0, False{}}),
        old_count, old_others, was_empty, top_changed, b, start, most)

def Delta.init(ps: Pl.Places, ls: Lb.Labels, bs: Tr.Tree<Maybe<&2, Cd.Body>>, top: Nat) -> Delta:
  Delta{ps, ls, bs, top, False{}, False{}, Nil{}, False{}}

# Incremental step from old linked state with started runtime r and per-home edits es
def Linked.step(old: Linked, +r: Runtime, es: List<&2, Be.Edit<List<&2, Cd.Body>>>, most: U32) -> Be.LinkOut<Linked, Patch>:
  match old:
    case Linked{+ps0, +ls0, bs0, +top0, old_start, +has_rt, +b}:
      +was_empty = Bool.not(has_rt)
      +old_count = Places.count(ps0)
      +old_others = Lb.Labels.others(ls0)
      +d0 = Delta.init(ps0, ls0, bs0, top0)
      +d1 = Ct.If(~Delta, was_empty,
        u => Delta.put.bodies(Runtime.rt(r), Delta.put.body(Turn.body(), Delta.put.body(Boot.body(b, U32.from_nat(top0)), d0))),
        u => Delta.drop.bodies(old_start, d0))
      +d2 = Delta.edits(es, Delta.put.bodies(Runtime.start(r), d1))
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
