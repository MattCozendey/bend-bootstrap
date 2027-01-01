# Incremental SPIR-V linker
# =========================
#
# Relocation assigns physical ranges before this link. Pl.Places keeps
# the address of each range. A move writes the changed ranges and the
# one-word pieces of their callers. Only packing and renumbering labels
# require a full link. Only a first link sends the machine.

import Base
import ../tuning.bend as Tune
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
import ./relocate.bend as Rl
import ../Build/impl.bend as Bui

# Objects & runtime
# -----------------

# Only the start changes on an edit. Keep the ordered home references of the
# fixed runtime so the next walk does not rescan every instruction word.
type Runtime is Data:
  Runtime{box: Lk.Box, rt: List<&2, Cd.Body>, start: List<&2, Cd.Body>, homes: List<&2, Nt.Home>,
    valid: {homes == Bui.Bodies.homes(rt) : List<&2, Nt.Home>}}

def Runtime.own(b: Lk.Box, o: Bd.Own) -> Runtime:
  +rt = Bui.Obj.of(Bd.Own.funs(~Tune.layout(), o))
  Runtime{b, rt, Nil{}, Bui.Bodies.homes(rt), {==}}

def Runtime.with(r: Runtime, fs: List<&2, Nt.Fun>) -> Runtime:
  match r:
    case Runtime{b, rt, _, hs, valid}:
      Runtime{b, rt, Bui.Obj.of(fs), hs, valid}

def Runtime.box(r: Runtime) -> Lk.Box:
  match r:
    case Runtime{b, _, _, _, _}:
      b

def Runtime.rt(r: Runtime) -> List<&2, Cd.Body>:
  match r:
    case Runtime{_, rt, _, _, _}:
      rt

def Runtime.start(r: Runtime) -> List<&2, Cd.Body>:
  match r:
    case Runtime{_, _, st, _, _}:
      st

def Runtime.homes(r: Runtime) -> List<&2, Nt.Home>:
  match r:
    case Runtime{_, _, st, homes, _}:
      List.append(&2, Nt.Home, homes, Bui.Bodies.homes(st))

def Word.names(w: Cd.Word32, h: Nt.Home) -> Bool:
  match w:
    case Cd.Word32.fn{Nt.Fn.def{s, k, _}}:
      Nt.Home.is_eq(Nt.Home.def{s, k}, h)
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

def Labels.drop(b: Maybe<&2, Cd.Body>, ls: Lb.Labels) -> Lb.Labels:
  match b:
    case None{}:
      ls
    case Some{Cd.Body{_, _, _, ws}}:
      Labels.words.less(ws, ls)

# Patches
# -------
#
# Host piece wire format (matching Session/Server):
#   kind byte (M=77 machine shader, H=72 5-word code header, F=70 function piece, N=78 piece count)
#   index (u32 LE), byte length (u32 LE), payload bytes.
# Joining M[0] ++ H[0] ++ F[0] ++ ... ++ F[N-1] produces the exact SPIR-V program bytes.

type Patch is Data:
  Patch{kind: U32, index: U32, words: List<&2, U32>}

# Both the reply cut and the wire header need the number of words.
type Packet is Data:
  Packet{kind: U32, index: U32, count: Nat, words: List<&2, U32>}

def Packet.of(p: Patch) -> Packet:
  match p:
    case Patch{k, i, +ws}:
      Packet{k, i, List.length(&2, U32, ws), ws}

def Packets.of(ps: List<&2, Patch>) -> List<&2, Packet>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Con{Packet.of(p), Packets.of(rest)}

def Packet.room(p: Packet) -> Nat:
  match p:
    case Packet{_, _, count, _}:
      Nat.add(9n, Nat.mul(4n, count))

def Packet.put(p: Packet, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Packet{kind, index, count, ws}:
      +n = U32.mul(4, U32.from_nat(count))
      Wi.Put(kind, Wi.Put.u32(index, Wi.Put.u32(n, Bui.Words.bytes(ws, r))))

def Patch.put(p: Patch, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Packet.put(Packet.of(p), r)

# Slot body store
# ---------------

def Places.slot(p: Pl.Places, k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  Pl.Places.slot(p, k)

def Places.count(p: Pl.Places) -> Nat:
  match p:
    case Pl.Places{_, s}:
      Pl.Sums.count(s)

def Body.top8(b: Maybe<&2, Cd.Body>) -> Nat:
  match b:
    case Some{Cd.Body{_, k, _, _}}:
      Nat.max(k, 8n)
    case None{}:
      8n

# Prefix offsets are U32. Count the actual words once when inserting a slot so that
# neither individual lengths nor the sum can wrap before the code limit check.
type Slot is Data:
  Slot{body: Maybe<&2, Cd.Body>, count: Nat}

def Body.count(b: Maybe<&2, Cd.Body>) -> Nat:
  match b:
    case Some{Cd.Body{_, _, _, ws}}:
      List.length(&2, Cd.Word32, ws)
    case None{}:
      0n

def Slot.of(+b: Maybe<&2, Cd.Body>) -> Slot:
  Slot{b, Body.count(b)}

def Slot.body(s: Slot) -> Maybe<&2, Cd.Body>:
  match s:
    case Slot{b, _}:
      b

def Slot.count(s: Slot) -> Nat:
  match s:
    case Slot{_, n}:
      n

type Measure is Data:
  Measure{top: Nat, count: Nat}

def Measure.top(m: Measure) -> Nat:
  match m:
    case Measure{k, _}:
      k

def Measure.count(m: Measure) -> Nat:
  match m:
    case Measure{_, n}:
      n

def Slot.measure(+s: Slot) -> Measure:
  Measure{Body.top8(Slot.body(s)), Slot.count(s)}

def Measure.join(+a: Measure, +b: Measure) -> Measure:
  Measure{Nat.max(Measure.top(a), Measure.top(b)), Nat.add(Measure.count(a), Measure.count(b))}

def Bodies.Tree() -> Data:
  Bt.MonTree<Measure, Slot>

def May.flat(m: Maybe<&2, Slot>) -> Maybe<&2, Cd.Body>:
  match m:
    case Some{s}:
      Slot.body(s)
    case None{}:
      None{}

def Bodies.get.u32(t: Bodies.Tree(), k: U32) -> Maybe<&2, Cd.Body>:
  match k:
    case U32{w}:
      May.flat(Bt.MonTree.get(Measure, Slot, 32n, w, t))

def Bodies.get(t: Bodies.Tree(), j: Nat) -> Maybe<&2, Cd.Body>:
  Bodies.get.u32(t, U32.from_nat(j))

def Bodies.set.u32(t: Bodies.Tree(), k: U32, b: Maybe<&2, Cd.Body>) -> Bodies.Tree():
  match k:
    case U32{w}:
      Bt.MonTree.set(~Measure, ~Slot, ~Measure{8n, 0n}, ~(s => Slot.measure(s)), ~(a => b => Measure.join(a, b)), 32n, w, Slot.of(b), t)

def Bodies.set(t: Bodies.Tree(), j: Nat, b: Maybe<&2, Cd.Body>) -> Bodies.Tree():
  Bodies.set.u32(t, U32.from_nat(j), b)

def Bodies.measure(t: Bodies.Tree()) -> Measure:
  Bt.MonTree.measure(~Measure, ~Slot, ~Measure{8n, 0n}, ~(s => Slot.measure(s)), t)

def Bodies.top(t: Bodies.Tree()) -> Nat:
  Measure.top(Bodies.measure(t))

# Linked state
# ------------

type Linked is Data:
  Linked{
    ps: Pl.Places,
    ls: Lb.Labels,
    bs: Bodies.Tree(),
    top: Nat,
    plan: Rl.Plan,
    has_rt: Bool,
    box: Lk.Box}

def Linked.empty(b: Lk.Box) -> Linked:
  Linked{Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, 8n, Rl.Plan.empty(), False{}, b}

# Incremental body updates
# ------------------------

type Delta is Data:
  Delta{
    ps: Pl.Places,
    ls: Lb.Labels,
    bs: Bodies.Tree(),
    shifted: Bool,
    dirty: List<&2, Nat>}

def Delta.write(+j: Nat, b: Cd.Body, d: Delta) -> Delta:
  match d:
    case Delta{ps, ls, +bs, packed, dirty}:
      Delta{ps, Labels.drop(Bodies.get(bs, j), ls), Bodies.set(bs, j, Some{b}), packed, Con{j, dirty}}

def Delta.put.at(slot: Maybe<&2, Nat>, key: List<&2, Word(8n)>, b: Cd.Body, n: U32, d: Delta) -> Delta:
  match slot:
    case Some{j}:
      Delta.write(j, b, d)
    case None{}:
      match d:
        case Delta{+ps, ls, bs, packed, dirty}:
          +j = Places.count(ps)
          Delta{Pl.Places.add(ps, key, n), ls, Bodies.set(bs, j, Some{b}), packed, Con{j, dirty}}

def Delta.put.body(x: Rl.Fragment, names: Nm.Trie<Nat>, d: Delta) -> Delta:
  match x d:
    case Rl.Fragment{i, n, k, +ws} Delta{+ps, ls, bs, packed, dirty}:
      +f = Rl.Fragment.fn(i)
      +key = Lk.Fn.key(f)
      +b = Cd.Body.of(f, k, Rl.Fragment.words(ws, names))
      Delta.put.at(Places.slot(ps, key), key, b, U32.from_nat(n),
        Delta{ps, Lk.Labels.words(ws, ls), bs, packed, dirty})

def Delta.put.bodies(xs: List<&2, Rl.Fragment>, +names: Nm.Trie<Nat>, d: Delta) -> Delta:
  match xs:
    case Nil{}:
      d
    case Con{x, rest}:
      Delta.put.bodies(rest, names, Delta.put.body(x, names, d))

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

# A reference after relocation must address an existing physical piece.
def Slot.lack(j: Maybe<&2, Nat>, bs: Bodies.Tree()) -> Bool:
  match j:
    case None{}:
      True{}
    case Some{i}:
      Maybe.is_none(&2, Cd.Body, Bodies.get(bs, i))

def Words.lack(ws: List<&2, Cd.Word32>, hit: Bool, +bs: Bodies.Tree(), +ps: Pl.Places) -> Bool:
  match ws hit:
    case Nil{} found:
      found
    case Con{_, _} True{}:
      True{}
    case Con{Cd.Word32.fn{f}, rest} False{}:
      Words.lack(rest, Slot.lack(Places.slot(ps, Lk.Fn.key(f)), bs), bs, ps)
    case Con{_, rest} False{}:
      Words.lack(rest, False{}, bs, ps)

def Body.lack(m: Maybe<&2, Cd.Body>, bs: Bodies.Tree(), ps: Pl.Places) -> Bool:
  match m:
    case Some{Cd.Body{_, _, _, ws}}:
      Words.lack(ws, False{}, bs, ps)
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
          Slots.lack.go(rest, Body.lack(Bodies.get(bs, j), bs, ps), bs, ps)

def Slots.lack.dirty(js: List<&2, Nat>, +bs: Bodies.Tree(), +ps: Pl.Places) -> Bool:
  Slots.lack.go(js, False{}, bs, ps)

def Tree.lack.go(t: Bodies.Tree(), hit: Bool, +bs: Bodies.Tree(), +ps: Pl.Places) -> Bool:
  match t:
    case Bt.MonTree.none{}:
      hit
    case Bt.MonTree.leaf{b}:
      match hit:
        case True{}:
          True{}
        case False{}:
          Body.lack(Slot.body(b), bs, ps)
    case Bt.MonTree.node{_, lo, hi}:
      match hit:
        case True{}:
          True{}
        case False{}:
          Tree.lack.go(hi, Tree.lack.go(lo, False{}, bs, ps), bs, ps)

def Tree.lack(+t: Bodies.Tree(), +ps: Pl.Places) -> Bool:
  Tree.lack.go(t, False{}, t, ps)

def Patches.of(+full: Bool, send_m: Bool, top_changed: Bool, count_changed: Bool, b: Lk.Box, +top: U32, +count: Nat,
  +dirty: List<&2, Nat>, +bs: Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels) -> List<&2, Patch>:
  +tail = Ct.If(~List<&2, Patch>, Bool.or(full, count_changed), u => [Patch{78, U32.from_nat(count), Nil{}}], u => Nil{})
  +body = Ct.If(~List<&2, Patch>, full,
    u => Slots.all.go(count, 0n, bs, ps, ls, tail),
    u => Slots.dirty(dirty, bs, ps, ls, tail))
  +hdr = Ct.If(~List<&2, Patch>, Bool.or(full, top_changed), u => Con{Patch{72, 0, Header.words(top)}, body}, u => body)
  Ct.If(~List<&2, Patch>, send_m, u => Con{Machine.patch(b), hdr}, u => hdr)

def Step.emit(d: Delta, +top: Nat, +old_count: Nat, +old_others: List<&2, List<&2, Word(8n)>>, +was_empty: Bool, +top_changed: Bool,
  +b: Lk.Box, plan: Rl.Plan, +most: U32) -> Be.LinkOut<Linked, Patch>:
  match d:
    case Delta{+ps, +ls, +bs, +shifted, +dirty}:
      +count = Places.count(ps)
      +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
      +full = Ct.Or.then(Bool.or(was_empty, shifted), u => Bool.not(Sm.Names.same(old_others, Lb.Labels.others(ls))))
      +room = Nt.Nat.fits(count) && Nat.is_le(top, U32.to_nat(cap)) &&
        Nat.is_le(Nat.add(5n, Measure.count(Bodies.measure(bs))), U32.to_nat(Lk.Box.limit(b)))
      +fits = Ct.And.then(room, u => Ct.And.then(Lk.Labels.fit(ls),
        v => Bool.not(Ct.If(~Bool, full, w => Tree.lack(bs, ps), w => Slots.lack.dirty(dirty, bs, ps)))))
      +patches = Ct.If(~List<&2, Patch>, fits,
        u => Patches.of(full, was_empty, top_changed, Bool.not(Nat.is_eq(count, old_count)), b, U32.from_nat(top), count, dirty, bs, ps, ls),
        u => Nil{})
      Be.LinkOut{patches, Linked{ps, ls, bs, top, plan, True{}, b}, Nil{}, fits}

def Delta.init(ps: Pl.Places, ls: Lb.Labels, bs: Bodies.Tree()) -> Delta:
  Delta{ps, ls, bs, False{}, Nil{}}

def Delta.begin(packed: Bool, ps: Pl.Places, ls: Lb.Labels, bs: Bodies.Tree()) -> Delta:
  match packed:
    case False{}:
      Delta.init(ps, ls, bs)
    case True{}:
      Delta{Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, True{}, Nil{}}

def Step.finish(d: Delta, old_top: Nat, old_count: Nat, others: List<&2, List<&2, Word(8n)>>, +empty: Bool,
  b: Lk.Box, plan: Rl.Plan, most: U32) -> Be.LinkOut<Linked, Patch>:
  match d:
    case Delta{ps, ls, +bs, packed, dirty}:
      +top = Bodies.top(bs)
      Step.emit(Delta{ps, ls, bs, packed, dirty}, top, old_count, others, empty,
        Bool.or(empty, Bool.not(Nat.is_eq(top, old_top))), b, plan, most)

def Step.install(u: Rl.Update, +ps: Pl.Places, +ls: Lb.Labels, bs: Bodies.Tree(), old_top: Nat,
  empty: Bool, b: Lk.Box, most: U32) -> Be.LinkOut<Linked, Patch>:
  match u:
    case Rl.Update.duplicate{}:
      Be.LinkOut{Nil{}, Linked.empty(b), Nil{}, False{}}
    case Rl.Update{Rl.Plan{st, hs, Rl.Store{+names, cs, t, count}}, packed, xs}:
      +plan : Rl.Plan = Rl.Plan{st, hs, Rl.Store{names, cs, t, count}}
      +next = Delta.put.bodies(xs, names, Delta.begin(packed, ps, ls, bs))
      Step.finish(next, old_top, Places.count(ps), Lb.Labels.others(ls), empty, b, plan, most)

def Linked.step(old: Linked, +r: Runtime, es: List<&2, Be.Edit<List<&2, Cd.Body>>>, most: U32) -> Be.LinkOut<Linked, Patch>:
  match old:
    case Linked{ps, ls, bs, +top, plan, active, +b}:
      +empty = Bool.not(active)
      +next = Rl.Update.step(plan, empty, b, top, Runtime.rt(r), Runtime.start(r), es)
      Step.install(next, ps, ls, bs, top, empty, b, most)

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
def Plain.patches(r: Runtime, ds: Nm.Trie<Bk.Def>, kn: Bd.Known) -> List<&2, Patch>:
  match r:
    case Runtime{+b, +rt, _, _, _}:
      +pkn = Bd.Known.plain(kn)
      Plain.of(Lk.Program.code.box(b, Bui.Start.bodies(List.append(&2, Cd.Body, rt, Bui.Obj.of(Bd.Start.funs(pkn))), Bd.Book{ds, pkn}), Bui.Locals.most.of(b)), b, rt)
