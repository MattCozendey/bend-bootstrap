# The patch stream selected by Linked.step
# =========================================
#
# A successful link synchronizes a host with the new slot store. In particular
# the code and program bytes are those of a full link of that store. A failed
# link emits nothing. The first link accepts any initial host.

import Base
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Book/Same/impl.bend as Sm
import ../../../../Book/Same/proof.bend as Sp
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../../shared/backend.bend as Be
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../spec.bend as Spc
import ../edit.bend as Ed
import ../host.bend as H
import ../relocate.bend as Rl
import ./edit.bend as J
import ./trail.bend as Tr
import ./clean.bend as C
import ../../../../Shared/proofs/nums.bend as Nu

def Header(top: Nat) -> List<&2, U32>:
  Ed.Header.words(U32.from_nat(top))

def Host(+b: Lk.Box, top: Nat, sl: C.Store(), p: Pl.Places) -> H.Host:
  H.Host{J.Machine.words(b), Header(top), sl, Ed.Places.count(p)}

type Synced<-h: H.Host, -b: Lk.Box, -top: Nat, -p: Pl.Places, -t: Ed.Bodies.Tree(), -l: Lb.Labels> is Data:
  Synced{sl: C.Store(), host: {Host(b, top, sl, p) == h : H.Host}, slots: J.SlotsMatch(Ed.Places.count(p), 0n, sl, t, p, l)}

def Ready(empty: Bool, -h: H.Host, -b: Lk.Box, -top: Nat, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels) -> Data:
  match empty:
    case True{}: Unit
    case False{}: K.P2(Synced<h, b, top, p, t, l>, K.P2(C.Resolved(Ed.Places.count(p), 0n, t, p), C.Accounted(Ed.Places.count(p), 0n, t, l)))

def Code(top: Nat, +p: Pl.Places, t: Ed.Bodies.Tree(), l: Lb.Labels) -> List<&2, U32>:
  K.app(U32, Header(top), Lk.Bodies.link(J.Slots.bodies(Ed.Places.count(p), 0n, t), p, l))

def Exact(+h: H.Host, b: Lk.Box, +top: Nat, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels) -> Data:
  K.P2({H.Host.code(h) == Code(top, p, t, l) : List<&2, U32>}, {H.Host.bytes(h) == Spc.Code.bytes.box(b, Code(top, p, t, l)) : List<&2, Word(8n)>})

def exact(-h: H.Host, +b: Lk.Box, +top: Nat, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels, s: Synced<h, b, top, p, t, l>) ->
  Exact(h, b, top, p, t, l):
  match s:
    case Synced{+sl, e, slots}:
      %e : Exact(_, b, top, p, t, l)
      +n = Ed.Places.count(p)
      +code = Equal.cong(List<&2, U32>, List<&2, U32>, xs => K.app(U32, Header(top), xs), H.Host.slots.words(n, 0n, sl),
        Lk.Bodies.link(J.Slots.bodies(n, 0n, t), p, l), J.host.slots.eq_link(n, sl, t, p, l, slots))
      (code, J.host.bytes.is(b, Code(top, p, t, l), sl, Header(top), n, code))

def changed(+empty: Bool, top: Nat, old: Nat) -> Bool:
  Bool.or(empty, Bool.not(Nat.is_eq(top, old)))

def same(+n: Nat, +m: Nat, e: {Bool.not(Nat.is_eq(n, m)) == False{} : Bool}) -> {m == n : Nat}:
  Equal.sym(Nat, n, m, K.eq.nat(n, m, Bls.not.f(Nat.is_eq(n, m), e)))

def header.same(+top: Nat, +old: Nat, e: {changed(False{}, top, old) == False{} : Bool}) -> {Header(old) == Header(top) : List<&2, U32>}:
  Equal.cong(Nat, List<&2, U32>, n => Header(n), old, top, same(top, old, e))

def Fits(+n: Nat) -> Data:
  {N.fits(Nu.n32(), n) == True{} : Bool}

# A minimal patch requires neither a count nor a header update when that field
# was retained. The corresponding flag supplies the required old-field equality.
def incremental(+b: Lk.Box, +old: Nat, +sl: C.Store(), +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels,
  +top: Nat, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels, +js: List<&2, Nat>,
  +trail: Tr.Trail<Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}>, eq: {Lb.Labels.others(l) == Lb.Labels.others(r) : List<&2, List<&2, Word(8n)>>},
  before: C.Old(Ed.Places.count(p), 0n, sl, p, t, l), uses: C.Accounted(Ed.Places.count(q), 0n, u, r), +fit: Fits(Ed.Places.count(q))) ->
  Synced<H.Host.applies(Ed.Patches.of(False{}, False{}, changed(False{}, top, old), Bool.not(Nat.is_eq(Ed.Places.count(q), Ed.Places.count(p))),
    b, U32.from_nat(top), Ed.Places.count(q), js, u, q, r), Host(b, old, sl, p)), b, top, q, u, r>:
  +n = Ed.Places.count(q)
  +m = Ed.Places.count(p)
  +indices = Tr.bounded(Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}, trail)(fit)
  +clean = C.clean.match(n, 0n, sl, p, t, l, q, u, r, js, trail, eq, before, uses, fit, {==})
  +bytes = Ed.Patches.of(False{}, False{}, changed(False{}, top, old), Bool.not(Nat.is_eq(n, m)), b, U32.from_nat(top), n, js, u, q, r)
  +next = J.Slots.put_dirty(js, u, q, r, sl)
  +e = J.patches.inc.fin(changed(False{}, top, old), Bool.not(Nat.is_eq(n, m)), b, U32.from_nat(top), n, js, u, q, r,
    J.Machine.words(b), Header(old), sl, m, U.to.from(n, fit), a => header.same(top, old, a), a => same(n, m, a))
  Synced{next, Equal.sym(H.Host, H.Host.applies(bytes, Host(b, old, sl, p)), Host(b, top, next, q), e), J.slots.dirty.match(n, 0n, js, sl, u, q, r, fit, indices, clean)}

def Machine(h: H.Host) -> List<&2, U32>:
  match h:
    case H.Host{ms, _, _, _}: ms

def machine(empty: Bool, +h: H.Host, +b: Lk.Box, +old: Nat, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels, ready: Ready(empty, h, b, old, p, t, l)) ->
  {J.Machine.words(b) == Bool.pick(List<&2, U32>, empty, J.Machine.words(b), Machine(h)) : List<&2, U32>}:
  match empty ready:
    case True{} _: {==}
    case False{} Tuple{Synced{+sl, e, _}, _}:
      %e : {J.Machine.words(b) == Machine(_) : List<&2, U32>}
      {==}

def full(h: H.Host, +empty: Bool, +hdr: Bool, +cnt: Bool, +b: Lk.Box, +top: Nat, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels, +js: List<&2, Nat>,
  ms: {J.Machine.words(b) == Bool.pick(List<&2, U32>, empty, J.Machine.words(b), Machine(h)) : List<&2, U32>}, +fit: Fits(Ed.Places.count(q))) ->
  Synced<H.Host.applies(Ed.Patches.of(True{}, empty, hdr, cnt, b, U32.from_nat(top), Ed.Places.count(q), js, u, q, r), h), b, top, q, u, r>:
  match h:
    case H.Host{+ws, +hd, +sl, +c}:
      +n = Ed.Places.count(q)
      +bytes = Ed.Patches.of(True{}, empty, hdr, cnt, b, U32.from_nat(top), n, js, u, q, r)
      +next = J.Slots.put_all(n, 0n, u, q, r, sl)
      +e = J.patches.full.fin(empty, hdr, cnt, b, U32.from_nat(top), n, js, u, q, r, ws, hd, sl, c, U.to.from(n, fit))
      Synced{next,
        Equal.sym(H.Host, H.Host.applies(bytes, H.Host{ws, hd, sl, c}), Host(b, top, next, q),
          (%Equal.sym(List<&2, U32>, J.Machine.words(b), Bool.pick(List<&2, U32>, empty, J.Machine.words(b), ws), ms) : {H.Host.applies(bytes, H.Host{ws, hd, sl, c}) == H.Host{_, Header(top), next, n} : H.Host}; e)),
        J.slots.all.match(n, 0n, u, q, r, sl, fit)}

# Choose the branch using the same flags as Step.emit.
def rebuild(empty: Bool, shifted: Bool, l: Lb.Labels, r: Lb.Labels) -> Bool:
  Ct.Or.then(Bool.or(empty, shifted), u => Bool.not(Sm.Names.same(Lb.Labels.others(l), Lb.Labels.others(r))))

def Patches(all: Bool, +empty: Bool, old: Nat, p: Pl.Places, b: Lk.Box, +top: Nat, +q: Pl.Places, u: Ed.Bodies.Tree(), r: Lb.Labels, js: List<&2, Nat>) -> List<&2, Ed.Patch>:
  Ed.Patches.of(all, empty, changed(empty, top, old), Bool.not(Nat.is_eq(Ed.Places.count(q), Ed.Places.count(p))), b, U32.from_nat(top), Ed.Places.count(q), js, u, q, r)

def select(all: Bool, +empty: Bool, +shifted: Bool, +h: H.Host, +b: Lk.Box, +old: Nat, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels,
  +top: Nat, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels, +js: List<&2, Nat>,
  ready: Ready(empty, h, b, old, p, t, l), history: Tr.History(Tr.Slots{p, t, Nil{}}, shifted, Tr.Slots{q, u, js}),
  uses: C.Accounted(Ed.Places.count(q), 0n, u, r), fit: Fits(Ed.Places.count(q)), e: {rebuild(empty, shifted, l, r) == all : Bool}) ->
  Synced<H.Host.applies(Patches(all, empty, old, p, b, top, q, u, r, js), h), b, top, q, u, r>:
  match all:
    case True{}:
      full(h, empty, changed(empty, top, old), Bool.not(Nat.is_eq(Ed.Places.count(q), Ed.Places.count(p))), b, top, q, u, r, js, machine(empty, h, b, old, p, t, l, ready), fit)
    case False{}:
      match empty shifted:
        case True{} _: K.ft(Synced<H.Host.applies(Patches(False{}, True{}, old, p, b, top, q, u, r, js), h), b, top, q, u, r>, e)
        case False{} True{}: K.ft(Synced<H.Host.applies(Patches(False{}, False{}, old, p, b, top, q, u, r, js), h), b, top, q, u, r>, e)
        case False{} False{}:
          match ready:
            case Tuple{Synced{+sl, host, slots}, refs}:
              %host : Synced<H.Host.applies(Patches(False{}, False{}, old, p, b, top, q, u, r, js), _), b, top, q, u, r>
              +eq = Sp.names.eq(Lb.Labels.others(l), Lb.Labels.others(r), Bls.not.f(Sm.Names.same(Lb.Labels.others(l), Lb.Labels.others(r)), e))
              incremental(b, old, sl, p, t, l, top, q, u, r, js, history, eq, (slots, refs), uses, fit)

def Applied(+h: H.Host, +b: Lk.Box, +top: Nat, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels) -> Data:
  K.P2(Tr.Indexed(q), K.P2(Synced<h, b, top, q, u, r>, Exact(h, b, top, q, u, r)))

def Outcome(h: H.Host, out: Be.LinkOut<Ed.Linked, Ed.Patch>) -> Type:
  match out:
    case Be.LinkOut{ps, Ed.Linked{+q, +r, +u, top, _, _, b}, _, True{}}:
      C.Accounted(Ed.Places.count(q), 0n, u, r) -> Applied(H.Host.applies(ps, h), b, top, q, u, r)
    case Be.LinkOut{ps, Ed.Linked{q, _, _, _, _, _, _}, _, False{}}:
      K.P2(Tr.Indexed(q), {ps == Nil{} : List<&2, Ed.Patch>})

def result(fits: Bool, +empty: Bool, +shifted: Bool, +h: H.Host, +b: Lk.Box, +old: Nat, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels,
  +top: Nat, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels, +js: List<&2, Nat>, -start: Rl.Plan,
  ready: Ready(empty, h, b, old, p, t, l), valid: Tr.Valid(Tr.Slots{p, t, Nil{}}, Ed.Delta{q, r, u, shifted, js}),
  room: {fits == True{} : Bool} -> Fits(Ed.Places.count(q))) ->
  Outcome(h, Be.LinkOut{Ct.If(~List<&2, Ed.Patch>, fits, a => Patches(rebuild(empty, shifted, l, r), empty, old, p, b, top, q, u, r, js), a => Nil{}),
    Ed.Linked{q, r, u, top, start, True{}, b}, Nil{}, fits}):
  match fits valid:
    case False{} Tuple{idx, _}: (idx, {==})
    case True{} Tuple{idx, history}:
      uses =>
        +all = rebuild(empty, shifted, l, r)
        +s = select(all, empty, shifted, h, b, old, p, t, l, top, q, u, r, js, ready, history, uses, room({==}), {==})
        (idx, (s, exact(H.Host.applies(Patches(all, empty, old, p, b, top, q, u, r, js), h), b, top, q, u, r, s)))

def room.count(+n: Nat, +top: Bool, +size: Bool, -other: Bool, h: {Ct.And.then(Nt.Nat.fits(n) && top && size, u => other) == True{} : Bool}) ->
  Fits(n):
  +room = Bls.and.then.l(Nt.Nat.fits(n) && top && size, other, h)
  %N.u32.from(n) : {Nat.is_eq(U32.to_nat(_), n) == True{} : Bool}
  K.and.l(Nt.Nat.fits(n), top, K.and.l(Nt.Nat.fits(n) && top, size, room))

def emit(+empty: Bool, +h: H.Host, +b: Lk.Box, +old: Nat, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels,
  +top: Nat, d: Ed.Delta, +start: Rl.Plan, +most: U32,
  ready: Ready(empty, h, b, old, p, t, l), valid: Tr.Valid(Tr.Slots{p, t, Nil{}}, d)) ->
  Outcome(h, Ed.Step.emit(d, top, Ed.Places.count(p), Lb.Labels.others(l), empty, changed(empty, top, old), b, start, most)):
  match d:
    case Ed.Delta{+q, +r, +u, +shifted, +js}:
      +n = Ed.Places.count(q)
      +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
      +ht = Nat.is_le(top, U32.to_nat(cap))
      +sz = Nat.is_le(Nat.add(5n, Ed.Measure.count(Ed.Bodies.measure(u))), U32.to_nat(Lk.Box.limit(b)))
      +all = rebuild(empty, shifted, l, r)
      +other = Ct.And.then(Lk.Labels.fit(r), v => Bool.not(Ct.If(~Bool, all, w => Ed.Tree.lack(u, q), w => Ed.Slots.lack.dirty(js, u, q))))
      result(Ct.And.then(Nt.Nat.fits(n) && ht && sz, a => other), empty, shifted, h, b, old, p, t, l, top, q, u, r, js, start, ready, valid, a => room.count(n, ht, sz, other, a))

def finish(+empty: Bool, +h: H.Host, +b: Lk.Box, +old: Nat, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels,
  d: Ed.Delta, +plan: Rl.Plan, +most: U32,
  ready: Ready(empty, h, b, old, p, t, l), valid: Tr.Valid(Tr.Slots{p, t, Nil{}}, d)) ->
  Outcome(h, Ed.Step.finish(d, old, Ed.Places.count(p), Lb.Labels.others(l), empty, b, plan, most)):
  match d:
    case Ed.Delta{+q, +r, +u, +packed, +js}:
      emit(empty, h, b, old, p, t, l, Ed.Bodies.top(u), Ed.Delta{q, r, u, packed, js}, plan, most, ready, valid)

def begin(packed: Bool, +p: Pl.Places, +l: Lb.Labels, +t: Ed.Bodies.Tree(), i: Tr.Indexed(p)) ->
  Tr.Valid(Tr.Slots{p, t, Nil{}}, Ed.Delta.begin(packed, p, l, t)):
  match packed:
    case True{}: (Tr.indexed.none(), Unit{})
    case False{}: Tr.valid.init(p, l, t, i)

def install(u: Rl.Update, +empty: Bool, +h: H.Host, +b: Lk.Box, +old: Nat, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels,
  +most: U32, idx: Tr.Indexed(p), ready: Ready(empty, h, b, old, p, t, l)) ->
  Outcome(h, Ed.Step.install(u, p, l, t, old, empty, b, most)):
  match u:
    case Rl.Update.duplicate{}:
      (Tr.indexed.none(), {==})
    case Rl.Update{Rl.Plan{+st, +hs, Rl.Store{+names, +cs, +tree, +count}}, +packed, +xs}:
      +plan : Rl.Plan = Rl.Plan{st, hs, Rl.Store{names, cs, tree, count}}
      +d = Ed.Delta.begin(packed, p, l, t)
      +valid = Tr.valid.puts(Tr.Slots{p, t, Nil{}}, xs, names, d, begin(packed, p, l, t, idx))
      finish(empty, h, b, old, p, t, l, Ed.Delta.put.bodies(xs, names, d), plan, most, ready, valid)

def Before(h: H.Host, state: Ed.Linked) -> Data:
  match state:
    case Ed.Linked{+p, l, t, old, _, active, b}:
      K.P2(Tr.Indexed(p), Ready(Bool.not(active), h, b, old, p, t, l))

# A synchronized host and the accepted next program's label accounting suffice.
# No assumption about patch flags, dirty indices, clean slots, or word addresses.
def step(+h: H.Host, state: Ed.Linked, +runtime: Ed.Runtime, +es: List<&2, Be.Edit<List<&2, Cd.Body>>>, +most: U32, before: Before(h, state)) ->
  Outcome(h, Ed.Linked.step(state, runtime, es, most)):
  match state before:
    case Ed.Linked{+p, +l, +t, +old, +plan, +active, +b} Tuple{idx, ready}:
      +empty = Bool.not(active)
      +u = Rl.Update.step(plan, empty, b, old, Ed.Runtime.rt(runtime), Ed.Runtime.start(runtime), es)
      install(u, empty, h, b, old, p, t, l, most, idx, ready)

def initial(+h: H.Host, +b: Lk.Box, +runtime: Ed.Runtime, +es: List<&2, Be.Edit<List<&2, Cd.Body>>>, +most: U32) ->
  Outcome(h, Ed.Linked.step(Ed.Linked.empty(b), runtime, es, most)):
  step(h, Ed.Linked.empty(b), runtime, es, most, (Tr.indexed.none(), Unit{}))
