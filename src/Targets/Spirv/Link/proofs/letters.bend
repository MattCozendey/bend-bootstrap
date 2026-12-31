# The kinds of the patches of the SPIR-V linker
# =============================================
#
# Each patch that the linker makes is a machine, a header, a slot or a count (Hp.Letter).

import Base
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../shared/backend.bend as Be
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../../Shared/bittree.bend as Bt
import ../../Code/impl.bend as Cd
import ../../../shared/proofs/turns.bend as Tu
import ../../../../Book/Same/impl.bend as Sm
import ../../../shared/build.bend as Tb
import ../impl.bend as Lk
import ../edit.bend as Ed
import ../../Build/impl.bend as C
import ../relocate.bend as Rl
import ./host_pieces.bend as Hp

def All(xs: Hp.Patches()) -> Data: Hp.All.nice(xs)

def machine(+b: Lk.Box) -> Hp.Nice(Ed.Machine.patch(b)):
  Inl{({==}, {==})}

def if.nice(b: Bool, +xs: Hp.Patches(), +ys: Hp.Patches(), h: All(xs), g: All(ys)) -> All(Ct.If(~List<&2, Ed.Patch>, b, u => xs, u => ys)):
  match b:
    case True{}:
      h
    case False{}:
      g

def slots.all(n: Nat, +i: Nat, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, +r: Hp.Patches(), h: All(r)) -> All(Ed.Slots.all.go(n, i, bs, ps, ls, r)):
  match n:
    case 0n:
      h
    case 1n++m:
      (Inr{Inr{Inl{{==}}}}, slots.all(m, 1n+i, bs, ps, ls, r, h))

def slots.dirty(js: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels, +r: Hp.Patches(), h: All(r)) -> All(Ed.Slots.dirty(js, bs, ps, ls, r)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      (Inr{Inr{Inl{{==}}}}, slots.dirty(rest, bs, ps, ls, r, h))

def patches.of(+full: Bool, +send: Bool, +top_changed: Bool, +count_changed: Bool, +b: Lk.Box, +top: U32, +count: Nat, +dirty: List<&2, Nat>, +bs: Ed.Bodies.Tree(), +ps: Pl.Places, +ls: Lb.Labels) ->
  All(Ed.Patches.of(full, send, top_changed, count_changed, b, top, count, dirty, bs, ps, ls)):
  +one = {[Ed.Patch{78, U32.from_nat(count), Nil{}}] : Hp.Patches()}
  +tail = Ct.If(~List<&2, Ed.Patch>, Bool.or(full, count_changed), u => one, u => Nil{})
  +body = Ct.If(~List<&2, Ed.Patch>, full, u => Ed.Slots.all.go(count, 0n, bs, ps, ls, tail), u => Ed.Slots.dirty(dirty, bs, ps, ls, tail))
  +head = {Ed.Patch{72, 0, Ed.Header.words(top)} : Ed.Patch}
  +hdr = Ct.If(~List<&2, Ed.Patch>, Bool.or(full, top_changed), u => Con{head, body}, u => body)
  +a = {if.nice(Bool.or(full, count_changed), one, Nil{}, (Inr{Inr{Inr{{==}}}}, Unit{}), Unit{}) : All(tail)}
  +c = {if.nice(full, Ed.Slots.all.go(count, 0n, bs, ps, ls, tail), Ed.Slots.dirty(dirty, bs, ps, ls, tail), slots.all(count, 0n, bs, ps, ls, tail, a), slots.dirty(dirty, bs, ps, ls, tail, a)) : All(body)}
  +d = {if.nice(Bool.or(full, top_changed), Con{head, body}, body, (Inr{Inl{({==}, {==})}}, c), c) : All(hdr)}
  if.nice(send, Con{Ed.Machine.patch(b), hdr}, hdr, (machine(b), d), d)

def Patches(o: Be.LinkOut<Ed.Linked, Ed.Patch>) -> Hp.Patches():
  Tu.Out.patches(Ed.Linked, Ed.Patch, o)

# the patches of a program that fits
def emit.if(fits: Bool, +xs: Hp.Patches(), h: All(xs)) -> All(Ct.If(~List<&2, Ed.Patch>, fits, u => xs, u => Nil{})):
  match fits:
    case True{}:
      h
    case False{}:
      Unit{}

def emit(d: Ed.Delta, +top: Nat, +old_count: Nat, +others: List<&2, List<&2, Word(8n)>>, +empty: Bool, +top_changed: Bool, +b: Lk.Box, +plan: Rl.Plan, +most: U32) ->
  All(Patches(Ed.Step.emit(d, top, old_count, others, empty, top_changed, b, plan, most))):
  match d:
    case Ed.Delta{+ps, +ls, +bs, +shifted, +dirty}:
      +count = Ed.Places.count(ps)
      +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
      +full = Ct.Or.then(Bool.or(empty, shifted), u => Bool.not(Sm.Names.same(others, Lb.Labels.others(ls))))
      +room = Nt.Nat.fits(count) && Nat.is_le(top, U32.to_nat(cap)) &&
        Nat.is_le(Nat.add(5n, Ed.Measure.count(Ed.Bodies.measure(bs))), U32.to_nat(Lk.Box.limit(b)))
      +fits = Ct.And.then(room, u => Ct.And.then(Lk.Labels.fit(ls),
        v => Bool.not(Ct.If(~Bool, full, w => Ed.Tree.lack(bs, ps), w => Ed.Slots.lack.dirty(dirty, bs, ps)))))
      emit.if(fits, Ed.Patches.of(full, empty, top_changed, Bool.not(Nat.is_eq(count, old_count)), b, U32.from_nat(top), count, dirty, bs, ps, ls),
        patches.of(full, empty, top_changed, Bool.not(Nat.is_eq(count, old_count)), b, U32.from_nat(top), count, dirty, bs, ps, ls))

def finish(d: Ed.Delta, +old_top: Nat, +old_count: Nat, +others: List<&2, List<&2, Word(8n)>>, +empty: Bool, +b: Lk.Box, +plan: Rl.Plan, +most: U32) ->
  All(Patches(Ed.Step.finish(d, old_top, old_count, others, empty, b, plan, most))):
  match d:
    case Ed.Delta{+ps, +ls, +bs, +packed, +dirty}:
      +top = Ed.Bodies.top(bs)
      emit(Ed.Delta{ps, ls, bs, packed, dirty}, top, old_count, others, empty, Bool.or(empty, Bool.not(Nat.is_eq(top, old_top))), b, plan, most)

def install(u: Rl.Update, +ps: Pl.Places, +ls: Lb.Labels, +bs: Ed.Bodies.Tree(), +old_top: Nat, +empty: Bool, +b: Lk.Box, +most: U32) ->
  All(Patches(Ed.Step.install(u, ps, ls, bs, old_top, empty, b, most))):
  match u:
    case Rl.Update.duplicate{}:
      Unit{}
    case Rl.Update{Rl.Plan{+st, +hs, Rl.Store{+names, +cs, +t, +count}}, +packed, +xs}:
      finish(Ed.Delta.put.bodies(xs, names, Ed.Delta.begin(packed, ps, ls, bs)), old_top, Ed.Places.count(ps), Lb.Labels.others(ls), empty, b, Rl.Plan{st, hs, Rl.Store{names, cs, t, count}}, most)

# FACT: the patches of a step
def step(l: Ed.Linked, +r: Ed.Runtime, +es: List<&2, Be.Edit<List<&2, Cd.Body>>>, +most: U32) -> All(Patches(Ed.Linked.step(l, r, es, most))):
  match l:
    case Ed.Linked{+ps, +ls, +bs, +top, +plan, +active, +b}:
      +empty = Bool.not(active)
      install(Rl.Update.step(plan, empty, b, top, Ed.Runtime.rt(r), Ed.Runtime.start(r), es), ps, ls, bs, top, empty, b, most)

# The whole program at once
# -------------------------

def code(+b: Lk.Box, ws: List<&2, U32>) -> All(Ed.Code.patches(b, ws)):
  match ws:
    case Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}:
      (machine(b), (Inr{Inl{({==}, {==})}}, (Inr{Inr{Inl{{==}}}}, (Inr{Inr{Inr{{==}}}}, Unit{}))))
    case Nil{}:
      (machine(b), (Inr{Inl{({==}, {==})}}, (Inr{Inr{Inr{{==}}}}, Unit{})))
    case Con{_, Nil{}}:
      (machine(b), (Inr{Inl{({==}, {==})}}, (Inr{Inr{Inr{{==}}}}, Unit{})))
    case Con{_, Con{_, Nil{}}}:
      (machine(b), (Inr{Inl{({==}, {==})}}, (Inr{Inr{Inr{{==}}}}, Unit{})))
    case Con{_, Con{_, Con{_, Nil{}}}}:
      (machine(b), (Inr{Inl{({==}, {==})}}, (Inr{Inr{Inr{{==}}}}, Unit{})))
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      (machine(b), (Inr{Inl{({==}, {==})}}, (Inr{Inr{Inr{{==}}}}, Unit{})))

def plain.of(m: Maybe<&2, List<&2, U32>>, +b: Lk.Box, +rt: List<&2, Cd.Body>) -> All(Ed.Plain.of(m, b, rt)):
  match m:
    case Some{+ws}:
      code(b, ws)
    case None{}:
      code(b, Maybe.default(&2, List<&2, U32>, Lk.Program.code.box(b, List.append(&2, Cd.Body, rt, C.Obj.of(Tb.Status.funs(Nt.Status.memory()))), C.Locals.few()), Nil{}))

# FACT: the patches of a compile without the optimizer
def plain(r: Ed.Runtime, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> All(Ed.Plain.patches(r, ds, kn)):
  match r:
    case Ed.Runtime{+b, +rt, _, _, _}:
      +pkn = Bd.Known.plain(kn)
      plain.of(Lk.Program.code.box(b, C.Start.bodies(List.append(&2, Cd.Body, rt, C.Obj.of(Bd.Start.funs(pkn))), Bd.Book{ds, pkn}), C.Locals.most.of(b)), b, rt)
