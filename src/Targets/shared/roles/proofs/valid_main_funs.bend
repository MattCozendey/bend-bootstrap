# roles: the functions of the main are valid code
# ===============================================
#
# What each one goes on with is in Rows. The hints are the places there, in the order of the code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../main.bend as Ma
import ../slots.bend as Ss
import ../collect.bend as Co
import ../commands.bend as Cm
import ../../../Pair/tuning.bend as Tu
import ./valid_need.bend as N
import ./valid_fine.bend as F
import ./valid_big.bend as Bg

def Rows(+b: Nat) -> N.Sigs():
  [N.Sig{8n, 1n, 0n}, N.Sig{9n, 3n, 0n}, N.Sig{13n, 1n, 1n}, N.Sig{92n, 4n, 5n}, N.Sig{28n, 1n, 6n}, N.Sig{26n, 1n, 14n}, N.Sig{27n, 4n, 7n}, N.Sig{31n, 1n, 4n}, N.Sig{42n, 2n, 14n},
    N.Sig{43n, 3n, 14n}, N.Sig{44n, 4n, 14n}, N.Sig{45n, 5n, 14n}, N.Sig{46n, 6n, 14n}, N.Sig{47n, 7n, 14n}, N.Sig{48n, 8n, 14n}, N.Sig{49n, 9n, 14n}, N.Sig{50n, 10n, 14n}, N.Sig{51n, 11n, 14n},
    N.Sig{52n, 12n, 14n}, N.Sig{53n, 13n, 14n}, N.Sig{54n, 14n, 14n}, N.Sig{55n, 15n, 14n}, N.Sig{56n, 16n, 14n}, N.Sig{57n, 17n, 14n}, N.Sig{58n, 18n, 14n}, N.Sig{59n, 19n, 14n}, N.Sig{60n, 20n, 14n},
    N.Sig{61n, 21n, 14n}, N.Sig{62n, 22n, 14n}, N.Sig{63n, 23n, 14n}, N.Sig{64n, 24n, 14n}, N.Sig{65n, 25n, 14n}, N.Sig{66n, 26n, 14n}, N.Sig{111n, 27n, 14n}, N.Sig{112n, 28n, 14n},
    N.Sig{113n, 29n, 14n}, N.Sig{114n, 30n, 14n}, N.Sig{115n, 31n, 14n}, N.Sig{116n, 32n, 14n}, N.Sig{117n, 33n, 14n}, N.Sig{118n, 34n, 14n}, N.Sig{119n, 35n, 14n}, N.Sig{120n, 36n, 14n},
    N.Sig{121n, 37n, 14n}, N.Sig{122n, 38n, 14n}, N.Sig{123n, 39n, 14n}, N.Sig{124n, 40n, 14n}, N.Sig{125n, 41n, 14n}, N.Sig{126n, 42n, 14n}, N.Sig{b, 2n, 14n}, N.Sig{Nat.add(1n, b), 0n, 14n},
    N.Sig{Nat.add(2n, b), 4n, 0n}, N.Sig{Nat.add(3n, b), 5n, 0n}, N.Sig{Nat.add(4n, b), 2n, 14n}, N.Sig{Nat.add(5n, b), 3n, 14n}, N.Sig{Nat.add(6n, b), 2n, 14n}, N.Sig{Nat.add(7n, b), 3n, 0n},
    N.Sig{Nat.add(8n, b), 1n, 0n}, N.Sig{Nat.add(9n, b), 0n, 0n}, N.Sig{Nat.add(10n, b), 1n, 6n}, N.Sig{Nat.add(11n, b), 4n, 3n}, N.Sig{Nat.add(12n, b), 5n, 1n}, N.Sig{Nat.add(13n, b), 3n, 1n},
    N.Sig{Nat.add(14n, b), 4n, 0n}, N.Sig{Nat.add(15n, b), 3n, 0n}, N.Sig{Nat.add(16n, b), 5n, 2n}, N.Sig{Nat.add(20n, b), 4n, 2n}]

def commands.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.commands(b, Tu.pays()), 14n, fs, ds):
  F.one(Ma.Fun.commands(b, Tu.pays()), 14n, [N.C{63n}, N.J{50n}, N.C{63n}, N.C{56n}, N.J{49n}, N.C{63n}, N.C{63n}, N.C{63n}, N.C{60n}, N.C{56n}, N.J{49n}, N.C{63n}, N.C{62n}, N.J{49n}, N.J{49n}, N.J{49n}, N.C{63n}, N.C{51n}, N.J{49n}, N.C{63n}, N.C{51n}, N.J{49n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))

def act.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.act(b), 14n, fs, ds):
  F.one(Ma.Fun.act(b), 14n, [N.J{54n}, N.J{55n}, N.J{5n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))

def input.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.input(b), 0n, fs, ds):
  F.one(Ma.Fun.input(b), 0n, [N.J{51n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, Unit{}))

def levels.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.levels(b), 0n, fs, ds):
  F.one(Ma.Fun.levels(b), 0n, [N.J{52n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, Unit{})))))

def join.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.join(b, z, s), 14n, fs, ds):
  F.one(Ma.Fun.join(b, z, s), 14n, [N.J{10n}, N.C{0n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.J{55n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.states(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))

def resume.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.resume(b), 14n, fs, ds):
  F.one(Ma.Fun.resume(b), 14n, Nil{}, Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))

def settle.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.settle(b, Tu.pays(), s), 14n, fs, ds):
  F.one(Ma.Fun.settle(b, Tu.pays(), s), 14n, [N.C{57n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, (F.states(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.most(), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))

def put.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ss.Fun.put(Ma.Code.slots(b), s), 0n, fs, ds):
  F.one(Ss.Fun.put(Ma.Code.slots(b), s), 0n, [N.J{56n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, (F.states(z, s, fine), (F.values(z, s, fine), ({==}, (F.most(z, s, fine), (F.states(z, s, fine), ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))

def free.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ss.Fun.free(Ma.Code.slots(b), s), 0n, fs, ds):
  F.one(Ss.Fun.free(Ma.Code.slots(b), s), 0n, [N.J{58n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, (F.states(z, s, fine), ({==}, (F.values(z, s, fine), ({==}, Unit{}))))))

def trim.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ss.Fun.trim(Ma.Code.slots(b), s), 0n, fs, ds):
  F.one(Ss.Fun.trim(Ma.Code.slots(b), s), 0n, [N.J{58n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.states(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))

def alloc.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Co.Fun.alloc(Ma.Code.collect(b), s, z), 6n, fs, ds):
  F.one(Co.Fun.alloc(Ma.Code.collect(b), s, z), 6n, [N.C{2n}, N.C{1n}, N.C{3n}, N.C{1n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    (F.input(z, s, fine), ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, Unit{}))))))))))))

def handle.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Cm.Fun.handle(Cm.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}), 3n, fs, ds):
  F.one(Cm.Fun.handle(Cm.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}), 3n, [N.C{63n}, N.C{63n}, N.C{61n}, N.C{63n}, N.C{57n}, N.J{60n}, N.C{66n}, N.C{57n}, N.J{60n}, N.C{56n}, N.J{60n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.states(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))

def kids.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Cm.Fun.kids(Cm.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}), 1n, fs, ds):
  F.one(Cm.Fun.kids(Cm.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}), 1n, [N.C{63n}, N.J{61n}, N.J{61n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.states(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))

def evict.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Cm.Fun.evict(Cm.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}), 1n, fs, ds):
  F.one(Cm.Fun.evict(Cm.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}), 1n, [N.C{63n}, N.C{57n}, N.J{62n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def answer.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.answer(b, s), 14n, fs, ds):
  F.one(Ma.Fun.answer(b, s), 14n, [N.C{57n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, (F.values(z, s, fine), Unit{}))))

def start.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Co.Fun.start(Ma.Code.collect(b), z), 6n, fs, ds):
  F.one(Co.Fun.start(Ma.Code.collect(b), z), 6n, [N.J{59n}, N.J{59n}, N.J{59n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    (F.start(z, s, fine), (F.start(z, s, fine), (F.old(z, s, fine), ({==}, ({==}, ({==}, ({==}, (F.input(z, s, fine), (F.cells(z, s, fine), (F.half(z, s, fine), (F.lim(z, s, fine), Unit{}))))))))))))

def run.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.run(b), 14n, fs, ds):
  F.one(Ma.Fun.run(b), 14n, [N.J{49n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, Unit{})))

def output.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.output(b, z), 7n, fs, ds):
  F.one(Ma.Fun.output(b, z), 7n, [N.C{7n}, N.C{4n}, N.J{6n}, N.C{0n}, N.J{6n}, N.C{0n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))
