# roles: the offers of the main are valid code
# ============================================
#
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../main.bend as Ma
import ../slots.bend as Ss
import ../collect.bend as Co
import ../commands.bend as Cm
import ./valid_need.bend as N
import ./valid_fine.bend as F
import ./valid_main_funs.bend as M

def offer0.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 0n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 0n), 14n, [N.J{12n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer1.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 1n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 1n), 14n, [N.J{13n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer2.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 2n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 2n), 14n, [N.J{14n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer3.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 3n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 3n), 14n, [N.J{15n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer4.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 4n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 4n), 14n, [N.J{16n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer5.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 5n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 5n), 14n, [N.J{17n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer6.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 6n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 6n), 14n, [N.J{18n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer7.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 7n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 7n), 14n, [N.J{19n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer8.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 8n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 8n), 14n, [N.J{20n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer9.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 9n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 9n), 14n, [N.J{21n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer10.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 10n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 10n), 14n, [N.J{22n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer11.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 11n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 11n), 14n, [N.J{23n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer12.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 12n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 12n), 14n, [N.J{24n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer13.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 13n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 13n), 14n, [N.J{25n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer14.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 14n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 14n), 14n, [N.J{26n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer15.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 15n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 15n), 14n, [N.J{27n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer16.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 16n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 16n), 14n, [N.J{28n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer17.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 17n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 17n), 14n, [N.J{29n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer18.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 18n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 18n), 14n, [N.J{30n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer19.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 19n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 19n), 14n, [N.J{31n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer20.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 20n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 20n), 14n, [N.J{32n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer21.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 21n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 21n), 14n, [N.J{33n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer22.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 22n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 22n), 14n, [N.J{34n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def offer23.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) ->
  N.Is(Ma.Fun.offer(b, bs, z, 23n), 14n, fs, ds):
  F.one(Ma.Fun.offer(b, bs, z, 23n), 14n, [N.J{35n}, N.C{0n}, N.C{52n}, N.C{65n}, N.C{56n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}, N.C{64n}], M.Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), (F.lim(z, s, fine), (F.spare(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.mark(z, s, fine), ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def Offers.ends(n: Nat) -> N.Nats():
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{14n, Offers.ends(m)}

def offers.ok(+b: Nat, +bs: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), +know: N.Know(M.Rows(b), fs, ds)) ->
  N.Are(Ma.Funs.offers(Ma.Args.most(), b, bs, z), Offers.ends(Ma.Args.most()), fs, ds):
  (offer0.ok(b, bs, z, s, fine, fs, ds, know), (offer1.ok(b, bs, z, s, fine, fs, ds, know), (offer2.ok(b, bs, z, s, fine, fs, ds, know), (offer3.ok(b, bs, z, s, fine, fs, ds, know), (offer4.ok(b, bs, z, s, fine, fs, ds, know), (offer5.ok(b, bs, z, s, fine, fs, ds, know), (offer6.ok(b, bs, z, s, fine, fs, ds, know), (offer7.ok(b, bs, z, s, fine, fs, ds, know), (offer8.ok(b, bs, z, s, fine, fs, ds, know), (offer9.ok(b, bs, z, s, fine, fs, ds, know), (offer10.ok(b, bs, z, s, fine, fs, ds, know), (offer11.ok(b, bs, z, s, fine, fs, ds, know), (offer12.ok(b, bs, z, s, fine, fs, ds, know), (offer13.ok(b, bs, z, s, fine, fs, ds, know), (offer14.ok(b, bs, z, s, fine, fs, ds, know), (offer15.ok(b, bs, z, s, fine, fs, ds, know), (offer16.ok(b, bs, z, s, fine, fs, ds, know), (offer17.ok(b, bs, z, s, fine, fs, ds, know), (offer18.ok(b, bs, z, s, fine, fs, ds, know), (offer19.ok(b, bs, z, s, fine, fs, ds, know), (offer20.ok(b, bs, z, s, fine, fs, ds, know), (offer21.ok(b, bs, z, s, fine, fs, ds, know), (offer22.ok(b, bs, z, s, fine, fs, ds, know), (offer23.ok(b, bs, z, s, fine, fs, ds, know), Unit{}))))))))))))))))))))))))
