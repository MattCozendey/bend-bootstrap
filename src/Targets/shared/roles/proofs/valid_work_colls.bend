# roles: the collections of the helper are valid code
# ===================================================
#
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../worker.bend as Wo
import ../message.bend as Ms
import ../cut.bend as Cu
import ../slots.bend as Ss
import ../collect.bend as Co
import ../commands.bend as Cm
import ./valid_need.bend as N
import ./valid_fine.bend as F
import ./valid_big.bend as Bg
import ./valid_work_funs.bend as M

def Rows(+b: Nat) -> N.Sigs():
  [N.Sig{13n, 1n, 1n}, N.Sig{9n, 3n, 0n}, N.Sig{92n, 4n, 5n}, N.Sig{Wo.Code.finish(Wo.Code.base(Wo.Code.alloc(b))), 1n, 14n}]

def Coll(+b: Nat, s: Ss.Slots, n: Nat) -> Nt.Fun:
  Co.Fun.collect(Wo.Code.alloc(b), s, Wo.Collect.room, c => Wo.Collect.first(c), a => n => x => Wo.Collect.then(a, n, x), n)

# the number b, as a collection finds it again
def rows.ok(+b: Nat, +fs: N.Funs(), +ds: N.Nats(), know: N.Know(M.Rows(b), fs, ds)) -> N.Know(Rows(b), fs, ds):
  match know:
    case Tuple{+t, many}:
      ((N.got(M.Rows(b), 2n, fs, ds, t), (N.got(M.Rows(b), 1n, fs, ds, t), (N.got(M.Rows(b), 3n, fs, ds, t), ((%Equal.sym(Nat, Nat.sub(b, 0n), b, K.sub.zero(b)) : N.Sig.ok(N.Sig{Nat.add(2n, _), 1n, 14n}, fs, ds); N.got(M.Rows(b), 51n, fs, ds, t)), Unit{})))), many)

def coll0.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 0n), 14n, fs, ds):
  F.one(Coll(b, s, 0n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll1.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 1n), 14n, fs, ds):
  F.one(Coll(b, s, 1n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll2.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 2n), 14n, fs, ds):
  F.one(Coll(b, s, 2n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll3.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 3n), 14n, fs, ds):
  F.one(Coll(b, s, 3n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll4.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 4n), 14n, fs, ds):
  F.one(Coll(b, s, 4n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll5.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 5n), 14n, fs, ds):
  F.one(Coll(b, s, 5n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll6.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 6n), 14n, fs, ds):
  F.one(Coll(b, s, 6n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll7.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 7n), 14n, fs, ds):
  F.one(Coll(b, s, 7n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll8.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 8n), 14n, fs, ds):
  F.one(Coll(b, s, 8n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll9.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 9n), 14n, fs, ds):
  F.one(Coll(b, s, 9n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll10.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 10n), 14n, fs, ds):
  F.one(Coll(b, s, 10n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll11.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 11n), 14n, fs, ds):
  F.one(Coll(b, s, 11n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll12.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 12n), 14n, fs, ds):
  F.one(Coll(b, s, 12n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll13.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 13n), 14n, fs, ds):
  F.one(Coll(b, s, 13n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll14.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 14n), 14n, fs, ds):
  F.one(Coll(b, s, 14n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll15.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 15n), 14n, fs, ds):
  F.one(Coll(b, s, 15n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll16.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 16n), 14n, fs, ds):
  F.one(Coll(b, s, 16n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll17.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 17n), 14n, fs, ds):
  F.one(Coll(b, s, 17n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll18.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 18n), 14n, fs, ds):
  F.one(Coll(b, s, 18n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll19.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 19n), 14n, fs, ds):
  F.one(Coll(b, s, 19n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll20.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 20n), 14n, fs, ds):
  F.one(Coll(b, s, 20n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll21.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 21n), 14n, fs, ds):
  F.one(Coll(b, s, 21n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll22.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 22n), 14n, fs, ds):
  F.one(Coll(b, s, 22n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll23.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 23n), 14n, fs, ds):
  F.one(Coll(b, s, 23n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll24.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 24n), 14n, fs, ds):
  F.one(Coll(b, s, 24n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll25.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 25n), 14n, fs, ds):
  F.one(Coll(b, s, 25n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll26.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 26n), 14n, fs, ds):
  F.one(Coll(b, s, 26n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll27.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 27n), 14n, fs, ds):
  F.one(Coll(b, s, 27n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll28.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 28n), 14n, fs, ds):
  F.one(Coll(b, s, 28n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll29.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 29n), 14n, fs, ds):
  F.one(Coll(b, s, 29n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll30.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 30n), 14n, fs, ds):
  F.one(Coll(b, s, 30n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll31.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 31n), 14n, fs, ds):
  F.one(Coll(b, s, 31n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll32.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 32n), 14n, fs, ds):
  F.one(Coll(b, s, 32n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll33.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 33n), 14n, fs, ds):
  F.one(Coll(b, s, 33n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll34.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 34n), 14n, fs, ds):
  F.one(Coll(b, s, 34n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll35.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 35n), 14n, fs, ds):
  F.one(Coll(b, s, 35n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll36.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 36n), 14n, fs, ds):
  F.one(Coll(b, s, 36n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll37.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 37n), 14n, fs, ds):
  F.one(Coll(b, s, 37n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll38.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 38n), 14n, fs, ds):
  F.one(Coll(b, s, 38n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll39.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 39n), 14n, fs, ds):
  F.one(Coll(b, s, 39n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

def coll40.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(Rows(b), fs, ds)) ->
  N.Is(Coll(b, s, 40n), 14n, fs, ds):
  F.one(Coll(b, s, 40n), 14n, [N.C{0n}, N.C{1n}, N.C{2n}, N.C{1n}, N.J{3n}], Rows(b), fs, ds, know, {==}, {==}, {==}, {==},
    ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.made(), ({==}, ({==}, (Bg.made(), ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (F.values(z, s, fine), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))

# those from the number i of words on
def Colls(n: Nat, +i: Nat, +b: Nat, +s: Ss.Slots, +fs: N.Funs(), +ds: N.Nats()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+m:
      K.P2(N.Is(Coll(b, s, i), 14n, fs, ds), Colls(m, 1n+i, b, s, fs, ds))

def colls.ok(+b: Nat, +z: Rt.Layout, +s: Ss.Slots, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), +know: N.Know(Rows(b), fs, ds)) ->
  Colls(41n, 0n, b, s, fs, ds):
  (coll0.ok(b, z, s, fine, fs, ds, know), (coll1.ok(b, z, s, fine, fs, ds, know), (coll2.ok(b, z, s, fine, fs, ds, know), (coll3.ok(b, z, s, fine, fs, ds, know), (coll4.ok(b, z, s, fine, fs, ds, know), (coll5.ok(b, z, s, fine, fs, ds, know), (coll6.ok(b, z, s, fine, fs, ds, know), (coll7.ok(b, z, s, fine, fs, ds, know), (coll8.ok(b, z, s, fine, fs, ds, know), (coll9.ok(b, z, s, fine, fs, ds, know), (coll10.ok(b, z, s, fine, fs, ds, know), (coll11.ok(b, z, s, fine, fs, ds, know), (coll12.ok(b, z, s, fine, fs, ds, know), (coll13.ok(b, z, s, fine, fs, ds, know), (coll14.ok(b, z, s, fine, fs, ds, know), (coll15.ok(b, z, s, fine, fs, ds, know), (coll16.ok(b, z, s, fine, fs, ds, know), (coll17.ok(b, z, s, fine, fs, ds, know), (coll18.ok(b, z, s, fine, fs, ds, know), (coll19.ok(b, z, s, fine, fs, ds, know), (coll20.ok(b, z, s, fine, fs, ds, know), (coll21.ok(b, z, s, fine, fs, ds, know), (coll22.ok(b, z, s, fine, fs, ds, know), (coll23.ok(b, z, s, fine, fs, ds, know), (coll24.ok(b, z, s, fine, fs, ds, know), (coll25.ok(b, z, s, fine, fs, ds, know), (coll26.ok(b, z, s, fine, fs, ds, know), (coll27.ok(b, z, s, fine, fs, ds, know), (coll28.ok(b, z, s, fine, fs, ds, know), (coll29.ok(b, z, s, fine, fs, ds, know), (coll30.ok(b, z, s, fine, fs, ds, know), (coll31.ok(b, z, s, fine, fs, ds, know), (coll32.ok(b, z, s, fine, fs, ds, know), (coll33.ok(b, z, s, fine, fs, ds, know), (coll34.ok(b, z, s, fine, fs, ds, know), (coll35.ok(b, z, s, fine, fs, ds, know), (coll36.ok(b, z, s, fine, fs, ds, know), (coll37.ok(b, z, s, fine, fs, ds, know), (coll38.ok(b, z, s, fine, fs, ds, know), (coll39.ok(b, z, s, fine, fs, ds, know), (coll40.ok(b, z, s, fine, fs, ds, know), Unit{})))))))))))))))))))))))))))))))))))))))))
