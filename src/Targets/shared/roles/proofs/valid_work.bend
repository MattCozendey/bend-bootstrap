# roles: the program of the helper is valid
# =========================================
#
# FACT prog: the program that a helper is built to is valid, so a linker takes it. It rests on the ordinary law for the program with a block
# for each frame that can wait (valid_hook.bend); the functions of the role are in valid_work_funs, _colls, _rt and valid_part.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../block.bend as Bl
import ../codec.bend as Cd
import ../collect.bend as Co
import ../commands.bend as Cm
import ../cut.bend as Cu
import ../message.bend as Ms
import ../names.bend as Nm
import ../slots.bend as Ss
import ../worker.bend as Wo
import ../../../Pair/tuning.bend as Tu
import ./names_some.bend as So
import ./names_spec.bend as Ns
import ./valid_block_spec.bend as Bs
import ./valid_blocks.bend as Bk
import ./valid_base.bend as Ba
import ./valid_runs.bend as Vr
import ./valid_deep.bend as D
import ./valid_fine.bend as F
import ./valid_grow.bend as G
import ./valid_hook.bend as H
import ./valid_need.bend as N
import ./valid_part.bend as Pa
import ./valid_role.bend as R
import ./valid_sub.bend as S
import ./valid_work_funs.bend as M
import ./valid_work_rt.bend as T

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Parts() -> Data:
  List<&2, Nt.Part>

def Ps() -> Data:
  List<&2, Wo.Part>

# The functions of the helper
# ---------------------------

def Blocks(+b: Nat, +ns: Nm.Names) -> Funs():
  Bl.Block.funs(Wo.Code.block(b), ns, Wo.Read.call(b))

def Gl(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +qs: Ps()) -> Funs():
  Wo.Role.funs(b, y, ns, qs)

# their bounds
def Fix() -> Nats():
  [1n, 14n, 14n, 14n, 2n, 2n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 0n, 0n, 3n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 6n]

def Last(+b: Nat, +ns: Nm.Names) -> Nats():
  Bs.Block.depths(ns, Wo.Code.block(b))

def Es(+b: Nat, +ns: Nm.Names) -> Nats():
  R.Join(Fix(), Last(b, ns))

def es.small(+b: Nat, +ns: Nm.Names) -> D.Smalls(Es(b, ns)):
  Ba.smalls.app(Fix(), Last(b, ns), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), Bk.blocks.small(Wo.Code.block(b), ns))

def pairs(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +qs: Ps()) -> D.Pairs(Gl(b, y, ns, qs), Es(b, ns)):
  Bk.blocks.pairs(Wo.Code.block(b), ns, Wo.Read.call(b))

# their numbers
def numbers(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +qs: Ps()) -> R.Numbers(Gl(b, y, ns, qs), b):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Bk.blocks.numbers(Wo.Code.block(b), ns, Wo.Read.call(b))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

# What a function goes on with
# ----------------------------

def block.at60(+b: Nat, +y: Rt.Layout, ns: Nm.Names, +qs: Ps()) -> V.T(R.Starts(G.Drop(60n, Gl(b, y, ns, qs)), 5n)):
  match ns:
    case Nm.Names{+k, +g, +ks, +us}:
      {==}

def deep.at60(+b: Nat, ns: Nm.Names) -> {List.get(&2, Nat, Es(b, ns), 60n) == Some{2n} : Maybe<&2, Nat>}:
  match ns:
    case Nm.Names{+k, +g, +ks, +us}:
      {==}

def block.at64(+b: Nat, +y: Rt.Layout, ns: Nm.Names, +qs: Ps()) -> V.T(R.Starts(G.Drop(64n, Gl(b, y, ns, qs)), 4n)):
  match ns:
    case Nm.Names{+k, +g, +ks, +us}:
      {==}

def deep.at64(+b: Nat, ns: Nm.Names) -> {List.get(&2, Nat, Es(b, ns), 64n) == Some{2n} : Maybe<&2, Nat>}:
  match ns:
    case Nm.Names{+k, +g, +ks, +us}:
      {==}

def mine.at(+rs: Funs(), +ss: Funs(), +hs: Parts(), +y: Rt.Layout, +ns: Nm.Names, +qs: Ps(), +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Gl(b, y, ns, qs)), +j: Nat, +m: Nat, +e: Nat,
  h: V.T(R.Starts(G.Drop(j, Gl(b, y, ns, qs)), m)), g: {List.get(&2, Nat, Es(b, ns), j) == Some{e} : Maybe<&2, Nat>}) -> N.Sig.ok(N.Sig{Nat.add(j, b), m, e}, Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns))):
  %Equal.sym(Nat, b, Ba.At(ss), eb) : N.Sig.ok(N.Sig{Nat.add(j, _), m, e}, Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns)))
  Ba.row(rs, ss, Gl(b, y, ns, qs), hs, Es(b, ns), l, n, es.small(b, ns), j, m, e, h, g)

def Mine(+b: Nat) -> N.Sigs():
  [N.Sig{b, 2n, 1n}, N.Sig{Nat.add(1n, b), 0n, 14n}, N.Sig{Nat.add(2n, b), 1n, 14n}, N.Sig{Nat.add(3n, b), 2n, 14n}, N.Sig{Nat.add(4n, b), 2n, 2n}, N.Sig{Nat.add(5n, b), 1n, 2n}, N.Sig{Nat.add(6n, b), 6n, 14n}, N.Sig{Nat.add(7n, b), 1n, 14n}, N.Sig{Nat.add(8n, b), 1n, 14n}, N.Sig{Nat.add(9n, b), 1n, 14n}, N.Sig{Nat.add(10n, b), 1n, 14n}, N.Sig{Nat.add(11n, b), 1n, 14n}, N.Sig{Nat.add(12n, b), 1n, 14n}, N.Sig{Nat.add(13n, b), 1n, 14n}, N.Sig{Nat.add(14n, b), 1n, 14n}, N.Sig{Nat.add(15n, b), 1n, 14n}, N.Sig{Nat.add(16n, b), 1n, 14n}, N.Sig{Nat.add(17n, b), 1n, 14n}, N.Sig{Nat.add(18n, b), 1n, 14n}, N.Sig{Nat.add(19n, b), 1n, 14n}, N.Sig{Nat.add(20n, b), 1n, 14n}, N.Sig{Nat.add(21n, b), 1n, 14n}, N.Sig{Nat.add(22n, b), 1n, 14n}, N.Sig{Nat.add(23n, b), 1n, 14n}, N.Sig{Nat.add(24n, b), 1n, 14n}, N.Sig{Nat.add(25n, b), 1n, 14n}, N.Sig{Nat.add(26n, b), 1n, 14n}, N.Sig{Nat.add(27n, b), 1n, 14n}, N.Sig{Nat.add(28n, b), 1n, 14n}, N.Sig{Nat.add(29n, b), 1n, 14n}, N.Sig{Nat.add(30n, b), 1n, 14n}, N.Sig{Nat.add(31n, b), 1n, 14n}, N.Sig{Nat.add(32n, b), 1n, 14n}, N.Sig{Nat.add(33n, b), 1n, 14n}, N.Sig{Nat.add(34n, b), 1n, 14n}, N.Sig{Nat.add(35n, b), 1n, 14n}, N.Sig{Nat.add(36n, b), 1n, 14n}, N.Sig{Nat.add(37n, b), 1n, 14n}, N.Sig{Nat.add(38n, b), 1n, 14n}, N.Sig{Nat.add(39n, b), 1n, 14n}, N.Sig{Nat.add(40n, b), 1n, 14n}, N.Sig{Nat.add(41n, b), 1n, 14n}, N.Sig{Nat.add(42n, b), 1n, 14n}, N.Sig{Nat.add(43n, b), 1n, 14n}, N.Sig{Nat.add(44n, b), 1n, 14n}, N.Sig{Nat.add(45n, b), 1n, 14n}, N.Sig{Nat.add(46n, b), 1n, 14n}, N.Sig{Nat.add(47n, b), 1n, 14n}, N.Sig{Nat.add(48n, b), 4n, 0n}, N.Sig{Nat.add(49n, b), 3n, 0n}, N.Sig{Nat.add(50n, b), 4n, 3n}, N.Sig{Nat.add(51n, b), 5n, 1n}, N.Sig{Nat.add(52n, b), 3n, 1n}, N.Sig{Nat.add(53n, b), 3n, 0n}, N.Sig{Nat.add(54n, b), 1n, 0n}, N.Sig{Nat.add(55n, b), 0n, 0n}, N.Sig{Nat.add(56n, b), 4n, 1n}, N.Sig{Nat.add(57n, b), 3n, 0n}, N.Sig{Nat.add(58n, b), 4n, 1n}, N.Sig{Nat.add(59n, b), 1n, 6n}, N.Sig{Nat.add(60n, b), 5n, 2n}, N.Sig{Nat.add(64n, b), 4n, 2n}, N.Def{Cu.Hook.fn(), 2n}]

# hook: the program has the function of the hook
def mine(+rs: Funs(), +ss: Funs(), +hs: Parts(), +y: Rt.Layout, +ns: Nm.Names, +qs: Ps(), +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Gl(b, y, ns, qs)), +hook: N.Sig.ok(N.Def{Cu.Hook.fn(), 2n}, Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns)))) -> N.Sigs.ok(Mine(b), Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns))):
  (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 0n, 2n, 1n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 1n, 0n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 2n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 3n, 2n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 4n, 2n, 2n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 5n, 1n, 2n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 6n, 6n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 7n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 8n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 9n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 10n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 11n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 12n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 13n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 14n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 15n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 16n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 17n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 18n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 19n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 20n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 21n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 22n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 23n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 24n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 25n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 26n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 27n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 28n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 29n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 30n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 31n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 32n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 33n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 34n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 35n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 36n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 37n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 38n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 39n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 40n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 41n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 42n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 43n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 44n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 45n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 46n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 47n, 1n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 48n, 4n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 49n, 3n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 50n, 4n, 3n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 51n, 5n, 1n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 52n, 3n, 1n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 53n, 3n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 54n, 1n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 55n, 0n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 56n, 4n, 1n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 57n, 3n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 58n, 4n, 1n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 59n, 1n, 6n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 60n, 5n, 2n, block.at60(b, y, ns, qs), deep.at60(b, ns)), (mine.at(rs, ss, hs, y, ns, qs, b, eb, l, n, 64n, 4n, 2n, block.at64(b, y, ns, qs), deep.at64(b, ns)), (hook, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def know(+rs: Funs(), +ss: Funs(), +hs: Parts(), +y: Rt.Layout, +ns: Nm.Names, +qs: Ps(), +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Gl(b, y, ns, qs)), +low: N.Know(Ba.Low(), Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns))), hook: N.Sig.ok(N.Def{Cu.Hook.fn(), 2n}, Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns)))) ->
  N.Know(M.Rows(b), Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns))):
  match low:
    case Tuple{+lo, +many}:
      (N.sigs.app(Ba.Low(), Mine(b), Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns)), lo, mine(rs, ss, hs, y, ns, qs, b, eb, l, n, hook)), many)

# The functions of the role are valid
# -----------------------------------

def snd(-A: Data, -B: Data, h: K.P2(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

# the code for the word of an offer, in its place in the reader
def offer.ok(+b: Nat, +w: Funs(), +d: Nats(), +know: N.Know(M.Rows(b), w, d)) -> V.T(Nt.Ins.is_valid(Wo.Read.call(b), 7n, w, d, 2n)):
  +f = Rt.Def(0n, 7n, Wo.Read.call(b))
  snd(V.T(Nat.is_lt(7n, Nt.Fun.limit())), V.T(Nt.Ins.is_valid(Wo.Read.call(b), 7n, w, d, 2n)), F.one(f, 2n, [N.C{49n}], M.Rows(b), w, d, know, {==}, {==}, {==}, {==}, ({==}, ({==}, Unit{}))))

def last.at(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +qs: Ps()) -> {G.Drop(60n, Gl(b, y, ns, qs)) == R.Cat(Blocks(b, ns), Nil{}) : Funs()}:
  Equal.sym(Funs(), R.Cat(Blocks(b, ns), Nil{}), Blocks(b, ns), K.app.nil(Nt.Fun, Blocks(b, ns)))

# the bound of the reader
def read.deep(+b: Nat, ns: Nm.Names, +d: Nats(), h: Bs.Depths.at(Bs.Block.depths(ns, b), b, d)) -> {Nt.Fn.depth(Nt.Fn.rt{4n+b}, d) == 2n : Nat}:
  match ns h:
    case Nm.Names{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}:
      e

def bounds(+ss: Funs(), +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +ns: Nm.Names) -> Bs.Depths.at(Es(b, ns), b, R.Deep(ss, Es(b, ns))):
  %Equal.sym(Nat, b, Ba.At(ss), eb) : Bs.Depths.at(Es(b, ns), _, R.Deep(ss, Es(b, ns)))
  R.bounds.at(ss, Es(b, ns), es.small(b, ns))

def role.ok(+rs: Funs(), +ss: Funs(), +hs: Parts(), +y: Rt.Layout, +ns: Nm.Names, +qs: Ps(), +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Gl(b, y, ns, qs)), +fine: F.Fine(Ss.Layout.role(y), Ss.Slots.of(y)), +some: Gc.Le(1n, Ns.Names.count(ns)),
  +know: N.Know(M.Rows(b), Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns))), part: N.Is(Rt.Def(Wo.Code.part(b), 2n, Wo.Parts.tests(24n, 1, qs)), 1n, Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns)))) -> N.Are(Gl(b, y, ns, qs), Es(b, ns), Ba.All(rs, ss, Gl(b, y, ns, qs), hs), R.Deep(ss, Es(b, ns))):
  +w = Ba.All(rs, ss, Gl(b, y, ns, qs), hs)
  +d = R.Deep(ss, Es(b, ns))
  +z = Ss.Layout.role(y)
  +s = Ss.Slots.of(y)
  +bs = Blocks(b, ns)
  +xs = Last(b, ns)
  +cs = Cd.Codec.funs(Wo.Code.codec(b))
  +rs1 = Wo.Funs.resume(Wo.Words.most(), b, 0n)
  +mid = {R.Cat(Cm.Commands.funs(Cm.Ways{Wo.Code.values(b), Wo.Code.codec(b), Wo.Code.block(b), Wo.Code.slots(b), s}), R.Cat(Ss.Slots.funs(Wo.Code.slots(b), s), R.Cat(Ms.Message.funs(Wo.Code.tell(b), Wo.Code.codec(b)), Co.Collect.funs(Wo.Code.alloc(b), y)))) : Funs()}
  +lb = {Ba.seg(rs, ss, Gl(b, y, ns, qs), hs, l, n, 60n, bs, Nil{}, last.at(b, y, ns, qs), (%eb : R.Numbers(bs, Nat.add(60n, _)); Bk.blocks.numbers(Wo.Code.block(b), ns, Wo.Read.call(b)))) : Gc.Funs.in(bs, w)}
  +lc = {Ba.seg(rs, ss, Gl(b, y, ns, qs), hs, l, n, 48n, cs, R.Cat(mid, bs), {==}, (%eb : R.Numbers(cs, Nat.add(48n, _)); Bk.codec.numbers(Wo.Code.codec(b)))) : Gc.Funs.in(cs, w)}
  +all = {bounds(ss, b, eb, ns) : Bs.Depths.at(Es(b, ns), b, d)}
  +db = {R.after(Fix(), xs, b, d, all) : Bs.Depths.at(xs, Wo.Code.block(b), d)}
  +dc = {R.before([0n, 0n], R.Join([3n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 6n], xs), Wo.Code.codec(b), d, R.after([1n, 14n, 14n, 14n, 2n, 2n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n], R.Join([0n, 0n], R.Join([3n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 6n], xs)), b, d, all)) : Bs.Depths.at([0n, 0n], Wo.Code.codec(b), d)}
  +of = {(%Equal.sym(Nat, Nt.Fn.depth(Nt.Fn.rt{4n+Wo.Code.block(b)}, d), 2n, read.deep(Wo.Code.block(b), ns, d, db)) : V.T(Nt.Ins.is_valid(Wo.Read.call(b), 7n, w, d, _)); offer.ok(b, w, d, know)) : V.T(Nt.Ins.is_valid(Wo.Read.call(b), 7n, w, d, Nt.Fn.depth(Nt.Fn.rt{Bl.Code.read(Wo.Code.block(b))}, d)))}
  +bk = {Bk.blocks.are(Wo.Code.block(b), ns, Wo.Read.call(b), some, w, d, lb, db, of) : N.Are(bs, xs, w, d)}
  (part, (M.next.ok(b, z, s, fine, w, d, know), (M.finish.ok(b, z, s, fine, w, d, know), (M.commands.ok(b, z, s, fine, w, d, know), (M.submit.ok(b, z, s, fine, w, d, know), (M.cancel.ok(b, z, s, fine, w, d, know), (M.pack.ok(b, z, s, fine, w, d, know), N.are.app(rs1, M.Resume.ends(Wo.Words.most()), R.Cat(cs, R.Cat(mid, bs)), R.Join([0n, 0n], R.Join([3n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 6n], xs)), w, d, M.resumes.ok(b, w, d, know),
    N.are.app(cs, [0n, 0n], R.Cat(mid, bs), R.Join([3n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 6n], xs), w, d, Bk.codec.are(Wo.Code.codec(b), w, d, lc, dc),
      (M.handle.ok(b, z, s, fine, w, d, know), (M.kids.ok(b, z, s, fine, w, d, know), (M.evict.ok(b, z, s, fine, w, d, know), (M.put.ok(b, z, s, fine, w, d, know), (M.free.ok(b, z, s, fine, w, d, know), (M.trim.ok(b, z, s, fine, w, d, know), (M.tell.ok(b, z, s, fine, w, d, know), (M.size.ok(b, z, s, fine, w, d, know), (M.fields.ok(b, z, s, fine, w, d, know), (M.alloc.ok(b, z, s, fine, w, d, know), bk)))))))))))))))))))

# The program
# -----------

def Qs(+ps: List<&2, Fs.Part>, +ns: Nm.Names) -> Ps():
  Wo.Cuts.parts(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), ns)

def Hs(~limits: Cfg.Limits, +ps: List<&2, Fs.Part>, +b: Nat) -> Parts():
  Cu.Homes.role(Cu.Parts.funs(~limits, ps), Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.call{})), Wo.Fun.reply(b, Tu.pays()))

def code(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

# r: the runtime of the ordinary program, for the layout of the role
def left(~limits: Cfg.Limits, +r: Funs(), +rs: Funs(), +ss: Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +y: Rt.Layout, +ns: Nm.Names, +fine: F.Fine(Ss.Layout.role(y), Ss.Slots.of(y)), +some: Gc.Le(1n, Ns.Names.count(ns)), +g: R.Good(R.Cat(r, ss), H.Was(~limits, ps, Cu.End.call{})),
  run: @+w: Funs() -> @+d: Nats() -> N.Know(M.Rows(b), w, d) -> N.Are(r, R.First(), w, d) -> N.Are(rs, R.First(), w, d),
  h: Ba.Given(r, rs, ss, Gl(b, y, ns, Qs(ps, ns)), H.Was(~limits, ps, Cu.End.call{}), Hs(~limits, ps, b), Ba.All(rs, ss, Gl(b, y, ns, Qs(ps, ns)), Hs(~limits, ps, b)), R.Deep(ss, Es(b, ns)))) ->
  Ba.Left(rs, Gl(b, y, ns, Qs(ps, ns)), Es(b, ns), Hs(~limits, ps, b), Ba.All(rs, ss, Gl(b, y, ns, Qs(ps, ns)), Hs(~limits, ps, b)), R.Deep(ss, Es(b, ns))):
  match h:
    case Tuple{+n, Tuple{+l, Tuple{+low, Tuple{+sub, Tuple{+old, Tuple{+ap, _}}}}}}:
      +hs = Hs(~limits, ps, b)
      +qs = Qs(ps, ns)
      +w = Ba.All(rs, ss, Gl(b, y, ns, qs), hs)
      +d = R.Deep(ss, Es(b, ns))
      +zs = R.More(ss, Es(b, ns))
      +e = {Cu.End.call{} : Cu.End}
      +was = H.Was(~limits, ps, e)
      +ow = Ba.Old(r, ss, was)
      +f = Wo.Fun.reply(b, Tu.pays())
      +hk = {(G.skip(R.New(rs, ss, Gl(b, y, ns, qs)), Nt.Parts.funs(hs), Cu.Hook.fn(), 2n, Nt.Home.rt{}, 0n, n, {==}, H.in.hook(Cu.Parts.funs(~limits, ps), Sl.Blocks.sel(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e))), 2n, code(f), ap)), {==}) : N.Sig.ok(N.Def{Cu.Hook.fn(), 2n}, w, d)}
      +kn = {know(rs, ss, hs, y, ns, qs, b, eb, l, n, low, hk) : N.Know(M.Rows(b), w, d)}
      +ea = {R.each.of(was, ow, V.Depths(), R.stay.homes(r, ss, was, g)) : R.Each(was, ow, V.Depths())}
      (run(w, d, kn, old), (role.ok(rs, ss, hs, y, ns, qs, b, eb, l, n, fine, some, kn, Pa.part.ok(b, Cu.Parts.cuts(ps, 0n, e), ns, w, d, Pa.few.parts(ps, 0n, e))),
        R.each.all(hs, w, d, H.each(~limits, Cu.Parts.funs(~limits, ps), ps, e, f, ow, w, V.Depths(), zs, sub, M.reply.ok(b, Ss.Layout.role(y), Ss.Slots.of(y), fine, w, d, kn), ea,
          R.each.sub(Cu.Parts.funs(~limits, ps), ow, w, V.Depths(), zs, sub, R.each.fst(Cu.Parts.funs(~limits, ps), H.Hooked(ps, e), ow, V.Depths(), ea))))))

def Valid(~memory: Rt.Layout, src: Rup.Source, ds: Nats()) -> Data:
  {Nt.Program.is_valid(Rup.Source.program(~memory, src), ds) == True{} : Bool}

# the helper, as Prog.worker makes it
def Source(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names) -> Rup.Source:
  Wo.Worker.of(~memory, ss, Hs(~limits, ps, b), Cu.Parts.cuts(ps, 0n, Cu.End.call{}), b, ns)

# its three parts, for the kernel: it must not open the test of a whole program to see that the two are one
def source.parts(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names) -> {Rup.Source{T.Funs(b, memory), R.Cat(ss, Gl(b, memory, ns, Qs(ps, ns))), Hs(~limits, ps, b)} == Source(~memory, ~limits, ss, ps, b, ns) : Rup.Source}:
  {==}

def made(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +fine: F.Fine(Ss.Layout.role(memory), Ss.Slots.of(memory)), +ps: List<&2, Fs.Part>, +g: H.Law(~limits, Ss.Layout.role(memory), Fs.Prog{st, ps}, Cu.End.call{}),
  +ns: Nm.Names, +some: Gc.Le(1n, Ns.Names.count(ns))) -> Valid(~memory, Source(~memory, ~limits, Sl.Home.funs(~limits, st), ps, Ba.At(Sl.Home.funs(~limits, st)), ns), R.Deep(Sl.Home.funs(~limits, st), Es(Ba.At(Sl.Home.funs(~limits, st)), ns))):
  +ss = Sl.Home.funs(~limits, st)
  +b = Ba.At(ss)
  +r = Rt.Runtime.funs.of(Ss.Layout.role(memory))
  +qs = Qs(ps, ns)
  %source.parts(~memory, ~limits, ss, ps, b, ns) : Valid(~memory, _, R.Deep(ss, Es(b, ns)))
  Ba.core(~memory, r, T.Funs(b, memory), ss, Gl(b, memory, ns, qs), Es(b, ns), H.Was(~limits, ps, Cu.End.call{}), Hs(~limits, ps, b), {==}, {==}, {==}, T.same(b, memory), Vr.runs(r, T.Funs(b, memory), R.Deep(ss, Es(b, ns)), T.same(b, memory), Vr.plain(Ss.Layout.role(memory), ss, Es(b, ns))), numbers(b, memory, ns, qs), pairs(b, memory, ns, qs), es.small(b, ns), g,
    H.grown(~limits, Cu.Parts.funs(~limits, ps), ps, Cu.End.call{}, Wo.Fun.reply(b, Tu.pays()), {==}, R.grown.refl(Cu.Parts.funs(~limits, ps))),
    left(~limits, r, T.Funs(b, memory), ss, ps, b, {==}, memory, ns, fine, some, g, w => d => k => o => T.ok(b, memory, fine, w, d, k, o)))

# the bounds of the functions of the helper of p
def Depths(~limits: Cfg.Limits, p: Fs.Prog) -> Nats():
  match p:
    case Fs.Prog{+st, +ps}:
      +ss = Sl.Home.funs(~limits, st)
      R.Deep(ss, Es(Ba.At(ss), Nm.Prog.names(Fs.Prog{st, ps})))

def with(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names, few: Bool, +src: Rup.Source, +ds: Nats(), h: Valid(~memory, Source(~memory, ~limits, ss, ps, b, ns), ds), e: {Wo.Worker.with(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, few) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Valid(~memory, src, ds):
  match few e:
    case True{} e:
      +a = Source(~memory, ~limits, ss, ps, b, ns)
      %Equal.cong(Maybe<&2, Rup.Source>, Rup.Source, r => Maybe.default(&2, Rup.Source, r, a), Some{a}, Some{src}, e) : Valid(~memory, _, ds)
      h
    case False{} e:
      K.none.some(Rup.Source, Valid(~memory, src, ds), src, e)

# p comes first, since the kernel evaluates all numbers in the type of a first parameter
# FACT: a program that has a helper has a valid one. g: the ordinary law (valid_roles.bend)
def prog(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +fine: F.Fine(Ss.Layout.role(memory), Ss.Slots.of(memory)), +g: H.Law(~limits, Ss.Layout.role(memory), p, Cu.End.call{}),
  +src: Rup.Source, e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) -> Valid(~memory, src, Depths(~limits, p)):
  match p g e:
    case Fs.Prog{+st, +ps} +g e:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      with(~memory, ~limits, ss, ps, Ba.At(ss), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, R.Deep(ss, Es(Ba.At(ss), ns)), made(~memory, ~limits, st, fine, ps, g, ns, So.prog(Fs.Prog{st, ps})), e)
