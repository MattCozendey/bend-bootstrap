# roles: the program of the main is valid
# =======================================
#
# FACT prog: the program that a main is built to is valid, so a linker takes it. It rests on the ordinary law for the program with a block for
# each frame that can wait (valid_hook.bend); the functions of the role are in valid_main_funs, _offers, _colls and _rt.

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
import ../cut.bend as Cu
import ../main.bend as Ma
import ../../../Pair/tuning.bend as Tu
import ../names.bend as Nm
import ../slots.bend as Ss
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
import ./valid_main_funs.bend as M
import ./valid_main_homes.bend as Mh
import ./valid_main_offers.bend as O
import ./valid_main_rt.bend as T
import ./valid_need.bend as N
import ./valid_role.bend as R
import ./valid_site.bend as Si
import ./valid_sub.bend as S

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Parts() -> Data:
  List<&2, Nt.Part>

# The functions of the main
# -------------------------

def Blocks(+b: Nat, +ns: Nm.Names) -> Funs():
  Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())

def Size(+b: Nat, +ns: Nm.Names) -> Nat:
  R.Len(Blocks(b, ns))

def Offs(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> Funs():
  Ma.Funs.offers(Ma.Args.most(), b, Size(b, ns), Ss.Layout.role(y), Tu.pays())

def Gl(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> Funs():
  Ma.Role.funs(b, Ss.Layout.role(y), Tu.pays(), Ss.Slots.of(y), Co.Collect.funs(Ma.Code.collect(b), y), Blocks(b, ns))

# their bounds
def Fix() -> Nats():
  [14n, 14n, 0n, 0n, 14n, 14n, 14n, 0n, 0n, 0n, 6n, 3n, 1n, 1n, 0n, 0n]

def Last(+b: Nat, +ns: Nm.Names) -> Nats():
  R.Join(Bs.Block.depths(ns, Ma.Code.block(b)), O.Offers.ends(Ma.Args.most()))

def Es(+b: Nat, +ns: Nm.Names) -> Nats():
  R.Join(Fix(), Last(b, ns))

def es.small(+b: Nat, +ns: Nm.Names) -> D.Smalls(Es(b, ns)):
  Ba.smalls.app(Fix(), Last(b, ns), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))), Ba.smalls.app(Bs.Block.depths(ns, Ma.Code.block(b)), O.Offers.ends(Ma.Args.most()), Bk.blocks.small(Ma.Code.block(b), ns), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))

def pairs(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> D.Pairs(Gl(b, y, ns), Es(b, ns)):
  Ba.pairs.app(Blocks(b, ns), Bs.Block.depths(ns, Ma.Code.block(b)), Offs(b, y, ns), O.Offers.ends(Ma.Args.most()), Bk.blocks.pairs(Ma.Code.block(b), ns, Bl.No()), Unit{})

# their numbers
def offers.numbers(+b: Nat, +n: Nat, +z: Rt.Layout) -> R.Numbers(Ma.Funs.offers(Ma.Args.most(), b, n, z, Tu.pays()), Nat.add(n, Ma.Code.block(b))):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))

def numbers(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> R.Numbers(Gl(b, y, ns), b):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, R.numbers.app(Blocks(b, ns), Offs(b, y, ns), Ma.Code.block(b), Bk.blocks.numbers(Ma.Code.block(b), ns, Bl.No()), offers.numbers(b, Size(b, ns), Ss.Layout.role(y)))))))))))))))))))

# What a function goes on with
# ----------------------------

def block.at16(+b: Nat, +y: Rt.Layout, ns: Nm.Names) -> V.T(R.Starts(G.Drop(16n, Gl(b, y, ns)), 5n)):
  match ns:
    case Nm.Names{+k, +g, +ks, +us}:
      {==}

def deep.at16(+b: Nat, ns: Nm.Names) -> {List.get(&2, Nat, Es(b, ns), 16n) == Some{2n} : Maybe<&2, Nat>}:
  match ns:
    case Nm.Names{+k, +g, +ks, +us}:
      {==}

def block.at20(+b: Nat, +y: Rt.Layout, ns: Nm.Names) -> V.T(R.Starts(G.Drop(20n, Gl(b, y, ns)), 4n)):
  match ns:
    case Nm.Names{+k, +g, +ks, +us}:
      {==}

def deep.at20(+b: Nat, ns: Nm.Names) -> {List.get(&2, Nat, Es(b, ns), 20n) == Some{2n} : Maybe<&2, Nat>}:
  match ns:
    case Nm.Names{+k, +g, +ks, +us}:
      {==}

def mine.at(+rs: Funs(), +ss: Funs(), +hs: Parts(), +y: Rt.Layout, +ns: Nm.Names, +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Gl(b, y, ns)), +j: Nat, +m: Nat, +e: Nat,
  h: V.T(R.Starts(G.Drop(j, Gl(b, y, ns)), m)), g: {List.get(&2, Nat, Es(b, ns), j) == Some{e} : Maybe<&2, Nat>}) -> N.Sig.ok(N.Sig{Nat.add(j, b), m, e}, Ba.All(rs, ss, Gl(b, y, ns), hs), R.Deep(ss, Es(b, ns))):
  %Equal.sym(Nat, b, Ba.At(ss), eb) : N.Sig.ok(N.Sig{Nat.add(j, _), m, e}, Ba.All(rs, ss, Gl(b, y, ns), hs), R.Deep(ss, Es(b, ns)))
  Ba.row(rs, ss, Gl(b, y, ns), hs, Es(b, ns), l, n, es.small(b, ns), j, m, e, h, g)

def Mine(+b: Nat) -> N.Sigs():
  [N.Sig{b, 2n, 14n}, N.Sig{Nat.add(1n, b), 0n, 14n}, N.Sig{Nat.add(2n, b), 4n, 0n}, N.Sig{Nat.add(3n, b), 5n, 0n}, N.Sig{Nat.add(4n, b), 2n, 14n}, N.Sig{Nat.add(5n, b), 3n, 14n}, N.Sig{Nat.add(6n, b), 2n, 14n}, N.Sig{Nat.add(7n, b), 3n, 0n}, N.Sig{Nat.add(8n, b), 1n, 0n}, N.Sig{Nat.add(9n, b), 0n, 0n}, N.Sig{Nat.add(10n, b), 1n, 6n}, N.Sig{Nat.add(11n, b), 4n, 3n}, N.Sig{Nat.add(12n, b), 5n, 1n}, N.Sig{Nat.add(13n, b), 3n, 1n}, N.Sig{Nat.add(14n, b), 4n, 0n}, N.Sig{Nat.add(15n, b), 3n, 0n}, N.Sig{Nat.add(16n, b), 5n, 2n}, N.Sig{Nat.add(20n, b), 4n, 2n}]

def mine(+rs: Funs(), +ss: Funs(), +hs: Parts(), +y: Rt.Layout, +ns: Nm.Names, +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Gl(b, y, ns))) -> N.Sigs.ok(Mine(b), Ba.All(rs, ss, Gl(b, y, ns), hs), R.Deep(ss, Es(b, ns))):
  (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 0n, 2n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 1n, 0n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 2n, 4n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 3n, 5n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 4n, 2n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 5n, 3n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 6n, 2n, 14n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 7n, 3n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 8n, 1n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 9n, 0n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 10n, 1n, 6n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 11n, 4n, 3n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 12n, 5n, 1n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 13n, 3n, 1n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 14n, 4n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 15n, 3n, 0n, {==}, {==}), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 16n, 5n, 2n, block.at16(b, y, ns), deep.at16(b, ns)), (mine.at(rs, ss, hs, y, ns, b, eb, l, n, 20n, 4n, 2n, block.at20(b, y, ns), deep.at20(b, ns)), Unit{}))))))))))))))))))

def know(+rs: Funs(), +ss: Funs(), +hs: Parts(), +y: Rt.Layout, +ns: Nm.Names, +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Gl(b, y, ns)), +low: N.Know(Ba.Low(), Ba.All(rs, ss, Gl(b, y, ns), hs), R.Deep(ss, Es(b, ns)))) ->
  N.Know(M.Rows(b), Ba.All(rs, ss, Gl(b, y, ns), hs), R.Deep(ss, Es(b, ns))):
  match low:
    case Tuple{+lo, +many}:
      (N.sigs.app(Ba.Low(), Mine(b), Ba.All(rs, ss, Gl(b, y, ns), hs), R.Deep(ss, Es(b, ns)), lo, mine(rs, ss, hs, y, ns, b, eb, l, n)), many)

# the offers, as the sites ask for them
def one.name(f: Nt.Fun) -> Nt.Fn:
  match f:
    case Nt.Fun{g, _, _}:
      g

def one.words(f: Nt.Fun) -> Nat:
  match f:
    case Nt.Fun{_, n, _}:
      n

def one.in(f: Nt.Fun, +fs: Funs(), h: Gc.Funs.in([f], fs)) -> S.In(fs, one.name(f), one.words(f)):
  match f h:
    case Nt.Fun{+g, +n, +c} Tuple{e, _}:
      G.is.found(fs, g, g, n, c, e)

def in.with(+rest: Funs(), +ys: Funs(), +fs: Funs(), +g: Nt.Fn, +n: Nat, +c: Nt.Ins, e: {Nt.Fun.find(fs, g) == Some{Nt.Fun{g, n, c}} : Maybe<&2, Nt.Fun>}, h: K.P2(Gc.Funs.in(rest, fs), Gc.Funs.in(ys, fs))) -> K.P2(Gc.Funs.in(Con{Nt.Fun{g, n, c}, rest}, fs), Gc.Funs.in(ys, fs)):
  match h:
    case Tuple{a, b}:
      ((e, a), b)

def in.split(xs: Funs(), +ys: Funs(), +fs: Funs(), h: Gc.Funs.in(R.Cat(xs, ys), fs)) -> K.P2(Gc.Funs.in(xs, fs), Gc.Funs.in(ys, fs)):
  match xs h:
    case Nil{} h:
      (Unit{}, h)
    case Con{Nt.Fun{+g, +n, +c}, +rest} Tuple{e, h}:
      in.with(rest, ys, fs, g, n, c, e, in.split(rest, ys, fs, h))

def offers.with(+m: Nat, +b: Nat, +bs: Nat, +z: Rt.Layout, +fs: Funs(), h: K.P2(Gc.Funs.in(Ma.Funs.offers(m, b, bs, z, Tu.pays()), fs), Gc.Funs.in([Ma.Fun.offer(b, bs, z, Tu.pays(), m)], fs)), f: Gc.Funs.in(Ma.Funs.offers(m, b, bs, z, Tu.pays()), fs) -> Si.Offers(m, b, bs, fs)) -> Si.Offers(1n+m, b, bs, fs):
  match h:
    case Tuple{a, c}:
      (one.in(Ma.Fun.offer(b, bs, z, Tu.pays(), m), fs, c), f(a))

def offers.in(k: Nat, +b: Nat, +bs: Nat, +z: Rt.Layout, +fs: Funs(), h: Gc.Funs.in(Ma.Funs.offers(k, b, bs, z, Tu.pays()), fs)) -> Si.Offers(k, b, bs, fs):
  match k:
    case 0n:
      Unit{}
    case 1n+(+m):
      offers.with(m, b, bs, z, fs, in.split(Ma.Funs.offers(m, b, bs, z, Tu.pays()), [Ma.Fun.offer(b, bs, z, Tu.pays(), m)], fs, h), x => offers.in(m, b, bs, z, fs, x))

def shift(k: Nat, +a: Nat, +b: Nat) -> {Nat.add(a, Nat.add(k, b)) == Nat.add(Nat.add(k, a), b) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(a, 1n+Nat.add(p, b)), 1n+Nat.add(a, Nat.add(p, b)), 1n+Nat.add(Nat.add(p, a), b), Equal.sym(Nat, 1n+Nat.add(a, Nat.add(p, b)), Nat.add(a, 1n+Nat.add(p, b)), G.add.succ(a, Nat.add(p, b))),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, Nat.add(p, b)), Nat.add(Nat.add(p, a), b), shift(p, a, b)))

def offers.at(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> {G.Drop(Nat.add(16n, Size(b, ns)), Gl(b, y, ns)) == R.Cat(Offs(b, y, ns), Nil{}) : Funs()}:
  %Equal.sym(Funs(), R.Cat(Offs(b, y, ns), Nil{}), Offs(b, y, ns), K.app.nil(Nt.Fun, Offs(b, y, ns))) : {G.Drop(Nat.add(16n, Size(b, ns)), Gl(b, y, ns)) == _ : Funs()}
  R.first.at(Blocks(b, ns), Offs(b, y, ns))

def offers(+rs: Funs(), +ss: Funs(), +hs: Parts(), +y: Rt.Layout, +ns: Nm.Names, +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Gl(b, y, ns))) -> Si.Offers(Ma.Args.most(), b, Size(b, ns), Ba.All(rs, ss, Gl(b, y, ns), hs)):
  +z = Ss.Layout.role(y)
  offers.in(Ma.Args.most(), b, Size(b, ns), z, Ba.All(rs, ss, Gl(b, y, ns), hs), Ba.seg(rs, ss, Gl(b, y, ns), hs, l, n, Nat.add(16n, Size(b, ns)), Offs(b, y, ns), Nil{}, offers.at(b, y, ns),
    (%eb : R.Numbers(Offs(b, y, ns), Nat.add(Nat.add(16n, Size(b, ns)), _)); (%shift(16n, Size(b, ns), b) : R.Numbers(Offs(b, y, ns), _); offers.numbers(b, Size(b, ns), z)))))

# The functions of the role are valid
# -----------------------------------

def bounds(+ss: Funs(), +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +ns: Nm.Names) -> Bs.Depths.at(Es(b, ns), b, R.Deep(ss, Es(b, ns))):
  %Equal.sym(Nat, b, Ba.At(ss), eb) : Bs.Depths.at(Es(b, ns), _, R.Deep(ss, Es(b, ns)))
  R.bounds.at(ss, Es(b, ns), es.small(b, ns))

def role.ok(+rs: Funs(), +ss: Funs(), +hs: Parts(), +y: Rt.Layout, +ns: Nm.Names, +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +fine: F.Fine(Ss.Layout.role(y), Ss.Slots.of(y)), +some: Gc.Le(1n, Ns.Names.count(ns)), +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Gl(b, y, ns)),
  +know: N.Know(M.Rows(b), Ba.All(rs, ss, Gl(b, y, ns), hs), R.Deep(ss, Es(b, ns)))) -> N.Are(Gl(b, y, ns), Es(b, ns), Ba.All(rs, ss, Gl(b, y, ns), hs), R.Deep(ss, Es(b, ns))):
  +w = Ba.All(rs, ss, Gl(b, y, ns), hs)
  +d = R.Deep(ss, Es(b, ns))
  +z = Ss.Layout.role(y)
  +s = Ss.Slots.of(y)
  +bs = Blocks(b, ns)
  +os = Offs(b, y, ns)
  +xs = Bs.Block.depths(ns, Ma.Code.block(b))
  +ys = O.Offers.ends(Ma.Args.most())
  +cs = Cd.Codec.funs(Ma.Code.codec(b))
  +lb = {Ba.seg(rs, ss, Gl(b, y, ns), hs, l, n, 16n, bs, os, {==}, (%eb : R.Numbers(bs, Nat.add(16n, _)); Bk.blocks.numbers(Ma.Code.block(b), ns, Bl.No()))) : Gc.Funs.in(bs, w)}
  +lc = {Ba.seg(rs, ss, Gl(b, y, ns), hs, l, n, 14n, cs, R.Cat(bs, os), {==}, (%eb : R.Numbers(cs, Nat.add(14n, _)); Bk.codec.numbers(Ma.Code.codec(b)))) : Gc.Funs.in(cs, w)}
  +all = {bounds(ss, b, eb, ns) : Bs.Depths.at(Es(b, ns), b, d)}
  +db = {R.before(xs, ys, Ma.Code.block(b), d, R.after(Fix(), Last(b, ns), b, d, all)) : Bs.Depths.at(xs, Ma.Code.block(b), d)}
  +dc = {R.before([0n, 0n], Last(b, ns), Ma.Code.codec(b), d, R.after([14n, 14n, 0n, 0n, 14n, 14n, 14n, 0n, 0n, 0n, 6n, 3n, 1n, 1n], R.Join([0n, 0n], Last(b, ns)), b, d, all)) : Bs.Depths.at([0n, 0n], Ma.Code.codec(b), d)}
  (M.commands.ok(b, z, s, fine, w, d, know), (M.act.ok(b, z, s, fine, w, d, know), (M.input.ok(b, z, s, fine, w, d, know), (M.levels.ok(b, z, s, fine, w, d, know), (M.join.ok(b, z, s, fine, w, d, know), (M.resume.ok(b, z, s, fine, w, d, know), (M.settle.ok(b, z, s, fine, w, d, know), (M.put.ok(b, z, s, fine, w, d, know), (M.free.ok(b, z, s, fine, w, d, know), (M.trim.ok(b, z, s, fine, w, d, know), (M.alloc.ok(b, z, s, fine, w, d, know), (M.handle.ok(b, z, s, fine, w, d, know), (M.kids.ok(b, z, s, fine, w, d, know), (M.evict.ok(b, z, s, fine, w, d, know), N.are.app(cs, [0n, 0n], R.Cat(bs, os), Last(b, ns), w, d, Bk.codec.are(Ma.Code.codec(b), w, d, lc, dc),
    N.are.app(bs, xs, os, ys, w, d, Bk.blocks.are(Ma.Code.block(b), ns, Bl.No(), some, w, d, lb, db, {==}), O.offers.ok(b, Size(b, ns), z, s, fine, w, d, know)))))))))))))))))

# The program
# -----------

def Rs(+b: Nat, +y: Rt.Layout) -> Funs():
  T.Funs(b, y)

def Hs(~limits: Cfg.Limits, +ps: List<&2, Fs.Part>, +b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> Parts():
  Mh.Homes(~limits, ps, b, Size(b, ns), ns, Ma.Fun.answer(b, Ss.Slots.of(y)))

# r: the runtime of the ordinary program, for the layout of the role
def left(~limits: Cfg.Limits, +r: Funs(), +rs: Funs(), +ss: Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +eb: {b == Ba.At(ss) : Nat}, +y: Rt.Layout, +ns: Nm.Names, +fine: F.Fine(Ss.Layout.role(y), Ss.Slots.of(y)), +some: Gc.Le(1n, Ns.Names.count(ns)), +g: R.Good(R.Cat(r, ss), H.Was(~limits, ps, Cu.End.value{})),
  run: @+w: Funs() -> @+d: Nats() -> N.Know(M.Rows(b), w, d) -> N.Are(r, R.First(), w, d) -> N.Are(rs, R.First(), w, d),
  h: Ba.Given(r, rs, ss, Gl(b, y, ns), H.Was(~limits, ps, Cu.End.value{}), Hs(~limits, ps, b, y, ns), Ba.All(rs, ss, Gl(b, y, ns), Hs(~limits, ps, b, y, ns)), R.Deep(ss, Es(b, ns)))) ->
  Ba.Left(rs, Gl(b, y, ns), Es(b, ns), Hs(~limits, ps, b, y, ns), Ba.All(rs, ss, Gl(b, y, ns), Hs(~limits, ps, b, y, ns)), R.Deep(ss, Es(b, ns))):
  match h:
    case Tuple{+n, Tuple{+l, Tuple{+low, Tuple{+sub, Tuple{+old, Tuple{_, +self}}}}}}:
      +hs = Hs(~limits, ps, b, y, ns)
      +w = Ba.All(rs, ss, Gl(b, y, ns), hs)
      +d = R.Deep(ss, Es(b, ns))
      +zs = R.More(ss, Es(b, ns))
      +e = {Cu.End.value{} : Cu.End}
      +was = H.Was(~limits, ps, e)
      +ow = Ba.Old(r, ss, was)
      +kn = {know(rs, ss, hs, y, ns, b, eb, l, n, low) : N.Know(M.Rows(b), w, d)}
      +ea = {R.each.of(was, ow, V.Depths(), R.stay.homes(r, ss, was, g)) : R.Each(was, ow, V.Depths())}
      +f = Ma.Fun.answer(b, Ss.Slots.of(y))
      (run(w, d, kn, old), (role.ok(rs, ss, hs, y, ns, b, eb, fine, some, l, n, kn), R.each.all(hs, w, d, H.each(~limits, Mh.Sites(~limits, ps, 0n, b, Size(b, ns), ns), ps, e, f, ow, w, V.Depths(), zs, sub, M.answer.ok(b, Ss.Layout.role(y), Ss.Slots.of(y), fine, w, d, kn), ea,
        Mh.each(~limits, ps, 0n, b, Size(b, ns), ns, ow, w, V.Depths(), zs, sub, offers(rs, ss, hs, y, ns, b, eb, l, n), Mh.has(~limits, ps, 0n, b, Size(b, ns), ns, Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), f, w, self), R.each.fst(Cu.Parts.funs(~limits, ps), H.Hooked(ps, e), ow, V.Depths(), ea))))))

# the source with these functions
def Source(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names) -> Rup.Source:
  Rup.Source{Rs(b, memory), R.Cat(ss, Gl(b, memory, ns)), Hs(~limits, ps, b, memory, ns)}

def source.eq(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names) -> {Source(~memory, ~limits, ss, ps, b, ns) == Ma.Main.of(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, Blocks(b, ns)) : Rup.Source}:
  +f = Ma.Fun.answer(b, Ss.Slots.of(memory))
  Equal.sym(Rup.Source, Ma.Main.of(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, Blocks(b, ns)), Source(~memory, ~limits, ss, ps, b, ns),
    Equal.cong(Parts(), Rup.Source, hs => Rup.Source{Rs(b, memory), R.Cat(ss, Gl(b, memory, ns)), hs}, Ma.Homes.parts(Ma.Parts.role(~limits, ps, 0n, Ma.Role{b, Size(b, ns), ns}), f), Hs(~limits, ps, b, memory, ns), Mh.homes.eq(~limits, ps, b, Size(b, ns), ns, f)))

def Valid(~memory: Rt.Layout, src: Rup.Source, ds: Nats()) -> Data:
  {Nt.Program.is_valid(Rup.Source.program(~memory, src), ds) == True{} : Bool}

# its three parts, for the kernel: it must not open the test of a whole program to see that the two are one
def source.parts(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names) -> {Rup.Source{T.Funs(b, memory), R.Cat(ss, Gl(b, memory, ns)), Hs(~limits, ps, b, memory, ns)} == Source(~memory, ~limits, ss, ps, b, ns) : Rup.Source}:
  {==}

def made(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +fine: F.Fine(Ss.Layout.role(memory), Ss.Slots.of(memory)), +ps: List<&2, Fs.Part>, +g: H.Law(~limits, Ss.Layout.role(memory), Fs.Prog{st, ps}, Cu.End.value{}),
  +ns: Nm.Names, +some: Gc.Le(1n, Ns.Names.count(ns))) -> Valid(~memory, Source(~memory, ~limits, Sl.Home.funs(~limits, st), ps, Ba.At(Sl.Home.funs(~limits, st)), ns), R.Deep(Sl.Home.funs(~limits, st), Es(Ba.At(Sl.Home.funs(~limits, st)), ns))):
  +ss = Sl.Home.funs(~limits, st)
  +b = Ba.At(ss)
  +z = Ss.Layout.role(memory)
  +r = Rt.Runtime.funs.of(z)
  +f = Ma.Fun.answer(b, Ss.Slots.of(memory))
  %source.parts(~memory, ~limits, ss, ps, b, ns) : Valid(~memory, _, R.Deep(ss, Es(b, ns)))
  Ba.core(~memory, r, T.Funs(b, memory), ss, Gl(b, memory, ns), Es(b, ns), H.Was(~limits, ps, Cu.End.value{}), Hs(~limits, ps, b, memory, ns), {==}, {==}, {==}, T.same(b, memory), Vr.runs(r, T.Funs(b, memory), R.Deep(ss, Es(b, ns)), T.same(b, memory), Vr.plain(Ss.Layout.role(memory), ss, Es(b, ns))), numbers(b, memory, ns), pairs(b, memory, ns), es.small(b, ns), g,
    H.grown(~limits, Mh.Sites(~limits, ps, 0n, b, Size(b, ns), ns), ps, Cu.End.value{}, f, {==}, Mh.grown(~limits, ps, 0n, b, Size(b, ns), ns)),
    left(~limits, r, T.Funs(b, memory), ss, ps, b, {==}, memory, ns, fine, some, g, w => d => k => o => T.ok(b, memory, fine, w, d, k, o)))

# the bounds of the functions of the main of p
def Depths(~limits: Cfg.Limits, p: Fs.Prog) -> Nats():
  match p:
    case Fs.Prog{+st, +ps}:
      +ss = Sl.Home.funs(~limits, st)
      R.Deep(ss, Es(Ba.At(ss), Nm.Prog.names(Fs.Prog{st, ps})))

def with(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names, few: Bool, +src: Rup.Source, +ds: Nats(), h: Valid(~memory, Source(~memory, ~limits, ss, ps, b, ns), ds), e: {Ma.Main.with(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, few) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Valid(~memory, src, ds):
  match few e:
    case True{} e:
      +a = Ma.Main.of(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, Blocks(b, ns))
      %Equal.cong(Maybe<&2, Rup.Source>, Rup.Source, r => Maybe.default(&2, Rup.Source, r, a), Some{a}, Some{src}, e) : Valid(~memory, _, ds)
      %source.eq(~memory, ~limits, ss, ps, b, ns) : Valid(~memory, _, ds)
      h
    case False{} e:
      K.none.some(Rup.Source, Valid(~memory, src, ds), src, e)

# p comes first, since the kernel evaluates all numbers in the type of a first parameter
# FACT: a program that has a main has a valid one. g: the ordinary law (valid_roles.bend)
def prog(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +fine: F.Fine(Ss.Layout.role(memory), Ss.Slots.of(memory)), +g: H.Law(~limits, Ss.Layout.role(memory), p, Cu.End.value{}),
  +src: Rup.Source, e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) -> Valid(~memory, src, Depths(~limits, p)):
  match p g e:
    case Fs.Prog{+st, +ps} +g e:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      with(~memory, ~limits, ss, ps, Ba.At(ss), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, R.Deep(ss, Es(Ba.At(ss), ns)), made(~memory, ~limits, st, fine, ps, g, ns, So.prog(Fs.Prog{st, ps})), e)
