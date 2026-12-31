# roles: the writer and the reader of blocks are valid, with more functions after them
# ===================================================================================
#
# As valid_block.bend, but the bounds are those of the functions that are there. A main has its offers after them, and these have
# larger bounds.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns
import ./valid_block_spec.bend as S
import ./valid_block.bend as B

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Funs() -> Data:
  List<&2, Nt.Fun>

def Ones(gs: Funs()) -> List<&2, Nat>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Con{1n, Ones(rest)}

def depths.of(ns: Nm.Names, +b: Nat) -> List<&2, Nat>:
  match ns:
    case Nm.Names{+x, +y, +ks, +z}:
      Con{2n, Con{2n, Con{2n, Con{1n, Con{2n, Con{2n, Con{2n, Ones(Bl.Label.all(ks, Nm.Names{x, y, ks, z}, 7n+b))}}}}}}}

def need.of(ks: B.Names(), left: B.Names(), +ns: Nm.Names, +u: Nat, +fs: Funs(), +ds: List<&2, Nat>, linked: Gc.Funs.in(Bl.Label.funs(left, ks, ns, u), fs), depths: S.Depths.at(Ones(Bl.Label.funs(left, ks, ns, u)), u, ds), le: T(Nat.is_le(B.Len(ks), B.Len(left)))) -> B.Need(ks, u, fs, ds):
  match ks left linked depths le:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{+k, +rest} Nil{} _ _ le:
      K.ff(B.Need(Con{k, rest}, u, fs, ds), le)
    case Con{+k, +rest} Con{_, +more} Tuple{h, _} Tuple{e, _} _:
      (B.is_in(u, 1n, Bl.Label.tests(Bl.Label.most(), Con{k, rest}, ns, 1n+u), fs, h), e)

def labels.ok(left: B.Names(), ks: B.Names(), +ns: Nm.Names, +u: Nat, +fs: Funs(), +ds: List<&2, Nat>, linked: Gc.Funs.in(Bl.Label.funs(left, ks, ns, u), fs), depths: S.Depths.at(Ones(Bl.Label.funs(left, ks, ns, u)), u, ds), le: T(Nat.is_le(B.Len(ks), B.Len(left)))) ->
  T(Nt.Fun.all_valid(Bl.Label.funs(left, ks, ns, u), fs, ds)):
  match left ks linked depths le:
    case Nil{} _ _ _ _:
      {==}
    case Con{_, _} Nil{} _ _ _:
      {==}
    case Con{_, +more} Con{+k, +rest} Tuple{_, +hs} Tuple{e, +es} le:
      +all = {Con{k, rest} : B.Names()}
      +dk = Bl.Names.drop(Bl.Label.most(), all)
      +small = {K.le.trans(B.Len(dk), B.Len(rest), B.Len(more), B.drop.len(31n, rest), le) : T(Nat.is_le(B.Len(dk), B.Len(more)))}
      B.con(u, 1n, Bl.Label.tests(Bl.Label.most(), all, ns, 1n+u), Bl.Label.funs(more, dk, ns, 1n+u), fs, ds, 1n, e, {==},
        B.tests.ok(32n, all, ns, 1n+u, fs, ds, need.of(dk, more, ns, 1n+u, fs, ds, hs, es, small)), labels.ok(more, dk, ns, 1n+u, fs, ds, hs, es, small))

def label.has(ks: B.Names(), +ns: Nm.Names, +u: Nat, +fs: Funs(), +ds: List<&2, Nat>, some: T(Nat.is_le(1n, B.Len(ks))), linked: Gc.Funs.in(Bl.Label.all(ks, ns, u), fs), depths: S.Depths.at(Ones(Bl.Label.all(ks, ns, u)), u, ds)) -> B.Has(u, 1n, 1n, fs, ds):
  match ks some linked depths:
    case Nil{} some _ _:
      K.ff(B.Has(u, 1n, 1n, fs, ds), some)
    case Con{+k, +rest} _ linked depths:
      need.of(Con{k, rest}, Con{k, rest}, ns, u, fs, ds, linked, depths, K.le.refl(B.Len(Con{k, rest})))

def all.labels(ks: B.Names(), +ns: Nm.Names, +u: Nat, +fs: Funs(), +ds: List<&2, Nat>, some: T(Nat.is_le(1n, B.Len(ks))), linked: Gc.Funs.in(Bl.Label.all(ks, ns, u), fs), depths: S.Depths.at(Ones(Bl.Label.all(ks, ns, u)), u, ds)) -> T(Nt.Fun.all_valid(Bl.Label.all(ks, ns, u), fs, ds)):
  match ks some linked depths:
    case Nil{} some _ _:
      K.ff(T(Nt.Fun.all_valid(Bl.Label.all(Nil{}, ns, u), fs, ds)), some)
    case Con{+k, +rest} _ linked depths:
      labels.ok(Con{k, rest}, Con{k, rest}, ns, u, fs, ds, linked, depths, K.le.refl(B.Len(Con{k, rest})))

# All of them
# -----------

def all.ok(+b: Nat, +ns: Nm.Names, +ks: B.Names(), +o: Nt.Ins, +fs: Funs(), +ds: List<&2, Nat>, +some: T(Nat.is_le(1n, B.Len(ks))), linked: Gc.Funs.in(Con{Nt.Fun{Nt.Fn.rt{b}, 5n, B.Fun.ins(Bl.Fun.next(b))}, Con{Nt.Fun{Nt.Fn.rt{1n+b}, 7n, B.Fun.ins(Bl.Fun.push(b))}, Con{Nt.Fun{Nt.Fn.rt{2n+b}, 7n, B.Fun.ins(Bl.Fun.last(b))}, Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, B.Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, B.Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, B.Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}}}}, fs),
  depths: S.Depths.at(Con{2n, Con{2n, Con{2n, Con{1n, Con{2n, Con{2n, Con{2n, Ones(Bl.Label.all(ks, ns, 7n+b))}}}}}}}, b, ds), +offer: T(Nt.Ins.is_valid(o, 7n, fs, ds, Nt.Fn.depth(Nt.Fn.rt{4n+b}, ds)))) -> T(Nt.Fun.all_valid(Con{Nt.Fun{Nt.Fn.rt{b}, 5n, B.Fun.ins(Bl.Fun.next(b))}, Con{Nt.Fun{Nt.Fn.rt{1n+b}, 7n, B.Fun.ins(Bl.Fun.push(b))}, Con{Nt.Fun{Nt.Fn.rt{2n+b}, 7n, B.Fun.ins(Bl.Fun.last(b))}, Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, B.Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, B.Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, B.Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}}}}, fs, ds)):
  match linked depths:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, +ls}}}}}}} Tuple{+e0, Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, Tuple{+e5, Tuple{+e6, +es}}}}}}}:
      +nx = {(B.is_in(b, 5n, B.Fun.ins(Bl.Fun.next(b)), fs, h0), e0) : B.Has(b, 5n, 2n, fs, ds)}
      +pu = {(B.is_in(1n+b, 7n, B.Fun.ins(Bl.Fun.push(b)), fs, h1), e1) : B.Has(1n+b, 7n, 2n, fs, ds)}
      +la = {(B.is_in(2n+b, 7n, B.Fun.ins(Bl.Fun.last(b)), fs, h2), e2) : B.Has(2n+b, 7n, 2n, fs, ds)}
      +na = {(B.is_in(3n+b, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns)), fs, h3), e3) : B.Has(3n+b, 1n, 1n, fs, ds)}
      +re = {(B.is_in(4n+b, 4n, B.Fun.ins(Bl.Fun.read(b, o)), fs, h4), e4) : B.Has(4n+b, 4n, 2n, fs, ds)}
      +ct = {(B.is_in(5n+b, 8n, B.Fun.ins(Bl.Fun.ctor(b)), fs, h5), e5) : B.Has(5n+b, 8n, 2n, fs, ds)}
      +bi = {(B.is_in(6n+b, 6n, B.Fun.ins(Bl.Fun.bits(b)), fs, h6), e6) : B.Has(6n+b, 6n, 2n, fs, ds)}
      +lb = {label.has(ks, ns, 7n+b, fs, ds, some, ls, es) : B.Has(7n+b, 1n, 1n, fs, ds)}
      +of = {B.valid.ok(o, 7n, fs, ds, 2n, (%e4 : T(Nt.Ins.is_valid(o, 7n, fs, ds, _)); offer)) : B.Ok(o, 7n, fs, ds, 2n)}
      B.con(b, 5n, B.Fun.ins(Bl.Fun.next(b)), Con{Nt.Fun{Nt.Fn.rt{1n+b}, 7n, B.Fun.ins(Bl.Fun.push(b))}, Con{Nt.Fun{Nt.Fn.rt{2n+b}, 7n, B.Fun.ins(Bl.Fun.last(b))}, Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, B.Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, B.Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, B.Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}}}, fs, ds, 2n, e0, {==}, B.next.ok(b, fs, ds, nx, pu, la, lb),
      B.con(1n+b, 7n, B.Fun.ins(Bl.Fun.push(b)), Con{Nt.Fun{Nt.Fn.rt{2n+b}, 7n, B.Fun.ins(Bl.Fun.last(b))}, Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, B.Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, B.Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, B.Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}}, fs, ds, 2n, e1, {==}, B.push.ok(b, fs, ds, nx, pu),
      B.con(2n+b, 7n, B.Fun.ins(Bl.Fun.last(b)), Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, B.Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, B.Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, B.Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}, fs, ds, 2n, e2, {==}, B.last.ok(b, fs, ds, nx, lb),
      B.con(3n+b, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns)), Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, B.Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, B.Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, B.Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}, fs, ds, 1n, e3, {==}, B.names.ok(24n, 1, Bl.Names.numbered(ks, ns), fs, ds, 1n),
      B.con(4n+b, 4n, B.Fun.ins(Bl.Fun.read(b, o)), Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, B.Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, B.Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}, fs, ds, 2n, e4, {==}, B.read.ok(b, o, fs, ds, na, re, ct, bi, of),
      B.con(5n+b, 8n, B.Fun.ins(Bl.Fun.ctor(b)), Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, B.Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}, fs, ds, 2n, e5, {==}, B.ctor.ok(b, fs, ds, re, ct),
      B.con(6n+b, 6n, B.Fun.ins(Bl.Fun.bits(b)), Bl.Label.all(ks, ns, 7n+b), fs, ds, 2n, e6, {==}, B.bits.ok(b, fs, ds, re),
      all.labels(ks, ns, 7n+b, fs, ds, some, ls, es))))))))

def by.names(+b: Nat, ns: Nm.Names, +o: Nt.Ins, +some: Gc.Le(1n, Ns.Names.count(ns)), +fs: Funs(), +ds: List<&2, Nat>, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +depths: S.Depths.at(depths.of(ns, b), b, ds),
  +offer: T(Nt.Ins.is_valid(o, 7n, fs, ds, Nt.Fn.depth(Nt.Fn.rt{Bl.Code.read(b)}, ds)))) -> T(Nt.Fun.all_valid(Bl.Block.funs(b, ns, o), fs, ds)):
  match ns some linked depths:
    case Nm.Names{+lbs, +gs, +ks, +us} some linked depths:
      all.ok(b, Nm.Names{lbs, gs, ks, us}, ks, o, fs, ds, some, linked, depths, offer)
