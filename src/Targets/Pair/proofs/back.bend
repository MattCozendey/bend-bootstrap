import Base
import ../control.bend as C
import ../storage.bend as M
import ../Model/host.bend as H
import ../Model/bind.bend as B
import ../Model/proofs/host.bend as S
import ../Model/proofs/facts.bend as F
import ../../shared/target.bend as T
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/kit.bend as K

# A read of the new table either uses a previous range or cuts the single
# backing supplied to the write. All offsets and lengths remain exact.
def Slice(source: Maybe<&2, H.Backing>, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat) -> Data:
  S.Ex(H.Range, r => S.Ex(Nat, v => {H.Range.cut(r, source) == Some{H.Backing{o, v, a, n}} : Maybe<&2, H.Backing>}))

def At(t: H.Regions(), source: Maybe<&2, H.Backing>, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat) -> Data:
  S.Any(S.Named(t, o, a, n), Slice(source, o, a, n))

def put(t: H.Regions(), k: Nat, value: Maybe<&2, H.Backing>) -> H.Regions():
  Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, t, k, value)

def change.back(t: H.Regions(), c: Maybe<&2, C.Changed>) -> Type:
  match c:
    case None{}:
      Unit
    case Some{C.Changed{next, _}}:
      @+o: Maybe<&2, Nat> -> @+a: Nat -> @+n: Nat -> S.Named(C.Table.live(next), o, a, n) -> S.Named(t, o, a, n)

def written.at(b: Bool, +t: H.Regions(), +k: Nat, +value: Maybe<&2, H.Backing>, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, +i: Nat, +g: Nat, +x: Nat, +len: Nat, +v: Nat, same: {Nat.is_eq(k, i) == b : Bool}, made: {H.Range.lookup(H.Range{i, g, x, len}, put(t, k, value)) == Some{H.Backing{o, v, a, n}} : Maybe<&2, H.Backing>}) -> At(t, value, o, a, n):
  match b:
    case False{}:
      Inl{Tuple{H.Range{i, g, x, len}, Tuple{v,
        (%Tp.nat.other(~Maybe<&2, H.Backing>, ~None{}, t, k, i, value, same) :
          {H.Range.cut(H.Range{i, g, x, len}, _) == Some{H.Backing{o, v, a, n}} : Maybe<&2, H.Backing>}; made)}}}
    case True{}:
      Inr{Tuple{H.Range{i, g, x, len}, Tuple{v,
        (%Tp.nat.same(~Maybe<&2, H.Backing>, ~None{}, t, k, value) :
          {H.Range.cut(H.Range{i, g, x, len}, _) == Some{H.Backing{o, v, a, n}} : Maybe<&2, H.Backing>};
         %Equal.sym(Nat, k, i, K.eq.nat(k, i, same)) :
          {H.Range.cut(H.Range{i, g, x, len}, Tn.Tree.nat.get(~H.Backing, put(t, k, value), _)) == Some{H.Backing{o, v, a, n}} : Maybe<&2, H.Backing>};
         made)}}}

def written(+t: H.Regions(), +k: Nat, +value: Maybe<&2, H.Backing>, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, named: S.Named(put(t, k, value), o, a, n)) -> At(t, value, o, a, n):
  match named:
    case Tuple{H.Range{+i, g, x, len}, Tuple{v, eq}}:
      written.at(Nat.is_eq(k, i), t, k, value, o, a, n, i, g, x, len, v, {==}, eq)

def absent(+o: Maybe<&2, Nat>, +a: Nat, +n: Nat, made: Slice(None{}, o, a, n)) -> Empty:
  match made:
    case Tuple{H.Range{_, _, _, _}, Tuple{_, eq}}:
      K.ft(Empty, (%eq : {Maybe.is_some(&2, H.Backing, _) == False{} : Bool}; {==}))

def old(+t: H.Regions(), +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, source: At(t, None{}, o, a, n)) -> S.Named(t, o, a, n):
  match source:
    case Inl{named}:
      named
    case Inr{made}:
      Empty.absurd(S.Named(t, o, a, n), absent(o, a, n, made))

def fewer(+t: H.Regions(), +k: Nat, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, named: S.Named(put(t, k, None{}), o, a, n)) -> S.Named(t, o, a, n):
  old(t, o, a, n, written(t, k, None{}, o, a, n, named))

def change.if(b: Bool, +t: H.Regions(), +c: Maybe<&2, C.Changed>, ok: change.back(t, c)) -> change.back(t, Bool.pick(Maybe<&2, C.Changed>, b, c, None{})):
  match b:
    case True{}:
      ok
    case False{}:
      Unit{}

def change.one(+t: H.Regions(), +c: C.Changed, +k: Nat, g: Nat, n: Nat, old: Maybe<&2, H.Backing>, ok: change.back(t, Some{c})) -> change.back(t, C.Changed.drop(c, k, g, n, old)):
  match c old:
    case C.Changed{C.Table{+live, free, next, stamp, top}, +ls} Some{H.Backing{owner, version, addr, length}}:
      remove = Bool.pick(List<&2, Nat>, Maybe.is_some(&2, Nat, owner), ls, Con{addr, ls})
      change.if(Nat.is_eq(g, version) && Nat.is_eq(n, length), t,
        Some{C.Changed{C.Table{put(live, k, None{}), Con{k, free}, next, stamp, top}, remove}},
        +o => +a => +size => named => ok(o, a, size, fewer(live, k, o, a, size, named)))
    case C.Changed{C.Table{_, _, _, _, _}, _} None{}:
      Unit{}

def change.all(xs: List<&2, H.Range>, +t: H.Regions(), +c: Maybe<&2, C.Changed>, ok: change.back(t, c)) -> change.back(t, C.Changed.apply(xs, c)):
  match xs c:
    case Nil{} _:
      ok
    case Con{H.Range{+i, +g, 0n, +n}, rest} Some{C.Changed{+state, +ls}}:
      +value = Tn.Tree.nat.get(~H.Backing, C.Table.live(state), i)
      change.all(rest, t, C.Changed.drop(C.Changed{state, ls}, i, g, n, value),
        change.one(t, C.Changed{state, ls}, i, g, n, value, ok))
    case Con{H.Range{_, _, 0n, _}, _} None{}:
      Unit{}
    case Con{H.Range{_, _, 1n+_, _}, _} _:
      Unit{}

def change.table(+t: C.Table, c: H.Change) -> change.back(C.Table.live(t), C.Table.change(t, c)):
  match c:
    case H.Change{keep, +drop}:
      change.if(C.Table.keep(keep, t), C.Table.live(t), C.Changed.apply(drop, Some{C.Changed{t, Nil{}}}),
        change.all(drop, C.Table.live(t), Some{C.Changed{t, Nil{}}}, +o => +a => +n => named => named))
