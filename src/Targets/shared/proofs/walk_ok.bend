# Build: what a walk gives
# ========================
#
# The items of a walk that is at its end: each home that came has its object, and is there
# once, for the start or for a home that came before it. Each home that the start, or an
# object there, names is there too, or it has no object.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../Wasm/Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_go.bend as G
import ./walk_ends.bend as E
import ../../../Shared/proofs/bools.bend as Boo
import ../walk.bend as Wk

# what the items qs of a walk from the homes ss are
def Facts(-O: Data, -homes: O -> List<&2, Nt.Home>, +qs: List<&2, H.Item<O>>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>) -> Data:
  H.P3(S.Items.ok(O, homes, qs, ss, obj), S.Covers(O, ss, Nil{}, Nil{}, qs, obj), S.Closed(O, homes, qs, Nil{}, Nil{}, qs, obj))

# the walk w is at its end, with the items qs
def Ended(-O: Data, -homes: O -> List<&2, Nt.Home>, -T: Data, w: Wk.Walk<T, O>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data, -qs: List<&2, H.Item<O>>) -> Data:
  match w:
    case Wk.Walk{ns, hs, k, ts, st}:
      H.P5({hs == H.Items.table(O, qs) : Lk.Homes<Wk.Seen<O>>}, {k == List.length(&2, H.Item<O>, qs) : Nat}, {ts == H.Items.homes(O, qs) : List<&2, Nt.Home>}, I(st, qs), Facts(O, homes, qs, ss, obj))

def Walked(-O: Data, -homes: O -> List<&2, Nt.Home>, -T: Data, w: Wk.Walk<T, O>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data) -> Data:
  Sigma<&2, &2, List<&2, H.Item<O>>, qs => Ended(O, homes, T, w, ss, obj, I, qs)>

def no.le(m: Nat, h: Boo.True(Nat.is_le(1n+Nat.add(m, 0n), m))) -> Empty:
  match m:
    case 0n:
      {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty}
    case 1n+mp:
      no.le(mp, h)

# the homes of the start are wanted for the start
def wants.start(~O: Data, ~homes: O -> List<&2, Nt.Home>, hs: List<&2, Nt.Home>, +r: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, s: S.Sub(hs, ss), k: S.Wants.ok(O, homes, r, qs, ss)) -> S.Wants.ok(O, homes, Bd.Homes.wants(hs, None{}, r), qs, ss):
  match hs:
    case Nil{}:
      k
    case Con{+x, +rest}:
      (a, b) = s
      wants.start(~O, ~homes, rest, Con{Bd.Want{x, None{}}, r}, qs, ss, b, (a, k))

def start.ok(~O: Data, ~homes: O -> List<&2, Nt.Home>, -T: Data, +ss: List<&2, Nt.Home>, +st: T, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data, i: I(st, Nil{})) -> G.Between(O, homes, T, Wk.Walk{Bd.Homes.wants(ss, None{}, Nil{}), Lk.Homes.none(Wk.Seen<O>), 0n, Nil{}, st}, ss, obj, I, Nil{}):
  ({==}, ({==}, ({==}, (i, (Unit{}, (Unit{}, (wants.start(~O, ~homes, ss, Nil{}, Nil{}, ss, S.sub.refl(ss), Unit{}), (S.covers.new(O, ss, ss, None{}, Nil{}, Nil{}, Nil{}, obj, S.sub.refl(ss)), Unit{}))))))))

def done.ok(~O: Data, ~homes: O -> List<&2, Nt.Home>, -T: Data, w: Wk.Walk<T, O>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data, -qs: List<&2, H.Item<O>>, d: Boo.True(G.Walk.is_done(O, T, w)), b: G.Between(O, homes, T, w, ss, obj, I, qs)) -> Ended(O, homes, T, w, ss, obj, I, qs):
  match w:
    case Wk.Walk{Nil{}, +hs, +k, +ts, +st}:
      (e1, (e2, (e3, (i, (io, (_, (_, (cs, cl)))))))) = b
      (e1, (e2, (e3, (i, (io, (cs, cl))))))
    case Wk.Walk{Con{+y, +ns}, +hs, +k, +ts, +st}:
      K.ff(Ended(O, homes, T, Wk.Walk{Con{y, ns}, hs, k, ts, st}, ss, obj, I, qs), d)

def between.items(~O: Data, ~homes: O -> List<&2, Nt.Home>, -T: Data, w: Wk.Walk<T, O>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data, -qs: List<&2, H.Item<O>>, b: G.Between(O, homes, T, w, ss, obj, I, qs)) -> S.Items.ok(O, homes, qs, ss, obj):
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      (_, (_, (_, (_, (io, _))))) = b
      io

# after more rounds than homes can come, the walk is at its end
def end.if(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~X: Data, ~obj: X -> Nt.Home -> Maybe<&2, O>, ~dom: X -> Nm.Trie<Bk.Def>, ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  c: Bool, -T: Data, +w: Wk.Walk<T, O>, +x: X, +ss: List<&2, Nt.Home>, -I: T -> List<&2, H.Item<O>> -> Data, +qs: List<&2, H.Item<O>>, +b: G.Between(O, homes, T, w, ss, g => obj(x, g), I, qs),
  l: H.Pick(c, Boo.True(G.Walk.is_done(O, T, w)), Boo.True(Nat.is_le(Nat.add(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, dom(x), 0n)), 0n), List.length(&2, H.Item<O>, qs))))) -> Walked(O, homes, T, w, ss, g => obj(x, g), I):
  match c:
    case True{}:
      (qs, done.ok(~O, ~homes, T, w, ss, g => obj(x, g), I, qs, l, b))
    case False{}:
      Empty.absurd(Walked(O, homes, T, w, ss, g => obj(x, g), I), no.le(Nat.mul(3n, Bd.Trie.size(Bk.Def, dom(x), 0n)),
        G.le.trans(1n+Nat.add(Nat.mul(3n, Bd.Trie.size(Bk.Def, dom(x), 0n)), 0n), List.length(&2, H.Item<O>, qs), Nat.mul(3n, Bd.Trie.size(Bk.Def, dom(x), 0n)), l,
          E.ok.few(~O, ~homes, ~X, ~obj, ~dom, ~kn, qs, x, ss, between.items(~O, ~homes, T, w, ss, g => obj(x, g), I, qs, b)))))

def end.ok(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~X: Data, ~obj: X -> Nt.Home -> Maybe<&2, O>, ~dom: X -> Nm.Trie<Bk.Def>, ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  -T: Data, +w: Wk.Walk<T, O>, +x: X, +ss: List<&2, Nt.Home>, -I: T -> List<&2, H.Item<O>> -> Data, h: G.Went(O, homes, T, w, Nat.add(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, dom(x), 0n)), 0n), ss, g => obj(x, g), I)) -> Walked(O, homes, T, w, ss, g => obj(x, g), I):
  (+qs, (b, (c, l))) = h
  end.if(~O, ~homes, ~X, ~obj, ~dom, ~kn, c, T, w, x, ss, I, qs, b, l)

# FACT: what the walk from the homes ss gives, for any get with
#   ok: get(st, h) gives the object obj(x, h) of h, if it has one, while I(x, state, items) holds
#   kn: a home with an object is a side of a def of dom(x)
def walk.ok(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~X: Data, ~T: Data, ~get: T -> Nt.Home -> Wk.Got<T, O>, ~I: X -> T -> List<&2, H.Item<O>> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, O>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item<O>> -> @i: I(x, st, qs) -> G.Right(O, T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  +x: X, +ss: List<&2, Nt.Home>, +st: T, i: I(x, st, Nil{})) -> Walked(O, homes, T, Wk.Program.walk(~T, ~O, ~homes, ~get, dom(x), ss, st), ss, g => obj(x, g), s => q => I(x, s, q)):
  end.ok(~O, ~homes, ~X, ~obj, ~dom, ~kn, T, Wk.Program.walk(~T, ~O, ~homes, ~get, dom(x), ss, st), x, ss, s => q => I(x, s, q),
    G.go.ok(~O, ~homes, ~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, 1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, dom(x), 0n)), Wk.Walk{Bd.Homes.wants(ss, None{}, Nil{}), Lk.Homes.none(Wk.Seen<O>), 0n, Nil{}, st}, x, ss, Nil{}, start.ok(~O, ~homes, T, ss, st, g => obj(x, g), s => q => I(x, s, q), i), 0n, {==}))
