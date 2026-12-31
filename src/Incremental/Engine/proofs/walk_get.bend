# The engine: a walk over a book of the WASM target is a walk of any target
# =========================================================================
#
# Bui.Book.get is Wk.Book.get with the numbers of WASM. Two walks with other ~ arguments are not equal at once, but round by round.

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/walk.bend as Wk

def W() -> Data: Wk.Walk<Bd.Book, Ob.Obj>

def if.same(b: Bool, +h: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Bd.Book) ->
  {Wk.Walk.if(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, b, h, p, ns, hs, k, ts, st) == Wk.Walk.if(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), b, h, p, ns, hs, k, ts, st) : W()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def round.same(js: List<&2, Bd.Want>, w: W()) ->
  {Wk.Walk.round(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, js, w) == Wk.Walk.round(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), js, w) : W()}:
  match js w:
    case Nil{} _:
      {==}
    case Con{Bd.Want{+h, +p}, +rest} Wk.Walk{+ns, +hs, +k, +ts, +st}:
      %if.same(Wk.Homes.has(Wk.Seen<Ob.Obj>, h, hs), h, p, ns, hs, k, ts, st) :
        {Wk.Walk.round(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Con{Bd.Want{h, p}, rest}, Wk.Walk{ns, hs, k, ts, st}) == Wk.Walk.round(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), rest, _) : W()}
      round.same(rest, Wk.Walk.if(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Wk.Homes.has(Wk.Seen<Ob.Obj>, h, hs), h, p, ns, hs, k, ts, st))

def go.same(n: Nat, w: W()) ->
  {Wk.Walk.go(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, n, w) == Wk.Walk.go(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), n, w) : W()}:
  match n w:
    case 0n Wk.Walk{Nil{}, _, _, _, _}:
      {==}
    case 0n Wk.Walk{Con{_, _}, _, _, _, _}:
      {==}
    case 1n+_ Wk.Walk{Nil{}, _, _, _, _}:
      {==}
    case 1n+(+m) Wk.Walk{Con{+x, +ns}, +hs, +k, +ts, +st}:
      %round.same(Con{x, ns}, Wk.Walk{Nil{}, hs, k, ts, st}) :
        {Wk.Walk.go(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, 1n+m, Wk.Walk{Con{x, ns}, hs, k, ts, st}) == Wk.Walk.go(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), m, _) : W()}
      go.same(m, Wk.Walk.round(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Con{x, ns}, Wk.Walk{Nil{}, hs, k, ts, st}))

# FACT: the walk over the program of the defs ds
def walk.same(+ds: Nm.Trie<Bk.Def>, +ss: List<&2, Nt.Home>, +b: Bd.Book) ->
  {Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, ds, ss, b) == Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), ds, ss, b) : W()}:
  go.same(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), Wk.Walk{Bd.Homes.wants(ss, None{}, Nil{}), Hm.Homes.none(Wk.Seen<Ob.Obj>), 0n, Nil{}, b})
