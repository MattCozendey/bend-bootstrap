# The SPIR-V engine: a plain compile has the walk of a fresh one
# ==============================================================
#
# A walk looks at a book only through the objects of its homes. The book that the engine compiles without the optimizer has the
# objects of the fresh one, so both walks make the same steps, and both have rounds enough.

import Base
import ../../../Compiler/shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Shared/proofs/bools.bend as Boo
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/proofs/walk_homes.bend as H
import ../../../Targets/shared/proofs/walk_step.bend as St
import ../../../Targets/shared/proofs/walk_go.bend as G
import ../../../Targets/shared/proofs/walk_ends.bend as E
import ../../../Targets/shared/proofs/walk_ok.bend as Ok
import ../../../Targets/shared/proofs/walk_book.bend as Bo
import ../../../Targets/Spirv/tuning.bend as Tune
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../spirv.bend as Es
import ../core.bend as Co
import ./ops.bend as Op
import ./laws.bend as La
import ./spirv_after.bend as Wf

def Book() -> Data: List<&2, Bk.Def>
def Seed() -> Data: Wf.Seed()
def Ops() -> Data: Wf.Ops()
def O() -> Data: Es.Obj()

def Got.obj(g: Wk.Got<Bd.Book, Es.Obj()>) -> Maybe<&2, Es.Obj()>:
  match g:
    case Wk.Got{Some{Wk.Out{ob, _, _}}, _}:
      Some{ob}
    case Wk.Got{None{}, _}:
      None{}

def Got.state(g: Wk.Got<Bd.Book, Es.Obj()>) -> Bd.Book:
  match g:
    case Wk.Got{_, st}:
      st

# the walk w with the state b
def put(w: Wk.Walk<Bd.Book, Es.Obj()>, b: Bd.Book) -> Wk.Walk<Bd.Book, Es.Obj()>:
  match w:
    case Wk.Walk{ns, hs, k, ts, _}:
      Wk.Walk{ns, hs, k, ts, b}

def state(w: Wk.Walk<Bd.Book, Es.Obj()>) -> Bd.Book:
  match w:
    case Wk.Walk{_, _, _, _, st}:
      st

# The plain program
# -----------------

# an engine and its book
type Case is Data:
  Case{n: Seed(), h: Ops(), ds: Book(), same: Op.Same(Es.Obj(), Ed.Linked, ds, h)}

def Bare(+st: Es.Engine()) -> Bd.Book:
  Bd.Book{Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, st), Bd.Known.plain(Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, st))}

# the book that the engine compiles without the optimizer, and that of a fresh compile
def Mine(x: Case) -> Bd.Book:
  match x:
    case Case{+n, +h, _, _}:
      Bare(Wf.run(h, n))

def Theirs(x: Case) -> Bd.Book:
  match x:
    case Case{_, _, +ds, _}:
      Op.Fresh.book(~Tune.limits(), 0n, ds)

def got.obj(g: Wk.Got<Bd.Book, O()>) -> {La.Got.obj(Es.Obj(), Bd.Book, g) == Got.obj(g) : Maybe<&2, O()>}:
  match g:
    case Wk.Got{Some{Wk.Out{_, _, _}}, _}:
      {==}
    case Wk.Got{None{}, _}:
      {==}

def Get(b: Bd.Book, i: Nt.Home) -> Wk.Got<Bd.Book, O()>:
  Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, i)

def objects.of(+n: Seed(), +h: Ops(), +ds: Book(), same: Op.Same(Es.Obj(), Ed.Linked, ds, h), +i: Nt.Home) ->
  {Got.obj(Get(Op.Fresh.book(~Tune.limits(), 0n, ds), i)) == Got.obj(Get(Bare(Wf.run(h, n)), i)) : Maybe<&2, O()>}:
  %got.obj(Get(Op.Fresh.book(~Tune.limits(), 0n, ds), i)) : {_ == Got.obj(Get(Bare(Wf.run(h, n)), i)) : Maybe<&2, O()>}
  %got.obj(Get(Bare(Wf.run(h, n)), i)) : {La.Got.obj(Es.Obj(), Bd.Book, Get(Op.Fresh.book(~Tune.limits(), 0n, ds), i)) == _ : Maybe<&2, O()>}
  Equal.sym(Maybe<&2, O()>, La.Got.obj(Es.Obj(), Bd.Book, Get(Bare(Wf.run(h, n)), i)), La.Got.obj(Es.Obj(), Bd.Book, Get(Op.Fresh.book(~Tune.limits(), 0n, ds), i)),
    La.a_plain_object(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, n, h, ds, same, i))

def objects(x: Case, +i: Nt.Home) -> {Got.obj(Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Theirs(x), i)) == Got.obj(Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Mine(x), i)) : Maybe<&2, O()>}:
  match x:
    case Case{+n, +h, +ds, +same}:
      objects.of(n, h, ds, same, i)

def get.state(b: Bd.Book, h: Nt.Home) -> {Got.state(Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)) == b : Bd.Book}:
  match b h:
    case Bd.Book{_, _} Nt.Home.def{_, _}:
      {==}
    case Bd.Book{_, _} Nt.Home.rt{}:
      {==}

# One home
# --------

def got.twin(g: Wk.Got<Bd.Book, Es.Obj()>, q: Wk.Got<Bd.Book, Es.Obj()>, +t: Bd.Book, +h: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Es.Obj()>>, +k: Nat, +ts: List<&2, Nt.Home>,
  e: {Got.obj(g) == Got.obj(q) : Maybe<&2, Es.Obj()>}, et: {Got.state(q) == t : Bd.Book}) ->
  {Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, q, h, p, ns, hs, k, ts) == put(Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, g, h, p, ns, hs, k, ts), t) : Wk.Walk<Bd.Book, Es.Obj()>}:
  match g q:
    case Wk.Got{Some{Wk.Out{+o, +l, +ks}}, +s} Wk.Got{Some{Wk.Out{+o2, +l2, +ks2}}, +t2}:
      %Sk.some.inj(Es.Obj(), o, o2, e) : {Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, Wk.Got{Some{Wk.Out{_, l2, ks2}}, t2}, h, p, ns, hs, k, ts) == put(Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, Wk.Got{Some{Wk.Out{o, l, ks}}, s}, h, p, ns, hs, k, ts), t) : Wk.Walk<Bd.Book, Es.Obj()>}
      %et : {Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, Wk.Got{Some{Wk.Out{o, l2, ks2}}, t2}, h, p, ns, hs, k, ts) == put(Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, Wk.Got{Some{Wk.Out{o, l, ks}}, s}, h, p, ns, hs, k, ts), _) : Wk.Walk<Bd.Book, Es.Obj()>}
      {==}
    case Wk.Got{None{}, +s} Wk.Got{None{}, +t2}:
      %et : {Wk.Walk{ns, hs, k, ts, t2} == Wk.Walk{ns, hs, k, ts, _} : Wk.Walk<Bd.Book, Es.Obj()>}
      {==}
    case Wk.Got{Some{Wk.Out{+o, +l, +ks}}, +s} Wk.Got{None{}, +t2}:
      Sk.none.some(Es.Obj(), {Wk.Walk{ns, hs, k, ts, t2} == put(Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, Wk.Got{Some{Wk.Out{o, l, ks}}, s}, h, p, ns, hs, k, ts), t) : Wk.Walk<Bd.Book, Es.Obj()>}, o, Equal.sym(Maybe<&2, Es.Obj()>, Some{o}, None{}, e))
    case Wk.Got{None{}, +s} Wk.Got{Some{Wk.Out{+o, +l, +ks}}, +t2}:
      Sk.none.some(Es.Obj(), {Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, Wk.Got{Some{Wk.Out{o, l, ks}}, t2}, h, p, ns, hs, k, ts) == Wk.Walk{ns, hs, k, ts, t} : Wk.Walk<Bd.Book, Es.Obj()>}, o, e)

def got.state(g: Wk.Got<Bd.Book, Es.Obj()>, +h: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Es.Obj()>>, +k: Nat, +ts: List<&2, Nt.Home>) ->
  {state(Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, g, h, p, ns, hs, k, ts)) == Got.state(g) : Bd.Book}:
  match g:
    case Wk.Got{Some{Wk.Out{_, _, _}}, _}:
      {==}
    case Wk.Got{None{}, _}:
      {==}

def if.twin(has: Bool, +x: Case, +h: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Es.Obj()>>, +k: Nat, +ts: List<&2, Nt.Home>) -> {Wk.Walk.if(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), has, h, p, ns, hs, k, ts, Mine(x)) == put(Wk.Walk.if(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), has, h, p, ns, hs, k, ts, Theirs(x)), Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}:
  match has:
    case True{}:
      {==}
    case False{}:
      got.twin(Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Theirs(x), h), Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Mine(x), h), Mine(x), h, p, ns, hs, k, ts, objects(x, h), get.state(Mine(x), h))

def if.state(has: Bool, +s: Bd.Book, +h: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Es.Obj()>>, +k: Nat, +ts: List<&2, Nt.Home>) -> {state(Wk.Walk.if(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), has, h, p, ns, hs, k, ts, s)) == s : Bd.Book}:
  match has:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bd.Book, state(Wk.Walk.got(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, s, h), h, p, ns, hs, k, ts)), Got.state(Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, s, h)), s,
        got.state(Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, s, h), h, p, ns, hs, k, ts), get.state(s, h))

# Rounds
# ------

# what holds of the two walks with the parts of w holds of w, whose state is s
def any(w: Wk.Walk<Bd.Book, Es.Obj()>, +s: Bd.Book, +t: Bd.Book, e: {state(w) == s : Bd.Book}, -F: Wk.Walk<Bd.Book, Es.Obj()> -> Wk.Walk<Bd.Book, Es.Obj()>,
  go: @+ns: List<&2, Bd.Want> -> @+hs: Hm.Homes<Wk.Seen<Es.Obj()>> -> @+k: Nat -> @+ts: List<&2, Nt.Home> -> {F(Wk.Walk{ns, hs, k, ts, t}) == put(F(Wk.Walk{ns, hs, k, ts, s}), t) : Wk.Walk<Bd.Book, Es.Obj()>}) -> {F(put(w, t)) == put(F(w), t) : Wk.Walk<Bd.Book, Es.Obj()>}:
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      %Equal.sym(Bd.Book, st, s, e) : {F(Wk.Walk{ns, hs, k, ts, t}) == put(F(Wk.Walk{ns, hs, k, ts, _}), t) : Wk.Walk<Bd.Book, Es.Obj()>}
      go(ns, hs, k, ts)

def any.state(w: Wk.Walk<Bd.Book, Es.Obj()>, +s: Bd.Book, e: {state(w) == s : Bd.Book}, -F: Wk.Walk<Bd.Book, Es.Obj()> -> Wk.Walk<Bd.Book, Es.Obj()>,
  go: @+ns: List<&2, Bd.Want> -> @+hs: Hm.Homes<Wk.Seen<Es.Obj()>> -> @+k: Nat -> @+ts: List<&2, Nt.Home> -> {state(F(Wk.Walk{ns, hs, k, ts, s})) == s : Bd.Book}) -> {state(F(w)) == s : Bd.Book}:
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      %Equal.sym(Bd.Book, st, s, e) : {state(F(Wk.Walk{ns, hs, k, ts, _})) == s : Bd.Book}
      go(ns, hs, k, ts)

def round.twin(js: List<&2, Bd.Want>, +x: Case, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Es.Obj()>>, +k: Nat, +ts: List<&2, Nt.Home>) -> {Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), js, Wk.Walk{ns, hs, k, ts, Mine(x)}) == put(Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), js, Wk.Walk{ns, hs, k, ts, Theirs(x)}), Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}:
  match js:
    case Nil{}:
      {==}
    case Con{Bd.Want{+h, +p}, +rest}:
      %Equal.sym(Wk.Walk<Bd.Book, Es.Obj()>, Wk.Walk.if(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs), h, p, ns, hs, k, ts, Mine(x)), put(Wk.Walk.if(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs), h, p, ns, hs, k, ts, Theirs(x)), Mine(x)), if.twin(Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs), x, h, p, ns, hs, k, ts)) :
        {Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), rest, _) == put(Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), rest, Wk.Walk.if(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs), h, p, ns, hs, k, ts, Theirs(x))), Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}
      any(Wk.Walk.if(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs), h, p, ns, hs, k, ts, Theirs(x)), Theirs(x), Mine(x), if.state(Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs), Theirs(x), h, p, ns, hs, k, ts), v => Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), rest, v),
        +a => +b => +i => +us => round.twin(rest, x, a, b, i, us))

def round.state(js: List<&2, Bd.Want>, +s: Bd.Book, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Es.Obj()>>, +k: Nat, +ts: List<&2, Nt.Home>) -> {state(Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), js, Wk.Walk{ns, hs, k, ts, s})) == s : Bd.Book}:
  match js:
    case Nil{}:
      {==}
    case Con{Bd.Want{+h, +p}, +rest}:
      any.state(Wk.Walk.if(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs), h, p, ns, hs, k, ts, s), s, if.state(Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs), s, h, p, ns, hs, k, ts), v => Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), rest, v),
        +a => +b => +i => +us => round.state(rest, s, a, b, i, us))

def go.twin(n: Nat, ns: List<&2, Bd.Want>, +x: Case, +hs: Hm.Homes<Wk.Seen<Es.Obj()>>, +k: Nat, +ts: List<&2, Nt.Home>) -> {Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), n, Wk.Walk{ns, hs, k, ts, Mine(x)}) == put(Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), n, Wk.Walk{ns, hs, k, ts, Theirs(x)}), Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}:
  match n ns:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+m) Con{+y, +rest}:
      +js = {Con{y, rest} : List<&2, Bd.Want>}
      %Equal.sym(Wk.Walk<Bd.Book, Es.Obj()>, Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), js, Wk.Walk{Nil{}, hs, k, ts, Mine(x)}), put(Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), js, Wk.Walk{Nil{}, hs, k, ts, Theirs(x)}), Mine(x)), round.twin(js, x, Nil{}, hs, k, ts)) :
        {Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, _) == put(Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), js, Wk.Walk{Nil{}, hs, k, ts, Theirs(x)})), Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}
      any(Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), js, Wk.Walk{Nil{}, hs, k, ts, Theirs(x)}), Theirs(x), Mine(x), round.state(js, Theirs(x), Nil{}, hs, k, ts), v => Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, v),
        +a => +b => +i => +us => go.twin(m, a, x, b, i, us))

# More rounds than enough
# -----------------------

def go.more(n: Nat, w: Wk.Walk<Bd.Book, Es.Obj()>, +m: Nat) -> {Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Nat.add(n, m), w) == Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), n, w)) : Wk.Walk<Bd.Book, Es.Obj()>}:
  match n w:
    case 0n _:
      {==}
    case 1n+_ Wk.Walk{Nil{}, +hs, +k, +ts, +st}:
      G.go.done(~Es.Obj(), ~C.Bodies.homes, ~Bd.Book, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, hs, k, ts, st)
    case 1n+p Wk.Walk{Con{+y, +ns}, +hs, +k, +ts, +st}:
      go.more(p, Wk.Walk.round(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Con{y, ns}, Wk.Walk{Nil{}, hs, k, ts, st}), m)

def done.go(w: Wk.Walk<Bd.Book, Es.Obj()>, +m: Nat, d: Boo.True(G.Walk.is_done(Es.Obj(), Bd.Book, w))) -> {Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, w) == w : Wk.Walk<Bd.Book, Es.Obj()>}:
  match w:
    case Wk.Walk{Nil{}, +hs, +k, +ts, +st}:
      Equal.sym(Wk.Walk<Bd.Book, Es.Obj()>, Wk.Walk{Nil{}, hs, k, ts, st}, Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, Wk.Walk{Nil{}, hs, k, ts, st}), G.go.done(~Es.Obj(), ~C.Bodies.homes, ~Bd.Book, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, hs, k, ts, st))
    case Wk.Walk{Con{+y, +ns}, +hs, +k, +ts, +st}:
      K.ff({Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, Wk.Walk{Con{y, ns}, hs, k, ts, st}) == Wk.Walk{Con{y, ns}, hs, k, ts, st} : Wk.Walk<Bd.Book, Es.Obj()>}, d)

# a walk that is done stays so
def more.same(+n: Nat, +w: Wk.Walk<Bd.Book, Es.Obj()>, +m: Nat, d: Boo.True(G.Walk.is_done(Es.Obj(), Bd.Book, Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), n, w)))) -> {Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Nat.add(n, m), w) == Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), n, w) : Wk.Walk<Bd.Book, Es.Obj()>}:
  Equal.trans(Wk.Walk<Bd.Book, Es.Obj()>, Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Nat.add(n, m), w), Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), n, w)), Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), n, w), go.more(n, w, m), done.go(Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), n, w), m, d))

# the rounds of the walk over the book b
def Rounds(+b: Bd.Book) -> Nat:
  1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, Bd.Book.defs(b), 0n))

def Start(ss: List<&2, Nt.Home>, b: Bd.Book) -> Wk.Walk<Bd.Book, Es.Obj()>:
  Wk.Walk{Bd.Homes.wants(ss, None{}, Nil{}), Hm.Homes.none(Wk.Seen<Es.Obj()>), 0n, Nil{}, b}

def done.if(c: Bool, +b: Bd.Book, +ss: List<&2, Nt.Home>, +w: Wk.Walk<Bd.Book, Es.Obj()>, +qs: List<&2, H.Item<Es.Obj()>>, f: G.Between(Es.Obj(), C.Bodies.homes, Bd.Book, w, ss, g => Bo.Obj(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, g), y => q => {y == b : Bd.Book}, qs),
  l: H.Pick(c, Boo.True(G.Walk.is_done(Es.Obj(), Bd.Book, w)), Boo.True(Nat.is_le(Nat.add(Rounds(b), 0n), List.length(&2, H.Item<Es.Obj()>, qs))))) -> Boo.True(G.Walk.is_done(Es.Obj(), Bd.Book, w)):
  match c:
    case True{}:
      l
    case False{}:
      Empty.absurd(Boo.True(G.Walk.is_done(Es.Obj(), Bd.Book, w)), Ok.no.le(Nat.mul(3n, Bd.Trie.size(Bk.Def, Bd.Book.defs(b), 0n)),
        Sk.le.trans(1n+Nat.add(Nat.mul(3n, Bd.Trie.size(Bk.Def, Bd.Book.defs(b), 0n)), 0n), List.length(&2, H.Item<Es.Obj()>, qs), Nat.mul(3n, Bd.Trie.size(Bk.Def, Bd.Book.defs(b), 0n)), l,
          E.ok.few(~Es.Obj(), ~C.Bodies.homes, ~Bd.Book, ~(x => h => Bo.Obj(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, x, h)), ~(x => Bd.Book.defs(x)), ~(+x => +h => St.known.or(Es.Obj(), Bo.Obj(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, x, h), Bp.Home.is_known(h, Bd.Book.defs(x)), +o => e => Bo.known.of(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, x, h, o, e))),
            qs, b, ss, Ok.between.items(~Es.Obj(), ~C.Bodies.homes, Bd.Book, w, ss, g => Bo.Obj(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, g), y => q => {y == b : Bd.Book}, qs, f)))))

def ended.of(+b: Bd.Book, +ss: List<&2, Nt.Home>, +w: Wk.Walk<Bd.Book, Es.Obj()>, h: G.Went(Es.Obj(), C.Bodies.homes, Bd.Book, w, Nat.add(Rounds(b), 0n), ss, g => Bo.Obj(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, g), y => q => {y == b : Bd.Book})) -> Boo.True(G.Walk.is_done(Es.Obj(), Bd.Book, w)):
  (+qs, (f, (c, l))) = h
  done.if(c, b, ss, w, qs, f, l)

# FACT: the walk over a book ends
def ended(+b: Bd.Book, +ss: List<&2, Nt.Home>) -> Boo.True(G.Walk.is_done(Es.Obj(), Bd.Book, Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Rounds(b), Start(ss, b)))):
  ended.of(b, ss, Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Rounds(b), Start(ss, b)),
    G.go.ok(~Es.Obj(), ~C.Bodies.homes, ~Bd.Book, ~Bd.Book, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), ~(x => st => q => {st == x : Bd.Book}), ~(x => h => Bo.Obj(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, x, h)), ~(x => Bd.Book.defs(x)), ~(+x => +st => +h => +p => +qs => i => Bo.get.right(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, x, st, h, p, qs, i)),
      ~(+x => +h => St.known.or(Es.Obj(), Bo.Obj(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, x, h), Bp.Home.is_known(h, Bd.Book.defs(x)), +o => e => Bo.known.of(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, x, h, o, e))),
      Rounds(b), Start(ss, b), b, ss, Nil{}, Ok.start.ok(~Es.Obj(), ~C.Bodies.homes, Bd.Book, ss, b, g => Bo.Obj(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, g), y => q => {y == b : Bd.Book}, {==}), 0n, {==}))

# the walk over the book b from the homes ss
def Whole(+b: Bd.Book, ss: List<&2, Nt.Home>) -> Wk.Walk<Bd.Book, Es.Obj()>:
  Wk.Program.walk(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Bd.Book.defs(b), ss, b)

def whole.is(+b: Bd.Book, +ss: List<&2, Nt.Home>) -> {Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Rounds(b), Start(ss, b)) == Whole(b, ss) : Wk.Walk<Bd.Book, Es.Obj()>}:
  {==}

def start.put(+ss: List<&2, Nt.Home>, +s: Bd.Book, +t: Bd.Book) -> {put(Start(ss, s), t) == Start(ss, t) : Wk.Walk<Bd.Book, Es.Obj()>}:
  {==}

# FACT: the two walks have the same homes in the same order
def whole.twin(+x: Case, +ss: List<&2, Nt.Home>) -> {Whole(Mine(x), ss) == put(Whole(Theirs(x), ss), Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}:
  +n = Rounds(Theirs(x))
  +m = Rounds(Mine(x))
  +a = Start(ss, Theirs(x))
  +b = Start(ss, Mine(x))
  %whole.is(Mine(x), ss) : {_ == put(Whole(Theirs(x), ss), Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}
  %whole.is(Theirs(x), ss) : {Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), m, b) == put(_, Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}
  %more.same(m, b, n, ended(Mine(x), ss)) : {_ == put(Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), n, a), Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}
  %more.same(n, a, m, ended(Theirs(x), ss)) : {Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Nat.add(m, n), b) == put(_, Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}
  %Sk.add.comm(n, m) : {Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), _, b) == put(Wk.Walk.go(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(b => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, b, h)), Nat.add(n, m), a), Mine(x)) : Wk.Walk<Bd.Book, Es.Obj()>}
  go.twin(Nat.add(n, m), Bd.Homes.wants(ss, None{}, Nil{}), x, Hm.Homes.none(Wk.Seen<Es.Obj()>), 0n, Nil{})
