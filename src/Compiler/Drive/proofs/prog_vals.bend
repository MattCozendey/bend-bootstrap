# Programs: what Flow does with values names no new home
# ======================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./rel.bend as R
import ./val_kit.bend as K
import ./prog_homes.bend as H

def Ok(-v: Fl.Val, -ps: List<&2, Fs.Part>) -> Data:
  R.True(H.Val.in(v, ps))

# a value that may not be there
def May.in(m: Maybe<&2, Fl.Val>, +ps: List<&2, Fs.Part>) -> Bool:
  match m:
    case Some{v}:
      H.Val.in(v, ps)
    case None{}:
      True{}

def View.in(m: Maybe<&2, Fl.View>, +ps: List<&2, Fs.Part>) -> Bool:
  match m:
    case Some{Fl.View{_, vs}}:
      H.Val.in(vs, ps)
    case None{}:
      True{}

def Two.in(m: Maybe<&2, Fl.Two>, +ps: List<&2, Fs.Part>) -> Bool:
  match m:
    case Some{Fl.Two{_, a, b}}:
      Bool.and(H.Val.in(a, ps), H.Val.in(b, ps))
    case None{}:
      True{}

# the second of two tests becomes another one
def and.in(a: Bool, -b: Bool, -c: Bool, +h: R.True(Bool.and(a, b)), f: R.True(b) -> R.True(c)) -> R.True(Bool.and(a, c)):
  match a:
    case True{}:
      f(h)
    case False{}:
      h

# Lists
# -----

def at.in(e: Fl.Val, i: Nat, +ps: List<&2, Fs.Part>, h: Ok(e, ps)) -> R.True(May.in(Fl.Val.at(e, i), ps)):
  match e i:
    case Fl.Val.con{+a, +b} 0n:
      K.and.l(H.Val.in(a, ps), H.Val.in(b, ps), h)
    case Fl.Val.con{+a, +b} 1n+p:
      at.in(b, p, ps, K.and.r(H.Val.in(a, ps), H.Val.in(b, ps), h))
    case Fl.Val.lab{_} _:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.tup{_, _, _} _:
      {==}
    case Fl.Val.ctor{_, _} _:
      {==}
    case Fl.Val.nat{_} _:
      {==}
    case Fl.Val.u32{_} _:
      {==}
    case Fl.Val.word{_, _} _:
      {==}
    case Fl.Val.odd{_} _:
      {==}
    case Fl.Val.fun{_, _} _:
      {==}
    case Fl.Val.exp{_, _} _:
      {==}
    case Fl.Val.nil{} _:
      {==}

def snoc.in(e: Fl.Val, +x: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(e, ps), +g: Ok(x, ps)) -> Ok(Fl.Val.snoc(e, x), ps):
  match e:
    case Fl.Val.con{+a, +b}:
      and.in(H.Val.in(a, ps), H.Val.in(b, ps), H.Val.in(Fl.Val.snoc(b, x), ps), h, k => snoc.in(b, x, ps, k, g))
    case Fl.Val.lab{_}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.rfl{}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.opq{}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.tup{_, _, _}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.ctor{_, _}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.nat{_}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.u32{_}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.word{_, _}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.odd{_}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.fun{_, _}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.exp{_, _}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})
    case Fl.Val.nil{}:
      K.and.i(H.Val.in(x, ps), True{}, g, {==})

def append.in(e: Fl.Val, +vs: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(e, ps), +g: Ok(vs, ps)) -> Ok(Fl.Val.append(e, vs), ps):
  match e:
    case Fl.Val.con{+a, +b}:
      and.in(H.Val.in(a, ps), H.Val.in(b, ps), H.Val.in(Fl.Val.append(b, vs), ps), h, k => append.in(b, vs, ps, k, g))
    case Fl.Val.lab{_}:
      g
    case Fl.Val.rfl{}:
      g
    case Fl.Val.opq{}:
      g
    case Fl.Val.tup{_, _, _}:
      g
    case Fl.Val.ctor{_, _}:
      g
    case Fl.Val.nat{_}:
      g
    case Fl.Val.u32{_}:
      g
    case Fl.Val.word{_, _}:
      g
    case Fl.Val.odd{_}:
      g
    case Fl.Val.fun{_, _}:
      g
    case Fl.Val.exp{_, _}:
      g
    case Fl.Val.nil{}:
      g

# Constructors
# ------------

def view.in(v: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(v, ps)) -> R.True(View.in(Fl.Val.view(v), ps)):
  match v:
    case Fl.Val.ctor{_, vs}:
      h
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+_}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+_, WCon{True{}, _}}:
      {==}
    case Fl.Val.word{1n+_, WCon{False{}, _}}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def chain.in(vs: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(vs, ps)) -> Ok(Fl.Val.chain(vs), ps):
  match vs:
    case Fl.Val.con{+a, +b}:
      and.in(H.Val.in(a, ps), H.Val.in(b, ps), H.Val.in(Fl.Val.chain(b), ps), h, k => chain.in(b, ps, k))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def two.of(m: Maybe<&2, Fl.View>, +ps: List<&2, Fs.Part>, h: R.True(View.in(m, ps))) -> R.True(Two.in(Fl.View.two(m), ps)):
  match m:
    case Some{Fl.View{_, vs}}:
      chain.in(vs, ps, h)
    case None{}:
      {==}

def two.in(+v: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(v, ps)) -> R.True(Two.in(Fl.Val.two(v), ps)):
  match v:
    case Fl.Val.tup{_, _, _}:
      h
    case Fl.Val.lab{_}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.rfl{}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.opq{}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.ctor{_, _}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.nat{_}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.u32{_}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.word{_, _}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.odd{_}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.fun{_, _}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.exp{_, _}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.nil{}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))
    case Fl.Val.con{_, _}:
      two.of(Fl.Val.view(v), ps, view.in(v, ps, h))

# Fields
# ------

def end.in(ok: Bool, +ps: List<&2, Fs.Part>) -> R.True(May.in(Fl.Fields.end(ok), ps)):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def ctor.in(ok: Bool, +vs: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(vs, ps)) -> R.True(May.in(Fl.Fields.ctor(ok, vs), ps)):
  match ok:
    case True{}:
      h
    case False{}:
      {==}

def fields.view(m: Maybe<&2, Fl.View>, +n: Nat, +ps: List<&2, Fs.Part>, h: R.True(View.in(m, ps))) -> R.True(May.in(Fl.Fields.view(m, n), ps)):
  match m:
    case Some{Fl.View{+k, +vs}}:
      ctor.in(Nat.is_lt(Fl.Val.length(vs), n), Fl.Val.con{Fl.Val.lab{k}, vs}, ps, h)
    case None{}:
      {==}

def map.con(m: Maybe<&2, Fl.Val>, +a: Fl.Val, +ps: List<&2, Fs.Part>, +h: Ok(a, ps), g: R.True(May.in(m, ps))) -> R.True(May.in(Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, m), ps)):
  match m:
    case Some{+vs}:
      K.and.i(H.Val.in(a, ps), H.Val.in(vs, ps), h, g)
    case None{}:
      {==}

def fields.in(n: Nat, +v: Fl.Val, +ps: List<&2, Fs.Part>, +h: Ok(v, ps)) -> R.True(May.in(Fl.Val.fields(n, v), ps)):
  match n v:
    case 0n Fl.Val.lab{+k}:
      end.in(Sd.Name.is_eq(k, Pg.Program.name.unit()), ps)
    case 1n+_ Fl.Val.lab{+k}:
      end.in(Sd.Name.is_eq(k, Pg.Program.name.unit()), ps)
    case 0n Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case 0n Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case 0n Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case 1n+_ Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case 1n+p Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      map.con(Fl.Val.fields(p, b), a, ps, K.and.l(H.Val.in(a, ps), H.Val.in(b, ps), h), fields.in(p, b, ps, K.and.r(H.Val.in(a, ps), H.Val.in(b, ps), h)))
    case 1n+p Fl.Val.tup{Bk.Quan.Q2{}, +a, +b}:
      map.con(Fl.Val.fields(p, b), a, ps, K.and.l(H.Val.in(a, ps), H.Val.in(b, ps), h), fields.in(p, b, ps, K.and.r(H.Val.in(a, ps), H.Val.in(b, ps), h)))
    case 0n Fl.Val.rfl{}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.opq{}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.ctor{_, _}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.nat{_}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.u32{_}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.word{_, _}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.odd{_}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.fun{_, _}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.exp{_, _}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.nil{}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 0n Fl.Val.con{_, _}:
      fields.view(Fl.Val.view(v), 0n, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.rfl{}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.opq{}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.ctor{_, _}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.nat{_}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.u32{_}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.word{_, _}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.odd{_}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.fun{_, _}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.exp{_, _}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.nil{}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))
    case 1n+(+p) Fl.Val.con{_, _}:
      fields.view(Fl.Val.view(v), 1n+p, ps, view.in(v, ps, h))

def norm.of(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +ps: List<&2, Fs.Part>, h: R.True(May.in(m, ps))) -> Ok(Fl.Norm.of(k, m), ps):
  match m:
    case Some{vs}:
      h
    case None{}:
      {==}

def norm.in(+v: Fl.Val, +ps: List<&2, Fs.Part>, +h: Ok(v, ps)) -> R.True(May.in(Fl.Val.norm(v), ps)):
  match v:
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.lab{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.ctor{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nat{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.word{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.con{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{+k}, +b}:
      norm.of(Fl.Val.fields(15n, b), k, ps, fields.in(15n, b, ps, h))
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.lab{+k}, +b}:
      norm.of(Fl.Val.fields(15n, b), k, ps, fields.in(15n, b, ps, h))
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.ctor{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nat{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.word{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.con{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.ctor{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nat{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.word{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.con{_, _}, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      h
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

# Constructors that become numbers
# --------------------------------

def pack.nat(top: Bool, +n: Nat, +k: List<&2, Word(8n)>, +vs: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(vs, ps)) -> Ok(Fl.Pack.nat(top, n, k, vs), ps):
  match top:
    case True{}:
      h
    case False{}:
      {==}

def pack.if(b: Maybe<&2, Bool>, +n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(vs, ps)) -> Ok(Fl.Pack.con.if(b, n, w, k, vs), ps):
  match b:
    case Some{_}:
      {==}
    case None{}:
      h

def pack.con(small: Bool, +j: List<&2, Word(8n)>, +n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(vs, ps)) -> Ok(Fl.Pack.con(small, j, n, w, k, vs), ps):
  match small:
    case True{}:
      pack.if(Pg.Program.unbit(j), n, w, k, vs, ps, h)
    case False{}:
      h

def pack.u32(n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(vs, ps)) -> Ok(Fl.Pack.u32(n, w, k, vs), ps):
  match n:
    case 0n:
      h
    case 1n:
      h
    case 2n:
      h
    case 3n:
      h
    case 4n:
      h
    case 5n:
      h
    case 6n:
      h
    case 7n:
      h
    case 8n:
      h
    case 9n:
      h
    case 10n:
      h
    case 11n:
      h
    case 12n:
      h
    case 13n:
      h
    case 14n:
      h
    case 15n:
      h
    case 16n:
      h
    case 17n:
      h
    case 18n:
      h
    case 19n:
      h
    case 20n:
      h
    case 21n:
      h
    case 22n:
      h
    case 23n:
      h
    case 24n:
      h
    case 25n:
      h
    case 26n:
      h
    case 27n:
      h
    case 28n:
      h
    case 29n:
      h
    case 30n:
      h
    case 31n:
      h
    case 32n:
      {==}
    case 33n+_:
      h

def pack.of(s: Nt.Special, +k: List<&2, Word(8n)>, +vs: Fl.Val, +ps: List<&2, Fs.Part>, +h: Ok(vs, ps)) -> Ok(Fl.Val.pack.of(s, k, vs), ps):
  match s vs:
    case Nt.Special.zero{} Fl.Val.nil{}:
      {==}
    case Nt.Special.zero{} Fl.Val.lab{_}:
      h
    case Nt.Special.zero{} Fl.Val.rfl{}:
      h
    case Nt.Special.zero{} Fl.Val.opq{}:
      h
    case Nt.Special.zero{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.zero{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.zero{} Fl.Val.nat{_}:
      h
    case Nt.Special.zero{} Fl.Val.u32{_}:
      h
    case Nt.Special.zero{} Fl.Val.word{_, _}:
      h
    case Nt.Special.zero{} Fl.Val.odd{_}:
      h
    case Nt.Special.zero{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.zero{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.zero{} Fl.Val.con{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{+n}, Fl.Val.nil{}}:
      pack.nat(Nt.Nat.is_top(n), n, k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}, ps, h)
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.lab{_}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.rfl{}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.opq{}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.tup{_, _, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.ctor{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.nat{_}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.u32{_}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.word{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.odd{_}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.fun{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.exp{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.con{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.lab{_}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.rfl{}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.opq{}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.u32{_}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.word{_, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.odd{_}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.fun{_, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.exp{_, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nil{}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.con{_, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.lab{_}:
      h
    case Nt.Special.succ{} Fl.Val.rfl{}:
      h
    case Nt.Special.succ{} Fl.Val.opq{}:
      h
    case Nt.Special.succ{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.succ{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.nat{_}:
      h
    case Nt.Special.succ{} Fl.Val.u32{_}:
      h
    case Nt.Special.succ{} Fl.Val.word{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.odd{_}:
      h
    case Nt.Special.succ{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.nil{}:
      h
    case Nt.Special.wnil{} Fl.Val.nil{}:
      {==}
    case Nt.Special.wnil{} Fl.Val.lab{_}:
      h
    case Nt.Special.wnil{} Fl.Val.rfl{}:
      h
    case Nt.Special.wnil{} Fl.Val.opq{}:
      h
    case Nt.Special.wnil{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.wnil{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.wnil{} Fl.Val.nat{_}:
      h
    case Nt.Special.wnil{} Fl.Val.u32{_}:
      h
    case Nt.Special.wnil{} Fl.Val.word{_, _}:
      h
    case Nt.Special.wnil{} Fl.Val.odd{_}:
      h
    case Nt.Special.wnil{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.wnil{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.wnil{} Fl.Val.con{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{+j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{+n, +w}, Fl.Val.nil{}}}:
      pack.con(Nat.is_lt(n, 32n), j, n, w, k, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, ps, h)
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.lab{_}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.rfl{}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.opq{}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.tup{_, _, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.ctor{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.nat{_}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.u32{_}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.word{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.odd{_}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.fun{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.exp{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.con{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.lab{_}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.rfl{}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.opq{}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.tup{_, _, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.ctor{_, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.nat{_}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.u32{_}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.odd{_}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.fun{_, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.exp{_, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.nil{}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.con{_, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.lab{_}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.rfl{}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.opq{}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.tup{_, _, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.ctor{_, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.nat{_}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.u32{_}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.word{_, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.odd{_}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.fun{_, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.exp{_, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.nil{}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.lab{_}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.rfl{}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.opq{}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nat{_}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.u32{_}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.word{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.odd{_}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.fun{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.exp{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.con{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.lab{_}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.rfl{}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.opq{}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.nat{_}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.u32{_}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.word{_, _}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.odd{_}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.fun{_, _}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.exp{_, _}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.nil{}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.con{_, _}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.lab{_}:
      h
    case Nt.Special.wcon{} Fl.Val.rfl{}:
      h
    case Nt.Special.wcon{} Fl.Val.opq{}:
      h
    case Nt.Special.wcon{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.wcon{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.nat{_}:
      h
    case Nt.Special.wcon{} Fl.Val.u32{_}:
      h
    case Nt.Special.wcon{} Fl.Val.word{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.odd{_}:
      h
    case Nt.Special.wcon{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.nil{}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{+n, +w}, Fl.Val.nil{}}:
      pack.u32(n, w, k, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}, ps, h)
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.lab{_}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.rfl{}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.opq{}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.tup{_, _, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.ctor{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.nat{_}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.u32{_}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.word{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.odd{_}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.fun{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.exp{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.con{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.lab{_}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.rfl{}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.opq{}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.nat{_}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.u32{_}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.odd{_}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.fun{_, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.exp{_, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.nil{}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.con{_, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.lab{_}:
      h
    case Nt.Special.u32{} Fl.Val.rfl{}:
      h
    case Nt.Special.u32{} Fl.Val.opq{}:
      h
    case Nt.Special.u32{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.u32{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.u32{} Fl.Val.nat{_}:
      h
    case Nt.Special.u32{} Fl.Val.u32{_}:
      h
    case Nt.Special.u32{} Fl.Val.word{_, _}:
      h
    case Nt.Special.u32{} Fl.Val.odd{_}:
      h
    case Nt.Special.u32{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.u32{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.u32{} Fl.Val.nil{}:
      h
    case Nt.Special.none{} _:
      h

def pack.in(+k: List<&2, Word(8n)>, +vs: Fl.Val, +ps: List<&2, Fs.Part>, h: Ok(vs, ps)) -> Ok(Fl.Val.pack(k, vs), ps):
  pack.of(Nt.Special.of(k), k, vs, ps, h)

# Operations
# ----------

def atom.in(+e: Fl.Val, a: Fl.Atom, +ps: List<&2, Fs.Part>, h: Ok(e, ps), g: R.True(H.Atom.in(a, ps))) -> R.True(May.in(Fl.Atom.val(e, a), ps)):
  match a:
    case Fl.Atom.loc{+i}:
      at.in(e, i, ps, h)
    case Fl.Atom.imm{+v}:
      g

def con.in(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, +ps: List<&2, Fs.Part>, h: R.True(May.in(m, ps)), g: R.True(May.in(n, ps))) -> R.True(May.in(Fl.Atom.vals.con(m, n), ps)):
  match m n:
    case Some{+x} Some{+xs}:
      K.and.i(H.Val.in(x, ps), H.Val.in(xs, ps), h, g)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def atoms.in(as: List<&2, Fl.Atom>, +e: Fl.Val, +ps: List<&2, Fs.Part>, +h: Ok(e, ps), +g: R.True(H.Atoms.in(as, ps))) -> R.True(May.in(Fl.Atom.vals(e, as), ps)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      con.in(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), ps, atom.in(e, a, ps, h, K.and.l(H.Atom.in(a, ps), H.Atoms.in(rest, ps), g)), atoms.in(rest, e, ps, h, K.and.r(H.Atom.in(a, ps), H.Atoms.in(rest, ps), g)))

def num.in(z: Nt.Number, +ps: List<&2, Fs.Part>) -> Ok(Fl.Number.val(z), ps):
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

def prim.num(m: Maybe<&2, Nt.Number>, +ps: List<&2, Fs.Part>) -> R.True(May.in(Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), m), ps)):
  match m:
    case Some{z}:
      num.in(z, ps)
    case None{}:
      {==}

def prim.of(m: Maybe<&2, Nt.Number>, +p: Nt.Prim, +y: Nt.Number, +ps: List<&2, Fs.Part>) -> R.True(May.in(Maybe.bind(&2, Nt.Number, Fl.Val, m, x => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, x, y))), ps)):
  match m:
    case Some{x}:
      prim.num(Nt.Prim.run(p, x, y), ps)
    case None{}:
      {==}

def prim.in(+p: Nt.Prim, +a: Fl.Val, +b: Fl.Val, +ps: List<&2, Fs.Part>) -> R.True(May.in(Fl.Prim.run(p, a, b), ps)):
  prim.of(Fl.Val.number(a), p, Fl.Number.or(Fl.Val.number(b)), ps)

# two values, and what f makes of them
def val2.in(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +ps: List<&2, Fs.Part>, h: R.True(May.in(m, ps)), g: R.True(May.in(n, ps)), k: @+x: Fl.Val -> @+y: Fl.Val -> Ok(x, ps) -> Ok(y, ps) -> R.True(May.in(f(x, y), ps))) ->
  R.True(May.in(Maybe.bind(&2, Fl.Val, Fl.Val, m, x => Maybe.bind(&2, Fl.Val, Fl.Val, n, y => f(x, y))), ps)):
  match m n:
    case Some{+x} Some{+y}:
      k(x, y, h, g)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def map.in(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val, +ps: List<&2, Fs.Part>, h: R.True(May.in(m, ps)), k: @+x: Fl.Val -> Ok(x, ps) -> Ok(f(x), ps)) -> R.True(May.in(Maybe.map(&2, Fl.Val, Fl.Val, f, m), ps)):
  match m:
    case Some{+x}:
      k(x, h)
    case None{}:
      {==}

def pick.in(c: Maybe<&2, Bool>, +e: Fl.Val, +x: Fl.Atom, +y: Fl.Atom, +ps: List<&2, Fs.Part>, h: R.True(May.in(Fl.Atom.val(e, x), ps)), g: R.True(May.in(Fl.Atom.val(e, y), ps))) ->
  R.True(May.in(Maybe.bind(&2, Bool, Fl.Val, c, b => Fl.Atom.val(e, Fl.Pick.atom(b, x, y))), ps)):
  match c:
    case Some{True{}}:
      h
    case Some{False{}}:
      g
    case None{}:
      {==}

def op.in(o: Fl.Op, +e: Fl.Val, +ps: List<&2, Fs.Part>, +h: Ok(e, ps), +g: R.True(H.Op.in(o, ps))) -> R.True(May.in(Fl.Op.run(o, e), ps)):
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      val2.in(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.tup{q, x, y}}, ps, atom.in(e, a, ps, h, K.and.l(H.Atom.in(a, ps), H.Atom.in(b, ps), g)), atom.in(e, b, ps, h, K.and.r(H.Atom.in(a, ps), H.Atom.in(b, ps), g)),
        x => y => i => j => K.and.i(H.Val.in(x, ps), H.Val.in(y, ps), i, j))
    case Fl.Op.con{+a, +b}:
      val2.in(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.con{x, y}}, ps, atom.in(e, a, ps, h, K.and.l(H.Atom.in(a, ps), H.Atom.in(b, ps), g)), atom.in(e, b, ps, h, K.and.r(H.Atom.in(a, ps), H.Atom.in(b, ps), g)),
        x => y => i => j => K.and.i(H.Val.in(x, ps), H.Val.in(y, ps), i, j))
    case Fl.Op.ctor{+k, +as}:
      map.in(Fl.Atom.vals(e, as), vs => Fl.Val.pack(k, vs), ps, atoms.in(as, e, ps, h, g), vs => i => pack.in(k, vs, ps, i))
    case Fl.Op.fun{+f, +as}:
      map.in(Fl.Atom.vals(e, as), vs => Fl.Val.fun{f, vs}, ps, atoms.in(as, e, ps, h, K.and.r(H.Fn.in(f, ps), H.Atoms.in(as, ps), g)), vs => i => K.and.i(H.Fn.in(f, ps), H.Val.in(vs, ps), K.and.l(H.Fn.in(f, ps), H.Atoms.in(as, ps), g), i))
    case Fl.Op.exp{+f, +as}:
      map.in(Fl.Atom.vals(e, as), vs => Fl.Val.exp{f, vs}, ps, atoms.in(as, e, ps, h, K.and.r(H.Fn.in(f, ps), H.Atoms.in(as, ps), g)), vs => i => K.and.i(H.Fn.in(f, ps), H.Val.in(vs, ps), K.and.l(H.Fn.in(f, ps), H.Atoms.in(as, ps), g), i))
    case Fl.Op.prim{+p, +a, +b}:
      val2.in(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Prim.run(p, x, y), ps, atom.in(e, a, ps, h, K.and.l(H.Atom.in(a, ps), H.Atom.in(b, ps), g)), atom.in(e, b, ps, h, K.and.r(H.Atom.in(a, ps), H.Atom.in(b, ps), g)),
        x => y => i => j => prim.in(p, x, y, ps))
    case Fl.Op.pick{+l, +a, +b, +x, +y}:
      pick.in(Fl.Rel.maybe(l, Fl.Atom.val(e, a), Fl.Atom.val(e, b)), e, x, y, ps,
        atom.in(e, x, ps, h, K.and.l(H.Atom.in(x, ps), H.Atom.in(y, ps), K.and.r(H.Atom.in(b, ps), Bool.and(H.Atom.in(x, ps), H.Atom.in(y, ps)), K.and.r(H.Atom.in(a, ps), Bool.and(H.Atom.in(b, ps), Bool.and(H.Atom.in(x, ps), H.Atom.in(y, ps))), g)))),
        atom.in(e, y, ps, h, K.and.r(H.Atom.in(x, ps), H.Atom.in(y, ps), K.and.r(H.Atom.in(b, ps), Bool.and(H.Atom.in(x, ps), H.Atom.in(y, ps)), K.and.r(H.Atom.in(a, ps), Bool.and(H.Atom.in(b, ps), Bool.and(H.Atom.in(x, ps), H.Atom.in(y, ps))), g)))))
