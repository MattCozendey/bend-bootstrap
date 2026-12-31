# roles: what Flow does with values gives no new label
# ====================================================
#
# ../../../../Compiler/Drive/proofs/prog_vals.bend, for the labels of label_in.bend in place of the homes.

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/val_kit.bend as K
import ./label_in.bend as H
import ../../../../Compiler/Flow/proofs/view.bend as Vf
import ../../../../Shared/proofs/nums.bend as Nu

def Ok(-v: Fl.Val, -bk: H.Ks()) -> Data:
  R.True(H.Val.has(v, bk))

# a value that may not be there
def May.in(m: Maybe<&2, Fl.Val>, +bk: H.Ks()) -> Bool:
  match m:
    case Some{v}:
      H.Val.has(v, bk)
    case None{}:
      True{}

def View.in(m: Maybe<&2, Fl.View>, +bk: H.Ks()) -> Bool:
  match m:
    case Some{Fl.View{+k, vs}}:
      Bool.and(H.mem(bk, k), H.Val.has(vs, bk))
    case None{}:
      True{}

def Two.in(m: Maybe<&2, Fl.Two>, +bk: H.Ks()) -> Bool:
  match m:
    case Some{Fl.Two{_, a, b}}:
      Bool.and(H.Val.has(a, bk), H.Val.has(b, bk))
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

def at.go(i: Nat, e: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(e, bk)) -> R.True(May.in(Fl.Val.at(e, i), bk)):
  match i:
    case 0n:
      Vf.val.at.f(12n, Maybe<&2, Fl.Val>, e, u => Fl.Val.at(u, 0n), _ => None{}, u => r => Ok(u, bk) -> R.True(May.in(r, bk)), _ => _ => {==}, {==},
        a => b => h0 => K.and.l(H.Val.has(a, bk), H.Val.has(b, bk), h0))(h)
    case 1n+p:
      Vf.val.at.f(12n, Maybe<&2, Fl.Val>, e, u => Fl.Val.at(u, 1n+p), _ => None{}, u => r => Ok(u, bk) -> R.True(May.in(r, bk)), _ => _ => {==}, {==},
        a => b => h0 => at.go(p, b, bk, ps, K.and.r(H.Val.has(a, bk), H.Val.has(b, bk), h0)))(h)

def at.in(e: Fl.Val, i: Nat, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(e, bk)) -> R.True(May.in(Fl.Val.at(e, i), bk)):
  at.go(i, e, bk, ps, h)

def snoc.in(e: Fl.Val, +x: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(e, bk), +g: Ok(x, bk)) -> Ok(Fl.Val.snoc(e, x), bk):
  match e h:
    case Fl.Val.con{+a, +b} +h:
      K.and.i(H.Val.has(a, bk), H.Val.has(Fl.Val.snoc(b, x), bk), K.and.l(H.Val.has(a, bk), H.Val.has(b, bk), h), snoc.in(b, x, bk, ps, K.and.r(H.Val.has(a, bk), H.Val.has(b, bk), h), g))
    case Fl.Val.lab{_} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.rfl{} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.opq{} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.tup{_, _, _} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.ctor{_, _} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.nat{_} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.u32{_} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.word{_, _} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.odd{_} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.fun{_, _} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.exp{_, _} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})
    case Fl.Val.nil{} _:
      K.and.i(H.Val.has(x, bk), True{}, g, {==})

def append.in(e: Fl.Val, +vs: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(e, bk), +g: Ok(vs, bk)) -> Ok(Fl.Val.append(e, vs), bk):
  match e h:
    case Fl.Val.con{+a, +b} +h:
      K.and.i(H.Val.has(a, bk), H.Val.has(Fl.Val.append(b, vs), bk), K.and.l(H.Val.has(a, bk), H.Val.has(b, bk), h), append.in(b, vs, bk, ps, K.and.r(H.Val.has(a, bk), H.Val.has(b, bk), h), g))
    case Fl.Val.lab{_} _:
      g
    case Fl.Val.rfl{} _:
      g
    case Fl.Val.opq{} _:
      g
    case Fl.Val.tup{_, _, _} _:
      g
    case Fl.Val.ctor{_, _} _:
      g
    case Fl.Val.nat{_} _:
      g
    case Fl.Val.u32{_} _:
      g
    case Fl.Val.word{_, _} _:
      g
    case Fl.Val.odd{_} _:
      g
    case Fl.Val.fun{_, _} _:
      g
    case Fl.Val.exp{_, _} _:
      g
    case Fl.Val.nil{} _:
      g

# Constructors
# ------------

def view.in(v: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(v, bk)) -> R.True(View.in(Fl.Val.view(v), bk)):
  match v:
    case Fl.Val.ctor{_, _}:
      h
    case Fl.Val.nat{0n}:
      K.and.i(H.mem(bk, Nt.Name.zero()), H.Val.has(Fl.Val.nil{}, bk), H.base.at(5n, Nt.Name.zero(), bk, {==}, ps), {==})
    case Fl.Val.nat{1n+(+n)}:
      K.and.i(H.mem(bk, Nt.Name.succ()), H.Val.has(Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}, bk), H.base.at(6n, Nt.Name.succ(), bk, {==}, ps), {==})
    case Fl.Val.u32{U32{+w}}:
      K.and.i(H.mem(bk, Nt.Name.u32()), H.Val.has(Fl.Val.con{Fl.Val.word{32n, w}, Fl.Val.nil{}}, bk), H.base.at(7n, Nt.Name.u32(), bk, {==}, ps), {==})
    case Fl.Val.word{0n, _}:
      K.and.i(H.mem(bk, Pg.Program.name.wnil()), H.Val.has(Fl.Val.nil{}, bk), H.base.at(8n, Pg.Program.name.wnil(), bk, {==}, ps), {==})
    case Fl.Val.word{1n+(+n), WCon{True{}, +w}}:
      K.and.i(H.mem(bk, Pg.Program.name.wcon()), H.Val.has(Fl.Val.con{Fl.Val.bool(True{}), Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, bk), H.base.at(9n, Pg.Program.name.wcon(), bk, {==}, ps), K.and.i(H.Val.has(Fl.Val.bool(True{}), bk), H.Val.has(Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}, bk), K.and.i(H.mem(bk, Nt.Name.bool(True{})), True{}, H.base.at(1n, Nt.Name.bool(True{}), bk, {==}, ps), {==}), {==}))
    case Fl.Val.word{1n+(+n), WCon{False{}, +w}}:
      K.and.i(H.mem(bk, Pg.Program.name.wcon()), H.Val.has(Fl.Val.con{Fl.Val.bool(False{}), Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, bk), H.base.at(9n, Pg.Program.name.wcon(), bk, {==}, ps), K.and.i(H.Val.has(Fl.Val.bool(False{}), bk), H.Val.has(Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}, bk), K.and.i(H.mem(bk, Nt.Name.bool(False{})), True{}, H.base.at(0n, Nt.Name.bool(False{}), bk, {==}, ps), {==}), {==}))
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

def chain.in(e: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(e, bk)) -> Ok(Fl.Val.chain(e), bk):
  match e h:
    case Fl.Val.con{+a, +b} +h:
      K.and.i(H.Val.has(a, bk), H.Val.has(Fl.Val.chain(b), bk), K.and.l(H.Val.has(a, bk), H.Val.has(b, bk), h), chain.in(b, bk, ps, K.and.r(H.Val.has(a, bk), H.Val.has(b, bk), h)))
    case Fl.Val.lab{_} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.rfl{} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.opq{} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.tup{_, _, _} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.ctor{_, _} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.nat{_} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.u32{_} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.word{_, _} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.odd{_} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.fun{_, _} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.exp{_, _} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)
    case Fl.Val.nil{} _:
      H.base.at(4n, Pg.Program.name.unit(), bk, {==}, ps)

def two.of(m: Maybe<&2, Fl.View>, +bk: H.Ks(), +ps: H.Base(bk), +h: R.True(View.in(m, bk))) -> R.True(Two.in(Fl.View.two(m), bk)):
  match m:
    case Some{Fl.View{+k, +vs}}:
      and.in(H.mem(bk, k), H.Val.has(vs, bk), H.Val.has(Fl.Val.chain(vs), bk), h, g => chain.in(vs, bk, ps, g))
    case None{}:
      {==}

def two.in(+v: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(v, bk)) -> R.True(Two.in(Fl.Val.two(v), bk)):
  Vf.val.at.f(3n, Maybe<&2, Fl.Two>, v, u => Fl.Val.two(u), u => Fl.View.two(Fl.Val.view(u)), u => r => Ok(u, bk) -> R.True(Two.in(r, bk)), u => h0 => two.of(Fl.Val.view(u), bk, ps, view.in(u, bk, ps, h0)), {==},
    _ => _ => _ => h0 => h0)(h)

# the pair that v is stored as
def pair.in(v: Fl.Val, -bk: H.Ks(), -ps: H.Base(bk), h: Ok(v, bk)) -> R.True(Two.in(Fl.Val.pair(v), bk)):
  Vf.val.at.f(3n, Maybe<&2, Fl.Two>, v, u => Fl.Val.pair(u), _ => None{}, u => r => Ok(u, bk) -> R.True(Two.in(r, bk)), _ => _ => {==}, {==},
    _ => _ => _ => h0 => h0)(h)

# Fields
# ------

def end.in(ok: Bool, +bk: H.Ks(), +ps: H.Base(bk)) -> R.True(May.in(Fl.Fields.end(ok), bk)):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def ctor.in(ok: Bool, +vs: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(vs, bk)) -> R.True(May.in(Fl.Fields.ctor(ok, vs), bk)):
  match ok:
    case True{}:
      h
    case False{}:
      {==}

def fields.view(m: Maybe<&2, Fl.View>, +n: Nat, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(View.in(m, bk))) -> R.True(May.in(Fl.Fields.view(m, n), bk)):
  match m:
    case Some{Fl.View{+k, +vs}}:
      ctor.in(Nat.is_lt(Fl.Val.length(vs), n), Fl.Val.con{Fl.Val.lab{k}, vs}, bk, ps, h)
    case None{}:
      {==}

def map.con(m: Maybe<&2, Fl.Val>, +a: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h: Ok(a, bk), g: R.True(May.in(m, bk))) -> R.True(May.in(Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, m), bk)):
  match m:
    case Some{+vs}:
      K.and.i(H.Val.has(a, bk), H.Val.has(vs, bk), h, g)
    case None{}:
      {==}

def fields.tup0(q: Bk.Quan, -a: Fl.Val, -b: Fl.Val, -bk: H.Ks(), -ps: H.Base(bk)) -> R.True(May.in(Fl.Val.fields(0n, Fl.Val.tup{q, a, b}), bk)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def fields.tup1(q: Bk.Quan, +p: Nat, +a: Fl.Val, +b: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h0: Ok(Fl.Val.tup{q, a, b}, bk),
  rec: Ok(b, bk) -> R.True(May.in(Fl.Val.fields(p, b), bk))) -> R.True(May.in(Fl.Val.fields(1n+p, Fl.Val.tup{q, a, b}), bk)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      map.con(Fl.Val.fields(p, b), a, bk, ps, K.and.l(H.Val.has(a, bk), H.Val.has(b, bk), h0), rec(K.and.r(H.Val.has(a, bk), H.Val.has(b, bk), h0)))
    case Bk.Quan.Q2{}:
      map.con(Fl.Val.fields(p, b), a, bk, ps, K.and.l(H.Val.has(a, bk), H.Val.has(b, bk), h0), rec(K.and.r(H.Val.has(a, bk), H.Val.has(b, bk), h0)))

def fields.in(n: Nat, +v: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h: Ok(v, bk)) -> R.True(May.in(Fl.Val.fields(n, v), bk)):
  match n:
    case 0n:
      Vf.val.at.f2(0n, 3n, Maybe<&2, Fl.Val>, v, u => Fl.Val.fields(0n, u), u => Fl.Fields.view(Fl.Val.view(u), 0n), u => r => Ok(u, bk) -> R.True(May.in(r, bk)),
        u => h0 => fields.view(Fl.Val.view(u), 0n, bk, ps, view.in(u, bk, ps, h0)), {==},
        k => _ => end.in(Sd.Name.is_eq(k, Pg.Program.name.unit()), bk, ps),
        q => a => b => _ => fields.tup0(q, a, b, bk, ps))(h)
    case 1n+(+p):
      Vf.val.at.f2(0n, 3n, Maybe<&2, Fl.Val>, v, u => Fl.Val.fields(1n+p, u), u => Fl.Fields.view(Fl.Val.view(u), 1n+p), u => r => Ok(u, bk) -> R.True(May.in(r, bk)),
        u => h0 => fields.view(Fl.Val.view(u), 1n+p, bk, ps, view.in(u, bk, ps, h0)), {==},
        k => _ => end.in(Sd.Name.is_eq(k, Pg.Program.name.unit()), bk, ps),
        q => a => b => h0 => fields.tup1(q, p, a, b, bk, ps, h0, hb => fields.in(p, b, bk, ps, hb)))(h)

def norm.of(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +bk: H.Ks(), +ps: H.Base(bk), +l: R.True(H.mem(bk, k)), h: R.True(May.in(m, bk))) -> Ok(Fl.Norm.of(k, m), bk):
  match m:
    case Some{+vs}:
      K.and.i(H.mem(bk, k), H.Val.has(vs, bk), l, h)
    case None{}:
      l

def norm.tup(q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h0: Ok(Fl.Val.tup{q, a, b}, bk)) -> R.True(May.in(Fl.Val.norm(Fl.Val.tup{q, a, b}), bk)):
  match q:
    case Bk.Quan.Q0{}:
      Vf.val.at.f(13n, Maybe<&2, Fl.Val>, a, x => Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q0{}, x, b}), _ => None{}, _ => r => R.True(May.in(r, bk)), _ => {==}, {==}, Unit{})
    case Bk.Quan.Q1{}:
      Vf.val.at.f(0n, Maybe<&2, Fl.Val>, a, x => Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q1{}, x, b}), _ => None{}, x => r => @+g: Ok(Fl.Val.tup{Bk.Quan.Q1{}, x, b}, bk) -> R.True(May.in(r, bk)), _ => _ => {==}, {==},
        +k => +h1 => norm.of(Fl.Val.fields(15n, b), k, bk, ps, K.and.l(H.mem(bk, k), H.Val.has(b, bk), h1), fields.in(15n, b, bk, ps, K.and.r(H.mem(bk, k), H.Val.has(b, bk), h1))))(h0)
    case Bk.Quan.Q2{}:
      Vf.val.at.f(0n, Maybe<&2, Fl.Val>, a, x => Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q2{}, x, b}), _ => None{}, x => r => @+g: Ok(Fl.Val.tup{Bk.Quan.Q2{}, x, b}, bk) -> R.True(May.in(r, bk)), _ => _ => {==}, {==},
        +k => +h1 => norm.of(Fl.Val.fields(15n, b), k, bk, ps, K.and.l(H.mem(bk, k), H.Val.has(b, bk), h1), fields.in(15n, b, bk, ps, K.and.r(H.mem(bk, k), H.Val.has(b, bk), h1))))(h0)

def norm.in(+v: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h: Ok(v, bk)) -> R.True(May.in(Fl.Val.norm(v), bk)):
  Vf.val.at.f2(3n, 4n, Bool, v, u => May.in(Fl.Val.norm(u), bk), _ => True{}, u => r => Ok(u, bk) -> R.True(r), _ => _ => {==}, {==},
    q => a => b => h0 => norm.tup(q, a, b, bk, ps, h0),
    _ => _ => h0 => h0)(h)

# Constructors that become numbers
# --------------------------------

def pack.nat(top: Bool, +n: Nat, +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(Fl.Val.ctor{k, vs}, bk)) -> Ok(Fl.Pack.nat(top, n, k, vs), bk):
  match top:
    case True{}:
      h
    case False{}:
      {==}

def pack.if(b: Maybe<&2, Bool>, +n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(Fl.Val.ctor{k, vs}, bk)) -> Ok(Fl.Pack.con.if(b, n, w, k, vs), bk):
  match b:
    case Some{_}:
      {==}
    case None{}:
      h

def pack.con(small: Bool, +j: List<&2, Word(8n)>, +n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(Fl.Val.ctor{k, vs}, bk)) -> Ok(Fl.Pack.con(small, j, n, w, k, vs), bk):
  match small:
    case True{}:
      pack.if(Pg.Program.unbit(j), n, w, k, vs, bk, ps, h)
    case False{}:
      h

def pack.u32(n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(Fl.Val.ctor{k, vs}, bk)) -> Ok(Fl.Pack.u32(n, w, k, vs), bk):
  Vf.pack.u32.elim(n, w, k, _ => _ => vs, _ => _ => r => Ok(r, bk), _ => {==}, _ => _ => _ => h)

def pack.of(s: Nt.Special, +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h: Ok(Fl.Val.ctor{k, vs}, bk)) -> Ok(Fl.Val.pack.of(s, k, vs), bk):
  Vf.pack.elim(s, k, vs, _ => u => r => Ok(Fl.Val.ctor{k, u}, bk) -> Ok(r, bk),
    _ => {==},
    n => h0 => pack.nat(Nt.Nat.is_top(n), n, k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}, bk, ps, h0),
    _ => {==},
    j => n => w => h0 => pack.con(Nat.is_lt(n, Nu.n32()), j, n, w, k, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, bk, ps, h0),
    n => w => h0 => pack.u32(n, w, k, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}, bk, ps, h0),
    _ => _ => h0 => h0)(h)

def pack.in(+k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(Fl.Val.ctor{k, vs}, bk)) -> Ok(Fl.Val.pack(k, vs), bk):
  pack.of(Nt.Special.of(k), k, vs, bk, ps, h)

# Operations
# ----------

def atom.in(+e: Fl.Val, a: Fl.Atom, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(e, bk), g: R.True(H.Atom.has(a, bk))) -> R.True(May.in(Fl.Atom.val(e, a), bk)):
  match a:
    case Fl.Atom.loc{+i}:
      at.in(e, i, bk, ps, h)
    case Fl.Atom.imm{+v}:
      g

def con.in(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(May.in(m, bk)), g: R.True(May.in(n, bk))) -> R.True(May.in(Fl.Atom.vals.con(m, n), bk)):
  match m n:
    case Some{+x} Some{+xs}:
      K.and.i(H.Val.has(x, bk), H.Val.has(xs, bk), h, g)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def atoms.in(as: List<&2, Fl.Atom>, +e: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h: Ok(e, bk), +g: R.True(H.Atoms.has(as, bk))) -> R.True(May.in(Fl.Atom.vals(e, as), bk)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      con.in(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), bk, ps, atom.in(e, a, bk, ps, h, K.and.l(H.Atom.has(a, bk), H.Atoms.has(rest, bk), g)), atoms.in(rest, e, bk, ps, h, K.and.r(H.Atom.has(a, bk), H.Atoms.has(rest, bk), g)))

def num.in(z: Nt.Number, +bk: H.Ks(), +ps: H.Base(bk)) -> Ok(Fl.Number.val(z), bk):
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

def prim.num(m: Maybe<&2, Nt.Number>, +bk: H.Ks(), +ps: H.Base(bk)) -> R.True(May.in(Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), m), bk)):
  match m:
    case Some{z}:
      num.in(z, bk, ps)
    case None{}:
      {==}

def prim.of(m: Maybe<&2, Nt.Number>, +p: Nt.Prim, +y: Nt.Number, +bk: H.Ks(), +ps: H.Base(bk)) -> R.True(May.in(Maybe.bind(&2, Nt.Number, Fl.Val, m, x => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, x, y))), bk)):
  match m:
    case Some{x}:
      prim.num(Nt.Prim.run(p, x, y), bk, ps)
    case None{}:
      {==}

def prim.in(+p: Nt.Prim, +a: Fl.Val, +b: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk)) -> R.True(May.in(Fl.Prim.run(p, a, b), bk)):
  prim.of(Fl.Val.number(a), p, Fl.Number.or(Fl.Val.number(b)), bk, ps)

# two values, and what f makes of them
def val2.in(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(May.in(m, bk)), g: R.True(May.in(n, bk)), k: @+x: Fl.Val -> @+y: Fl.Val -> Ok(x, bk) -> Ok(y, bk) -> R.True(May.in(f(x, y), bk))) ->
  R.True(May.in(Maybe.bind(&2, Fl.Val, Fl.Val, m, x => Maybe.bind(&2, Fl.Val, Fl.Val, n, y => f(x, y))), bk)):
  match m n:
    case Some{+x} Some{+y}:
      k(x, y, h, g)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

# the same when nothing of the two values stays
def val2.any(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +bk: H.Ks(), +ps: H.Base(bk), k: @+x: Fl.Val -> @+y: Fl.Val -> R.True(May.in(f(x, y), bk))) ->
  R.True(May.in(Maybe.bind(&2, Fl.Val, Fl.Val, m, x => Maybe.bind(&2, Fl.Val, Fl.Val, n, y => f(x, y))), bk)):
  match m n:
    case Some{+x} Some{+y}:
      k(x, y)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def map.in(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(May.in(m, bk)), k: @+x: Fl.Val -> Ok(x, bk) -> Ok(f(x), bk)) -> R.True(May.in(Maybe.map(&2, Fl.Val, Fl.Val, f, m), bk)):
  match m:
    case Some{+x}:
      k(x, h)
    case None{}:
      {==}

def pick.in(c: Maybe<&2, Bool>, +e: Fl.Val, +x: Fl.Atom, +y: Fl.Atom, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(May.in(Fl.Atom.val(e, x), bk)), g: R.True(May.in(Fl.Atom.val(e, y), bk))) ->
  R.True(May.in(Maybe.bind(&2, Bool, Fl.Val, c, b => Fl.Atom.val(e, Fl.Pick.atom(b, x, y))), bk)):
  match c:
    case Some{True{}}:
      h
    case Some{False{}}:
      g
    case None{}:
      {==}

# a pair of the quantity Q2 is in the book as the same pair of the quantity Q1
def whole.tup(q: Bk.Quan, -a: Fl.Val, -b: Fl.Val, -bk: H.Ks(), -ps: H.Base(bk), i: Ok(Fl.Val.tup{q, a, b}, bk)) -> Ok(Fl.Val.whole(Fl.Val.tup{q, a, b}), bk):
  match q:
    case Bk.Quan.Q0{}:
      i
    case Bk.Quan.Q1{}:
      i
    case Bk.Quan.Q2{}:
      i

def whole.in(v: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), i: Ok(v, bk)) -> Ok(Fl.Val.whole(v), bk):
  Vf.val.at.f(3n, Fl.Val, v, u => Fl.Val.whole(u), u => u, u => r => Ok(u, bk) -> Ok(r, bk), _ => i0 => i0, {==},
    q => a => b => i0 => whole.tup(q, a, b, bk, ps, i0))(i)

def op.in(o: Fl.Op, +e: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h: Ok(e, bk), +g: R.True(H.Op.has(o, bk))) -> R.True(May.in(Fl.Op.run(o, e), bk)):
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      val2.in(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.tup{q, x, y}}, bk, ps, atom.in(e, a, bk, ps, h, K.and.l(H.Atom.has(a, bk), H.Atom.has(b, bk), g)), atom.in(e, b, bk, ps, h, K.and.r(H.Atom.has(a, bk), H.Atom.has(b, bk), g)),
        x => y => i => j => K.and.i(H.Val.has(x, bk), H.Val.has(y, bk), i, j))
    case Fl.Op.con{+a, +b}:
      val2.in(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.con{x, y}}, bk, ps, atom.in(e, a, bk, ps, h, K.and.l(H.Atom.has(a, bk), H.Atom.has(b, bk), g)), atom.in(e, b, bk, ps, h, K.and.r(H.Atom.has(a, bk), H.Atom.has(b, bk), g)),
        x => y => i => j => K.and.i(H.Val.has(x, bk), H.Val.has(y, bk), i, j))
    case Fl.Op.ctor{+k, +as}:
      map.in(Fl.Atom.vals(e, as), vs => Fl.Val.pack(k, vs), bk, ps, atoms.in(as, e, bk, ps, h, K.and.r(H.mem(bk, k), H.Atoms.has(as, bk), g)), +vs => i => pack.in(k, vs, bk, ps, K.and.i(H.mem(bk, k), H.Val.has(vs, bk), K.and.l(H.mem(bk, k), H.Atoms.has(as, bk), g), i)))
    case Fl.Op.fun{+f, +as}:
      map.in(Fl.Atom.vals(e, as), vs => Fl.Val.fun{f, vs}, bk, ps, atoms.in(as, e, bk, ps, h, K.and.r(H.Fn.in(f, bk), H.Atoms.has(as, bk), g)), vs => i => K.and.i(H.Fn.in(f, bk), H.Val.has(vs, bk), K.and.l(H.Fn.in(f, bk), H.Atoms.has(as, bk), g), i))
    case Fl.Op.exp{+f, +as}:
      map.in(Fl.Atom.vals(e, as), vs => Fl.Val.exp{f, vs}, bk, ps, atoms.in(as, e, bk, ps, h, K.and.r(H.Fn.in(f, bk), H.Atoms.has(as, bk), g)), vs => i => K.and.i(H.Fn.in(f, bk), H.Val.has(vs, bk), K.and.l(H.Fn.in(f, bk), H.Atoms.has(as, bk), g), i))
    case Fl.Op.prim{+p, +a, +b}:
      val2.any(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Prim.run(p, x, y), bk, ps, x => y => prim.in(p, x, y, bk, ps))
    case Fl.Op.pick{+l, +a, +b, +x, +y}:
      pick.in(Fl.Rel.maybe(l, Fl.Atom.val(e, a), Fl.Atom.val(e, b)), e, x, y, bk, ps,
        atom.in(e, x, bk, ps, h, K.and.l(H.Atom.has(x, bk), H.Atom.has(y, bk), g)),
        atom.in(e, y, bk, ps, h, K.and.r(H.Atom.has(x, bk), H.Atom.has(y, bk), g)))
    case Fl.Op.whole{+x}:
      map.in(Fl.Atom.val(e, x), v => Fl.Val.whole(v), bk, ps, atom.in(e, x, bk, ps, h, g), +v => i => whole.in(v, bk, ps, i))

# Arrays
# ------

def when.in(b: Bool, +m: Maybe<&2, Fl.Val>, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(May.in(m, bk))) -> R.True(May.in(Fl.Val.when(b, m), bk)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def size.in(m: Maybe<&2, Nat>, +bk: H.Ks(), +ps: H.Base(bk)) -> R.True(May.in(Fl.Size.of(m), bk)):
  match m:
    case Some{+d}:
      when.in(Nat.is_lt(d, Nu.n32()), Some{Fl.Val.u32{U32.from_nat(Nt.Flat.size(d))}}, bk, ps, {==})
    case None{}:
      {==}

def half.in(b: Bool, +x: Maybe<&2, Fl.Val>, +y: Maybe<&2, Fl.Val>, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(May.in(x, bk)), g: R.True(May.in(y, bk))) -> R.True(May.in(Fl.Pick.val(b, x, y), bk)):
  match b:
    case True{}:
      h
    case False{}:
      g

def look.node(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +bk: H.Ks(), +ps: H.Base(bk), +h0: Ok(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, bk),
  ra: Ok(a, bk) -> R.True(May.in(Fl.Val.look(a, Nt.Nat.half(n), i), bk)),
  rb: Ok(b, bk) -> R.True(May.in(Fl.Val.look(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n))), bk))) -> R.True(May.in(Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n, i), bk)):
  +m = Nt.Nat.half(n)
  when.in(Bool.and(Sd.Name.is_eq(k, Fl.Name.node()), Fl.Half.is(n, m)), Fl.Pick.val(Nat.is_lt(i, m), Fl.Val.look(a, m, i), Fl.Val.look(b, m, Nat.sub(i, m))), bk, ps,
    half.in(Nat.is_lt(i, m), Fl.Val.look(a, m, i), Fl.Val.look(b, m, Nat.sub(i, m)), bk, ps, ra(K.and.l(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{}), K.and.r(H.mem(bk, k), Bool.and(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{})), h0))),
      rb(K.and.l(H.Val.has(b, bk), True{}, K.and.r(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{}), K.and.r(H.mem(bk, k), Bool.and(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{})), h0))))))

def LookGoal(v: Fl.Val) -> Type:
  @+n: Nat -> @+i: Nat -> @+bk: H.Ks() -> @+ps: H.Base(bk) -> Ok(v, bk) -> R.True(May.in(Fl.Val.look(v, n, i), bk))

# an element of an array
def look.step(+u: Fl.Val, ih: Vf.Sub(LookGoal, u)) -> LookGoal(u):
  +n0 => +i0 => +b0 => +p0 => h0 => Vf.look.elim(u, n0, i0, w => r => Vf.Sub(LookGoal, w) -> Ok(w, b0) -> R.True(May.in(r, b0)),
      k => x => _ => h1 => when.in(Bool.and(Bool.and(Bool.and(Sd.Name.is_eq(k, Fl.Name.leaf()), Nat.is_eq(n0, 1n)), Nat.is_eq(i0, 0n)), Fl.Val.is_data(x)), Some{x}, b0, p0, K.and.l(H.Val.has(x, b0), True{}, K.and.r(H.mem(b0, k), Bool.and(H.Val.has(x, b0), True{}), h1))),
      k => a => b => s => h1 => Vf.sub.node(~LookGoal, k, a, b, R.True(May.in(Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n0, i0), b0)), s,
        ga => gb => look.node(k, a, b, n0, i0, b0, p0, h1, ha => ga(Nt.Nat.half(n0), i0, b0, p0, ha), hb => gb(Nt.Nat.half(n0), Nat.sub(i0, Nt.Nat.half(n0)), b0, p0, hb))),
      _ => _ => _ => {==})(ih, h0)

def look.in(v: Fl.Val, +n: Nat, +i: Nat, +bk: H.Ks(), +ps: H.Base(bk), +h: Ok(v, bk)) -> R.True(May.in(Fl.Val.look(v, n, i), bk)):
  Vf.val.ind(~LookGoal, ~look.step, v)(n, i, bk, ps, h)

def node.in(+a: Fl.Val, +b: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), h: Ok(a, bk), g: Ok(b, bk)) -> Ok(Fl.Node.val(a, b), bk):
  K.and.i(H.mem(bk, Fl.Name.node()), Bool.and(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{})), H.base.at(11n, Fl.Name.node(), bk, {==}, ps), K.and.i(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{}), h, K.and.i(H.Val.has(b, bk), True{}, g, {==})))

def write.node(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h0: Ok(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, bk),
  ra: Ok(a, bk) -> R.True(May.in(Fl.Val.write(a, Nt.Nat.half(n), i, x), bk)),
  rb: Ok(b, bk) -> R.True(May.in(Fl.Val.write(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), x), bk))) -> R.True(May.in(Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n, i, x), bk)):
  +m = Nt.Nat.half(n)
  +ha = {K.and.l(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{}), K.and.r(H.mem(bk, k), Bool.and(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{})), h0)) : Ok(a, bk)}
  +hb = {K.and.l(H.Val.has(b, bk), True{}, K.and.r(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{}), K.and.r(H.mem(bk, k), Bool.and(H.Val.has(a, bk), Bool.and(H.Val.has(b, bk), True{})), h0))) : Ok(b, bk)}
  +l = Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, m, i, x))
  +r = Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), Fl.Val.write(b, m, Nat.sub(i, m), x))
  when.in(Bool.and(Sd.Name.is_eq(k, Fl.Name.node()), Fl.Half.is(n, m)), Fl.Pick.val(Nat.is_lt(i, m), l, r), bk, ps,
    half.in(Nat.is_lt(i, m), l, r, bk, ps,
      map.in(Fl.Val.write(a, m, i, x), a1 => Fl.Node.val(a1, b), bk, ps, ra(ha), a1 => j => node.in(a1, b, bk, ps, j, hb)),
      map.in(Fl.Val.write(b, m, Nat.sub(i, m), x), b1 => Fl.Node.val(a, b1), bk, ps, rb(hb), b1 => j => node.in(a, b1, bk, ps, ha, j))))

def WriteGoal(v: Fl.Val) -> Type:
  @+n: Nat -> @+i: Nat -> @+x: Fl.Val -> @+bk: H.Ks() -> @+ps: H.Base(bk) -> Ok(v, bk) -> @+g: Ok(x, bk) -> R.True(May.in(Fl.Val.write(v, n, i, x), bk))

# an array with another element
def write.step(+u: Fl.Val, ih: Vf.Sub(WriteGoal, u)) -> WriteGoal(u):
  +n0 => +i0 => +x0 => +b0 => +p0 => h0 => +g0 => Vf.write.elim(u, n0, i0, x0, w => r => Vf.Sub(WriteGoal, w) -> Ok(w, b0) -> R.True(May.in(r, b0)),
      k => _ => _ => _ => when.in(Bool.and(Bool.and(Sd.Name.is_eq(k, Fl.Name.leaf()), Nat.is_eq(n0, 1n)), Nat.is_eq(i0, 0n)), Some{Fl.Val.ctor{Fl.Name.leaf(), Fl.Val.con{x0, Fl.Val.nil{}}}}, b0, p0, K.and.i(H.mem(b0, Fl.Name.leaf()), Bool.and(H.Val.has(x0, b0), True{}), H.base.at(10n, Fl.Name.leaf(), b0, {==}, p0), K.and.i(H.Val.has(x0, b0), True{}, g0, {==}))),
      k => a => b => s => h1 => Vf.sub.node(~WriteGoal, k, a, b, R.True(May.in(Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n0, i0, x0), b0)), s,
        ga => gb => write.node(k, a, b, n0, i0, x0, b0, p0, h1, ha => ga(Nt.Nat.half(n0), i0, x0, b0, p0, ha, g0), hb => gb(Nt.Nat.half(n0), Nat.sub(i0, Nt.Nat.half(n0)), x0, b0, p0, hb, g0))),
      _ => _ => _ => {==})(ih, h0)

def write.in(v: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, +bk: H.Ks(), +ps: H.Base(bk), +h: Ok(v, bk), +g: Ok(x, bk)) -> R.True(May.in(Fl.Val.write(v, n, i, x), bk)):
  Vf.val.ind(~WriteGoal, ~write.step, v)(n, i, x, bk, ps, h, g)
