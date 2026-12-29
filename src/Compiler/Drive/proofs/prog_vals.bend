# Programs: what Flow does with values names no new home
# ======================================================

import Base
import ../../Names/impl.bend as Nm
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./rel.bend as R
import ./val_kit.bend as K
import ./prog_homes.bend as H
import ../../Flow/proofs/view.bend as Vf

def Ok(-v: Fl.Val, -bk: Nm.Trie<Bk.Def>, -ps: List<&2, Fs.Part>) -> Data:
  R.True(H.Val.in(v, bk, ps))

# a value that may not be there
def May.in(m: Maybe<&2, Fl.Val>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match m:
    case Some{v}:
      H.Val.in(v, bk, ps)
    case None{}:
      True{}

def View.in(m: Maybe<&2, Fl.View>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match m:
    case Some{Fl.View{_, vs}}:
      H.Val.in(vs, bk, ps)
    case None{}:
      True{}

def Two.in(m: Maybe<&2, Fl.Two>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match m:
    case Some{Fl.Two{_, a, b}}:
      Bool.and(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps))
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

def at.go(i: Nat, e: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(e, bk, ps)) -> R.True(May.in(Fl.Val.at(e, i), bk, ps)):
  match i:
    case 0n:
      Vf.val.by_f(12n, Maybe<&2, Fl.Val>, e, u => Fl.Val.at(u, 0n), _ => None{}, u => r => Ok(u, bk, ps) -> R.True(May.in(r, bk, ps)), _ => _ => {==},
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==},
        a => b => h0 => K.and.l(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), h0))(h)
    case 1n+p:
      Vf.val.by_f(12n, Maybe<&2, Fl.Val>, e, u => Fl.Val.at(u, 1n+p), _ => None{}, u => r => Ok(u, bk, ps) -> R.True(May.in(r, bk, ps)), _ => _ => {==},
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==},
        a => b => h0 => at.go(p, b, bk, ps, K.and.r(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), h0)))(h)

def at.in(e: Fl.Val, i: Nat, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(e, bk, ps)) -> R.True(May.in(Fl.Val.at(e, i), bk, ps)):
  at.go(i, e, bk, ps, h)

def snoc.in(e: Fl.Val, +x: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(e, bk, ps), +g: Ok(x, bk, ps)) -> Ok(Fl.Val.snoc(e, x), bk, ps):
  Vf.val.con.rec(~Fl.Val, ~Fl.Val, ~(x0 => u => Fl.Val.snoc(u, x0)), ~(x0 => _ => Fl.Val.con{x0, Fl.Val.nil{}}), ~(x0 => u => r => @+b0: Nm.Trie<Bk.Def> -> @+p0: List<&2, Fs.Part> -> Ok(u, b0, p0) -> @+g0: Ok(x0, b0, p0) -> Ok(r, b0, p0)),
    ~(x0 => _ => b0 => p0 => _ => g0 => K.and.i(H.Val.in(x0, b0, p0), True{}, g0, {==})),
    ~(x0 => a => b => ih => b0 => p0 => h0 => g0 => and.in(H.Val.in(a, b0, p0), H.Val.in(b, b0, p0), H.Val.in(Fl.Val.snoc(b, x0), b0, p0), h0, k => ih(b0, p0, k, g0))),
    ~(_ => _ => {==}), ~(_ => {==}), ~(_ => {==}), ~(_ => _ => _ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => {==}), x, e)(bk, ps, h, g)

def append.in(e: Fl.Val, +vs: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(e, bk, ps), +g: Ok(vs, bk, ps)) -> Ok(Fl.Val.append(e, vs), bk, ps):
  Vf.val.con.rec(~Fl.Val, ~Fl.Val, ~(v0 => u => Fl.Val.append(u, v0)), ~(v0 => _ => v0), ~(v0 => u => r => @+b0: Nm.Trie<Bk.Def> -> @+p0: List<&2, Fs.Part> -> Ok(u, b0, p0) -> @+g0: Ok(v0, b0, p0) -> Ok(r, b0, p0)),
    ~(_ => _ => _ => _ => _ => g0 => g0),
    ~(v0 => a => b => ih => b0 => p0 => h0 => g0 => and.in(H.Val.in(a, b0, p0), H.Val.in(b, b0, p0), H.Val.in(Fl.Val.append(b, v0), b0, p0), h0, k => ih(b0, p0, k, g0))),
    ~(_ => _ => {==}), ~(_ => {==}), ~(_ => {==}), ~(_ => _ => _ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => {==}), vs, e)(bk, ps, h, g)

# Constructors
# ------------

def view.in(v: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(v, bk, ps)) -> R.True(View.in(Fl.Val.view(v), bk, ps)):
  match v:
    case Fl.Val.ctor{_, _}:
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

def chain.in(vs: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(vs, bk, ps)) -> Ok(Fl.Val.chain(vs), bk, ps):
  Vf.val.con.rec(~Unit, ~Fl.Val, ~(_ => u => Fl.Val.chain(u)), ~(_ => _ => Fl.Val.lab{Pg.Program.name.unit()}), ~(_ => u => r => @+b0: Nm.Trie<Bk.Def> -> @+p0: List<&2, Fs.Part> -> Ok(u, b0, p0) -> Ok(r, b0, p0)),
    ~(_ => _ => _ => _ => _ => {==}),
    ~(_ => a => b => ih => b0 => p0 => h0 => and.in(H.Val.in(a, b0, p0), H.Val.in(b, b0, p0), H.Val.in(Fl.Val.chain(b), b0, p0), h0, k => ih(b0, p0, k))),
    ~(_ => _ => {==}), ~(_ => {==}), ~(_ => {==}), ~(_ => _ => _ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => _ => _ => {==}), ~(_ => {==}), Unit{}, vs)(bk, ps, h)

def two.of(m: Maybe<&2, Fl.View>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(View.in(m, bk, ps))) -> R.True(Two.in(Fl.View.two(m), bk, ps)):
  match m:
    case Some{Fl.View{_, vs}}:
      chain.in(vs, bk, ps, h)
    case None{}:
      {==}

def two.in(+v: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(v, bk, ps)) -> R.True(Two.in(Fl.Val.two(v), bk, ps)):
  Vf.val.by_f(3n, Maybe<&2, Fl.Two>, v, u => Fl.Val.two(u), u => Fl.View.two(Fl.Val.view(u)), u => r => Ok(u, bk, ps) -> R.True(Two.in(r, bk, ps)), u => h0 => two.of(Fl.Val.view(u), bk, ps, view.in(u, bk, ps, h0)),
    _ => {==}, {==}, {==}, _ => _ => _ => h0 => h0, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})(h)

# the pair that v is stored as
def pair.in(v: Fl.Val, -bk: Nm.Trie<Bk.Def>, -ps: List<&2, Fs.Part>, h: Ok(v, bk, ps)) -> R.True(Two.in(Fl.Val.pair(v), bk, ps)):
  Vf.val.by_f(3n, Maybe<&2, Fl.Two>, v, u => Fl.Val.pair(u), _ => None{}, u => r => Ok(u, bk, ps) -> R.True(Two.in(r, bk, ps)), _ => _ => {==},
    _ => {==}, {==}, {==}, _ => _ => _ => h0 => h0, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})(h)

# Fields
# ------

def end.in(ok: Bool, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(May.in(Fl.Fields.end(ok), bk, ps)):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def ctor.in(ok: Bool, +vs: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(vs, bk, ps)) -> R.True(May.in(Fl.Fields.ctor(ok, vs), bk, ps)):
  match ok:
    case True{}:
      h
    case False{}:
      {==}

def fields.view(m: Maybe<&2, Fl.View>, +n: Nat, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(View.in(m, bk, ps))) -> R.True(May.in(Fl.Fields.view(m, n), bk, ps)):
  match m:
    case Some{Fl.View{+k, +vs}}:
      ctor.in(Nat.is_lt(Fl.Val.length(vs), n), Fl.Val.con{Fl.Val.lab{k}, vs}, bk, ps, h)
    case None{}:
      {==}

def map.con(m: Maybe<&2, Fl.Val>, +a: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: Ok(a, bk, ps), g: R.True(May.in(m, bk, ps))) -> R.True(May.in(Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, m), bk, ps)):
  match m:
    case Some{+vs}:
      K.and.i(H.Val.in(a, bk, ps), H.Val.in(vs, bk, ps), h, g)
    case None{}:
      {==}

def fields.tup0(q: Bk.Quan, -a: Fl.Val, -b: Fl.Val, -bk: Nm.Trie<Bk.Def>, -ps: List<&2, Fs.Part>) -> R.True(May.in(Fl.Val.fields(0n, Fl.Val.tup{q, a, b}), bk, ps)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def fields.tup1(q: Bk.Quan, +p: Nat, +a: Fl.Val, +b: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h0: Ok(Fl.Val.tup{q, a, b}, bk, ps),
  rec: Ok(b, bk, ps) -> R.True(May.in(Fl.Val.fields(p, b), bk, ps))) -> R.True(May.in(Fl.Val.fields(1n+p, Fl.Val.tup{q, a, b}), bk, ps)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      map.con(Fl.Val.fields(p, b), a, bk, ps, K.and.l(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), h0), rec(K.and.r(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), h0)))
    case Bk.Quan.Q2{}:
      map.con(Fl.Val.fields(p, b), a, bk, ps, K.and.l(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), h0), rec(K.and.r(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), h0)))

def fields.in(n: Nat, +v: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: Ok(v, bk, ps)) -> R.True(May.in(Fl.Val.fields(n, v), bk, ps)):
  match n:
    case 0n:
      Vf.val.by_f2(0n, 3n, Maybe<&2, Fl.Val>, v, u => Fl.Val.fields(0n, u), u => Fl.Fields.view(Fl.Val.view(u), 0n), u => r => Ok(u, bk, ps) -> R.True(May.in(r, bk, ps)),
        u => h0 => fields.view(Fl.Val.view(u), 0n, bk, ps, view.in(u, bk, ps, h0)),
        k => _ => end.in(Sd.Name.is_eq(k, Pg.Program.name.unit()), bk, ps), {==}, {==},
        q => a => b => _ => fields.tup0(q, a, b, bk, ps),
        _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})(h)
    case 1n+(+p):
      Vf.val.by_f2(0n, 3n, Maybe<&2, Fl.Val>, v, u => Fl.Val.fields(1n+p, u), u => Fl.Fields.view(Fl.Val.view(u), 1n+p), u => r => Ok(u, bk, ps) -> R.True(May.in(r, bk, ps)),
        u => h0 => fields.view(Fl.Val.view(u), 1n+p, bk, ps, view.in(u, bk, ps, h0)),
        k => _ => end.in(Sd.Name.is_eq(k, Pg.Program.name.unit()), bk, ps), {==}, {==},
        q => a => b => h0 => fields.tup1(q, p, a, b, bk, ps, h0, hb => fields.in(p, b, bk, ps, hb)),
        _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})(h)

def norm.of(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(May.in(m, bk, ps))) -> Ok(Fl.Norm.of(k, m), bk, ps):
  match m:
    case Some{vs}:
      h
    case None{}:
      {==}

def norm.tup(q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h0: Ok(Fl.Val.tup{q, a, b}, bk, ps)) -> R.True(May.in(Fl.Val.norm(Fl.Val.tup{q, a, b}), bk, ps)):
  match q:
    case Bk.Quan.Q0{}:
      Vf.val.by_f(13n, Maybe<&2, Fl.Val>, a, x => Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q0{}, x, b}), _ => None{}, _ => r => R.True(May.in(r, bk, ps)), _ => {==},
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})
    case Bk.Quan.Q1{}:
      Vf.val.by_f(0n, Maybe<&2, Fl.Val>, a, x => Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q1{}, x, b}), _ => None{}, x => r => Ok(Fl.Val.tup{Bk.Quan.Q1{}, x, b}, bk, ps) -> R.True(May.in(r, bk, ps)), _ => _ => {==},
        k => h1 => norm.of(Fl.Val.fields(15n, b), k, bk, ps, fields.in(15n, b, bk, ps, h1)),
        {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})(h0)
    case Bk.Quan.Q2{}:
      Vf.val.by_f(0n, Maybe<&2, Fl.Val>, a, x => Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q2{}, x, b}), _ => None{}, x => r => Ok(Fl.Val.tup{Bk.Quan.Q2{}, x, b}, bk, ps) -> R.True(May.in(r, bk, ps)), _ => _ => {==},
        k => h1 => norm.of(Fl.Val.fields(15n, b), k, bk, ps, fields.in(15n, b, bk, ps, h1)),
        {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})(h0)

def norm.in(+v: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: Ok(v, bk, ps)) -> R.True(May.in(Fl.Val.norm(v), bk, ps)):
  match v:
    case Fl.Val.tup{+q, +a, +b}:
      norm.tup(q, a, b, bk, ps, h)
    case Fl.Val.ctor{_, _}:
      h
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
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

def pack.nat(top: Bool, +n: Nat, +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(vs, bk, ps)) -> Ok(Fl.Pack.nat(top, n, k, vs), bk, ps):
  match top:
    case True{}:
      h
    case False{}:
      {==}

def pack.if(b: Maybe<&2, Bool>, +n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(vs, bk, ps)) -> Ok(Fl.Pack.con.if(b, n, w, k, vs), bk, ps):
  match b:
    case Some{_}:
      {==}
    case None{}:
      h

def pack.con(small: Bool, +j: List<&2, Word(8n)>, +n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(vs, bk, ps)) -> Ok(Fl.Pack.con(small, j, n, w, k, vs), bk, ps):
  match small:
    case True{}:
      pack.if(Pg.Program.unbit(j), n, w, k, vs, bk, ps, h)
    case False{}:
      h

def pack.u32(n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(vs, bk, ps)) -> Ok(Fl.Pack.u32(n, w, k, vs), bk, ps):
  Vf.pack.u32.elim(n, w, k, _ => _ => vs, _ => _ => r => Ok(r, bk, ps), _ => {==}, _ => _ => h)

def pack.of(s: Nt.Special, +k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: Ok(vs, bk, ps)) -> Ok(Fl.Val.pack.of(s, k, vs), bk, ps):
  Vf.pack.elim(s, k, vs, _ => u => r => Ok(u, bk, ps) -> Ok(r, bk, ps),
    _ => {==},
    n => h0 => pack.nat(Nt.Nat.is_top(n), n, k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}, bk, ps, h0),
    _ => {==},
    j => n => w => h0 => pack.con(Nat.is_lt(n, 32n), j, n, w, k, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, bk, ps, h0),
    n => w => h0 => pack.u32(n, w, k, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}, bk, ps, h0),
    _ => _ => h0 => h0)(h)

def pack.in(+k: List<&2, Word(8n)>, +vs: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(vs, bk, ps)) -> Ok(Fl.Val.pack(k, vs), bk, ps):
  pack.of(Nt.Special.of(k), k, vs, bk, ps, h)

# Operations
# ----------

def atom.in(+e: Fl.Val, a: Fl.Atom, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(e, bk, ps), g: R.True(H.Atom.in(a, bk, ps))) -> R.True(May.in(Fl.Atom.val(e, a), bk, ps)):
  match a:
    case Fl.Atom.loc{+i}:
      at.in(e, i, bk, ps, h)
    case Fl.Atom.imm{+v}:
      g

def con.in(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(May.in(m, bk, ps)), g: R.True(May.in(n, bk, ps))) -> R.True(May.in(Fl.Atom.vals.con(m, n), bk, ps)):
  match m n:
    case Some{+x} Some{+xs}:
      K.and.i(H.Val.in(x, bk, ps), H.Val.in(xs, bk, ps), h, g)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def atoms.in(as: List<&2, Fl.Atom>, +e: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: Ok(e, bk, ps), +g: R.True(H.Atoms.in(as, bk, ps))) -> R.True(May.in(Fl.Atom.vals(e, as), bk, ps)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      con.in(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), bk, ps, atom.in(e, a, bk, ps, h, K.and.l(H.Atom.in(a, bk, ps), H.Atoms.in(rest, bk, ps), g)), atoms.in(rest, e, bk, ps, h, K.and.r(H.Atom.in(a, bk, ps), H.Atoms.in(rest, bk, ps), g)))

def num.in(z: Nt.Number, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Ok(Fl.Number.val(z), bk, ps):
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

def prim.num(m: Maybe<&2, Nt.Number>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(May.in(Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), m), bk, ps)):
  match m:
    case Some{z}:
      num.in(z, bk, ps)
    case None{}:
      {==}

def prim.of(m: Maybe<&2, Nt.Number>, +p: Nt.Prim, +y: Nt.Number, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(May.in(Maybe.bind(&2, Nt.Number, Fl.Val, m, x => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, x, y))), bk, ps)):
  match m:
    case Some{x}:
      prim.num(Nt.Prim.run(p, x, y), bk, ps)
    case None{}:
      {==}

def prim.in(+p: Nt.Prim, +a: Fl.Val, +b: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(May.in(Fl.Prim.run(p, a, b), bk, ps)):
  prim.of(Fl.Val.number(a), p, Fl.Number.or(Fl.Val.number(b)), bk, ps)

# two values, and what f makes of them
def val2.in(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(May.in(m, bk, ps)), g: R.True(May.in(n, bk, ps)), k: @+x: Fl.Val -> @+y: Fl.Val -> Ok(x, bk, ps) -> Ok(y, bk, ps) -> R.True(May.in(f(x, y), bk, ps))) ->
  R.True(May.in(Maybe.bind(&2, Fl.Val, Fl.Val, m, x => Maybe.bind(&2, Fl.Val, Fl.Val, n, y => f(x, y))), bk, ps)):
  match m n:
    case Some{+x} Some{+y}:
      k(x, y, h, g)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

# the same when nothing of the two values stays
def val2.any(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, k: @+x: Fl.Val -> @+y: Fl.Val -> R.True(May.in(f(x, y), bk, ps))) ->
  R.True(May.in(Maybe.bind(&2, Fl.Val, Fl.Val, m, x => Maybe.bind(&2, Fl.Val, Fl.Val, n, y => f(x, y))), bk, ps)):
  match m n:
    case Some{+x} Some{+y}:
      k(x, y)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def map.in(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(May.in(m, bk, ps)), k: @+x: Fl.Val -> Ok(x, bk, ps) -> Ok(f(x), bk, ps)) -> R.True(May.in(Maybe.map(&2, Fl.Val, Fl.Val, f, m), bk, ps)):
  match m:
    case Some{+x}:
      k(x, h)
    case None{}:
      {==}

def pick.in(c: Maybe<&2, Bool>, +e: Fl.Val, +x: Fl.Atom, +y: Fl.Atom, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(May.in(Fl.Atom.val(e, x), bk, ps)), g: R.True(May.in(Fl.Atom.val(e, y), bk, ps))) ->
  R.True(May.in(Maybe.bind(&2, Bool, Fl.Val, c, b => Fl.Atom.val(e, Fl.Pick.atom(b, x, y))), bk, ps)):
  match c:
    case Some{True{}}:
      h
    case Some{False{}}:
      g
    case None{}:
      {==}

# a pair of the quantity Q2 is in the book as the same pair of the quantity Q1
def whole.tup(q: Bk.Quan, -a: Fl.Val, -b: Fl.Val, -bk: Nm.Trie<Bk.Def>, -ps: List<&2, Fs.Part>, i: Ok(Fl.Val.tup{q, a, b}, bk, ps)) -> Ok(Fl.Val.whole(Fl.Val.tup{q, a, b}), bk, ps):
  match q:
    case Bk.Quan.Q0{}:
      i
    case Bk.Quan.Q1{}:
      i
    case Bk.Quan.Q2{}:
      i

def whole.in(v: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, i: Ok(v, bk, ps)) -> Ok(Fl.Val.whole(v), bk, ps):
  Vf.val.by_f(3n, Fl.Val, v, u => Fl.Val.whole(u), u => u, u => r => Ok(u, bk, ps) -> Ok(r, bk, ps), _ => i0 => i0,
    _ => {==}, {==}, {==},
    q => a => b => i0 => whole.tup(q, a, b, bk, ps, i0),
    _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})(i)

def op.in(o: Fl.Op, +e: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: Ok(e, bk, ps), +g: R.True(H.Op.in(o, bk, ps))) -> R.True(May.in(Fl.Op.run(o, e), bk, ps)):
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      val2.in(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.tup{q, x, y}}, bk, ps, atom.in(e, a, bk, ps, h, K.and.l(H.Atom.in(a, bk, ps), H.Atom.in(b, bk, ps), g)), atom.in(e, b, bk, ps, h, K.and.r(H.Atom.in(a, bk, ps), H.Atom.in(b, bk, ps), g)),
        x => y => i => j => K.and.i(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), i, j))
    case Fl.Op.con{+a, +b}:
      val2.in(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.con{x, y}}, bk, ps, atom.in(e, a, bk, ps, h, K.and.l(H.Atom.in(a, bk, ps), H.Atom.in(b, bk, ps), g)), atom.in(e, b, bk, ps, h, K.and.r(H.Atom.in(a, bk, ps), H.Atom.in(b, bk, ps), g)),
        x => y => i => j => K.and.i(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), i, j))
    case Fl.Op.ctor{+k, +as}:
      map.in(Fl.Atom.vals(e, as), vs => Fl.Val.pack(k, vs), bk, ps, atoms.in(as, e, bk, ps, h, g), vs => i => pack.in(k, vs, bk, ps, i))
    case Fl.Op.fun{+f, +as}:
      map.in(Fl.Atom.vals(e, as), vs => Fl.Val.fun{f, vs}, bk, ps, atoms.in(as, e, bk, ps, h, K.and.r(H.Fn.in(f, bk, ps), H.Atoms.in(as, bk, ps), g)), vs => i => K.and.i(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps), K.and.l(H.Fn.in(f, bk, ps), H.Atoms.in(as, bk, ps), g), i))
    case Fl.Op.exp{+f, +as}:
      map.in(Fl.Atom.vals(e, as), vs => Fl.Val.exp{f, vs}, bk, ps, atoms.in(as, e, bk, ps, h, K.and.r(H.Fn.in(f, bk, ps), H.Atoms.in(as, bk, ps), g)), vs => i => K.and.i(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps), K.and.l(H.Fn.in(f, bk, ps), H.Atoms.in(as, bk, ps), g), i))
    case Fl.Op.prim{+p, +a, +b}:
      val2.any(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Prim.run(p, x, y), bk, ps, x => y => prim.in(p, x, y, bk, ps))
    case Fl.Op.pick{+l, +a, +b, +x, +y}:
      pick.in(Fl.Rel.maybe(l, Fl.Atom.val(e, a), Fl.Atom.val(e, b)), e, x, y, bk, ps,
        atom.in(e, x, bk, ps, h, K.and.l(H.Atom.in(x, bk, ps), H.Atom.in(y, bk, ps), g)),
        atom.in(e, y, bk, ps, h, K.and.r(H.Atom.in(x, bk, ps), H.Atom.in(y, bk, ps), g)))
    case Fl.Op.whole{+x}:
      map.in(Fl.Atom.val(e, x), v => Fl.Val.whole(v), bk, ps, atom.in(e, x, bk, ps, h, g), +v => i => whole.in(v, bk, ps, i))

# Arrays
# ------

def when.in(b: Bool, +m: Maybe<&2, Fl.Val>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(May.in(m, bk, ps))) -> R.True(May.in(Fl.Val.when(b, m), bk, ps)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def size.in(m: Maybe<&2, Nat>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(May.in(Fl.Size.of(m), bk, ps)):
  match m:
    case Some{+d}:
      when.in(Nat.is_lt(d, 32n), Some{Fl.Val.u32{U32.from_nat(Nt.Flat.size(d))}}, bk, ps, {==})
    case None{}:
      {==}

def half.in(b: Bool, +x: Maybe<&2, Fl.Val>, +y: Maybe<&2, Fl.Val>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(May.in(x, bk, ps)), g: R.True(May.in(y, bk, ps))) -> R.True(May.in(Fl.Pick.val(b, x, y), bk, ps)):
  match b:
    case True{}:
      h
    case False{}:
      g

def look.node(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h0: Ok(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, bk, ps),
  ra: Ok(a, bk, ps) -> R.True(May.in(Fl.Val.look(a, Nt.Nat.half(n), i), bk, ps)),
  rb: Ok(b, bk, ps) -> R.True(May.in(Fl.Val.look(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n))), bk, ps))) -> R.True(May.in(Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n, i), bk, ps)):
  +m = Nt.Nat.half(n)
  when.in(Bool.and(Sd.Name.is_eq(k, Fl.Name.node()), Fl.Half.is(n, m)), Fl.Pick.val(Nat.is_lt(i, m), Fl.Val.look(a, m, i), Fl.Val.look(b, m, Nat.sub(i, m))), bk, ps,
    half.in(Nat.is_lt(i, m), Fl.Val.look(a, m, i), Fl.Val.look(b, m, Nat.sub(i, m)), bk, ps, ra(K.and.l(H.Val.in(a, bk, ps), Bool.and(H.Val.in(b, bk, ps), True{}), h0)),
      rb(K.and.l(H.Val.in(b, bk, ps), True{}, K.and.r(H.Val.in(a, bk, ps), Bool.and(H.Val.in(b, bk, ps), True{}), h0)))))

def LookGoal(v: Fl.Val) -> Type:
  @+n: Nat -> @+i: Nat -> @+bk: Nm.Trie<Bk.Def> -> @+ps: List<&2, Fs.Part> -> Ok(v, bk, ps) -> R.True(May.in(Fl.Val.look(v, n, i), bk, ps))

# an element of an array
def look.in(v: Fl.Val, +n: Nat, +i: Nat, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: Ok(v, bk, ps)) -> R.True(May.in(Fl.Val.look(v, n, i), bk, ps)):
  Vf.val.ind(~LookGoal,
    ~(u => ih => n0 => i0 => b0 => p0 => h0 => Vf.look.elim(u, n0, i0, w => r => Vf.Sub(~LookGoal, w) -> Ok(w, b0, p0) -> R.True(May.in(r, b0, p0)),
      k => x => _ => h1 => when.in(Bool.and(Bool.and(Bool.and(Sd.Name.is_eq(k, Fl.Name.leaf()), Nat.is_eq(n0, 1n)), Nat.is_eq(i0, 0n)), Fl.Val.is_data(x)), Some{x}, b0, p0, K.and.l(H.Val.in(x, b0, p0), True{}, h1)),
      k => a => b => s => h1 => Vf.sub.node(~LookGoal, k, a, b, R.True(May.in(Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n0, i0), b0, p0)), s,
        ga => gb => look.node(k, a, b, n0, i0, b0, p0, h1, ha => ga(Nt.Nat.half(n0), i0, b0, p0, ha), hb => gb(Nt.Nat.half(n0), Nat.sub(i0, Nt.Nat.half(n0)), b0, p0, hb))),
      _ => _ => _ => {==})(ih, h0)), v)(n, i, bk, ps, h)

def node.in(+a: Fl.Val, +b: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: Ok(a, bk, ps), g: Ok(b, bk, ps)) -> Ok(Fl.Node.val(a, b), bk, ps):
  K.and.i(H.Val.in(a, bk, ps), Bool.and(H.Val.in(b, bk, ps), True{}), h, K.and.i(H.Val.in(b, bk, ps), True{}, g, {==}))

def write.node(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h0: Ok(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, bk, ps),
  ra: Ok(a, bk, ps) -> R.True(May.in(Fl.Val.write(a, Nt.Nat.half(n), i, x), bk, ps)),
  rb: Ok(b, bk, ps) -> R.True(May.in(Fl.Val.write(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), x), bk, ps))) -> R.True(May.in(Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n, i, x), bk, ps)):
  +m = Nt.Nat.half(n)
  +ha = {K.and.l(H.Val.in(a, bk, ps), Bool.and(H.Val.in(b, bk, ps), True{}), h0) : Ok(a, bk, ps)}
  +hb = {K.and.l(H.Val.in(b, bk, ps), True{}, K.and.r(H.Val.in(a, bk, ps), Bool.and(H.Val.in(b, bk, ps), True{}), h0)) : Ok(b, bk, ps)}
  +l = Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, m, i, x))
  +r = Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), Fl.Val.write(b, m, Nat.sub(i, m), x))
  when.in(Bool.and(Sd.Name.is_eq(k, Fl.Name.node()), Fl.Half.is(n, m)), Fl.Pick.val(Nat.is_lt(i, m), l, r), bk, ps,
    half.in(Nat.is_lt(i, m), l, r, bk, ps,
      map.in(Fl.Val.write(a, m, i, x), a1 => Fl.Node.val(a1, b), bk, ps, ra(ha), a1 => j => node.in(a1, b, bk, ps, j, hb)),
      map.in(Fl.Val.write(b, m, Nat.sub(i, m), x), b1 => Fl.Node.val(a, b1), bk, ps, rb(hb), b1 => j => node.in(a, b1, bk, ps, ha, j))))

def WriteGoal(v: Fl.Val) -> Type:
  @+n: Nat -> @+i: Nat -> @+x: Fl.Val -> @+bk: Nm.Trie<Bk.Def> -> @+ps: List<&2, Fs.Part> -> Ok(v, bk, ps) -> @+g: Ok(x, bk, ps) -> R.True(May.in(Fl.Val.write(v, n, i, x), bk, ps))

# an array with another element
def write.in(v: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: Ok(v, bk, ps), +g: Ok(x, bk, ps)) -> R.True(May.in(Fl.Val.write(v, n, i, x), bk, ps)):
  Vf.val.ind(~WriteGoal,
    ~(u => ih => n0 => i0 => x0 => b0 => p0 => h0 => g0 => Vf.write.elim(u, n0, i0, x0, w => r => Vf.Sub(~WriteGoal, w) -> Ok(w, b0, p0) -> R.True(May.in(r, b0, p0)),
      k => _ => _ => _ => when.in(Bool.and(Bool.and(Sd.Name.is_eq(k, Fl.Name.leaf()), Nat.is_eq(n0, 1n)), Nat.is_eq(i0, 0n)), Some{Fl.Val.ctor{Fl.Name.leaf(), Fl.Val.con{x0, Fl.Val.nil{}}}}, b0, p0, K.and.i(H.Val.in(x0, b0, p0), True{}, g0, {==})),
      k => a => b => s => h1 => Vf.sub.node(~WriteGoal, k, a, b, R.True(May.in(Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n0, i0, x0), b0, p0)), s,
        ga => gb => write.node(k, a, b, n0, i0, x0, b0, p0, h1, ha => ga(Nt.Nat.half(n0), i0, x0, b0, p0, ha, g0), hb => gb(Nt.Nat.half(n0), Nat.sub(i0, Nt.Nat.half(n0)), x0, b0, p0, hb, g0))),
      _ => _ => _ => {==})(ih, h0)), v)(n, i, x, bk, ps, h, g)
