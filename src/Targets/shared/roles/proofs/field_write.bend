# roles: the code that writes a field
# ===================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../Pair/Model/impl.bend as F
import ../codec.bend as Cd
import ./field_spec.bend as S
import ./field_num.bend as D
import ./field_go.bend as G
import ./field_put.bend as P

# Places
# ------

def fits.less(+a: Nat, +b: Nat, +l: Gc.Le(a, b), h: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Nat.fits(a) == True{} : Bool}:
  Ft.fits.of(a, N.fits.le(Nu.n32(), a, b, l, (%N.u32.from(b) : {Nat.is_eq(U32.to_nat(_), b) == True{} : Bool}; h)))

# the place after a byte of the memory has 32 bits
def place.fits(+n: Nat, a: Nat, +end: Nat, +c: Ft.Cap(Gc.Pages.most(), end), two: Gc.Le(2n, a), +le: Gc.Le(Nat.add(Nt.Byte.words(1n+n), a), end)) -> {Nt.Nat.fits(1n+n) == True{} : Bool}:
  match a:
    case 0n:
      K.ff({Nt.Nat.fits(1n+n) == True{} : Bool}, two)
    case 1n+(+b):
      +p = Db.Place.a(Nt.Place.of(n, 1n+b))
      fits.less(1n+n, Db.eight(p), K.le.trans(1n+n, Nat.add(Db.eight(b), 1n+n), Db.eight(p), L.le.up(Db.eight(b), 1n+n), Db.place.count(n, b)),
        Ft.eight(p, end, c, (%Equal.sym(Nat, 1n+p, Nat.add(Nt.Byte.words(1n+n), 1n+b), Db.place.next(n, 1n+b)) : Gc.Le(_, end); le)))

# The bytes
# ---------

def Low(x: U32) -> Word(8n):
  D.Byte(U32.or(x, 128))

def field.last(+x: U32, h: {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}) -> {S.Field(x) == [D.Byte(x)] : S.Bytes()}:
  %Equal.sym(Word(8n), D.Byte(x), N.from(8n, U32.to_nat(x)), D.byte.last(x)) : {S.Field(x) == [_] : S.Bytes()}
  G.put.last(U32.to_nat(x), Nil{}, h)

def field.more(+x: U32, h: {Nat.is_lt(U32.to_nat(x), 128n) == False{} : Bool}) -> {S.Field(x) == Con{Low(x), S.Field(U32.shrn(x, 7n))} : S.Bytes()}:
  %Equal.sym(Word(8n), Low(x), N.from(8n, Nat.add(128n, Nat.mod(U32.to_nat(x), 128n))), D.byte.next(x)) : {S.Field(x) == Con{_, S.Field(U32.shrn(x, 7n))} : S.Bytes()}
  %Equal.sym(Nat, U32.to_nat(U32.shrn(x, 7n)), Nat.div(U32.to_nat(x), 128n), D.shifted(x)) : {S.Field(x) == Con{N.from(8n, Nat.add(128n, Nat.mod(U32.to_nat(x), 128n))), F.Field.put(_, Nil{})} : S.Bytes()}
  G.put.more(U32.to_nat(x), Nil{}, h)

# all bytes, once the first one of the field is there
def plus.more(+bs: S.Bytes(), +x: U32, h: {Nat.is_lt(U32.to_nat(x), 128n) == False{} : Bool}) -> {S.Plus(Db.snoc(bs, Low(x)), S.Field(U32.shrn(x, 7n))) == S.Plus(bs, S.Field(x)) : S.Bytes()}:
  %Equal.sym(S.Bytes(), S.Field(x), Con{Low(x), S.Field(U32.shrn(x, 7n))}, field.more(x, h)) : {S.Plus(Db.snoc(bs, Low(x)), S.Field(U32.shrn(x, 7n))) == S.Plus(bs, _) : S.Bytes()}
  K.app.assoc(Word(8n), bs, [Low(x)], S.Field(U32.shrn(x, 7n)))

def plus.last(+bs: S.Bytes(), +x: U32, h: {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}) -> {Db.snoc(bs, D.Byte(x)) == S.Plus(bs, S.Field(x)) : S.Bytes()}:
  %Equal.sym(S.Bytes(), S.Field(x), [D.Byte(x)], field.last(x, h)) : {Db.snoc(bs, D.Byte(x)) == S.Plus(bs, _) : S.Bytes()}
  {==}

# there is room for the byte b after bs, when there is room for more
def room.one(+bs: S.Bytes(), +b: Word(8n), +cs: S.Bytes(), +a: Nat, +end: Nat, +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(S.Plus(Db.snoc(bs, b), cs))), a), end)) -> Gc.Le(Nat.add(Nt.Byte.words(1n+By.len(bs)), a), end):
  +n = By.len(S.Plus(Db.snoc(bs, b), cs))
  +m = {(%Equal.sym(Nat, n, Nat.add(By.len(Db.snoc(bs, b)), By.len(cs)), K.len.app(Word(8n), Db.snoc(bs, b), cs)) : Gc.Le(1n+By.len(bs), _);
    %Equal.sym(Nat, By.len(Db.snoc(bs, b)), 1n+By.len(bs), Db.snoc.len(bs, b)) : Gc.Le(1n+By.len(bs), Nat.add(_, By.len(cs))); K.le.add(1n+By.len(bs), By.len(cs))) : Gc.Le(1n+By.len(bs), n)}
  L.lin([Nt.Byte.words(1n+By.len(bs)), Nt.Byte.words(n), a, end], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (Gb.words.mono(1n+By.len(bs), n, m), (le, Unit{})), {==})

# The run
# -------

def Goal(+q: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +bs: S.Bytes(), +x: U32, +all: S.Bytes()) -> Data:
  {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.write(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(x)], Hp.State.of(S.Mem.with(bs, m, a), r, g), fs)
    == Nt.Res.ret{Nt.Wd.num{By.len(all)}, Hp.State.of(S.Mem.with(all, m, a), r, g)} : Nt.Res}

def ret.eq(+bs: S.Bytes(), +b: Word(8n), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +all: S.Bytes(), e: {Db.snoc(bs, b) == all : S.Bytes()}) ->
  {Nt.Res.ret{Nt.Wd.num{1n+By.len(bs)}, Hp.State.of(S.Mem.with(Db.snoc(bs, b), m, a), r, g)} == Nt.Res.ret{Nt.Wd.num{By.len(all)}, Hp.State.of(S.Mem.with(all, m, a), r, g)} : Nt.Res}:
  %e : {Nt.Res.ret{Nt.Wd.num{1n+By.len(bs)}, Hp.State.of(S.Mem.with(Db.snoc(bs, b), m, a), r, g)} == Nt.Res.ret{Nt.Wd.num{By.len(_)}, Hp.State.of(S.Mem.with(_, m, a), r, g)} : Nt.Res}
  %Db.snoc.len(bs, b) : {Nt.Res.ret{Nt.Wd.num{_}, Hp.State.of(S.Mem.with(Db.snoc(bs, b), m, a), r, g)} == Nt.Res.ret{Nt.Wd.num{By.len(Db.snoc(bs, b))}, Hp.State.of(S.Mem.with(Db.snoc(bs, b), m, a), r, g)} : Nt.Res}
  {==}

def Args(+a: Nat, +n: Nat, +x: U32) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{a}, Nt.Wd.num{n}, S.Wd.u32(x)]

def args(+a: Nat, +n: Nat, +w: Nt.Wd, h: {Nt.Nat.fits(1n+n) == True{} : Bool}) ->
  {Nt.Wds.cons(Some{Nt.Wd.adr{a}}, Nt.Wds.cons(Nt.Op.fit(Nt.Nat.fits(1n+n), Nt.Wd.num{1n+n}), Nt.Wds.cons(Some{w}, Some{Nil{}}))) == Some{[Nt.Wd.adr{a}, Nt.Wd.num{1n+n}, w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Bool, Nt.Nat.fits(1n+n), True{}, h) : {Nt.Wds.cons(Some{Nt.Wd.adr{a}}, Nt.Wds.cons(Nt.Op.fit(_, Nt.Wd.num{1n+n}), Nt.Wds.cons(Some{w}, Some{Nil{}}))) == Some{[Nt.Wd.adr{a}, Nt.Wd.num{1n+n}, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def test(+w: Word(32n), +c: Bool, h: {Nat.is_lt(U32.to_nat(U32{w}), 128n) == c : Bool}) -> {Some{U32.is_lt(U32{w}, 128)} == Some{c} : Maybe<&2, Bool>}:
  O.some(Bool, U32.is_lt(U32{w}, 128), c, (%Equal.sym(Bool, U32.is_lt(U32{w}, 128), Nat.is_lt(U32.to_nat(U32{w}), 128n), Na.lt.to(U32{w}, 128)) : {_ == c : Bool}; h))

# the next byte starts the rest of the field
def turned(+q: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +bs: S.Bytes(), +c: Word(8n), +x: U32, +all: S.Bytes(), h: Goal(q, b, fs, m, r, g, a, Db.snoc(bs, c), x, all)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.write(b)}, Args(a, 1n+By.len(bs), x), Hp.State.of(S.Mem.with(Db.snoc(bs, c), m, a), r, g), fs) == Nt.Res.ret{Nt.Wd.num{By.len(all)}, Hp.State.of(S.Mem.with(all, m, a), r, g)} : Nt.Res}:
  %Db.snoc.len(bs, c) : {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.write(b)}, Args(a, _, x), Hp.State.of(S.Mem.with(Db.snoc(bs, c), m, a), r, g), fs) == Nt.Res.ret{Nt.Wd.num{By.len(all)}, Hp.State.of(S.Mem.with(all, m, a), r, g)} : Nt.Res}
  h

def ShrW(w: Word(32n)) -> Word(32n):
  Word.shr(32n, Word.shr(32n, Word.shr(32n, Word.shr(32n, Word.shr(32n, Word.shr(32n, Word.shr(32n, w)))))))

# the runs with fewer bytes left
def Next(+k: Nat, +q: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +end: Nat) -> Type:
  @+j: Nat -> @+bs: S.Bytes() -> @+w: Word(32n) -> {k == 1n+j : Nat} -> G.Few(j, U32{w}) -> Gc.Le(Nat.add(Nt.Byte.words(By.len(S.Plus(bs, S.Field(U32{w})))), a), end) -> Goal(q, b, fs, m, r, g, a, bs, U32{w}, S.Plus(bs, S.Field(U32{w})))

def body(t: Bool, +q: Nat, k: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Cd.Code.field.write(b)}) == Some{Cd.Fun.field.write(b)} : Maybe<&2, Nt.Fun>},
  +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Gc.Pages.most(), end), +two: Gc.Le(2n, a),
  +bs: S.Bytes(), +w: Word(32n), +few: G.Few(k, U32{w}), +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(S.Plus(bs, S.Field(U32{w})))), a), end), 
  +h: {Nat.is_lt(U32.to_nat(U32{w}), 128n) == t : Bool}, go: Next(k, q, b, fs, m, r, g, a, end)) ->
  Do.Does(Do.Fun.body(Cd.Fun.field.write(b)), q, Args(a, By.len(bs), U32{w}), Hp.State.of(S.Mem.with(bs, m, a), r, g), fs, Nt.Res.ret{Nt.Wd.num{By.len(S.Plus(bs, S.Field(U32{w})))}, Hp.State.of(S.Mem.with(S.Plus(bs, S.Field(U32{w})), m, a), r, g)}):
  match t k:
    case True{} _:
      +x = {U32{w} : U32}
      +v = D.Byte(x)
      +all = S.Plus(bs, S.Field(x))
      +le1 = room.one(bs, v, Nil{}, a, end, (%Equal.sym(S.Bytes(), S.Plus(Db.snoc(bs, v), Nil{}), Db.snoc(bs, v), K.app.nil(Word(8n), Db.snoc(bs, v))) : Gc.Le(Nat.add(Nt.Byte.words(By.len(_)), a), end);
        %Equal.sym(S.Bytes(), Db.snoc(bs, v), all, plus.last(bs, x, h)) : Gc.Le(Nat.add(Nt.Byte.words(By.len(_)), a), end); le))
      Inl{(test(w, True{}, h), (Nt.Place.of(By.len(bs), a), (v, (Hp.State.of(S.Mem.with(Db.snoc(bs, v), m, a), r, g), ({==}, ({==}, (P.state.put(bs, v, m, a, r, g, end, e, le1, two),
        (Nt.Wd.num{1n+By.len(bs)}, (O.fit.yes(Nt.Wd.num{1n+By.len(bs)}, Nt.Nat.fits(1n+By.len(bs)), place.fits(By.len(bs), a, end, c, two, le1)), ret.eq(bs, v, m, r, g, a, all, plus.last(bs, x, h)))))))))))}
    case False{} 0n:
      K.ft(Do.Does(Do.Fun.body(Cd.Fun.field.write(b)), q, Args(a, By.len(bs), U32{w}), Hp.State.of(S.Mem.with(bs, m, a), r, g), fs, Nt.Res.ret{Nt.Wd.num{By.len(S.Plus(bs, S.Field(U32{w})))}, Hp.State.of(S.Mem.with(S.Plus(bs, S.Field(U32{w})), m, a), r, g)}),
        Equal.trans(Bool, True{}, Nat.is_lt(U32.to_nat(U32{w}), 128n), False{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(U32{w}), 128n), True{}, G.few.last(U32{w}, few)), h))
    case False{} 1n+(+k1):
      +x = {U32{w} : U32}
      +v = Low(x)
      +u = ShrW(w)
      +all = S.Plus(bs, S.Field(x))
      +le2 = {(%Equal.sym(S.Bytes(), S.Plus(Db.snoc(bs, v), S.Field(U32{u})), all, plus.more(bs, x, h)) : Gc.Le(Nat.add(Nt.Byte.words(By.len(_)), a), end); le) : Gc.Le(Nat.add(Nt.Byte.words(By.len(S.Plus(Db.snoc(bs, v), S.Field(U32{u})))), a), end)}
      +le1 = room.one(bs, v, S.Field(U32{u}), a, end, le2)
      Inr{(test(w, False{}, h), (Nt.Place.of(By.len(bs), a), (v, (Hp.State.of(S.Mem.with(Db.snoc(bs, v), m, a), r, g), ({==}, ({==}, (P.state.put(bs, v, m, a, r, g, end, e, le1, two),
        (Args(a, 1n+By.len(bs), U32{u}), (args(a, By.len(bs), Nt.Wd.u32{u}, place.fits(By.len(bs), a, end, c, two, le1)),
          turned(q, b, fs, m, r, g, a, bs, v, U32{u}, all, (%plus.more(bs, x, h) : Goal(q, b, fs, m, r, g, a, Db.snoc(bs, v), U32{u}, _);
            go(k1, Db.snoc(bs, v), u, {==}, G.few.next(k1, x, few), le2))))))))))))}

def go(q: Nat, +k: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Cd.Code.field.write(b)}) == Some{Cd.Fun.field.write(b)} : Maybe<&2, Nt.Fun>},
  +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Gc.Pages.most(), end), +two: Gc.Le(2n, a),
  +bs: S.Bytes(), +w: Word(32n), +few: G.Few(k, U32{w}), +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(S.Plus(bs, S.Field(U32{w})))), a), end), +steps: Gc.Le(1n+k, q)) ->
  Goal(q, b, fs, m, r, g, a, bs, U32{w}, S.Plus(bs, S.Field(U32{w}))):
  match q:
    case 0n:
      K.ff(Goal(0n, b, fs, m, r, g, a, bs, U32{w}, S.Plus(bs, S.Field(U32{w}))), steps)
    case 1n+(+p):
      Do.fun.run(Cd.Fun.field.write(b), p, Args(a, By.len(bs), U32{w}), Hp.State.of(S.Mem.with(bs, m, a), r, g), fs, Nt.Res.ret{Nt.Wd.num{By.len(S.Plus(bs, S.Field(U32{w})))}, Hp.State.of(S.Mem.with(S.Plus(bs, S.Field(U32{w})), m, a), r, g)}, found, {==},
        body(Nat.is_lt(U32.to_nat(U32{w}), 128n), p, k, b, fs, found, m, r, g, a, end, e, c, two, bs, w, few, le, {==},
          +j => +b2 => +u => ek => +f2 => +l2 => go(p, j, b, fs, found, m, r, g, a, end, e, c, two, b2, u, f2, l2, (%ek : Gc.Le(_, p); steps))))

def S.field.write(fs, b, found, m, r, g, a, end, bs, v, room, q, steps):
  match v room:
    case U32{+w} Tuple{+e, Tuple{+c, Tuple{+two, +le}}}:
      go(q, 4n, b, fs, found, m, r, g, a, end, e, c, two, bs, w, G.few.all(U32{w}), le, steps)
