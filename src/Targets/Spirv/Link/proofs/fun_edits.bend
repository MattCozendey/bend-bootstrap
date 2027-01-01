# A run of edits keeps the store a row of its functions
# =====================================================
#
# The functions of the store after the edits are those of the homes after the edits, in some order.

import Base
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Ns
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/proofs/label_sorted.bend as Ls
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cache_homes.bend as Ch
import ./cells_row.bend as R
import ./first_order.bend as Fd
import ./first_slots.bend as S
import ./fun_runs.bend as Ru
import ./fun_state.bend as Fa
import ./fun_steps.bend as Fu
import ./order.bend as Od
import ./pack_all.bend as Pk
import ./pieces.bend as P
import ./store_steps.bend as Sp

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

# The linker sees that a function is the same
# -------------------------------------------

def word.same(x: Cd.Word32, y: Cd.Word32) -> {Rl.Word32.is_eq(x, y) == Od.Word.eq(x, y) : Bool}:
  match x y:
    case Cd.Word32.k{+a0} Cd.Word32.k{+b0}:
      {==}
    case Cd.Word32.k{+a0} Cd.Word32.label{+b0}:
      {==}
    case Cd.Word32.k{+a0} Cd.Word32.high{+b0, +b1}:
      {==}
    case Cd.Word32.k{+a0} Cd.Word32.fn{+b0}:
      {==}
    case Cd.Word32.label{+a0} Cd.Word32.k{+b0}:
      {==}
    case Cd.Word32.label{+a0} Cd.Word32.label{+b0}:
      {==}
    case Cd.Word32.label{+a0} Cd.Word32.high{+b0, +b1}:
      {==}
    case Cd.Word32.label{+a0} Cd.Word32.fn{+b0}:
      {==}
    case Cd.Word32.high{+a0, +a1} Cd.Word32.k{+b0}:
      {==}
    case Cd.Word32.high{+a0, +a1} Cd.Word32.label{+b0}:
      {==}
    case Cd.Word32.high{+a0, +a1} Cd.Word32.high{+b0, +b1}:
      {==}
    case Cd.Word32.high{+a0, +a1} Cd.Word32.fn{+b0}:
      {==}
    case Cd.Word32.fn{+a0} Cd.Word32.k{+b0}:
      {==}
    case Cd.Word32.fn{+a0} Cd.Word32.label{+b0}:
      {==}
    case Cd.Word32.fn{+a0} Cd.Word32.high{+b0, +b1}:
      {==}
    case Cd.Word32.fn{+a0} Cd.Word32.fn{+b0}:
      {==}

def words.if(xs: P.Ws(), ys: P.Ws(), c: Bool) -> {Rl.Words.same(xs, ys, c) == (c && Od.Words.eq(xs, ys)) : Bool}:
  match xs ys c:
    case Nil{} Nil{} True{}:
      {==}
    case Nil{} Nil{} False{}:
      {==}
    case Nil{} Con{_, _} True{}:
      {==}
    case Nil{} Con{_, _} False{}:
      {==}
    case Con{_, _} Nil{} True{}:
      {==}
    case Con{_, _} Nil{} False{}:
      {==}
    case Con{+x, +as} Con{+y, +bs} True{}:
      %word.same(x, y) : {Rl.Words.same(as, bs, Rl.Word32.is_eq(x, y)) == (_ && Od.Words.eq(as, bs)) : Bool}
      words.if(as, bs, Rl.Word32.is_eq(x, y))
    case Con{_, _} Con{_, _} False{}:
      {==}

def same.is(x: Cd.Body, b: Cd.Body, +ef: {Nt.Fn.is_eq(Ru.Fn.of(x), Ru.Fn.of(b)) == True{} : Bool}, +h: {Ru.Same(x, b) == True{} : Bool}) -> {x == b : Cd.Body}:
  match x b:
    case Cd.Body{+f, +a, +m, +ws} Cd.Body{+g, +k, +n, +vs}:
      +c = U32.is_eq(m, n) && Nat.is_eq(a, k)
      +h1 : {(c && Od.Words.eq(ws, vs)) == True{} : Bool} = (%words.if(ws, vs, c) : {_ == True{} : Bool}; h)
      +h2 = K.and.l(c, Od.Words.eq(ws, vs), h1)
      %Ns.fn.eq(f, g, ef) : {Cd.Body{f, a, m, ws} == Cd.Body{_, k, n, vs} : Cd.Body}
      %K.eq.nat(a, k, K.and.r(U32.is_eq(m, n), Nat.is_eq(a, k), h2)) : {Cd.Body{f, a, m, ws} == Cd.Body{f, _, n, vs} : Cd.Body}
      %U.u32.eq(m, n, K.and.l(U32.is_eq(m, n), Nat.is_eq(a, k), h2)) : {Cd.Body{f, a, m, ws} == Cd.Body{f, a, _, vs} : Cd.Body}
      %Od.words.is(ws, vs, K.and.r(c, Od.Words.eq(ws, vs), h1)) : {Cd.Body{f, a, m, ws} == Cd.Body{f, a, m, _} : Cd.Body}
      {==}

def key.of(x: Cd.Body, b: Cd.Body, e: {Ru.Fn.of(x) == Ru.Fn.of(b) : Nt.Fn}) -> {Sp.Key(x) == Sp.Key(b) : S.Name()}:
  match x b:
    case Cd.Body{+f, _, _, _} Cd.Body{+g, _, _, _}:
      Equal.cong(Nt.Fn, S.Name(), u => Lk.Fn.key(u), f, g, e)

# Lists of functions
# ------------------

def Oks(z: Bool, bs: Fs()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2(Fu.Ok(z, b), Oks(z, rest))

def turn.if(c: Bool, -d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +x: Cd.Body, +b: Cd.Body, +ok: Fu.Ok(z, b), +ef: {Nt.Fn.is_eq(Ru.Fn.of(x), Ru.Fn.of(b)) == True{} : Bool}, +f: Fs(), +n: Nat, +sn: P.Small(n), h: Fu.Has<d, z, xs, m0, Con{x, f}>,
  +e: {Ru.Same(x, b) == c : Bool}, low: Fu.Low(Ct.If(~Dn(), c, u => d, u => Ru.Put(x, b, d)), n)) -> Fu.Has<Ct.If(~Dn(), c, u => d, u => Ru.Put(x, b, d)), z, xs, m0, Con{b, f}>:
  match c:
    case True{}:
      %same.is(x, b, ef, e) : Fu.Has<d, z, xs, m0, Con{_, f}>
      h
    case False{}:
      Fa.put.st(d, z, xs, m0, x, b, ok, key.of(x, b, Ns.fn.eq(Ru.Fn.of(x), Ru.Fn.of(b), ef)), f, n, sn, h, low)

def news.st(bs: Fs(), +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +f: Fs(), +n: Nat, +sn: P.Small(n), +ok: Oks(z, bs), h: Fu.Has<d, z, xs, m0, f>, go: Ru.NewsGo(bs, d, n)) -> Fu.Has<Rl.Relocation.news(bs, d), z, xs, m0, Od.Cat(bs, f)>:
  match bs h go:
    case Nil{} g _:
      g
    case Con{+b, +rest} Fu.Has{+cs, st, +thin, +grow, +ord} Tuple{no, Tuple{low, more}}:
      Fu.has.order(Rl.Relocation.news(rest, Ru.New(b, d)), z, xs, m0, Od.Cat(rest, Con{b, f}), Con{b, Od.Cat(rest, f)},
        news.st(rest, Ru.New(b, d), z, xs, m0, Con{b, f}, n, sn, K.p2.snd(Fu.Ok(z, b), Oks(z, rest), ok), Fu.new.st(z, b, K.p2.fst(Fu.Ok(z, b), Oks(z, rest), ok), d, cs, xs, m0, None{}, st, Unit{}, thin, grow, f, ord, n, sn, no, low), more),
        Od.sym(Con{b, Od.Cat(rest, f)}, Od.Cat(rest, Con{b, f}), Od.move(rest, b, f)))

def drop.st(ys: Fs(), +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +f: Fs(), h: Fu.Has<d, z, xs, m0, Od.Cat(ys, f)>) -> Fu.Has<Rl.Relocation.drop(ys, d), z, xs, m0, f>:
  match ys:
    case Nil{}:
      %Equal.sym(Dn(), Rl.Relocation.drop(Nil{}, d), d, Ru.drop.nil(d)) : Fu.Has<_, z, xs, m0, f>
      h
    case Con{+x, +rest}:
      %Equal.sym(Dn(), Rl.Relocation.drop(Con{x, rest}, d), Rl.Relocation.drop(rest, Ru.Gone(x, d)), Ru.drop.next(x, rest, d)) : Fu.Has<_, z, xs, m0, f>
      drop.st(rest, Ru.Gone(x, d), z, xs, m0, f, Fa.gone.st(d, z, xs, m0, x, Od.Cat(rest, f), h))

def next.st(c: Bool, +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +x: Cd.Body, +us: Fs(), +b: Cd.Body, +vs: Fs(), +f: Fs(), +n: Nat, +sn: P.Small(n), +ok: Oks(z, Con{b, vs}), h: Fu.Has<d, z, xs, m0, Con{x, Od.Cat(us, f)}>,
  +e: {Nt.Fn.is_eq(Ru.Fn.of(x), Ru.Fn.of(b)) == c : Bool}, +go: Ru.NextGo(c, x, us, b, vs, d, n, Ru.ReplaceGo(us, vs, Ru.Turn(x, b, d), n)),
  ih: Fu.Has<Ru.Turn(x, b, d), z, xs, m0, Od.Cat(us, Con{b, f})> -> Ru.ReplaceGo(us, vs, Ru.Turn(x, b, d), n) -> Fu.Has<Rl.Relocation.replace(us, vs, Ru.Turn(x, b, d)), z, xs, m0, Od.Cat(vs, Con{b, f})>) ->
  Fu.Has<Ct.If(~Dn(), c, u => Rl.Relocation.replace(us, vs, Ru.Turn(x, b, d)), u => Rl.Relocation.news(Con{b, vs}, Rl.Relocation.drop(Con{x, us}, d))), z, xs, m0, Con{b, Od.Cat(vs, f)}>:
  match c:
    case True{}:
      +t = Ru.Turn(x, b, d)
      +low = K.p2.fst(Fu.Low(t, n), Ru.ReplaceGo(us, vs, t, n), go)
      +more = K.p2.snd(Fu.Low(t, n), Ru.ReplaceGo(us, vs, t, n), go)
      Fu.has.order(Rl.Relocation.replace(us, vs, t), z, xs, m0, Od.Cat(vs, Con{b, f}), Con{b, Od.Cat(vs, f)},
        ih(Fu.has.order(t, z, xs, m0, Con{b, Od.Cat(us, f)}, Od.Cat(us, Con{b, f}), turn.if(Ru.Same(x, b), d, z, xs, m0, x, b, K.p2.fst(Fu.Ok(z, b), Oks(z, vs), ok), e, Od.Cat(us, f), n, sn, h, {==}, low), Od.move(us, b, f)), more),
        Od.sym(Con{b, Od.Cat(vs, f)}, Od.Cat(vs, Con{b, f}), Od.move(vs, b, f)))
    case False{}:
      news.st(Con{b, vs}, Rl.Relocation.drop(Con{x, us}, d), z, xs, m0, f, n, sn, ok, drop.st(Con{x, us}, d, z, xs, m0, f, h), go)

# FACT: the functions ys come in the place of us
def replace.st(us: Fs(), ys: Fs(), +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +f: Fs(), +n: Nat, +sn: P.Small(n), +ok: Oks(z, ys), h: Fu.Has<d, z, xs, m0, Od.Cat(us, f)>, go: Ru.ReplaceGo(us, ys, d, n)) ->
  Fu.Has<Rl.Relocation.replace(us, ys, d), z, xs, m0, Od.Cat(ys, f)>:
  match us ys:
    case Nil{} Nil{}:
      %Equal.sym(Dn(), Rl.Relocation.replace(Nil{}, Nil{}, d), d, Ru.nil.nil(d)) : Fu.Has<_, z, xs, m0, f>
      h
    case Nil{} Con{+b, +rest}:
      %Equal.sym(Dn(), Rl.Relocation.replace(Nil{}, Con{b, rest}, d), Rl.Relocation.news(Con{b, rest}, d), Ru.nil.con(b, rest, d)) : Fu.Has<_, z, xs, m0, Od.Cat(Con{b, rest}, f)>
      news.st(Con{b, rest}, d, z, xs, m0, f, n, sn, ok, h, go)
    case Con{+x, +rest} Nil{}:
      %Equal.sym(Dn(), Rl.Relocation.replace(Con{x, rest}, Nil{}, d), Rl.Relocation.drop(Con{x, rest}, d), Ru.con.nil(x, rest, d)) : Fu.Has<_, z, xs, m0, f>
      drop.st(Con{x, rest}, d, z, xs, m0, f, h)
    case Con{+x, +ks} Con{+b, +vs}:
      %Equal.sym(Dn(), Rl.Relocation.replace(Con{x, ks}, Con{b, vs}, d), Ru.Next(x, ks, b, vs, d), Ru.replace.next(x, ks, b, vs, d)) : Fu.Has<_, z, xs, m0, Con{b, Od.Cat(vs, f)}>
      next.st(Nt.Fn.is_eq(Ru.Fn.of(x), Ru.Fn.of(b)), d, z, xs, m0, x, ks, b, vs, f, n, sn, ok, h, {==}, go,
        a => g => replace.st(ks, vs, Ru.Turn(x, b, d), z, xs, m0, Con{b, f}, n, sn, K.p2.snd(Fu.Ok(z, b), Oks(z, vs), ok), a, g))

# Homes
# -----

def Es() -> Data:
  List<&2, Be.Edit<Fs()>>

# each edit of es has the object that g has for its home
def Same(es: Es(), +g: Ch.Reg()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{h, o, _}, rest}:
      K.P2({G.Get(Fs(), g, h) == o : Maybe<&2, Fs()>}, Same(rest, g))

def same.fair(es: Es(), +g: Ch.Reg(), f: Tu.Fair(Fs(), es, g)) -> Same(es, g):
  match es f:
    case Nil{} _:
      Unit{}
    case Con{Be.Edit{_, _, _}, +rest} Tuple{_, Tuple{e, Tuple{_, more}}}:
      (e, same.fair(rest, g, more))

def same.put(es: Es(), +h: Nt.Home, +p: Maybe<&2, Fs()>, +g: Ch.Reg(), +ig: G.Is(Fs(), g), +e: {Tu.Edited(Fs(), es, h) == None{} : Maybe<&2, Be.Edit<Fs()>>}, n: Same(es, g)) -> Same(es, G.Reg.put(Fs(), g, h, p)):
  match es n:
    case Nil{} _:
      Unit{}
    case Con{Be.Edit{+i, +o, +q}, +rest} Tuple{a, more}:
      +b = Cmp.is_eq(Hm.Home.cmp(h, i))
      +ne = Tu.none.l(Fs(), b, Be.Edit{i, o, q}, Tu.Edited(Fs(), rest, h), e)
      +c = Hm.Home.cmp(h, i)
      +ni : {Cmp.is_eq(Hm.Home.cmp(i, h)) == False{} : Bool} = (%Equal.sym(Cmp, Hm.Home.cmp(i, h), Ord.flip(c), G.flip.is(h, i, c, {==})) : {Cmp.is_eq(_) == False{} : Bool}; Fd.flip.no(c, ne))
      (K.trans3(Maybe<&2, Fs()>, G.Get(Fs(), G.Reg.put(Fs(), g, h, p), i), Ls.At(Fs(), Hm.Home.cmp(i, h), p, G.Get(Fs(), g, i)), G.Get(Fs(), g, i), o,
        G.get.put(Fs(), p, g, h, i, ig), G.at.no(Fs(), Hm.Home.cmp(i, h), p, G.Get(Fs(), g, i), ni), a),
        same.put(rest, h, p, g, ig, Tu.none.r(Fs(), b, Be.Edit{i, o, q}, Tu.Edited(Fs(), rest, h), e), more))

# the homes without h
def Less(+g: Ch.Reg(), +h: Nt.Home) -> Fs():
  Ch.Flat(G.Reg.put(Fs(), g, h, None{}))

def less.old(+g: Ch.Reg(), +h: Nt.Home, +o: Maybe<&2, Fs()>, +e: {G.Get(Fs(), g, h) == o : Maybe<&2, Fs()>}) -> Od.Ord(Ch.Flat(g), Od.Cat(Pk.Of(o), Less(g, h))):
  Od.sym(Od.Cat(Pk.Of(o), Less(g, h)), Ch.Flat(g), (%e : Od.Ord(Od.Cat(Pk.Of(_), Less(g, h)), Ch.Flat(g)); Ch.put.flat(None{}, g, h)))

def less.new(+g: Ch.Reg(), +h: Nt.Home, +o: Maybe<&2, Fs()>, +p: Maybe<&2, Fs()>, +e: {G.Get(Fs(), g, h) == o : Maybe<&2, Fs()>}) -> Od.Ord(Od.Cat(Pk.Of(p), Less(g, h)), Ch.Flat(G.Reg.put(Fs(), g, h, p))):
  +x = Pk.Of(o)
  +y = Pk.Of(p)
  +new = Ch.Flat(G.Reg.put(Fs(), g, h, p))
  +l = Less(g, h)
  Od.sym(new, Od.Cat(y, l), Od.cancel(x, new, Od.Cat(y, l),
    Od.then(Od.Cat(x, new), Od.Cat(y, Ch.Flat(g)), Od.Cat(x, Od.Cat(y, l)), (%e : Od.Ord(Od.Cat(Pk.Of(_), new), Od.Cat(y, Ch.Flat(g))); Ch.put.flat(p, g, h)),
      Od.then(Od.Cat(y, Ch.Flat(g)), Od.Cat(y, Od.Cat(x, l)), Od.Cat(x, Od.Cat(y, l)), Od.app.l(y, Ch.Flat(g), Od.Cat(x, l), less.old(g, h, o, e)), Od.past(y, x, l)))))

def EditsOk(z: Bool, es: Es()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{_, _, p}, rest}:
      K.P2(Oks(z, Pk.Of(p)), EditsOk(z, rest))

# FACT: after fair edits the store has the functions of the new homes. r: the functions of no home
def edits.st(es: Es(), +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +g: Ch.Reg(), +r: Fs(), +n: Nat, +sn: P.Small(n), -old: Ch.Reg(), +ig: G.Is(Fs(), g), +fair: Tu.Fair(Fs(), es, old), +same: Same(es, g), +ok: EditsOk(z, es),
  h: Fu.Has<d, z, xs, m0, Od.Cat(Ch.Flat(g), r)>, go: Ru.EditsGo(es, d, n)) -> Fu.Has<Rl.Relocation.edits(es, d), z, xs, m0, Od.Cat(Ch.Flat(G.Reg.edits(Fs(), es, g)), r)>:
  match es fair same ok go:
    case Nil{} _ _ _ _:
      h
    case Con{Be.Edit{+i, +o, +p}, +rest} Tuple{_, Tuple{_, Tuple{+e, more}}} Tuple{+a, others} Tuple{+k, oks} Tuple{now, later}:
      +g1 = G.Reg.put(Fs(), g, i, p)
      +l = Less(g, i)
      +x = Pk.Of(o)
      +y = Pk.Of(p)
      edits.st(rest, Ru.Swap(o, p, d), z, xs, m0, g1, r, n, sn, old, G.put.is(Fs(), p, g, i, ig), more, same.put(rest, i, p, g, ig, e, others), oks,
        Fu.has.order(Ru.Swap(o, p, d), z, xs, m0, Od.Cat(y, Od.Cat(l, r)), Od.Cat(Ch.Flat(g1), r),
          replace.st(x, y, d, z, xs, m0, Od.Cat(l, r), n, sn, k,
            Fu.has.order(d, z, xs, m0, Od.Cat(Ch.Flat(g), r), Od.Cat(x, Od.Cat(l, r)), h, (%K.app.assoc(Cd.Body, x, l, r) : Od.Ord(Od.Cat(Ch.Flat(g), r), _); Od.app.r(Ch.Flat(g), Od.Cat(x, l), r, less.old(g, i, o, a)))), now),
          (%K.app.assoc(Cd.Body, y, l, r) : Od.Ord(_, Od.Cat(Ch.Flat(g1), r)); Od.app.r(Od.Cat(y, l), Ch.Flat(g1), r, less.new(g, i, o, p, a)))), later)
