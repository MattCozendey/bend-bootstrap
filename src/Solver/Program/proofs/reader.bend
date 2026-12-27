import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../../Core/impl.bend as C
import ../../Core/proofs/array.bend as Ar
import ../../Core/proofs/places.bend as P
import ../../Core/proofs/top_nums.bend as Tn
import ../protocol.bend as Pr
import ../compact.bend as Cp
import ./turns.bend as L
import ./tokens.bend as Nu
import ../reader.bend as J
import ./table.bend as T

# ../reader.bend reads the compact bytes
# ======================================
#
# law_reader is Law.Reader of it. The reader is as far as the bytes of compact.bend say (Means): the stack of the innermost
# open part is that of its bytes, each stack below it is that of the bytes of the part that holds it, and the stack of all
# is that of the bytes of the book (Frames); each part that ended is in the table at its number (Parts). A lost reader
# stands for bytes that give no book, whatever comes after them (Doomed).

# Types
# -----

def Items() -> Data:
  List<&2, Bk.Item>

def Bytes() -> Data:
  List<&2, Word(8n)>

def Opens() -> Data:
  List<&2, Bytes()>

# Runs of Bk.Book.read
# --------------------

def Run(xs: Bytes(), r: Cp.Run) -> Cp.Run:
  Cp.Unpack.run(xs, r)

def On(st: Items()) -> Cp.Run:
  Cp.Run{Some{st}, None{}}

# r2 is r with the items more below, when r has a stack
def Framed(r: Cp.Run, -r2: Cp.Run, -more: Items()) -> Data:
  match r:
    case Cp.Run{Some{st}, tag}:
      {r2 == Cp.Run{Some{K.app(Bk.Item, st, more)}, tag} : Cp.Run}
    case Cp.Run{None{}, _}:
      Unit

def step_below(r0: Maybe<List<&2, Bk.Item>>, -r1: Maybe<List<&2, Bk.Item>>, +tag: Word(8n), -b: Word(8n), +more: Items(), h: Nu.Below(r0, r1, more)) ->
  Nu.Below(Bk.Book.read.step(r0, tag, b), Bk.Book.read.step(r1, tag, b), more):
  match r0 h:
    case Some{+st} h:
      %Equal.sym(Maybe<List<&2, Bk.Item>>, r1, Some{K.app(Bk.Item, st, more)}, h) : Nu.Below(Bk.Book.read.step(Some{st}, tag, b), Bk.Book.read.step(_, tag, b), more)
      Nu.token_below(Word.to_nat(8n, tag), st, b, more)
    case None{} _:
      Unit{}

# what the bytes make of a stack, they make of it with more below
def frame(xs: Bytes(), tag: Maybe<&2, Word(8n)>, r0: Maybe<List<&2, Bk.Item>>, -r1: Maybe<List<&2, Bk.Item>>, +more: Items(), h: Nu.Below(r0, r1, more)) ->
  Framed(Run(xs, Cp.Run{r0, tag}), Run(xs, Cp.Run{r1, tag}), more):
  match xs tag r0 h:
    case Nil{} _ Some{st} h:
      Equal.cong(Maybe<List<&2, Bk.Item>>, Cp.Run, s => Cp.Run{s, tag}, r1, Some{K.app(Bk.Item, st, more)}, h)
    case Nil{} _ None{} _:
      Unit{}
    case Con{x, rest} None{} r0 h:
      frame(rest, Some{x}, r0, r1, more, h)
    case Con{x, rest} Some{+t} Some{+st} h:
      frame(rest, None{}, Bk.Book.read.step(Some{st}, t, x), Bk.Book.read.step(r1, t, x), more, step_below(Some{st}, r1, t, x, more, h))
    case Con{x, rest} Some{+t} None{} _:
      frame(rest, None{}, None{}, Bk.Book.read.step(r1, t, x), more, Unit{})

def run_app(xs: Bytes(), +ys: Bytes(), r: Cp.Run) -> {Run(List.append(&2, Word(8n), xs, ys), r) == Run(ys, Run(xs, r)) : Cp.Run}:
  match xs r:
    case Nil{} _:
      {==}
    case Con{x, rest} Cp.Run{st, None{}}:
      run_app(rest, ys, Cp.Run{st, Some{x}})
    case Con{x, rest} Cp.Run{st, Some{t}}:
      run_app(rest, ys, Cp.Run{Bk.Book.read.step(st, t, x), None{}})

# Bk.Book.read is the run, and then its end
def Done(r: Cp.Run) -> Maybe<List<&2, Bk.Def>>:
  match r:
    case Cp.Run{st, None{}}:
      Bk.Book.read.done(st)
    case Cp.Run{_, Some{_}}:
      None{}

def read_run(xs: Bytes(), st: Maybe<List<&2, Bk.Item>>) -> {Bk.Book.read.go(xs, st) == Done(Run(xs, Cp.Run{st, None{}})) : Maybe<List<&2, Bk.Def>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{t, Con{b, rest}}:
      read_run(rest, Bk.Book.read.step(st, t, b))

# Frames
# ------

# the bytes t take the stack acc to acc2, whatever is below it: a token, or a part of one item
def Tok(t: Bytes(), acc: Items(), acc2: Items()) -> Data:
  Sigma<&2, &2, Word(8n), tag => Sigma<&2, &2, Word(8n), b => Sigma<&2, &2, {t == [tag, b] : Bytes()}, _ => {Bk.Book.read.step(Some{acc}, tag, b) == Some{acc2} : Maybe<List<&2, Bk.Item>>}>>>

def Part(t: Bytes(), acc: Items(), acc2: Items()) -> Data:
  Sigma<&2, &2, Bk.Item, x => Sigma<&2, &2, {Run(t, Cp.Unpack.empty()) == On([x]) : Cp.Run}, _ => {acc2 == Con{x, acc} : Items()}>>

def Moves(t: Bytes(), acc: Items(), acc2: Items()) -> Data:
  Either<&2, &2, Tok(t, acc, acc2), Part(t, acc, acc2)>

# acc is the stack of the innermost open part, and below it come those of outer, one for each part that holds it
def Frames(acc: Items(), outer: List<&2, Items()>, opens: Opens(), out: Bytes()) -> Data:
  match outer opens:
    case Nil{} Nil{}:
      {Run(out, Cp.Unpack.empty()) == On(acc) : Cp.Run}
    case Con{f, more} Con{o, rest}:
      Sigma<&2, &2, {Run(o, Cp.Unpack.empty()) == On(acc) : Cp.Run}, _ => Frames(K.app(Bk.Item, acc, f), more, rest, out)>
    case _ _:
      Empty

# a part of one item puts it on any stack
def part_on(p: Bytes(), -x: Bk.Item, +w: Items(), e: {Run(p, Cp.Unpack.empty()) == On([x]) : Cp.Run}) -> {Run(p, On(w)) == On(Con{x, w}) : Cp.Run}:
  %e : Framed(_, Run(p, On(w)), w)
  frame(p, None{}, Some{Nil{}}, Some{w}, w, {==})

def moves(t: Bytes(), +acc: Items(), -acc2: Items(), mv: Moves(t, acc, acc2), +w: Items()) -> {Run(t, On(K.app(Bk.Item, acc, w))) == On(K.app(Bk.Item, acc2, w)) : Cp.Run}:
  match mv:
    case Inl{Tuple{tag, Tuple{b, Tuple{et, e}}}}:
      %Equal.sym(Bytes(), t, [tag, b], et) : {Run(_, On(K.app(Bk.Item, acc, w))) == On(K.app(Bk.Item, acc2, w)) : Cp.Run}
      Equal.cong(Maybe<List<&2, Bk.Item>>, Cp.Run, s => Cp.Run{s, None{}}, Bk.Book.read.step(Some{K.app(Bk.Item, acc, w)}, tag, b), Some{K.app(Bk.Item, acc2, w)},
        Nu.token_on(Word.to_nat(8n, tag), acc, b, acc2, w, e))
    case Inr{Tuple{x, Tuple{e, ea}}}:
      %Equal.sym(Items(), acc2, Con{x, acc}, ea) : {Run(t, On(K.app(Bk.Item, acc, w))) == On(K.app(Bk.Item, _, w)) : Cp.Run}
      part_on(t, x, K.app(Bk.Item, acc, w), e)

def moved(o: Bytes(), +t: Bytes(), +acc: Items(), +acc2: Items(), e: {Run(o, Cp.Unpack.empty()) == On(acc) : Cp.Run}, mv: Moves(t, acc, acc2)) ->
  {Run(List.append(&2, Word(8n), o, t), Cp.Unpack.empty()) == On(acc2) : Cp.Run}:
  %Equal.sym(Cp.Run, Run(List.append(&2, Word(8n), o, t), Cp.Unpack.empty()), Run(t, Run(o, Cp.Unpack.empty())), run_app(o, t, Cp.Unpack.empty())) : {_ == On(acc2) : Cp.Run}
  %Equal.sym(Cp.Run, Run(o, Cp.Unpack.empty()), On(acc), e) : {Run(t, _) == On(acc2) : Cp.Run}
  %K.app.nil(Bk.Item, acc) : {Run(t, On(_)) == On(acc2) : Cp.Run}
  %K.app.nil(Bk.Item, acc2) : {Run(t, On(K.app(Bk.Item, acc, Nil{}))) == On(_) : Cp.Run}
  moves(t, acc, acc2, mv, Nil{})

def moves_below(-t: Bytes(), +acc: Items(), -acc2: Items(), +f: Items(), mv: Moves(t, acc, acc2)) -> Moves(t, K.app(Bk.Item, acc, f), K.app(Bk.Item, acc2, f)):
  match mv:
    case Inl{Tuple{+tag, Tuple{+b, Tuple{et, e}}}}:
      Inl{Tuple{tag, Tuple{b, Tuple{et, Nu.token_on(Word.to_nat(8n, tag), acc, b, acc2, f, e)}}}}
    case Inr{Tuple{+x, Tuple{e, ea}}}:
      Inr{Tuple{x, Tuple{e, Equal.cong(Items(), Items(), l => K.app(Bk.Item, l, f), acc2, Con{x, acc}, ea)}}}

# the bytes t come to the book and to each open part
def frames_put(outer: List<&2, Items()>, opens: Opens(), +acc: Items(), +acc2: Items(), +out: Bytes(), +t: Bytes(), h: Frames(acc, outer, opens, out), +mv: Moves(t, acc, acc2)) ->
  Frames(acc2, outer, Cp.Unpack.add(opens, t), List.append(&2, Word(8n), out, t)):
  match outer opens h:
    case Nil{} Nil{} h:
      moved(out, t, acc, acc2, h, mv)
    case Con{+f, more} Con{o, rest} Tuple{e, h2}:
      Tuple{moved(o, t, acc, acc2, e, mv), frames_put(more, rest, K.app(Bk.Item, acc, f), K.app(Bk.Item, acc2, f), out, t, h2, moves_below(t, acc, acc2, f, mv))}
    case Nil{} Con{_, _} h:
      Empty.absurd(Frames(acc2, Nil{}, Cp.Unpack.add(opens, t), List.append(&2, Word(8n), out, t)), h)
    case Con{_, _} Nil{} h:
      Empty.absurd(Frames(acc2, outer, Nil{}, List.append(&2, Word(8n), out, t)), h)

# Numbers
# -------

# d is 23, but a checker counts up to 2^d when it knows that
def Fits(d: Nat, n: Nat) -> Data:
  {Nat.is_lt(n, P.Pow(d)) == True{} : Bool}

# N is the number of the next new part. The number u is of a part that is there
def Old(N: Nat, u: U32) -> Data:
  {Nat.is_lt(U32.to_nat(u), N) == True{} : Bool}

def pow_fits(+d: Nat, +ed: {23n == d : Nat}) -> {N.fits(32n, P.Pow(d)) == True{} : Bool}:
  Tn.pow_fits(d, (%ed : {Nat.is_le(_, 24n) == True{} : Bool}; {==} : {Nat.is_le(d, 24n) == True{} : Bool}))

def room_u(+d: Nat, +ed: {23n == d : Nat}) -> {Cp.Unpack.ROOM() == U.U(P.Pow(d)) : U32}:
  +shifted = {(%ed : {Cp.Unpack.ROOM() == U32.shln(U.U(1n), _) : U32}; {==}) : {Cp.Unpack.ROOM() == U32.shln(U.U(1n), d) : U32}}
  %Equal.sym(Nat, P.Pow(d), Q.times2(d, 1n), Tn.pow_times(d)) : {Cp.Unpack.ROOM() == U.U(_) : U32}
  Equal.trans(U32, Cp.Unpack.ROOM(), U32.shln(U.U(1n), d), U.U(Q.times2(d, 1n)), shifted, Q.u32.shl(d, 1n))

def room(+d: Nat, +ed: {23n == d : Nat}) -> {U32.to_nat(Cp.Unpack.ROOM()) == P.Pow(d) : Nat}:
  Equal.trans(Nat, U32.to_nat(Cp.Unpack.ROOM()), U32.to_nat(U.U(P.Pow(d))), P.Pow(d),
    Equal.cong(U32, Nat, u => U32.to_nat(u), Cp.Unpack.ROOM(), U.U(P.Pow(d)), room_u(d, ed)), Ix.to.from(P.Pow(d), pow_fits(d, ed)))

def fits(+d: Nat, +ed: {23n == d : Nat}, +n: Nat, h: {Nat.is_le(n, P.Pow(d)) == True{} : Bool}) -> {N.fits(32n, n) == True{} : Bool}:
  N.fits.le(32n, n, P.Pow(d), h, pow_fits(d, ed))

# the U32 of a small n counts to n
def nat_is(+d: Nat, +ed: {23n == d : Nat}, +n: Nat, h: Fits(d, n)) -> {U32.to_nat(U.U(n)) == n : Nat}:
  Ix.to.from(n, fits(d, ed, n, K.lt.weak(n, P.Pow(d), h)))

def Put(N: Nat, x: Bk.Item, t: J.Table) -> J.Table:
  J.Table.put(12n, U.U(N), x, t)

def far(+d: Nat, +ed: {23n == d : Nat}, +u: U32, h: Old(P.Pow(d), u), f: {N.fits(32n, U32.to_nat(u)) == True{} : Bool}) -> {U32.shrn(u, 24n) == 0 : U32}:
  %Equal.sym(Nat, 23n, d, ed) : {U32.shrn(u, 1n+_) == 0 : U32}
  T.far(d, u, h, f)

def apart_if(+d: Nat, +ed: {23n == d : Nat}, b: Bool, +N: Nat, +j: U32, h: Fits(d, N), +o: Old(N, j), +e: {T.Same(12n, U.U(N), j) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +hn = h
      +hj = K.lt.le.lt(U32.to_nat(j), N, P.Pow(d), o, K.lt.weak(N, P.Pow(d), hn))
      +i = U.U(N)
      +ei = nat_is(d, ed, N, hn)
      +same = T.same(12n, i, j,
        Equal.trans(U32, U32.shrn(i, 24n), 0, U32.shrn(j, 24n),
          far(d, ed, i, (%Equal.sym(Nat, U32.to_nat(i), N, ei) : Fits(d, _); hn : Old(P.Pow(d), i)), A.fits.u32(i)),
          Equal.sym(U32, U32.shrn(j, 24n), 0, far(d, ed, j, hj, A.fits.u32(j)))), e)
      Ar.no({True{} == False{} : Bool},
        Equal.trans(Bool, False{}, Nat.is_eq(N, N), True{},
          Equal.sym(Bool, Nat.is_eq(N, N), False{}, K.lt.ne(N, N, (%ei : {Nat.is_lt(_, N) == True{} : Bool}; %Equal.sym(U32, i, j, same) : {Nat.is_lt(U32.to_nat(_), N) == True{} : Bool}; o : {Nat.is_lt(N, N) == True{} : Bool}))),
          K.eq.refl(N)))

# an old number keeps its item
def keep(+d: Nat, +ed: {23n == d : Nat}, +N: Nat, +j: U32, +x: Bk.Item, +t: J.Table, h: Fits(d, N), o: Old(N, j)) -> {J.Table.get(12n, j, Put(N, x, t)) == J.Table.get(12n, j, t) : Bk.Item}:
  T.get_other(12n, U.U(N), j, x, t, apart_if(d, ed, T.Same(12n, U.U(N), j), N, j, h, o, {==}))

# i is below 1 + n and is not n, so it is below n
def lt_up(i: Nat, n: Nat, h: {Nat.is_lt(i, 1n+n) == True{} : Bool}, g: {Nat.is_eq(i, n) == False{} : Bool}) -> {Nat.is_lt(i, n) == True{} : Bool}:
  match i n:
    case 0n 0n:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, g))
    case 0n 1n+_:
      {==}
    case 1n+0n 0n:
      K.ff({Nat.is_lt(1n, 0n) == True{} : Bool}, h)
    case 1n+1n+a 0n:
      K.ff({Nat.is_lt(1n+1n+a, 0n) == True{} : Bool}, h)
    case 1n+a 1n+b:
      lt_up(a, b, h, g)

# Parts
# -----

def Len(ps: Opens()) -> Nat:
  List.length(&2, Bytes(), ps)

# each part that ended has its item in the table, at the number of parts before it
def Parts(t: J.Table, ps: Opens()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{p, rest}:
      Sigma<&2, &2, {Run(p, Cp.Unpack.empty()) == On([J.Table.get(12n, U.U(Len(rest)), t)]) : Cp.Run}, _ => Parts(t, rest)>

def parts_keep(+d: Nat, +ed: {23n == d : Nat}, ps: Opens(), +N: Nat, +x: Bk.Item, +t: J.Table, h: Parts(t, ps), le: {Nat.is_le(Len(ps), N) == True{} : Bool}, +fn: Fits(d, N)) -> Parts(Put(N, x, t), ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{p, +rest} Tuple{e, h2}:
      +lt = K.le.lt(Len(rest), N, le)
      +fj = K.lt.le.lt(Len(rest), N, P.Pow(d), lt, K.lt.weak(N, P.Pow(d), fn))
      +old = {(%Equal.sym(Nat, U32.to_nat(U.U(Len(rest))), Len(rest), nat_is(d, ed, Len(rest), fj)) : {Nat.is_lt(_, N) == True{} : Bool}; lt) : Old(N, U.U(Len(rest)))}
      Tuple{(%Equal.sym(Bk.Item, J.Table.get(12n, U.U(Len(rest)), Put(N, x, t)), J.Table.get(12n, U.U(Len(rest)), t), keep(d, ed, N, U.U(Len(rest)), x, t, fn, old)) : {Run(p, Cp.Unpack.empty()) == On([_]) : Cp.Run}; e),
        parts_keep(d, ed, rest, N, x, t, h2, K.lt.weak(Len(rest), N, lt), fn)}

# the part that ends now
def parts_add(+d: Nat, +ed: {23n == d : Nat}, +ps: Opens(), +p: Bytes(), +x: Bk.Item, +t: J.Table, h: Parts(t, ps), fn: Fits(d, Len(ps)), e: {Run(p, Cp.Unpack.empty()) == On([x]) : Cp.Run}) ->
  Parts(Put(Len(ps), x, t), Con{p, ps}):
  Tuple{(%Equal.sym(Bk.Item, J.Table.get(12n, U.U(Len(ps)), Put(Len(ps), x, t)), x, T.get_same(12n, U.U(Len(ps)), x, t)) : {Run(p, Cp.Unpack.empty()) == On([_]) : Cp.Run}; e), parts_keep(d, ed, ps, Len(ps), x, t, h, K.le.refl(Len(ps)), fn)}

# whether the part at the head of ps is the part i
def Here(ps: Opens(), i: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{_, rest}:
      Nat.is_eq(i, Len(rest))

def Got(ps: Opens(), i: Nat, t: J.Table) -> Data:
  Sigma<&2, &2, Bytes(), p => Sigma<&2, &2, {Cp.Unpack.part(i, ps) == Some{p} : Maybe<&2, Bytes()>}, _ => {Run(p, Cp.Unpack.empty()) == On([J.Table.get(12n, U.U(i), t)]) : Cp.Run}>>

def got_up(-p: Bytes(), +rest: Opens(), +i: Nat, -t: J.Table, eb: {Nat.is_eq(i, Len(rest)) == False{} : Bool}, g: Got(rest, i, t)) -> Got(Con{p, rest}, i, t):
  match g:
    case Tuple{q, Tuple{eq, er}}:
      Tuple{q, Tuple{(%Equal.sym(Bool, Nat.is_eq(i, Len(rest)), False{}, eb) : {Cp.Unpack.at(_, p, Cp.Unpack.part(i, rest)) == Some{q} : Maybe<&2, Bytes()>}; eq), er}}

# a part that ended is there, with its item
def part_got(ps: Opens(), +i: Nat, +t: J.Table, h: Parts(t, ps), lt: {Nat.is_lt(i, Len(ps)) == True{} : Bool}, b: Bool, eb: {Here(ps, i) == b : Bool}) -> Got(ps, i, t):
  match ps h b eb:
    case Nil{} _ _ _:
      K.lt.zero(Got(Nil{}, i, t), i, lt)
    case Con{+p, +rest} Tuple{e, _} True{} +eb:
      +ei = K.eq.nat(i, Len(rest), eb)
      Tuple{p, Tuple{(%Equal.sym(Bool, Nat.is_eq(i, Len(rest)), True{}, eb) : {Cp.Unpack.at(_, p, Cp.Unpack.part(i, rest)) == Some{p} : Maybe<&2, Bytes()>}; {==}),
        (%Equal.sym(Nat, i, Len(rest), ei) : {Run(p, Cp.Unpack.empty()) == On([J.Table.get(12n, U.U(_), t)]) : Cp.Run}; e)}}
    case Con{+p, +rest} Tuple{_, h2} False{} +eb:
      got_up(p, rest, i, t, eb, part_got(rest, i, t, h2, lt_up(i, Len(rest), lt, eb), Here(rest, i), {==}))

# no part has a number that high
def part_none(ps: Opens(), +i: Nat, lt: {Nat.is_lt(i, Len(ps)) == False{} : Bool}, b: Bool, eb: {Here(ps, i) == b : Bool}) -> {Cp.Unpack.part(i, ps) == None{} : Maybe<&2, Bytes()>}:
  match ps b eb:
    case Nil{} _ _:
      {==}
    case Con{p, +rest} True{} eb:
      +n = Len(rest)
      K.ff({Cp.Unpack.part(i, Con{p, rest}) == None{} : Maybe<&2, Bytes()>},
        Equal.trans(Bool, False{}, Nat.is_lt(n, 1n+n), True{},
          Equal.sym(Bool, Nat.is_lt(n, 1n+n), False{}, (%K.eq.nat(i, n, eb) : {Nat.is_lt(_, 1n+n) == False{} : Bool}; lt)),
          K.le.lt(n, 1n+n, K.le.refl(1n+n))))
    case Con{p, +rest} False{} eb:
      +n = Len(rest)
      %Equal.sym(Bool, Nat.is_eq(i, n), False{}, eb) : {Cp.Unpack.at(_, p, Cp.Unpack.part(i, rest)) == None{} : Maybe<&2, Bytes()>}
      part_none(rest, i, Ho.lt.no(i, n, K.le.trans(n, 1n+n, i, K.le.succ(n, n, K.le.refl(n)), K.lt.not(i, 1n+n, lt))), Here(rest, i), {==})

# Doomed
# ------

def Lost(r: Cp.Run) -> Data:
  match r:
    case Cp.Run{None{}, _}:
      Unit
    case Cp.Run{Some{_}, _}:
      Empty

def AnyLost(os: Opens()) -> Data:
  match os:
    case Nil{}:
      Empty
    case Con{o, rest}:
      Either<&2, &2, Lost(Run(o, Cp.Unpack.empty())), AnyLost(rest)>

# the bytes of the book, or of a part that has not ended, can no longer be read
def Stuck(u: Cp.Unpack) -> Data:
  match u:
    case Cp.Unpack{out, _, opens, _}:
      Either<&2, &2, Lost(Run(out, Cp.Unpack.empty())), AnyLost(opens)>

def Doomed(z: Maybe<&2, Cp.Unpack>) -> Data:
  match z:
    case None{}:
      Unit
    case Some{u}:
      Stuck(u)

def lost_run(t: Bytes(), tag: Maybe<&2, Word(8n)>) -> Lost(Run(t, Cp.Run{None{}, tag})):
  match t tag:
    case Nil{} _:
      Unit{}
    case Con{x, rest} None{}:
      lost_run(rest, Some{x})
    case Con{x, rest} Some{_}:
      lost_run(rest, None{})

def lost_from(+t: Bytes(), r: Cp.Run, h: Lost(r)) -> Lost(Run(t, r)):
  match r h:
    case Cp.Run{None{}, tag} _:
      lost_run(t, tag)
    case Cp.Run{Some{st}, tag} h:
      Empty.absurd(Lost(Run(t, Cp.Run{Some{st}, tag})), h)

def lost_app(+o: Bytes(), +t: Bytes(), h: Lost(Run(o, Cp.Unpack.empty()))) -> Lost(Run(List.append(&2, Word(8n), o, t), Cp.Unpack.empty())):
  %Equal.sym(Cp.Run, Run(List.append(&2, Word(8n), o, t), Cp.Unpack.empty()), Run(t, Run(o, Cp.Unpack.empty())), run_app(o, t, Cp.Unpack.empty())) : Lost(_)
  lost_from(t, Run(o, Cp.Unpack.empty()), h)

def any_add(os: Opens(), +t: Bytes(), h: AnyLost(os)) -> AnyLost(Cp.Unpack.add(os, t)):
  match os h:
    case Nil{} h:
      h
    case Con{o, rest} Inl{l}:
      Inl{lost_app(o, t, l)}
    case Con{o, rest} Inr{a}:
      Inr{any_add(rest, t, a)}

def lost_one(r: Cp.Run, h: Lost(r)) -> {Cp.Unpack.one(r) == False{} : Bool}:
  match r h:
    case Cp.Run{None{}, _} _:
      {==}
    case Cp.Run{Some{_}, _} h:
      Empty.absurd({Cp.Unpack.one(r) == False{} : Bool}, h)

# the bytes t come to the book and to each open part
def stuck_put(out: Bytes(), opens: Opens(), +t: Bytes(), h: Either<&2, &2, Lost(Run(out, Cp.Unpack.empty())), AnyLost(opens)>) ->
  Either<&2, &2, Lost(Run(List.append(&2, Word(8n), out, t), Cp.Unpack.empty())), AnyLost(Cp.Unpack.add(opens, t))>:
  match h:
    case Inl{l}:
      Inl{lost_app(out, t, l)}
    case Inr{a}:
      Inr{any_add(opens, t, a)}

def doomed_ended(ok: Bool, -u: Cp.Unpack, h: Stuck(u)) -> Doomed(Cp.Unpack.ended(ok, u)):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def doomed_end_part(opens: Opens(), -out: Bytes(), +parts: Opens(), h: Either<&2, &2, Lost(Run(out, Cp.Unpack.empty())), AnyLost(opens)>) -> Doomed(Cp.Unpack.end(opens, out, parts)):
  match opens h:
    case Nil{} _:
      Unit{}
    case Con{+p, rest} Inl{l}:
      doomed_ended(Bool.and(Cp.Unpack.one(Run(p, Cp.Unpack.empty())), U32.is_lt(U32.from_nat(Len(parts)), Cp.Unpack.ROOM())), Cp.Unpack{out, Con{p, parts}, rest, Cp.Mode.idle{}}, Inl{l})
    case Con{+p, rest} Inr{Inl{lp}}:
      %Equal.sym(Bool, Cp.Unpack.one(Run(p, Cp.Unpack.empty())), False{}, lost_one(Run(p, Cp.Unpack.empty()), lp)) :
        Doomed(Cp.Unpack.ended(Bool.and(_, U32.is_lt(U32.from_nat(Len(parts)), Cp.Unpack.ROOM())), Cp.Unpack{out, Con{p, parts}, rest, Cp.Mode.idle{}}))
      Unit{}
    case Con{+p, rest} Inr{Inr{a}}:
      doomed_ended(Bool.and(Cp.Unpack.one(Run(p, Cp.Unpack.empty())), U32.is_lt(U32.from_nat(Len(parts)), Cp.Unpack.ROOM())), Cp.Unpack{out, Con{p, parts}, rest, Cp.Mode.idle{}}, Inr{a})

def doomed_idle(b: Bool, e: Bool, r: Bool, l: Bool, +x: Word(8n), out: Bytes(), +parts: Opens(), opens: Opens(), h: Either<&2, &2, Lost(Run(out, Cp.Unpack.empty())), AnyLost(opens)>) ->
  Doomed(Cp.Unpack.idle(b, e, r, l, x, out, parts, opens)):
  match b e r l h:
    case True{} _ _ _ Inl{l}:
      Inl{l}
    case True{} _ _ _ Inr{a}:
      Inr{Inr{a}}
    case False{} True{} _ _ h:
      doomed_end_part(opens, out, parts, h)
    case False{} False{} True{} _ h:
      h
    case False{} False{} False{} True{} h:
      h
    case False{} False{} False{} False{} h:
      stuck_put(out, opens, [x, Word.zero(8n)], h)

def doomed_copy(p: Maybe<&2, Bytes()>, out: Bytes(), -parts: Opens(), opens: Opens(), h: Either<&2, &2, Lost(Run(out, Cp.Unpack.empty())), AnyLost(opens)>) ->
  Doomed(Cp.Unpack.copy(p, out, parts, opens)):
  match p:
    case Some{+t}:
      stuck_put(out, opens, t, h)
    case None{}:
      Unit{}

# a doomed book stays doomed
def doomed_next(u: Cp.Unpack, +x: Word(8n), h: Stuck(u)) -> Doomed(Cp.Unpack.next(u, x)):
  match u h:
    case Cp.Unpack{out, +parts, opens, Cp.Mode.idle{}} h:
      doomed_idle(U32.is_eq(Sd.Byte.to_u32(x), 253), U32.is_eq(Sd.Byte.to_u32(x), 254), U32.is_eq(Sd.Byte.to_u32(x), 255), U32.is_eq(Sd.Byte.to_u32(x), 6), x, out, parts, opens, h)
    case Cp.Unpack{out, parts, opens, Cp.Mode.tag{+t}} h:
      stuck_put(out, opens, [t, x], h)
    case Cp.Unpack{out, +parts, opens, Cp.Mode.ref{Con{a, Con{b, Nil{}}}}} h:
      doomed_copy(Cp.Unpack.part(U32.to_nat(Cp.Unpack.index(C.Num.next([Word.zero(8n), a, b, x]))), parts), out, parts, opens, h)
    case Cp.Unpack{_, _, _, Cp.Mode.ref{Nil{}}} h:
      h
    case Cp.Unpack{_, _, _, Cp.Mode.ref{Con{_, Nil{}}}} h:
      h
    case Cp.Unpack{_, _, _, Cp.Mode.ref{Con{_, Con{_, Con{_, _}}}}} h:
      h

def done_lost(r: Cp.Run, h: Lost(r)) -> {Done(r) == None{} : Maybe<List<&2, Bk.Def>>}:
  match r h:
    case Cp.Run{None{}, None{}} _:
      {==}
    case Cp.Run{None{}, Some{_}} _:
      {==}
    case Cp.Run{Some{_}, _} h:
      Empty.absurd({Done(r) == None{} : Maybe<List<&2, Bk.Def>>}, h)

# a doomed book gives none
def doomed_end(z: Maybe<&2, Cp.Unpack>, h: Doomed(z)) -> {Cp.Unpack.book(Cp.Unpack.text(z)) == None{} : Maybe<List<&2, Bk.Def>>}:
  match z h:
    case None{} _:
      {==}
    case Some{Cp.Unpack{+out, _, Nil{}, Cp.Mode.idle{}}} Inl{l}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(out, Some{Nil{}}), Done(Run(out, Cp.Unpack.empty())), None{}, read_run(out, Some{Nil{}}), done_lost(Run(out, Cp.Unpack.empty()), l))
    case Some{Cp.Unpack{_, _, Nil{}, Cp.Mode.idle{}}} Inr{e}:
      Empty.absurd({Cp.Unpack.book(Cp.Unpack.text(z)) == None{} : Maybe<List<&2, Bk.Def>>}, e)
    case Some{Cp.Unpack{_, _, Con{_, _}, _}} _:
      {==}
    case Some{Cp.Unpack{_, _, Nil{}, Cp.Mode.tag{_}}} _:
      {==}
    case Some{Cp.Unpack{_, _, Nil{}, Cp.Mode.ref{_}}} _:
      {==}

# Means
# -----

# the rest of Live, with the same mode
def Kept(t: J.Table, n: U32, st: Items(), outer: List<&2, Items()>, out: Bytes(), parts: Opens(), opens: Opens()) -> Data:
  Sigma<&2, &2, {n == U.U(Len(parts)) : U32}, _ => Sigma<&2, &2, Nat, d => Sigma<&2, &2, {23n == d : Nat}, _ => Sigma<&2, &2, {Nat.is_le(Len(parts), P.Pow(d)) == True{} : Bool}, _ =>
    Sigma<&2, &2, Parts(t, parts), _ => Frames(st, outer, opens, out)>>>>>

def Live(t: J.Table, n: U32, st: Items(), outer: List<&2, Items()>, m: Cp.Mode, out: Bytes(), parts: Opens(), opens: Opens(), m2: Cp.Mode) -> Data:
  Sigma<&2, &2, {m == m2 : Cp.Mode}, _ => Kept(t, n, st, outer, out, parts, opens)>

# what the reader holds, for the compact bytes so far
def Means(r: J.Reader, z: Maybe<&2, Cp.Unpack>) -> Type:
  match r z:
    case J.Reader.lost{} z:
      Doomed(z)
    case J.Reader{t, n, st, outer, m} Some{Cp.Unpack{out, parts, opens, m2}}:
      Live(t, n, st, outer, m, out, parts, opens, m2)
    case J.Reader{_, _, _, _, _} None{}:
      Empty

def live(+t: J.Table, +n: U32, +st: Items(), +outer: List<&2, Items()>, +m: Cp.Mode, +out: Bytes(), +parts: Opens(), +opens: Opens(), k: Kept(t, n, st, outer, out, parts, opens)) ->
  Means(J.Reader{t, n, st, outer, m}, Some{Cp.Unpack{out, parts, opens, m}}):
  Tuple{{==}, k}

# A byte
# ------

# a token that Bk.Book.read can not take dooms the book: it is in the innermost open part, or in the book
def frames_stuck(outer: List<&2, Items()>, opens: Opens(), +st: Items(), +out: Bytes(), +t: Bytes(), fr: Frames(st, outer, opens, out), f: {Run(t, On(st)) == Cp.Run{None{}, None{}} : Cp.Run}) ->
  Either<&2, &2, Lost(Run(List.append(&2, Word(8n), out, t), Cp.Unpack.empty())), AnyLost(Cp.Unpack.add(opens, t))>:
  match outer opens fr:
    case Nil{} Nil{} fr:
      Inl{(%Equal.sym(Cp.Run, Run(List.append(&2, Word(8n), out, t), Cp.Unpack.empty()), Run(t, Run(out, Cp.Unpack.empty())), run_app(out, t, Cp.Unpack.empty())) : Lost(_);
        %Equal.sym(Cp.Run, Run(out, Cp.Unpack.empty()), On(st), fr) : Lost(Run(t, _));
        %Equal.sym(Cp.Run, Run(t, On(st)), Cp.Run{None{}, None{}}, f) : Lost(_);
        Unit{})}
    case Con{_, _} Con{+o, _} Tuple{e, _}:
      Inr{Inl{(%Equal.sym(Cp.Run, Run(List.append(&2, Word(8n), o, t), Cp.Unpack.empty()), Run(t, Run(o, Cp.Unpack.empty())), run_app(o, t, Cp.Unpack.empty())) : Lost(_);
        %Equal.sym(Cp.Run, Run(o, Cp.Unpack.empty()), On(st), e) : Lost(Run(t, _));
        %Equal.sym(Cp.Run, Run(t, On(st)), Cp.Run{None{}, None{}}, f) : Lost(_);
        Unit{})}}
    case Nil{} Con{_, _} fr:
      Empty.absurd(Either<&2, &2, Lost(Run(List.append(&2, Word(8n), out, t), Cp.Unpack.empty())), AnyLost(Cp.Unpack.add(opens, t))>, fr)
    case Con{_, _} Nil{} fr:
      Empty.absurd(Either<&2, &2, Lost(Run(List.append(&2, Word(8n), out, t), Cp.Unpack.empty())), AnyLost(Cp.Unpack.add(opens, t))>, fr)

def token_means(res: Maybe<List<&2, Bk.Item>>, +tag: Word(8n), +x: Word(8n), +t: J.Table, +n: U32, +st: Items(), +outer: List<&2, Items()>, +out: Bytes(), +parts: Opens(), +opens: Opens(),
  er: {Bk.Book.read.step(Some{st}, tag, x) == res : Maybe<List<&2, Bk.Item>>}, k: Kept(t, n, st, outer, out, parts, opens)) ->
  Means(J.Reader.token(res, t, n, outer), Some{Cp.Unpack{List.append(&2, Word(8n), out, [tag, x]), parts, Cp.Unpack.add(opens, [tag, x]), Cp.Mode.idle{}}}):
  match res k:
    case Some{+st2} Tuple{en, Tuple{d, Tuple{ed, Tuple{le, Tuple{ph, fr}}}}}:
      Tuple{{==}, Tuple{en, Tuple{d, Tuple{ed, Tuple{le, Tuple{ph, frames_put(outer, opens, st, st2, out, [tag, x], fr, Inl{Tuple{tag, Tuple{x, Tuple{{==}, er}}}})}}}}}}
    case None{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, fr}}}}}:
      frames_stuck(outer, opens, st, out, [tag, x], fr, Equal.cong(Maybe<List<&2, Bk.Item>>, Cp.Run, r => Cp.Run{r, None{}}, Bk.Book.read.step(Some{st}, tag, x), None{}, er))

def ref_some(+j: Nat, +i: U32, +t: J.Table, +n: U32, +st: Items(), +outer: List<&2, Items()>, +out: Bytes(), +parts: Opens(), +opens: Opens(),
  ei: {U.U(j) == i : U32}, en: {n == U.U(Len(parts)) : U32}, +d: Nat, ed: {23n == d : Nat}, le: {Nat.is_le(Len(parts), P.Pow(d)) == True{} : Bool}, ph: Parts(t, parts), fr: Frames(st, outer, opens, out), g: Got(parts, j, t)) ->
  Means(J.Reader{t, n, Con{J.Table.get(J.LEVELS(), i, t), st}, outer, Cp.Mode.idle{}}, Cp.Unpack.copy(Cp.Unpack.part(j, parts), out, parts, opens)):
  match g:
    case Tuple{+p, Tuple{ep, er}}:
      +er2 = {(%ei : {Run(p, Cp.Unpack.empty()) == On([J.Table.get(12n, _, t)]) : Cp.Run}; er) : {Run(p, Cp.Unpack.empty()) == On([J.Table.get(12n, i, t)]) : Cp.Run}}
      %Equal.sym(Maybe<&2, Bytes()>, Cp.Unpack.part(j, parts), Some{p}, ep) : Means(J.Reader{t, n, Con{J.Table.get(J.LEVELS(), i, t), st}, outer, Cp.Mode.idle{}}, Cp.Unpack.copy(_, out, parts, opens))
      Tuple{{==}, Tuple{en, Tuple{d, Tuple{ed, Tuple{le, Tuple{ph, frames_put(outer, opens, st, Con{J.Table.get(12n, i, t), st}, out, p, fr, Inr{Tuple{J.Table.get(12n, i, t), Tuple{er2, {==}}}})}}}}}}

def ref_got(b: Bool, +j: Nat, +i: U32, +t: J.Table, +n: U32, +st: Items(), +outer: List<&2, Items()>, +out: Bytes(), +parts: Opens(), +opens: Opens(),
  eb: {Nat.is_lt(j, Len(parts)) == b : Bool}, ei: {U.U(j) == i : U32}, k: Kept(t, n, st, outer, out, parts, opens)) ->
  Means(J.Reader.got(b, i, t, n, st, outer), Cp.Unpack.copy(Cp.Unpack.part(j, parts), out, parts, opens)):
  match b k:
    case True{} Tuple{en, Tuple{+d, Tuple{ed, Tuple{le, Tuple{+ph, fr}}}}}:
      ref_some(j, i, t, n, st, outer, out, parts, opens, ei, en, d, ed, le, ph, fr, part_got(parts, j, t, ph, eb, Here(parts, j), {==}))
    case False{} _:
      %Equal.sym(Maybe<&2, Bytes()>, Cp.Unpack.part(j, parts), None{}, part_none(parts, j, eb, Here(parts, j), {==})) : Means(J.Reader.lost{}, Cp.Unpack.copy(_, out, parts, opens))
      Unit{}

def ref_means(+i: U32, +t: J.Table, +n: U32, +st: Items(), +outer: List<&2, Items()>, +out: Bytes(), +parts: Opens(), +opens: Opens(), k: Kept(t, n, st, outer, out, parts, opens)) ->
  Means(J.Reader.ref(i, t, n, st, outer), Cp.Unpack.copy(Cp.Unpack.part(U32.to_nat(i), parts), out, parts, opens)):
  match k:
    case Tuple{+en, Tuple{+d, Tuple{+ed, Tuple{+le, rest}}}}:
      +lt = {(%Equal.sym(U32, n, U.U(Len(parts)), en) : {U32.is_lt(i, _) == Nat.is_lt(U32.to_nat(i), Len(parts)) : Bool};
        %Tn.u_nat(i) : {U32.is_lt(_, U.U(Len(parts))) == Nat.is_lt(U32.to_nat(i), Len(parts)) : Bool};
        Ho.lt.nat(U32.to_nat(i), Len(parts), A.fits.u32(i), fits(d, ed, Len(parts), le))) : {U32.is_lt(i, n) == Nat.is_lt(U32.to_nat(i), Len(parts)) : Bool}}
      %Equal.sym(Bool, U32.is_lt(i, n), Nat.is_lt(U32.to_nat(i), Len(parts)), lt) : Means(J.Reader.got(_, i, t, n, st, outer), Cp.Unpack.copy(Cp.Unpack.part(U32.to_nat(i), parts), out, parts, opens))
      ref_got(Nat.is_lt(U32.to_nat(i), Len(parts)), U32.to_nat(i), i, t, n, st, outer, out, parts, opens, {==}, Tn.u_nat(i), Tuple{en, Tuple{d, Tuple{ed, Tuple{le, rest}}}})

def room_means(c: Bool, +x: Bk.Item, +o: Bytes(), +f: Items(), +more: List<&2, Items()>, +rest: Opens(), +t: J.Table, +n: U32, +out: Bytes(), +parts: Opens(),
  ec: {U32.is_lt(U.U(Len(parts)), Cp.Unpack.ROOM()) == c : Bool}, +en: {n == U.U(Len(parts)) : U32}, +d: Nat, +ed: {23n == d : Nat}, le: {Nat.is_le(Len(parts), P.Pow(d)) == True{} : Bool}, ph: Parts(t, parts), eo: {Run(o, Cp.Unpack.empty()) == On([x]) : Cp.Run}, fr: Frames(Con{x, f}, more, rest, out)) ->
  Means(J.Reader.room(c, x, f, more, t, n), Cp.Unpack.ended(c, Cp.Unpack{out, Con{o, parts}, rest, Cp.Mode.idle{}})):
  match c:
    case True{}:
      +lp = Len(parts)
      +ec2 = {(%room_u(d, ed) : {U32.is_lt(U.U(lp), _) == True{} : Bool}; ec) : {U32.is_lt(U.U(lp), U.U(P.Pow(d))) == True{} : Bool}}
      +fn = {Equal.trans(Bool, Nat.is_lt(lp, P.Pow(d)), U32.is_lt(U.U(lp), U.U(P.Pow(d))), True{},
        Equal.sym(Bool, U32.is_lt(U.U(lp), U.U(P.Pow(d))), Nat.is_lt(lp, P.Pow(d)), Ho.lt.nat(lp, P.Pow(d), fits(d, ed, lp, le), pow_fits(d, ed))), ec2) : Fits(d, lp)}
      Tuple{{==}, Tuple{Equal.cong(U32, U32, u => U32.inc(u), n, U.U(lp), en), Tuple{d, Tuple{ed, Tuple{K.lt.le(lp, P.Pow(d), fn), Tuple{
        (%Equal.sym(U32, n, U.U(lp), en) : Parts(J.Table.put(12n, _, x, t), Con{o, parts}); parts_add(d, ed, parts, o, x, t, ph, fn, eo)), fr}}}}}}
    case False{}:
      Unit{}

def end_means(outer: List<&2, Items()>, opens: Opens(), st: Items(), +t: J.Table, +n: U32, +out: Bytes(), +parts: Opens(),
  +en: {n == U.U(Len(parts)) : U32}, +d: Nat, +ed: {23n == d : Nat}, le: {Nat.is_le(Len(parts), P.Pow(d)) == True{} : Bool}, ph: Parts(t, parts), fr: Frames(st, outer, opens, out)) -> Means(J.Reader.end(outer, st, t, n), Cp.Unpack.end(opens, out, parts)):
  match outer opens st fr:
    case Nil{} Nil{} _ _:
      Unit{}
    case Con{+f, more} Con{+o, rest} Con{+x, Nil{}} Tuple{+eo, fr2}:
      %Equal.sym(Cp.Run, Run(o, Cp.Unpack.empty()), On([x]), eo) : Means(J.Reader.end(Con{f, more}, [x], t, n), Cp.Unpack.ended(Bool.and(Cp.Unpack.one(_), U32.is_lt(U32.from_nat(Len(parts)), Cp.Unpack.ROOM())), Cp.Unpack{out, Con{o, parts}, rest, Cp.Mode.idle{}}))
      %Equal.sym(U32, n, U.U(Len(parts)), en) : Means(J.Reader.room(U32.is_lt(_, Cp.Unpack.ROOM()), x, f, more, t, n), Cp.Unpack.ended(U32.is_lt(U32.from_nat(Len(parts)), Cp.Unpack.ROOM()), Cp.Unpack{out, Con{o, parts}, rest, Cp.Mode.idle{}}))
      room_means(U32.is_lt(U.U(Len(parts)), Cp.Unpack.ROOM()), x, o, f, more, rest, t, n, out, parts, {==}, en, d, ed, le, ph, eo, fr2)
    case Con{_, _} Con{+o, rest} Nil{} Tuple{eo, _}:
      %Equal.sym(Cp.Run, Run(o, Cp.Unpack.empty()), On(Nil{}), eo) : Means(J.Reader.lost{}, Cp.Unpack.ended(Bool.and(Cp.Unpack.one(_), U32.is_lt(U32.from_nat(Len(parts)), Cp.Unpack.ROOM())), Cp.Unpack{out, Con{o, parts}, rest, Cp.Mode.idle{}}))
      Unit{}
    case Con{_, _} Con{+o, rest} Con{+x, Con{+y, +ys}} Tuple{eo, _}:
      %Equal.sym(Cp.Run, Run(o, Cp.Unpack.empty()), On(Con{x, Con{y, ys}}), eo) : Means(J.Reader.lost{}, Cp.Unpack.ended(Bool.and(Cp.Unpack.one(_), U32.is_lt(U32.from_nat(Len(parts)), Cp.Unpack.ROOM())), Cp.Unpack{out, Con{o, parts}, rest, Cp.Mode.idle{}}))
      Unit{}
    case Nil{} Con{_, _} _ fr:
      Empty.absurd(Means(J.Reader.end(Nil{}, st, t, n), Cp.Unpack.end(opens, out, parts)), fr)
    case Con{_, _} Nil{} _ fr:
      Empty.absurd(Means(J.Reader.end(outer, st, t, n), Cp.Unpack.end(Nil{}, out, parts)), fr)

def idle_means(b: Bool, e: Bool, r: Bool, l: Bool, +x: Word(8n), +t: J.Table, +n: U32, +st: Items(), +outer: List<&2, Items()>, +out: Bytes(), +parts: Opens(), +opens: Opens(), k: Kept(t, n, st, outer, out, parts, opens)) ->
  Means(J.Reader.idle(b, e, r, l, x, t, n, st, outer), Cp.Unpack.idle(b, e, r, l, x, out, parts, opens)):
  match b e r l k:
    case True{} _ _ _ Tuple{en, Tuple{d, Tuple{ed, Tuple{le, Tuple{ph, fr}}}}}:
      Tuple{{==}, Tuple{en, Tuple{d, Tuple{ed, Tuple{le, Tuple{ph, Tuple{{==}, fr}}}}}}}
    case False{} True{} _ _ Tuple{en, Tuple{d, Tuple{ed, Tuple{le, Tuple{ph, fr}}}}}:
      end_means(outer, opens, st, t, n, out, parts, en, d, ed, le, ph, fr)
    case False{} False{} True{} _ k:
      live(t, n, st, outer, Cp.Mode.ref{Nil{}}, out, parts, opens, k)
    case False{} False{} False{} True{} k:
      live(t, n, st, outer, Cp.Mode.tag{x}, out, parts, opens, k)
    case False{} False{} False{} False{} k:
      token_means(Bk.Book.read.step(Some{st}, x, Word.zero(8n)), x, Word.zero(8n), t, n, st, outer, out, parts, opens, {==}, k)

def mode_means(m: Cp.Mode, +x: Word(8n), +t: J.Table, +n: U32, +st: Items(), +outer: List<&2, Items()>, +out: Bytes(), +parts: Opens(), +opens: Opens(), k: Kept(t, n, st, outer, out, parts, opens)) ->
  Means(J.Reader.next(J.Reader{t, n, st, outer, m}, x), Cp.Unpack.next(Cp.Unpack{out, parts, opens, m}, x)):
  match m:
    case Cp.Mode.idle{}:
      idle_means(U32.is_eq(Sd.Byte.to_u32(x), 253), U32.is_eq(Sd.Byte.to_u32(x), 254), U32.is_eq(Sd.Byte.to_u32(x), 255), U32.is_eq(Sd.Byte.to_u32(x), 6), x, t, n, st, outer, out, parts, opens, k)
    case Cp.Mode.tag{+tag}:
      token_means(Bk.Book.read.step(Some{st}, tag, x), tag, x, t, n, st, outer, out, parts, opens, {==}, k)
    case Cp.Mode.ref{Con{a, Con{b, Nil{}}}}:
      ref_means(Cp.Unpack.index(C.Num.next([Word.zero(8n), a, b, x])), t, n, st, outer, out, parts, opens, k)
    case Cp.Mode.ref{Nil{}}:
      live(t, n, st, outer, Cp.Mode.ref{[x]}, out, parts, opens, k)
    case Cp.Mode.ref{Con{a, Nil{}}}:
      live(t, n, st, outer, Cp.Mode.ref{[a, x]}, out, parts, opens, k)
    case Cp.Mode.ref{Con{a, Con{b, Con{c, more}}}}:
      live(t, n, st, outer, Cp.Mode.ref{Con{a, Con{b, Con{c, List.append(&2, Word(8n), more, [x])}}}}, out, parts, opens, k)

def next_means(r: J.Reader, u: Cp.Unpack, +x: Word(8n), h: Means(r, Some{u})) -> Means(J.Reader.next(r, x), Cp.Unpack.next(u, x)):
  match r u h:
    case J.Reader.lost{} u h:
      doomed_next(u, x, h)
    case J.Reader{+t, +n, +st, +outer, m} Cp.Unpack{+out, +parts, +opens, m2} Tuple{em, k}:
      %em : Means(J.Reader.next(J.Reader{t, n, st, outer, m}, x), Cp.Unpack.next(Cp.Unpack{out, parts, opens, _}, x))
      mode_means(m, x, t, n, st, outer, out, parts, opens, k)

# All bytes
# ---------

def go_lost(xs: Bytes()) -> {J.Reader.go(xs, J.Reader.lost{}) == J.Reader.lost{} : J.Reader}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      go_lost(rest)

def none_next(r: J.Reader, -x: Word(8n), xs: Bytes(), h: Means(r, None{})) -> Means(J.Reader.go(xs, J.Reader.next(r, x)), None{}):
  match r h:
    case J.Reader.lost{} _:
      %Equal.sym(J.Reader, J.Reader.go(xs, J.Reader.lost{}), J.Reader.lost{}, go_lost(xs)) : Means(_, None{})
      Unit{}
    case J.Reader{_, _, _, _, _} h:
      Empty.absurd(Means(J.Reader.go(xs, J.Reader.next(r, x)), None{}), h)

def go_means(xs: Bytes(), +r: J.Reader, z: Maybe<&2, Cp.Unpack>, h: Means(r, z)) -> Means(J.Reader.go(xs, r), Cp.Unpack.go(xs, z)):
  match xs z h:
    case Nil{} _ h:
      h
    case Con{+x, rest} Some{+u} h:
      go_means(rest, J.Reader.next(r, x), Cp.Unpack.next(u, x), next_means(r, u, x, h))
    case Con{+x, rest} None{} h:
      none_next(r, x, rest, h)

def done_kept(m: Cp.Mode, outer: List<&2, Items()>, opens: Opens(), -t: J.Table, -n: U32, +st: Items(), +out: Bytes(), -parts: Opens(), fr: Frames(st, outer, opens, out)) ->
  {J.Reader.done(J.Reader{t, n, st, outer, m}) == Cp.Unpack.book(Cp.Unpack.text(Some{Cp.Unpack{out, parts, opens, m}})) : Maybe<List<&2, Bk.Def>>}:
  match m outer opens fr:
    case Cp.Mode.idle{} Nil{} Nil{} fr:
      Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(out, Some{Nil{}}), Bk.Book.read.done(Some{st}),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(out, Some{Nil{}}), Done(Run(out, Cp.Unpack.empty())), Bk.Book.read.done(Some{st}),
          read_run(out, Some{Nil{}}), Equal.cong(Cp.Run, Maybe<List<&2, Bk.Def>>, r => Done(r), Run(out, Cp.Unpack.empty()), On(st), fr)))
    case Cp.Mode.idle{} Con{_, _} Con{_, _} _:
      {==}
    case Cp.Mode.idle{} Nil{} Con{+o, +os} fr:
      Empty.absurd({J.Reader.done(J.Reader{t, n, st, Nil{}, Cp.Mode.idle{}}) == Cp.Unpack.book(Cp.Unpack.text(Some{Cp.Unpack{out, parts, Con{o, os}, Cp.Mode.idle{}}})) : Maybe<List<&2, Bk.Def>>}, fr)
    case Cp.Mode.idle{} Con{+f, +fs} Nil{} fr:
      Empty.absurd({J.Reader.done(J.Reader{t, n, st, Con{f, fs}, Cp.Mode.idle{}}) == Cp.Unpack.book(Cp.Unpack.text(Some{Cp.Unpack{out, parts, Nil{}, Cp.Mode.idle{}}})) : Maybe<List<&2, Bk.Def>>}, fr)
    case Cp.Mode.tag{+g} Nil{} Nil{} _:
      {==}
    case Cp.Mode.tag{+g} Con{_, _} Con{_, _} _:
      {==}
    case Cp.Mode.tag{+g} Nil{} Con{+o, +os} fr:
      Empty.absurd({J.Reader.done(J.Reader{t, n, st, Nil{}, Cp.Mode.tag{g}}) == Cp.Unpack.book(Cp.Unpack.text(Some{Cp.Unpack{out, parts, Con{o, os}, Cp.Mode.tag{g}}})) : Maybe<List<&2, Bk.Def>>}, fr)
    case Cp.Mode.tag{+g} Con{+f, +fs} Nil{} fr:
      Empty.absurd({J.Reader.done(J.Reader{t, n, st, Con{f, fs}, Cp.Mode.tag{g}}) == Cp.Unpack.book(Cp.Unpack.text(Some{Cp.Unpack{out, parts, Nil{}, Cp.Mode.tag{g}}})) : Maybe<List<&2, Bk.Def>>}, fr)
    case Cp.Mode.ref{+bs} Nil{} Nil{} _:
      {==}
    case Cp.Mode.ref{+bs} Con{_, _} Con{_, _} _:
      {==}
    case Cp.Mode.ref{+bs} Nil{} Con{+o, +os} fr:
      Empty.absurd({J.Reader.done(J.Reader{t, n, st, Nil{}, Cp.Mode.ref{bs}}) == Cp.Unpack.book(Cp.Unpack.text(Some{Cp.Unpack{out, parts, Con{o, os}, Cp.Mode.ref{bs}}})) : Maybe<List<&2, Bk.Def>>}, fr)
    case Cp.Mode.ref{+bs} Con{+f, +fs} Nil{} fr:
      Empty.absurd({J.Reader.done(J.Reader{t, n, st, Con{f, fs}, Cp.Mode.ref{bs}}) == Cp.Unpack.book(Cp.Unpack.text(Some{Cp.Unpack{out, parts, Nil{}, Cp.Mode.ref{bs}}})) : Maybe<List<&2, Bk.Def>>}, fr)

# the book of the reader is that of the bytes
def done_means(r: J.Reader, z: Maybe<&2, Cp.Unpack>, h: Means(r, z)) -> {J.Reader.done(r) == Cp.Unpack.book(Cp.Unpack.text(z)) : Maybe<List<&2, Bk.Def>>}:
  match r z h:
    case J.Reader.lost{} z h:
      Equal.sym(Maybe<List<&2, Bk.Def>>, Cp.Unpack.book(Cp.Unpack.text(z)), None{}, doomed_end(z, h))
    case J.Reader{t, n, +st, outer, m} Some{Cp.Unpack{+out, parts, opens, m2}} Tuple{em, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, fr}}}}}}:
      %em : {J.Reader.done(J.Reader{t, n, st, outer, m}) == Cp.Unpack.book(Cp.Unpack.text(Some{Cp.Unpack{out, parts, opens, _}})) : Maybe<List<&2, Bk.Def>>}
      done_kept(m, outer, opens, t, n, st, out, parts, fr)
    case J.Reader{_, _, _, _, _} None{} h:
      Empty.absurd({J.Reader.done(r) == Cp.Unpack.book(Cp.Unpack.text(None{})) : Maybe<List<&2, Bk.Def>>}, h)

def start_means() -> Means(J.Reader.start(), Some{Cp.Unpack.start()}):
  Tuple{{==}, Tuple{{==}, Tuple{23n, Tuple{{==}, Tuple{K.le.of_zero(P.Pow(23n)), Tuple{Unit{}, {==}}}}}}}

def go_app(xs: Bytes(), +ys: Bytes(), r: J.Reader) -> {J.Reader.go(List.append(&2, Word(8n), xs, ys), r) == J.Reader.go(ys, J.Reader.go(xs, r)) : J.Reader}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      go_app(rest, ys, J.Reader.next(r, x))

def fed(ps: List<&2, Pr.Bytes()>) -> {L.Fed(~J.Reader, ~J.Reader.start(), ~J.Reader.take, ps) == J.Reader.go(L.Joined(ps), J.Reader.start()) : J.Reader}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +before}:
      Equal.trans(J.Reader, J.Reader.go(p, L.Fed(~J.Reader, ~J.Reader.start(), ~J.Reader.take, before)), J.Reader.go(p, J.Reader.go(L.Joined(before), J.Reader.start())), J.Reader.go(List.append(&2, Word(8n), L.Joined(before), p), J.Reader.start()),
        Equal.cong(J.Reader, J.Reader, r => J.Reader.go(p, r), L.Fed(~J.Reader, ~J.Reader.start(), ~J.Reader.take, before), J.Reader.go(L.Joined(before), J.Reader.start()), fed(before)),
        Equal.sym(J.Reader, J.Reader.go(List.append(&2, Word(8n), L.Joined(before), p), J.Reader.start()), J.Reader.go(p, J.Reader.go(L.Joined(before), J.Reader.start())), go_app(L.Joined(before), p, J.Reader.start())))

# LAW: after any pieces, the reader has the book of all their compact bytes
def law_reader() -> L.Law.Reader(~J.Reader, ~J.Reader.start(), ~J.Reader.take, ~J.Reader.done):
  +ps =>
    %Equal.sym(J.Reader, L.Fed(~J.Reader, ~J.Reader.start(), ~J.Reader.take, ps), J.Reader.go(L.Joined(ps), J.Reader.start()), fed(ps)) : {J.Reader.done(_) == Cp.Unpack.read(L.Joined(ps)) : Maybe<List<&2, Bk.Def>>}
    done_means(J.Reader.go(L.Joined(ps), J.Reader.start()), Cp.Unpack.go(L.Joined(ps), Some{Cp.Unpack.start()}), go_means(L.Joined(ps), J.Reader.start(), Some{Cp.Unpack.start()}, start_means()))
