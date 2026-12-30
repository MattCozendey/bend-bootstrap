import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as U
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as T
import ../../Model/shared/decode.bend as De
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma
import ./ks.bend as Ks

# Decoding the words of a shader to raw instructions and header
# =============================================================

# U32 arithmetic helpers
# ----------------------

def u32.add.zero(+x: U32) -> {U32.add(x, 0) == x : U32}:
  %U321.back(x) : {U32.add(_, 0) == _ : U32}
  Equal.trans(U32, U32.add(U.U(U32.to_nat(x)), U.U(0n)), U.U(Nat.add(U32.to_nat(x), 0n)), U.U(U32.to_nat(x)),
    U.add(U32.to_nat(x), 0n), Equal.cong(Nat, U32, n => U.U(n), Nat.add(U32.to_nat(x), 0n), U32.to_nat(x), K.add.zero(U32.to_nat(x))))

def u32.add.inc(+x: U32, +y: U32) -> {U32.add(x, U32.inc(y)) == U32.inc(U32.add(x, y)) : U32}:
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  %U321.back(x) : {U32.add(_, U32.inc(y)) == U32.inc(U32.add(_, y)) : U32}
  %U321.back(y) : {U32.add(U.U(a), U32.inc(_)) == U32.inc(U32.add(U.U(a), _)) : U32}
  Equal.trans(U32, U32.add(U.U(a), U.U(1n+b)), U.U(Nat.add(a, 1n+b)), U32.inc(U32.add(U.U(a), U.U(b))),
    U.add(a, 1n+b),
    Equal.trans(U32, U.U(Nat.add(a, 1n+b)), U.U(1n+Nat.add(a, b)), U32.inc(U32.add(U.U(a), U.U(b))),
      Equal.cong(Nat, U32, n => U.U(n), Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)),
      Equal.cong(U32, U32, z => U32.inc(z), U.U(Nat.add(a, b)), U32.add(U.U(a), U.U(b)), Equal.sym(U32, U32.add(U.U(a), U.U(b)), U.U(Nat.add(a, b)), U.add(a, b)))))

def u32.add.inc.l(+x: U32, +y: U32) -> {U32.add(U32.inc(x), y) == U32.inc(U32.add(x, y)) : U32}:
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  %U321.back(x) : {U32.add(U32.inc(_), y) == U32.inc(U32.add(_, y)) : U32}
  %U321.back(y) : {U32.add(U32.inc(U.U(a)), _) == U32.inc(U32.add(U.U(a), _)) : U32}
  Equal.trans(U32, U32.add(U.U(1n+a), U.U(b)), U.U(1n+Nat.add(a, b)), U32.inc(U32.add(U.U(a), U.U(b))),
    U.add(1n+a, b),
    Equal.cong(U32, U32, z => U32.inc(z), U.U(Nat.add(a, b)), U32.add(U.U(a), U.U(b)), Equal.sym(U32, U32.add(U.U(a), U.U(b)), U.U(Nat.add(a, b)), U.add(a, b))))

def u32.add.shift(+x: U32, +y: U32) -> {U32.add(U32.inc(x), y) == U32.add(x, U32.inc(y)) : U32}:
  Equal.trans(U32, U32.add(U32.inc(x), y), U32.inc(U32.add(x, y)), U32.add(x, U32.inc(y)),
    u32.add.inc.l(x, y), Equal.sym(U32, U32.add(x, U32.inc(y)), U32.inc(U32.add(x, y)), u32.add.inc(x, y)))

def cases.count.add(cs: Sh.Code, +n: U32) -> {U32.add(n, Sh.Cases.count(cs)) == Tt.Cases.count(cs, n) : U32}:
  match cs:
    case Sh.Code.case{_, +rest}:
      Equal.trans(U32, U32.add(n, U32.inc(Sh.Cases.count(rest))), U32.add(U32.inc(n), Sh.Cases.count(rest)), Tt.Cases.count(rest, U32.inc(n)),
        Equal.sym(U32, U32.add(U32.inc(n), Sh.Cases.count(rest)), U32.add(n, U32.inc(Sh.Cases.count(rest))), u32.add.shift(n, Sh.Cases.count(rest))),
        cases.count.add(rest, U32.inc(n)))
    case Sh.Code.end{}:
      u32.add.zero(n)
    case Sh.Code.set{_, _, _}:
      u32.add.zero(n)
    case Sh.Code.put{_, _, _, _}:
      u32.add.zero(n)
    case Sh.Code.if{_, _, _, _}:
      u32.add.zero(n)
    case Sh.Code.switch{_, _, _}:
      u32.add.zero(n)

# Raw instruction parsing
# -----------------------

def Hdr(+op: U32, +n: Nat) -> U32:
  U32.or(U32.shln(U32.inc(U32.from_nat(n)), 16n), op)

def GoodHdrB(+op: U32, +n: Nat) -> Bool:
  +hdr = Hdr(op, n)
  Bool.and(Bool.not(U32.is_eq(De.U32.shr16(hdr), 0)),
    Bool.and(Nat.is_eq(U32.to_nat(U32.sub(De.U32.shr16(hdr), 1)), n),
      U32.is_eq(U32.and(hdr, 65535), op)))

def Raws.after(ws: List<&2, U32>) -> Maybe<&2, List<&2, De.Raw>>:
  match ws:
    case Nil{}:
      Some{Nil{}}
    case Con{+w, rest}:
      Bool.pick(Maybe<&2, List<&2, De.Raw>>, U32.is_eq(De.U32.shr16(w), 0), None{},
        De.Raws.go(rest, U32.to_nat(U32.sub(De.U32.shr16(w), 1)), U32.and(w, 65535), Nil{}))

def raw.con.none(o: Maybe<&2, Sx.Opc>, xs: List<&2, U32>) -> {De.Raw.con(o, xs, None{}) == None{} : Maybe<&2, List<&2, De.Raw>>}:
  match o:
    case None{}:
      {==}
    case Some{_}:
      {==}

def raws.go.pick(b: Bool, +o: Maybe<&2, Sx.Opc>, +xs: List<&2, U32>, +m: Maybe<&2, List<&2, De.Raw>>) ->
  {Bool.pick(Maybe<&2, List<&2, De.Raw>>, b, None{}, De.Raw.con(o, xs, m)) == De.Raw.con(o, xs, Bool.pick(Maybe<&2, List<&2, De.Raw>>, b, None{}, m)) : Maybe<&2, List<&2, De.Raw>>}:
  match b:
    case True{}:
      Equal.sym(Maybe<&2, List<&2, De.Raw>>, De.Raw.con(o, xs, None{}), None{}, raw.con.none(o, xs))
    case False{}:
      {==}

def raws.go.zero(ws: List<&2, U32>, +n: U32, +xs: List<&2, U32>) ->
  {De.Raws.go(ws, 0n, n, xs) == De.Raw.con(Sx.Opc.of(n), xs, Raws.after(ws)) : Maybe<&2, List<&2, De.Raw>>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      raws.go.pick(U32.is_eq(De.U32.shr16(w), 0), Sx.Opc.of(n), xs, De.Raws.go(rest, U32.to_nat(U32.sub(De.U32.shr16(w), 1)), U32.and(w, 65535), Nil{}))

def raws.go.args(xs: List<&2, U32>, +tail: List<&2, U32>, +op: U32, +acc: List<&2, U32>) ->
  {De.Raws.go(K.app(U32, xs, tail), K.len(U32, xs), op, acc) == De.Raws.go(tail, 0n, op, K.rev(U32, xs, acc)) : Maybe<&2, List<&2, De.Raw>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      raws.go.args(rest, tail, op, Con{x, acc})

def not.eq.false(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b h:
    case False{} _:
      {==}
    case True{} e:
      K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, e))

def raws.after.ins(+op: U32, +opc: Sx.Opc, +xs: List<&2, U32>, +tail: List<&2, U32>, +rs: List<&2, De.Raw>,
  +hb: {GoodHdrB(op, K.len(U32, xs)) == True{} : Bool}, e4: {Sx.Opc.of(op) == Some{opc} : Maybe<&2, Sx.Opc>},
  h: {Raws.after(tail) == Some{rs} : Maybe<&2, List<&2, De.Raw>>}) ->
  {Raws.after(Con{Hdr(op, K.len(U32, xs)), K.app(U32, xs, tail)}) == Some{Con{De.Raw{opc, xs}, rs}} : Maybe<&2, List<&2, De.Raw>>}:
  +hdr = Hdr(op, K.len(U32, xs))
  +b1 = Bool.not(U32.is_eq(De.U32.shr16(hdr), 0))
  +b2 = Nat.is_eq(U32.to_nat(U32.sub(De.U32.shr16(hdr), 1)), K.len(U32, xs))
  +b3 = U32.is_eq(U32.and(hdr, 65535), op)
  +h23 = K.and.r(b1, Bool.and(b2, b3), hb)
  e1 = not.eq.false(U32.is_eq(De.U32.shr16(hdr), 0), K.and.l(b1, Bool.and(b2, b3), hb))
  e2 = K.eq.nat(U32.to_nat(U32.sub(De.U32.shr16(hdr), 1)), K.len(U32, xs), K.and.l(b2, b3, h23))
  e3 = U321.u32.eq(U32.and(hdr, 65535), op, K.and.r(b2, b3, h23))
  %Equal.sym(Bool, U32.is_eq(De.U32.shr16(hdr), 0), False{}, e1) :
    {Bool.pick(Maybe<&2, List<&2, De.Raw>>, _, None{}, De.Raws.go(K.app(U32, xs, tail), U32.to_nat(U32.sub(De.U32.shr16(hdr), 1)), U32.and(hdr, 65535), Nil{})) == Some{Con{De.Raw{opc, xs}, rs}} : Maybe<&2, List<&2, De.Raw>>}
  %Equal.sym(Nat, U32.to_nat(U32.sub(De.U32.shr16(hdr), 1)), K.len(U32, xs), e2) :
    {De.Raws.go(K.app(U32, xs, tail), _, U32.and(hdr, 65535), Nil{}) == Some{Con{De.Raw{opc, xs}, rs}} : Maybe<&2, List<&2, De.Raw>>}
  %Equal.sym(U32, U32.and(hdr, 65535), op, e3) :
    {De.Raws.go(K.app(U32, xs, tail), K.len(U32, xs), _, Nil{}) == Some{Con{De.Raw{opc, xs}, rs}} : Maybe<&2, List<&2, De.Raw>>}
  Equal.trans(Maybe<&2, List<&2, De.Raw>>, De.Raws.go(K.app(U32, xs, tail), K.len(U32, xs), op, Nil{}), De.Raws.go(tail, 0n, op, K.rev(U32, xs, Nil{})), Some{Con{De.Raw{opc, xs}, rs}},
    raws.go.args(xs, tail, op, Nil{}),
    Equal.trans(Maybe<&2, List<&2, De.Raw>>, De.Raws.go(tail, 0n, op, K.rev(U32, xs, Nil{})), De.Raw.con(Sx.Opc.of(op), K.rev(U32, xs, Nil{}), Raws.after(tail)), Some{Con{De.Raw{opc, xs}, rs}},
      raws.go.zero(tail, op, K.rev(U32, xs, Nil{})),
      (%Equal.sym(Maybe<&2, Sx.Opc>, Sx.Opc.of(op), Some{opc}, e4) : {De.Raw.con(_, K.rev(U32, xs, Nil{}), Raws.after(tail)) == Some{Con{De.Raw{opc, xs}, rs}} : Maybe<&2, List<&2, De.Raw>>};
       %Equal.sym(Maybe<&2, List<&2, De.Raw>>, Raws.after(tail), Some{rs}, h) : {De.Raw.con(Some{opc}, K.rev(U32, xs, Nil{}), _) == Some{Con{De.Raw{opc, xs}, rs}} : Maybe<&2, List<&2, De.Raw>>};
       Equal.cong(List<&2, U32>, Maybe<&2, List<&2, De.Raw>>, ys => Some{Con{De.Raw{opc, ys}, rs}}, K.rev(U32, K.rev(U32, xs, Nil{}), Nil{}), xs,
         Equal.trans(List<&2, U32>, K.rev(U32, K.rev(U32, xs, Nil{}), Nil{}), K.app(U32, xs, Nil{}), xs, K.rev.rev(U32, xs, Nil{}, Nil{}), K.app.nil(U32, xs))))))

def rev.push(xs: List<&2, U32>, +acc: List<&2, U32>, +tail: List<&2, U32>) ->
  {K.rev(U32, Sh.Words.push(xs, acc), tail) == K.rev(U32, acc, K.app(U32, xs, tail)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      rev.push(rest, Con{x, acc}, tail)

def Parses(+ws: List<&2, U32>, -out: List<&2, De.Raw> -> List<&2, De.Raw>) -> Type:
  @+tail: List<&2, U32> -> @+more: List<&2, De.Raw> -> @h: {Raws.after(tail) == Some{more} : Maybe<&2, List<&2, De.Raw>>} ->
    {Raws.after(K.rev(U32, ws, tail)) == Some{out(more)} : Maybe<&2, List<&2, De.Raw>>}

def parses.nil() -> Parses(Nil{}, m => m):
  +tail => +more => h => h

def parses.ins(+ws: List<&2, U32>, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +op: U32, +opc: Sx.Opc, +xs: List<&2, U32>,
  +hb: {GoodHdrB(op, K.len(U32, xs)) == True{} : Bool}, +eo: {Sx.Opc.of(op) == Some{opc} : Maybe<&2, Sx.Opc>}, p: Parses(ws, out)) ->
  Parses(Sh.Words.push(xs, Con{Hdr(op, K.len(U32, xs)), ws}), m => out(Con{De.Raw{opc, xs}, m})):
  +tail => +more => h =>
    %Equal.sym(List<&2, U32>, K.rev(U32, Sh.Words.push(xs, Con{Hdr(op, K.len(U32, xs)), ws}), tail), K.rev(U32, ws, Con{Hdr(op, K.len(U32, xs)), K.app(U32, xs, tail)}),
      rev.push(xs, Con{Hdr(op, K.len(U32, xs)), ws}, tail)) :
      {Raws.after(_) == Some{out(Con{De.Raw{opc, xs}, more})} : Maybe<&2, List<&2, De.Raw>>}
    p(Con{Hdr(op, K.len(U32, xs)), K.app(U32, xs, tail)})(Con{De.Raw{opc, xs}, more})(raws.after.ins(op, opc, xs, tail, more, hb, eo, h))

def Out.n(o: Sh.Out) -> U32:
  match o:
    case Sh.Out{n, _}:
      n

def Out.ws(o: Sh.Out) -> List<&2, U32>:
  match o:
    case Sh.Out{_, ws}:
      ws

def Out.ok(+o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>) -> Type:
  Sigma<&2, &1, {Out.n(o) == n : U32}, _ => Parses(Out.ws(o), out)>

def Val.ok(+v: Sh.Val, +id: U32, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>) -> Type:
  match v:
    case Sh.Val{r, o}:
      Sigma<&2, &1, {r == id : U32}, _ => Out.ok(o, n, out)>

def val.bind(v: Sh.Val, -f: U32 -> Sh.Out -> Sh.Val, +id: U32, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +id2: U32, +n2: U32, -out2: List<&2, De.Raw> -> List<&2, De.Raw>, h: Val.ok(v, id, n, out),
  k: @+o: Sh.Out -> @ho: Out.ok(o, n, out) -> Val.ok(f(id)(o), id2, n2, out2)) ->
  Val.ok(Sh.Val.then(v, f), id2, n2, out2):
  match v h:
    case Sh.Val{+r, +o} Tuple{er, ho}:
      %Equal.sym(U32, r, id, er) : Val.ok(f(_)(o), id2, n2, out2)
      k(o)(ho)

def val.out(v: Sh.Val, -f: U32 -> Sh.Out -> Sh.Out, +id: U32, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +n2: U32, -out2: List<&2, De.Raw> -> List<&2, De.Raw>, h: Val.ok(v, id, n, out),
  k: @+o: Sh.Out -> @ho: Out.ok(o, n, out) -> Out.ok(f(id)(o), n2, out2)) ->
  Out.ok(Sh.Val.out(v, f), n2, out2):
  match v h:
    case Sh.Val{+r, +o} Tuple{er, ho}:
      %Equal.sym(U32, r, id, er) : Out.ok(f(_)(o), n2, out2)
      k(o)(ho)

def out.ins(o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +op: U32, +opc: Sx.Opc, +xs: List<&2, U32>,
  +hb: {GoodHdrB(op, K.len(U32, xs)) == True{} : Bool}, +eo: {Sx.Opc.of(op) == Some{opc} : Maybe<&2, Sx.Opc>}, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Out.ins(o, op, xs), n, m => out(Con{De.Raw{opc, xs}, m})):
  match o h:
    case Sh.Out{_, +ws} Tuple{en, p}:
      (en, parses.ins(ws, out, op, opc, xs, hb, eo, p))

def out.new(o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Val.ok(Sh.Out.new(o), n, U32.inc(n), out):
  match o h:
    case Sh.Out{+n0, _} Tuple{+en, p}:
      (en, (Equal.cong(U32, U32, x => U32.inc(x), n0, n, en), p))

def out.skip(o: Sh.Out, +n: U32, +k: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Out.skip(o, k), U32.add(n, k), out):
  match o h:
    case Sh.Out{+n0, _} Tuple{en, p}:
      (Equal.cong(U32, U32, x => U32.add(x, k), n0, n, en), p)

def out.val(o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +op: U32, +opc: Sx.Opc, +t: U32, +xs: List<&2, U32>,
  +hb: {GoodHdrB(op, 2n+K.len(U32, xs)) == True{} : Bool}, +eo: {Sx.Opc.of(op) == Some{opc} : Maybe<&2, Sx.Opc>}, h: Out.ok(o, n, out)) ->
  Val.ok(Sh.Out.val(o, op, t, xs), n, U32.inc(n), m => out(Con{De.Raw{opc, Con{t, Con{n, xs}}}, m})):
  match o h:
    case Sh.Out{+n0, +ws} Tuple{+en, p}:
      (en, (Equal.cong(U32, U32, x => U32.inc(x), n0, n, en),
        (%en : Parses(Sh.Words.push(Con{t, Con{n0, xs}}, Con{Hdr(op, 2n+K.len(U32, xs)), ws}), m => out(Con{De.Raw{opc, Con{t, Con{_, xs}}}, m}));
         parses.ins(ws, out, op, opc, Con{t, Con{n0, xs}}, hb, eo, p))))

def out.eq(+o: Sh.Out, +n1: U32, +n2: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, e: {n1 == n2 : U32}, h: Out.ok(o, n1, out)) -> Out.ok(o, n2, out):
  match h:
    case (en, p):
      (Equal.trans(U32, Out.n(o), n1, n2, en, e), p)

def out.parses(-o: Sh.Out, -n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) -> Parses(Out.ws(o), out):
  match h:
    case (_, p):
      p

def out.num(-o: Sh.Out, -n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) -> {Out.n(o) == n : U32}:
  match h:
    case (e, _):
      e

# Batched instruction sequences (collapses Head/Globals/If/Loop)
# --------------------------------------------------------------

def InsSpecs.out(ss: List<&2, K.P2(U32, List<&2, U32>)>, o: Sh.Out) -> Sh.Out:
  match ss:
    case Nil{}:
      o
    case Con{Tuple{op, xs}, more}:
      InsSpecs.out(more, Sh.Out.ins(o, op, xs))

def InsSpec.raw(m: Maybe<&2, Sx.Opc>, xs: List<&2, U32>, r: List<&2, De.Raw>) -> List<&2, De.Raw>:
  match m:
    case Some{opc}:
      Con{De.Raw{opc, xs}, r}
    case None{}:
      r

def InsSpecs.raws(ss: List<&2, K.P2(U32, List<&2, U32>)>, r: List<&2, De.Raw>) -> List<&2, De.Raw>:
  match ss:
    case Nil{}:
      r
    case Con{Tuple{op, xs}, more}:
      InsSpec.raw(Sx.Opc.of(op), xs, InsSpecs.raws(more, r))

def InsSpecs.ok(ss: List<&2, K.P2(U32, List<&2, U32>)>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Tuple{+op, xs}, more}:
      Bool.and(GoodHdrB(op, K.len(U32, xs)), Bool.and(Maybe.is_some(&2, Sx.Opc, Sx.Opc.of(op)), InsSpecs.ok(more)))

def out.ins_list.step(m: Maybe<&2, Sx.Opc>, +op: U32, +xs: List<&2, U32>, +more: List<&2, K.P2(U32, List<&2, U32>)>,
  +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +em: {Sx.Opc.of(op) == m : Maybe<&2, Sx.Opc>}, +hb: {GoodHdrB(op, K.len(U32, xs)) == True{} : Bool},
  +hs: {Maybe.is_some(&2, Sx.Opc, m) == True{} : Bool},
  k: @-out2: (List<&2, De.Raw> -> List<&2, De.Raw>) -> @h2: Out.ok(Sh.Out.ins(o, op, xs), n, out2) -> Out.ok(InsSpecs.out(more, Sh.Out.ins(o, op, xs)), n, r => out2(InsSpecs.raws(more, r))),
  h: Out.ok(o, n, out)) ->
  Out.ok(InsSpecs.out(more, Sh.Out.ins(o, op, xs)), n, r => out(InsSpec.raw(m, xs, InsSpecs.raws(more, r)))):
  match m em hs:
    case None{} _ h0:
      K.ff(Out.ok(InsSpecs.out(more, Sh.Out.ins(o, op, xs)), n, r => out(InsSpecs.raws(more, r))), h0)
    case Some{+opc} em0 _:
      k(r => out(Con{De.Raw{opc, xs}, r}))(out.ins(o, n, out, op, opc, xs, hb, em0, h))

def out.ins_list(ss: List<&2, K.P2(U32, List<&2, U32>)>, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +hok: {InsSpecs.ok(ss) == True{} : Bool}, h: Out.ok(o, n, out)) ->
  Out.ok(InsSpecs.out(ss, o), n, r => out(InsSpecs.raws(ss, r))):
  match ss hok:
    case Nil{} _:
      h
    case Con{Tuple{+op, +xs}, +more} +h0:
      +hb = K.and.l(GoodHdrB(op, K.len(U32, xs)), Bool.and(Maybe.is_some(&2, Sx.Opc, Sx.Opc.of(op)), InsSpecs.ok(more)), h0)
      +hr = K.and.r(GoodHdrB(op, K.len(U32, xs)), Bool.and(Maybe.is_some(&2, Sx.Opc, Sx.Opc.of(op)), InsSpecs.ok(more)), h0)
      +hs = K.and.l(Maybe.is_some(&2, Sx.Opc, Sx.Opc.of(op)), InsSpecs.ok(more), hr)
      +hm = K.and.r(Maybe.is_some(&2, Sx.Opc, Sx.Opc.of(op)), InsSpecs.ok(more), hr)
      out.ins_list.step(Sx.Opc.of(op), op, xs, more, o, n, out, {==}, hb, hs, out2 => h2 => out.ins_list(more, Sh.Out.ins(o, op, xs), n, out2, hm, h2), h)

# Expressions to Raws
# -------------------

def Bin.raws(is_test: Bool, o: Sx.Opc, x: U32, y: U32, +ids: Sh.Ids, +n: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  match is_test:
    case True{}:
      Con{De.Raw{o, [2, n, x, y]}, Con{De.Raw{Sx.Opc.Select{}, [3, U32.inc(n), n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]}, rest}}
    case False{}:
      Con{De.Raw{o, [3, n, x, y]}, rest}

def Place.raw(b: U32, i: U32, ids: Sh.Ids, n: U32) -> De.Raw:
  De.Raw{Sx.Opc.AccessChain{}, [9, n, U32.add(14, b), Sh.Ids.const(ids, 0), i]}

def Test.raw(x: U32, ids: Sh.Ids, n: U32) -> De.Raw:
  De.Raw{Sx.Opc.INotEqual{}, [2, n, x, Sh.Ids.const(ids, 0)]}

def Exp.raws(e: Sh.Exp, +ids: Sh.Ids, +n: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  match e:
    case Sh.Exp.k{_}:
      rest
    case Sh.Exp.var{i}:
      Con{De.Raw{Sx.Opc.Load{}, [3, n, Sh.Ids.var(ids, i)]}, rest}
    case Sh.Exp.at{b, +i}:
      +j = Tt.Exp.next(i, n)
      Exp.raws(i, ids, n, Con{Place.raw(b, Tt.Exp.id(i, ids, n), ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}})
    case Sh.Exp.op{+o, +x, +y}:
      +j = Tt.Exp.next(x, n)
      Exp.raws(x, ids, n, Exp.raws(y, ids, j, Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest)))
    case Sh.Exp.ones{+x}:
      Exp.raws(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, Tt.Exp.next(x, n), Tt.Exp.id(x, ids, n)]}, rest})
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      Exp.raws(c, ids, n, Con{Test.raw(Tt.Exp.id(c, ids, n), ids, t), Exp.raws(x, ids, U32.inc(t), Exp.raws(y, ids, j,
        Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, j), t, Tt.Exp.id(x, ids, U32.inc(t)), Tt.Exp.id(y, ids, j)]}, rest}))})
    case Sh.Exp.lane{}:
      Con{De.Raw{Sx.Opc.Load{}, [4, n, 12]}, Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, U32.inc(n), n, 0]}, rest}}

def gh.bin(b: Sh.Bin) -> K.P2({GoodHdrB(Sh.Bin.op(b), 4n) == True{} : Bool}, {Sx.Opc.of(Sh.Bin.op(b)) == Some{Tt.Bin.opc(b)} : Maybe<&2, Sx.Opc>}):
  match b:
    case Sh.Bin.add{}:
      ({==}, {==})
    case Sh.Bin.sub{}:
      ({==}, {==})
    case Sh.Bin.mul{}:
      ({==}, {==})
    case Sh.Bin.div{}:
      ({==}, {==})
    case Sh.Bin.mod{}:
      ({==}, {==})
    case Sh.Bin.and{}:
      ({==}, {==})
    case Sh.Bin.or{}:
      ({==}, {==})
    case Sh.Bin.xor{}:
      ({==}, {==})
    case Sh.Bin.shl{}:
      ({==}, {==})
    case Sh.Bin.shr{}:
      ({==}, {==})
    case Sh.Bin.eq{}:
      ({==}, {==})
    case Sh.Bin.ne{}:
      ({==}, {==})
    case Sh.Bin.lt{}:
      ({==}, {==})
    case Sh.Bin.ge{}:
      ({==}, {==})

def bin.parses(t: Bool, +op: U32, +opc: Sx.Opc, +x: U32, +y: U32, +ids: Sh.Ids, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +hb: {GoodHdrB(op, 4n) == True{} : Bool}, +eo: {Sx.Opc.of(op) == Some{opc} : Maybe<&2, Sx.Opc>}, h: Out.ok(o, n, out)) ->
  Val.ok(Sh.Bin.put(t, op, x, y, ids, o), Tt.Bin.id(t, n), Tt.Bin.next(t, n), m => out(Bin.raws(t, opc, x, y, ids, n, m))):
  match t:
    case True{}:
      -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out(Con{De.Raw{opc, [2, n, x, y]}, m})
      val.bind(Sh.Out.val(o, op, 2, [x, y]), b => o2 => Sh.Out.val(o2, 169, 3, [b, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]),
        n, U32.inc(n), out1,
        U32.inc(n), U32.inc(U32.inc(n)), m => out1(Con{De.Raw{Sx.Opc.Select{}, [3, U32.inc(n), n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]}, m}),
        out.val(o, n, out, op, opc, 2, [x, y], hb, eo, h),
        +o2 => ho2 => out.val(o2, U32.inc(n), out1, 169, Sx.Opc.Select{}, 3, [n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)], {==}, {==}, ho2))
    case False{}:
      out.val(o, n, out, op, opc, 3, [x, y], hb, eo, h)

def exp.parses(e: Sh.Exp, +ids: Sh.Ids, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Val.ok(Sh.Exp.put(e, ids, o), Tt.Exp.id(e, ids, n), Tt.Exp.next(e, n), m => out(Exp.raws(e, ids, n, m))):
  match e:
    case Sh.Exp.k{_}:
      ({==}, h)
    case Sh.Exp.var{i}:
      out.val(o, n, out, 61, Sx.Opc.Load{}, 3, [Sh.Ids.var(ids, i)], {==}, {==}, h)
    case Sh.Exp.at{+b, +i}:
      +j = Tt.Exp.next(i, n)
      +xi = Tt.Exp.id(i, ids, n)
      -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out(Exp.raws(i, ids, n, m))
      -outp : List<&2, De.Raw> -> List<&2, De.Raw> = m => out1(Con{Place.raw(b, xi, ids, j), m})
      -out2 : List<&2, De.Raw> -> List<&2, De.Raw> = m => outp(Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, m})
      val.bind(Sh.Exp.put(i, ids, o), x => o2 => Sh.Val.then(Sh.Place.put(b, x, ids, o2), p => o3 => Sh.Out.val(o3, 61, 3, [p, 32])),
        xi, j, out1, U32.inc(j), U32.inc(U32.inc(j)), out2, exp.parses(i, ids, o, n, out, h),
        +o2 => ho2 =>
          val.bind(Sh.Place.put(b, xi, ids, o2), p => o3 => Sh.Out.val(o3, 61, 3, [p, 32]),
            j, U32.inc(j), outp, U32.inc(j), U32.inc(U32.inc(j)), out2,
            out.val(o2, j, out1, 65, Sx.Opc.AccessChain{}, 9, [U32.add(14, b), Sh.Ids.const(ids, 0), xi], {==}, {==}, ho2),
            +o3 => ho3 => out.val(o3, U32.inc(j), outp, 61, Sx.Opc.Load{}, 3, [j, 32], {==}, {==}, ho3)))
    case Sh.Exp.op{+b, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +xi = Tt.Exp.id(x, ids, n)
      +yi = Tt.Exp.id(y, ids, j)
      +ny = Tt.Exp.next(y, j)
      -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out(Exp.raws(x, ids, n, m))
      -out2 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out1(Exp.raws(y, ids, j, m))
      -out3 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out2(Bin.raws(Sh.Bin.is_test(b), Tt.Bin.opc(b), xi, yi, ids, ny, m))
      +gh = gh.bin(b)
      val.bind(Sh.Exp.put(x, ids, o), +ix => o2 => Sh.Val.then(Sh.Exp.put(y, ids, o2), iy => o3 => Sh.Bin.put(Sh.Bin.is_test(b), Sh.Bin.op(b), ix, iy, ids, o3)),
        xi, j, out1, Tt.Bin.id(Sh.Bin.is_test(b), ny), Tt.Bin.next(Sh.Bin.is_test(b), ny), out3, exp.parses(x, ids, o, n, out, h),
        +o2 => ho2 =>
          val.bind(Sh.Exp.put(y, ids, o2), iy => o3 => Sh.Bin.put(Sh.Bin.is_test(b), Sh.Bin.op(b), xi, iy, ids, o3),
            yi, ny, out2, Tt.Bin.id(Sh.Bin.is_test(b), ny), Tt.Bin.next(Sh.Bin.is_test(b), ny), out3,
            exp.parses(y, ids, o2, j, out1, ho2),
            +o3 => ho3 => bin.parses(Sh.Bin.is_test(b), Sh.Bin.op(b), Tt.Bin.opc(b), xi, yi, ids, o3, ny, out2,
              K.p2.fst({GoodHdrB(Sh.Bin.op(b), 4n) == True{} : Bool}, {Sx.Opc.of(Sh.Bin.op(b)) == Some{Tt.Bin.opc(b)} : Maybe<&2, Sx.Opc>}, gh),
              K.p2.snd({GoodHdrB(Sh.Bin.op(b), 4n) == True{} : Bool}, {Sx.Opc.of(Sh.Bin.op(b)) == Some{Tt.Bin.opc(b)} : Maybe<&2, Sx.Opc>}, gh), ho3)))
    case Sh.Exp.ones{+x}:
      +j = Tt.Exp.next(x, n)
      +xi = Tt.Exp.id(x, ids, n)
      -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out(Exp.raws(x, ids, n, m))
      val.bind(Sh.Exp.put(x, ids, o), ix => o2 => Sh.Out.val(o2, 205, 3, [ix]),
        xi, j, out1, j, U32.inc(j), m => out1(Con{De.Raw{Sx.Opc.BitCount{}, [3, j, xi]}, m}),
        exp.parses(x, ids, o, n, out, h),
        +o2 => ho2 => out.val(o2, j, out1, 205, Sx.Opc.BitCount{}, 3, [xi], {==}, {==}, ho2))
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +ci = Tt.Exp.id(c, ids, n)
      +nx = Tt.Exp.next(x, U32.inc(t))
      +xi = Tt.Exp.id(x, ids, U32.inc(t))
      +ny = Tt.Exp.next(y, nx)
      +yi = Tt.Exp.id(y, ids, nx)
      -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out(Exp.raws(c, ids, n, m))
      -out2 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out1(Con{Test.raw(ci, ids, t), m})
      -out3 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out2(Exp.raws(x, ids, U32.inc(t), m))
      -out4 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out3(Exp.raws(y, ids, nx, m))
      -out5 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out4(Con{De.Raw{Sx.Opc.Select{}, [3, ny, t, xi, yi]}, m})
      val.bind(Sh.Exp.put(c, ids, o), ic => o2 => Sh.Val.then(Sh.Test.put(ic, ids, o2), +it => o3 => Sh.Val.then(Sh.Exp.put(x, ids, o3), +ix => o4 => Sh.Val.then(Sh.Exp.put(y, ids, o4), iy => o5 => Sh.Out.val(o5, 169, 3, [it, ix, iy])))),
        ci, t, out1, ny, U32.inc(ny), out5, exp.parses(c, ids, o, n, out, h),
        +o2 => ho2 =>
          val.bind(Sh.Test.put(ci, ids, o2), +it => o3 => Sh.Val.then(Sh.Exp.put(x, ids, o3), +ix => o4 => Sh.Val.then(Sh.Exp.put(y, ids, o4), iy => o5 => Sh.Out.val(o5, 169, 3, [it, ix, iy]))),
            t, U32.inc(t), out2, ny, U32.inc(ny), out5,
            out.val(o2, t, out1, 171, Sx.Opc.INotEqual{}, 2, [ci, Sh.Ids.const(ids, 0)], {==}, {==}, ho2),
            +o3 => ho3 =>
              val.bind(Sh.Exp.put(x, ids, o3), +ix => o4 => Sh.Val.then(Sh.Exp.put(y, ids, o4), iy => o5 => Sh.Out.val(o5, 169, 3, [t, ix, iy])),
                xi, nx, out3, ny, U32.inc(ny), out5, exp.parses(x, ids, o3, U32.inc(t), out2, ho3),
                +o4 => ho4 =>
                  val.bind(Sh.Exp.put(y, ids, o4), iy => o5 => Sh.Out.val(o5, 169, 3, [t, xi, iy]),
                    yi, ny, out4, ny, U32.inc(ny), out5, exp.parses(y, ids, o4, nx, out3, ho4),
                    +o5 => ho5 => out.val(o5, ny, out4, 169, Sx.Opc.Select{}, 3, [t, xi, yi], {==}, {==}, ho5)))))
    case Sh.Exp.lane{}:
      -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out(Con{De.Raw{Sx.Opc.Load{}, [4, n, 12]}, m})
      val.bind(Sh.Out.val(o, 61, 4, [12]), v => o2 => Sh.Out.val(o2, 81, 3, [v, 0]),
        n, U32.inc(n), out1, U32.inc(n), U32.inc(U32.inc(n)), m => out1(Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, U32.inc(n), n, 0]}, m}),
        out.val(o, n, out, 61, Sx.Opc.Load{}, 4, [12], {==}, {==}, h),
        +o2 => ho2 => out.val(o2, U32.inc(n), out1, 81, Sx.Opc.CompositeExtract{}, 3, [n, 0], {==}, {==}, ho2))

# Code to Raws
# ------------

def SwOk(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      SwOk(d)
    case Sh.Code.put{_, _, _, d}:
      SwOk(d)
    case Sh.Code.if{_, a, b, d}:
      Bool.and(SwOk(a), Bool.and(SwOk(b), SwOk(d)))
    case Sh.Code.switch{_, +cs, d}:
      Bool.and(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(d)))
    case Sh.Code.case{a, cs}:
      Bool.and(SwOk(a), SwOk(cs))

def cases.words.len(cs: Sh.Code, +i1: U32, +m1: U32, +i2: U32, +m2: U32) ->
  {K.len(U32, Sh.Cases.words(cs, i1, m1)) == K.len(U32, Sh.Cases.words(cs, i2, m2)) : Nat}:
  match cs:
    case Sh.Code.case{_, rest}:
      Equal.cong(Nat, Nat, x => 2n+x, K.len(U32, Sh.Cases.words(rest, U32.inc(i1), m1)), K.len(U32, Sh.Cases.words(rest, U32.inc(i2), m2)),
        cases.words.len(rest, U32.inc(i1), m1, U32.inc(i2), m2))
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, _, _}:
      {==}
    case Sh.Code.put{_, _, _, _}:
      {==}
    case Sh.Code.if{_, _, _, _}:
      {==}
    case Sh.Code.switch{_, _, _}:
      {==}

def Code.raws(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +i: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  match c:
    case Sh.Code.end{}:
      rest
    case Sh.Code.set{v, +e, d}:
      Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)]}, Code.raws(d, ids, Tt.Exp.next(e, n), m, i, rest)})
    case Sh.Code.put{b, +at, +e, d}:
      +j = Tt.Exp.next(at, n)
      +p = Tt.Exp.next(e, j)
      Exp.raws(at, ids, n, Exp.raws(e, ids, j, Con{Place.raw(b, Tt.Exp.id(at, ids, n), ids, p),
        Con{De.Raw{Sx.Opc.Store{}, [p, Tt.Exp.id(e, ids, j), 32]}, Code.raws(d, ids, U32.inc(p), m, i, rest)}}))
    case Sh.Code.if{+t, +a, +b, d}:
      +l = Tt.Exp.next(t, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      Exp.raws(t, ids, n,
        Con{Test.raw(Tt.Exp.id(t, ids, n), ids, U32.add(l, 3)),
        Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]},
        Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]},
          Code.raws(a, ids, na, m, i,
            Con{De.Raw{Sx.Opc.Branch{}, [l]},
            Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 2)]},
              Code.raws(b, ids, nb, m, i,
                Con{De.Raw{Sx.Opc.Branch{}, [l]},
                Con{De.Raw{Sx.Opc.Label{}, [l]},
                  Code.raws(d, ids, nd, m, i, rest)}})}})}}}})
    case Sh.Code.switch{+e, +cs, d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      Exp.raws(e, ids, n,
        Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
        Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, n), Con{l, Sh.Cases.words(cs, 0, l)}}},
          Code.raws(cs, ids, na, l, l,
            Con{De.Raw{Sx.Opc.Label{}, [l]}, Code.raws(d, ids, nd, m, i, rest)})}})
    case Sh.Code.case{+a, cs}:
      Con{De.Raw{Sx.Opc.Label{}, [U32.inc(i)]},
        Code.raws(a, ids, n, m, i, Con{De.Raw{Sx.Opc.Branch{}, [m]}, Code.raws(cs, ids, Tt.Code.next(a, n), m, U32.inc(i), rest)})}

def if.parses(+l: U32, +x: U32, +ids: Sh.Ids, +o: Sh.Out, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, U32.inc(l), out)) ->
  Out.ok(Sh.If.put(l, x, ids, o), U32.add(l, 4),
    r => out(Con{Test.raw(x, ids, U32.add(l, 3)),
      Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
      Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]},
      Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, r}}}})):
  +o1 = Sh.Out.skip(o, 2)
  ho1 : Out.ok(o1, U32.add(l, 3), out) = out.eq(o1, U32.add(U32.inc(l), 2), U32.add(l, 3), out, u32.add.shift(l, 2), out.skip(o, U32.inc(l), 2, out, h))
  -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{Test.raw(x, ids, U32.add(l, 3)), r})
  +tail : List<&2, K.P2(U32, List<&2, U32>)> = [(247, [l, 0]), (250, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]), (248, [U32.add(l, 1)])]
  val.out(Sh.Test.put(x, ids, o1), b => o2 => Sh.Label.put(Sh.Out.ins(Sh.Out.ins(o2, 247, [l, 0]), 250, [b, U32.add(l, 1), U32.add(l, 2)]), U32.add(l, 1)),
    U32.add(l, 3), U32.inc(U32.add(l, 3)), out1,
    U32.add(l, 4), r => out1(InsSpecs.raws(tail, r)),
    out.val(o1, U32.add(l, 3), out, 171, Sx.Opc.INotEqual{}, 2, [x, Sh.Ids.const(ids, 0)], {==}, {==}, ho1),
    +o2 => ho2 =>
      ho2a = out.eq(o2, U32.inc(U32.add(l, 3)), U32.add(l, 4), out1, Equal.sym(U32, U32.add(l, 4), U32.inc(U32.add(l, 3)), u32.add.inc(l, 3)), ho2)
      out.ins_list(tail, o2, U32.add(l, 4), out1, {==}, ho2a))

def code.parses(c: Sh.Code, +ids: Sh.Ids, +m: U32, +i: U32, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +sw: {SwOk(c) == True{} : Bool}, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Code.out(c, ids, m, i, o), Tt.Code.next(c, n), r => out(Code.raws(c, ids, n, m, i, r))):
  match c sw:
    case Sh.Code.end{} _:
      h
    case Sh.Code.set{+v, +e, +d} swd:
      +ne = Tt.Exp.next(e, n)
      +xe = Tt.Exp.id(e, ids, n)
      -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Exp.raws(e, ids, n, r))
      -out2 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out1(Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), xe]}, r})
      +o_in = Sh.Val.out(Sh.Exp.put(e, ids, o), x => o2 => Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x]))
      h_in = val.out(Sh.Exp.put(e, ids, o), x => o2 => Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x]),
        xe, ne, out1, ne, out2, exp.parses(e, ids, o, n, out, h),
        +o2 => ho2 => out.ins(o2, ne, out1, 62, Sx.Opc.Store{}, [Sh.Ids.var(ids, v), xe], {==}, {==}, ho2))
      code.parses(d, ids, m, i, o_in, ne, out2, swd, h_in)
    case Sh.Code.put{+b, +at, +e, +d} swd:
      +j = Tt.Exp.next(at, n)
      +xa = Tt.Exp.id(at, ids, n)
      +p0 = Tt.Exp.next(e, j)
      +xe = Tt.Exp.id(e, ids, j)
      -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Exp.raws(at, ids, n, r))
      -out2 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out1(Exp.raws(e, ids, j, r))
      -out3 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out2(Con{Place.raw(b, xa, ids, p0), r})
      -out_in : List<&2, De.Raw> -> List<&2, De.Raw> = r => out3(Con{De.Raw{Sx.Opc.Store{}, [p0, xe, 32]}, r})
      +o_in = Sh.Val.out(Sh.Exp.put(at, ids, o), +x => o2 => Sh.Val.out(Sh.Exp.put(e, ids, o2), +y => o3 => Sh.Val.out(Sh.Place.put(b, x, ids, o3), p => o4 => Sh.Out.ins(o4, 62, [p, y, 32]))))
      h_in = val.out(Sh.Exp.put(at, ids, o), +x => o2 => Sh.Val.out(Sh.Exp.put(e, ids, o2), +y => o3 => Sh.Val.out(Sh.Place.put(b, x, ids, o3), p => o4 => Sh.Out.ins(o4, 62, [p, y, 32]))),
        xa, j, out1, U32.inc(p0), out_in, exp.parses(at, ids, o, n, out, h),
        +o2 => ho2 =>
          val.out(Sh.Exp.put(e, ids, o2), +y => o3 => Sh.Val.out(Sh.Place.put(b, xa, ids, o3), p => o4 => Sh.Out.ins(o4, 62, [p, y, 32])),
            xe, p0, out2, U32.inc(p0), out_in, exp.parses(e, ids, o2, j, out1, ho2),
            +o3 => ho3 =>
              val.out(Sh.Place.put(b, xa, ids, o3), p => o4 => Sh.Out.ins(o4, 62, [p, xe, 32]),
                p0, U32.inc(p0), out3, U32.inc(p0), out_in,
                out.val(o3, p0, out2, 65, Sx.Opc.AccessChain{}, 9, [U32.add(14, b), Sh.Ids.const(ids, 0), xa], {==}, {==}, ho3),
                +o4 => ho4 => out.ins(o4, U32.inc(p0), out3, 62, Sx.Opc.Store{}, [p0, xe, 32], {==}, {==}, ho4))))
      code.parses(d, ids, m, i, o_in, U32.inc(p0), out_in, swd, h_in)
    case Sh.Code.if{+t, +a, +b, +d} +swi:
      +swa = K.and.l(SwOk(a), Bool.and(SwOk(b), SwOk(d)), swi)
      +swbd = K.and.r(SwOk(a), Bool.and(SwOk(b), SwOk(d)), swi)
      +swb = K.and.l(SwOk(b), SwOk(d), swbd)
      +swd = K.and.r(SwOk(b), SwOk(d), swbd)
      +l = Tt.Exp.next(t, n)
      +xt = Tt.Exp.id(t, ids, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      -out_t : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Exp.raws(t, ids, n, r))
      -out_fin : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Code.raws(Sh.Code.if{t, a, b, d}, ids, n, m, i, r))
      val.out(Sh.Exp.put(t, ids, o), x => o2 => Sh.Val.out(Sh.Out.new(o2), +l0 => o3 =>
        Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(b, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(a, ids, m, i, Sh.If.put(l0, x, ids, o3)), l0), U32.add(l0, 2))), l0), l0))),
        xt, l, out_t, Tt.Code.next(d, nd), out_fin, exp.parses(t, ids, o, n, out, h),
        +o2 => ho2 =>
          val.out(Sh.Out.new(o2), +l0 => o3 =>
            Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(b, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(a, ids, m, i, Sh.If.put(l0, xt, ids, o3)), l0), U32.add(l0, 2))), l0), l0)),
            l, U32.inc(l), out_t, Tt.Code.next(d, nd), out_fin, out.new(o2, l, out_t, ho2),
            +o3 => ho3 =>
              +o4 = Sh.If.put(l, xt, ids, o3)
              +o5 = Sh.Code.out(a, ids, m, i, o4)
              +o6 = Sh.Label.put(Sh.Goto.put(o5, l), U32.add(l, 2))
              +o7 = Sh.Code.out(b, ids, m, i, o6)
              +o8 = Sh.Label.put(Sh.Goto.put(o7, l), l)
              ho4 = if.parses(l, xt, ids, o3, out_t, ho3)
              -out4 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out_t(Con{Test.raw(xt, ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
                Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, r}}}})
              ho5 = code.parses(a, ids, m, i, o4, na, out4, swa, ho4)
              ho6 = out.ins_list([(249, [l]), (248, [U32.add(l, 2)])], o5, nb, r => out4(Code.raws(a, ids, na, m, i, r)), {==}, ho5)
              -out6 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out4(Code.raws(a, ids, na, m, i, Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 2)]}, r}}))
              ho7 = code.parses(b, ids, m, i, o6, nb, out6, swb, ho6)
              ho8 = out.ins_list([(249, [l]), (248, [l])], o7, nd, r => out6(Code.raws(b, ids, nb, m, i, r)), {==}, ho7)
              code.parses(d, ids, m, i, o8, nd, r => out6(Code.raws(b, ids, nb, m, i, Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, r}})), swd, ho8)))
    case Sh.Code.switch{+e, +cs, +d} +sws:
      +elen = K.eq.nat(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n, K.and.l(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(d)), sws))
      +swcd = K.and.r(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(d)), sws)
      +swcs = K.and.l(SwOk(cs), SwOk(d), swcd)
      +swd = K.and.r(SwOk(cs), SwOk(d), swcd)
      +l = Tt.Exp.next(e, n)
      +xe = Tt.Exp.id(e, ids, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      -out_e : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Exp.raws(e, ids, n, r))
      -out_fin : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Code.raws(Sh.Code.switch{e, cs, d}, ids, n, m, i, r))
      +hb_sw : {GoodHdrB(251, 2n+K.len(U32, Sh.Cases.words(cs, 0, l))) == True{} : Bool} =
        (%Equal.sym(Nat, K.len(U32, Sh.Cases.words(cs, 0, l)), 142n,
          Equal.trans(Nat, K.len(U32, Sh.Cases.words(cs, 0, l)), K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n, cases.words.len(cs, 0, l, 0, 0), elen)) :
          {GoodHdrB(251, 2n+_) == True{} : Bool}; {==})
      val.out(Sh.Exp.put(e, ids, o), +x => o2 => Sh.Val.out(Sh.Out.new(o2), +l0 => o3 =>
        Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Code.out(cs, ids, l0, l0, Sh.Out.ins(Sh.Out.ins(Sh.Out.skip(o3, Sh.Cases.count(cs)), 247, [l0, 0]), 251, Con{x, Con{l0, Sh.Cases.words(cs, 0, l0)}})), l0))),
        xe, l, out_e, Tt.Code.next(d, nd), out_fin, exp.parses(e, ids, o, n, out, h),
        +o2 => ho2 =>
          val.out(Sh.Out.new(o2), +l0 => o3 =>
            Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Code.out(cs, ids, l0, l0, Sh.Out.ins(Sh.Out.ins(Sh.Out.skip(o3, Sh.Cases.count(cs)), 247, [l0, 0]), 251, Con{xe, Con{l0, Sh.Cases.words(cs, 0, l0)}})), l0)),
            l, U32.inc(l), out_e, Tt.Code.next(d, nd), out_fin, out.new(o2, l, out_e, ho2),
            +o3 => ho3 =>
              +o4 = Sh.Out.skip(o3, Sh.Cases.count(cs))
              +o5 = Sh.Out.ins(o4, 247, [l, 0])
              +o6 = Sh.Out.ins(o5, 251, Con{xe, Con{l, Sh.Cases.words(cs, 0, l)}})
              +o7 = Sh.Code.out(cs, ids, l, l, o6)
              +o8 = Sh.Label.put(o7, l)
              ho4 = out.eq(o4, U32.add(U32.inc(l), Sh.Cases.count(cs)), na, out_e, cases.count.add(cs, U32.inc(l)), out.skip(o3, U32.inc(l), Sh.Cases.count(cs), out_e, ho3))
              ho5 = out.ins(o4, na, out_e, 247, Sx.Opc.SelectionMerge{}, [l, 0], {==}, {==}, ho4)
              ho6 = out.ins(o5, na, r => out_e(Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, r}), 251, Sx.Opc.Switch{}, Con{xe, Con{l, Sh.Cases.words(cs, 0, l)}}, hb_sw, {==}, ho5)
              -out6 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out_e(Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{xe, Con{l, Sh.Cases.words(cs, 0, l)}}}, r}})
              ho7 = code.parses(cs, ids, l, l, o6, na, out6, swcs, ho6)
              ho8 = out.ins(o7, nd, r => out6(Code.raws(cs, ids, na, l, l, r)), 248, Sx.Opc.Label{}, [l], {==}, {==}, ho7)
              code.parses(d, ids, m, i, o8, nd, r => out6(Code.raws(cs, ids, na, l, l, Con{De.Raw{Sx.Opc.Label{}, [l]}, r})), swd, ho8)))
    case Sh.Code.case{+a, +cs} +swc:
      +na = Tt.Code.next(a, n)
      +o1 = Sh.Label.put(o, U32.inc(i))
      +o2 = Sh.Code.out(a, ids, m, i, o1)
      -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Label{}, [U32.inc(i)]}, r})
      ho1 = out.ins(o, n, out, 248, Sx.Opc.Label{}, [U32.inc(i)], {==}, {==}, h)
      ho2 = code.parses(a, ids, m, i, o1, n, out1, K.and.l(SwOk(a), SwOk(cs), swc), ho1)
      ho3 = out.ins(o2, na, r => out1(Code.raws(a, ids, n, m, i, r)), 249, Sx.Opc.Branch{}, [m], {==}, {==}, ho2)
      code.parses(cs, ids, m, U32.inc(i), Sh.Goto.put(o2, m), na,
        r => out1(Code.raws(a, ids, n, m, i, Con{De.Raw{Sx.Opc.Branch{}, [m]}, r})), K.and.r(SwOk(a), SwOk(cs), swc), ho3)

# Head, Consts, Globals, Vars, Loop, Main
# ---------------------------------------

def Consts.raws(ks: List<&2, U32>, +id: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  match ks:
    case Nil{}:
      rest
    case Con{k, more}:
      Con{De.Raw{Sx.Opc.Constant{}, [3, id, k]}, Consts.raws(more, U32.inc(id), rest)}

def consts.parses(ks: List<&2, U32>, +id: U32, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Consts.put(ks, id, o), n, r => out(Consts.raws(ks, id, r))):
  match ks:
    case Nil{}:
      h
    case Con{+k, more}:
      consts.parses(more, U32.inc(id), Sh.Out.ins(o, 43, [3, id, k]), n, r => out(Con{De.Raw{Sx.Opc.Constant{}, [3, id, k]}, r}),
        out.ins(o, n, out, 43, Sx.Opc.Constant{}, [3, id, k], {==}, {==}, h))

def Vars.raws(k: Nat, +id: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  match k:
    case 0n:
      rest
    case 1n+p:
      Con{De.Raw{Sx.Opc.Variable{}, [10, id, 7]}, Vars.raws(p, U32.inc(id), rest)}

def vars.parses(k: Nat, +id: U32, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Vars.put(k, id, o), n, r => out(Vars.raws(k, id, r))):
  match k:
    case 0n:
      h
    case 1n+p:
      vars.parses(p, U32.inc(id), Sh.Out.ins(o, 59, [10, id, 7]), n, r => out(Con{De.Raw{Sx.Opc.Variable{}, [10, id, 7]}, r}),
        out.ins(o, n, out, 59, Sx.Opc.Variable{}, [10, id, 7], {==}, {==}, h))

def Clear.raws(k: Nat, +id: U32, +zero: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  match k:
    case 0n:
      rest
    case 1n+p:
      Con{De.Raw{Sx.Opc.Store{}, [id, zero]}, Clear.raws(p, U32.inc(id), zero, rest)}

def clear.parses(k: Nat, +id: U32, +zero: U32, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Vars.clear(k, id, zero, o), n, r => out(Clear.raws(k, id, zero, r))):
  match k:
    case 0n:
      h
    case 1n+p:
      clear.parses(p, U32.inc(id), zero, Sh.Out.ins(o, 62, [id, zero]), n, r => out(Con{De.Raw{Sx.Opc.Store{}, [id, zero]}, r}),
        out.ins(o, n, out, 62, Sx.Opc.Store{}, [id, zero], {==}, {==}, h))

def Head.specs() -> List<&2, K.P2(U32, List<&2, U32>)>:
  [(17, [1]), (17, [5345]), (14, [0, 3]), (15, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17]), (16, [13, 17, 1, 1, 1]),
   (71, [12, 11, 28]), (71, [5, 6, 4]), (71, [6, 2]), (72, [6, 0, 35, 0]),
   (71, [14, 34, 0]), (71, [14, 33, 0]), (71, [15, 34, 0]), (71, [15, 33, 1]),
   (71, [16, 34, 0]), (71, [16, 33, 2]), (71, [17, 34, 0]), (71, [17, 33, 3]),
   (19, [1]), (20, [2]), (21, [3, 32, 0]), (23, [4, 3, 3]), (29, [5, 3]), (30, [6, 5]),
   (32, [7, 1, 4]), (32, [8, 12, 6]), (32, [9, 12, 3]), (32, [10, 7, 3]), (33, [11, 1])]

def Globals.specs() -> List<&2, K.P2(U32, List<&2, U32>)>:
  [(59, [7, 12, 1]), (59, [8, 14, 12]), (59, [8, 15, 12]), (59, [8, 16, 12]), (59, [8, 17, 12])]

def Head.raws(rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  InsSpecs.raws(Head.specs(), rest)

def Globals.raws(rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  InsSpecs.raws(Globals.specs(), rest)

def head.parses(+o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Head.put(o), n, r => out(Head.raws(r))):
  out.ins_list(Head.specs(), o, n, out, {==}, h)

def globals.parses(+o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Globals.put(o), n, r => out(Globals.raws(r))):
  out.ins_list(Globals.specs(), o, n, out, {==}, h)

def Loop.raws(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  +nt = U32.add(h, 4)
  +y = Tt.Exp.next(t, nt)
  +nb = U32.inc(y)
  +nc = Tt.Code.next(b, nb)
  Con{De.Raw{Sx.Opc.Branch{}, [h]},
  Con{De.Raw{Sx.Opc.Label{}, [h]},
    Exp.raws(t, ids, nt,
      Con{Test.raw(Tt.Exp.id(t, ids, nt), ids, y),
      Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]},
      Con{De.Raw{Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)]},
      Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]},
        Code.raws(b, ids, nb, 0, 0,
          Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]},
          Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]},
          Con{De.Raw{Sx.Opc.Branch{}, [h]},
          Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 3)]},
            Code.raws(c, ids, nc, 0, 0,
              Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}})}}}})}}}})}}

def loop.parses(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +o: Sh.Out, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +swb: {SwOk(b) == True{} : Bool}, +swc: {SwOk(c) == True{} : Bool}, ho: Out.ok(o, U32.inc(h), out)) ->
  Out.ok(Sh.Loop.put(h, t, b, c, ids, o), Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(h, 4))))), r => out(Loop.raws(h, t, b, c, ids, r))):
  +nt = U32.add(h, 4)
  +y0 = Tt.Exp.next(t, nt)
  +xt = Tt.Exp.id(t, ids, nt)
  +nb = U32.inc(y0)
  +nc = Tt.Code.next(b, nb)
  +os0 = Sh.Out.skip(o, 3)
  hs0 = out.eq(os0, U32.add(U32.inc(h), 3), nt, out, u32.add.shift(h, 3), out.skip(o, U32.inc(h), 3, out, ho))
  +ol = Sh.Label.put(Sh.Goto.put(os0, h), h)
  -out_h : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]}, r}})
  -out_t : List<&2, De.Raw> -> List<&2, De.Raw> = r => out_h(Exp.raws(t, ids, nt, r))
  -out_y : List<&2, De.Raw> -> List<&2, De.Raw> = r => out_t(Con{Test.raw(xt, ids, y0), r})
  +mid_b : List<&2, K.P2(U32, List<&2, U32>)> = [(246, [U32.add(h, 3), U32.add(h, 2), 0]), (250, [y0, U32.add(h, 1), U32.add(h, 3)])]
  -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out_y(InsSpecs.raws(mid_b, r))
  hl = out.ins_list([(249, [h]), (248, [h])], os0, nt, out, {==}, hs0)
  +o1 = Sh.Val.out(Sh.Exp.put(t, ids, ol), x => o2 => Sh.Val.out(Sh.Test.put(x, ids, o2), y => o3 =>
    Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)])))
  ho1 = val.out(Sh.Exp.put(t, ids, ol), x => o2 => Sh.Val.out(Sh.Test.put(x, ids, o2), y => o3 =>
    Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)])),
    xt, y0, out_t, nb, out1, exp.parses(t, ids, ol, nt, out_h, hl),
    +o2 => ho2 =>
      val.out(Sh.Test.put(xt, ids, o2), y => o3 => Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)]),
        y0, nb, out_y, nb, out1, out.val(o2, y0, out_t, 171, Sx.Opc.INotEqual{}, 2, [xt, Sh.Ids.const(ids, 0)], {==}, {==}, ho2),
        +o3 => ho3 => out.ins_list(mid_b, o3, nb, out_y, {==}, ho3)))
  +o1l = Sh.Label.put(o1, U32.add(h, 1))
  h1l = out.ins(o1, nb, out1, 248, Sx.Opc.Label{}, [U32.add(h, 1)], {==}, {==}, ho1)
  +ob = Sh.Code.out(b, ids, 0, 0, o1l)
  hb = code.parses(b, ids, 0, 0, o1l, nb, r => out1(Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, r}), swb, h1l)
  +back : List<&2, K.P2(U32, List<&2, U32>)> = [(249, [U32.add(h, 2)]), (248, [U32.add(h, 2)]), (249, [h]), (248, [U32.add(h, 3)])]
  +o3l = InsSpecs.out(back, ob)
  h3l = out.ins_list(back, ob, nc, r => out1(Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, Code.raws(b, ids, nb, 0, 0, r)}), {==}, hb)
  -outc : List<&2, De.Raw> -> List<&2, De.Raw> = r => out1(Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, Code.raws(b, ids, nb, 0, 0, InsSpecs.raws(back, r))})
  +oc = Sh.Code.out(c, ids, 0, 0, o3l)
  hc = code.parses(c, ids, 0, 0, o3l, nc, outc, swc, h3l)
  out.ins_list([(253, Nil{}), (56, Nil{})], oc, Tt.Code.next(c, nc), r => outc(Code.raws(c, ids, nc, 0, 0, r)), {==}, hc)

def Main.raws(+vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +l: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  +na = U32.inc(l)
  +h = Tt.Code.next(a, na)
  Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
  Con{De.Raw{Sx.Opc.Label{}, [l]},
    Vars.raws(U32.to_nat(vars), Sh.Ids.var(ids, 0),
      Clear.raws(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0),
        Code.raws(a, ids, na, 0, 0, Loop.raws(h, t, b, c, ids, rest))))}}

def Shader.end(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +l: U32) -> U32:
  +h = Tt.Code.next(a, U32.inc(l))
  Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(h, 4)))))

def main.parses(+vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +o: Sh.Out, +l: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +swa: {SwOk(a) == True{} : Bool}, +swb: {SwOk(b) == True{} : Bool}, +swc: {SwOk(c) == True{} : Bool}, ho: Out.ok(o, l, out)) ->
  Out.ok(Sh.Main.put(vars, a, t, b, c, ids, o), Shader.end(a, t, b, c, l), r => out(Main.raws(vars, a, t, b, c, ids, l, r))):
  +of = Sh.Out.ins(o, 54, [1, 13, 0, 11])
  -out_f : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r})
  hf = out.ins(o, l, out, 54, Sx.Opc.Function{}, [1, 13, 0, 11], {==}, {==}, ho)
  val.out(Sh.Out.new(of), l0 => o1 => Sh.Val.out(Sh.Out.new(
    Sh.Code.out(a, ids, 0, 0, Sh.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Sh.Vars.put(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Label.put(o1, l0))))),
    h => o2 => Sh.Loop.put(h, t, b, c, ids, o2)),
    l, U32.inc(l), out_f, Shader.end(a, t, b, c, l), r => out(Main.raws(vars, a, t, b, c, ids, l, r)),
    out.new(of, l, out_f, hf),
    +o1 => ho1 =>
      +na = U32.inc(l)
      +h0 = Tt.Code.next(a, na)
      +ol = Sh.Label.put(o1, l)
      +ov = Sh.Vars.put(U32.to_nat(vars), Sh.Ids.var(ids, 0), ol)
      +oc = Sh.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), ov)
      +oa = Sh.Code.out(a, ids, 0, 0, oc)
      -out_l : List<&2, De.Raw> -> List<&2, De.Raw> = r => out_f(Con{De.Raw{Sx.Opc.Label{}, [l]}, r})
      -out_v : List<&2, De.Raw> -> List<&2, De.Raw> = r => out_l(Vars.raws(U32.to_nat(vars), Sh.Ids.var(ids, 0), r))
      -out_c : List<&2, De.Raw> -> List<&2, De.Raw> = r => out_v(Clear.raws(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), r))
      -out_a : List<&2, De.Raw> -> List<&2, De.Raw> = r => out_c(Code.raws(a, ids, na, 0, 0, r))
      hl = out.ins(o1, na, out_f, 248, Sx.Opc.Label{}, [l], {==}, {==}, ho1)
      hv = vars.parses(U32.to_nat(vars), Sh.Ids.var(ids, 0), ol, na, out_l, hl)
      hc = clear.parses(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), ov, na, out_v, hv)
      ha = code.parses(a, ids, 0, 0, oc, na, out_c, swa, hc)
      val.out(Sh.Out.new(oa), h => o2 => Sh.Loop.put(h, t, b, c, ids, o2),
        h0, U32.inc(h0), out_a, Shader.end(a, t, b, c, l), r => out(Main.raws(vars, a, t, b, c, ids, l, r)),
        out.new(oa, h0, out_a, ha),
        +o2 => ho2 => loop.parses(h0, t, b, c, ids, o2, out_a, swb, swc, ho2)))

# Header decoding (De.Head.go)
# ----------------------------

def FreeSeq(-V: Data, t: Tr.Tree<V>, n: Nat, len: Nat) -> Data:
  match len:
    case 0n:
      Unit
    case 1n+p:
      K.P2({Tr.Tree.get(V, t, U.U(n)) == None{} : Maybe<&2, V>}, FreeSeq(V, t, 1n+n, p))

def free.none(-V: Data, len: Nat, +n: Nat) -> FreeSeq(V, Tr.Tree.none{}, n, len):
  match len:
    case 0n:
      Unit{}
    case 1n+p:
      (T.none(V, U.U(n)), free.none(V, p, 1n+n))

def nat.lt.succ(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat.lt.succ(p)

def nat.ne.sym(b: Bool, +x: Nat, +y: Nat, e: {Nat.is_eq(x, y) == b : Bool}, h: {Nat.is_eq(y, x) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(y, x), False{},
        Equal.sym(Bool, Nat.is_eq(y, x), True{}, (%Equal.sym(Nat, x, y, K.eq.nat(x, y, e)) : {Nat.is_eq(y, _) == True{} : Bool}; K.eq.refl(y))), h))

def free.set(-V: Data, +t: Tr.Tree<V>, +m: Nat, +x: V, len: Nat, +n: Nat,
  +hlt: {Nat.is_lt(m, n) == True{} : Bool}, +hm: {N.fits(32n, m) == True{} : Bool},
  +hf: {N.fits(32n, Nat.add(n, len)) == True{} : Bool}, fs: FreeSeq(V, t, n, len)) ->
  FreeSeq(V, Tr.Tree.set(V, t, U.U(m), x), n, len):
  match len fs:
    case 0n _:
      Unit{}
    case 1n++p Tuple{h0, frest}:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n+p), K.le.add(n, 1n+p), hf)
      +ne = Equal.trans(Bool, U32.is_eq(U.U(n), U.U(m)), Nat.is_eq(n, m), False{},
        U321.u32.eq.nat(n, m, fn, hm), nat.ne.sym(Nat.is_eq(n, m), n, m, {==}, K.lt.ne(m, n, hlt)))
      +hf2 : {N.fits(32n, Nat.add(1n+n, p)) == True{} : Bool} = (%K.add.succ(n, p) : {N.fits(32n, _) == True{} : Bool}; hf)
      (Equal.trans(Maybe<&2, V>, Tr.Tree.get(V, Tr.Tree.set(V, t, U.U(m), x), U.U(n)), Tr.Tree.get(V, t, U.U(n)), None{},
        T.other(V, U.U(n), U.U(m), x, t, ne), h0),
       free.set(V, t, m, x, p, 1n+n, K.lt.succ(m, n, hlt), hm, hf2, frest))

def Head.env(m: Maybe<&2, De.Head>) -> De.Env:
  match m:
    case Some{De.Head{e, _, _}}:
      e
    case None{}:
      De.Env.new()

def head.env0() -> De.Env:
  Head.env(De.Head.go(Head.raws(Nil{}), Some{De.Env.new()}, Nil{}))

def Env.with_consts(e: De.Env, cs: Tr.Tree<Sx.Const>) -> De.Env:
  match e:
    case De.Env{v, ds, ts, _, gs, es, ms}:
      De.Env{v, ds, ts, cs, gs, es, ms}

def env.with_consts.self(e: De.Env, +cs: Tr.Tree<Sx.Const>, ec: {De.Env.consts(e) == cs : Tr.Tree<Sx.Const>}) -> {e == Env.with_consts(e, cs) : De.Env}:
  match e ec:
    case De.Env{v, ds, ts, cs0, gs, es, ms} ec0:
      %ec0 : {De.Env{v, ds, ts, cs0, gs, es, ms} == De.Env{v, ds, ts, _, gs, es, ms} : De.Env}
      {==}

def env.with_consts.nest(e: De.Env, +cs1: Tr.Tree<Sx.Const>, +cs2: Tr.Tree<Sx.Const>) -> {Env.with_consts(Env.with_consts(e, cs1), cs2) == Env.with_consts(e, cs2) : De.Env}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_consts.consts(e: De.Env, +cs: Tr.Tree<Sx.Const>) -> {De.Env.consts(Env.with_consts(e, cs)) == cs : Tr.Tree<Sx.Const>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_consts.type(e: De.Env, +cs: Tr.Tree<Sx.Const>, +t: U32) -> {De.Env.type(Env.with_consts(e, cs), t) == De.Env.type(e, t) : Maybe<&2, Sx.Ty>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def const.step(e: De.Env, +cs: Tr.Tree<Sx.Const>, +w: Word(32n), +n: Nat, ec: {De.Env.consts(e) == cs : Tr.Tree<Sx.Const>},
  et: {De.Env.type(e, 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}, hfree: {Tr.Tree.get(Sx.Const, cs, U.U(n)) == None{} : Maybe<&2, Sx.Const>}) ->
  {De.Env.step(Sx.Opc.Constant{}, [3, U.U(n), U32{w}], e) == Some{Env.with_consts(e, Tr.Tree.set(Sx.Const, cs, U.U(n), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}))} : Maybe<&2, De.Env>}:
  match e ec et:
    case De.Env{+v, +ds, +ts, +cs0, +gs, +es, +ms} ec0 et0:
      +cs2 = Tr.Tree.set(Sx.Const, cs, U.U(n), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}})
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, ts, 3), Some{Tt.Ty.word()}, et0) :
        {Maybe.or(&2, De.Env, None{}, Maybe.or(&2, De.Env, De.Env.step.const.of([U32{w}], Sx.Opc.Constant{}, U.U(n), _, De.Env{v, ds, ts, cs0, gs, es, ms}), None{})) == Some{De.Env{v, ds, ts, cs2, gs, es, ms}} : Maybe<&2, De.Env>}
      %Equal.sym(Tr.Tree<Sx.Const>, cs0, cs, ec0) :
        {Maybe.or(&2, De.Env, None{}, Maybe.or(&2, De.Env, Maybe.map(&2, Tr.Tree<Sx.Const>, De.Env, c => De.Env{v, ds, ts, c, gs, es, ms}, Tr.Tree.add(Sx.Const, _, U.U(n), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}})), None{})) == Some{De.Env{v, ds, ts, cs2, gs, es, ms}} : Maybe<&2, De.Env>}
      %Equal.sym(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, cs, U.U(n)), None{}, hfree) :
        {Maybe.or(&2, De.Env, None{}, Maybe.or(&2, De.Env, Maybe.map(&2, Tr.Tree<Sx.Const>, De.Env, c => De.Env{v, ds, ts, c, gs, es, ms}, Tr.Tree.add.if(Sx.Const, Maybe.is_some(&2, Sx.Const, _), cs, U.U(n), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}})), None{})) == Some{De.Env{v, ds, ts, cs2, gs, es, ms}} : Maybe<&2, De.Env>}
      {==}

def head.go.consts(ks: List<&2, U32>, +n: Nat, +e: De.Env, +cs: Tr.Tree<Sx.Const>, +ids: List<&2, U32>, +rest: List<&2, De.Raw>,
  +hf: {N.fits(32n, Nat.add(n, K.len(U32, ks))) == True{} : Bool},
  +ec: {De.Env.consts(e) == cs : Tr.Tree<Sx.Const>},
  +et: {De.Env.type(e, 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  fs: FreeSeq(Sx.Const, cs, n, K.len(U32, ks))) ->
  {De.Head.go(Consts.raws(ks, U.U(n), rest), Some{e}, ids) == De.Head.go(rest, Some{Env.with_consts(e, Tt.Consts.of(ks, U.U(n), cs))}, ids) : Maybe<&2, De.Head>}:
  match ks fs:
    case Nil{} _:
      Equal.cong(De.Env, Maybe<&2, De.Head>, x => De.Head.go(rest, Some{x}, ids), e, Env.with_consts(e, cs), env.with_consts.self(e, cs, ec))
    case Con{U32{+w}, +more} Tuple{hfree, frest}:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n+K.len(U32, more)), K.le.add(n, 1n+K.len(U32, more)), hf)
      +cs2 = Tr.Tree.set(Sx.Const, cs, U.U(n), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}})
      +e2 = Env.with_consts(e, cs2)
      +et2 = Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(e2, 3), De.Env.type(e, 3), Some{Tt.Ty.word()}, env.with_consts.type(e, cs2, 3), et)
      +hf2 : {N.fits(32n, Nat.add(1n+n, K.len(U32, more))) == True{} : Bool} = (%K.add.succ(n, K.len(U32, more)) : {N.fits(32n, _) == True{} : Bool}; hf)
      Equal.trans(Maybe<&2, De.Head>,
        De.Head.go(Consts.raws(more, U.U(1n+n), rest), De.Env.step(Sx.Opc.Constant{}, [3, U.U(n), U32{w}], e), ids),
        De.Head.go(Consts.raws(more, U.U(1n+n), rest), Some{e2}, ids),
        De.Head.go(rest, Some{Env.with_consts(e, Tt.Consts.of(more, U.U(1n+n), cs2))}, ids),
        Equal.cong(Maybe<&2, De.Env>, Maybe<&2, De.Head>, me => De.Head.go(Consts.raws(more, U.U(1n+n), rest), me, ids),
          De.Env.step(Sx.Opc.Constant{}, [3, U.U(n), U32{w}], e), Some{e2}, const.step(e, cs, w, n, ec, et, hfree)),
        Equal.trans(Maybe<&2, De.Head>,
          De.Head.go(Consts.raws(more, U.U(1n+n), rest), Some{e2}, ids),
          De.Head.go(rest, Some{Env.with_consts(e2, Tt.Consts.of(more, U.U(1n+n), cs2))}, ids),
          De.Head.go(rest, Some{Env.with_consts(e, Tt.Consts.of(more, U.U(1n+n), cs2))}, ids),
          head.go.consts(more, 1n+n, e2, cs2, ids, rest, hf2, env.with_consts.consts(e, cs2), et2,
            free.set(Sx.Const, cs, n, Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}, K.len(U32, more), 1n+n, nat.lt.succ(n), fn, hf2, frest)),
          Equal.cong(De.Env, Maybe<&2, De.Head>, x => De.Head.go(rest, Some{x}, ids), Env.with_consts(e2, Tt.Consts.of(more, U.U(1n+n), cs2)),
            Env.with_consts(e, Tt.Consts.of(more, U.U(1n+n), cs2)), env.with_consts.nest(e, cs2, Tt.Consts.of(more, U.U(1n+n), cs2)))))

def Env.with_globals(e: De.Env, gs: List<&2, Sx.Global>) -> De.Env:
  match e:
    case De.Env{v, ds, ts, cs, _, es, ms}:
      De.Env{v, ds, ts, cs, gs, es, ms}

def head.go.globals(+cs: Tr.Tree<Sx.Const>, +ids: List<&2, U32>, +rest: List<&2, De.Raw>) ->
  {De.Head.go(Globals.raws(rest), Some{Env.with_consts(head.env0(), cs)}, ids) == De.Head.go(rest, Some{Env.with_globals(Env.with_consts(head.env0(), cs), Tt.Globals())}, ids) : Maybe<&2, De.Head>}:
  {==}

def Env0() -> De.Env:
  Env.with_globals(Env.with_consts(head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals())

def head.go.prefix.plain(+rest: List<&2, De.Raw>) ->
  {De.Head.go(Head.raws(rest), Some{De.Env.new()}, Nil{}) == De.Head.go(rest, Some{head.env0()}, Nil{}) : Maybe<&2, De.Head>}:
  {==}

def head.go.consts18(+rest: List<&2, De.Raw>) ->
  {De.Head.go(Consts.raws(Ks.KS(), 18, rest), Some{head.env0()}, Nil{}) ==
   De.Head.go(rest, Some{Env.with_consts(head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))}, Nil{}) : Maybe<&2, De.Head>}:
  +e18 : {U.U(18n) == 18 : U32} = {==}
  %e18 :
    {De.Head.go(Consts.raws(Ks.KS(), _, rest), Some{head.env0()}, Nil{}) ==
     De.Head.go(rest, Some{Env.with_consts(head.env0(), Tt.Consts.of(Ks.KS(), _, Tr.Tree.none{}))}, Nil{}) : Maybe<&2, De.Head>}
  head.go.consts(Ks.KS(), 18n, head.env0(), Tr.Tree.none{}, Nil{}, rest, {==}, {==}, {==}, free.none(Sx.Const, K.len(U32, Ks.KS()), 18n))

def head.go.plain(+rest: List<&2, De.Raw>) ->
  {De.Head.go(Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(rest))), Some{De.Env.new()}, Nil{}) == De.Head.go(rest, Some{Env0()}, Nil{}) : Maybe<&2, De.Head>}:
  Equal.trans(Maybe<&2, De.Head>,
    De.Head.go(Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(rest))), Some{De.Env.new()}, Nil{}),
    De.Head.go(Consts.raws(Ks.KS(), 18, Globals.raws(rest)), Some{head.env0()}, Nil{}),
    De.Head.go(rest, Some{Env0()}, Nil{}),
    head.go.prefix.plain(Consts.raws(Ks.KS(), 18, Globals.raws(rest))),
    Equal.trans(Maybe<&2, De.Head>,
      De.Head.go(Consts.raws(Ks.KS(), 18, Globals.raws(rest)), Some{head.env0()}, Nil{}),
      De.Head.go(Globals.raws(rest), Some{Env.with_consts(head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))}, Nil{}),
      De.Head.go(rest, Some{Env0()}, Nil{}),
      head.go.consts18(Globals.raws(rest)),
      head.go.globals(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Nil{}, rest)))

def head.go.all(+rest: List<&2, De.Raw>) ->
  {De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(rest)))}, Some{De.Env.new()}, Nil{}) == De.Head.go(rest, Some{Env0()}, Nil{}) : Maybe<&2, De.Head>}:
  head.go.plain(rest)

# The machine shader's words and raws
# -----------------------------------

def HeadOut() -> Sh.Out:
  Sh.Globals.put(Sh.Consts.put(Ks.KS(), 18, Sh.Head.put(Sh.Out{120, Nil{}})))

def Shader.out(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> Sh.Out:
  Sh.Main.put(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), HeadOut())

def Shader.raws(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> List<&2, De.Raw>:
  Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}))))

def words.unfold(-u: Unit) -> {Ma.Machine.words() == Sh.Shader.words(Ma.Machine.shader()) : List<&2, U32>}:
  {==}

def shader.words.open(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Sh.Shader.words(Sh.Shader{n, a, t, b, c}) == Sh.Shader.put(n, a, t, b, c, Tt.Shader.ks(Sh.Shader{n, a, t, b, c})) : List<&2, U32>}:
  {==}

def shader.put.open(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Sh.Shader.put(Ma.Vars.count(), a, t, b, c, Ks.KS()) == Sh.Out.words(Shader.out(a, t, b, c)) : List<&2, U32>}:
  {==}

def machine.words.eq() -> {Ma.Machine.words() == Sh.Out.words(Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))) : List<&2, U32>}:
  +a = Ks.A(Ma.Machine.shader())
  +t = Ks.T(Ma.Machine.shader())
  +z = Ks.Z(Ma.Machine.shader())
  +s : Sh.Shader = Sh.Shader{Ma.Vars.count(), a, t, Ma.Turn(), z}
  Equal.trans(List<&2, U32>, Ma.Machine.words(), Sh.Shader.words(Ma.Machine.shader()), Sh.Out.words(Shader.out(a, t, Ma.Turn(), z)),
    words.unfold(Unit{}),
    Equal.trans(List<&2, U32>, Sh.Shader.words(Ma.Machine.shader()), Sh.Shader.words(s), Sh.Out.words(Shader.out(a, t, Ma.Turn(), z)),
      Equal.cong(Sh.Shader, List<&2, U32>, x => Sh.Shader.words(x), Ma.Machine.shader(), s, Ks.shader.parts()),
      Equal.trans(List<&2, U32>, Sh.Shader.words(s), Sh.Shader.put(Ma.Vars.count(), a, t, Ma.Turn(), z, Tt.Shader.ks(s)),
        Sh.Out.words(Shader.out(a, t, Ma.Turn(), z)),
        shader.words.open(Ma.Vars.count(), a, t, Ma.Turn(), z),
        Equal.trans(List<&2, U32>, Sh.Shader.put(Ma.Vars.count(), a, t, Ma.Turn(), z, Tt.Shader.ks(s)),
          Sh.Shader.put(Ma.Vars.count(), a, t, Ma.Turn(), z, Ks.KS()),
          Sh.Out.words(Shader.out(a, t, Ma.Turn(), z)),
          Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Shader.put(Ma.Vars.count(), a, t, Ma.Turn(), z, ks),
            Tt.Shader.ks(s), Ks.KS(),
            Equal.trans(List<&2, U32>, Tt.Shader.ks(s), Tt.Shader.ks(Ma.Machine.shader()), Ks.KS(),
              Equal.cong(Sh.Shader, List<&2, U32>, x => Tt.Shader.ks(x), s, Ma.Machine.shader(), Equal.sym(Sh.Shader, Ma.Machine.shader(), s, Ks.shader.parts())),
              Ks.shader.ks())),
          shader.put.open(a, t, Ma.Turn(), z)))))

def and.both(a: Bool, +b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  K.and.i(a, b, ea, eb)

def mul2(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      2n+mul2(p)

def sw.ok.seq(c: Sh.Code, +k: Sh.Code, +hc: {SwOk(c) == True{} : Bool}, +hk: {SwOk(k) == True{} : Bool}) -> {SwOk(Ks.Seq(c, k)) == True{} : Bool}:
  match c hc:
    case Sh.Code.end{} _:
      hk
    case Sh.Code.set{_, _, d} hd:
      sw.ok.seq(d, k, hd, hk)
    case Sh.Code.put{_, _, _, d} hd:
      sw.ok.seq(d, k, hd, hk)
    case Sh.Code.if{_, +a, +b, +d} +hi:
      +hbd = K.and.r(SwOk(a), Bool.and(SwOk(b), SwOk(d)), hi)
      K.and.i(SwOk(a), Bool.and(SwOk(b), SwOk(Ks.Seq(d, k))), K.and.l(SwOk(a), Bool.and(SwOk(b), SwOk(d)), hi),
        K.and.i(SwOk(b), SwOk(Ks.Seq(d, k)), K.and.l(SwOk(b), SwOk(d), hbd), sw.ok.seq(d, k, K.and.r(SwOk(b), SwOk(d), hbd), hk)))
    case Sh.Code.switch{_, +cs, +d} +hs:
      +hcd = K.and.r(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(d)), hs)
      K.and.i(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(Ks.Seq(d, k))),
        K.and.l(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(d)), hs),
        K.and.i(SwOk(cs), SwOk(Ks.Seq(d, k)), K.and.l(SwOk(cs), SwOk(d), hcd), sw.ok.seq(d, k, K.and.r(SwOk(cs), SwOk(d), hcd), hk)))
    case Sh.Code.case{+a, +cs} +hc0:
      K.and.i(SwOk(a), SwOk(Ks.Seq(cs, k)), K.and.l(SwOk(a), SwOk(cs), hc0), sw.ok.seq(cs, k, K.and.r(SwOk(a), SwOk(cs), hc0), hk))

def sw.ok.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>, +hx: {SwOk(Ma.Ops.cases(xs)) == True{} : Bool}, +hy: {SwOk(Ma.Ops.cases(ys)) == True{} : Bool}) ->
  {SwOk(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys))) == True{} : Bool}:
  match xs hx:
    case Nil{} _:
      hy
    case Con{+x, +rest} +h0:
      K.and.i(SwOk(Ma.Op.code(x)), SwOk(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys))),
        K.and.l(SwOk(Ma.Op.code(x)), SwOk(Ma.Ops.cases(rest)), h0),
        sw.ok.cases.app(rest, ys, K.and.r(SwOk(Ma.Op.code(x)), SwOk(Ma.Ops.cases(rest)), h0), hy))

def cases.len.ops(xs: List<&2, Ma.Op>, +i: U32, +m: U32) -> {K.len(U32, Sh.Cases.words(Ma.Ops.cases(xs), i, m)) == mul2(K.len(Ma.Op, xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 2n+z, K.len(U32, Sh.Cases.words(Ma.Ops.cases(rest), U32.inc(i), m)), mul2(K.len(Ma.Op, rest)), cases.len.ops(rest, U32.inc(i), m))

def ops.all.len() -> {K.len(Ma.Op, Ma.Ops.all()) == 71n : Nat}:
  {==}

def sw.ok.all() -> {SwOk(Ma.Ops.cases(Ma.Ops.all())) == True{} : Bool}:
  %Equal.sym(List<&2, Ma.Op>, Ma.Ops.all(), List.append(&2, Ma.Op, Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))), Ks.ops.split()) :
    {SwOk(Ma.Ops.cases(_)) == True{} : Bool}
  sw.ok.cases.app(Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())), {==},
    sw.ok.cases.app(Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()), {==},
      sw.ok.cases.app(Ks.Ops3(), Ks.Ops4(), {==}, {==})))

def sw.ok.b() -> {SwOk(Ma.Turn()) == True{} : Bool}:
  +e1 = Equal.trans(Nat, K.len(U32, Sh.Cases.words(Ma.Ops.cases(Ma.Ops.all()), 0, 0)), mul2(K.len(Ma.Op, Ma.Ops.all())), 142n,
    cases.len.ops(Ma.Ops.all(), 0, 0), Equal.cong(Nat, Nat, z => mul2(z), K.len(Ma.Op, Ma.Ops.all()), 71n, ops.all.len()))
  +hlen : {Nat.is_eq(K.len(U32, Sh.Cases.words(Ma.Ops.cases(Ma.Ops.all()), 0, 0)), 142n) == True{} : Bool} =
    (%Equal.sym(Nat, K.len(U32, Sh.Cases.words(Ma.Ops.cases(Ma.Ops.all()), 0, 0)), 142n, e1) : {Nat.is_eq(_, 142n) == True{} : Bool}; {==})
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {SwOk(_) == True{} : Bool}
  sw.ok.seq(Ks.Turn.head(), Ks.Turn.sw(), {==},
    K.and.i(Nat.is_eq(K.len(U32, Sh.Cases.words(Ma.Ops.cases(Ma.Ops.all()), 0, 0)), 142n), Bool.and(SwOk(Ma.Ops.cases(Ma.Ops.all())), SwOk(Ma.Tested(Ks.Turn.tail()))),
      hlen, K.and.i(SwOk(Ma.Ops.cases(Ma.Ops.all())), SwOk(Ma.Tested(Ks.Turn.tail())), sw.ok.all(), {==})))

def head.out.ok() -> Out.ok(HeadOut(), 120, r => Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(r)))):
  h1 = head.parses(Sh.Out{120, Nil{}}, 120, r => r, ({==}, parses.nil()))
  h2 = consts.parses(Ks.KS(), 18, Sh.Head.put(Sh.Out{120, Nil{}}), 120, r => Head.raws(r), h1)
  globals.parses(Sh.Consts.put(Ks.KS(), 18, Sh.Head.put(Sh.Out{120, Nil{}})), 120, r => Head.raws(Consts.raws(Ks.KS(), 18, r)), h2)

def shader.out.ok(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +swa: {SwOk(a) == True{} : Bool}, +swb: {SwOk(b) == True{} : Bool}, +swc: {SwOk(c) == True{} : Bool}) ->
  Out.ok(Shader.out(a, t, b, c), Shader.end(a, t, b, c, 120),
    r => Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, r))))):
  main.parses(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), HeadOut(), 120,
    r => Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(r))), swa, swb, swc, head.out.ok())

def shader.raws.eq(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +swa: {SwOk(a) == True{} : Bool}, +swb: {SwOk(b) == True{} : Bool}, +swc: {SwOk(c) == True{} : Bool}) ->
  {De.Module.raws(List.reverse(&2, U32, Out.ws(Shader.out(a, t, b, c)))) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Shader.raws(a, t, b, c)}} : Maybe<&2, List<&2, De.Raw>>}:
  p = out.parses(Shader.out(a, t, b, c), Shader.end(a, t, b, c, 120),
    r => Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, r)))),
    shader.out.ok(a, t, b, c, swa, swb, swc))
  Equal.trans(Maybe<&2, List<&2, De.Raw>>,
    De.Raws.go(List.reverse(&2, U32, Out.ws(Shader.out(a, t, b, c))), 0n, 0, Nil{}),
    De.Raw.con(Sx.Opc.of(0), Nil{}, Raws.after(List.reverse(&2, U32, Out.ws(Shader.out(a, t, b, c))))),
    Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Shader.raws(a, t, b, c)}},
    raws.go.zero(List.reverse(&2, U32, Out.ws(Shader.out(a, t, b, c))), 0, Nil{}),
    Equal.cong(Maybe<&2, List<&2, De.Raw>>, Maybe<&2, List<&2, De.Raw>>, m => De.Raw.con(Some{Sx.Opc.Nop{}}, Nil{}, m),
      Raws.after(List.reverse(&2, U32, Out.ws(Shader.out(a, t, b, c)))),
      Some{Shader.raws(a, t, b, c)}, p(Nil{})(Nil{})({==})))

def machine.out.ok() -> Out.ok(Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader())),
  Shader.end(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), 120),
  r => Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(Main.raws(Ma.Vars.count(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), Ks.Ids0(), 120, r))))):
  shader.out.ok(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), {==}, sw.ok.b(), {==})

def machine.raws() -> {De.Module.raws(List.reverse(&2, U32, Out.ws(Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))))) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Shader.raws(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))}} : Maybe<&2, List<&2, De.Raw>>}:
  shader.raws.eq(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), {==}, sw.ok.b(), {==})
