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

def u32.add3(+l: U32) -> {U32.add(U32.inc(l), 2) == U32.add(l, 3) : U32}:
  Equal.trans(U32, U32.add(U32.inc(l), 2), U32.inc(U32.add(l, 2)), U32.add(l, 3),
    u32.add.inc.l(l, 2), Equal.sym(U32, U32.add(l, 3), U32.inc(U32.add(l, 2)), u32.add.inc(l, 2)))

def u32.add4.loop(+h: U32) -> {U32.add(U32.inc(h), 3) == U32.add(h, 4) : U32}:
  Equal.trans(U32, U32.add(U32.inc(h), 3), U32.inc(U32.add(h, 3)), U32.add(h, 4),
    u32.add.inc.l(h, 3), Equal.sym(U32, U32.add(h, 4), U32.inc(U32.add(h, 3)), u32.add.inc(h, 3)))

def cases.count.add(cs: Sh.Code, +n: U32) -> {U32.add(n, Sh.Cases.count(cs)) == Tt.Cases.count(cs, n) : U32}:
  match cs:
    case Sh.Code.case{_, +rest}:
      Equal.trans(U32, U32.add(n, U32.inc(Sh.Cases.count(rest))), U32.add(U32.inc(n), Sh.Cases.count(rest)), Tt.Cases.count(rest, U32.inc(n)),
        Equal.trans(U32, U32.add(n, U32.inc(Sh.Cases.count(rest))), U32.inc(U32.add(n, Sh.Cases.count(rest))), U32.add(U32.inc(n), Sh.Cases.count(rest)),
          u32.add.inc(n, Sh.Cases.count(rest)),
          Equal.sym(U32, U32.add(U32.inc(n), Sh.Cases.count(rest)), U32.inc(U32.add(n, Sh.Cases.count(rest))), u32.add.inc.l(n, Sh.Cases.count(rest)))),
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

def GoodHdr(+op: U32, +opc: Sx.Opc, +n: Nat) -> Data:
  +hdr = Hdr(op, n)
  K.P2({U32.is_eq(De.U32.shr16(hdr), 0) == False{} : Bool},
    K.P2({U32.to_nat(U32.sub(De.U32.shr16(hdr), 1)) == n : Nat},
      K.P2({U32.and(hdr, 65535) == op : U32}, {Sx.Opc.of(op) == Some{opc} : Maybe<&2, Sx.Opc>})))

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

def raws.after.ins(+op: U32, +opc: Sx.Opc, +xs: List<&2, U32>, +tail: List<&2, U32>, +rs: List<&2, De.Raw>,
  gh: GoodHdr(op, opc, K.len(U32, xs)), h: {Raws.after(tail) == Some{rs} : Maybe<&2, List<&2, De.Raw>>}) ->
  {Raws.after(Con{Hdr(op, K.len(U32, xs)), K.app(U32, xs, tail)}) == Some{Con{De.Raw{opc, xs}, rs}} : Maybe<&2, List<&2, De.Raw>>}:
  match gh:
    case (e1, (e2, (e3, e4))):
      +hdr = Hdr(op, K.len(U32, xs))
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

def parses.ins(+n: U32, +ws: List<&2, U32>, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +op: U32, +opc: Sx.Opc, +xs: List<&2, U32>,
  +gh: GoodHdr(op, opc, K.len(U32, xs)), p: Parses(ws, out)) ->
  Parses(Sh.Words.push(xs, Con{Hdr(op, K.len(U32, xs)), ws}), m => out(Con{De.Raw{opc, xs}, m})):
  +tail => +more => h =>
    %Equal.sym(List<&2, U32>, K.rev(U32, Sh.Words.push(xs, Con{Hdr(op, K.len(U32, xs)), ws}), tail), K.rev(U32, ws, Con{Hdr(op, K.len(U32, xs)), K.app(U32, xs, tail)}),
      rev.push(xs, Con{Hdr(op, K.len(U32, xs)), ws}, tail)) :
      {Raws.after(_) == Some{out(Con{De.Raw{opc, xs}, more})} : Maybe<&2, List<&2, De.Raw>>}
    p(Con{Hdr(op, K.len(U32, xs)), K.app(U32, xs, tail)})(Con{De.Raw{opc, xs}, more})(raws.after.ins(op, opc, xs, tail, more, gh, h))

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
  k: @+r: U32 -> @+o: Sh.Out -> @+er: {r == id : U32} -> @ho: Out.ok(o, n, out) -> Val.ok(f(r)(o), id2, n2, out2)) ->
  Val.ok(Sh.Val.then(v, f), id2, n2, out2):
  match v h:
    case Sh.Val{+r, +o} Tuple{er, ho}:
      k(r)(o)(er)(ho)

def val.out(v: Sh.Val, -f: U32 -> Sh.Out -> Sh.Out, +id: U32, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +n2: U32, -out2: List<&2, De.Raw> -> List<&2, De.Raw>, h: Val.ok(v, id, n, out),
  k: @+r: U32 -> @+o: Sh.Out -> @+er: {r == id : U32} -> @ho: Out.ok(o, n, out) -> Out.ok(f(r)(o), n2, out2)) ->
  Out.ok(Sh.Val.out(v, f), n2, out2):
  match v h:
    case Sh.Val{+r, +o} Tuple{er, ho}:
      k(r)(o)(er)(ho)

def out.ins(o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +op: U32, +opc: Sx.Opc, +xs: List<&2, U32>,
  +gh: GoodHdr(op, opc, K.len(U32, xs)), h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Out.ins(o, op, xs), n, m => out(Con{De.Raw{opc, xs}, m})):
  match o h:
    case Sh.Out{+n0, +ws} Tuple{en, p}:
      (en, parses.ins(n0, ws, out, op, opc, xs, gh, p))

def out.new(o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Val.ok(Sh.Out.new(o), n, U32.inc(n), out):
  match o h:
    case Sh.Out{+n0, +ws} Tuple{+en, p}:
      (en, (Equal.cong(U32, U32, x => U32.inc(x), n0, n, en), p))

def out.skip(o: Sh.Out, +n: U32, +k: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Out.skip(o, k), U32.add(n, k), out):
  match o h:
    case Sh.Out{+n0, +ws} Tuple{en, p}:
      (Equal.cong(U32, U32, x => U32.add(x, k), n0, n, en), p)

def out.val(o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +op: U32, +opc: Sx.Opc, +t: U32, +xs: List<&2, U32>,
  +gh: GoodHdr(op, opc, 2n+K.len(U32, xs)), h: Out.ok(o, n, out)) ->
  Val.ok(Sh.Out.val(o, op, t, xs), n, U32.inc(n), m => out(Con{De.Raw{opc, Con{t, Con{n, xs}}}, m})):
  match o h:
    case Sh.Out{+n0, +ws} Tuple{+en, p}:
      (en, (Equal.cong(U32, U32, x => U32.inc(x), n0, n, en),
        (%en : Parses(Sh.Words.push(Con{t, Con{n0, xs}}, Con{Hdr(op, 2n+K.len(U32, xs)), ws}), m => out(Con{De.Raw{opc, Con{t, Con{_, xs}}}, m}));
         parses.ins(U32.inc(n0), ws, out, op, opc, Con{t, Con{n0, xs}}, gh, p))))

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

def gh.bin(b: Sh.Bin) -> GoodHdr(Sh.Bin.op(b), Tt.Bin.opc(b), 4n):
  match b:
    case Sh.Bin.add{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.sub{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.mul{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.div{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.mod{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.and{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.or{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.xor{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.shl{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.shr{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.eq{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.ne{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.lt{}:
      ({==}, ({==}, ({==}, {==})))
    case Sh.Bin.ge{}:
      ({==}, ({==}, ({==}, {==})))

def bin.parses(t: Bool, +op: U32, +opc: Sx.Opc, +x: U32, +y: U32, +ids: Sh.Ids, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +gh: GoodHdr(op, opc, 4n), h: Out.ok(o, n, out)) ->
  Val.ok(Sh.Bin.put(t, op, x, y, ids, o), Tt.Bin.id(t, n), Tt.Bin.next(t, n), m => out(Bin.raws(t, opc, x, y, ids, n, m))):
  match t:
    case True{}:
      val.bind(Sh.Out.val(o, op, 2, [x, y]), b => o2 => Sh.Out.val(o2, 169, 3, [b, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]),
        n, U32.inc(n), m => out(Con{De.Raw{opc, [2, n, x, y]}, m}),
        U32.inc(n), U32.inc(U32.inc(n)), m => out(Con{De.Raw{opc, [2, n, x, y]}, Con{De.Raw{Sx.Opc.Select{}, [3, U32.inc(n), n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]}, m}}),
        out.val(o, n, out, op, opc, 2, [x, y], gh, h),
        +b => +o2 => +eb => ho2 =>
          (%eb :
            Val.ok(Sh.Out.val(o2, 169, 3, [b, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]), U32.inc(n), U32.inc(U32.inc(n)),
              m => out(Con{De.Raw{opc, [2, n, x, y]}, Con{De.Raw{Sx.Opc.Select{}, [3, U32.inc(n), _, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]}, m}}));
           out.val(o2, U32.inc(n), m => out(Con{De.Raw{opc, [2, n, x, y]}, m}), 169, Sx.Opc.Select{}, 3, [b, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)], ({==}, ({==}, ({==}, {==}))), ho2)))
    case False{}:
      out.val(o, n, out, op, opc, 3, [x, y], gh, h)

def exp.parses(e: Sh.Exp, +ids: Sh.Ids, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Val.ok(Sh.Exp.put(e, ids, o), Tt.Exp.id(e, ids, n), Tt.Exp.next(e, n), m => out(Exp.raws(e, ids, n, m))):
  match e:
    case Sh.Exp.k{_}:
      ({==}, h)
    case Sh.Exp.var{i}:
      out.val(o, n, out, 61, Sx.Opc.Load{}, 3, [Sh.Ids.var(ids, i)], ({==}, ({==}, ({==}, {==}))), h)
    case Sh.Exp.at{+b, +i}:
      +j = Tt.Exp.next(i, n)
      +xi = Tt.Exp.id(i, ids, n)
      -out2 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out(Exp.raws(i, ids, n, Con{Place.raw(b, xi, ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, m}}))
      val.bind(Sh.Exp.put(i, ids, o), x => o2 => Sh.Val.then(Sh.Place.put(b, x, ids, o2), p => o3 => Sh.Out.val(o3, 61, 3, [p, 32])),
        xi, j, m => out(Exp.raws(i, ids, n, m)), U32.inc(j), U32.inc(U32.inc(j)), out2, exp.parses(i, ids, o, n, out, h),
        +x => +o2 => +ex => ho2 =>
          val.bind(Sh.Place.put(b, x, ids, o2), p => o3 => Sh.Out.val(o3, 61, 3, [p, 32]),
            j, U32.inc(j), m => out(Exp.raws(i, ids, n, Con{Place.raw(b, x, ids, j), m})), U32.inc(j), U32.inc(U32.inc(j)), out2,
            out.val(o2, j, m => out(Exp.raws(i, ids, n, m)), 65, Sx.Opc.AccessChain{}, 9, [U32.add(14, b), Sh.Ids.const(ids, 0), x], ({==}, ({==}, ({==}, {==}))), ho2),
            +p => +o3 => +ep => ho3 =>
              (%ex :
                Val.ok(Sh.Out.val(o3, 61, 3, [p, 32]), U32.inc(j), U32.inc(U32.inc(j)),
                  m => out(Exp.raws(i, ids, n, Con{Place.raw(b, _, ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, m}})));
               %ep :
                Val.ok(Sh.Out.val(o3, 61, 3, [p, 32]), U32.inc(j), U32.inc(U32.inc(j)),
                  m => out(Exp.raws(i, ids, n, Con{Place.raw(b, x, ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), _, 32]}, m}})));
               out.val(o3, U32.inc(j), m => out(Exp.raws(i, ids, n, Con{Place.raw(b, x, ids, j), m})), 61, Sx.Opc.Load{}, 3, [p, 32], ({==}, ({==}, ({==}, {==}))), ho3))))
    case Sh.Exp.op{+b, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +xi = Tt.Exp.id(x, ids, n)
      +yi = Tt.Exp.id(y, ids, j)
      +ny = Tt.Exp.next(y, j)
      -out2 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out(Exp.raws(x, ids, n, Exp.raws(y, ids, j, Bin.raws(Sh.Bin.is_test(b), Tt.Bin.opc(b), xi, yi, ids, ny, m))))
      val.bind(Sh.Exp.put(x, ids, o), +ix => o2 => Sh.Val.then(Sh.Exp.put(y, ids, o2), iy => o3 => Sh.Bin.put(Sh.Bin.is_test(b), Sh.Bin.op(b), ix, iy, ids, o3)),
        xi, j, m => out(Exp.raws(x, ids, n, m)), Tt.Bin.id(Sh.Bin.is_test(b), ny), Tt.Bin.next(Sh.Bin.is_test(b), ny), out2, exp.parses(x, ids, o, n, out, h),
        +ix => +o2 => +ex => ho2 =>
          val.bind(Sh.Exp.put(y, ids, o2), iy => o3 => Sh.Bin.put(Sh.Bin.is_test(b), Sh.Bin.op(b), ix, iy, ids, o3),
            yi, ny, m => out(Exp.raws(x, ids, n, Exp.raws(y, ids, j, m))), Tt.Bin.id(Sh.Bin.is_test(b), ny), Tt.Bin.next(Sh.Bin.is_test(b), ny), out2,
            exp.parses(y, ids, o2, j, m => out(Exp.raws(x, ids, n, m)), ho2),
            +iy => +o3 => +ey => ho3 =>
              (%ex :
                Val.ok(Sh.Bin.put(Sh.Bin.is_test(b), Sh.Bin.op(b), ix, iy, ids, o3), Tt.Bin.id(Sh.Bin.is_test(b), ny), Tt.Bin.next(Sh.Bin.is_test(b), ny),
                  m => out(Exp.raws(x, ids, n, Exp.raws(y, ids, j, Bin.raws(Sh.Bin.is_test(b), Tt.Bin.opc(b), _, yi, ids, ny, m)))));
               %ey :
                Val.ok(Sh.Bin.put(Sh.Bin.is_test(b), Sh.Bin.op(b), ix, iy, ids, o3), Tt.Bin.id(Sh.Bin.is_test(b), ny), Tt.Bin.next(Sh.Bin.is_test(b), ny),
                  m => out(Exp.raws(x, ids, n, Exp.raws(y, ids, j, Bin.raws(Sh.Bin.is_test(b), Tt.Bin.opc(b), ix, _, ids, ny, m)))));
               bin.parses(Sh.Bin.is_test(b), Sh.Bin.op(b), Tt.Bin.opc(b), ix, iy, ids, o3, ny, m => out(Exp.raws(x, ids, n, Exp.raws(y, ids, j, m))), gh.bin(b), ho3))))
    case Sh.Exp.ones{+x}:
      +j = Tt.Exp.next(x, n)
      +xi = Tt.Exp.id(x, ids, n)
      val.bind(Sh.Exp.put(x, ids, o), ix => o2 => Sh.Out.val(o2, 205, 3, [ix]),
        xi, j, m => out(Exp.raws(x, ids, n, m)), j, U32.inc(j), m => out(Exp.raws(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, j, xi]}, m})),
        exp.parses(x, ids, o, n, out, h),
        +ix => +o2 => +ex => ho2 =>
          (%ex :
            Val.ok(Sh.Out.val(o2, 205, 3, [ix]), j, U32.inc(j), m => out(Exp.raws(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, j, _]}, m})));
           out.val(o2, j, m => out(Exp.raws(x, ids, n, m)), 205, Sx.Opc.BitCount{}, 3, [ix], ({==}, ({==}, ({==}, {==}))), ho2)))
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +ci = Tt.Exp.id(c, ids, n)
      +nx = Tt.Exp.next(x, U32.inc(t))
      +xi = Tt.Exp.id(x, ids, U32.inc(t))
      +ny = Tt.Exp.next(y, nx)
      +yi = Tt.Exp.id(y, ids, nx)
      -out2 : List<&2, De.Raw> -> List<&2, De.Raw> = m => out(Exp.raws(c, ids, n, Con{Test.raw(ci, ids, t), Exp.raws(x, ids, U32.inc(t), Exp.raws(y, ids, nx, Con{De.Raw{Sx.Opc.Select{}, [3, ny, t, xi, yi]}, m}))}))
      val.bind(Sh.Exp.put(c, ids, o), ic => o2 => Sh.Val.then(Sh.Test.put(ic, ids, o2), +it => o3 => Sh.Val.then(Sh.Exp.put(x, ids, o3), +ix => o4 => Sh.Val.then(Sh.Exp.put(y, ids, o4), iy => o5 => Sh.Out.val(o5, 169, 3, [it, ix, iy])))),
        ci, t, m => out(Exp.raws(c, ids, n, m)), ny, U32.inc(ny), out2, exp.parses(c, ids, o, n, out, h),
        +ic => +o2 => +ec => ho2 =>
          val.bind(Sh.Test.put(ic, ids, o2), +it => o3 => Sh.Val.then(Sh.Exp.put(x, ids, o3), +ix => o4 => Sh.Val.then(Sh.Exp.put(y, ids, o4), iy => o5 => Sh.Out.val(o5, 169, 3, [it, ix, iy]))),
            t, U32.inc(t), m => out(Exp.raws(c, ids, n, Con{Test.raw(ic, ids, t), m})), ny, U32.inc(ny), out2,
            out.val(o2, t, m => out(Exp.raws(c, ids, n, m)), 171, Sx.Opc.INotEqual{}, 2, [ic, Sh.Ids.const(ids, 0)], ({==}, ({==}, ({==}, {==}))), ho2),
            +it => +o3 => +et => ho3 =>
              val.bind(Sh.Exp.put(x, ids, o3), +ix => o4 => Sh.Val.then(Sh.Exp.put(y, ids, o4), iy => o5 => Sh.Out.val(o5, 169, 3, [it, ix, iy])),
                xi, nx, m => out(Exp.raws(c, ids, n, Con{Test.raw(ic, ids, t), Exp.raws(x, ids, U32.inc(t), m)})), ny, U32.inc(ny), out2,
                exp.parses(x, ids, o3, U32.inc(t), m => out(Exp.raws(c, ids, n, Con{Test.raw(ic, ids, t), m})), ho3),
                +ix => +o4 => +ex => ho4 =>
                  val.bind(Sh.Exp.put(y, ids, o4), iy => o5 => Sh.Out.val(o5, 169, 3, [it, ix, iy]),
                    yi, ny, m => out(Exp.raws(c, ids, n, Con{Test.raw(ic, ids, t), Exp.raws(x, ids, U32.inc(t), Exp.raws(y, ids, nx, m))})), ny, U32.inc(ny), out2,
                    exp.parses(y, ids, o4, nx, m => out(Exp.raws(c, ids, n, Con{Test.raw(ic, ids, t), Exp.raws(x, ids, U32.inc(t), m)})), ho4),
                    +iy => +o5 => +ey => ho5 =>
                      (%ec :
                        Val.ok(Sh.Out.val(o5, 169, 3, [it, ix, iy]), ny, U32.inc(ny),
                          m => out(Exp.raws(c, ids, n, Con{Test.raw(_, ids, t), Exp.raws(x, ids, U32.inc(t), Exp.raws(y, ids, nx, Con{De.Raw{Sx.Opc.Select{}, [3, ny, t, xi, yi]}, m}))})));
                       %et :
                        Val.ok(Sh.Out.val(o5, 169, 3, [it, ix, iy]), ny, U32.inc(ny),
                          m => out(Exp.raws(c, ids, n, Con{Test.raw(ic, ids, t), Exp.raws(x, ids, U32.inc(t), Exp.raws(y, ids, nx, Con{De.Raw{Sx.Opc.Select{}, [3, ny, _, xi, yi]}, m}))})));
                       %ex :
                        Val.ok(Sh.Out.val(o5, 169, 3, [it, ix, iy]), ny, U32.inc(ny),
                          m => out(Exp.raws(c, ids, n, Con{Test.raw(ic, ids, t), Exp.raws(x, ids, U32.inc(t), Exp.raws(y, ids, nx, Con{De.Raw{Sx.Opc.Select{}, [3, ny, it, _, yi]}, m}))})));
                       %ey :
                        Val.ok(Sh.Out.val(o5, 169, 3, [it, ix, iy]), ny, U32.inc(ny),
                          m => out(Exp.raws(c, ids, n, Con{Test.raw(ic, ids, t), Exp.raws(x, ids, U32.inc(t), Exp.raws(y, ids, nx, Con{De.Raw{Sx.Opc.Select{}, [3, ny, it, ix, _]}, m}))})));
                       out.val(o5, ny, m => out(Exp.raws(c, ids, n, Con{Test.raw(ic, ids, t), Exp.raws(x, ids, U32.inc(t), Exp.raws(y, ids, nx, m))})),
                         169, Sx.Opc.Select{}, 3, [it, ix, iy], ({==}, ({==}, ({==}, {==}))), ho5))))))
    case Sh.Exp.lane{}:
      val.bind(Sh.Out.val(o, 61, 4, [12]), v => o2 => Sh.Out.val(o2, 81, 3, [v, 0]),
        n, U32.inc(n), m => out(Con{De.Raw{Sx.Opc.Load{}, [4, n, 12]}, m}),
        U32.inc(n), U32.inc(U32.inc(n)), m => out(Con{De.Raw{Sx.Opc.Load{}, [4, n, 12]}, Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, U32.inc(n), n, 0]}, m}}),
        out.val(o, n, out, 61, Sx.Opc.Load{}, 4, [12], ({==}, ({==}, ({==}, {==}))), h),
        +v => +o2 => +ev => ho2 =>
          (%ev :
            Val.ok(Sh.Out.val(o2, 81, 3, [v, 0]), U32.inc(n), U32.inc(U32.inc(n)),
              m => out(Con{De.Raw{Sx.Opc.Load{}, [4, n, 12]}, Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, U32.inc(n), _, 0]}, m}}));
           out.val(o2, U32.inc(n), m => out(Con{De.Raw{Sx.Opc.Load{}, [4, n, 12]}, m}), 81, Sx.Opc.CompositeExtract{}, 3, [v, 0], ({==}, ({==}, ({==}, {==}))), ho2)))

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
  ho1 : Out.ok(o1, U32.add(l, 3), out) = out.eq(o1, U32.add(U32.inc(l), 2), U32.add(l, 3), out, u32.add3(l), out.skip(o, U32.inc(l), 2, out, h))
  val.out(Sh.Test.put(x, ids, o1), b => o2 => Sh.Label.put(Sh.Out.ins(Sh.Out.ins(o2, 247, [l, 0]), 250, [b, U32.add(l, 1), U32.add(l, 2)]), U32.add(l, 1)),
    U32.add(l, 3), U32.inc(U32.add(l, 3)), r => out(Con{Test.raw(x, ids, U32.add(l, 3)), r}),
    U32.add(l, 4), r => out(Con{Test.raw(x, ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
      Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, r}}}}),
    out.val(o1, U32.add(l, 3), out, 171, Sx.Opc.INotEqual{}, 2, [x, Sh.Ids.const(ids, 0)], ({==}, ({==}, ({==}, {==}))), ho1),
    +b => +o2 => +eb => ho2 =>
      ho2a : Out.ok(o2, U32.add(l, 4), r => out(Con{Test.raw(x, ids, U32.add(l, 3)), r})) =
        out.eq(o2, U32.inc(U32.add(l, 3)), U32.add(l, 4), r => out(Con{Test.raw(x, ids, U32.add(l, 3)), r}),
          Equal.sym(U32, U32.add(l, 4), U32.inc(U32.add(l, 3)), u32.add.inc(l, 3)), ho2)
      +o3 = Sh.Out.ins(o2, 247, [l, 0])
      ho3 = out.ins(o2, U32.add(l, 4), r => out(Con{Test.raw(x, ids, U32.add(l, 3)), r}), 247, Sx.Opc.SelectionMerge{}, [l, 0], ({==}, ({==}, ({==}, {==}))), ho2a)
      +o4 = Sh.Out.ins(o3, 250, [b, U32.add(l, 1), U32.add(l, 2)])
      ho4 = out.ins(o3, U32.add(l, 4), r => out(Con{Test.raw(x, ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, r}}),
        250, Sx.Opc.BranchConditional{}, [b, U32.add(l, 1), U32.add(l, 2)], ({==}, ({==}, ({==}, {==}))), ho3)
      (%eb :
        Out.ok(Sh.Label.put(o4, U32.add(l, 1)), U32.add(l, 4),
          r => out(Con{Test.raw(x, ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [_, U32.add(l, 1), U32.add(l, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, r}}}}));
       out.ins(o4, U32.add(l, 4),
        r => out(Con{Test.raw(x, ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [b, U32.add(l, 1), U32.add(l, 2)]}, r}}}),
        248, Sx.Opc.Label{}, [U32.add(l, 1)], ({==}, ({==}, ({==}, {==}))), ho4)))

def code.parses(c: Sh.Code, +ids: Sh.Ids, +m: U32, +i: U32, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +sw: {SwOk(c) == True{} : Bool}, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Code.out(c, ids, m, i, o), Tt.Code.next(c, n), r => out(Code.raws(c, ids, n, m, i, r))):
  match c sw:
    case Sh.Code.end{} _:
      h
    case Sh.Code.set{+v, +e, +d} swd:
      +ne = Tt.Exp.next(e, n)
      +xe = Tt.Exp.id(e, ids, n)
      +o_in = Sh.Val.out(Sh.Exp.put(e, ids, o), x => o2 => Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x]))
      h_in : Out.ok(o_in, ne, r => out(Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), xe]}, r}))) =
        val.out(Sh.Exp.put(e, ids, o), x => o2 => Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x]),
          xe, ne, r => out(Exp.raws(e, ids, n, r)), ne, r => out(Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), xe]}, r})),
          exp.parses(e, ids, o, n, out, h),
          +x => +o2 => +ex => ho2 =>
            (%ex : Out.ok(Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x]), ne, r => out(Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), _]}, r})));
             out.ins(o2, ne, r => out(Exp.raws(e, ids, n, r)), 62, Sx.Opc.Store{}, [Sh.Ids.var(ids, v), x], ({==}, ({==}, ({==}, {==}))), ho2)))
      code.parses(d, ids, m, i, o_in, ne, r => out(Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), xe]}, r})), swd, h_in)
    case Sh.Code.put{+b, +at, +e, +d} swd:
      +j = Tt.Exp.next(at, n)
      +xa = Tt.Exp.id(at, ids, n)
      +p0 = Tt.Exp.next(e, j)
      +xe = Tt.Exp.id(e, ids, j)
      +o_in = Sh.Val.out(Sh.Exp.put(at, ids, o), +x => o2 => Sh.Val.out(Sh.Exp.put(e, ids, o2), +y => o3 => Sh.Val.out(Sh.Place.put(b, x, ids, o3), p => o4 => Sh.Out.ins(o4, 62, [p, y, 32]))))
      -out_in : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Exp.raws(at, ids, n, Exp.raws(e, ids, j, Con{Place.raw(b, xa, ids, p0), Con{De.Raw{Sx.Opc.Store{}, [p0, xe, 32]}, r}})))
      h_in : Out.ok(o_in, U32.inc(p0), out_in) =
        val.out(Sh.Exp.put(at, ids, o), +x => o2 => Sh.Val.out(Sh.Exp.put(e, ids, o2), +y => o3 => Sh.Val.out(Sh.Place.put(b, x, ids, o3), p => o4 => Sh.Out.ins(o4, 62, [p, y, 32]))),
          xa, j, r => out(Exp.raws(at, ids, n, r)), U32.inc(p0), out_in, exp.parses(at, ids, o, n, out, h),
          +x => +o2 => +ex => ho2 =>
            val.out(Sh.Exp.put(e, ids, o2), +y => o3 => Sh.Val.out(Sh.Place.put(b, x, ids, o3), p => o4 => Sh.Out.ins(o4, 62, [p, y, 32])),
              xe, p0, r => out(Exp.raws(at, ids, n, Exp.raws(e, ids, j, r))), U32.inc(p0), out_in, exp.parses(e, ids, o2, j, r => out(Exp.raws(at, ids, n, r)), ho2),
              +y => +o3 => +ey => ho3 =>
                val.out(Sh.Place.put(b, x, ids, o3), p => o4 => Sh.Out.ins(o4, 62, [p, y, 32]),
                  p0, U32.inc(p0), r => out(Exp.raws(at, ids, n, Exp.raws(e, ids, j, Con{Place.raw(b, x, ids, p0), r}))), U32.inc(p0), out_in,
                  out.val(o3, p0, r => out(Exp.raws(at, ids, n, Exp.raws(e, ids, j, r))), 65, Sx.Opc.AccessChain{}, 9, [U32.add(14, b), Sh.Ids.const(ids, 0), x], ({==}, ({==}, ({==}, {==}))), ho3),
                  +p => +o4 => +ep => ho4 =>
                    (%ex : Out.ok(Sh.Out.ins(o4, 62, [p, y, 32]), U32.inc(p0), r => out(Exp.raws(at, ids, n, Exp.raws(e, ids, j, Con{Place.raw(b, _, ids, p0), Con{De.Raw{Sx.Opc.Store{}, [p0, xe, 32]}, r}}))));
                     %ey : Out.ok(Sh.Out.ins(o4, 62, [p, y, 32]), U32.inc(p0), r => out(Exp.raws(at, ids, n, Exp.raws(e, ids, j, Con{Place.raw(b, x, ids, p0), Con{De.Raw{Sx.Opc.Store{}, [p0, _, 32]}, r}}))));
                     %ep : Out.ok(Sh.Out.ins(o4, 62, [p, y, 32]), U32.inc(p0), r => out(Exp.raws(at, ids, n, Exp.raws(e, ids, j, Con{Place.raw(b, x, ids, p0), Con{De.Raw{Sx.Opc.Store{}, [_, y, 32]}, r}}))));
                     out.ins(o4, U32.inc(p0), r => out(Exp.raws(at, ids, n, Exp.raws(e, ids, j, Con{Place.raw(b, x, ids, p0), r}))), 62, Sx.Opc.Store{}, [p, y, 32], ({==}, ({==}, ({==}, {==}))), ho4)))))
      code.parses(d, ids, m, i, o_in, U32.inc(p0), out_in, swd, h_in)
    case Sh.Code.if{+t, +a, +b, +d} +swi:
      +swa = K.and.l(SwOk(a), Bool.and(SwOk(b), SwOk(d)), swi)
      +swbd = K.and.r(SwOk(a), Bool.and(SwOk(b), SwOk(d)), swi)
      +swb = K.and.l(SwOk(b), SwOk(d), swbd)
      +swd = K.and.r(SwOk(b), SwOk(d), swbd)
      +l0 = Tt.Exp.next(t, n)
      +xt = Tt.Exp.id(t, ids, n)
      +na = U32.add(l0, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      -out_fin : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Code.raws(Sh.Code.if{t, a, b, d}, ids, n, m, i, r))
      val.out(Sh.Exp.put(t, ids, o), x => o2 => Sh.Val.out(Sh.Out.new(o2), +l => o3 =>
        Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(b, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(a, ids, m, i, Sh.If.put(l, x, ids, o3)), l), U32.add(l, 2))), l), l))),
        xt, l0, r => out(Exp.raws(t, ids, n, r)), Tt.Code.next(d, nd), out_fin, exp.parses(t, ids, o, n, out, h),
        +x => +o2 => +ex => ho2 =>
          val.out(Sh.Out.new(o2), +l => o3 =>
            Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(b, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(a, ids, m, i, Sh.If.put(l, x, ids, o3)), l), U32.add(l, 2))), l), l)),
            l0, U32.inc(l0), r => out(Exp.raws(t, ids, n, r)), Tt.Code.next(d, nd), out_fin, out.new(o2, l0, r => out(Exp.raws(t, ids, n, r)), ho2),
            +l => +o3 => +el => ho3 =>
              +o4 = Sh.If.put(l, x, ids, o3)
              +o5 = Sh.Code.out(a, ids, m, i, o4)
              +o6 = Sh.Label.put(Sh.Goto.put(o5, l), U32.add(l, 2))
              +o7 = Sh.Code.out(b, ids, m, i, o6)
              +o8 = Sh.Label.put(Sh.Goto.put(o7, l), l)
              (%ex :
                Out.ok(Sh.Code.out(d, ids, m, i, o8), Tt.Code.next(d, nd),
                  r => out(Exp.raws(t, ids, n, Con{Test.raw(_, ids, U32.add(l0, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l0, 0]},
                    Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l0, 3), U32.add(l0, 1), U32.add(l0, 2)]},
                    Con{De.Raw{Sx.Opc.Label{}, [U32.add(l0, 1)]}, Code.raws(a, ids, na, m, i, Con{De.Raw{Sx.Opc.Branch{}, [l0]},
                    Con{De.Raw{Sx.Opc.Label{}, [U32.add(l0, 2)]}, Code.raws(b, ids, nb, m, i, Con{De.Raw{Sx.Opc.Branch{}, [l0]},
                    Con{De.Raw{Sx.Opc.Label{}, [l0]}, Code.raws(d, ids, nd, m, i, r)}})}})}}}})));
               %el :
                Out.ok(Sh.Code.out(d, ids, m, i, o8), Tt.Code.next(d, Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4)))),
                  r => out(Exp.raws(t, ids, n, Con{Test.raw(x, ids, U32.add(_, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [_, 0]},
                    Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(_, 3), U32.add(_, 1), U32.add(_, 2)]},
                    Con{De.Raw{Sx.Opc.Label{}, [U32.add(_, 1)]}, Code.raws(a, ids, U32.add(_, 4), m, i, Con{De.Raw{Sx.Opc.Branch{}, [_]},
                    Con{De.Raw{Sx.Opc.Label{}, [U32.add(_, 2)]}, Code.raws(b, ids, Tt.Code.next(a, U32.add(_, 4)), m, i, Con{De.Raw{Sx.Opc.Branch{}, [_]},
                    Con{De.Raw{Sx.Opc.Label{}, [_]}, Code.raws(d, ids, Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4))), m, i, r)}})}})}}}})));
               +na1 = U32.add(l, 4)
               +nb1 = Tt.Code.next(a, na1)
               +nd1 = Tt.Code.next(b, nb1)
               ho3a : Out.ok(o3, U32.inc(l), r => out(Exp.raws(t, ids, n, r))) =
                 out.eq(o3, U32.inc(l0), U32.inc(l), r => out(Exp.raws(t, ids, n, r)), Equal.cong(U32, U32, z => U32.inc(z), l0, l, Equal.sym(U32, l, l0, el)), ho3)
               ho4 = if.parses(l, x, ids, o3, r => out(Exp.raws(t, ids, n, r)), ho3a)
               -out4 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Exp.raws(t, ids, n, Con{Test.raw(x, ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
                 Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, r}}}}))
               ho5 = code.parses(a, ids, m, i, o4, na1, out4, swa, ho4)
               ho5g = out.ins(o5, nb1, r => out4(Code.raws(a, ids, na1, m, i, r)), 249, Sx.Opc.Branch{}, [l], ({==}, ({==}, ({==}, {==}))), ho5)
               ho6 = out.ins(Sh.Goto.put(o5, l), nb1, r => out4(Code.raws(a, ids, na1, m, i, Con{De.Raw{Sx.Opc.Branch{}, [l]}, r})), 248, Sx.Opc.Label{}, [U32.add(l, 2)], ({==}, ({==}, ({==}, {==}))), ho5g)
               -out6 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out4(Code.raws(a, ids, na1, m, i, Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 2)]}, r}}))
               ho7 = code.parses(b, ids, m, i, o6, nb1, out6, swb, ho6)
               ho7g = out.ins(o7, nd1, r => out6(Code.raws(b, ids, nb1, m, i, r)), 249, Sx.Opc.Branch{}, [l], ({==}, ({==}, ({==}, {==}))), ho7)
               ho8 = out.ins(Sh.Goto.put(o7, l), nd1, r => out6(Code.raws(b, ids, nb1, m, i, Con{De.Raw{Sx.Opc.Branch{}, [l]}, r})), 248, Sx.Opc.Label{}, [l], ({==}, ({==}, ({==}, {==}))), ho7g)
               code.parses(d, ids, m, i, o8, nd1, r => out6(Code.raws(b, ids, nb1, m, i, Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, r}})), swd, ho8))))
    case Sh.Code.switch{+e, +cs, +d} +sws:
      +elen : {K.len(U32, Sh.Cases.words(cs, 0, 0)) == 142n : Nat} = K.eq.nat(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n, K.and.l(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(d)), sws))
      +swcd = K.and.r(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(d)), sws)
      +swcs = K.and.l(SwOk(cs), SwOk(d), swcd)
      +swd = K.and.r(SwOk(cs), SwOk(d), swcd)
      +gh_sw : GoodHdr(251, Sx.Opc.Switch{}, 2n+K.len(U32, Sh.Cases.words(cs, 0, 0))) =
        (%Equal.sym(Nat, K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n, elen) : GoodHdr(251, Sx.Opc.Switch{}, 2n+_); ({==}, ({==}, ({==}, {==}))))
      +l0 = Tt.Exp.next(e, n)
      +xe = Tt.Exp.id(e, ids, n)
      -out_fin : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Code.raws(Sh.Code.switch{e, cs, d}, ids, n, m, i, r))
      val.out(Sh.Exp.put(e, ids, o), +x => o2 => Sh.Val.out(Sh.Out.new(o2), +l => o3 =>
        Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Code.out(cs, ids, l, l, Sh.Out.ins(Sh.Out.ins(Sh.Out.skip(o3, Sh.Cases.count(cs)), 247, [l, 0]), 251, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}})), l))),
        xe, l0, r => out(Exp.raws(e, ids, n, r)), Tt.Code.next(d, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(l0)))), out_fin, exp.parses(e, ids, o, n, out, h),
        +x => +o2 => +ex => ho2 =>
          val.out(Sh.Out.new(o2), +l => o3 =>
            Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Code.out(cs, ids, l, l, Sh.Out.ins(Sh.Out.ins(Sh.Out.skip(o3, Sh.Cases.count(cs)), 247, [l, 0]), 251, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}})), l)),
            l0, U32.inc(l0), r => out(Exp.raws(e, ids, n, r)), Tt.Code.next(d, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(l0)))), out_fin, out.new(o2, l0, r => out(Exp.raws(e, ids, n, r)), ho2),
            +l => +o3 => +el => ho3 =>
              +o4 = Sh.Out.skip(o3, Sh.Cases.count(cs))
              +o5 = Sh.Out.ins(o4, 247, [l, 0])
              +o6 = Sh.Out.ins(o5, 251, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}})
              +o7 = Sh.Code.out(cs, ids, l, l, o6)
              +o8 = Sh.Label.put(o7, l)
              (%ex :
                Out.ok(Sh.Code.out(d, ids, m, i, o8), Tt.Code.next(d, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(l0)))),
                  r => out(Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.SelectionMerge{}, [l0, 0]},
                    Con{De.Raw{Sx.Opc.Switch{}, Con{_, Con{l0, Sh.Cases.words(cs, 0, l0)}}},
                      Code.raws(cs, ids, Tt.Cases.count(cs, U32.inc(l0)), l0, l0, Con{De.Raw{Sx.Opc.Label{}, [l0]}, Code.raws(d, ids, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(l0))), m, i, r)})}})));
               %el :
                Out.ok(Sh.Code.out(d, ids, m, i, o8), Tt.Code.next(d, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_)))),
                  r => out(Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.SelectionMerge{}, [_, 0]},
                    Con{De.Raw{Sx.Opc.Switch{}, Con{x, Con{_, Sh.Cases.words(cs, 0, _)}}},
                      Code.raws(cs, ids, Tt.Cases.count(cs, U32.inc(_)), _, _, Con{De.Raw{Sx.Opc.Label{}, [_]}, Code.raws(d, ids, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_))), m, i, r)})}})));
               +na = Tt.Cases.count(cs, U32.inc(l))
               +nd = Tt.Code.next(cs, na)
               ho3a : Out.ok(o3, U32.inc(l), r => out(Exp.raws(e, ids, n, r))) =
                 out.eq(o3, U32.inc(l0), U32.inc(l), r => out(Exp.raws(e, ids, n, r)), Equal.cong(U32, U32, z => U32.inc(z), l0, l, Equal.sym(U32, l, l0, el)), ho3)
               ho4 : Out.ok(o4, na, r => out(Exp.raws(e, ids, n, r))) =
                 out.eq(o4, U32.add(U32.inc(l), Sh.Cases.count(cs)), na, r => out(Exp.raws(e, ids, n, r)), cases.count.add(cs, U32.inc(l)),
                   out.skip(o3, U32.inc(l), Sh.Cases.count(cs), r => out(Exp.raws(e, ids, n, r)), ho3a))
               ho5 = out.ins(o4, na, r => out(Exp.raws(e, ids, n, r)), 247, Sx.Opc.SelectionMerge{}, [l, 0], ({==}, ({==}, ({==}, {==}))), ho4)
               +gh_swa : GoodHdr(251, Sx.Opc.Switch{}, 2n+K.len(U32, Sh.Cases.words(cs, 0, l))) =
                 (%Equal.sym(Nat, K.len(U32, Sh.Cases.words(cs, 0, l)), K.len(U32, Sh.Cases.words(cs, 0, 0)), cases.words.len(cs, 0, l, 0, 0)) : GoodHdr(251, Sx.Opc.Switch{}, 2n+_); gh_sw)
               ho6 = out.ins(o5, na, r => out(Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, r})),
                 251, Sx.Opc.Switch{}, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}}, gh_swa, ho5)
               -out6 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
                 Con{De.Raw{Sx.Opc.Switch{}, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}}}, r}}))
               ho7 = code.parses(cs, ids, l, l, o6, na, out6, swcs, ho6)
               ho8 = out.ins(o7, nd, r => out6(Code.raws(cs, ids, na, l, l, r)), 248, Sx.Opc.Label{}, [l], ({==}, ({==}, ({==}, {==}))), ho7)
               code.parses(d, ids, m, i, o8, nd, r => out6(Code.raws(cs, ids, na, l, l, Con{De.Raw{Sx.Opc.Label{}, [l]}, r})), swd, ho8))))
    case Sh.Code.case{+a, +cs} +swc:
      +swa = K.and.l(SwOk(a), SwOk(cs), swc)
      +swcs = K.and.r(SwOk(a), SwOk(cs), swc)
      +na = Tt.Code.next(a, n)
      +o1 = Sh.Label.put(o, U32.inc(i))
      ho1 = out.ins(o, n, out, 248, Sx.Opc.Label{}, [U32.inc(i)], ({==}, ({==}, ({==}, {==}))), h)
      +o2 = Sh.Code.out(a, ids, m, i, o1)
      ho2 = code.parses(a, ids, m, i, o1, n, r => out(Con{De.Raw{Sx.Opc.Label{}, [U32.inc(i)]}, r}), swa, ho1)
      +o3 = Sh.Goto.put(o2, m)
      ho3 = out.ins(o2, na, r => out(Con{De.Raw{Sx.Opc.Label{}, [U32.inc(i)]}, Code.raws(a, ids, n, m, i, r)}), 249, Sx.Opc.Branch{}, [m], ({==}, ({==}, ({==}, {==}))), ho2)
      code.parses(cs, ids, m, U32.inc(i), o3, na,
        r => out(Con{De.Raw{Sx.Opc.Label{}, [U32.inc(i)]}, Code.raws(a, ids, n, m, i, Con{De.Raw{Sx.Opc.Branch{}, [m]}, r})}), swcs, ho3)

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
        out.ins(o, n, out, 43, Sx.Opc.Constant{}, [3, id, k], ({==}, ({==}, ({==}, {==}))), h))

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
        out.ins(o, n, out, 59, Sx.Opc.Variable{}, [10, id, 7], ({==}, ({==}, ({==}, {==}))), h))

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
        out.ins(o, n, out, 62, Sx.Opc.Store{}, [id, zero], ({==}, ({==}, ({==}, {==}))), h))

def Head.raws(rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  Con{De.Raw{Sx.Opc.Capability{}, [1]},
  Con{De.Raw{Sx.Opc.Capability{}, [5345]},
  Con{De.Raw{Sx.Opc.MemoryModel{}, [0, 3]},
  Con{De.Raw{Sx.Opc.EntryPoint{}, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17]},
  Con{De.Raw{Sx.Opc.ExecutionMode{}, [13, 17, 1, 1, 1]},
  Con{De.Raw{Sx.Opc.Decorate{}, [12, 11, 28]},
  Con{De.Raw{Sx.Opc.Decorate{}, [5, 6, 4]},
  Con{De.Raw{Sx.Opc.Decorate{}, [6, 2]},
  Con{De.Raw{Sx.Opc.MemberDecorate{}, [6, 0, 35, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [14, 34, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [14, 33, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [15, 34, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [15, 33, 1]},
  Con{De.Raw{Sx.Opc.Decorate{}, [16, 34, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [16, 33, 2]},
  Con{De.Raw{Sx.Opc.Decorate{}, [17, 34, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [17, 33, 3]},
  Con{De.Raw{Sx.Opc.TypeVoid{}, [1]},
  Con{De.Raw{Sx.Opc.TypeBool{}, [2]},
  Con{De.Raw{Sx.Opc.TypeInt{}, [3, 32, 0]},
  Con{De.Raw{Sx.Opc.TypeVector{}, [4, 3, 3]},
  Con{De.Raw{Sx.Opc.TypeRuntimeArray{}, [5, 3]},
  Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]},
  Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]},
  Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
  Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]},
  Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]},
  Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Globals.raws(rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  Con{De.Raw{Sx.Opc.Variable{}, [7, 12, 1]},
  Con{De.Raw{Sx.Opc.Variable{}, [8, 14, 12]},
  Con{De.Raw{Sx.Opc.Variable{}, [8, 15, 12]},
  Con{De.Raw{Sx.Opc.Variable{}, [8, 16, 12]},
  Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, rest}}}}}

def head.parses(+o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Head.put(o), n, r => out(Head.raws(r))):
  h1 = out.ins(o, n, out, 17, Sx.Opc.Capability{}, [1], ({==}, ({==}, ({==}, {==}))), h)
  h2 = out.ins(Sh.Out.ins(o, 17, [1]), n, r => out(Con{De.Raw{Sx.Opc.Capability{}, [1]}, r}), 17, Sx.Opc.Capability{}, [5345], ({==}, ({==}, ({==}, {==}))), h1)
  +o1 = Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o, 17, [1]), 17, [5345]), 14, [0, 3])
  h3 = out.ins(Sh.Out.ins(Sh.Out.ins(o, 17, [1]), 17, [5345]), n, r => out(Con{De.Raw{Sx.Opc.Capability{}, [1]}, Con{De.Raw{Sx.Opc.Capability{}, [5345]}, r}}), 14, Sx.Opc.MemoryModel{}, [0, 3], ({==}, ({==}, ({==}, {==}))), h2)
  -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Capability{}, [1]}, Con{De.Raw{Sx.Opc.Capability{}, [5345]}, Con{De.Raw{Sx.Opc.MemoryModel{}, [0, 3]}, r}}})
  h4 = out.ins(o1, n, out1, 15, Sx.Opc.EntryPoint{}, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17], ({==}, ({==}, ({==}, {==}))), h3)
  +o2 = Sh.Out.ins(Sh.Out.ins(o1, 15, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17]), 16, [13, 17, 1, 1, 1])
  h5 = out.ins(Sh.Out.ins(o1, 15, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17]), n, r => out1(Con{De.Raw{Sx.Opc.EntryPoint{}, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17]}, r}), 16, Sx.Opc.ExecutionMode{}, [13, 17, 1, 1, 1], ({==}, ({==}, ({==}, {==}))), h4)
  -out2 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out1(Con{De.Raw{Sx.Opc.EntryPoint{}, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17]}, Con{De.Raw{Sx.Opc.ExecutionMode{}, [13, 17, 1, 1, 1]}, r}})
  h6 = out.ins(o2, n, out2, 71, Sx.Opc.Decorate{}, [12, 11, 28], ({==}, ({==}, ({==}, {==}))), h5)
  h7 = out.ins(Sh.Out.ins(o2, 71, [12, 11, 28]), n, r => out2(Con{De.Raw{Sx.Opc.Decorate{}, [12, 11, 28]}, r}), 71, Sx.Opc.Decorate{}, [5, 6, 4], ({==}, ({==}, ({==}, {==}))), h6)
  h8 = out.ins(Sh.Out.ins(Sh.Out.ins(o2, 71, [12, 11, 28]), 71, [5, 6, 4]), n, r => out2(Con{De.Raw{Sx.Opc.Decorate{}, [12, 11, 28]}, Con{De.Raw{Sx.Opc.Decorate{}, [5, 6, 4]}, r}}), 71, Sx.Opc.Decorate{}, [6, 2], ({==}, ({==}, ({==}, {==}))), h7)
  +o3 = Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o2, 71, [12, 11, 28]), 71, [5, 6, 4]), 71, [6, 2]), 72, [6, 0, 35, 0])
  h9 = out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o2, 71, [12, 11, 28]), 71, [5, 6, 4]), 71, [6, 2]), n, r => out2(Con{De.Raw{Sx.Opc.Decorate{}, [12, 11, 28]}, Con{De.Raw{Sx.Opc.Decorate{}, [5, 6, 4]}, Con{De.Raw{Sx.Opc.Decorate{}, [6, 2]}, r}}}), 72, Sx.Opc.MemberDecorate{}, [6, 0, 35, 0], ({==}, ({==}, ({==}, {==}))), h8)
  -out3 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out2(Con{De.Raw{Sx.Opc.Decorate{}, [12, 11, 28]}, Con{De.Raw{Sx.Opc.Decorate{}, [5, 6, 4]}, Con{De.Raw{Sx.Opc.Decorate{}, [6, 2]}, Con{De.Raw{Sx.Opc.MemberDecorate{}, [6, 0, 35, 0]}, r}}}})
  h10 = out.ins(o3, n, out3, 71, Sx.Opc.Decorate{}, [14, 34, 0], ({==}, ({==}, ({==}, {==}))), h9)
  h11 = out.ins(Sh.Out.ins(o3, 71, [14, 34, 0]), n, r => out3(Con{De.Raw{Sx.Opc.Decorate{}, [14, 34, 0]}, r}), 71, Sx.Opc.Decorate{}, [14, 33, 0], ({==}, ({==}, ({==}, {==}))), h10)
  h12 = out.ins(Sh.Out.ins(Sh.Out.ins(o3, 71, [14, 34, 0]), 71, [14, 33, 0]), n, r => out3(Con{De.Raw{Sx.Opc.Decorate{}, [14, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [14, 33, 0]}, r}}), 71, Sx.Opc.Decorate{}, [15, 34, 0], ({==}, ({==}, ({==}, {==}))), h11)
  +o4 = Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o3, 71, [14, 34, 0]), 71, [14, 33, 0]), 71, [15, 34, 0]), 71, [15, 33, 1])
  h13 = out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o3, 71, [14, 34, 0]), 71, [14, 33, 0]), 71, [15, 34, 0]), n, r => out3(Con{De.Raw{Sx.Opc.Decorate{}, [14, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [14, 33, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [15, 34, 0]}, r}}}), 71, Sx.Opc.Decorate{}, [15, 33, 1], ({==}, ({==}, ({==}, {==}))), h12)
  -out4 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out3(Con{De.Raw{Sx.Opc.Decorate{}, [14, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [14, 33, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [15, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [15, 33, 1]}, r}}}})
  h14 = out.ins(o4, n, out4, 71, Sx.Opc.Decorate{}, [16, 34, 0], ({==}, ({==}, ({==}, {==}))), h13)
  h15 = out.ins(Sh.Out.ins(o4, 71, [16, 34, 0]), n, r => out4(Con{De.Raw{Sx.Opc.Decorate{}, [16, 34, 0]}, r}), 71, Sx.Opc.Decorate{}, [16, 33, 2], ({==}, ({==}, ({==}, {==}))), h14)
  h16 = out.ins(Sh.Out.ins(Sh.Out.ins(o4, 71, [16, 34, 0]), 71, [16, 33, 2]), n, r => out4(Con{De.Raw{Sx.Opc.Decorate{}, [16, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [16, 33, 2]}, r}}), 71, Sx.Opc.Decorate{}, [17, 34, 0], ({==}, ({==}, ({==}, {==}))), h15)
  +o5 = Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o4, 71, [16, 34, 0]), 71, [16, 33, 2]), 71, [17, 34, 0]), 71, [17, 33, 3])
  h17 = out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o4, 71, [16, 34, 0]), 71, [16, 33, 2]), 71, [17, 34, 0]), n, r => out4(Con{De.Raw{Sx.Opc.Decorate{}, [16, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [16, 33, 2]}, Con{De.Raw{Sx.Opc.Decorate{}, [17, 34, 0]}, r}}}), 71, Sx.Opc.Decorate{}, [17, 33, 3], ({==}, ({==}, ({==}, {==}))), h16)
  -out5 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out4(Con{De.Raw{Sx.Opc.Decorate{}, [16, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [16, 33, 2]}, Con{De.Raw{Sx.Opc.Decorate{}, [17, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [17, 33, 3]}, r}}}})
  h18 = out.ins(o5, n, out5, 19, Sx.Opc.TypeVoid{}, [1], ({==}, ({==}, ({==}, {==}))), h17)
  h19 = out.ins(Sh.Out.ins(o5, 19, [1]), n, r => out5(Con{De.Raw{Sx.Opc.TypeVoid{}, [1]}, r}), 20, Sx.Opc.TypeBool{}, [2], ({==}, ({==}, ({==}, {==}))), h18)
  h20 = out.ins(Sh.Out.ins(Sh.Out.ins(o5, 19, [1]), 20, [2]), n, r => out5(Con{De.Raw{Sx.Opc.TypeVoid{}, [1]}, Con{De.Raw{Sx.Opc.TypeBool{}, [2]}, r}}), 21, Sx.Opc.TypeInt{}, [3, 32, 0], ({==}, ({==}, ({==}, {==}))), h19)
  h21 = out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o5, 19, [1]), 20, [2]), 21, [3, 32, 0]), n, r => out5(Con{De.Raw{Sx.Opc.TypeVoid{}, [1]}, Con{De.Raw{Sx.Opc.TypeBool{}, [2]}, Con{De.Raw{Sx.Opc.TypeInt{}, [3, 32, 0]}, r}}}), 23, Sx.Opc.TypeVector{}, [4, 3, 3], ({==}, ({==}, ({==}, {==}))), h20)
  h22 = out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o5, 19, [1]), 20, [2]), 21, [3, 32, 0]), 23, [4, 3, 3]), n, r => out5(Con{De.Raw{Sx.Opc.TypeVoid{}, [1]}, Con{De.Raw{Sx.Opc.TypeBool{}, [2]}, Con{De.Raw{Sx.Opc.TypeInt{}, [3, 32, 0]}, Con{De.Raw{Sx.Opc.TypeVector{}, [4, 3, 3]}, r}}}}), 29, Sx.Opc.TypeRuntimeArray{}, [5, 3], ({==}, ({==}, ({==}, {==}))), h21)
  +o6 = Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o5, 19, [1]), 20, [2]), 21, [3, 32, 0]), 23, [4, 3, 3]), 29, [5, 3]), 30, [6, 5])
  h23 = out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o5, 19, [1]), 20, [2]), 21, [3, 32, 0]), 23, [4, 3, 3]), 29, [5, 3]), n, r => out5(Con{De.Raw{Sx.Opc.TypeVoid{}, [1]}, Con{De.Raw{Sx.Opc.TypeBool{}, [2]}, Con{De.Raw{Sx.Opc.TypeInt{}, [3, 32, 0]}, Con{De.Raw{Sx.Opc.TypeVector{}, [4, 3, 3]}, Con{De.Raw{Sx.Opc.TypeRuntimeArray{}, [5, 3]}, r}}}}}), 30, Sx.Opc.TypeStruct{}, [6, 5], ({==}, ({==}, ({==}, {==}))), h22)
  -out6 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out5(Con{De.Raw{Sx.Opc.TypeVoid{}, [1]}, Con{De.Raw{Sx.Opc.TypeBool{}, [2]}, Con{De.Raw{Sx.Opc.TypeInt{}, [3, 32, 0]}, Con{De.Raw{Sx.Opc.TypeVector{}, [4, 3, 3]}, Con{De.Raw{Sx.Opc.TypeRuntimeArray{}, [5, 3]}, Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]}, r}}}}}})
  h24 = out.ins(o6, n, out6, 32, Sx.Opc.TypePointer{}, [7, 1, 4], ({==}, ({==}, ({==}, {==}))), h23)
  h25 = out.ins(Sh.Out.ins(o6, 32, [7, 1, 4]), n, r => out6(Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, r}), 32, Sx.Opc.TypePointer{}, [8, 12, 6], ({==}, ({==}, ({==}, {==}))), h24)
  h26 = out.ins(Sh.Out.ins(Sh.Out.ins(o6, 32, [7, 1, 4]), 32, [8, 12, 6]), n, r => out6(Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]}, r}}), 32, Sx.Opc.TypePointer{}, [9, 12, 3], ({==}, ({==}, ({==}, {==}))), h25)
  h27 = out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o6, 32, [7, 1, 4]), 32, [8, 12, 6]), 32, [9, 12, 3]), n, r => out6(Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]}, Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, r}}}), 32, Sx.Opc.TypePointer{}, [10, 7, 3], ({==}, ({==}, ({==}, {==}))), h26)
  out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o6, 32, [7, 1, 4]), 32, [8, 12, 6]), 32, [9, 12, 3]), 32, [10, 7, 3]), n,
    r => out6(Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]}, Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, r}}}}),
    33, Sx.Opc.TypeFunction{}, [11, 1], ({==}, ({==}, ({==}, {==}))), h27)

def globals.parses(+o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Out.ok(o, n, out)) ->
  Out.ok(Sh.Globals.put(o), n, r => out(Globals.raws(r))):
  h1 = out.ins(o, n, out, 59, Sx.Opc.Variable{}, [7, 12, 1], ({==}, ({==}, ({==}, {==}))), h)
  h2 = out.ins(Sh.Out.ins(o, 59, [7, 12, 1]), n, r => out(Con{De.Raw{Sx.Opc.Variable{}, [7, 12, 1]}, r}), 59, Sx.Opc.Variable{}, [8, 14, 12], ({==}, ({==}, ({==}, {==}))), h1)
  h3 = out.ins(Sh.Out.ins(Sh.Out.ins(o, 59, [7, 12, 1]), 59, [8, 14, 12]), n, r => out(Con{De.Raw{Sx.Opc.Variable{}, [7, 12, 1]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 14, 12]}, r}}), 59, Sx.Opc.Variable{}, [8, 15, 12], ({==}, ({==}, ({==}, {==}))), h2)
  h4 = out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o, 59, [7, 12, 1]), 59, [8, 14, 12]), 59, [8, 15, 12]), n, r => out(Con{De.Raw{Sx.Opc.Variable{}, [7, 12, 1]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 14, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 15, 12]}, r}}}), 59, Sx.Opc.Variable{}, [8, 16, 12], ({==}, ({==}, ({==}, {==}))), h3)
  out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(Sh.Out.ins(o, 59, [7, 12, 1]), 59, [8, 14, 12]), 59, [8, 15, 12]), 59, [8, 16, 12]), n,
    r => out(Con{De.Raw{Sx.Opc.Variable{}, [7, 12, 1]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 14, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 15, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 16, 12]}, r}}}}),
    59, Sx.Opc.Variable{}, [8, 17, 12], ({==}, ({==}, ({==}, {==}))), h4)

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
  hs0 : Out.ok(os0, nt, out) = out.eq(os0, U32.add(U32.inc(h), 3), nt, out, u32.add4.loop(h), out.skip(o, U32.inc(h), 3, out, ho))
  +og = Sh.Goto.put(os0, h)
  hg = out.ins(os0, nt, out, 249, Sx.Opc.Branch{}, [h], ({==}, ({==}, ({==}, {==}))), hs0)
  +ol = Sh.Label.put(og, h)
  hl = out.ins(og, nt, r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, r}), 248, Sx.Opc.Label{}, [h], ({==}, ({==}, ({==}, {==}))), hg)
  +o1 = Sh.Val.out(Sh.Exp.put(t, ids, ol), x => o2 => Sh.Val.out(Sh.Test.put(x, ids, o2), y => o3 =>
    Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)])))
  -out1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]},
    Exp.raws(t, ids, nt, Con{Test.raw(xt, ids, y0), Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]},
      Con{De.Raw{Sx.Opc.BranchConditional{}, [y0, U32.add(h, 1), U32.add(h, 3)]}, r}}})}})
  ho1 : Out.ok(o1, nb, out1) =
    val.out(Sh.Exp.put(t, ids, ol), x => o2 => Sh.Val.out(Sh.Test.put(x, ids, o2), y => o3 =>
      Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)])),
      xt, y0, r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]}, Exp.raws(t, ids, nt, r)}}), nb, out1,
      exp.parses(t, ids, ol, nt, r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]}, r}}), hl),
      +x => +o2 => +ex => ho2 =>
        val.out(Sh.Test.put(x, ids, o2), y => o3 => Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)]),
          y0, nb, r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]}, Exp.raws(t, ids, nt, Con{Test.raw(x, ids, y0), r})}}), nb, out1,
          out.val(o2, y0, r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]}, Exp.raws(t, ids, nt, r)}}),
            171, Sx.Opc.INotEqual{}, 2, [x, Sh.Ids.const(ids, 0)], ({==}, ({==}, ({==}, {==}))), ho2),
          +y => +o3 => +ey => ho3 =>
            (%ex : Out.ok(Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)]), nb,
               r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]}, Exp.raws(t, ids, nt, Con{Test.raw(_, ids, y0), Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [y0, U32.add(h, 1), U32.add(h, 3)]}, r}}})}}));
             %ey : Out.ok(Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)]), nb,
               r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]}, Exp.raws(t, ids, nt, Con{Test.raw(x, ids, y0), Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [_, U32.add(h, 1), U32.add(h, 3)]}, r}}})}}));
             -out3 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]}, Exp.raws(t, ids, nt, Con{Test.raw(x, ids, y0), r})}})
             hm = out.ins(o3, nb, out3, 246, Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0], ({==}, ({==}, ({==}, {==}))), ho3)
             out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), nb, r => out3(Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]}, r}),
               250, Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)], ({==}, ({==}, ({==}, {==}))), hm))))
  +o1l = Sh.Label.put(o1, U32.add(h, 1))
  h1l = out.ins(o1, nb, out1, 248, Sx.Opc.Label{}, [U32.add(h, 1)], ({==}, ({==}, ({==}, {==}))), ho1)
  +ob = Sh.Code.out(b, ids, 0, 0, o1l)
  hb = code.parses(b, ids, 0, 0, o1l, nb, r => out1(Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, r}), swb, h1l)
  hb1 = out.ins(ob, nc, r => out1(Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, Code.raws(b, ids, nb, 0, 0, r)}), 249, Sx.Opc.Branch{}, [U32.add(h, 2)], ({==}, ({==}, ({==}, {==}))), hb)
  hb2 = out.ins(Sh.Goto.put(ob, U32.add(h, 2)), nc, r => out1(Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, Code.raws(b, ids, nb, 0, 0, Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]}, r})}),
    248, Sx.Opc.Label{}, [U32.add(h, 2)], ({==}, ({==}, ({==}, {==}))), hb1)
  +o2_end = Sh.Goto.put(Sh.Label.put(Sh.Goto.put(ob, U32.add(h, 2)), U32.add(h, 2)), h)
  hb3 = out.ins(Sh.Label.put(Sh.Goto.put(ob, U32.add(h, 2)), U32.add(h, 2)), nc,
    r => out1(Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, Code.raws(b, ids, nb, 0, 0, Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]}, r}})}),
    249, Sx.Opc.Branch{}, [h], ({==}, ({==}, ({==}, {==}))), hb2)
  +o3l = Sh.Label.put(o2_end, U32.add(h, 3))
  h3l = out.ins(o2_end, nc,
    r => out1(Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, Code.raws(b, ids, nb, 0, 0, Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Branch{}, [h]}, r}}})}),
    248, Sx.Opc.Label{}, [U32.add(h, 3)], ({==}, ({==}, ({==}, {==}))), hb3)
  -outc : List<&2, De.Raw> -> List<&2, De.Raw> = r => out1(Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, Code.raws(b, ids, nb, 0, 0, Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]},
    Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 3)]}, r}}}})})
  +oc = Sh.Code.out(c, ids, 0, 0, o3l)
  hc = code.parses(c, ids, 0, 0, o3l, nc, outc, swc, h3l)
  hr = out.ins(oc, Tt.Code.next(c, nc), r => outc(Code.raws(c, ids, nc, 0, 0, r)), 253, Sx.Opc.Return{}, Nil{}, ({==}, ({==}, ({==}, {==}))), hc)
  out.ins(Sh.Out.ins(oc, 253, Nil{}), Tt.Code.next(c, nc), r => outc(Code.raws(c, ids, nc, 0, 0, Con{De.Raw{Sx.Opc.Return{}, Nil{}}, r})),
    56, Sx.Opc.FunctionEnd{}, Nil{}, ({==}, ({==}, ({==}, {==}))), hr)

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

def main.parses(+vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +o: Sh.Out, +l0: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +swa: {SwOk(a) == True{} : Bool}, +swb: {SwOk(b) == True{} : Bool}, +swc: {SwOk(c) == True{} : Bool}, ho: Out.ok(o, l0, out)) ->
  Out.ok(Sh.Main.put(vars, a, t, b, c, ids, o), Shader.end(a, t, b, c, l0), r => out(Main.raws(vars, a, t, b, c, ids, l0, r))):
  +of = Sh.Out.ins(o, 54, [1, 13, 0, 11])
  hf = out.ins(o, l0, out, 54, Sx.Opc.Function{}, [1, 13, 0, 11], ({==}, ({==}, ({==}, {==}))), ho)
  val.out(Sh.Out.new(of), l => o1 => Sh.Val.out(Sh.Out.new(
    Sh.Code.out(a, ids, 0, 0, Sh.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Sh.Vars.put(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Label.put(o1, l))))),
    h => o2 => Sh.Loop.put(h, t, b, c, ids, o2)),
    l0, U32.inc(l0), r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r}), Shader.end(a, t, b, c, l0), r => out(Main.raws(vars, a, t, b, c, ids, l0, r)),
    out.new(of, l0, r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r}), hf),
    +l => +o1 => +el => ho1 =>
      +ol = Sh.Label.put(o1, l)
      +ov = Sh.Vars.put(U32.to_nat(vars), Sh.Ids.var(ids, 0), ol)
      +oc = Sh.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), ov)
      +oa = Sh.Code.out(a, ids, 0, 0, oc)
      (%el :
        Out.ok(Sh.Val.out(Sh.Out.new(oa), h => o2 => Sh.Loop.put(h, t, b, c, ids, o2)), Shader.end(a, t, b, c, _),
          r => out(Main.raws(vars, a, t, b, c, ids, _, r)));
       +na = U32.inc(l)
       +h0 = Tt.Code.next(a, na)
       ho1a : Out.ok(o1, na, r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r})) =
         out.eq(o1, U32.inc(l0), na, r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r}), Equal.cong(U32, U32, z => U32.inc(z), l0, l, Equal.sym(U32, l, l0, el)), ho1)
       hl = out.ins(o1, na, r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r}), 248, Sx.Opc.Label{}, [l], ({==}, ({==}, ({==}, {==}))), ho1a)
       hv = vars.parses(U32.to_nat(vars), Sh.Ids.var(ids, 0), ol, na, r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, r}}), hl)
       hc = clear.parses(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), ov, na,
         r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, Vars.raws(U32.to_nat(vars), Sh.Ids.var(ids, 0), r)}}), hv)
       -outc : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
         Con{De.Raw{Sx.Opc.Label{}, [l]}, Vars.raws(U32.to_nat(vars), Sh.Ids.var(ids, 0), Clear.raws(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), r))}})
       ha = code.parses(a, ids, 0, 0, oc, na, outc, swa, hc)
       val.out(Sh.Out.new(oa), h => o2 => Sh.Loop.put(h, t, b, c, ids, o2),
         h0, U32.inc(h0), r => outc(Code.raws(a, ids, na, 0, 0, r)), Shader.end(a, t, b, c, l), r => out(Main.raws(vars, a, t, b, c, ids, l, r)),
         out.new(oa, h0, r => outc(Code.raws(a, ids, na, 0, 0, r)), ha),
         +h => +o2 => +eh => ho2 =>
           (%eh :
             Out.ok(Sh.Loop.put(h, t, b, c, ids, o2), Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(_, 4))))),
               r => outc(Code.raws(a, ids, na, 0, 0, Loop.raws(_, t, b, c, ids, r))));
            ho2a : Out.ok(o2, U32.inc(h), r => outc(Code.raws(a, ids, na, 0, 0, r))) =
              out.eq(o2, U32.inc(h0), U32.inc(h), r => outc(Code.raws(a, ids, na, 0, 0, r)), Equal.cong(U32, U32, z => U32.inc(z), h0, h, Equal.sym(U32, h, h0, eh)), ho2)
            loop.parses(h, t, b, c, ids, o2, r => outc(Code.raws(a, ids, na, 0, 0, r)), swb, swc, ho2a)))))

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
      +fn : {N.fits(32n, n) == True{} : Bool} = N.fits.le(32n, n, Nat.add(n, 1n+p), K.le.add(n, 1n+p), hf)
      +ne : {U32.is_eq(U.U(n), U.U(m)) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(U.U(n), U.U(m)), Nat.is_eq(n, m), False{},
          Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(U.U(n), U.U(m)), Nat.cmp(n, m), U.cmp(n, m, fn, hm)),
          nat.ne.sym(Nat.is_eq(n, m), n, m, {==}, K.lt.ne(m, n, hlt)))
      +hf2 : {N.fits(32n, Nat.add(1n+n, p)) == True{} : Bool} = (%K.add.succ(n, p) : {N.fits(32n, _) == True{} : Bool}; hf)
      +hlt2 : {Nat.is_lt(m, 1n+n) == True{} : Bool} = K.lt.succ(m, n, hlt)
      (Equal.trans(Maybe<&2, V>, Tr.Tree.get(V, Tr.Tree.set(V, t, U.U(m), x), U.U(n)), Tr.Tree.get(V, t, U.U(n)), None{},
        T.other(V, U.U(n), U.U(m), x, t, ne), h0),
       free.set(V, t, m, x, p, 1n+n, hlt2, hm, hf2, frest))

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
      +fn : {N.fits(32n, n) == True{} : Bool} = N.fits.le(32n, n, Nat.add(n, 1n+K.len(U32, more)), K.le.add(n, 1n+K.len(U32, more)), hf)
      +cs2 = Tr.Tree.set(Sx.Const, cs, U.U(n), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}})
      +e2 = Env.with_consts(e, cs2)
      +et2 : {De.Env.type(e2, 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(e2, 3), De.Env.type(e, 3), Some{Tt.Ty.word()}, env.with_consts.type(e, cs2, 3), et)
      +hf2 : {N.fits(32n, Nat.add(1n+n, K.len(U32, more))) == True{} : Bool} =
        (%K.add.succ(n, K.len(U32, more)) : {N.fits(32n, _) == True{} : Bool}; hf)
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

def head.go.prefix(+rest: List<&2, De.Raw>) ->
  {De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Head.raws(rest)}, Some{De.Env.new()}, Nil{}) == De.Head.go(rest, Some{head.env0()}, Nil{}) : Maybe<&2, De.Head>}:
  {==}

def head.go.prefix.plain(+rest: List<&2, De.Raw>) ->
  {De.Head.go(Head.raws(rest), Some{De.Env.new()}, Nil{}) == De.Head.go(rest, Some{head.env0()}, Nil{}) : Maybe<&2, De.Head>}:
  {==}

def u32.eighteen() -> {U.U(18n) == 18 : U32}:
  {==}

def head.go.consts18(+rest: List<&2, De.Raw>) ->
  {De.Head.go(Consts.raws(Ks.KS(), 18, rest), Some{head.env0()}, Nil{}) ==
   De.Head.go(rest, Some{Env.with_consts(head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))}, Nil{}) : Maybe<&2, De.Head>}:
  %u32.eighteen() :
    {De.Head.go(Consts.raws(Ks.KS(), _, rest), Some{head.env0()}, Nil{}) ==
     De.Head.go(rest, Some{Env.with_consts(head.env0(), Tt.Consts.of(Ks.KS(), _, Tr.Tree.none{}))}, Nil{}) : Maybe<&2, De.Head>}
  head.go.consts(Ks.KS(), 18n, head.env0(), Tr.Tree.none{}, Nil{}, rest, {==}, {==}, {==}, free.none(Sx.Const, K.len(U32, Ks.KS()), 18n))

def head.go.all(+rest: List<&2, De.Raw>) ->
  {De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(rest)))}, Some{De.Env.new()}, Nil{}) == De.Head.go(rest, Some{Env0()}, Nil{}) : Maybe<&2, De.Head>}:
  Equal.trans(Maybe<&2, De.Head>,
    De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(rest)))}, Some{De.Env.new()}, Nil{}),
    De.Head.go(Consts.raws(Ks.KS(), 18, Globals.raws(rest)), Some{head.env0()}, Nil{}),
    De.Head.go(rest, Some{Env0()}, Nil{}),
    head.go.prefix(Consts.raws(Ks.KS(), 18, Globals.raws(rest))),
    Equal.trans(Maybe<&2, De.Head>,
      De.Head.go(Consts.raws(Ks.KS(), 18, Globals.raws(rest)), Some{head.env0()}, Nil{}),
      De.Head.go(Globals.raws(rest), Some{Env.with_consts(head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))}, Nil{}),
      De.Head.go(rest, Some{Env0()}, Nil{}),
      head.go.consts18(Globals.raws(rest)),
      head.go.globals(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Nil{}, rest)))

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
  +s : Sh.Shader = Sh.Shader{Ma.Vars.count(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader())}
  Equal.trans(List<&2, U32>, Ma.Machine.words(), Sh.Shader.words(Ma.Machine.shader()), Sh.Out.words(Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))),
    words.unfold(Unit{}),
    Equal.trans(List<&2, U32>, Sh.Shader.words(Ma.Machine.shader()), Sh.Shader.words(s), Sh.Out.words(Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))),
      Equal.cong(Sh.Shader, List<&2, U32>, x => Sh.Shader.words(x), Ma.Machine.shader(), s, Ks.shader.parts()),
      Equal.trans(List<&2, U32>, Sh.Shader.words(s), Sh.Shader.put(Ma.Vars.count(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), Tt.Shader.ks(s)),
        Sh.Out.words(Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))),
        shader.words.open(Ma.Vars.count(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader())),
        Equal.trans(List<&2, U32>, Sh.Shader.put(Ma.Vars.count(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), Tt.Shader.ks(s)),
          Sh.Shader.put(Ma.Vars.count(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), Ks.KS()),
          Sh.Out.words(Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))),
          Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Shader.put(Ma.Vars.count(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), ks),
            Tt.Shader.ks(s), Ks.KS(),
            Equal.trans(List<&2, U32>, Tt.Shader.ks(s), Tt.Shader.ks(Ma.Machine.shader()), Ks.KS(),
              Equal.cong(Sh.Shader, List<&2, U32>, x => Tt.Shader.ks(x), s, Ma.Machine.shader(), Equal.sym(Sh.Shader, Ma.Machine.shader(), s, Ks.shader.parts())),
              Ks.shader.ks())),
          shader.put.open(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))))))

def and.both(a: Bool, +b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a ea:
    case True{} _:
      eb
    case False{} e:
      K.ft({False{} == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))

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
      +ha = K.and.l(SwOk(a), Bool.and(SwOk(b), SwOk(d)), hi)
      +hbd = K.and.r(SwOk(a), Bool.and(SwOk(b), SwOk(d)), hi)
      +hb = K.and.l(SwOk(b), SwOk(d), hbd)
      +hd = K.and.r(SwOk(b), SwOk(d), hbd)
      and.both(SwOk(a), Bool.and(SwOk(b), SwOk(Ks.Seq(d, k))), ha, and.both(SwOk(b), SwOk(Ks.Seq(d, k)), hb, sw.ok.seq(d, k, hd, hk)))
    case Sh.Code.switch{_, +cs, +d} +hs:
      +hl = K.and.l(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(d)), hs)
      +hcd = K.and.r(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(d)), hs)
      +hcs = K.and.l(SwOk(cs), SwOk(d), hcd)
      +hd = K.and.r(SwOk(cs), SwOk(d), hcd)
      and.both(Nat.is_eq(K.len(U32, Sh.Cases.words(cs, 0, 0)), 142n), Bool.and(SwOk(cs), SwOk(Ks.Seq(d, k))), hl,
        and.both(SwOk(cs), SwOk(Ks.Seq(d, k)), hcs, sw.ok.seq(d, k, hd, hk)))
    case Sh.Code.case{+a, +cs} +hc0:
      and.both(SwOk(a), SwOk(Ks.Seq(cs, k)), K.and.l(SwOk(a), SwOk(cs), hc0), sw.ok.seq(cs, k, K.and.r(SwOk(a), SwOk(cs), hc0), hk))

def sw.ok.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>, +hx: {SwOk(Ma.Ops.cases(xs)) == True{} : Bool}, +hy: {SwOk(Ma.Ops.cases(ys)) == True{} : Bool}) ->
  {SwOk(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys))) == True{} : Bool}:
  match xs hx:
    case Nil{} _:
      hy
    case Con{+x, +rest} +h0:
      and.both(SwOk(Ma.Op.code(x)), SwOk(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys))),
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

def sw.ok.a() -> {SwOk(Ks.A(Ma.Machine.shader())) == True{} : Bool}:
  {==}

def sw.ok.z() -> {SwOk(Ks.Z(Ma.Machine.shader())) == True{} : Bool}:
  {==}

def sw.ok.head() -> {SwOk(Ks.Turn.head()) == True{} : Bool}:
  {==}

def sw.ok.o1() -> {SwOk(Ma.Ops.cases(Ks.Ops1())) == True{} : Bool}:
  {==}

def sw.ok.o2() -> {SwOk(Ma.Ops.cases(Ks.Ops2())) == True{} : Bool}:
  {==}

def sw.ok.o3() -> {SwOk(Ma.Ops.cases(Ks.Ops3())) == True{} : Bool}:
  {==}

def sw.ok.o4() -> {SwOk(Ma.Ops.cases(Ks.Ops4())) == True{} : Bool}:
  {==}

def sw.ok.tested() -> {SwOk(Ma.Tested(Ks.Turn.tail())) == True{} : Bool}:
  {==}

def sw.ok.all() -> {SwOk(Ma.Ops.cases(Ma.Ops.all())) == True{} : Bool}:
  %Equal.sym(List<&2, Ma.Op>, Ma.Ops.all(), List.append(&2, Ma.Op, Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))), Ks.ops.split()) :
    {SwOk(Ma.Ops.cases(_)) == True{} : Bool}
  sw.ok.cases.app(Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())), sw.ok.o1(),
    sw.ok.cases.app(Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()), sw.ok.o2(),
      sw.ok.cases.app(Ks.Ops3(), Ks.Ops4(), sw.ok.o3(), sw.ok.o4())))

def sw.ok.all.len() -> {Nat.is_eq(K.len(U32, Sh.Cases.words(Ma.Ops.cases(Ma.Ops.all()), 0, 0)), 142n) == True{} : Bool}:
  +e1 : {K.len(U32, Sh.Cases.words(Ma.Ops.cases(Ma.Ops.all()), 0, 0)) == 142n : Nat} =
    Equal.trans(Nat, K.len(U32, Sh.Cases.words(Ma.Ops.cases(Ma.Ops.all()), 0, 0)), mul2(K.len(Ma.Op, Ma.Ops.all())), 142n,
      cases.len.ops(Ma.Ops.all(), 0, 0),
      Equal.cong(Nat, Nat, z => mul2(z), K.len(Ma.Op, Ma.Ops.all()), 71n, ops.all.len()))
  %Equal.sym(Nat, K.len(U32, Sh.Cases.words(Ma.Ops.cases(Ma.Ops.all()), 0, 0)), 142n, e1) : {Nat.is_eq(_, 142n) == True{} : Bool}
  {==}

def sw.ok.b() -> {SwOk(Ma.Turn()) == True{} : Bool}:
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {SwOk(_) == True{} : Bool}
  sw.ok.seq(Ks.Turn.head(), Ks.Turn.sw(), sw.ok.head(),
    and.both(Nat.is_eq(K.len(U32, Sh.Cases.words(Ma.Ops.cases(Ma.Ops.all()), 0, 0)), 142n), Bool.and(SwOk(Ma.Ops.cases(Ma.Ops.all())), SwOk(Ma.Tested(Ks.Turn.tail()))),
      sw.ok.all.len(), and.both(SwOk(Ma.Ops.cases(Ma.Ops.all())), SwOk(Ma.Tested(Ks.Turn.tail())), sw.ok.all(), sw.ok.tested())))

# over any constants ks and any output o, so that a checker does not write the head of the machine out
def head.any.ok(+ks: List<&2, U32>, +id: U32, +n: U32, +o: Sh.Out, h: Out.ok(o, n, r => r)) -> Out.ok(Sh.Globals.put(Sh.Consts.put(ks, id, Sh.Head.put(o))), n, r => Head.raws(Consts.raws(ks, id, Globals.raws(r)))):
  globals.parses(Sh.Consts.put(ks, id, Sh.Head.put(o)), n, r => Head.raws(Consts.raws(ks, id, r)),
    consts.parses(ks, id, Sh.Head.put(o), n, r => Head.raws(r), head.parses(o, n, r => r, h)))

# u: with a variable in its context a checker compares by name
def head.out.is(-u: Unit) -> {Sh.Globals.put(Sh.Consts.put(Ks.KS(), 18, Sh.Head.put(Sh.Out{120, Nil{}}))) == HeadOut() : Sh.Out}:
  {==}

def head.out.ok(-u: Unit) -> Out.ok(HeadOut(), 120, r => Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(r)))):
  %head.out.is(Unit{}) : Out.ok(_, 120, r => Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(r))))
  head.any.ok(Ks.KS(), 18, 120, Sh.Out{120, Nil{}}, ({==}, parses.nil()))

def shader.out.ok(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +swa: {SwOk(a) == True{} : Bool}, +swb: {SwOk(b) == True{} : Bool}, +swc: {SwOk(c) == True{} : Bool}) ->
  Out.ok(Shader.out(a, t, b, c), Shader.end(a, t, b, c, 120),
    r => Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, r))))):
  main.parses(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), HeadOut(), 120,
    r => Head.raws(Consts.raws(Ks.KS(), 18, Globals.raws(r))), swa, swb, swc, head.out.ok(Unit{}))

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
  shader.out.ok(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), sw.ok.a(), sw.ok.b(), sw.ok.z())

def machine.raws() -> {De.Module.raws(List.reverse(&2, U32, Out.ws(Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))))) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Shader.raws(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))}} : Maybe<&2, List<&2, De.Raw>>}:
  shader.raws.eq(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), sw.ok.a(), sw.ok.b(), sw.ok.z())
