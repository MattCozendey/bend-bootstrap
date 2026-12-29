import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as Tp
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/dispatch.bend as Ds
import ../../../../Spirv/shared/decode.bend as Sde
import ../../../../Spirv/shared/valid.bend as Va
import ../../../Runtime/program.bend as Rp
import ../../../Native/impl.bend as Nt
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as Ss
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/raws.bend as Rw
import ../../Machine/proofs/tree.bend as Tf
import ../../Machine/proofs/module.bend as Mo
import ../../Machine/proofs/checks.bend as Ck
import ../../Machine/proofs/turn.bend as Tu
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/law.bend as Lw
import ../../Machine/proofs/host/proof.bend as Lwp
import ../../Machine/proofs/host/low.bend as Llo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./decode.bend as De
import ./frames.bend as Fr

# Decoding a linked SPIR-V program and bridging Spirv.run to Machine/host/law
# ===========================================================================
#
# Proves:
# 1. Byte/word round-trip: Sv.Spirv.words on Ls.U32.bytes, Ls.Words.bytes, Ls.Code.bytes.
# 2. Exact word count of Sh.Shader.words, Lw.Single() <= len(Ma.Machine.words()), and
#    N.fits(32n, len(Ma.Machine.words())) == True (without unfolding Ma.Machine.words()).
# 3. Program decoding: Sv.Spirv.part(Ma.Machine.words()) and Sv.Spirv.program(...)
#    produce the machine module Ck.Tree(len(Ma.Machine.words())) and code.
# 4. End-to-end Sv.Spirv.run bridge (refused, Lw.ends, Lw.early, Lw.goes_on over Md.Start),
#    plus driver helpers (groups.pos, most.to_nat, most.lt65536) and initial Sv.Spirv.first
#    buffer/layout facts (control[0..5] == 0, sizes 16384/0/0/len(code), De.Code at 0).

# Section 1: Byte / Word round-trip (Sv.Spirv.words on U32.bytes, Words.bytes, Code.bytes)
# ----------------------------------------------------------------------------------------

def word.cat.split(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {Sd.Word.cat(n, m, Sd.Word.low(n, m, w), Sd.Word.high(n, m, w)) == w : Word(Nat.add(n, m))}:
  match n w:
    case 0n _:
      {==}
    case 1n++p WCon{+b, +t}:
      Wd.con.eq(Nat.add(p, m), b,
        Sd.Word.cat(p, m, Sd.Word.low(p, m, t), Sd.Word.high(p, m, t)), t,
        word.cat.split(p, m, t))

def word.cat.assoc8816(x: Word(8n), +y: Word(8n), +z: Word(16n)) ->
  {Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, z)) == Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, x, y), z) : Word(32n)}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def word32.bytes.roundtrip(+w: Word(32n)) ->
  {Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, w)), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, w)), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w))))) == w : Word(32n)}:
  +l = Sd.Word.low(16n, 16n, w)
  +h = Sd.Word.high(16n, 16n, w)
  +eh : {Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, h), Sd.Word.high(8n, 8n, h)) == h : Word(16n)} = word.cat.split(8n, 8n, h)
  +el : {Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, l), Sd.Word.high(8n, 8n, l)) == l : Word(16n)} = word.cat.split(8n, 8n, l)
  %Equal.sym(Word(16n), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, h), Sd.Word.high(8n, 8n, h)), h, eh) :
    {Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, l), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, l), _)) == w : Word(32n)}
  Equal.trans(Word(32n),
    Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, l), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, l), h)),
    Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, l), Sd.Word.high(8n, 8n, l)), h),
    w,
    word.cat.assoc8816(Sd.Word.low(8n, 8n, l), Sd.Word.high(8n, 8n, l), h),
    (%Equal.sym(Word(16n), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, l), Sd.Word.high(8n, 8n, l)), l, el) :
      {Sd.Word.cat(16n, 16n, _, h) == w : Word(32n)};
     word.cat.split(16n, 16n, w)))

# LAW: Sv.Spirv.words inverts Ls.U32.bytes on any prefix
def u32.bytes.words(x: U32, +r: List<&2, Word(8n)>, +ws: List<&2, U32>,
  h: {Sv.Spirv.words(r) == Some{ws} : Maybe<&2, List<&2, U32>>}) ->
  {Sv.Spirv.words(Ls.U32.bytes(x, r)) == Some{Con{x, ws}} : Maybe<&2, List<&2, U32>>}:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(16n, 16n, w)
      +hh = Sd.Word.high(16n, 16n, w)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Sv.Spirv.words(r), Some{ws}, h) :
        {Maybe.map(&2, List<&2, U32>, List<&2, U32>, us => Con{U32{Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, l), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, l), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, hh), Sd.Word.high(8n, 8n, hh))))}, us}, _) == Some{Con{U32{w}, ws}} : Maybe<&2, List<&2, U32>>}
      Equal.cong(Word(32n), Maybe<&2, List<&2, U32>>, v => Some{Con{U32{v}, ws}},
        Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 8n, l), Sd.Word.cat(8n, 16n, Sd.Word.high(8n, 8n, l), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, hh), Sd.Word.high(8n, 8n, hh)))),
        w, word32.bytes.roundtrip(w))

# LAW: Sv.Spirv.words inverts Ls.Words.bytes on any prefix
def words.bytes.words(xs: List<&2, U32>, +r: List<&2, Word(8n)>, +ws: List<&2, U32>,
  h: {Sv.Spirv.words(r) == Some{ws} : Maybe<&2, List<&2, U32>>}) ->
  {Sv.Spirv.words(Ls.Words.bytes(xs, r)) == Some{List.append(&2, U32, xs, ws)} : Maybe<&2, List<&2, U32>>}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      u32.bytes.words(x, Ls.Words.bytes(rest, r), List.append(&2, U32, rest, ws), words.bytes.words(rest, r, ws, h))

# LAW: Sv.Spirv.words inverts Ls.Code.bytes(ms, code)
def code.bytes.words(+ms: List<&2, U32>, code: List<&2, U32>) ->
  {Sv.Spirv.words(Ls.Code.bytes(ms, code)) == Some{Con{1, Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, code)}}} : Maybe<&2, List<&2, U32>>}:
  match code:
    case Nil{}:
      +hm = words.bytes.words(ms, Nil{}, Nil{}, {==})
      u32.bytes.words(1, Ls.U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, Nil{})),
        Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, Nil{})},
        u32.bytes.words(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, Nil{}), List.append(&2, U32, ms, Nil{}), hm))
    case Con{+x, +rest}:
      +hr0 : {Sv.Spirv.words(Ls.Words.bytes(rest, Nil{})) == Some{rest} : Maybe<&2, List<&2, U32>>} =
        Equal.trans(Maybe<&2, List<&2, U32>>, Sv.Spirv.words(Ls.Words.bytes(rest, Nil{})), Some{List.append(&2, U32, rest, Nil{})}, Some{rest},
          words.bytes.words(rest, Nil{}, Nil{}, {==}),
          Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, zs => Some{zs}, List.append(&2, U32, rest, Nil{}), rest, K.app.nil(U32, rest)))
      +hx = u32.bytes.words(x, Ls.Words.bytes(rest, Nil{}), rest, hr0)
      +hm = words.bytes.words(ms, Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{})), Con{x, rest}, hx)
      u32.bytes.words(1, Ls.U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{})))),
        Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, Con{x, rest})},
        u32.bytes.words(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{}))),
          List.append(&2, U32, ms, Con{x, rest}), hm))

# Section 2: Structural word count of Sh.Shader.words, Single <= len(words), and fits(32, len)
# --------------------------------------------------------------------------------------------

def Bin.words(is_test: Bool) -> Nat:
  match is_test:
    case True{}:
      11n
    case False{}:
      5n

def Exp.words(e: Sh.Exp) -> Nat:
  match e:
    case Sh.Exp.k{_}:
      0n
    case Sh.Exp.var{_}:
      4n
    case Sh.Exp.at{_, i}:
      11n+Exp.words(i)
    case Sh.Exp.op{o, x, y}:
      Nat.add(Exp.words(x), Nat.add(Exp.words(y), Bin.words(Sh.Bin.is_test(o))))
    case Sh.Exp.ones{x}:
      4n+Exp.words(x)
    case Sh.Exp.pick{c, x, y}:
      11n+Nat.add(Exp.words(c), Nat.add(Exp.words(x), Exp.words(y)))
    case Sh.Exp.lane{}:
      9n

def Cases.n(cs: Sh.Code) -> Nat:
  match cs:
    case Sh.Code.case{_, rest}:
      1n+Cases.n(rest)
    case _:
      0n

def lin.eq(+xs: List<&2, Nat>, +a: Li.E, +b: Li.E, +h: {Bool.and(Li.Sound([], a, b), Li.Sound([], b, a)) == True{} : Bool}) ->
  {Li.Ev(a, xs) == Li.Ev(b, xs) : Nat}:
  Li.eq(xs, [], a, b, Unit{}, K.and.l(Li.Sound([], a, b), Li.Sound([], b, a), h), K.and.r(Li.Sound([], a, b), Li.Sound([], b, a), h))

def Code.words(c: Sh.Code) -> Nat:
  match c:
    case Sh.Code.end{}:
      0n
    case Sh.Code.set{_, e, d}:
      3n+Nat.add(Exp.words(e), Code.words(d))
    case Sh.Code.put{_, at, e, d}:
      10n+Nat.add(Exp.words(at), Nat.add(Exp.words(e), Code.words(d)))
    case Sh.Code.if{t, a, b, d}:
      22n+Nat.add(Exp.words(t), Nat.add(Code.words(a), Nat.add(Code.words(b), Code.words(d))))
    case Sh.Code.switch{e, +cs, d}:
      8n+Nat.add(Exp.words(e), Nat.add(Nat.double(Cases.n(cs)), Nat.add(Code.words(cs), Code.words(d))))
    case Sh.Code.case{a, cs}:
      4n+Nat.add(Code.words(a), Code.words(cs))

def words.push.len(xs: List<&2, U32>, +ws: List<&2, U32>) ->
  {List.length(&2, U32, Sh.Words.push(xs, ws)) == Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ws)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      Equal.trans(Nat,
        List.length(&2, U32, Sh.Words.push(rest, Con{x, ws})),
        Nat.add(List.length(&2, U32, rest), 1n+List.length(&2, U32, ws)),
        1n+Nat.add(List.length(&2, U32, rest), List.length(&2, U32, ws)),
        words.push.len(rest, Con{x, ws}),
        K.add.succ(List.length(&2, U32, rest), List.length(&2, U32, ws)))

def rev.go.len(xs: List<&2, U32>, +acc: List<&2, U32>) ->
  {List.length(&2, U32, List.reverse.go(&2, U32, xs, acc)) == Nat.add(List.length(&2, U32, xs), List.length(&2, U32, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      Equal.trans(Nat,
        List.length(&2, U32, List.reverse.go(&2, U32, rest, Con{x, acc})),
        Nat.add(List.length(&2, U32, rest), 1n+List.length(&2, U32, acc)),
        1n+Nat.add(List.length(&2, U32, rest), List.length(&2, U32, acc)),
        rev.go.len(rest, Con{x, acc}),
        K.add.succ(List.length(&2, U32, rest), List.length(&2, U32, acc)))

def rev.len(+ws: List<&2, U32>) -> {List.length(&2, U32, List.reverse(&2, U32, ws)) == List.length(&2, U32, ws) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, List.reverse.go(&2, U32, ws, Nil{})), Nat.add(List.length(&2, U32, ws), 0n), List.length(&2, U32, ws),
    rev.go.len(ws, Nil{}), K.add.zero(List.length(&2, U32, ws)))

def out.ins.len(o: Sh.Out, +op: U32, +xs: List<&2, U32>) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.Out.ins(o, op, xs))) == 1n+Nat.add(List.length(&2, U32, xs), List.length(&2, U32, Rw.Out.ws(o))) : Nat}:
  match o:
    case Sh.Out{_, +ws}:
      Equal.trans(Nat,
        List.length(&2, U32, Sh.Words.push(xs, Con{U32.or(U32.shln(U32.inc(U32.from_nat(List.length(&2, U32, xs))), 16n), op), ws})),
        Nat.add(List.length(&2, U32, xs), 1n+List.length(&2, U32, ws)),
        1n+Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ws)),
        words.push.len(xs, Con{U32.or(U32.shln(U32.inc(U32.from_nat(List.length(&2, U32, xs))), 16n), op), ws}),
        K.add.succ(List.length(&2, U32, xs), List.length(&2, U32, ws)))

def Val.o(v: Sh.Val) -> Sh.Out:
  match v:
    case Sh.Val{_, o}:
      o

def out.val.len(o: Sh.Out, +op: U32, +t: U32, +xs: List<&2, U32>) ->
  {List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Out.val(o, op, t, xs)))) == 3n+Nat.add(List.length(&2, U32, xs), List.length(&2, U32, Rw.Out.ws(o))) : Nat}:
  match o:
    case Sh.Out{+n, +ws}:
      out.ins.len(Sh.Out{U32.inc(n), ws}, op, Con{t, Con{n, xs}})

def out.skip.len(o: Sh.Out, +k: U32) -> {List.length(&2, U32, Rw.Out.ws(Sh.Out.skip(o, k))) == List.length(&2, U32, Rw.Out.ws(o)) : Nat}:
  match o:
    case Sh.Out{_, _}:
      {==}

def bin.put.len(is_test: Bool, +op: U32, +x: U32, +y: U32, +ids: Sh.Ids, o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Bin.put(is_test, op, x, y, ids, o)))) == Nat.add(Bin.words(is_test), List.length(&2, U32, Rw.Out.ws(o))) : Nat}:
  match is_test o:
    case False{} Sh.Out{+n, +ws}:
      out.ins.len(Sh.Out{U32.inc(n), ws}, op, [3, n, x, y])
    case True{} Sh.Out{+n, +ws}:
      +o2 = Sh.Out.ins(Sh.Out{U32.inc(n), ws}, op, [2, n, x, y])
      Equal.trans(Nat,
        List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Out.val(o2, 169, 3, [n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)])))),
        6n+List.length(&2, U32, Rw.Out.ws(o2)),
        11n+List.length(&2, U32, ws),
        out.val.len(o2, 169, 3, [n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]),
        Equal.cong(Nat, Nat, k => 6n+k, List.length(&2, U32, Rw.Out.ws(o2)), 5n+List.length(&2, U32, ws),
          out.ins.len(Sh.Out{U32.inc(n), ws}, op, [2, n, x, y])))

def val.then.len(v: Sh.Val, -f: U32 -> Sh.Out -> Sh.Val, +a: Nat, +b: Nat, +m: Nat,
  hv: {List.length(&2, U32, Rw.Out.ws(Val.o(v))) == Nat.add(a, m) : Nat},
  hf: @+r: U32 -> @+o2: Sh.Out -> {List.length(&2, U32, Rw.Out.ws(Val.o(f(r)(o2)))) == Nat.add(b, List.length(&2, U32, Rw.Out.ws(o2))) : Nat}) ->
  {List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Val.then(v, f)))) == Nat.add(Nat.add(b, a), m) : Nat}:
  match v hv:
    case Sh.Val{+r, +o2} hv0:
      Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Val.o(f(r)(o2)))),
        Nat.add(b, List.length(&2, U32, Rw.Out.ws(o2))), Nat.add(Nat.add(b, a), m),
        hf(r)(o2),
        Equal.trans(Nat, Nat.add(b, List.length(&2, U32, Rw.Out.ws(o2))), Nat.add(b, Nat.add(a, m)), Nat.add(Nat.add(b, a), m),
          Equal.cong(Nat, Nat, k => Nat.add(b, k), List.length(&2, U32, Rw.Out.ws(o2)), Nat.add(a, m), hv0),
          Equal.sym(Nat, Nat.add(Nat.add(b, a), m), Nat.add(b, Nat.add(a, m)), K.add.assoc(b, a, m))))

def val.out.len(v: Sh.Val, -f: U32 -> Sh.Out -> Sh.Out, +a: Nat, +b: Nat, +m: Nat,
  hv: {List.length(&2, U32, Rw.Out.ws(Val.o(v))) == Nat.add(a, m) : Nat},
  hf: @+r: U32 -> @+o2: Sh.Out -> {List.length(&2, U32, Rw.Out.ws(f(r)(o2))) == Nat.add(b, List.length(&2, U32, Rw.Out.ws(o2))) : Nat}) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.Val.out(v, f))) == Nat.add(Nat.add(b, a), m) : Nat}:
  match v hv:
    case Sh.Val{+r, +o2} hv0:
      Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(f(r)(o2))),
        Nat.add(b, List.length(&2, U32, Rw.Out.ws(o2))), Nat.add(Nat.add(b, a), m),
        hf(r)(o2),
        Equal.trans(Nat, Nat.add(b, List.length(&2, U32, Rw.Out.ws(o2))), Nat.add(b, Nat.add(a, m)), Nat.add(Nat.add(b, a), m),
          Equal.cong(Nat, Nat, k => Nat.add(b, k), List.length(&2, U32, Rw.Out.ws(o2)), Nat.add(a, m), hv0),
          Equal.sym(Nat, Nat.add(Nat.add(b, a), m), Nat.add(b, Nat.add(a, m)), K.add.assoc(b, a, m))))

def add.comm3(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(b, a), c) : Nat}:
  Equal.cong(Nat, Nat, k => Nat.add(k, c), Nat.add(a, b), Nat.add(b, a), K.add.comm(a, b))

def exp.put.len(e: Sh.Exp, +ids: Sh.Ids, +o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Exp.put(e, ids, o)))) == Nat.add(Exp.words(e), List.length(&2, U32, Rw.Out.ws(o))) : Nat}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{+i}:
      out.val.len(o, 61, 3, [Sh.Ids.var(ids, i)])
    case Sh.Exp.at{+b, +i}:
      +m = List.length(&2, U32, Rw.Out.ws(o))
      val.then.len(Sh.Exp.put(i, ids, o), x => o2 => Sh.Val.then(Sh.Place.put(b, x, ids, o2), p => o3 => Sh.Out.val(o3, 61, 3, [p, 32])),
        Exp.words(i), 11n, m, exp.put.len(i, ids, o),
        +x => +o2 => val.then.len(Sh.Place.put(b, x, ids, o2), p => o3 => Sh.Out.val(o3, 61, 3, [p, 32]),
          6n, 5n, List.length(&2, U32, Rw.Out.ws(o2)), out.val.len(o2, 65, 9, [U32.add(14, b), Sh.Ids.const(ids, 0), x]),
          +p => +o3 => out.val.len(o3, 61, 3, [p, 32])))
    case Sh.Exp.op{+b, +x, +y}:
      +m = List.length(&2, U32, Rw.Out.ws(o))
      +bw = Bin.words(Sh.Bin.is_test(b))
      +h1 = val.then.len(Sh.Exp.put(x, ids, o), +i => o2 => Sh.Val.then(Sh.Exp.put(y, ids, o2), j => o3 => Sh.Bin.put(Sh.Bin.is_test(b), Sh.Bin.op(b), i, j, ids, o3)),
        Exp.words(x), Nat.add(bw, Exp.words(y)), m, exp.put.len(x, ids, o),
        +i => +o2 => val.then.len(Sh.Exp.put(y, ids, o2), j => o3 => Sh.Bin.put(Sh.Bin.is_test(b), Sh.Bin.op(b), i, j, ids, o3),
          Exp.words(y), bw, List.length(&2, U32, Rw.Out.ws(o2)), exp.put.len(y, ids, o2),
          +j => +o3 => bin.put.len(Sh.Bin.is_test(b), Sh.Bin.op(b), i, j, ids, o3)))
      Equal.trans(Nat,
        List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Exp.put(Sh.Exp.op{b, x, y}, ids, o)))),
        Nat.add(Nat.add(Nat.add(bw, Exp.words(y)), Exp.words(x)), m),
        Nat.add(Nat.add(Exp.words(x), Nat.add(Exp.words(y), bw)), m),
        h1,
        Equal.cong(Nat, Nat, k => Nat.add(k, m), Nat.add(Nat.add(bw, Exp.words(y)), Exp.words(x)), Nat.add(Exp.words(x), Nat.add(Exp.words(y), bw)),
          Equal.trans(Nat, Nat.add(Nat.add(bw, Exp.words(y)), Exp.words(x)), Nat.add(Exp.words(x), Nat.add(bw, Exp.words(y))), Nat.add(Exp.words(x), Nat.add(Exp.words(y), bw)),
            K.add.comm(Nat.add(bw, Exp.words(y)), Exp.words(x)),
            Equal.cong(Nat, Nat, k => Nat.add(Exp.words(x), k), Nat.add(bw, Exp.words(y)), Nat.add(Exp.words(y), bw), K.add.comm(bw, Exp.words(y))))))
    case Sh.Exp.ones{+x}:
      +m = List.length(&2, U32, Rw.Out.ws(o))
      val.then.len(Sh.Exp.put(x, ids, o), i => o2 => Sh.Out.val(o2, 205, 3, [i]),
        Exp.words(x), 4n, m, exp.put.len(x, ids, o), +i => +o2 => out.val.len(o2, 205, 3, [i]))
    case Sh.Exp.pick{+c, +x, +y}:
      +m = List.length(&2, U32, Rw.Out.ws(o))
      +h1 = val.then.len(Sh.Exp.put(c, ids, o), i => o2 => Sh.Val.then(Sh.Test.put(i, ids, o2), +t => o3 => Sh.Val.then(Sh.Exp.put(x, ids, o3), +j => o4 => Sh.Val.then(Sh.Exp.put(y, ids, o4), k => o5 => Sh.Out.val(o5, 169, 3, [t, j, k])))),
        Exp.words(c), Nat.add(Nat.add(Nat.add(6n, Exp.words(y)), Exp.words(x)), 5n), m, exp.put.len(c, ids, o),
        +i => +o2 => val.then.len(Sh.Test.put(i, ids, o2), +t => o3 => Sh.Val.then(Sh.Exp.put(x, ids, o3), +j => o4 => Sh.Val.then(Sh.Exp.put(y, ids, o4), k => o5 => Sh.Out.val(o5, 169, 3, [t, j, k]))),
          5n, Nat.add(Nat.add(6n, Exp.words(y)), Exp.words(x)), List.length(&2, U32, Rw.Out.ws(o2)), out.val.len(o2, 171, 2, [i, Sh.Ids.const(ids, 0)]),
          +t => +o3 => val.then.len(Sh.Exp.put(x, ids, o3), +j => o4 => Sh.Val.then(Sh.Exp.put(y, ids, o4), k => o5 => Sh.Out.val(o5, 169, 3, [t, j, k])),
            Exp.words(x), Nat.add(6n, Exp.words(y)), List.length(&2, U32, Rw.Out.ws(o3)), exp.put.len(x, ids, o3),
            +j => +o4 => val.then.len(Sh.Exp.put(y, ids, o4), k => o5 => Sh.Out.val(o5, 169, 3, [t, j, k]),
              Exp.words(y), 6n, List.length(&2, U32, Rw.Out.ws(o4)), exp.put.len(y, ids, o4),
              +k => +o5 => out.val.len(o5, 169, 3, [t, j, k])))))
      +ew : {Nat.add(Nat.add(Nat.add(Nat.add(6n, Exp.words(y)), Exp.words(x)), 5n), Exp.words(c)) == 11n+Nat.add(Exp.words(c), Nat.add(Exp.words(x), Exp.words(y))) : Nat} =
        lin.eq([Exp.words(c), Exp.words(x), Exp.words(y)],
          Li.E.a{Li.E.a{Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{2n}}, Li.E.v{1n}}, Li.E.k{5n}}, Li.E.v{0n}},
          Li.E.a{Li.E.k{11n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, {==})
      Equal.trans(Nat,
        List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Exp.put(Sh.Exp.pick{c, x, y}, ids, o)))),
        Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(6n, Exp.words(y)), Exp.words(x)), 5n), Exp.words(c)), m),
        Nat.add(11n+Nat.add(Exp.words(c), Nat.add(Exp.words(x), Exp.words(y))), m),
        h1,
        Equal.cong(Nat, Nat, k => Nat.add(k, m),
          Nat.add(Nat.add(Nat.add(Nat.add(6n, Exp.words(y)), Exp.words(x)), 5n), Exp.words(c)),
          11n+Nat.add(Exp.words(c), Nat.add(Exp.words(x), Exp.words(y))), ew))
    case Sh.Exp.lane{}:
      +m = List.length(&2, U32, Rw.Out.ws(o))
      val.then.len(Sh.Out.val(o, 61, 4, [12]), v => o2 => Sh.Out.val(o2, 81, 3, [v, 0]),
        4n, 5n, m, out.val.len(o, 61, 4, [12]), +v => +o2 => out.val.len(o2, 81, 3, [v, 0]))

def cases.words.len(cs: Sh.Code, +i: U32, +m: U32) ->
  {List.length(&2, U32, Sh.Cases.words(cs, i, m)) == Nat.double(Cases.n(cs)) : Nat}:
  match cs:
    case Sh.Code.case{_, +rest}:
      Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Sh.Cases.words(rest, U32.inc(i), m)), Nat.double(Cases.n(rest)),
        cases.words.len(rest, U32.inc(i), m))
    case Sh.Code.end{}: {==}
    case Sh.Code.set{_, _, _}: {==}
    case Sh.Code.put{_, _, _, _}: {==}
    case Sh.Code.if{_, _, _, _}: {==}
    case Sh.Code.switch{_, _, _}: {==}

def if.put.len(+l: U32, +x: U32, +ids: Sh.Ids, +o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.If.put(l, x, ids, o))) == 14n+List.length(&2, U32, Rw.Out.ws(o)) : Nat}:
  +h0 : {List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Test.put(x, ids, Sh.Out.skip(o, 2))))) == 5n+List.length(&2, U32, Rw.Out.ws(o)) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Test.put(x, ids, Sh.Out.skip(o, 2))))),
      5n+List.length(&2, U32, Rw.Out.ws(Sh.Out.skip(o, 2))), 5n+List.length(&2, U32, Rw.Out.ws(o)),
      out.val.len(Sh.Out.skip(o, 2), 171, 2, [x, Sh.Ids.const(ids, 0)]),
      Equal.cong(Nat, Nat, k => 5n+k, List.length(&2, U32, Rw.Out.ws(Sh.Out.skip(o, 2))), List.length(&2, U32, Rw.Out.ws(o)), out.skip.len(o, 2)))
  val.out.len(Sh.Test.put(x, ids, Sh.Out.skip(o, 2)), b => o2 => Sh.Label.put(Sh.Out.ins(Sh.Out.ins(o2, 247, [l, 0]), 250, [b, U32.add(l, 1), U32.add(l, 2)]), U32.add(l, 1)),
    5n, 9n, List.length(&2, U32, Rw.Out.ws(o)), h0,
    +b => +o2 =>
      +o3 = Sh.Out.ins(o2, 247, [l, 0])
      +o4 = Sh.Out.ins(o3, 250, [b, U32.add(l, 1), U32.add(l, 2)])
      Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Label.put(o4, U32.add(l, 1)))),
        2n+List.length(&2, U32, Rw.Out.ws(o4)), 9n+List.length(&2, U32, Rw.Out.ws(o2)),
        out.ins.len(o4, 248, [U32.add(l, 1)]),
        Equal.trans(Nat, 2n+List.length(&2, U32, Rw.Out.ws(o4)), 6n+List.length(&2, U32, Rw.Out.ws(o3)), 9n+List.length(&2, U32, Rw.Out.ws(o2)),
          Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(o4)), 4n+List.length(&2, U32, Rw.Out.ws(o3)),
            out.ins.len(o3, 250, [b, U32.add(l, 1), U32.add(l, 2)])),
          Equal.cong(Nat, Nat, k => 6n+k, List.length(&2, U32, Rw.Out.ws(o3)), 3n+List.length(&2, U32, Rw.Out.ws(o2)),
            out.ins.len(o2, 247, [l, 0])))))

def out.new.len(o: Sh.Out) -> {List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Out.new(o)))) == List.length(&2, U32, Rw.Out.ws(o)) : Nat}:
  match o:
    case Sh.Out{_, _}:
      {==}

def code.out.len(c: Sh.Code, +ids: Sh.Ids, +m: U32, +i: U32, +o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.Code.out(c, ids, m, i, o))) == Nat.add(Code.words(c), List.length(&2, U32, Rw.Out.ws(o))) : Nat}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      +n0 = List.length(&2, U32, Rw.Out.ws(o))
      +h1 = val.out.len(Sh.Exp.put(e, ids, o), x => o2 => Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x]),
        Exp.words(e), 3n, n0, exp.put.len(e, ids, o), +x => +o2 => out.ins.len(o2, 62, [Sh.Ids.var(ids, v), x]))
      +h2 = Equal.trans(Nat,
        List.length(&2, U32, Rw.Out.ws(Sh.Code.out(d, ids, m, i, Sh.Val.out(Sh.Exp.put(e, ids, o), x => o2 => Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x]))))),
        Nat.add(Code.words(d), List.length(&2, U32, Rw.Out.ws(Sh.Val.out(Sh.Exp.put(e, ids, o), x => o2 => Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x]))))),
        Nat.add(Code.words(d), Nat.add(3n+Exp.words(e), n0)),
        code.out.len(d, ids, m, i, Sh.Val.out(Sh.Exp.put(e, ids, o), x => o2 => Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x]))),
        Equal.cong(Nat, Nat, k => Nat.add(Code.words(d), k),
          List.length(&2, U32, Rw.Out.ws(Sh.Val.out(Sh.Exp.put(e, ids, o), x => o2 => Sh.Out.ins(o2, 62, [Sh.Ids.var(ids, v), x])))),
          Nat.add(3n+Exp.words(e), n0), h1))
      Equal.trans(Nat,
        List.length(&2, U32, Rw.Out.ws(Sh.Code.out(Sh.Code.set{v, e, d}, ids, m, i, o))),
        Nat.add(Code.words(d), Nat.add(3n+Exp.words(e), n0)),
        Nat.add(3n+Nat.add(Exp.words(e), Code.words(d)), n0),
        h2,
        lin.eq([Exp.words(e), Code.words(d), n0],
          Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Li.E.v{2n}}},
          Li.E.a{Li.E.a{Li.E.k{3n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}, {==}))
    case Sh.Code.put{+b, +at, +e, +d}:
      +n0 = List.length(&2, U32, Rw.Out.ws(o))
      +p = Sh.Val.out(Sh.Exp.put(at, ids, o), +x => o2 => Sh.Val.out(Sh.Exp.put(e, ids, o2), +y => o3 => Sh.Val.out(Sh.Place.put(b, x, ids, o3), p0 => o4 => Sh.Out.ins(o4, 62, [p0, y, 32]))))
      +h1 = val.out.len(Sh.Exp.put(at, ids, o), +x => o2 => Sh.Val.out(Sh.Exp.put(e, ids, o2), +y => o3 => Sh.Val.out(Sh.Place.put(b, x, ids, o3), p0 => o4 => Sh.Out.ins(o4, 62, [p0, y, 32]))),
        Exp.words(at), Nat.add(10n, Exp.words(e)), n0, exp.put.len(at, ids, o),
        +x => +o2 => val.out.len(Sh.Exp.put(e, ids, o2), +y => o3 => Sh.Val.out(Sh.Place.put(b, x, ids, o3), p0 => o4 => Sh.Out.ins(o4, 62, [p0, y, 32])),
          Exp.words(e), 10n, List.length(&2, U32, Rw.Out.ws(o2)), exp.put.len(e, ids, o2),
          +y => +o3 => val.out.len(Sh.Place.put(b, x, ids, o3), p0 => o4 => Sh.Out.ins(o4, 62, [p0, y, 32]),
            6n, 4n, List.length(&2, U32, Rw.Out.ws(o3)), out.val.len(o3, 65, 9, [U32.add(14, b), Sh.Ids.const(ids, 0), x]),
            +p0 => +o4 => out.ins.len(o4, 62, [p0, y, 32]))))
      +h2 = Equal.trans(Nat,
        List.length(&2, U32, Rw.Out.ws(Sh.Code.out(d, ids, m, i, p))),
        Nat.add(Code.words(d), List.length(&2, U32, Rw.Out.ws(p))),
        Nat.add(Code.words(d), Nat.add(Nat.add(Nat.add(10n, Exp.words(e)), Exp.words(at)), n0)),
        code.out.len(d, ids, m, i, p),
        Equal.cong(Nat, Nat, k => Nat.add(Code.words(d), k), List.length(&2, U32, Rw.Out.ws(p)), Nat.add(Nat.add(Nat.add(10n, Exp.words(e)), Exp.words(at)), n0), h1))
      Equal.trans(Nat,
        List.length(&2, U32, Rw.Out.ws(Sh.Code.out(Sh.Code.put{b, at, e, d}, ids, m, i, o))),
        Nat.add(Code.words(d), Nat.add(Nat.add(Nat.add(10n, Exp.words(e)), Exp.words(at)), n0)),
        Nat.add(10n+Nat.add(Exp.words(at), Nat.add(Exp.words(e), Code.words(d))), n0),
        h2,
        lin.eq([Exp.words(at), Exp.words(e), Code.words(d), n0],
          Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.a{Li.E.a{Li.E.k{10n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.v{3n}}},
          Li.E.a{Li.E.a{Li.E.k{10n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}}, {==}))
    case Sh.Code.if{+t, +a, +b, +d}:
      +n0 = List.length(&2, U32, Rw.Out.ws(o))
      +body_w : Nat = 22n+Nat.add(Code.words(a), Nat.add(Code.words(b), Code.words(d)))
      +h1 = val.out.len(Sh.Exp.put(t, ids, o), x => o2 => Sh.Val.out(Sh.Out.new(o2), +l => o3 =>
          Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(b, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(a, ids, m, i, Sh.If.put(l, x, ids, o3)), l), U32.add(l, 2))), l), l))),
        Exp.words(t), body_w, n0, exp.put.len(t, ids, o),
        +x => +o2 =>
          Equal.trans(Nat,
            List.length(&2, U32, Rw.Out.ws(Sh.Val.out(Sh.Out.new(o2), +l => o3 =>
              Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(b, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(a, ids, m, i, Sh.If.put(l, x, ids, o3)), l), U32.add(l, 2))), l), l))))),
            Nat.add(Nat.add(body_w, 0n), List.length(&2, U32, Rw.Out.ws(o2))),
            Nat.add(body_w, List.length(&2, U32, Rw.Out.ws(o2))),
            val.out.len(Sh.Out.new(o2), +l => o3 =>
              Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(b, ids, m, i, Sh.Label.put(Sh.Goto.put(Sh.Code.out(a, ids, m, i, Sh.If.put(l, x, ids, o3)), l), U32.add(l, 2))), l), l)),
              0n, body_w, List.length(&2, U32, Rw.Out.ws(o2)), out.new.len(o2),
              +l => +o3 =>
                +q1 = Sh.If.put(l, x, ids, o3)
                +q2 = Sh.Code.out(a, ids, m, i, q1)
                +q3 = Sh.Goto.put(q2, l)
                +q4 = Sh.Label.put(q3, U32.add(l, 2))
                +q5 = Sh.Code.out(b, ids, m, i, q4)
                +q6 = Sh.Goto.put(q5, l)
                +q7 = Sh.Label.put(q6, l)
                +q8 = Sh.Code.out(d, ids, m, i, q7)
                +l1 = if.put.len(l, x, ids, o3)
                +l2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q2)), Nat.add(Code.words(a), List.length(&2, U32, Rw.Out.ws(q1))), Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3))),
                  code.out.len(a, ids, m, i, q1), Equal.cong(Nat, Nat, k => Nat.add(Code.words(a), k), List.length(&2, U32, Rw.Out.ws(q1)), 14n+List.length(&2, U32, Rw.Out.ws(o3)), l1))
                +l3 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q3)), 2n+List.length(&2, U32, Rw.Out.ws(q2)), 2n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3))),
                  out.ins.len(q2, 249, [l]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(q2)), Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3))), l2))
                +l4 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q4)), 2n+List.length(&2, U32, Rw.Out.ws(q3)), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3))),
                  out.ins.len(q3, 248, [U32.add(l, 2)]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(q3)), 2n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3))), l3))
                +l5 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q5)), Nat.add(Code.words(b), List.length(&2, U32, Rw.Out.ws(q4))), Nat.add(Code.words(b), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3)))),
                  code.out.len(b, ids, m, i, q4), Equal.cong(Nat, Nat, k => Nat.add(Code.words(b), k), List.length(&2, U32, Rw.Out.ws(q4)), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3))), l4))
                +l6 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q6)), 2n+List.length(&2, U32, Rw.Out.ws(q5)), 2n+Nat.add(Code.words(b), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3)))),
                  out.ins.len(q5, 249, [l]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(q5)), Nat.add(Code.words(b), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3)))), l5))
                +l7 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q7)), 2n+List.length(&2, U32, Rw.Out.ws(q6)), 4n+Nat.add(Code.words(b), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3)))),
                  out.ins.len(q6, 248, [l]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(q6)), 2n+Nat.add(Code.words(b), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3)))), l6))
                +l8 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q8)), Nat.add(Code.words(d), List.length(&2, U32, Rw.Out.ws(q7))), Nat.add(Code.words(d), 4n+Nat.add(Code.words(b), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3))))),
                  code.out.len(d, ids, m, i, q7), Equal.cong(Nat, Nat, k => Nat.add(Code.words(d), k), List.length(&2, U32, Rw.Out.ws(q7)), 4n+Nat.add(Code.words(b), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3)))), l7))
                Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q8)),
                  Nat.add(Code.words(d), 4n+Nat.add(Code.words(b), 4n+Nat.add(Code.words(a), 14n+List.length(&2, U32, Rw.Out.ws(o3))))),
                  Nat.add(body_w, List.length(&2, U32, Rw.Out.ws(o3))), l8,
                  lin.eq([Code.words(a), Code.words(b), Code.words(d), List.length(&2, U32, Rw.Out.ws(o3))],
                    Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{14n}, Li.E.v{3n}}}}}}},
                    Li.E.a{Li.E.a{Li.E.k{22n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}}, {==}))),
            Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, Rw.Out.ws(o2))), Nat.add(body_w, 0n), body_w, K.add.zero(body_w))))
      Equal.trans(Nat,
        List.length(&2, U32, Rw.Out.ws(Sh.Code.out(Sh.Code.if{t, a, b, d}, ids, m, i, o))),
        Nat.add(Nat.add(body_w, Exp.words(t)), n0),
        Nat.add(22n+Nat.add(Exp.words(t), Nat.add(Code.words(a), Nat.add(Code.words(b), Code.words(d)))), n0),
        h1,
        lin.eq([Exp.words(t), Code.words(a), Code.words(b), Code.words(d), n0],
          Li.E.a{Li.E.a{Li.E.a{Li.E.k{22n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Li.E.v{0n}}, Li.E.v{4n}},
          Li.E.a{Li.E.a{Li.E.k{22n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Li.E.v{4n}}, {==}))
    case Sh.Code.switch{+e, +cs, +d}:
      +n0 = List.length(&2, U32, Rw.Out.ws(o))
      +body_w : Nat = 8n+Nat.add(Nat.double(Cases.n(cs)), Nat.add(Code.words(cs), Code.words(d)))
      +h1 = val.out.len(Sh.Exp.put(e, ids, o), +x => o2 => Sh.Val.out(Sh.Out.new(o2), +l => o3 =>
          Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Code.out(cs, ids, l, l, Sh.Out.ins(Sh.Out.ins(Sh.Out.skip(o3, Sh.Cases.count(cs)), 247, [l, 0]), 251, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}})), l))),
        Exp.words(e), body_w, n0, exp.put.len(e, ids, o),
        +x => +o2 =>
          Equal.trans(Nat,
            List.length(&2, U32, Rw.Out.ws(Sh.Val.out(Sh.Out.new(o2), +l => o3 =>
              Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Code.out(cs, ids, l, l, Sh.Out.ins(Sh.Out.ins(Sh.Out.skip(o3, Sh.Cases.count(cs)), 247, [l, 0]), 251, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}})), l))))),
            Nat.add(Nat.add(body_w, 0n), List.length(&2, U32, Rw.Out.ws(o2))),
            Nat.add(body_w, List.length(&2, U32, Rw.Out.ws(o2))),
            val.out.len(Sh.Out.new(o2), +l => o3 =>
              Sh.Code.out(d, ids, m, i, Sh.Label.put(Sh.Code.out(cs, ids, l, l, Sh.Out.ins(Sh.Out.ins(Sh.Out.skip(o3, Sh.Cases.count(cs)), 247, [l, 0]), 251, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}})), l)),
              0n, body_w, List.length(&2, U32, Rw.Out.ws(o2)), out.new.len(o2),
              +l => +o3 =>
                +q0 = Sh.Out.skip(o3, Sh.Cases.count(cs))
                +q1 = Sh.Out.ins(q0, 247, [l, 0])
                +q2 = Sh.Out.ins(q1, 251, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}})
                +q3 = Sh.Code.out(cs, ids, l, l, q2)
                +q4 = Sh.Label.put(q3, l)
                +q5 = Sh.Code.out(d, ids, m, i, q4)
                +l1 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q1)), 3n+List.length(&2, U32, Rw.Out.ws(q0)), 3n+List.length(&2, U32, Rw.Out.ws(o3)),
                  out.ins.len(q0, 247, [l, 0]), Equal.cong(Nat, Nat, k => 3n+k, List.length(&2, U32, Rw.Out.ws(q0)), List.length(&2, U32, Rw.Out.ws(o3)), out.skip.len(o3, Sh.Cases.count(cs))))
                +l2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q2)), 3n+Nat.add(List.length(&2, U32, Sh.Cases.words(cs, 0, l)), List.length(&2, U32, Rw.Out.ws(q1))), 3n+Nat.add(Nat.double(Cases.n(cs)), 3n+List.length(&2, U32, Rw.Out.ws(o3))),
                  out.ins.len(q1, 251, Con{x, Con{l, Sh.Cases.words(cs, 0, l)}}),
                  Equal.trans(Nat, 3n+Nat.add(List.length(&2, U32, Sh.Cases.words(cs, 0, l)), List.length(&2, U32, Rw.Out.ws(q1))),
                    3n+Nat.add(Nat.double(Cases.n(cs)), List.length(&2, U32, Rw.Out.ws(q1))),
                    3n+Nat.add(Nat.double(Cases.n(cs)), 3n+List.length(&2, U32, Rw.Out.ws(o3))),
                    Equal.cong(Nat, Nat, k => 3n+Nat.add(k, List.length(&2, U32, Rw.Out.ws(q1))), List.length(&2, U32, Sh.Cases.words(cs, 0, l)), Nat.double(Cases.n(cs)), cases.words.len(cs, 0, l)),
                    Equal.cong(Nat, Nat, k => 3n+Nat.add(Nat.double(Cases.n(cs)), k), List.length(&2, U32, Rw.Out.ws(q1)), 3n+List.length(&2, U32, Rw.Out.ws(o3)), l1)))
                +l3 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q3)), Nat.add(Code.words(cs), List.length(&2, U32, Rw.Out.ws(q2))), Nat.add(Code.words(cs), 3n+Nat.add(Nat.double(Cases.n(cs)), 3n+List.length(&2, U32, Rw.Out.ws(o3)))),
                  code.out.len(cs, ids, l, l, q2), Equal.cong(Nat, Nat, k => Nat.add(Code.words(cs), k), List.length(&2, U32, Rw.Out.ws(q2)), 3n+Nat.add(Nat.double(Cases.n(cs)), 3n+List.length(&2, U32, Rw.Out.ws(o3))), l2))
                +l4 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q4)), 2n+List.length(&2, U32, Rw.Out.ws(q3)), 2n+Nat.add(Code.words(cs), 3n+Nat.add(Nat.double(Cases.n(cs)), 3n+List.length(&2, U32, Rw.Out.ws(o3)))),
                  out.ins.len(q3, 248, [l]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(q3)), Nat.add(Code.words(cs), 3n+Nat.add(Nat.double(Cases.n(cs)), 3n+List.length(&2, U32, Rw.Out.ws(o3)))), l3))
                +l5 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q5)), Nat.add(Code.words(d), List.length(&2, U32, Rw.Out.ws(q4))), Nat.add(Code.words(d), 2n+Nat.add(Code.words(cs), 3n+Nat.add(Nat.double(Cases.n(cs)), 3n+List.length(&2, U32, Rw.Out.ws(o3))))),
                  code.out.len(d, ids, m, i, q4), Equal.cong(Nat, Nat, k => Nat.add(Code.words(d), k), List.length(&2, U32, Rw.Out.ws(q4)), 2n+Nat.add(Code.words(cs), 3n+Nat.add(Nat.double(Cases.n(cs)), 3n+List.length(&2, U32, Rw.Out.ws(o3)))), l4))
                Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q5)),
                  Nat.add(Code.words(d), 2n+Nat.add(Code.words(cs), 3n+Nat.add(Nat.double(Cases.n(cs)), 3n+List.length(&2, U32, Rw.Out.ws(o3))))),
                  Nat.add(body_w, List.length(&2, U32, Rw.Out.ws(o3))), l5,
                  lin.eq([Nat.double(Cases.n(cs)), Code.words(cs), Code.words(d), List.length(&2, U32, Rw.Out.ws(o3))],
                    Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{3n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{3n}}}}}}},
                    Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}}, {==}))),
            Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, Rw.Out.ws(o2))), Nat.add(body_w, 0n), body_w, K.add.zero(body_w))))
      Equal.trans(Nat,
        List.length(&2, U32, Rw.Out.ws(Sh.Code.out(Sh.Code.switch{e, cs, d}, ids, m, i, o))),
        Nat.add(Nat.add(body_w, Exp.words(e)), n0),
        Nat.add(8n+Nat.add(Exp.words(e), Nat.add(Nat.double(Cases.n(cs)), Nat.add(Code.words(cs), Code.words(d)))), n0),
        h1,
        lin.eq([Exp.words(e), Nat.double(Cases.n(cs)), Code.words(cs), Code.words(d), n0],
          Li.E.a{Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Li.E.v{0n}}, Li.E.v{4n}},
          Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Li.E.v{4n}}, {==}))
    case Sh.Code.case{+a, +cs}:
      +n0 = List.length(&2, U32, Rw.Out.ws(o))
      +q1 = Sh.Label.put(o, U32.inc(i))
      +q2 = Sh.Code.out(a, ids, m, i, q1)
      +q3 = Sh.Goto.put(q2, m)
      +q4 = Sh.Code.out(cs, ids, m, U32.inc(i), q3)
      +l1 = out.ins.len(o, 248, [U32.inc(i)])
      +l2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q2)), Nat.add(Code.words(a), List.length(&2, U32, Rw.Out.ws(q1))), Nat.add(Code.words(a), 2n+n0),
        code.out.len(a, ids, m, i, q1), Equal.cong(Nat, Nat, k => Nat.add(Code.words(a), k), List.length(&2, U32, Rw.Out.ws(q1)), 2n+n0, l1))
      +l3 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q3)), 2n+List.length(&2, U32, Rw.Out.ws(q2)), 2n+Nat.add(Code.words(a), 2n+n0),
        out.ins.len(q2, 249, [m]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(q2)), Nat.add(Code.words(a), 2n+n0), l2))
      +l4 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q4)), Nat.add(Code.words(cs), List.length(&2, U32, Rw.Out.ws(q3))), Nat.add(Code.words(cs), 2n+Nat.add(Code.words(a), 2n+n0)),
        code.out.len(cs, ids, m, U32.inc(i), q3), Equal.cong(Nat, Nat, k => Nat.add(Code.words(cs), k), List.length(&2, U32, Rw.Out.ws(q3)), 2n+Nat.add(Code.words(a), 2n+n0), l3))
      Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q4)),
        Nat.add(Code.words(cs), 2n+Nat.add(Code.words(a), 2n+n0)),
        Nat.add(4n+Nat.add(Code.words(a), Code.words(cs)), n0), l4,
        lin.eq([Code.words(a), Code.words(cs), n0],
          Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}}},
          Li.E.a{Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}, {==}))

def consts.put.len(ks: List<&2, U32>, +id: U32, +o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.Consts.put(ks, id, o))) == Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), List.length(&2, U32, Rw.Out.ws(o))) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +o1 = Sh.Out.ins(o, 43, [3, id, k])
      +h1 = out.ins.len(o, 43, [3, id, k])
      +h2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Consts.put(rest, U32.inc(id), o1))),
        Nat.add(Nat.mul(List.length(&2, U32, rest), 4n), List.length(&2, U32, Rw.Out.ws(o1))),
        Nat.add(Nat.mul(List.length(&2, U32, rest), 4n), 4n+List.length(&2, U32, Rw.Out.ws(o))),
        consts.put.len(rest, U32.inc(id), o1),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(List.length(&2, U32, rest), 4n), z), List.length(&2, U32, Rw.Out.ws(o1)), 4n+List.length(&2, U32, Rw.Out.ws(o)), h1))
      Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Consts.put(Con{k, rest}, id, o))),
        Nat.add(Nat.mul(List.length(&2, U32, rest), 4n), 4n+List.length(&2, U32, Rw.Out.ws(o))),
        Nat.add(4n+Nat.mul(List.length(&2, U32, rest), 4n), List.length(&2, U32, Rw.Out.ws(o))), h2,
        lin.eq([Nat.mul(List.length(&2, U32, rest), 4n), List.length(&2, U32, Rw.Out.ws(o))],
          Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{4n}, Li.E.v{1n}}},
          Li.E.a{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Li.E.v{1n}}, {==}))

def vars.put.len(m: Nat, +id: U32, +o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.Vars.put(m, id, o))) == Nat.add(Nat.mul(m, 4n), List.length(&2, U32, Rw.Out.ws(o))) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n++p:
      +o1 = Sh.Out.ins(o, 59, [10, id, 7])
      +h1 = out.ins.len(o, 59, [10, id, 7])
      +h2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Vars.put(p, U32.inc(id), o1))),
        Nat.add(Nat.mul(p, 4n), List.length(&2, U32, Rw.Out.ws(o1))),
        Nat.add(Nat.mul(p, 4n), 4n+List.length(&2, U32, Rw.Out.ws(o))),
        vars.put.len(p, U32.inc(id), o1),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(p, 4n), z), List.length(&2, U32, Rw.Out.ws(o1)), 4n+List.length(&2, U32, Rw.Out.ws(o)), h1))
      Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Vars.put(1n+p, id, o))),
        Nat.add(Nat.mul(p, 4n), 4n+List.length(&2, U32, Rw.Out.ws(o))),
        Nat.add(4n+Nat.mul(p, 4n), List.length(&2, U32, Rw.Out.ws(o))), h2,
        lin.eq([Nat.mul(p, 4n), List.length(&2, U32, Rw.Out.ws(o))],
          Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{4n}, Li.E.v{1n}}},
          Li.E.a{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Li.E.v{1n}}, {==}))

def vars.clear.len(m: Nat, +id: U32, +zero: U32, +o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.Vars.clear(m, id, zero, o))) == Nat.add(Nat.mul(m, 3n), List.length(&2, U32, Rw.Out.ws(o))) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n++p:
      +o1 = Sh.Out.ins(o, 62, [id, zero])
      +h1 = out.ins.len(o, 62, [id, zero])
      +h2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Vars.clear(p, U32.inc(id), zero, o1))),
        Nat.add(Nat.mul(p, 3n), List.length(&2, U32, Rw.Out.ws(o1))),
        Nat.add(Nat.mul(p, 3n), 3n+List.length(&2, U32, Rw.Out.ws(o))),
        vars.clear.len(p, U32.inc(id), zero, o1),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(p, 3n), z), List.length(&2, U32, Rw.Out.ws(o1)), 3n+List.length(&2, U32, Rw.Out.ws(o)), h1))
      Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Vars.clear(1n+p, id, zero, o))),
        Nat.add(Nat.mul(p, 3n), 3n+List.length(&2, U32, Rw.Out.ws(o))),
        Nat.add(3n+Nat.mul(p, 3n), List.length(&2, U32, Rw.Out.ws(o))), h2,
        lin.eq([Nat.mul(p, 3n), List.length(&2, U32, Rw.Out.ws(o))],
          Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}},
          Li.E.a{Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Li.E.v{1n}}, {==}))

def head.put.len(n: U32) -> {List.length(&2, U32, Rw.Out.ws(Sh.Head.put(Sh.Out{n, Nil{}}))) == 108n : Nat}:
  {==}

def globals.put.len(o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.Globals.put(o))) == 20n+List.length(&2, U32, Rw.Out.ws(o)) : Nat}:
  match o:
    case Sh.Out{_, _}:
      {==}

def loop.put.len(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.Loop.put(h, t, b, c, ids, o))) == 29n+Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), List.length(&2, U32, Rw.Out.ws(o))))) : Nat}:
  +n0 = List.length(&2, U32, Rw.Out.ws(o))
  +q0 = Sh.Label.put(Sh.Goto.put(Sh.Out.skip(o, 3), h), h)
  +lq0 : {List.length(&2, U32, Rw.Out.ws(q0)) == 4n+n0 : Nat} =
    Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q0)), 2n+List.length(&2, U32, Rw.Out.ws(Sh.Goto.put(Sh.Out.skip(o, 3), h))), 4n+n0,
      out.ins.len(Sh.Goto.put(Sh.Out.skip(o, 3), h), 248, [h]),
      Equal.trans(Nat, 2n+List.length(&2, U32, Rw.Out.ws(Sh.Goto.put(Sh.Out.skip(o, 3), h))), 4n+List.length(&2, U32, Rw.Out.ws(Sh.Out.skip(o, 3))), 4n+n0,
        Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(Sh.Goto.put(Sh.Out.skip(o, 3), h))), 2n+List.length(&2, U32, Rw.Out.ws(Sh.Out.skip(o, 3))), out.ins.len(Sh.Out.skip(o, 3), 249, [h])),
        Equal.cong(Nat, Nat, k => 4n+k, List.length(&2, U32, Rw.Out.ws(Sh.Out.skip(o, 3))), n0, out.skip.len(o, 3))))
  +o1 = Sh.Val.out(Sh.Exp.put(t, ids, q0), x => o2 => Sh.Val.out(Sh.Test.put(x, ids, o2), y => o3 => Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)])))
  +h1 = val.out.len(Sh.Exp.put(t, ids, q0), x => o2 => Sh.Val.out(Sh.Test.put(x, ids, o2), y => o3 => Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)])),
    Exp.words(t), 13n, List.length(&2, U32, Rw.Out.ws(q0)), exp.put.len(t, ids, q0),
    +x => +o2 => val.out.len(Sh.Test.put(x, ids, o2), y => o3 => Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)]),
      5n, 8n, List.length(&2, U32, Rw.Out.ws(o2)), out.val.len(o2, 171, 2, [x, Sh.Ids.const(ids, 0)]),
      +y => +o3 => Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Out.ins(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)]))),
        4n+List.length(&2, U32, Rw.Out.ws(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]))), 8n+List.length(&2, U32, Rw.Out.ws(o3)),
        out.ins.len(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)]),
        Equal.cong(Nat, Nat, k => 4n+k, List.length(&2, U32, Rw.Out.ws(Sh.Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]))), 4n+List.length(&2, U32, Rw.Out.ws(o3)),
          out.ins.len(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0])))))
  +lo1 : {List.length(&2, U32, Rw.Out.ws(o1)) == 17n+Nat.add(Exp.words(t), n0) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(o1)), Nat.add(13n+Exp.words(t), List.length(&2, U32, Rw.Out.ws(q0))), 17n+Nat.add(Exp.words(t), n0), h1,
      Equal.trans(Nat, Nat.add(13n+Exp.words(t), List.length(&2, U32, Rw.Out.ws(q0))), Nat.add(13n+Exp.words(t), 4n+n0), 17n+Nat.add(Exp.words(t), n0),
        Equal.cong(Nat, Nat, k => Nat.add(13n+Exp.words(t), k), List.length(&2, U32, Rw.Out.ws(q0)), 4n+n0, lq0),
        lin.eq([Exp.words(t), n0], Li.E.a{Li.E.a{Li.E.k{13n}, Li.E.v{0n}}, Li.E.a{Li.E.k{4n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{17n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, {==})))
  +p1 = Sh.Label.put(o1, U32.add(h, 1))
  +p2 = Sh.Code.out(b, ids, 0, 0, p1)
  +p3 = Sh.Goto.put(p2, U32.add(h, 2))
  +p4 = Sh.Label.put(p3, U32.add(h, 2))
  +o2 = Sh.Goto.put(p4, h)
  +p5 = Sh.Label.put(o2, U32.add(h, 3))
  +p6 = Sh.Code.out(c, ids, 0, 0, p5)
  +p7 = Sh.Out.ins(p6, 253, Nil{})
  +p8 = Sh.Out.ins(p7, 56, Nil{})
  +lp1 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(p1)), 2n+List.length(&2, U32, Rw.Out.ws(o1)), 19n+Nat.add(Exp.words(t), n0),
    out.ins.len(o1, 248, [U32.add(h, 1)]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(o1)), 17n+Nat.add(Exp.words(t), n0), lo1))
  +lp2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(p2)), Nat.add(Code.words(b), List.length(&2, U32, Rw.Out.ws(p1))), Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)),
    code.out.len(b, ids, 0, 0, p1), Equal.cong(Nat, Nat, k => Nat.add(Code.words(b), k), List.length(&2, U32, Rw.Out.ws(p1)), 19n+Nat.add(Exp.words(t), n0), lp1))
  +lp3 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(p3)), 2n+List.length(&2, U32, Rw.Out.ws(p2)), 2n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)),
    out.ins.len(p2, 249, [U32.add(h, 2)]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(p2)), Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)), lp2))
  +lp4 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(p4)), 2n+List.length(&2, U32, Rw.Out.ws(p3)), 4n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)),
    out.ins.len(p3, 248, [U32.add(h, 2)]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(p3)), 2n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)), lp3))
  +lo2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(o2)), 2n+List.length(&2, U32, Rw.Out.ws(p4)), 6n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)),
    out.ins.len(p4, 249, [h]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(p4)), 4n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)), lp4))
  +lp5 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(p5)), 2n+List.length(&2, U32, Rw.Out.ws(o2)), 8n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)),
    out.ins.len(o2, 248, [U32.add(h, 3)]), Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, U32, Rw.Out.ws(o2)), 6n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)), lo2))
  +lp6 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(p6)), Nat.add(Code.words(c), List.length(&2, U32, Rw.Out.ws(p5))), Nat.add(Code.words(c), 8n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0))),
    code.out.len(c, ids, 0, 0, p5), Equal.cong(Nat, Nat, k => Nat.add(Code.words(c), k), List.length(&2, U32, Rw.Out.ws(p5)), 8n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0)), lp5))
  +lp7 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(p7)), 1n+List.length(&2, U32, Rw.Out.ws(p6)), 1n+Nat.add(Code.words(c), 8n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0))),
    out.ins.len(p6, 253, Nil{}), Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, U32, Rw.Out.ws(p6)), Nat.add(Code.words(c), 8n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0))), lp6))
  +lp8 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(p8)), 1n+List.length(&2, U32, Rw.Out.ws(p7)), 2n+Nat.add(Code.words(c), 8n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0))),
    out.ins.len(p7, 56, Nil{}), Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, U32, Rw.Out.ws(p7)), 1n+Nat.add(Code.words(c), 8n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0))), lp7))
  Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(p8)),
    2n+Nat.add(Code.words(c), 8n+Nat.add(Code.words(b), 19n+Nat.add(Exp.words(t), n0))),
    29n+Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), n0))), lp8,
    lin.eq([Exp.words(t), Code.words(b), Code.words(c), n0],
      Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{19n}, Li.E.a{Li.E.v{0n}, Li.E.v{3n}}}}}}},
      Li.E.a{Li.E.k{29n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, {==}))

def main.put.len(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +o: Sh.Out) ->
  {List.length(&2, U32, Rw.Out.ws(Sh.Main.put(n, a, t, b, c, ids, o))) ==
   36n+Nat.add(Nat.mul(U32.to_nat(n), 4n), Nat.add(Nat.mul(U32.to_nat(n), 3n), Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), List.length(&2, U32, Rw.Out.ws(o)))))))) : Nat}:
  +n0 = List.length(&2, U32, Rw.Out.ws(o))
  +nv = U32.to_nat(n)
  +body_w : Nat = 31n+Nat.add(Nat.mul(nv, 4n), Nat.add(Nat.mul(nv, 3n), Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Code.words(c))))))
  +h0 : {List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Out.new(Sh.Out.ins(o, 54, [1, 13, 0, 11]))))) == 5n+n0 : Nat} =
    Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Out.new(Sh.Out.ins(o, 54, [1, 13, 0, 11]))))),
      List.length(&2, U32, Rw.Out.ws(Sh.Out.ins(o, 54, [1, 13, 0, 11]))), 5n+n0,
      out.new.len(Sh.Out.ins(o, 54, [1, 13, 0, 11])), out.ins.len(o, 54, [1, 13, 0, 11]))
  +h1 = val.out.len(Sh.Out.new(Sh.Out.ins(o, 54, [1, 13, 0, 11])),
    l => o1 => Sh.Val.out(Sh.Out.new(Sh.Code.out(a, ids, 0, 0, Sh.Vars.clear(nv, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Sh.Vars.put(nv, Sh.Ids.var(ids, 0), Sh.Label.put(o1, l))))), h => o2 => Sh.Loop.put(h, t, b, c, ids, o2)),
    5n, body_w, n0, h0,
    +l => +o1 =>
      +q1 = Sh.Label.put(o1, l)
      +q2 = Sh.Vars.put(nv, Sh.Ids.var(ids, 0), q1)
      +q3 = Sh.Vars.clear(nv, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), q2)
      +q4 = Sh.Code.out(a, ids, 0, 0, q3)
      +m1 = List.length(&2, U32, Rw.Out.ws(o1))
      +lq1 = out.ins.len(o1, 248, [l])
      +lq2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q2)), Nat.add(Nat.mul(nv, 4n), List.length(&2, U32, Rw.Out.ws(q1))), Nat.add(Nat.mul(nv, 4n), 2n+m1),
        vars.put.len(nv, Sh.Ids.var(ids, 0), q1), Equal.cong(Nat, Nat, k => Nat.add(Nat.mul(nv, 4n), k), List.length(&2, U32, Rw.Out.ws(q1)), 2n+m1, lq1))
      +lq3 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q3)), Nat.add(Nat.mul(nv, 3n), List.length(&2, U32, Rw.Out.ws(q2))), Nat.add(Nat.mul(nv, 3n), Nat.add(Nat.mul(nv, 4n), 2n+m1)),
        vars.clear.len(nv, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), q2), Equal.cong(Nat, Nat, k => Nat.add(Nat.mul(nv, 3n), k), List.length(&2, U32, Rw.Out.ws(q2)), Nat.add(Nat.mul(nv, 4n), 2n+m1), lq2))
      +lq4 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q4)), Nat.add(Code.words(a), List.length(&2, U32, Rw.Out.ws(q3))), Nat.add(Code.words(a), Nat.add(Nat.mul(nv, 3n), Nat.add(Nat.mul(nv, 4n), 2n+m1))),
        code.out.len(a, ids, 0, 0, q3), Equal.cong(Nat, Nat, k => Nat.add(Code.words(a), k), List.length(&2, U32, Rw.Out.ws(q3)), Nat.add(Nat.mul(nv, 3n), Nat.add(Nat.mul(nv, 4n), 2n+m1)), lq3))
      +lnw = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Val.o(Sh.Out.new(q4)))), List.length(&2, U32, Rw.Out.ws(q4)),
        Nat.add(2n+Nat.add(Code.words(a), Nat.add(Nat.mul(nv, 3n), Nat.mul(nv, 4n))), m1),
        out.new.len(q4),
        Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(q4)), Nat.add(Code.words(a), Nat.add(Nat.mul(nv, 3n), Nat.add(Nat.mul(nv, 4n), 2n+m1))),
          Nat.add(2n+Nat.add(Code.words(a), Nat.add(Nat.mul(nv, 3n), Nat.mul(nv, 4n))), m1), lq4,
          lin.eq([Code.words(a), Nat.mul(nv, 3n), Nat.mul(nv, 4n), m1],
            Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{2n}, Li.E.v{3n}}}}},
            Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}}, {==})))
      +h2 = val.out.len(Sh.Out.new(q4), h => o2 => Sh.Loop.put(h, t, b, c, ids, o2),
        2n+Nat.add(Code.words(a), Nat.add(Nat.mul(nv, 3n), Nat.mul(nv, 4n))),
        29n+Nat.add(Exp.words(t), Nat.add(Code.words(b), Code.words(c))), m1, lnw,
        +h => +o2 => Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Loop.put(h, t, b, c, ids, o2))),
          29n+Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), List.length(&2, U32, Rw.Out.ws(o2))))),
          Nat.add(29n+Nat.add(Exp.words(t), Nat.add(Code.words(b), Code.words(c))), List.length(&2, U32, Rw.Out.ws(o2))),
          loop.put.len(h, t, b, c, ids, o2),
          lin.eq([Exp.words(t), Code.words(b), Code.words(c), List.length(&2, U32, Rw.Out.ws(o2))],
            Li.E.a{Li.E.k{29n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}},
            Li.E.a{Li.E.a{Li.E.k{29n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}}, {==})))
      Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Val.out(Sh.Out.new(q4), h => o2 => Sh.Loop.put(h, t, b, c, ids, o2)))),
        Nat.add(Nat.add(29n+Nat.add(Exp.words(t), Nat.add(Code.words(b), Code.words(c))), 2n+Nat.add(Code.words(a), Nat.add(Nat.mul(nv, 3n), Nat.mul(nv, 4n)))), m1),
        Nat.add(body_w, m1), h2,
        lin.eq([Nat.mul(nv, 4n), Nat.mul(nv, 3n), Code.words(a), Exp.words(t), Code.words(b), Code.words(c), m1],
          Li.E.a{Li.E.a{Li.E.a{Li.E.k{29n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}}}, Li.E.v{6n}},
          Li.E.a{Li.E.a{Li.E.k{31n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}}}}, Li.E.v{6n}}, {==})))
  Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(Sh.Main.put(n, a, t, b, c, ids, o))),
    Nat.add(Nat.add(body_w, 5n), n0),
    36n+Nat.add(Nat.mul(nv, 4n), Nat.add(Nat.mul(nv, 3n), Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), n0)))))), h1,
    lin.eq([Nat.mul(nv, 4n), Nat.mul(nv, 3n), Code.words(a), Exp.words(t), Code.words(b), Code.words(c), n0],
      Li.E.a{Li.E.a{Li.E.a{Li.E.k{31n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}}}}, Li.E.k{5n}}, Li.E.v{6n}},
      Li.E.a{Li.E.k{36n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}}}}}}, {==}))

def out.words.len(o: Sh.Out) -> {List.length(&2, U32, Sh.Out.words(o)) == 5n+List.length(&2, U32, Rw.Out.ws(o)) : Nat}:
  match o:
    case Sh.Out{_, +ws}:
      Equal.cong(Nat, Nat, k => 5n+k, List.length(&2, U32, List.reverse(&2, U32, ws)), List.length(&2, U32, ws), rev.len(ws))

def Shader.total(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>) -> Nat:
  169n+Nat.add(Nat.mul(U32.to_nat(n), 4n), Nat.add(Nat.mul(U32.to_nat(n), 3n), Nat.add(Nat.mul(List.length(&2, U32, ks), 4n),
    Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Code.words(c)))))))

def shader.put.len(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>) ->
  {List.length(&2, U32, Sh.Shader.put(n, a, t, b, c, ks)) == Shader.total(n, a, t, b, c, ks) : Nat}:
  +vars = U32.add(Sh.Id.consts(), U32.from_nat(List.length(&2, U32, ks)))
  +o0 = Sh.Head.put(Sh.Out{U32.add(vars, n), Nil{}})
  +o1 = Sh.Consts.put(ks, Sh.Id.consts(), o0)
  +o2 = Sh.Globals.put(o1)
  +o3 = Sh.Main.put(n, a, t, b, c, Sh.Ids{ks, vars}, o2)
  +lo0 = head.put.len(U32.add(vars, n))
  +lo1 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(o1)), Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), List.length(&2, U32, Rw.Out.ws(o0))),
    Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), 108n),
    consts.put.len(ks, Sh.Id.consts(), o0), Equal.cong(Nat, Nat, k => Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), k), List.length(&2, U32, Rw.Out.ws(o0)), 108n, lo0))
  +lo2 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(o2)), 20n+List.length(&2, U32, Rw.Out.ws(o1)), 20n+Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), 108n),
    globals.put.len(o1), Equal.cong(Nat, Nat, k => 20n+k, List.length(&2, U32, Rw.Out.ws(o1)), Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), 108n), lo1))
  +lo3 = Equal.trans(Nat, List.length(&2, U32, Rw.Out.ws(o3)),
    36n+Nat.add(Nat.mul(U32.to_nat(n), 4n), Nat.add(Nat.mul(U32.to_nat(n), 3n), Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), List.length(&2, U32, Rw.Out.ws(o2)))))))),
    36n+Nat.add(Nat.mul(U32.to_nat(n), 4n), Nat.add(Nat.mul(U32.to_nat(n), 3n), Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), 20n+Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), 108n))))))),
    main.put.len(n, a, t, b, c, Sh.Ids{ks, vars}, o2),
    Equal.cong(Nat, Nat, k => 36n+Nat.add(Nat.mul(U32.to_nat(n), 4n), Nat.add(Nat.mul(U32.to_nat(n), 3n), Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), k)))))),
      List.length(&2, U32, Rw.Out.ws(o2)), 20n+Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), 108n), lo2))
  Equal.trans(Nat, List.length(&2, U32, Sh.Out.words(o3)), 5n+List.length(&2, U32, Rw.Out.ws(o3)), Shader.total(n, a, t, b, c, ks),
    out.words.len(o3),
    Equal.trans(Nat, 5n+List.length(&2, U32, Rw.Out.ws(o3)),
      5n+(36n+Nat.add(Nat.mul(U32.to_nat(n), 4n), Nat.add(Nat.mul(U32.to_nat(n), 3n), Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), 20n+Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), 108n)))))))),
      Shader.total(n, a, t, b, c, ks),
      Equal.cong(Nat, Nat, k => 5n+k, List.length(&2, U32, Rw.Out.ws(o3)),
        36n+Nat.add(Nat.mul(U32.to_nat(n), 4n), Nat.add(Nat.mul(U32.to_nat(n), 3n), Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Nat.add(Code.words(c), 20n+Nat.add(Nat.mul(List.length(&2, U32, ks), 4n), 108n))))))), lo3),
      lin.eq([Nat.mul(U32.to_nat(n), 4n), Nat.mul(U32.to_nat(n), 3n), Nat.mul(List.length(&2, U32, ks), 4n), Code.words(a), Exp.words(t), Code.words(b), Code.words(c)],
        Li.E.a{Li.E.k{5n}, Li.E.a{Li.E.k{36n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.k{20n}, Li.E.a{Li.E.v{2n}, Li.E.k{108n}}}}}}}}}}},
        Li.E.a{Li.E.k{169n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}}}}}}, {==})))

def machine.words.len() ->
  {List.length(&2, U32, Ma.Machine.words()) == Shader.total(Ma.Vars.count(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), Ks.KS()) : Nat}:
  +a = Ks.A(Ma.Machine.shader())
  +t = Ks.T(Ma.Machine.shader())
  +b = Ma.Turn()
  +c = Ks.Z(Ma.Machine.shader())
  +s : Sh.Shader = Sh.Shader{Ma.Vars.count(), a, t, b, c}
  +e1 : {Ma.Machine.words() == Sh.Shader.put(Ma.Vars.count(), a, t, b, c, Ks.KS()) : List<&2, U32>} =
    Equal.trans(List<&2, U32>, Ma.Machine.words(), Sh.Out.words(Rw.Shader.out(a, t, b, c)), Sh.Shader.put(Ma.Vars.count(), a, t, b, c, Ks.KS()),
      Rw.machine.words.eq(), Equal.sym(List<&2, U32>, Sh.Shader.put(Ma.Vars.count(), a, t, b, c, Ks.KS()), Sh.Out.words(Rw.Shader.out(a, t, b, c)), Rw.shader.put.open(a, t, b, c)))
  Equal.trans(Nat, List.length(&2, U32, Ma.Machine.words()), List.length(&2, U32, Sh.Shader.put(Ma.Vars.count(), a, t, b, c, Ks.KS())), Shader.total(Ma.Vars.count(), a, t, b, c, Ks.KS()),
    Equal.cong(List<&2, U32>, Nat, ws => List.length(&2, U32, ws), Ma.Machine.words(), Sh.Shader.put(Ma.Vars.count(), a, t, b, c, Ks.KS()), e1),
    shader.put.len(Ma.Vars.count(), a, t, b, c, Ks.KS()))

# Universal bound: Single() <= len(Ma.Machine.words()), proved structurally without unfolding Ma.Machine.shader()
# ---------------------------------------------------------------------------------------------------------------

def max.le(+a: Nat, +b: Nat, +c: Nat, ha: L.Le(a, c), hb: L.Le(b, c)) -> L.Le(Nat.max(a, b), c):
  match a b ha hb:
    case 0n _ _ hb0:
      hb0
    case 1n+p 0n ha0 _:
      ha0
    case 1n++p 1n++q ha0 hb0:
      match c ha0 hb0:
        case 0n h0 _:
          K.ff(L.Le(1n+Nat.max(p, q), 0n), h0)
        case 1n+r ha1 hb1:
          max.le(p, q, r, ha1, hb1)

def bin.cost.add(is_test: Bool, +r: Nat) -> {X.Bin.cost(is_test, r) == Nat.add(X.Bin.cost(is_test, 0n), r) : Nat}:
  match is_test:
    case True{}: {==}
    case False{}: {==}

def exp.cost.add(e: Sh.Exp, +r: Nat) -> {X.Exp.cost(e, r) == Nat.add(X.Exp.cost(e, 0n), r) : Nat}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{_, +i}:
      Equal.trans(Nat, X.Exp.cost(i, 2n+r), Nat.add(X.Exp.cost(i, 0n), 2n+r), Nat.add(X.Exp.cost(i, 2n), r),
        exp.cost.add(i, 2n+r),
        (%Equal.sym(Nat, X.Exp.cost(i, 2n), Nat.add(X.Exp.cost(i, 0n), 2n), exp.cost.add(i, 2n)) : {Nat.add(X.Exp.cost(i, 0n), 2n+r) == Nat.add(_, r) : Nat};
         lin.eq([X.Exp.cost(i, 0n), r], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}, {==})))
    case Sh.Exp.op{+o, +x, +y}:
      +bt = Sh.Bin.is_test(o)
      +h1 = Equal.trans(Nat, X.Exp.cost(x, X.Exp.cost(y, X.Bin.cost(bt, r))),
        Nat.add(X.Exp.cost(x, 0n), X.Exp.cost(y, X.Bin.cost(bt, r))),
        Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), Nat.add(X.Bin.cost(bt, 0n), r))),
        exp.cost.add(x, X.Exp.cost(y, X.Bin.cost(bt, r))),
        Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(x, 0n), k), X.Exp.cost(y, X.Bin.cost(bt, r)), Nat.add(X.Exp.cost(y, 0n), Nat.add(X.Bin.cost(bt, 0n), r)),
          Equal.trans(Nat, X.Exp.cost(y, X.Bin.cost(bt, r)), Nat.add(X.Exp.cost(y, 0n), X.Bin.cost(bt, r)), Nat.add(X.Exp.cost(y, 0n), Nat.add(X.Bin.cost(bt, 0n), r)),
            exp.cost.add(y, X.Bin.cost(bt, r)), Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(y, 0n), k), X.Bin.cost(bt, r), Nat.add(X.Bin.cost(bt, 0n), r), bin.cost.add(bt, r)))))
      +h0 = Equal.trans(Nat, X.Exp.cost(x, X.Exp.cost(y, X.Bin.cost(bt, 0n))),
        Nat.add(X.Exp.cost(x, 0n), X.Exp.cost(y, X.Bin.cost(bt, 0n))),
        Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), X.Bin.cost(bt, 0n))),
        exp.cost.add(x, X.Exp.cost(y, X.Bin.cost(bt, 0n))),
        Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(x, 0n), k), X.Exp.cost(y, X.Bin.cost(bt, 0n)), Nat.add(X.Exp.cost(y, 0n), X.Bin.cost(bt, 0n)), exp.cost.add(y, X.Bin.cost(bt, 0n))))
      %Equal.sym(Nat, X.Exp.cost(x, X.Exp.cost(y, X.Bin.cost(bt, 0n))), Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), X.Bin.cost(bt, 0n))), h0) :
        {X.Exp.cost(x, X.Exp.cost(y, X.Bin.cost(bt, r))) == Nat.add(_, r) : Nat}
      Equal.trans(Nat, X.Exp.cost(x, X.Exp.cost(y, X.Bin.cost(bt, r))),
        Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), Nat.add(X.Bin.cost(bt, 0n), r))),
        Nat.add(Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), X.Bin.cost(bt, 0n))), r), h1,
        lin.eq([X.Exp.cost(x, 0n), X.Exp.cost(y, 0n), X.Bin.cost(bt, 0n), r],
          Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}},
          Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{3n}}, {==}))
    case Sh.Exp.ones{+x}:
      Equal.trans(Nat, X.Exp.cost(x, 1n+r), Nat.add(X.Exp.cost(x, 0n), 1n+r), Nat.add(X.Exp.cost(x, 1n), r),
        exp.cost.add(x, 1n+r),
        (%Equal.sym(Nat, X.Exp.cost(x, 1n), Nat.add(X.Exp.cost(x, 0n), 1n), exp.cost.add(x, 1n)) : {Nat.add(X.Exp.cost(x, 0n), 1n+r) == Nat.add(_, r) : Nat};
         lin.eq([X.Exp.cost(x, 0n), r], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.v{1n}}, {==})))
    case Sh.Exp.pick{+c, +x, +y}:
      +h1 = Equal.trans(Nat, X.Exp.cost(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n+r))),
        Nat.add(X.Exp.cost(c, 0n), 1n+X.Exp.cost(x, X.Exp.cost(y, 1n+r))),
        Nat.add(X.Exp.cost(c, 0n), 1n+Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n+r))),
        exp.cost.add(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n+r))),
        Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(c, 0n), 1n+k), X.Exp.cost(x, X.Exp.cost(y, 1n+r)), Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n+r)),
          Equal.trans(Nat, X.Exp.cost(x, X.Exp.cost(y, 1n+r)), Nat.add(X.Exp.cost(x, 0n), X.Exp.cost(y, 1n+r)), Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n+r)),
            exp.cost.add(x, X.Exp.cost(y, 1n+r)), Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(x, 0n), k), X.Exp.cost(y, 1n+r), Nat.add(X.Exp.cost(y, 0n), 1n+r), exp.cost.add(y, 1n+r)))))
      +h0 = Equal.trans(Nat, X.Exp.cost(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n))),
        Nat.add(X.Exp.cost(c, 0n), 1n+X.Exp.cost(x, X.Exp.cost(y, 1n))),
        Nat.add(X.Exp.cost(c, 0n), 1n+Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n))),
        exp.cost.add(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n))),
        Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(c, 0n), 1n+k), X.Exp.cost(x, X.Exp.cost(y, 1n)), Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n)),
          Equal.trans(Nat, X.Exp.cost(x, X.Exp.cost(y, 1n)), Nat.add(X.Exp.cost(x, 0n), X.Exp.cost(y, 1n)), Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n)),
            exp.cost.add(x, X.Exp.cost(y, 1n)), Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(x, 0n), k), X.Exp.cost(y, 1n), Nat.add(X.Exp.cost(y, 0n), 1n), exp.cost.add(y, 1n)))))
      %Equal.sym(Nat, X.Exp.cost(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n))), Nat.add(X.Exp.cost(c, 0n), 1n+Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n))), h0) :
        {X.Exp.cost(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n+r))) == Nat.add(_, r) : Nat}
      Equal.trans(Nat, X.Exp.cost(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n+r))),
        Nat.add(X.Exp.cost(c, 0n), 1n+Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n+r))),
        Nat.add(Nat.add(X.Exp.cost(c, 0n), 1n+Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n))), r), h1,
        lin.eq([X.Exp.cost(c, 0n), X.Exp.cost(x, 0n), X.Exp.cost(y, 0n), r],
          Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{1n}, Li.E.v{3n}}}}}},
          Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{1n}}}}}, Li.E.v{3n}}, {==}))
    case Sh.Exp.lane{}:
      {==}

def bin.cost2.le(is_test: Bool) -> L.Le(Nat.add(X.Bin.cost(is_test, 0n), X.Bin.cost(is_test, 0n)), Bin.words(is_test)):
  match is_test:
    case True{}: {==}
    case False{}: {==}

def exp.cost2.le(e: Sh.Exp) -> L.Le(Nat.add(X.Exp.cost(e, 0n), X.Exp.cost(e, 0n)), Exp.words(e)):
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{_, +i}:
      +hi = exp.cost2.le(i)
      %Equal.sym(Nat, X.Exp.cost(i, 2n), Nat.add(X.Exp.cost(i, 0n), 2n), exp.cost.add(i, 2n)) : L.Le(Nat.add(_, _), 11n+Exp.words(i))
      Li.le([X.Exp.cost(i, 0n), Exp.words(i)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}],
        Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.k{2n}}}, Li.E.a{Li.E.k{11n}, Li.E.v{1n}}, (hi, Unit{}), {==})
    case Sh.Exp.op{+o, +x, +y}:
      +bt = Sh.Bin.is_test(o)
      +hx = exp.cost2.le(x)
      +hy = exp.cost2.le(y)
      +hb = bin.cost2.le(bt)
      +e0 = Equal.trans(Nat, X.Exp.cost(x, X.Exp.cost(y, X.Bin.cost(bt, 0n))),
        Nat.add(X.Exp.cost(x, 0n), X.Exp.cost(y, X.Bin.cost(bt, 0n))),
        Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), X.Bin.cost(bt, 0n))),
        exp.cost.add(x, X.Exp.cost(y, X.Bin.cost(bt, 0n))),
        Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(x, 0n), k), X.Exp.cost(y, X.Bin.cost(bt, 0n)), Nat.add(X.Exp.cost(y, 0n), X.Bin.cost(bt, 0n)), exp.cost.add(y, X.Bin.cost(bt, 0n))))
      %Equal.sym(Nat, X.Exp.cost(x, X.Exp.cost(y, X.Bin.cost(bt, 0n))), Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), X.Bin.cost(bt, 0n))), e0) :
        L.Le(Nat.add(_, _), Nat.add(Exp.words(x), Nat.add(Exp.words(y), Bin.words(bt))))
      Li.le([X.Exp.cost(x, 0n), X.Exp.cost(y, 0n), X.Bin.cost(bt, 0n), Exp.words(x), Exp.words(y), Bin.words(bt)],
        [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, Li.E.v{4n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{2n}}, Li.E.v{5n}}],
        Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}},
        Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}, (hx, (hy, (hb, Unit{}))), {==})
    case Sh.Exp.ones{+x}:
      +hx = exp.cost2.le(x)
      %Equal.sym(Nat, X.Exp.cost(x, 1n), Nat.add(X.Exp.cost(x, 0n), 1n), exp.cost.add(x, 1n)) : L.Le(Nat.add(_, _), 4n+Exp.words(x))
      Li.le([X.Exp.cost(x, 0n), Exp.words(x)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}],
        Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.a{Li.E.v{0n}, Li.E.k{1n}}}, Li.E.a{Li.E.k{4n}, Li.E.v{1n}}, (hx, Unit{}), {==})
    case Sh.Exp.pick{+c, +x, +y}:
      +hc = exp.cost2.le(c)
      +hx = exp.cost2.le(x)
      +hy = exp.cost2.le(y)
      +e0 = Equal.trans(Nat, X.Exp.cost(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n))),
        Nat.add(X.Exp.cost(c, 0n), 1n+X.Exp.cost(x, X.Exp.cost(y, 1n))),
        Nat.add(X.Exp.cost(c, 0n), 1n+Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n))),
        exp.cost.add(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n))),
        Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(c, 0n), 1n+k), X.Exp.cost(x, X.Exp.cost(y, 1n)), Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n)),
          Equal.trans(Nat, X.Exp.cost(x, X.Exp.cost(y, 1n)), Nat.add(X.Exp.cost(x, 0n), X.Exp.cost(y, 1n)), Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n)),
            exp.cost.add(x, X.Exp.cost(y, 1n)), Equal.cong(Nat, Nat, k => Nat.add(X.Exp.cost(x, 0n), k), X.Exp.cost(y, 1n), Nat.add(X.Exp.cost(y, 0n), 1n), exp.cost.add(y, 1n)))))
      %Equal.sym(Nat, X.Exp.cost(c, 1n+X.Exp.cost(x, X.Exp.cost(y, 1n))), Nat.add(X.Exp.cost(c, 0n), 1n+Nat.add(X.Exp.cost(x, 0n), Nat.add(X.Exp.cost(y, 0n), 1n))), e0) :
        L.Le(Nat.add(_, _), 11n+Nat.add(Exp.words(c), Nat.add(Exp.words(x), Exp.words(y))))
      Li.le([X.Exp.cost(c, 0n), X.Exp.cost(x, 0n), X.Exp.cost(y, 0n), Exp.words(c), Exp.words(x), Exp.words(y)],
        [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, Li.E.v{4n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{2n}}, Li.E.v{5n}}],
        Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{1n}}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{1n}}}}}},
        Li.E.a{Li.E.k{11n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}, (hc, (hx, (hy, Unit{}))), {==})
    case Sh.Exp.lane{}:
      {==}

def exp.cost.le(+e: Sh.Exp, +r: Nat) -> L.Le(X.Exp.cost(e, r), Nat.add(Exp.words(e), r)):
  %Equal.sym(Nat, X.Exp.cost(e, r), Nat.add(X.Exp.cost(e, 0n), r), exp.cost.add(e, r)) : L.Le(_, Nat.add(Exp.words(e), r))
  Li.le([X.Exp.cost(e, 0n), Exp.words(e), r], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (exp.cost2.le(e), Unit{}), {==})

def code.cost.le(c: Sh.Code, +r: Nat) -> L.Le(C.Code.cost(c, r), Nat.add(Code.words(c), r)):
  match c:
    case Sh.Code.end{}:
      K.le.refl(r)
    case Sh.Code.set{_, +e, +d}:
      +he = exp.cost.le(e, 1n+C.Code.cost(d, r))
      +hd = code.cost.le(d, r)
      Li.le([X.Exp.cost(e, 1n+C.Code.cost(d, r)), Exp.words(e), C.Code.cost(d, r), Code.words(d), r],
        [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}],
        Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{3n}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}}, Li.E.v{4n}}, (he, (hd, Unit{})), {==})
    case Sh.Code.put{_, +at, +e, +d}:
      +hat = exp.cost.le(at, X.Exp.cost(e, 2n+C.Code.cost(d, r)))
      +he = exp.cost.le(e, 2n+C.Code.cost(d, r))
      +hd = code.cost.le(d, r)
      Li.le([X.Exp.cost(at, X.Exp.cost(e, 2n+C.Code.cost(d, r))), Exp.words(at), X.Exp.cost(e, 2n+C.Code.cost(d, r)), Exp.words(e), C.Code.cost(d, r), Code.words(d), r],
        [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.k{2n}, Li.E.v{4n}}}}, Li.Two{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}],
        Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{10n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.v{5n}}}}, Li.E.v{6n}}, (hat, (he, (hd, Unit{}))), {==})
    case Sh.Code.if{+t, +a, +b, +d}:
      +z = C.Code.cost(d, r)
      +hd = code.cost.le(d, r)
      +ha = code.cost.le(a, 1n+z)
      +hb = code.cost.le(b, 1n+z)
      +hm = max.le(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z), 1n+Nat.add(Code.words(a), Nat.add(Code.words(b), Nat.add(Code.words(d), r))),
        Li.le([C.Code.cost(a, 1n+z), Code.words(a), z, Code.words(d), r, Code.words(b)],
          [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}],
          Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}}, (ha, (hd, Unit{})), {==}),
        Li.le([C.Code.cost(b, 1n+z), Code.words(b), z, Code.words(d), r, Code.words(a)],
          [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}],
          Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}}, (hb, (hd, Unit{})), {==}))
      +ht = exp.cost.le(t, 2n+Nat.max(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z)))
      Li.le([X.Exp.cost(t, 2n+Nat.max(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z))), Exp.words(t), Nat.max(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z)), Code.words(a), Code.words(b), Code.words(d), r],
        [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}}}}],
        Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{22n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}}, Li.E.v{6n}}, (ht, (hm, Unit{})), {==})
    case Sh.Code.switch{+e, +cs, +d}:
      +he = exp.cost.le(e, 1n+C.Code.cost(cs, C.Code.cost(d, r)))
      +hcs = code.cost.le(cs, C.Code.cost(d, r))
      +hd = code.cost.le(d, r)
      Li.le([X.Exp.cost(e, 1n+C.Code.cost(cs, C.Code.cost(d, r))), Exp.words(e), C.Code.cost(cs, C.Code.cost(d, r)), Code.words(cs), C.Code.cost(d, r), Code.words(d), r, Nat.double(Cases.n(cs))],
        [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}, Li.Two{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}],
        Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{7n}, Li.E.a{Li.E.v{3n}, Li.E.v{5n}}}}}, Li.E.v{6n}}, (he, (hcs, (hd, Unit{}))), {==})
    case Sh.Code.case{+a, +cs}:
      +ha = code.cost.le(a, 1n+r)
      +hcs = code.cost.le(cs, r)
      max.le(C.Code.cost(a, 1n+r), C.Code.cost(cs, r), Nat.add(4n+Nat.add(Code.words(a), Code.words(cs)), r),
        Li.le([C.Code.cost(a, 1n+r), Code.words(a), r, Code.words(cs)],
          [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}],
          Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}}, Li.E.v{2n}}, (ha, Unit{}), {==}),
        Li.le([C.Code.cost(cs, r), Code.words(cs), r, Code.words(a)],
          [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}],
          Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{3n}, Li.E.v{1n}}}, Li.E.v{2n}}, (hcs, Unit{}), {==}))

def shader.cost1.le(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  L.Le(Ss.Shader.cost(a, t, b, c, 1n), 8n+Nat.add(Code.words(a), Nat.add(Exp.words(t), Nat.add(Code.words(b), Code.words(c))))):
  +rc = C.Code.cost(c, 1n)
  +hc = code.cost.le(c, 1n)
  +l0 = Lo.Loop.cost(0n, t, b, rc)
  +el0 : {l0 == Nat.add(X.Exp.cost(t, 0n), 2n+rc) : Nat} = exp.cost.add(t, 2n+rc)
  +hb = code.cost.le(b, 2n+l0)
  +hm = max.le(C.Code.cost(b, 2n+l0), rc, Nat.add(Code.words(b), 4n+Nat.add(X.Exp.cost(t, 0n), rc)),
    (%Equal.sym(Nat, l0, Nat.add(X.Exp.cost(t, 0n), 2n+rc), el0) : L.Le(C.Code.cost(b, 2n+_), Nat.add(Code.words(b), 4n+Nat.add(X.Exp.cost(t, 0n), rc)));
     Li.le([C.Code.cost(b, 2n+Nat.add(X.Exp.cost(t, 0n), 2n+rc)), Code.words(b), X.Exp.cost(t, 0n), rc],
       [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{2n}, Li.E.v{3n}}}}}}],
       Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}},
       ((%el0 : L.Le(C.Code.cost(b, 2n+_), Nat.add(Code.words(b), 2n+_)); hb), Unit{}), {==})),
    Li.le([rc, Code.words(b), X.Exp.cost(t, 0n)], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{2n}, Li.E.v{0n}}}}, Unit{}, {==}))
  +l1 = Lo.Loop.cost(1n, t, b, rc)
  +el1 : {l1 == Nat.add(X.Exp.cost(t, 0n), 2n+Nat.max(C.Code.cost(b, 2n+l0), rc)) : Nat} = exp.cost.add(t, 2n+Nat.max(C.Code.cost(b, 2n+l0), rc))
  +hl1 : L.Le(l1, 6n+Nat.add(Exp.words(t), Nat.add(Code.words(b), rc))) =
    (%Equal.sym(Nat, l1, Nat.add(X.Exp.cost(t, 0n), 2n+Nat.max(C.Code.cost(b, 2n+l0), rc)), el1) : L.Le(_, 6n+Nat.add(Exp.words(t), Nat.add(Code.words(b), rc)));
     Li.le([X.Exp.cost(t, 0n), Nat.max(C.Code.cost(b, 2n+l0), rc), Exp.words(t), Code.words(b), rc],
       [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{0n}, Li.E.v{4n}}}}}],
       Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{1n}}},
       Li.E.a{Li.E.k{6n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}},
       (exp.cost2.le(t), (hm, Unit{})), {==}))
  +ha = code.cost.le(a, 1n+l1)
  Li.le([C.Code.cost(a, 1n+l1), Code.words(a), l1, Exp.words(t), Code.words(b), rc, Code.words(c)],
    [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.k{6n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}}, Li.Two{Li.E.v{5n}, Li.E.a{Li.E.v{6n}, Li.E.k{1n}}}],
    Li.E.v{0n}, Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{6n}}}}},
    (ha, (hl1, (hc, Unit{}))), {==})

def machine.single.le.unfold(-u: Unit) -> {Lw.Single() == 28n+Nat.add(28n, Tu.Cost(1n)) : Nat}:
  {==}

def machine.single.le.cost.unfold(+k: Nat) ->
  {Tu.Cost(k) == Ss.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), k) : Nat}:
  {==}

def machine.single.le.cost.open(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Ss.Shader.cost(Ck.A(Sh.Shader{n, a, t, b, c}), Ck.T(Sh.Shader{n, a, t, b, c}), Ck.B(Sh.Shader{n, a, t, b, c}), Ck.Z(Sh.Shader{n, a, t, b, c}), 1n) ==
   Ss.Shader.cost(a, t, b, c, 1n) : Nat}:
  {==}

def machine.single.le.eq() ->
  {Lw.Single() == 28n+Nat.add(28n, Ss.Shader.cost(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()), 1n)) : Nat}:
  +a = Ks.A(Ma.Machine.shader())
  +t = Ks.T(Ma.Machine.shader())
  +b = Ma.Turn()
  +c = Ks.Z(Ma.Machine.shader())
  +s : Sh.Shader = Sh.Shader{Ma.Vars.count(), a, t, b, c}
  +e1 : {Tu.Cost(1n) == Ss.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n) : Nat} =
    machine.single.le.cost.unfold(1n)
  +e2 : {Ss.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n) == Ss.Shader.cost(Ck.A(s), Ck.T(s), Ck.B(s), Ck.Z(s), 1n) : Nat} =
    Equal.cong(Sh.Shader, Nat, x => Ss.Shader.cost(Ck.A(x), Ck.T(x), Ck.B(x), Ck.Z(x), 1n), Ma.Machine.shader(), s, Ks.shader.parts())
  +e3 : {Ss.Shader.cost(Ck.A(s), Ck.T(s), Ck.B(s), Ck.Z(s), 1n) == Ss.Shader.cost(a, t, b, c, 1n) : Nat} =
    machine.single.le.cost.open(Ma.Vars.count(), a, t, b, c)
  +ec : {Tu.Cost(1n) == Ss.Shader.cost(a, t, b, c, 1n) : Nat} =
    Equal.trans(Nat, Tu.Cost(1n), Ss.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n), Ss.Shader.cost(a, t, b, c, 1n),
      e1, Equal.trans(Nat, Ss.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n), Ss.Shader.cost(Ck.A(s), Ck.T(s), Ck.B(s), Ck.Z(s), 1n), Ss.Shader.cost(a, t, b, c, 1n), e2, e3))
  Equal.trans(Nat, Lw.Single(), 28n+Nat.add(28n, Tu.Cost(1n)), 28n+Nat.add(28n, Ss.Shader.cost(a, t, b, c, 1n)),
    machine.single.le.unfold(Unit{}),
    Equal.cong(Nat, Nat, k => 28n+Nat.add(28n, k), Tu.Cost(1n), Ss.Shader.cost(a, t, b, c, 1n), ec))

def machine.single.le.of(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>) ->
  L.Le(28n+Nat.add(28n, Ss.Shader.cost(a, t, b, c, 1n)), Shader.total(Ma.Vars.count(), a, t, b, c, ks)):
  +hc1 = shader.cost1.le(a, t, b, c)
  Li.le([Ss.Shader.cost(a, t, b, c, 1n), Code.words(a), Exp.words(t), Code.words(b), Code.words(c), Nat.mul(List.length(&2, U32, ks), 4n)],
    [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}}}],
    Li.E.a{Li.E.k{28n}, Li.E.a{Li.E.k{28n}, Li.E.v{0n}}},
    Li.E.a{Li.E.k{169n}, Li.E.a{Li.E.k{112n}, Li.E.a{Li.E.k{84n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}}}}},
    (hc1, Unit{}), {==})

# LAW: The machine module has at least Lw.Single() words (required by Machine/host/law.bend)
def machine.single.le() -> L.Le(Lw.Single(), List.length(&2, U32, Ma.Machine.words())):
  +a = Ks.A(Ma.Machine.shader())
  +t = Ks.T(Ma.Machine.shader())
  +b = Ma.Turn()
  +c = Ks.Z(Ma.Machine.shader())
  %Equal.sym(Nat, Lw.Single(), 28n+Nat.add(28n, Ss.Shader.cost(a, t, b, c, 1n)), machine.single.le.eq()) : L.Le(_, List.length(&2, U32, Ma.Machine.words()))
  %Equal.sym(Nat, List.length(&2, U32, Ma.Machine.words()), Shader.total(Ma.Vars.count(), a, t, b, c, Ks.KS()), machine.words.len()) : L.Le(28n+Nat.add(28n, Ss.Shader.cost(a, t, b, c, 1n)), _)
  machine.single.le.of(a, t, b, c, Ks.KS())

# Piecewise upper bound on List.length(Ma.Machine.words()) so N.fits(32n, len) checks instantaneously
# -------------------------------------------------------------------------------------------------

def code.words.seq(c: Sh.Code, +k: Sh.Code) -> {Code.words(Ks.Seq(c, k)) == Nat.add(Code.words(c), Code.words(k)) : Nat}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, +e, +d}:
      +ih = code.words.seq(d, k)
      Equal.trans(Nat, 3n+Nat.add(Exp.words(e), Code.words(Ks.Seq(d, k))), 3n+Nat.add(Exp.words(e), Nat.add(Code.words(d), Code.words(k))), Nat.add(3n+Nat.add(Exp.words(e), Code.words(d)), Code.words(k)),
        Equal.cong(Nat, Nat, z => 3n+Nat.add(Exp.words(e), z), Code.words(Ks.Seq(d, k)), Nat.add(Code.words(d), Code.words(k)), ih),
        lin.eq([Exp.words(e), Code.words(d), Code.words(k)], Li.E.a{Li.E.k{3n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.a{Li.E.a{Li.E.k{3n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}, {==}))
    case Sh.Code.put{_, +at, +e, +d}:
      +ih = code.words.seq(d, k)
      Equal.trans(Nat, 10n+Nat.add(Exp.words(at), Nat.add(Exp.words(e), Code.words(Ks.Seq(d, k)))),
        10n+Nat.add(Exp.words(at), Nat.add(Exp.words(e), Nat.add(Code.words(d), Code.words(k)))),
        Nat.add(10n+Nat.add(Exp.words(at), Nat.add(Exp.words(e), Code.words(d))), Code.words(k)),
        Equal.cong(Nat, Nat, z => 10n+Nat.add(Exp.words(at), Nat.add(Exp.words(e), z)), Code.words(Ks.Seq(d, k)), Nat.add(Code.words(d), Code.words(k)), ih),
        lin.eq([Exp.words(at), Exp.words(e), Code.words(d), Code.words(k)],
          Li.E.a{Li.E.k{10n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}},
          Li.E.a{Li.E.a{Li.E.k{10n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}}, {==}))
    case Sh.Code.if{+t, +a, +b, +d}:
      +ih = code.words.seq(d, k)
      Equal.trans(Nat, 22n+Nat.add(Exp.words(t), Nat.add(Code.words(a), Nat.add(Code.words(b), Code.words(Ks.Seq(d, k))))),
        22n+Nat.add(Exp.words(t), Nat.add(Code.words(a), Nat.add(Code.words(b), Nat.add(Code.words(d), Code.words(k))))),
        Nat.add(22n+Nat.add(Exp.words(t), Nat.add(Code.words(a), Nat.add(Code.words(b), Code.words(d)))), Code.words(k)),
        Equal.cong(Nat, Nat, z => 22n+Nat.add(Exp.words(t), Nat.add(Code.words(a), Nat.add(Code.words(b), z))), Code.words(Ks.Seq(d, k)), Nat.add(Code.words(d), Code.words(k)), ih),
        lin.eq([Exp.words(t), Code.words(a), Code.words(b), Code.words(d), Code.words(k)],
          Li.E.a{Li.E.k{22n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}}},
          Li.E.a{Li.E.a{Li.E.k{22n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Li.E.v{4n}}, {==}))
    case Sh.Code.switch{+e, +cs, +d}:
      +ih = code.words.seq(d, k)
      Equal.trans(Nat, 8n+Nat.add(Exp.words(e), Nat.add(Nat.double(Cases.n(cs)), Nat.add(Code.words(cs), Code.words(Ks.Seq(d, k))))),
        8n+Nat.add(Exp.words(e), Nat.add(Nat.double(Cases.n(cs)), Nat.add(Code.words(cs), Nat.add(Code.words(d), Code.words(k))))),
        Nat.add(8n+Nat.add(Exp.words(e), Nat.add(Nat.double(Cases.n(cs)), Nat.add(Code.words(cs), Code.words(d)))), Code.words(k)),
        Equal.cong(Nat, Nat, z => 8n+Nat.add(Exp.words(e), Nat.add(Nat.double(Cases.n(cs)), Nat.add(Code.words(cs), z))), Code.words(Ks.Seq(d, k)), Nat.add(Code.words(d), Code.words(k)), ih),
        lin.eq([Exp.words(e), Nat.double(Cases.n(cs)), Code.words(cs), Code.words(d), Code.words(k)],
          Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}}},
          Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Li.E.v{4n}}, {==}))
    case Sh.Code.case{+a, +cs}:
      +ih = code.words.seq(cs, k)
      Equal.trans(Nat, 4n+Nat.add(Code.words(a), Code.words(Ks.Seq(cs, k))), 4n+Nat.add(Code.words(a), Nat.add(Code.words(cs), Code.words(k))),
        Nat.add(4n+Nat.add(Code.words(a), Code.words(cs)), Code.words(k)),
        Equal.cong(Nat, Nat, z => 4n+Nat.add(Code.words(a), z), Code.words(Ks.Seq(cs, k)), Nat.add(Code.words(cs), Code.words(k)), ih),
        lin.eq([Code.words(a), Code.words(cs), Code.words(k)],
          Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}},
          Li.E.a{Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}, {==}))

def cases.n.ops(xs: List<&2, Ma.Op>) -> {Cases.n(Ma.Ops.cases(xs)) == List.length(&2, Ma.Op, xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, Cases.n(Ma.Ops.cases(rest)), List.length(&2, Ma.Op, rest), cases.n.ops(rest))

def code.words.ops.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>) ->
  {Code.words(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys))) == Nat.add(Code.words(Ma.Ops.cases(xs)), Code.words(Ma.Ops.cases(ys))) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +ih = code.words.ops.app(rest, ys)
      Equal.trans(Nat, 4n+Nat.add(Code.words(Ma.Op.code(x)), Code.words(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys)))),
        4n+Nat.add(Code.words(Ma.Op.code(x)), Nat.add(Code.words(Ma.Ops.cases(rest)), Code.words(Ma.Ops.cases(ys)))),
        Nat.add(4n+Nat.add(Code.words(Ma.Op.code(x)), Code.words(Ma.Ops.cases(rest))), Code.words(Ma.Ops.cases(ys))),
        Equal.cong(Nat, Nat, z => 4n+Nat.add(Code.words(Ma.Op.code(x)), z), Code.words(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys))), Nat.add(Code.words(Ma.Ops.cases(rest)), Code.words(Ma.Ops.cases(ys))), ih),
        lin.eq([Code.words(Ma.Op.code(x)), Code.words(Ma.Ops.cases(rest)), Code.words(Ma.Ops.cases(ys))],
          Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}},
          Li.E.a{Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}, {==}))

def words.a.le() -> L.Le(Code.words(Ks.A(Ma.Machine.shader())), 500n): {==}
def words.t.le() -> L.Le(Exp.words(Ks.T(Ma.Machine.shader())), 10n): {==}
def words.z.le() -> L.Le(Code.words(Ks.Z(Ma.Machine.shader())), 300n): {==}
def words.head.le() -> L.Le(Code.words(Ks.Turn.head()), 1500n): {==}
def words.o1.le() -> L.Le(Code.words(Ma.Ops.cases(Ks.Ops1())), 3000n): {==}
def words.o2.le() -> L.Le(Code.words(Ma.Ops.cases(Ks.Ops2())), 4000n): {==}
def words.o3.le() -> L.Le(Code.words(Ma.Ops.cases(Ks.Ops3())), 4000n): {==}
def words.o4.le() -> L.Le(Code.words(Ma.Ops.cases(Ks.Ops4())), 5000n): {==}
def words.tested.le() -> L.Le(Code.words(Ma.Tested(Ks.Turn.tail())), 13000n): {==}
def words.ks.le() -> L.Le(Nat.mul(List.length(&2, U32, Ks.KS()), 4n), 400n): {==}

def words.ops.all.le() -> L.Le(Code.words(Ma.Ops.cases(Ma.Ops.all())), 16000n):
  %Equal.sym(List<&2, Ma.Op>, Ma.Ops.all(), List.append(&2, Ma.Op, Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))), Ks.ops.split()) :
    L.Le(Code.words(Ma.Ops.cases(_)), 16000n)
  +e1 = code.words.ops.app(Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())))
  +e2 = code.words.ops.app(Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))
  +e3 = code.words.ops.app(Ks.Ops3(), Ks.Ops4())
  %Equal.sym(Nat, Code.words(Ma.Ops.cases(List.append(&2, Ma.Op, Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))))),
    Nat.add(Code.words(Ma.Ops.cases(Ks.Ops1())), Code.words(Ma.Ops.cases(List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))))), e1) : L.Le(_, 16000n)
  %Equal.sym(Nat, Code.words(Ma.Ops.cases(List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())))),
    Nat.add(Code.words(Ma.Ops.cases(Ks.Ops2())), Code.words(Ma.Ops.cases(List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())))), e2) : L.Le(Nat.add(Code.words(Ma.Ops.cases(Ks.Ops1())), _), 16000n)
  %Equal.sym(Nat, Code.words(Ma.Ops.cases(List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))),
    Nat.add(Code.words(Ma.Ops.cases(Ks.Ops3())), Code.words(Ma.Ops.cases(Ks.Ops4()))), e3) : L.Le(Nat.add(Code.words(Ma.Ops.cases(Ks.Ops1())), Nat.add(Code.words(Ma.Ops.cases(Ks.Ops2())), _)), 16000n)
  Li.le([Code.words(Ma.Ops.cases(Ks.Ops1())), Code.words(Ma.Ops.cases(Ks.Ops2())), Code.words(Ma.Ops.cases(Ks.Ops3())), Code.words(Ma.Ops.cases(Ks.Ops4()))],
    [Li.Two{Li.E.v{0n}, Li.E.k{3000n}}, Li.Two{Li.E.v{1n}, Li.E.k{4000n}}, Li.Two{Li.E.v{2n}, Li.E.k{4000n}}, Li.Two{Li.E.v{3n}, Li.E.k{5000n}}],
    Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Li.E.k{16000n},
    (words.o1.le(), (words.o2.le(), (words.o3.le(), (words.o4.le(), Unit{})))), {==})

def words.turn.le() -> L.Le(Code.words(Ma.Turn()), 31000n):
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : L.Le(Code.words(_), 31000n)
  %Equal.sym(Nat, Code.words(Ks.Seq(Ks.Turn.head(), Ks.Turn.sw())), Nat.add(Code.words(Ks.Turn.head()), Code.words(Ks.Turn.sw())), code.words.seq(Ks.Turn.head(), Ks.Turn.sw())) : L.Le(_, 31000n)
  +ecn : {Cases.n(Ma.Ops.cases(Ma.Ops.all())) == 71n : Nat} =
    Equal.trans(Nat, Cases.n(Ma.Ops.cases(Ma.Ops.all())), List.length(&2, Ma.Op, Ma.Ops.all()), 71n, cases.n.ops(Ma.Ops.all()), Rw.ops.all.len())
  %Equal.sym(Nat, Cases.n(Ma.Ops.cases(Ma.Ops.all())), 71n, ecn) :
    L.Le(Nat.add(Code.words(Ks.Turn.head()), 8n+Nat.add(Exp.words(Ma.And(Ma.V(Ma.Code()), Ma.K(127))), Nat.add(Nat.double(_), Nat.add(Code.words(Ma.Ops.cases(Ma.Ops.all())), Code.words(Ma.Tested(Ks.Turn.tail())))))), 31000n)
  Li.le([Code.words(Ks.Turn.head()), Code.words(Ma.Ops.cases(Ma.Ops.all())), Code.words(Ma.Tested(Ks.Turn.tail()))],
    [Li.Two{Li.E.v{0n}, Li.E.k{1500n}}, Li.Two{Li.E.v{1n}, Li.E.k{16000n}}, Li.Two{Li.E.v{2n}, Li.E.k{13000n}}],
    Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.k{9n}, Li.E.a{Li.E.k{142n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}}}, Li.E.k{31000n},
    (words.head.le(), (words.ops.all.le(), (words.tested.le(), Unit{}))), {==})

def pow2.fifteen() -> {Q.times2(15n, 1n) == 32768n : Nat}:
  {==}

def machine.words.le32768() -> L.Le(List.length(&2, U32, Ma.Machine.words()), Q.times2(15n, 1n)):
  +a = Ks.A(Ma.Machine.shader())
  +t = Ks.T(Ma.Machine.shader())
  +b = Ma.Turn()
  +c = Ks.Z(Ma.Machine.shader())
  %Equal.sym(Nat, List.length(&2, U32, Ma.Machine.words()), Shader.total(Ma.Vars.count(), a, t, b, c, Ks.KS()), machine.words.len()) : L.Le(_, Q.times2(15n, 1n))
  %Equal.sym(Nat, Q.times2(15n, 1n), 32768n, pow2.fifteen()) : L.Le(Shader.total(Ma.Vars.count(), a, t, b, c, Ks.KS()), _)
  Li.le([Nat.mul(List.length(&2, U32, Ks.KS()), 4n), Code.words(a), Exp.words(t), Code.words(b), Code.words(c)],
    [Li.Two{Li.E.v{0n}, Li.E.k{400n}}, Li.Two{Li.E.v{1n}, Li.E.k{500n}}, Li.Two{Li.E.v{2n}, Li.E.k{10n}}, Li.Two{Li.E.v{3n}, Li.E.k{31000n}}, Li.Two{Li.E.v{4n}, Li.E.k{300n}}],
    Li.E.a{Li.E.k{169n}, Li.E.a{Li.E.k{112n}, Li.E.a{Li.E.k{84n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}}}}}, Li.E.k{32768n},
    (words.ks.le(), (words.a.le(), (words.t.le(), (words.turn.le(), (words.z.le(), Unit{}))))), {==})

# LAW: The length of Ma.Machine.words() fits in 32 bits
def machine.words.fits32() -> {N.fits(32n, List.length(&2, U32, Ma.Machine.words())) == True{} : Bool}:
  +f16 : {N.fits(16n, Q.times2(15n, 1n)) == True{} : Bool} = Fr.fits.times2(15n, 1n, 1n, {==})
  +f32 : {N.fits(32n, Q.times2(15n, 1n)) == True{} : Bool} = Nu.small(16n, Q.times2(15n, 1n), {==}, f16)
  N.fits.le(32n, List.length(&2, U32, Ma.Machine.words()), Q.times2(15n, 1n), machine.words.le32768(), f32)

# Section 3: Program decoding (Sv.Spirv.part, Sv.Spirv.parts, Sv.Spirv.program)
# ----------------------------------------------------------------------------

def list.take.zero(ys: List<&2, U32>) -> {List.take(&2, U32, ys, 0n) == Nil{} : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def list.drop.zero(ys: List<&2, U32>) -> {List.drop(&2, U32, ys, 0n) == ys : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def list.take.app(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.take(&2, U32, List.append(&2, U32, xs, ys), List.length(&2, U32, xs)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      list.take.zero(ys)
    case Con{+x, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, zs => Con{x, zs},
        List.take(&2, U32, List.append(&2, U32, rest, ys), List.length(&2, U32, rest)), rest, list.take.app(rest, ys))

def list.drop.app(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.drop(&2, U32, List.append(&2, U32, xs, ys), List.length(&2, U32, xs)) == ys : List<&2, U32>}:
  match xs:
    case Nil{}:
      list.drop.zero(ys)
    case Con{_, rest}:
      list.drop.app(rest, ys)

def part.of(+ws: List<&2, U32>, +m: Sx.Module,
  hv: {Va.Module.is_valid(ws, [1852399981, 0]) == True{} : Bool},
  hd: {Sde.Module.decode(ws, [1852399981, 0]) == Some{m} : Maybe<&2, Sx.Module>},
  hb: {Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m))) == True{} : Bool}) ->
  {Sv.Spirv.part(ws) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}:
  %Equal.sym(Bool, Va.Module.is_valid(ws, [1852399981, 0]), True{}, hv) :
    {Bool.pick(Maybe<&2, Sv.Spirv.Part>, _, Maybe.bind(&2, Sx.Module, Sv.Spirv.Part, Sde.Module.decode(ws, [1852399981, 0]),
      +m0 => Bool.pick(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m0))), Some{Sv.Spirv.Part{m0, Ds.Code.of(m0)}}, None{})), None{}) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}
  %Equal.sym(Maybe<&2, Sx.Module>, Sde.Module.decode(ws, [1852399981, 0]), Some{m}, hd) :
    {Maybe.bind(&2, Sx.Module, Sv.Spirv.Part, _,
      +m0 => Bool.pick(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m0))), Some{Sv.Spirv.Part{m0, Ds.Code.of(m0)}}, None{})) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}
  %Equal.sym(Bool, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m))), True{}, hb) :
    {Bool.pick(Maybe<&2, Sv.Spirv.Part>, _, Some{Sv.Spirv.Part{m, Ds.Code.of(m)}}, None{}) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}
  {==}

def shader.are_bound(+words: Nat, +s: Sh.Shader) ->
  {Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(Tt.Shader.module(words, s)))) == True{} : Bool}:
  {==}

def tree.eq(+words: Nat) -> {Tt.Shader.module(words, Ma.Machine.shader()) == Ck.Tree(words) : Sx.Module}:
  {==}

def part.machine.of(+ws: List<&2, U32>, +m: Sx.Module, +s: Sh.Shader,
  hv: {Va.Module.is_valid(ws, [1852399981, 0]) == True{} : Bool},
  hd: {Sde.Module.decode(ws, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, ws), s)} : Maybe<&2, Sx.Module>},
  em: {Tt.Shader.module(List.length(&2, U32, ws), s) == m : Sx.Module}) ->
  {Sv.Spirv.part(ws) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>}:
  %em :
    {Sv.Spirv.part(ws) == Some{Sv.Spirv.Part{_, Ds.Code.of(_)}} : Maybe<&2, Sv.Spirv.Part>}
  part.of(ws, Tt.Shader.module(List.length(&2, U32, ws), s), hv, hd, shader.are_bound(List.length(&2, U32, ws), s))

# LAW: Sv.Spirv.part decodes Ma.Machine.words() into Ck.Tree(len) and its compiled lane code
def part.machine() ->
  {Sv.Spirv.part(Ma.Machine.words()) == Some{Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, Ma.Machine.words())), Ds.Code.of(Ck.Tree(List.length(&2, U32, Ma.Machine.words())))}} : Maybe<&2, Sv.Spirv.Part>}:
  part.machine.of(Ma.Machine.words(), Ck.Tree(List.length(&2, U32, Ma.Machine.words())), Ma.Machine.shader(), Mo.valid(), Tf.tree(), tree.eq(List.length(&2, U32, Ma.Machine.words())))

def pick.prog.true(b: Bool, +x: Maybe<&2, Sv.Spirv.Program>, +y: Maybe<&2, Sv.Spirv.Program>, h: {b == True{} : Bool}) ->
  {Bool.pick(Maybe<&2, Sv.Spirv.Program>, b, x, y) == x : Maybe<&2, Sv.Spirv.Program>}:
  match b h:
    case True{} _:
      {==}
    case False{} e:
      K.ft({y == x : Maybe<&2, Sv.Spirv.Program>}, Equal.sym(Bool, False{}, True{}, e))

# Existential witness for code length <= 1073725440 without ever normalizing U32.to_nat(1073725440)
def CodeFits(+code: List<&2, U32>) -> Data:
  Sigma<&2, &2, U32, lim => K.P2({lim == 1073725440 : U32}, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool})>

def few.go.of.le(ws: List<&2, U32>, +k: Nat, +lim: U32, +elim: {lim == 1073725440 : U32},
  +hle: {Nat.is_le(Nat.add(k, List.length(&2, U32, ws)), U32.to_nat(lim)) == True{} : Bool}) ->
  {Sv.Spirv.few.go(ws, True{}, U32.from_nat(k)) == True{} : Bool}:
  match ws hle:
    case Nil{} _:
      {==}
    case Con{_, +rest} +hle0:
      +hflim : {N.fits(32n, U32.to_nat(lim)) == True{} : Bool} = Na.to.fits(lim)
      +hk1 : Li.Le(1n+k, U32.to_nat(lim)) =
        Li.le([k, List.length(&2, U32, rest), U32.to_nat(lim)],
          [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}}],
          Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hle0, Unit{}), {==})
      +hfk : {N.fits(32n, k) == True{} : Bool} =
        N.fits.le(32n, k, U32.to_nat(lim), Li.le([k, U32.to_nat(lim)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hk1, Unit{}), {==}), hflim)
      +hlt : {U32.is_lt(U32.from_nat(k), lim) == True{} : Bool} =
        (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_lt(_, lim) == True{} : Bool};
         %Na.from.to(lim) : {U32.is_lt(Gr.U(k), _) == True{} : Bool};
         %Equal.sym(U32, U32.from_nat(U32.to_nat(lim)), Gr.U(U32.to_nat(lim)), N.u32.from(U32.to_nat(lim))) : {U32.is_lt(Gr.U(k), _) == True{} : Bool};
         Nu.lt.yes(k, U32.to_nat(lim), hfk, hflim, hk1))
      +hlt0 : {U32.is_lt(U32.from_nat(k), 1073725440) == True{} : Bool} =
        (%elim : {U32.is_lt(U32.from_nat(k), _) == True{} : Bool}; hlt)
      %Equal.sym(Bool, U32.is_lt(U32.from_nat(k), 1073725440), True{}, hlt0) :
        {Sv.Spirv.few.go(rest, _, U32.inc(U32.from_nat(k))) == True{} : Bool}
      few.go.of.le(rest, 1n+k, lim, elim, (%K.add.succ(k, List.length(&2, U32, rest)) : {Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}; hle0))

def parts.nil.true(+code: List<&2, U32>, hlim: CodeFits(code)) ->
  {Sv.Spirv.parts(Nil{}, code) == Some{Sv.Spirv.Program{Nil{}, code}} : Maybe<&2, Sv.Spirv.Program>}:
  (+lim, (elim, h)) = hlim
  pick.prog.true(Sv.Spirv.few.go(code, True{}, 0), Some{Sv.Spirv.Program{Nil{}, code}}, None{}, few.go.of.le(code, 0n, lim, elim, h))

def program.one(+u: U32, +ws: List<&2, U32>) ->
  {Sv.Spirv.program(Con{1, Con{u, ws}}) ==
   Sv.Spirv.parts.con(Sv.Spirv.part(List.take(&2, U32, ws, U32.to_nat(u))), Sv.Spirv.parts(Nil{}, List.drop(&2, U32, ws, U32.to_nat(u)))) : Maybe<&2, Sv.Spirv.Program>}:
  +e1 : {Sv.Spirv.program(Con{1, Con{u, ws}}) == Sv.Spirv.parts(Con{u, List.take(&2, U32, ws, 0n)}, List.drop(&2, U32, ws, 0n)) : Maybe<&2, Sv.Spirv.Program>} =
    Equal.cong(Nat, Maybe<&2, Sv.Spirv.Program>,
      k => Sv.Spirv.parts(List.take(&2, U32, Con{u, ws}, k), List.drop(&2, U32, Con{u, ws}, k)),
      U32.to_nat(1), 1n, {==})
  +e2 : {Sv.Spirv.parts(Con{u, List.take(&2, U32, ws, 0n)}, List.drop(&2, U32, ws, 0n)) == Sv.Spirv.parts(Con{u, Nil{}}, ws) : Maybe<&2, Sv.Spirv.Program>} =
    (%Equal.sym(List<&2, U32>, List.take(&2, U32, ws, 0n), Nil{}, list.take.zero(ws)) :
      {Sv.Spirv.parts(Con{u, _}, List.drop(&2, U32, ws, 0n)) == Sv.Spirv.parts(Con{u, Nil{}}, ws) : Maybe<&2, Sv.Spirv.Program>};
     %Equal.sym(List<&2, U32>, List.drop(&2, U32, ws, 0n), ws, list.drop.zero(ws)) :
      {Sv.Spirv.parts(Con{u, Nil{}}, _) == Sv.Spirv.parts(Con{u, Nil{}}, ws) : Maybe<&2, Sv.Spirv.Program>};
     {==})
  Equal.trans(Maybe<&2, Sv.Spirv.Program>,
    Sv.Spirv.program(Con{1, Con{u, ws}}),
    Sv.Spirv.parts(Con{u, List.take(&2, U32, ws, 0n)}, List.drop(&2, U32, ws, 0n)),
    Sv.Spirv.parts(Con{u, Nil{}}, ws),
    e1, e2)

def program.words.of(+ms: List<&2, U32>, +m: Sx.Module, +code: List<&2, U32>,
  +hf: {N.fits(32n, List.length(&2, U32, ms)) == True{} : Bool},
  hp: {Sv.Spirv.part(ms) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>},
  hlim: CodeFits(code)) ->
  {Sv.Spirv.program(Con{1, Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, code)}}) ==
   Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>}:
  +n = List.length(&2, U32, ms)
  +u = U32.from_nat(n)
  +ws = List.append(&2, U32, ms, code)
  +en : {U32.to_nat(u) == n : Nat} = U321.to.from(n, hf)
  +etake : {List.take(&2, U32, ws, U32.to_nat(u)) == ms : List<&2, U32>} =
    (%Equal.sym(Nat, U32.to_nat(u), n, en) : {List.take(&2, U32, ws, _) == ms : List<&2, U32>};
     list.take.app(ms, code))
  +edrop : {List.drop(&2, U32, ws, U32.to_nat(u)) == code : List<&2, U32>} =
    (%Equal.sym(Nat, U32.to_nat(u), n, en) : {List.drop(&2, U32, ws, _) == code : List<&2, U32>};
     list.drop.app(ms, code))
  +e1 : {Sv.Spirv.parts.con(Sv.Spirv.part(List.take(&2, U32, ws, U32.to_nat(u))), Sv.Spirv.parts(Nil{}, List.drop(&2, U32, ws, U32.to_nat(u)))) ==
         Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>} =
    (%Equal.sym(List<&2, U32>, List.take(&2, U32, ws, U32.to_nat(u)), ms, etake) :
      {Sv.Spirv.parts.con(Sv.Spirv.part(_), Sv.Spirv.parts(Nil{}, List.drop(&2, U32, ws, U32.to_nat(u)))) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>};
     %Equal.sym(List<&2, U32>, List.drop(&2, U32, ws, U32.to_nat(u)), code, edrop) :
      {Sv.Spirv.parts.con(Sv.Spirv.part(ms), Sv.Spirv.parts(Nil{}, _)) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>};
     %Equal.sym(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.part(ms), Some{Sv.Spirv.Part{m, Ds.Code.of(m)}}, hp) :
      {Sv.Spirv.parts.con(_, Sv.Spirv.parts(Nil{}, code)) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>};
     %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Sv.Spirv.parts(Nil{}, code), Some{Sv.Spirv.Program{Nil{}, code}}, parts.nil.true(code, hlim)) :
      {Sv.Spirv.parts.con(Some{Sv.Spirv.Part{m, Ds.Code.of(m)}}, _) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>};
     {==})
  Equal.trans(Maybe<&2, Sv.Spirv.Program>,
    Sv.Spirv.program(Con{1, Con{u, ws}}),
    Sv.Spirv.parts.con(Sv.Spirv.part(List.take(&2, U32, ws, U32.to_nat(u))), Sv.Spirv.parts(Nil{}, List.drop(&2, U32, ws, U32.to_nat(u)))),
    Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}},
    program.one(u, ws), e1)

def program.machine.of(+ms: List<&2, U32>, +m: Sx.Module, +code: List<&2, U32>,
  +hf: {N.fits(32n, List.length(&2, U32, ms)) == True{} : Bool},
  hp: {Sv.Spirv.part(ms) == Some{Sv.Spirv.Part{m, Ds.Code.of(m)}} : Maybe<&2, Sv.Spirv.Part>},
  hlim: CodeFits(code)) ->
  {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)) ==
   Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>}:
  +ew = code.bytes.words(ms, code)
  %Equal.sym(Maybe<&2, List<&2, U32>>, Sv.Spirv.words(Ls.Code.bytes(ms, code)),
    Some{Con{1, Con{U32.from_nat(List.length(&2, U32, ms)), List.append(&2, U32, ms, code)}}}, ew) :
    {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, _, ws => Sv.Spirv.program(ws)) ==
     Some{Sv.Spirv.Program{[Sv.Spirv.Part{m, Ds.Code.of(m)}], code}} : Maybe<&2, Sv.Spirv.Program>}
  program.words.of(ms, m, code, hf, hp, hlim)

# LAW: Decoding the full byte stream Ls.Code.bytes(Ma.Machine.words(), code) gives the machine program
def program.machine(+code: List<&2, U32>, hlim: CodeFits(code)) ->
  {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(Ma.Machine.words(), code)), ws => Sv.Spirv.program(ws)) ==
   Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, Ma.Machine.words())), Ds.Code.of(Ck.Tree(List.length(&2, U32, Ma.Machine.words())))}], code}} : Maybe<&2, Sv.Spirv.Program>}:
  program.machine.of(Ma.Machine.words(), Ck.Tree(List.length(&2, U32, Ma.Machine.words())), code,
    machine.words.fits32(), part.machine(), hlim)

# Section 4: Driver helpers and Sv.Spirv.run -> Machine/host/law bridge
# ---------------------------------------------------------------------

def full.pad(n: Nat, +m: Nat, w: Word(n)) -> {N.full(Nat.add(n, 1n+m), Sd.Word.pad(n, 1n+m, w)) == False{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+p WCon{True{}, t}:
      full.pad(p, m, t)

# LAW: The driver group count 1 + pad(groups) is strictly positive (> 0)
def groups.pos(+k: Word(16n)) -> {U32.is_lt(0, U32.inc(U32{Sd.Word.pad(16n, 16n, k)})) == True{} : Bool}:
  +x : Word(32n) = Sd.Word.pad(16n, 16n, k)
  +y : U32 = U32.inc(U32{x})
  +ef : {N.full(32n, x) == False{} : Bool} = full.pad(16n, 15n, k)
  +eto : {U32.to_nat(y) == 1n+N.to(32n, x) : Nat} =
    (%ef : {N.to(32n, Word.inc(32n, x)) == N.bump(_, N.to(32n, x)) : Nat};
     N.inc.nat(32n, x))
  Equal.trans(Bool, U32.is_lt(0, y), Nat.is_lt(0n, U32.to_nat(y)), True{}, Na.lt.to(0, y),
    (%Equal.sym(Nat, U32.to_nat(y), 1n+N.to(32n, x), eto) : {Nat.is_lt(0n, _) == True{} : Bool}; {==}))

def word.to_nat.zero(n: Nat) -> {Word.to_nat(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, k => Nat.double(k), Word.to_nat(p, Word.zero(p)), 0n, word.to_nat.zero(p))

def word.is_zero.nat(+n: Nat, +w: Word(n)) -> {Sd.Word.is_zero(n, w) == Nat.is_eq(Word.to_nat(n, w), 0n) : Bool}:
  Equal.trans(Bool, Cmp.is_eq(Word.cmp(n, w, Word.zero(n))),
    Cmp.is_eq(Nat.cmp(Word.to_nat(n, w), Word.to_nat(n, Word.zero(n)))),
    Nat.is_eq(Word.to_nat(n, w), 0n),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(n, w, Word.zero(n)), Nat.cmp(Word.to_nat(n, w), Word.to_nat(n, Word.zero(n))), Q.cmp.to(n, w, Word.zero(n))),
    Equal.cong(Nat, Bool, k => Nat.is_eq(Word.to_nat(n, w), k), Word.to_nat(n, Word.zero(n)), 0n, word.to_nat.zero(n)))

def nat.eq.zero.false.ge1(k: Nat, h: {Nat.is_eq(k, 0n) == False{} : Bool}) -> L.Le(1n, k):
  match k h:
    case 0n h0:
      K.ft(L.Le(1n, 0n), h0)
    case 1n++p _:
      K.le.of_zero(p)

def word.is_zero.true.nat(+n: Nat, +w: Word(n), h: {Sd.Word.is_zero(n, w) == True{} : Bool}) -> {Word.to_nat(n, w) == 0n : Nat}:
  K.eq.nat(Word.to_nat(n, w), 0n,
    Equal.trans(Bool, Nat.is_eq(Word.to_nat(n, w), 0n), Sd.Word.is_zero(n, w), True{},
      Equal.sym(Bool, Sd.Word.is_zero(n, w), Nat.is_eq(Word.to_nat(n, w), 0n), word.is_zero.nat(n, w)), h))

def word.is_zero.false.ge1(+n: Nat, +w: Word(n), h: {Sd.Word.is_zero(n, w) == False{} : Bool}) -> L.Le(1n, Word.to_nat(n, w)):
  nat.eq.zero.false.ge1(Word.to_nat(n, w),
    Equal.trans(Bool, Nat.is_eq(Word.to_nat(n, w), 0n), Sd.Word.is_zero(n, w), False{},
      Equal.sym(Bool, Sd.Word.is_zero(n, w), Nat.is_eq(Word.to_nat(n, w), 0n), word.is_zero.nat(n, w)), h))

def word.to_nat.pad(n: Nat, +m: Nat, w: Word(n)) -> {Word.to_nat(Nat.add(n, m), Sd.Word.pad(n, m, w)) == Word.to_nat(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      word.to_nat.zero(m)
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Nat, Nat, k => Nat.double(k), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t), word.to_nat.pad(p, m, t))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+Nat.double(k), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t), word.to_nat.pad(p, m, t))

def word.to_nat.cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) ->
  {Word.to_nat(Nat.add(n, m), Sd.Word.cat(n, m, a, b)) == Nat.add(Word.to_nat(n, a), Q.times2(n, Word.to_nat(m, b))) : Nat}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      +ih = word.to_nat.cat(p, m, t, b)
      %Q.times2.out(p, Word.to_nat(m, b)) : {Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))) == Nat.add(Nat.double(Word.to_nat(p, t)), _) : Nat}
      Equal.trans(Nat, Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))),
        Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))),
        Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))),
        Equal.cong(Nat, Nat, k => Nat.double(k), Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b)), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), ih),
        (%Equal.sym(Nat, Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))), Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))), Fr.dbl.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))))) :
          {_ == Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))) : Nat};
         %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), Fr.dbl.add(Word.to_nat(p, t))) :
          {Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))) == Nat.add(_, Nat.double(Q.times2(p, Word.to_nat(m, b)))) : Nat};
         %Equal.sym(Nat, Nat.double(Q.times2(p, Word.to_nat(m, b))), Nat.add(Q.times2(p, Word.to_nat(m, b)), Q.times2(p, Word.to_nat(m, b))), Fr.dbl.add(Q.times2(p, Word.to_nat(m, b)))) :
          {Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))) == Nat.add(Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), _) : Nat};
         lin.eq([Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))],
           Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}},
           Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}}, {==})))
    case 1n++p WCon{True{}, +t}:
      +ih = word.to_nat.cat(p, m, t, b)
      %Q.times2.out(p, Word.to_nat(m, b)) : {1n+Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))) == 1n+Nat.add(Nat.double(Word.to_nat(p, t)), _) : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))), Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))),
        Equal.trans(Nat, Nat.double(Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b))),
          Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))),
          Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))),
          Equal.cong(Nat, Nat, k => Nat.double(k), Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, b)), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), ih),
          (%Equal.sym(Nat, Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))), Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))), Fr.dbl.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))))) :
            {_ == Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))) : Nat};
           %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), Fr.dbl.add(Word.to_nat(p, t))) :
            {Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))) == Nat.add(_, Nat.double(Q.times2(p, Word.to_nat(m, b)))) : Nat};
           %Equal.sym(Nat, Nat.double(Q.times2(p, Word.to_nat(m, b))), Nat.add(Q.times2(p, Word.to_nat(m, b)), Q.times2(p, Word.to_nat(m, b))), Fr.dbl.add(Q.times2(p, Word.to_nat(m, b)))) :
            {Nat.add(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))) == Nat.add(Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), _) : Nat};
           lin.eq([Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))],
             Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}},
             Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}}, {==}))))

def word.to_nat.lt(n: Nat, w: Word(n)) -> L.Le(1n+Word.to_nat(n, w), Q.times2(n, 1n)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      +ih = word.to_nat.lt(p, t)
      %Q.times2.out(p, 1n) : L.Le(1n+Nat.double(Word.to_nat(p, t)), _)
      %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), Fr.dbl.add(Word.to_nat(p, t))) : L.Le(1n+_, Nat.double(Q.times2(p, 1n)))
      %Equal.sym(Nat, Nat.double(Q.times2(p, 1n)), Nat.add(Q.times2(p, 1n), Q.times2(p, 1n)), Fr.dbl.add(Q.times2(p, 1n))) : L.Le(1n+Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), _)
      Li.le([Word.to_nat(p, t), Q.times2(p, 1n)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (ih, (ih, Unit{})), {==})
    case 1n++p WCon{True{}, +t}:
      +ih = word.to_nat.lt(p, t)
      %Q.times2.out(p, 1n) : L.Le(2n+Nat.double(Word.to_nat(p, t)), _)
      %Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), Fr.dbl.add(Word.to_nat(p, t))) : L.Le(2n+_, Nat.double(Q.times2(p, 1n)))
      %Equal.sym(Nat, Nat.double(Q.times2(p, 1n)), Nat.add(Q.times2(p, 1n), Q.times2(p, 1n)), Fr.dbl.add(Q.times2(p, 1n))) : L.Le(2n+Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), _)
      Li.le([Word.to_nat(p, t), Q.times2(p, 1n)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (ih, (ih, Unit{})), {==})

def times2.le.r(n: Nat, +a: Nat, +b: Nat, h: L.Le(a, b)) -> L.Le(Q.times2(n, a), Q.times2(n, b)):
  match n:
    case 0n:
      h
    case 1n++p:
      +ih = times2.le.r(p, a, b, h)
      %Q.times2.out(p, a) : L.Le(_, Q.times2(1n+p, b))
      %Q.times2.out(p, b) : L.Le(Nat.double(Q.times2(p, a)), _)
      %Equal.sym(Nat, Nat.double(Q.times2(p, a)), Nat.add(Q.times2(p, a), Q.times2(p, a)), Fr.dbl.add(Q.times2(p, a))) : L.Le(_, Nat.double(Q.times2(p, b)))
      %Equal.sym(Nat, Nat.double(Q.times2(p, b)), Nat.add(Q.times2(p, b), Q.times2(p, b)), Fr.dbl.add(Q.times2(p, b))) : L.Le(Nat.add(Q.times2(p, a), Q.times2(p, a)), _)
      Li.le([Q.times2(p, a), Q.times2(p, b)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
        Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (ih, (ih, Unit{})), {==})

def min.of.le(a: Nat, b: Nat, h: L.Le(a, b)) -> {Nat.min(a, b) == a : Nat}:
  match a b h:
    case 0n _ _:
      {==}
    case 1n++p 0n h0:
      K.ff({0n == 1n+p : Nat}, h0)
    case 1n++p 1n++q h0:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.min(p, q), p, min.of.le(p, q, h0))

def min.of.ge(a: Nat, b: Nat, h: L.Le(b, a)) -> {Nat.min(a, b) == b : Nat}:
  match a b h:
    case _ 0n _:
      Na.min.zero(a)
    case 0n 1n++q h0:
      K.ff({0n == 1n+q : Nat}, h0)
    case 1n++p 1n++q h0:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.min(p, q), q, min.of.ge(p, q, h0))

def pow2.sixteen() -> {Q.times2(16n, 1n) == 65536n : Nat}:
  {==}

def word64.split.nat(+m: Word(64n)) ->
  {Word.to_nat(64n, m) == Nat.add(Word.to_nat(16n, Sd.Word.low(16n, 48n, m)), Q.times2(16n, Word.to_nat(48n, Sd.Word.high(16n, 48n, m)))) : Nat}:
  +lo = Sd.Word.low(16n, 48n, m)
  +hi = Sd.Word.high(16n, 48n, m)
  Equal.trans(Nat, Word.to_nat(64n, m), Word.to_nat(64n, Sd.Word.cat(16n, 48n, lo, hi)),
    Nat.add(Word.to_nat(16n, lo), Q.times2(16n, Word.to_nat(48n, hi))),
    Equal.cong(Word(64n), Nat, v => Word.to_nat(64n, v), m, Sd.Word.cat(16n, 48n, lo, hi),
      Equal.sym(Word(64n), Sd.Word.cat(16n, 48n, lo, hi), m, word.cat.split(16n, 48n, m))),
    word.to_nat.cat(16n, 48n, lo, hi))

def most.to_nat.if(z: Bool, +m: Word(64n), ez: {Sd.Word.is_zero(48n, Sd.Word.high(16n, 48n, m)) == z : Bool}) ->
  {U32.to_nat(Bool.pick(U32, z, U32{Sd.Word.pad(16n, 16n, Sd.Word.low(16n, 48n, m))}, 65535)) == Ls.Pages(m) : Nat}:
  match z ez:
    case True{} ez0:
      +lo = Sd.Word.low(16n, 48n, m)
      +hi = Sd.Word.high(16n, 48n, m)
      +em = word64.split.nat(m)
      +eh0 : {Word.to_nat(48n, hi) == 0n : Nat} = word.is_zero.true.nat(48n, hi, ez0)
      +em0 : {Word.to_nat(64n, m) == Word.to_nat(16n, lo) : Nat} =
        Equal.trans(Nat, Word.to_nat(64n, m), Nat.add(Word.to_nat(16n, lo), Q.times2(16n, 0n)), Word.to_nat(16n, lo),
          (%eh0 : {Word.to_nat(64n, m) == Nat.add(Word.to_nat(16n, lo), Q.times2(16n, _)) : Nat}; em),
          K.add.zero(Word.to_nat(16n, lo)))
      +hle : L.Le(Word.to_nat(16n, lo), 65535n) =
        (%Equal.sym(Nat, Q.times2(16n, 1n), 65536n, pow2.sixteen()) : L.Le(1n+Word.to_nat(16n, lo), _); word.to_nat.lt(16n, lo))
      Equal.trans(Nat, Word.to_nat(32n, Sd.Word.pad(16n, 16n, lo)), Word.to_nat(16n, lo), Nat.min(Word.to_nat(64n, m), 65535n),
        word.to_nat.pad(16n, 16n, lo),
        (%Equal.sym(Nat, Word.to_nat(64n, m), Word.to_nat(16n, lo), em0) : {Word.to_nat(16n, lo) == Nat.min(_, 65535n) : Nat};
         Equal.sym(Nat, Nat.min(Word.to_nat(16n, lo), 65535n), Word.to_nat(16n, lo), min.of.le(Word.to_nat(16n, lo), 65535n, hle))))
    case False{} ez0:
      +lo = Sd.Word.low(16n, 48n, m)
      +hi = Sd.Word.high(16n, 48n, m)
      +em = word64.split.nat(m)
      +hge1 = word.is_zero.false.ge1(48n, hi, ez0)
      +hge65536 : L.Le(65536n, Q.times2(16n, Word.to_nat(48n, hi))) =
        (%pow2.sixteen() : L.Le(_, Q.times2(16n, Word.to_nat(48n, hi))); times2.le.r(16n, 1n, Word.to_nat(48n, hi), hge1))
      +hge : L.Le(65535n, Word.to_nat(64n, m)) =
        (%Equal.sym(Nat, Word.to_nat(64n, m), Nat.add(Word.to_nat(16n, lo), Q.times2(16n, Word.to_nat(48n, hi))), em) : L.Le(65535n, _);
         Li.le([Word.to_nat(16n, lo), Q.times2(16n, Word.to_nat(48n, hi))], [Li.Two{Li.E.k{65536n}, Li.E.v{1n}}],
           Li.E.k{65535n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge65536, Unit{}), {==}))
      Equal.sym(Nat, Nat.min(Word.to_nat(64n, m), 65535n), 65535n, min.of.ge(Word.to_nat(64n, m), 65535n, hge))

# LAW: Sv.Spirv.most(m) equals Ls.Pages(m) as a Nat
def most.to_nat(+m: Word(64n)) -> {U32.to_nat(Sv.Spirv.most(m)) == Ls.Pages(m) : Nat}:
  most.to_nat.if(Sd.Word.is_zero(48n, Sd.Word.high(16n, 48n, m)), m, {==})

def min.le.r(a: Nat, b: Nat) -> L.Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.le.r(p, q)

# LAW: Sv.Spirv.most(m) is strictly below 65536
def most.lt65536(+m: Word(64n)) -> {U32.is_lt(Sv.Spirv.most(m), 65536) == True{} : Bool}:
  +x = Sv.Spirv.most(m)
  +hle : L.Le(Ls.Pages(m), 65535n) = min.le.r(Word.to_nat(64n, m), 65535n)
  Equal.trans(Bool, U32.is_lt(x, 65536), Nat.is_lt(U32.to_nat(x), U32.to_nat(65536)), True{}, Na.lt.to(x, 65536),
    (%Equal.sym(Nat, U32.to_nat(x), Ls.Pages(m), most.to_nat(m)) : {Nat.is_lt(_, U32.to_nat(65536)) == True{} : Bool};
     K.le.lt(Ls.Pages(m), 65536n, hle)))

def run.refused.of(+ms: List<&2, U32>, +m0: Sx.Module, +f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  ep: {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)) ==
       Some{Sv.Spirv.Program{[Sv.Spirv.Part{m0, Ds.Code.of(m0)}], code}} : Maybe<&2, Sv.Spirv.Program>}) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(ms, code), i, rs, Sv.Spirv.Driver{m, grows, False{}, turns, groups, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}:
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>,
    Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)),
    Some{Sv.Spirv.Program{[Sv.Spirv.Part{m0, Ds.Code.of(m0)}], code}}, ep) :
    {Sv.Spirv.start(_, False{}, f, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), order, turns, grows, Con{i, rs}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}
  {==}

# LAW: When accepts == False, Sv.Spirv.run returns refused for any valid compiled code
def run.refused(+f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  hlim: CodeFits(code)) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, False{}, turns, groups, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}:
  run.refused.of(Ma.Machine.words(), Ck.Tree(List.length(&2, U32, Ma.Machine.words())), f, code, i, rs, m, grows, turns, groups, order, program.machine(code, hlim))

def run.eq.host.of(+ms: List<&2, U32>, +f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  ep: {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)) ==
       Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, ms)), Ds.Code.of(Ck.Tree(List.length(&2, U32, ms)))}], code}} : Maybe<&2, Sv.Spirv.Program>}) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(ms, code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) ==
   Lw.Run(f, Lw.Host(List.length(&2, U32, ms), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}) : Sv.Spirv.Outcome}:
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>,
    Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(Ls.Code.bytes(ms, code)), ws => Sv.Spirv.program(ws)),
    Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, ms)), Ds.Code.of(Ck.Tree(List.length(&2, U32, ms)))}], code}}, ep) :
    {Sv.Spirv.start(_, True{}, f, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), order, turns, grows, Con{i, rs}) ==
     Lw.Run(f, Lw.Host(List.length(&2, U32, ms), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}) : Sv.Spirv.Outcome}
  {==}

# LAW: When accepts == True, Sv.Spirv.run equals Lw.Run over Lw.Host(len(Machine.words()), ...)
def run.eq.host(+f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  hlim: CodeFits(code)) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) ==
   Lw.Run(f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}) : Sv.Spirv.Outcome}:
  run.eq.host.of(Ma.Machine.words(), f, code, i, rs, m, grows, turns, groups, order, program.machine(code, hlim))

# LAW: Bridge from Md.Steps ending in o to Sv.Spirv.run ending in o (with sufficient fuel)
def run.ends(+f: Nat, +k: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>, +o: Sv.Spirv.Outcome,
  hlim: CodeFits(code),
  he: {Md.Steps(k, Md.Start(code, turns, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.Cfg.end{o} : Md.Cfg},
  enough: L.Le(Lw.Bound(k, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)})), f)) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == o : Sv.Spirv.Outcome}:
  Equal.trans(Sv.Spirv.Outcome,
    Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}),
    Lw.Run(f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}),
    o,
    run.eq.host(f, code, i, rs, m, grows, turns, groups, order, hlim),
    Lw.ends(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), code, order, turns, grows, Con{i, rs}, k, f, o,
      machine.single.le(), groups.pos(groups), he, enough))

def early.map(+a: Sv.Spirv.Outcome, +b: Sv.Spirv.Outcome, +o: Sv.Spirv.Outcome, e: {a == b : Sv.Spirv.Outcome},
  h: {b == o : Sv.Spirv.Outcome} | {b == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}) ->
  {a == o : Sv.Spirv.Outcome} | {a == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match h:
    case Inl{h1}:
      Inl{Equal.trans(Sv.Spirv.Outcome, a, b, o, e, h1)}
    case Inr{h2}:
      Inr{Equal.trans(Sv.Spirv.Outcome, a, b, Sv.Spirv.Outcome.not_done{}, e, h2)}

# LAW: Bridge from Md.Steps ending in o to Sv.Spirv.run ending in o or not_done for any fuel f
def run.early(+f: Nat, +k: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>, +o: Sv.Spirv.Outcome,
  hlim: CodeFits(code),
  he: {Md.Steps(k, Md.Start(code, turns, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.Cfg.end{o} : Md.Cfg}) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == o : Sv.Spirv.Outcome} |
    {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  early.map(
    Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}),
    Lw.Run(f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}),
    o,
    run.eq.host(f, code, i, rs, m, grows, turns, groups, order, hlim),
    Lw.early(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), code, order, turns, grows, Con{i, rs}, k, f, o,
      machine.single.le(), groups.pos(groups), he))

# LAW: Bridge from Md.Steps still running at Long(f, turns) to Sv.Spirv.run returning not_done
def run.goes_on(+f: Nat, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +groups: Word(16n), +order: List<&2, Nat>,
  +vs: List<&2, U32>, +mb: Mm.Buffers, +b: Nat, +r: Md.Rest,
  hlim: CodeFits(code),
  he: {Md.Steps(Lw.Long(f, turns), Md.Start(code, turns, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}) ->
  {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  Equal.trans(Sv.Spirv.Outcome,
    Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, groups, order}),
    Lw.Run(f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m)), code, order, turns, grows, Con{i, rs}),
    Sv.Spirv.Outcome.not_done{},
    run.eq.host(f, code, i, rs, m, grows, turns, groups, order, hlim),
    Lw.goes_on(List.length(&2, U32, Ma.Machine.words()), U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), Sv.Spirv.most(m), code, order, turns, grows, Con{i, rs}, f, vs, mb, b, r,
      machine.single.le(), groups.pos(groups), he))

# Section 5: Initial buffer/layout facts on Sv.Spirv.first(code) and Source.bytes unpacking
# -----------------------------------------------------------------------------------------

def first.control.zero(+code: List<&2, U32>, +i: U32, +hlt: {U32.is_lt(i, 16384) == True{} : Bool}) ->
  Ov.Reads(Sv.Spirv.first(code), 0, i, 0):
  +h30 : {U32.is_lt(i, 1073741824) == True{} : Bool} = Q.lt.trans(i, 16384, 1073741824, hlt, {==})
  +hhas : {Me.Has(Sv.Spirv.buffer(16384, Nil{}), i) == True{} : Bool} = K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, 16384), h30, hlt)
  %Equal.sym(Bool, Me.Has(Sv.Spirv.buffer(16384, Nil{}), i), True{}, hhas) :
    {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(32n), Tr.Tree.get(Word(32n), Tr.Tree.none{}, i), Word.zero(32n))}}, None{}) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, Word(32n)>, Tr.Tree.get(Word(32n), Tr.Tree.none{}, i), None{}, Tp.none(Word(32n), i)) :
    {Some{U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))}} == Some{0} : Maybe<&2, U32>}
  {==}

def first.control.val(+code: List<&2, U32>, +i: U32) -> {Sv.Spirv.control(Sv.Spirv.first(code), i) == 0 : U32}:
  %Equal.sym(Maybe<&2, Word(32n)>, Tr.Tree.get(Word(32n), Tr.Tree.none{}, i), None{}, Tp.none(Word(32n), i)) :
    {U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))} == 0 : U32}
  {==}

def first.control.six(+code: List<&2, U32>) ->
  K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 0, 0),
    K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 1, 0),
      K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 2, 0),
        K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 3, 0),
          K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 4, 0),
            Ov.Reads(Sv.Spirv.first(code), 0, 5, 0)))))):
  (first.control.zero(code, 0, {==}),
   (first.control.zero(code, 1, {==}),
    (first.control.zero(code, 2, {==}),
     (first.control.zero(code, 3, {==}),
      (first.control.zero(code, 4, {==}),
       first.control.zero(code, 5, {==}))))))

def first.size0(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 0) == Some{16384} : Maybe<&2, U32>}:
  {==}

def first.size1(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 1) == Some{0} : Maybe<&2, U32>}:
  {==}

def first.size2(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 2) == Some{0} : Maybe<&2, U32>}:
  {==}

def first.size3(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 3) == Some{U32.from_nat(List.length(&2, U32, code))} : Maybe<&2, U32>}:
  {==}

def first.big(+code: List<&2, U32>) -> Llo.Big(Sv.Spirv.first(code)):
  (16384, ({==}, {==}))

def U32.word(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def fits30.of.u32(u: U32, hp: {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, U32.word(u))) == U32.word(u) : Word(32n)}) ->
  {N.fits(30n, U32.to_nat(u)) == True{} : Bool}:
  match u hp:
    case U32{+w} hp0:
      +lo = Sd.Word.low(30n, 2n, w)
      +ew : {Word.to_nat(32n, w) == Word.to_nat(30n, lo) : Nat} =
        Equal.trans(Nat, Word.to_nat(32n, w), Word.to_nat(32n, Sd.Word.pad(30n, 2n, lo)), Word.to_nat(30n, lo),
          Equal.cong(Word(32n), Nat, v => Word.to_nat(32n, v), w, Sd.Word.pad(30n, 2n, lo), Equal.sym(Word(32n), Sd.Word.pad(30n, 2n, lo), w, hp0)),
          word.to_nat.pad(30n, 2n, lo))
      %Equal.sym(Nat, Word.to_nat(32n, w), Word.to_nat(30n, lo), ew) : {N.fits(30n, _) == True{} : Bool}
      D.fits.to(30n, lo)

def fits30.of.le(+n: Nat, +m: U32, hp: {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, U32.word(m))) == U32.word(m) : Word(32n)}, +hle: L.Le(n, U32.to_nat(m))) ->
  {N.fits(30n, n) == True{} : Bool}:
  N.fits.le(30n, n, U32.to_nat(m), hle, fits30.of.u32(m, hp))

def tree.get.below(ws: List<&2, U32>, +k: Nat, +j: Nat, +t: Tr.Tree<Word(32n)>,
  +hjk: Li.Le(1n+j, k), +hfit: {N.fits(32n, Nat.add(k, List.length(&2, U32, ws))) == True{} : Bool}) ->
  {Tr.Tree.get(Word(32n), Sv.Spirv.tree(ws, U32.from_nat(k), t), U32.from_nat(j)) == Tr.Tree.get(Word(32n), t, U32.from_nat(j)) : Maybe<&2, Word(32n)>}:
  match ws hfit:
    case Nil{} _:
      {==}
    case Con{U32{+w}, +rest} +hf0:
      +hfk = N.fits.le(32n, k, Nat.add(k, 1n+List.length(&2, U32, rest)),
        Li.le([k, List.length(&2, U32, rest)], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==}), hf0)
      +hfj = N.fits.le(32n, j, k, Li.le([j, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hjk, Unit{}), {==}), hfk)
      +hne : {U32.is_eq(U32.from_nat(j), U32.from_nat(k)) == False{} : Bool} =
        (%Equal.sym(U32, U32.from_nat(j), Gr.U(j), N.u32.from(j)) : {U32.is_eq(_, U32.from_nat(k)) == False{} : Bool};
         %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_eq(Gr.U(j), _) == False{} : Bool};
         Equal.trans(Bool, U32.is_eq(Gr.U(j), Gr.U(k)), Nat.is_eq(j, k), False{}, Nu.eq(j, k, hfj, hfk), K.lt.ne(j, k, K.le.lt(j, k, hjk))))
      +hf1 : {N.fits(32n, Nat.add(1n+k, List.length(&2, U32, rest))) == True{} : Bool} =
        (%K.add.succ(k, List.length(&2, U32, rest)) : {N.fits(32n, _) == True{} : Bool}; hf0)
      Equal.trans(Maybe<&2, Word(32n)>,
        Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(j)),
        Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), U32.from_nat(j)),
        Tr.Tree.get(Word(32n), t, U32.from_nat(j)),
        tree.get.below(rest, 1n+k, j, Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), K.le.succ(1n+j, k, hjk), hf1),
        Tp.other(Word(32n), U32.from_nat(j), U32.from_nat(k), w, t, hne))

def first.code.go(ws: List<&2, U32>, +k: Nat, +n: Nat, +t: Tr.Tree<Word(32n)>, +m: Mm.Buffers,
  +hat: {Mm.Buffers.at(m, 3) == Some{Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(ws, U32.from_nat(k), t), Tr.Tree.none{}}} : Maybe<&2, Mm.Buffer>},
  +hle: Li.Le(Nat.add(k, List.length(&2, U32, ws)), n),
  +hfn30: {N.fits(30n, n) == True{} : Bool}) ->
  De.Code(ws, m, U32.from_nat(k)):
  match ws hat hle:
    case Nil{} _ _:
      Unit{}
    case Con{U32{+w}, +rest} +hat0 +hle0:
      +hfn = Nu.small(30n, n, {==}, hfn30)
      +hkn : Li.Le(1n+k, n) =
        Li.le([k, List.length(&2, U32, rest), n],
          [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}}],
          Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hle0, Unit{}), {==})
      +hfk30 = N.fits.le(30n, k, n, Li.le([k, n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hkn, Unit{}), {==}), hfn30)
      +hfk = Nu.small(30n, k, {==}, hfk30)
      +hfit_rest : {N.fits(32n, Nat.add(1n+k, List.length(&2, U32, rest))) == True{} : Bool} =
        N.fits.le(32n, Nat.add(1n+k, List.length(&2, U32, rest)), n, (%K.add.succ(k, List.length(&2, U32, rest)) : Li.Le(_, n); hle0), hfn)
      +hget : {Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(k)) == Some{w} : Maybe<&2, Word(32n)>} =
        Equal.trans(Maybe<&2, Word(32n)>,
          Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(k)),
          Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), U32.from_nat(k)),
          Some{w},
          tree.get.below(rest, 1n+k, k, Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), K.le.refl(1n+k), hfit_rest),
          Tp.set(Word(32n), U32.from_nat(k), w, t))
      +hhas : {Me.Has(Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), Tr.Tree.none{}}, U32.from_nat(k)) == True{} : Bool} =
        K.and.i(U32.is_lt(U32.from_nat(k), 1073741824), U32.is_lt(U32.from_nat(k), U32.from_nat(n)),
          (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_lt(_, 1073741824) == True{} : Bool}; Fr.lt.pow30(k, hfk30)),
          (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_lt(_, U32.from_nat(n)) == True{} : Bool};
           %Equal.sym(U32, U32.from_nat(n), Gr.U(n), N.u32.from(n)) : {U32.is_lt(Gr.U(k), _) == True{} : Bool};
           Nu.lt.yes(k, n, hfk, hfn, hkn)))
      +hr0 : F.At(m, 3, U32.from_nat(k), U32{w}) =
        (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 3), Some{Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), Tr.Tree.none{}}}, hat0) :
          {Maybe.bind(&2, Mm.Buffer, U32, _, b => Me.Read.of(b, U32.from_nat(k))) == Some{U32{w}} : Maybe<&2, U32>};
         %Equal.sym(Bool, Me.Has(Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), Tr.Tree.none{}}, U32.from_nat(k)), True{}, hhas) :
          {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(32n), Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(k)), Word.zero(32n))}}, None{}) == Some{U32{w}} : Maybe<&2, U32>};
         %Equal.sym(Maybe<&2, Word(32n)>, Tr.Tree.get(Word(32n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w)), U32.from_nat(k)), Some{w}, hget) :
          {Some{U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))}} == Some{U32{w}} : Maybe<&2, U32>}; {==})
      +einc : {U32.add(U32.from_nat(k), 1) == U32.from_nat(1n+k) : U32} =
        (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(_, 1) == U32.from_nat(1n+k) : U32};
         %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.add(Gr.U(k), 1) == _ : U32};
         Gr.eq([k], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==}))
      (hr0,
       %Equal.sym(U32, U32.add(U32.from_nat(k), 1), U32.from_nat(1n+k), einc) : De.Code(rest, m, _);
       first.code.go(rest, 1n+k, n, Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), m, hat0,
         (%K.add.succ(k, List.length(&2, U32, rest)) : Li.Le(_, n); hle0), hfn30))

# LAW: Sv.Spirv.first(code) holds all words of code in buffer 3 starting at 0
def first.code(+code: List<&2, U32>, hlim: CodeFits(code)) ->
  De.Code(code, Sv.Spirv.first(code), 0):
  (+lim, (elim, h)) = hlim
  +hp : {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, U32.word(lim))) == U32.word(lim) : Word(32n)} =
    (%Equal.sym(U32, lim, 1073725440, elim) : {Sd.Word.pad(30n, 2n, Sd.Word.low(30n, 2n, U32.word(_))) == U32.word(_) : Word(32n)}; {==})
  first.code.go(code, 0n, List.length(&2, U32, code), Tr.Tree.none{}, Sv.Spirv.first(code), {==}, K.le.refl(List.length(&2, U32, code)),
    fits30.of.le(List.length(&2, U32, code), lim, hp, h))

# LAW: Bundled initial layout facts on Sv.Spirv.first(code)
def first.layout(+code: List<&2, U32>, hlim: CodeFits(code)) ->
  K.P2(Llo.Big(Sv.Spirv.first(code)),
    K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 0, 0),
      K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 1, 0),
        K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 2, 0),
          K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 3, 0),
            K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 4, 0),
              K.P2(Ov.Reads(Sv.Spirv.first(code), 0, 5, 0),
                K.P2({W.Size(Sv.Spirv.first(code), 0) == Some{16384} : Maybe<&2, U32>},
                  K.P2({W.Size(Sv.Spirv.first(code), 1) == Some{0} : Maybe<&2, U32>},
                    K.P2({W.Size(Sv.Spirv.first(code), 2) == Some{0} : Maybe<&2, U32>},
                      K.P2({W.Size(Sv.Spirv.first(code), 3) == Some{U32.from_nat(List.length(&2, U32, code))} : Maybe<&2, U32>},
                        De.Code(code, Sv.Spirv.first(code), 0)))))))))))):
  (first.big(code),
   (first.control.zero(code, 0, {==}),
    (first.control.zero(code, 1, {==}),
     (first.control.zero(code, 2, {==}),
      (first.control.zero(code, 3, {==}),
       (first.control.zero(code, 4, {==}),
        (first.control.zero(code, 5, {==}),
         ({==}, ({==}, ({==}, ({==}, first.code(code, hlim))))))))))))

# Unpacking Ls.Source.bytes / Lk.Program.code into code + length limit <= 1073725440
# ----------------------------------------------------------------------------------

def code.fit.in.ok(b: Bool, +ws: List<&2, U32>, +code: List<&2, U32>,
  h: {Bool.pick(Maybe<&2, List<&2, U32>>, b, Some{ws}, None{}) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  K.P2({b == True{} : Bool}, {ws == code : List<&2, U32>}):
  match b h:
    case True{} h0:
      ({==}, K.some.inj(List<&2, U32>, ws, code, h0))
    case False{} h0:
      K.none.some(List<&2, U32>, K.P2({False{} == True{} : Bool}, {ws == code : List<&2, U32>}), code, h0)

def bind.code.fit.ok(m: Maybe<&2, List<&2, U32>>, +lim: U32, +code: List<&2, U32>,
  h: {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, m, ws => Lk.Code.fit.in(ws, lim)) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  K.P2({m == Some{code} : Maybe<&2, List<&2, U32>>}, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}):
  match m h:
    case None{} h0:
      K.none.some(List<&2, U32>, K.P2({None{} == Some{code} : Maybe<&2, List<&2, U32>>}, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}), code, h0)
    case Some{+ws} h0:
      +p = code.fit.in.ok(Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)), ws, code, h0)
      +hle = K.p2.fst({Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)) == True{} : Bool}, {ws == code : List<&2, U32>}, p)
      +ew = K.p2.snd({Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)) == True{} : Bool}, {ws == code : List<&2, U32>}, p)
      (Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, zs => Some{zs}, ws, code, ew),
       (%ew : {Nat.is_le(List.length(&2, U32, _), U32.to_nat(lim)) == True{} : Bool}; hle))

def program.code.go.ok(ok: Bool, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +n: U32, +lim: U32, +code: List<&2, U32>,
  h: {Lk.Program.code.go(ok, regs, bs, n, lim) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}:
  match ok h:
    case False{} h0:
      K.none.some(List<&2, U32>, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}, code, h0)
    case True{} h0:
      +b0 = Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(n)), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, n)
      K.p2.snd({b0 == Some{code} : Maybe<&2, List<&2, U32>>}, {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool},
        bind.code.fit.ok(b0, lim, code, h0))

def program.code.fits.in(b: Lk.Box, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +code: List<&2, U32>,
  elim: {lim == 1073725440 : U32},
  h: {Lk.Program.code.in(b, regs, bs, most, lim) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  CodeFits(code):
  match b h:
    case Lk.Box{} h0:
      +top = Lk.Bodies.top(bs, 8n)
      +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
      (lim, (elim, program.code.go.ok(Nat.is_le(top, U32.to_nat(cap)), regs, bs, U32.from_nat(top), lim, code, h0)))

def program.code.fits.box(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32, +code: List<&2, U32>,
  elim: {Lk.Box.limit(b) == 1073725440 : U32},
  h: {Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  CodeFits(code):
  program.code.fits.in(b, Lk.Box.regs(b), bs, most, Lk.Box.limit(b), code, elim, h)

# LAW: Any code produced by Lk.Program.code satisfies the SPIR-V code size bound 1073725440
def program.code.fits(+bs: List<&2, Cd.Body>, +most: U32, +code: List<&2, U32>,
  h: {Lk.Program.code(bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  CodeFits(code):
  program.code.fits.box(Lk.Box{}, bs, most, code, {==}, h)

def code.bytes.box.eq.of(+b: Lk.Box, code: List<&2, U32>) ->
  {Ls.Code.bytes.box(b, code) == Ls.Code.bytes(Lk.Box.words(b), code) : List<&2, Word(8n)>}:
  match code:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def map.bytes.box.ok(m: Maybe<&2, List<&2, U32>>, +b: Lk.Box, +w: List<&2, Word(8n)>,
  h: {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Ls.Code.bytes.box(b, ws), m) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, List<&2, U32>, code => K.P2({m == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>})>:
  match m h:
    case None{} h0:
      K.none.some(List<&2, Word(8n)>, Sigma<&2, &2, List<&2, U32>, code => K.P2({None{} == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>})>, w, h0)
    case Some{+code} h0:
      (code, ({==}, Equal.sym(List<&2, Word(8n)>, Ls.Code.bytes.box(b, code), w, K.some.inj(List<&2, Word(8n)>, Ls.Code.bytes.box(b, code), w, h0))))

def source.bytes.of.pack(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32, +w: List<&2, Word(8n)>,
  elim: {Lk.Box.limit(b) == 1073725440 : U32},
  p: Sigma<&2, &2, List<&2, U32>, code => K.P2({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>})>) ->
  Sigma<&2, &2, List<&2, U32>, code =>
    K.P2({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>},
      K.P2({w == Ls.Code.bytes(Lk.Box.words(b), code) : List<&2, Word(8n)>},
        CodeFits(code)))>:
  (+code, +p1) = p
  +hc = K.p2.fst({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>}, p1)
  +ew0 = K.p2.snd({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(b, code) : List<&2, Word(8n)>}, p1)
  +ew = Equal.trans(List<&2, Word(8n)>, w, Ls.Code.bytes.box(b, code), Ls.Code.bytes(Lk.Box.words(b), code), ew0, code.bytes.box.eq.of(b, code))
  (code, (hc, (ew, program.code.fits.box(b, bs, most, code, elim, hc))))

def bodies.bytes.of.box(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32, +w: List<&2, Word(8n)>,
  elim: {Lk.Box.limit(b) == 1073725440 : U32},
  h: {Ls.Bodies.bytes.of(b, bs, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, List<&2, U32>, code =>
    K.P2({Lk.Program.code.box(b, bs, most) == Some{code} : Maybe<&2, List<&2, U32>>},
      K.P2({w == Ls.Code.bytes(Lk.Box.words(b), code) : List<&2, Word(8n)>},
        CodeFits(code)))>:
  source.bytes.of.pack(b, bs, most, w, elim, map.bytes.box.ok(Lk.Program.code.box(b, bs, most), b, w, h))

# LAW: Unpack Ls.Source.bytes(c, most) == Some{w} into code, Code.bytes equation, and size bound
def source.bytes.of(+c: Rp.Source, +most: U32, +w: List<&2, Word(8n)>,
  h: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, List<&2, U32>, code =>
    K.P2({Lk.Program.code(Ls.Source.bodies(c), most) == Some{code} : Maybe<&2, List<&2, U32>>},
      K.P2({w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>},
        CodeFits(code)))>:
  bodies.bytes.of.box(Lk.Box{}, Ls.Source.bodies(c), most, w, {==}, h)
