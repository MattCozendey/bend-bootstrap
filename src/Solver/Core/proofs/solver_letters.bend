import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/sums.bend as U
import ../impl.bend as C
import ../laws.bend as La
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ./state.bend as St
import ./impl.bend as I
import ./top_ask.bend as As
import ./top_core.bend as Co
import ./top_four.bend as Fo
import ./top_law.bend as Tl
import ./solver_check.bend as Ck
import ./solver_whole.bend as Wh

# The core gives a letter for each def that is asked
# ==================================================

def Bytes() -> Data:
  List<&2, Word(8n)>

type Long<-bs: Bytes(), -r: C.Reply, -m: Nat> is Data:
  Long{l: Bytes(), -c: C.Core, e: {r == C.Reply{l, c} : C.Reply}, k: As.Asking<bs, c>, el: {List.length(&2, Word(8n), l) == m : Nat}}

def long_put(-bs: Bytes(), +i: U32, +p: Nat, -j: U32, -m: Nat, -t: C.Tell, +l: Bytes(), a: As.Asked<bs, t, j>,
  f: @b: U32 -> @-c: C.Core -> As.Asking<bs, c> -> Long<bs, C.Core.check(p, i, C.Reply{Con{Sd.Byte.from_u32(b), l}, c}), m>) -> Long<bs, C.Core.check(p, i, C.Reply.put(t, l)), m>:
  match a:
    case As.Asked{+b, c, e, k, _}:
      %Equal.sym(C.Tell, t, C.Tell{b, c}, e) : Long<bs, C.Core.check(p, i, C.Reply.put(_, l)), m>
      f(b, c, k)

def long_all(n: Nat, -bs: Bytes(), +i: U32, +l: Bytes(), -c: C.Core, k: As.Asking<bs, c>) -> Long<bs, C.Core.check(n, i, C.Reply{l, c}), Nat.add(n, List.length(&2, Word(8n), l))>:
  match n:
    case 0n:
      Long{l, c, {==}, k, {==}}
    case 1n++p:
      %K.add.succ(p, List.length(&2, Word(8n), l)) : Long<bs, C.Core.check(1n+p, i, C.Reply{l, c}), _>
      long_put(bs, i, p, U32.add(i, U.U(p)), Nat.add(p, 1n+List.length(&2, Word(8n), l)), C.Core.one(c, U32.add(i, U.U(p))), l, As.ask_one(bs, c, k, U32.add(i, U.U(p))),
        b => c2 => k2 => long_all(p, bs, i, Con{Sd.Byte.from_u32(b), l}, c2, k2))

# the letters of a reply start at its byte 12
def end_drop(-l: Bytes(), -c: C.Core, h: As.Shape<c>) -> {V.Bytes.drop(12n, La.Reply.bytes(C.Reply.stats(l, c))) == l : Bytes()}:
  match h:
    case As.Shape{r, us, room, known, whole, steps, most, reads, e}:
      %Equal.sym(C.Core, c, C.Core{r, us, room, known, whole, steps, most, reads}, e) : {V.Bytes.drop(12n, La.Reply.bytes(C.Reply.stats(l, _))) == l : Bytes()}
      {==}

def long_end(-bs: Bytes(), -r: C.Reply, -m: Nat, a: Long<bs, r, m>) -> {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(C.Reply.end(r)))) == m : Nat}:
  match a:
    case Long{+l, c, e, k, el}:
      %Equal.sym(C.Reply, r, C.Reply{l, c}, e) : {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(C.Reply.end(_)))) == m : Nat}
      %Equal.sym(Bytes(), V.Bytes.drop(12n, La.Reply.bytes(C.Reply.stats(l, c))), l, end_drop(l, c, As.shape(bs, c, k))) : {List.length(&2, Word(8n), _) == m : Nat}
      el

# the reply to the question for n defs from the index from on
def Said(from: U32, n: U32, c: C.Core) -> C.Reply:
  C.Reply.end(C.Core.check(U32.to_nat(n), from, C.Reply{Nil{}, C.Core.freeze(c)}))

def ask_is(+from: U32, +n: U32, -c: C.Core) -> {C.Core.run(La.Command.ask(from, n), c) == Said(from, n, c) : C.Reply}:
  %Equal.sym(C.Num, C.Num.next(C.Bytes.four(from, C.Bytes.four(n, Nil{}))), C.Num{from, C.Bytes.four(n, Nil{})}, Fo.next_four(from, C.Bytes.four(n, Nil{}))) : {C.Core.ask(c, _) == Said(from, n, c) : C.Reply}
  %Equal.sym(C.Num, C.Num.next(C.Bytes.four(n, Nil{})), C.Num{n, Nil{}}, Fo.next_four(n, Nil{})) : {C.Core.ask.count(c, from, _) == Said(from, n, c) : C.Reply}
  {==}

# the core after the commands, whatever they are, gives n letters when it is asked for n defs
def ask_letters(+cs: List<&2, Bytes()>, +n: U32) -> {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(C.Core.run(La.Command.ask(0, n), La.Core.after(cs, C.Core.first()))))) == U32.to_nat(n) : Nat}:
  %Equal.sym(C.Reply, C.Core.run(La.Command.ask(0, n), La.Core.after(cs, C.Core.first())), Said(0, n, La.Core.after(cs, C.Core.first())), ask_is(0, n, La.Core.after(cs, C.Core.first()))) :
    {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(_))) == U32.to_nat(n) : Nat}
  %K.add.zero(U32.to_nat(n)) : {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(Said(0, n, La.Core.after(cs, C.Core.first()))))) == _ : Nat}
  long_end(La.Commands.book(cs, Nil{}), C.Core.check(U32.to_nat(n), 0, C.Reply{Nil{}, C.Core.freeze(La.Core.after(cs, C.Core.first()))}), Nat.add(U32.to_nat(n), 0n),
    long_all(U32.to_nat(n), La.Commands.book(cs, Nil{}), 0, Nil{}, C.Core.freeze(La.Core.after(cs, C.Core.first())),
      Tl.freeze(La.Commands.book(cs, Nil{}), La.Core.after(cs, C.Core.first()), Tl.after(cs, Nil{}, C.Core.first(), Tl.first()))))
