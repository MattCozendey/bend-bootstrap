import Base
import ./impl.bend as W
import ../Shared/shared.bend as Sd
import ./wide.bend as X

# The wire format keeps the i32 function, local and block signatures. A
# typed operand stack permits i64 and v128 temporaries. Their low limbs
# come first in the machine's existing U32 stack. Each operator costs one
# step, regardless of its width. Calling and branching move only i32s.
#
# Use an uninhabitable type index for internal instructions so the same
# frames, labels and call stack work with either decoder. A type vector
# has at most 0xffffffff entries. The decoder rejects this index on the
# wire before building the internal representation.

def Extended.pack(tag: U32, imm: List<&2, W.Wasm.Instr>) -> W.Wasm.Instr:
  W.Wasm.Instr.block{W.Wasm.Blocktype.index{4294967295}, W.Wasm.Instr.const{tag} <> imm}

def Extended.index(bt: W.Wasm.Blocktype) -> Bool:
  match bt:
    case W.Wasm.Blocktype.index{x}: U32.is_eq(x, 4294967295)
    case _: False{}

def Extended.raw(t: Maybe<&2, W.Wasm.Decoded<W.Wasm.Token>>) -> Maybe<&2, W.Wasm.Decoded<W.Wasm.Token>>:
  match t:
    case Some{W.Wasm.Decoded{W.Wasm.Token.start{loop, +bt}, r}}:
      Bool.pick(Maybe<&2, W.Wasm.Decoded<W.Wasm.Token>>, Extended.index(bt), None{},
        Some{W.Wasm.Decoded{W.Wasm.Token.start{loop, bt}, r}})
    case other: other

def Extended.constant64(x: X.I64) -> W.Wasm.Instr:
  match x:
    case X.I64{lo, hi}: Extended.pack(0, [W.Wasm.Instr.const{lo}, W.Wasm.Instr.const{hi}])

def Extended.constant128(x: X.V128) -> W.Wasm.Instr:
  match x:
    case X.V128{a, b, c, d}:
      Extended.pack(1, [W.Wasm.Instr.const{a}, W.Wasm.Instr.const{b}, W.Wasm.Instr.const{c}, W.Wasm.Instr.const{d}])

def Extended.simd(op: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<W.Wasm.Token>>:
  match op:
    # v128.load
    case 0n: W.Wasm.decode.memarg(4, o => Extended.pack(4, [W.Wasm.Instr.const{o}]), bs)
    # v128.store
    case 11n: W.Wasm.decode.memarg(4, o => Extended.pack(5, [W.Wasm.Instr.const{o}]), bs)
    # v128.const
    case 12n: W.Wasm.decode.bind(X.V128, W.Wasm.Token, X.V128.decode(bs), x => r => W.Wasm.decode.as(Extended.constant128(x), r))
    # i8x16.splat
    case 15n: W.Wasm.decode.as(Extended.pack(21, []), bs)
    # i8x16.eq
    case 35n: W.Wasm.decode.as(Extended.pack(22, []), bs)
    # v128.and
    case 78n: W.Wasm.decode.as(Extended.pack(18, []), bs)
    # v128.or
    case 80n: W.Wasm.decode.as(Extended.pack(19, []), bs)
    # v128.xor
    case 81n: W.Wasm.decode.as(Extended.pack(20, []), bs)
    # i8x16.bitmask
    case 100n: W.Wasm.decode.as(Extended.pack(23, []), bs)
    case _: None{}

# Bound the U32 subopcode before converting to unary Nat.
def Extended.prefixed(ok: Bool, op: U32, bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<W.Wasm.Token>>:
  match ok:
    case True{}: Extended.simd(U32.to_nat(op), bs)
    case False{}: None{}

def Extended.decode.token(+op: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<W.Wasm.Token>>:
  match op:
    # i64.load
    case 41n: W.Wasm.decode.memarg(3, o => Extended.pack(2, [W.Wasm.Instr.const{o}]), bs)
    # i64.store
    case 55n: W.Wasm.decode.memarg(3, o => Extended.pack(3, [W.Wasm.Instr.const{o}]), bs)
    # i64.const
    case 66n: W.Wasm.decode.bind(X.I64, W.Wasm.Token, X.I64.decode(bs), x => r => W.Wasm.decode.as(Extended.constant64(x), r))
    # i64.eqz
    case 80n: W.Wasm.decode.as(Extended.pack(8, []), bs)
    # i64.eq
    case 81n: W.Wasm.decode.as(Extended.pack(9, []), bs)
    # i64.ne
    case 82n: W.Wasm.decode.as(Extended.pack(10, []), bs)
    # i64.add
    case 124n: W.Wasm.decode.as(Extended.pack(11, []), bs)
    # i64.sub
    case 125n: W.Wasm.decode.as(Extended.pack(12, []), bs)
    # i64.and
    case 131n: W.Wasm.decode.as(Extended.pack(13, []), bs)
    # i64.or
    case 132n: W.Wasm.decode.as(Extended.pack(14, []), bs)
    # i64.xor
    case 133n: W.Wasm.decode.as(Extended.pack(15, []), bs)
    # i64.shl
    case 134n: W.Wasm.decode.as(Extended.pack(16, []), bs)
    # i64.shr_u
    case 136n: W.Wasm.decode.as(Extended.pack(17, []), bs)
    # i32.wrap_i64
    case 167n: W.Wasm.decode.as(Extended.pack(6, []), bs)
    # i64.extend_i32_u
    case 173n: W.Wasm.decode.as(Extended.pack(7, []), bs)
    case 253n:
      W.Wasm.decode.bind(U32, W.Wasm.Token, W.Wasm.decode.u32(bs), +sub => r =>
        Extended.prefixed(U32.is_le(sub, 100), sub, r))
    case _: Extended.raw(W.Wasm.decode.token(op, bs))

def Extended.decode.instrs.go(fuel: Nat, bs: List<&2, Word(8n)>, xs: List<&2, W.Wasm.Instr>, st: List<&2, W.Wasm.Open>
) -> Maybe<&2, W.Wasm.Decoded<List<&2, W.Wasm.Instr>>>:
  match fuel bs:
    case 0n _:
      None{}
    case 1n+p Nil{}:
      None{}
    case 1n+p Con{op, rest}:
      W.Wasm.decode.instrs.then(Extended.decode.token(Word.to_nat(8n, op), rest), xs, st,
        r => ys => st2 => Extended.decode.instrs.go(p, r, ys, st2))

def Extended.decode.instrs(fuel: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<List<&2, W.Wasm.Instr>>>:
  Extended.decode.instrs.go(fuel, bs, Nil{}, Nil{})

def Extended.decode.func.body(n: Maybe<&2, U32>, +bs: List<&2, Word(8n)>
) -> Maybe<&2, W.Wasm.Decoded<W.Wasm.Code>>:
  match n:
    case None{}:
      None{}
    case Some{k}:
      W.Wasm.decode.bind(List<&2, W.Wasm.Instr>, W.Wasm.Code, Extended.decode.instrs(1n+List.length(&2, Word(8n), bs), bs), b => r =>
        Some{W.Wasm.Decoded{W.Wasm.Code{U32.to_nat(k), b}, r}})

def Extended.decode.func(bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<W.Wasm.Code>>:
  W.Wasm.decode.bind(List<&2, U32>, W.Wasm.Code, W.Wasm.decode.vec(~U32, ~W.Wasm.decode.local, bs), ns => r =>
    Extended.decode.func.body(W.Wasm.locals.sum(ns, 0), r))

def Extended.decode.code(bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<W.Wasm.Code>>:
  W.Wasm.decode.bind(Nat, W.Wasm.Code, W.Wasm.decode.count(bs), n => r =>
    W.Wasm.decode.bind(List<&2, Word(8n)>, W.Wasm.Code, W.Wasm.decode.take(n, r), c => r2 =>
      W.Wasm.decode.whole(W.Wasm.Code, Extended.decode.func(c), r2)))

def Extended.decode.module.parts(+ss: List<&2, W.Wasm.Section>
) -> Maybe<&2, W.Wasm.Module>:
  Maybe.bind(&2, List<&2, W.Wasm.Type>, W.Wasm.Module, W.Wasm.decode.part(~W.Wasm.Type, ~W.Wasm.decode.functype, W.Wasm.sections.find(ss, 1)), ts =>
    Maybe.bind(&2, List<&2, U32>, W.Wasm.Module, W.Wasm.decode.part(~U32, ~W.Wasm.decode.u32, W.Wasm.sections.find(ss, 3)), idx =>
      Maybe.bind(&2, Maybe<&2, W.Wasm.Limits>, W.Wasm.Module,
        W.Wasm.decode.one(W.Wasm.Limits, W.Wasm.decode.part(~W.Wasm.Limits, ~W.Wasm.decode.limits, W.Wasm.sections.find(ss, 5))), mem =>
        Maybe.bind(&2, List<&2, W.Wasm.Export>, W.Wasm.Module, W.Wasm.decode.part(~W.Wasm.Export, ~W.Wasm.decode.export, W.Wasm.sections.find(ss, 7)), es =>
          Maybe.bind(&2, List<&2, W.Wasm.Code>, W.Wasm.Module, W.Wasm.decode.part(~W.Wasm.Code, ~Extended.decode.code, W.Wasm.sections.find(ss, 10)), cs =>
            Maybe.bind(&2, Maybe<&2, W.Wasm.Segment>, W.Wasm.Module,
              W.Wasm.decode.one(W.Wasm.Segment, W.Wasm.decode.part(~W.Wasm.Segment, ~W.Wasm.decode.data, W.Wasm.sections.find(ss, 11))), seg =>
              Maybe.bind(&2, List<&2, W.Wasm.Func>, W.Wasm.Module, W.Wasm.funcs.of(idx, cs), fs =>
                Some{W.Wasm.Module{ts, fs, mem, es, seg}})))))))

def Extended.decode.module.if(ok: Bool, +ss: List<&2, W.Wasm.Section>) -> Maybe<&2, W.Wasm.Module>:
  match ok:
    case True{}:
      Extended.decode.module.parts(ss)
    case False{}:
      None{}

def Extended.decode.module.sections(m: Maybe<&2, List<&2, W.Wasm.Section>>) -> Maybe<&2, W.Wasm.Module>:
  match m:
    case None{}:
      None{}
    case Some{+ss}:
      Extended.decode.module.if(W.Wasm.sections.is_ordered(ss, 0), ss)

def Extended.decode.module.header(m: Maybe<&2, W.Wasm.Decoded<List<&2, Word(8n)>>>) -> Maybe<&2, W.Wasm.Module>:
  match m:
    case None{}:
      None{}
    case Some{W.Wasm.Decoded{h, +rest}}:
      Extended.decode.module.sections(
        W.Wasm.decode.sections.if(Sd.Name.is_eq(h, W.Wasm.header()), rest))

def Extended.decode.module(bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Module>:
  Extended.decode.module.header(W.Wasm.decode.take(8n, bs))

# Validation. No partial wide value crosses a typed boundary. A branch
# can discard extra operands, including wide values, below its arguments.
type Sort is Data:
  Sort.i32{}
  Sort.i64{}
  Sort.v128{}

def Sort.same(a: Sort, b: Sort) -> Bool:
  match a b:
    case Sort.i32{} Sort.i32{}: True{}
    case Sort.i64{} Sort.i64{}: True{}
    case Sort.v128{} Sort.v128{}: True{}
    case _ _: False{}

def Extended.expect(want: List<&2, Sort>, stack: List<&2, Sort>) -> Bool:
  match want stack:
    case Nil{} _: True{}
    case Con{x, xs} Con{y, ys}: Sort.same(x, y) && Extended.expect(xs, ys)
    case _ _: False{}

def Extended.change.if(
  ok: Bool, push: List<&2, Sort>, st: List<&2, Sort>, more: List<&2, Sort> -> Bool
) -> Bool:
  match ok:
    case False{}: False{}
    case True{}: more(List.append(&2, Sort, push, st))

def Extended.change(
  ok: Bool, +pop: List<&2, Sort>, push: List<&2, Sort>, +st: List<&2, Sort>, more: List<&2, Sort> -> Bool
) -> Bool:
  match ok:
    case False{}: False{}
    case True{}:
      Extended.change.if(Extended.expect(pop, st), push,
        List.drop(&2, Sort, st, List.length(&2, Sort, pop)), more)

# A malformed tag in a hand-built module cannot force a huge unary conversion.
def Extended.tag(+x: U32) -> Nat:
  U32.to_nat(Bool.pick(U32, U32.is_le(x, 23), x, 24))

def Extended.valid.wide(
  tag: Nat, imm: List<&2, W.Wasm.Instr>, mem: Bool, st: List<&2, Sort>, more: List<&2, Sort> -> Bool
) -> Bool:
  match tag imm:
    case 0n Con{W.Wasm.Instr.const{_}, Con{W.Wasm.Instr.const{_}, Nil{}}}: Extended.change(True{}, [], [Sort.i64{}], st, more)
    case 1n Con{W.Wasm.Instr.const{_}, Con{W.Wasm.Instr.const{_}, Con{W.Wasm.Instr.const{_}, Con{W.Wasm.Instr.const{_}, Nil{}}}}}: Extended.change(True{}, [], [Sort.v128{}], st, more)
    case 2n Con{W.Wasm.Instr.const{_}, Nil{}}: Extended.change(mem, [Sort.i32{}], [Sort.i64{}], st, more)
    case 3n Con{W.Wasm.Instr.const{_}, Nil{}}: Extended.change(mem, [Sort.i64{}, Sort.i32{}], [], st, more)
    case 4n Con{W.Wasm.Instr.const{_}, Nil{}}: Extended.change(mem, [Sort.i32{}], [Sort.v128{}], st, more)
    case 5n Con{W.Wasm.Instr.const{_}, Nil{}}: Extended.change(mem, [Sort.v128{}, Sort.i32{}], [], st, more)
    case 6n Nil{}: Extended.change(True{}, [Sort.i64{}], [Sort.i32{}], st, more)
    case 7n Nil{}: Extended.change(True{}, [Sort.i32{}], [Sort.i64{}], st, more)
    case 8n Nil{}: Extended.change(True{}, [Sort.i64{}], [Sort.i32{}], st, more)
    case 9n Nil{}: Extended.change(True{}, [Sort.i64{}, Sort.i64{}], [Sort.i32{}], st, more)
    case 10n Nil{}: Extended.change(True{}, [Sort.i64{}, Sort.i64{}], [Sort.i32{}], st, more)
    case 11n Nil{}: Extended.change(True{}, [Sort.i64{}, Sort.i64{}], [Sort.i64{}], st, more)
    case 12n Nil{}: Extended.change(True{}, [Sort.i64{}, Sort.i64{}], [Sort.i64{}], st, more)
    case 13n Nil{}: Extended.change(True{}, [Sort.i64{}, Sort.i64{}], [Sort.i64{}], st, more)
    case 14n Nil{}: Extended.change(True{}, [Sort.i64{}, Sort.i64{}], [Sort.i64{}], st, more)
    case 15n Nil{}: Extended.change(True{}, [Sort.i64{}, Sort.i64{}], [Sort.i64{}], st, more)
    case 16n Nil{}: Extended.change(True{}, [Sort.i64{}, Sort.i64{}], [Sort.i64{}], st, more)
    case 17n Nil{}: Extended.change(True{}, [Sort.i64{}, Sort.i64{}], [Sort.i64{}], st, more)
    case 18n Nil{}: Extended.change(True{}, [Sort.v128{}, Sort.v128{}], [Sort.v128{}], st, more)
    case 19n Nil{}: Extended.change(True{}, [Sort.v128{}, Sort.v128{}], [Sort.v128{}], st, more)
    case 20n Nil{}: Extended.change(True{}, [Sort.v128{}, Sort.v128{}], [Sort.v128{}], st, more)
    case 21n Nil{}: Extended.change(True{}, [Sort.i32{}], [Sort.v128{}], st, more)
    case 22n Nil{}: Extended.change(True{}, [Sort.v128{}, Sort.v128{}], [Sort.v128{}], st, more)
    case 23n Nil{}: Extended.change(True{}, [Sort.v128{}], [Sort.i32{}], st, more)
    case _ _: False{}

def Extended.valid.marker(body: List<&2, W.Wasm.Instr>, mem: Bool, st: List<&2, Sort>, more: List<&2, Sort> -> Bool) -> Bool:
  match body:
    case Con{W.Wasm.Instr.const{tag}, imm}: Extended.valid.wide(Extended.tag(tag), imm, mem, st, more)
    case _: False{}

def Extended.ints(n: Nat) -> List<&2, Sort>:
  List.replicate(Sort, n, Sort.i32{})

def Extended.valid.block(
  t: Maybe<&2, W.Wasm.Type>, st: List<&2, Sort>, loop: Bool,
  body: List<&2, Sort> -> Nat -> Nat -> Bool, more: List<&2, Sort> -> Bool
) -> Bool:
  match t:
    case None{}: False{}
    case Some{W.Wasm.Type{+p, +q}}:
      body(Extended.ints(p), Bool.pick(Nat, loop, p, q), q) &&
        Extended.change(True{}, Extended.ints(p), Extended.ints(q), st, more)

def Extended.valid.call(t: Maybe<&2, W.Wasm.Type>, st: List<&2, Sort>, more: List<&2, Sort> -> Bool) -> Bool:
  match t:
    case None{}: False{}
    case Some{W.Wasm.Type{p, q}}: Extended.change(True{}, Extended.ints(p), Extended.ints(q), st, more)

def Extended.valid.branch(n: Maybe<&2, Nat>, st: List<&2, Sort>, table: List<&2, U32>, labels: List<&2, Nat>) -> Bool:
  match n:
    case None{}: False{}
    case Some{+k}: Extended.expect(Extended.ints(k), st) && W.Wasm.valid.labels_eq(table, labels, k)

def Extended.valid.choose(ok: Bool, a: Unit -> Bool, b: Unit -> Bool) -> Bool:
  match ok:
    case True{}: a(Unit{})
    case False{}: b(Unit{})

def Extended.valid.go(
  xs: List<&2, W.Wasm.Instr>, +st: List<&2, Sort>, +labels: List<&2, Nat>, +q: Nat, +locals: U32,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +mem: Bool
) -> Bool:
  match xs:
    case Nil{}: Nat.is_eq(List.length(&2, Sort, st), q) && Extended.expect(Extended.ints(q), st)
    case Con{x, +rest}:
      match x:
        case W.Wasm.Instr.const{_}:
          Extended.change(True{}, [], [Sort.i32{}], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.local_get{i}:
          Extended.change(U32.is_lt(i, locals), [], [Sort.i32{}], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.local_set{i}:
          Extended.change(U32.is_lt(i, locals), [Sort.i32{}], [], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.local_tee{i}:
          Extended.change(U32.is_lt(i, locals), [Sort.i32{}], [Sort.i32{}], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.op{_}:
          Extended.change(True{}, [Sort.i32{}, Sort.i32{}], [Sort.i32{}], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.eqz{}:
          Extended.change(True{}, [Sort.i32{}], [Sort.i32{}], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.load{_}:
          Extended.change(mem, [Sort.i32{}], [Sort.i32{}], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.load8_u{_}:
          Extended.change(mem, [Sort.i32{}], [Sort.i32{}], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.store{_}:
          Extended.change(mem, [Sort.i32{}, Sort.i32{}], [], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.store8{_}:
          Extended.change(mem, [Sort.i32{}, Sort.i32{}], [], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.memory_size{}:
          Extended.change(mem, [], [Sort.i32{}], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.memory_grow{}:
          Extended.change(mem, [Sort.i32{}], [Sort.i32{}], st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.block{+bt, +body}:
          Extended.valid.choose(Extended.index(bt), u => Extended.valid.marker(body, mem, st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem)),
            u => Extended.valid.block(W.Wasm.blocktype(ts, bt), st, False{},
              p => a => b => Extended.valid.go(body, p, a <> labels, b, locals, ts, fs, mem), ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem)))
        case W.Wasm.Instr.loop{bt, body}:
          Extended.valid.block(W.Wasm.blocktype(ts, bt), st, True{},
            p => a => b => Extended.valid.go(body, p, a <> labels, b, locals, ts, fs, mem), ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.br{l}:
          List.is_empty(&2, W.Wasm.Instr, rest) && Extended.valid.branch(W.Wasm.valid.label(labels, l), st, [], labels)
        case W.Wasm.Instr.br_if{l}:
          Extended.change(True{}, [Sort.i32{}], [], st, +s =>
            Extended.valid.branch(W.Wasm.valid.label(labels, l), s, [], labels) &&
            Extended.valid.go(rest, s, labels, q, locals, ts, fs, mem))
        case W.Wasm.Instr.br_table{ls, d}:
          List.is_empty(&2, W.Wasm.Instr, rest) && Extended.change(True{}, [Sort.i32{}], [], st, s =>
            Extended.valid.branch(W.Wasm.valid.label(labels, d), s, ls, labels))
        case W.Wasm.Instr.call{x}:
          Extended.valid.call(W.Wasm.func.type(ts, fs, x), st, ys => Extended.valid.go(rest, ys, labels, q, locals, ts, fs, mem))

def Extended.valid.func.of(t: Maybe<&2, W.Wasm.Type>, n: Nat, body: List<&2, W.Wasm.Instr>, +types: List<&2, W.Wasm.Type>,
  +funcs: List<&2, W.Wasm.Func>, +mem: Bool
) -> Bool:
  match t:
    case None{}:
      False{}
    case Some{W.Wasm.Type{p, +q}}:
      Extended.valid.go(body, [], [q], q, U32.from_nat(Nat.add(p, n)), types, funcs, mem)

def Extended.valid.func(+types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>, +mem: Bool, f: W.Wasm.Func) -> Bool:
  match f:
    case W.Wasm.Func{x, n, body}:
      Extended.valid.func.of(W.Wasm.type.at(types, x), n, body, types, funcs, mem)

def Extended.valid.funcs(+types: List<&2, W.Wasm.Type>, +all_fs: List<&2, W.Wasm.Func>, +mem: Bool, fs: List<&2, W.Wasm.Func>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Extended.valid.func(types, all_fs, mem, f) && Extended.valid.funcs(types, all_fs, mem, rest)

def Extended.valid.module(m: W.Wasm.Module) -> Bool:
  match m:
    case W.Wasm.Module{ts, +fs, +memory, es, seg}:
      +mem = Maybe.is_some(&2, W.Wasm.Limits, memory)
      W.Wasm.valid.memory(memory) && Extended.valid.funcs(ts, fs, mem, fs) &&
        W.Wasm.valid.exports(es, U32.from_nat(List.length(&2, W.Wasm.Func, fs)), mem) && W.Wasm.valid.data(seg, mem)

def Extended.instantiate.decoded(m: Maybe<&2, W.Wasm.Module>, +lim: U32, gs: List<&2, Bool>) -> W.Wasm.Made:
  match m:
    case None{}:
      W.Wasm.Made.unsupported{}
    case Some{+module}:
      W.Wasm.instantiate.valid(Extended.valid.module(module), module, lim, gs)

def Extended.instantiate(w: List<&2, Word(8n)>, m: U32, gs: List<&2, Bool>) -> W.Wasm.Made:
  Extended.instantiate.decoded(Extended.decode.module(w), m, gs)

# Execution. Each stack entry has its full width or validation fails.
# The memory operation checks the whole range before touching any byte.
def Extended.read.one(
  r: W.Wasm.Peek<U32>, more: U32 -> W.Wasm.Bytes -> W.Wasm.Step
) -> W.Wasm.Step:
  match r:
    case W.Wasm.Peek{x, m}: more(x, m)

def Extended.read(
  n: Nat, +a: U32, m: W.Wasm.Bytes, st: List<&2, U32>,
  more: List<&2, U32> -> W.Wasm.Bytes -> W.Wasm.Step
) -> W.Wasm.Step:
  match n:
    case 0n: more(st, m)
    case 1n+k:
      Extended.read.one(W.Wasm.read32(m, a), x => b =>
        Extended.read(k, U32.add(a, 4), b, st, s => b2 => more(x <> s, b2)))

def Extended.write(xs: List<&2, U32>, +a: U32, m: W.Wasm.Bytes) -> W.Wasm.Bytes:
  match xs:
    case Nil{}: m
    case Con{x, rest}: Extended.write(rest, U32.add(a, 4), W.Wasm.write32(m, a, x))

def Extended.access.if(
  ok: Bool, store: Bool, n: Nat, a: U32, xs: List<&2, U32>, st: List<&2, U32>,
  mem: W.Wasm.Memory, more: List<&2, U32> -> W.Wasm.Memory -> W.Wasm.Step
) -> W.Wasm.Step:
  match ok store mem:
    case False{} _ m: W.Wasm.Step.trap{m}
    case True{} True{} W.Wasm.Memory{p, lim, gs, m}:
      more(st, W.Wasm.Memory{p, lim, gs, Extended.write(xs, a, m)})
    case True{} False{} W.Wasm.Memory{p, lim, gs, m}:
      Extended.read(n, a, m, st, s => m2 => more(s, W.Wasm.Memory{p, lim, gs, m2}))

def Extended.access(
  store: Bool, +n: Nat, +o: U32, xs: List<&2, U32>, st: List<&2, U32>,
  mem: W.Wasm.Memory, more: List<&2, U32> -> W.Wasm.Memory -> W.Wasm.Step
) -> W.Wasm.Step:
  match st:
    case Nil{}: W.Wasm.Step.trap{mem}
    case Con{+a, s}:
      match mem:
        case W.Wasm.Memory{+p, lim, gs, m}:
          Extended.access.if(W.Wasm.inside(p, a, o, U32.shln(U32.from_nat(n), 2n)), store, n,
            U32.add(a, o), xs, s, W.Wasm.Memory{p, lim, gs, m}, more)

def Extended.push64(x: X.I64, st: List<&2, U32>) -> List<&2, U32>:
  match x:
    case X.I64{a, b}: a <> b <> st

def Extended.push128(x: X.V128, st: List<&2, U32>) -> List<&2, U32>:
  match x:
    case X.V128{a, b, c, d}: a <> b <> c <> d <> st

def Extended.wide(
  tag: Nat, imm: List<&2, W.Wasm.Instr>, st: List<&2, U32>, mem: W.Wasm.Memory,
  more: List<&2, U32> -> W.Wasm.Memory -> W.Wasm.Step
) -> W.Wasm.Step:
  match tag imm st:
    case 0n Con{W.Wasm.Instr.const{a}, Con{W.Wasm.Instr.const{b}, Nil{}}} s:
      more(a <> b <> s, mem)
    case 1n Con{W.Wasm.Instr.const{a}, Con{W.Wasm.Instr.const{b}, Con{W.Wasm.Instr.const{c}, Con{W.Wasm.Instr.const{d}, Nil{}}}}} s:
      more(a <> b <> c <> d <> s, mem)
    case 2n Con{W.Wasm.Instr.const{o}, Nil{}} s: Extended.access(False{}, 2n, o, [], s, mem, more)
    case 3n Con{W.Wasm.Instr.const{o}, Nil{}} Con{a, Con{b, s}}: Extended.access(True{}, 2n, o, [a,b], s, mem, more)
    case 4n Con{W.Wasm.Instr.const{o}, Nil{}} s: Extended.access(False{}, 4n, o, [], s, mem, more)
    case 5n Con{W.Wasm.Instr.const{o}, Nil{}} Con{a, Con{b, Con{c, Con{d, s}}}}:
      Extended.access(True{}, 4n, o, [a,b,c,d], s, mem, more)
    case 6n Nil{} Con{a, Con{b, s}}:
      more(X.I64.wrap(X.I64{a, b}) <> s, mem)
    case 7n Nil{} Con{a, s}:
      more(Extended.push64(X.I64.extend(a), s), mem)
    case 8n Nil{} Con{a, Con{b, s}}:
      more(X.I64.eqz(X.I64{a, b}) <> s, mem)
    case 9n Nil{} Con{c, Con{d, Con{a, Con{b, s}}}}:
      more(X.I64.eq(X.I64{a, b}, X.I64{c, d}) <> s, mem)
    case 10n Nil{} Con{c, Con{d, Con{a, Con{b, s}}}}:
      more(X.I64.ne(X.I64{a, b}, X.I64{c, d}) <> s, mem)
    case 11n Nil{} Con{c, Con{d, Con{a, Con{b, s}}}}:
      more(Extended.push64(X.I64.add(X.I64{a, b}, X.I64{c, d}), s), mem)
    case 12n Nil{} Con{c, Con{d, Con{a, Con{b, s}}}}:
      more(Extended.push64(X.I64.sub(X.I64{a, b}, X.I64{c, d}), s), mem)
    case 13n Nil{} Con{c, Con{d, Con{a, Con{b, s}}}}:
      more(Extended.push64(X.I64.and(X.I64{a, b}, X.I64{c, d}), s), mem)
    case 14n Nil{} Con{c, Con{d, Con{a, Con{b, s}}}}:
      more(Extended.push64(X.I64.or(X.I64{a, b}, X.I64{c, d}), s), mem)
    case 15n Nil{} Con{c, Con{d, Con{a, Con{b, s}}}}:
      more(Extended.push64(X.I64.xor(X.I64{a, b}, X.I64{c, d}), s), mem)
    case 16n Nil{} Con{c, Con{d, Con{a, Con{b, s}}}}:
      more(Extended.push64(X.I64.shl(X.I64{a, b}, X.I64{c, d}), s), mem)
    case 17n Nil{} Con{c, Con{d, Con{a, Con{b, s}}}}:
      more(Extended.push64(X.I64.shr_u(X.I64{a, b}, X.I64{c, d}), s), mem)
    case 18n Nil{} Con{e, Con{f, Con{g, Con{h, Con{a, Con{b, Con{c, Con{d, s}}}}}}}}:
      more(Extended.push128(X.V128.and(X.V128{a, b, c, d}, X.V128{e, f, g, h}), s), mem)
    case 19n Nil{} Con{e, Con{f, Con{g, Con{h, Con{a, Con{b, Con{c, Con{d, s}}}}}}}}:
      more(Extended.push128(X.V128.or(X.V128{a, b, c, d}, X.V128{e, f, g, h}), s), mem)
    case 20n Nil{} Con{e, Con{f, Con{g, Con{h, Con{a, Con{b, Con{c, Con{d, s}}}}}}}}:
      more(Extended.push128(X.V128.xor(X.V128{a, b, c, d}, X.V128{e, f, g, h}), s), mem)
    case 21n Nil{} Con{a, s}:
      more(Extended.push128(X.V128.splat(a), s), mem)
    case 22n Nil{} Con{e, Con{f, Con{g, Con{h, Con{a, Con{b, Con{c, Con{d, s}}}}}}}}:
      more(Extended.push128(X.V128.eq(X.V128{a, b, c, d}, X.V128{e, f, g, h}), s), mem)
    case 23n Nil{} Con{a, Con{b, Con{c, Con{d, s}}}}:
      more(X.V128.bitmask(X.V128{a, b, c, d}) <> s, mem)
    case _ _ _: W.Wasm.Step.trap{mem}

def Extended.marker(
  body: List<&2, W.Wasm.Instr>, st: List<&2, U32>, mem: W.Wasm.Memory,
  more: List<&2, U32> -> W.Wasm.Memory -> W.Wasm.Step
) -> W.Wasm.Step:
  match body:
    case Con{W.Wasm.Instr.const{tag}, imm}: Extended.wide(Extended.tag(tag), imm, st, mem, more)
    case _: W.Wasm.Step.trap{mem}

def Extended.block(
  wide: Bool, ts: List<&2, W.Wasm.Type>, bt: W.Wasm.Blocktype, body: List<&2, W.Wasm.Instr>,
  rest: List<&2, W.Wasm.Instr>, labels: List<&2, W.Wasm.Label>, q: Nat, st: List<&2, U32>,
  locals: List<&2, U32>, mem: W.Wasm.Memory
) -> W.Wasm.Step:
  match wide:
    case True{}:
      Extended.marker(body, st, mem, s => m => W.Wasm.Step.next{W.Wasm.Frame{rest, labels, q, s, locals}, m})
    case False{}:
      W.Wasm.step.block(W.Wasm.blocktype(ts, bt), None{}, body, rest, labels, q, st, locals, mem)

def Extended.step(
  ts: List<&2, W.Wasm.Type>, fs: List<&2, W.Wasm.Func>, f: W.Wasm.Frame, mem: W.Wasm.Memory
) -> W.Wasm.Step:
  match f:
    case W.Wasm.Frame{code, labels, q, st, locals}:
      match code:
        case Nil{}: W.Wasm.step.end(labels, q, st, locals, mem)
        case Con{W.Wasm.Instr.block{+bt, body}, rest}:
          Extended.block(Extended.index(bt), ts, bt, body, rest, labels, q, st, locals, mem)
        case Con{x, rest}: W.Wasm.step.instr(ts, fs, x, rest, labels, q, st, locals, mem)

# Delegate control flow, caller frames, memory growth, exports and host
# status handling to the i32 model. Only the step function changes.
def Extended.call.go(fuel: Nat, +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>, frames: List<&2, W.Wasm.Frame>, mem: W.Wasm.Memory) -> W.Wasm.Call:
  match fuel frames:
    case 0n _:
      W.Wasm.Call.not_done{}
    case 1n+k Nil{}:
      W.Wasm.Call.trap{mem}
    case 1n+k Con{f, callers}:
      W.Wasm.call.stepped(Extended.step(types, funcs, f, mem), callers, fs => m => Extended.call.go(k, types, funcs, fs, m))

def Extended.call(fuel: Nat, types: List<&2, W.Wasm.Type>, funcs: List<&2, W.Wasm.Func>, q: Nat, func: W.Wasm.Func, args: List<&2, U32>, mem: W.Wasm.Memory
) -> W.Wasm.Call:
  match func:
    case W.Wasm.Func{_, n, body}:
      Extended.call.go(fuel, types, funcs, [W.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, U32, args, List.replicate(U32, n, 0))}], mem)

def Extended.invoke.arity(ok: Bool, types: List<&2, W.Wasm.Type>, funcs: List<&2, W.Wasm.Func>, q: Nat, f: W.Wasm.Func, fuel: Nat, args: List<&2, U32>, mem: W.Wasm.Memory,
  module: W.Wasm.Module
) -> W.Wasm.Invoked:
  match ok:
    case True{}:
      W.Wasm.invoked(Extended.call(fuel, types, funcs, q, f, args, mem), module)
    case False{}:
      W.Wasm.Invoked.unsupported{}

def Extended.invoke.typed(t: Maybe<&2, W.Wasm.Type>, types: List<&2, W.Wasm.Type>, funcs: List<&2, W.Wasm.Func>, f: W.Wasm.Func, fuel: Nat, +args: List<&2, U32>,
  mem: W.Wasm.Memory, module: W.Wasm.Module
) -> W.Wasm.Invoked:
  match t:
    case None{}:
      W.Wasm.Invoked.unsupported{}
    case Some{W.Wasm.Type{p, q}}:
      Extended.invoke.arity(Nat.is_eq(p, List.length(&2, U32, args)), types, funcs, q, f, fuel, args, mem, module)

def Extended.invoke.found(f: Maybe<&2, W.Wasm.Func>, +types: List<&2, W.Wasm.Type>, funcs: List<&2, W.Wasm.Func>, fuel: Nat, args: List<&2, U32>, mem: W.Wasm.Memory,
  module: W.Wasm.Module
) -> W.Wasm.Invoked:
  match f:
    case None{}:
      W.Wasm.Invoked.unsupported{}
    case Some{W.Wasm.Func{+x, n, body}}:
      Extended.invoke.typed(W.Wasm.type.at(types, x), types, funcs, W.Wasm.Func{x, n, body}, fuel, args, mem, module)

def Extended.invoke(fuel: Nat, inst: W.Wasm.Instance, name: List<&2, Word(8n)>, args: List<&2, U32>) -> W.Wasm.Invoked:
  match inst:
    case W.Wasm.Instance{module, mem}:
      match module:
        case W.Wasm.Module{+ts, +fs, memory, +es, seg}:
          Extended.invoke.found(W.Wasm.export.func(fs, es, name), ts, fs, fuel, args, mem, W.Wasm.Module{ts, fs, memory, es, seg})

def Extended.run.written(ok: Bool, f: Nat, inst: W.Wasm.Instance, a: U32, n: U32) -> W.Wasm.Outcome:
  match ok:
    case True{}:
      W.Wasm.run.ran(Extended.invoke(f, inst, W.Wasm.name.run(), [a, n]))
    case False{}:
      W.Wasm.Outcome.trap{}

def Extended.run.input(f: Nat, inst: W.Wasm.Instance, +a: U32, +n: U32, i: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  match inst:
    case W.Wasm.Instance{module, mem}:
      match mem:
        case W.Wasm.Memory{+p, lim, gs, bytes}:
          Extended.run.written(W.Wasm.fits(p, a, n), f,
            W.Wasm.Instance{module, W.Wasm.Memory{p, lim, gs, W.Wasm.write.bytes(i, a, bytes)}}, a, n)

def Extended.run.alloced.if(full: Bool, f: Nat, inst: W.Wasm.Instance, a: U32, n: U32, i: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  match full:
    case True{}:
      W.Wasm.Outcome.out_of_memory{}
    case False{}:
      Extended.run.input(f, inst, a, n, i)

def Extended.run.alloced(r: W.Wasm.Invoked, f: Nat, n: U32, i: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  match r:
    case W.Wasm.Invoked.values{Con{+a, _}, inst, used}:
      Extended.run.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f, used), inst, a, n, i)
    case W.Wasm.Invoked.trap{_}:
      W.Wasm.Outcome.trap{}
    case W.Wasm.Invoked.not_done{}:
      W.Wasm.Outcome.not_done{}
    case W.Wasm.Invoked.unsupported{}:
      W.Wasm.Outcome.unsupported{}
    case _:
      W.Wasm.Outcome.trap{}

def Extended.run.sized(n: Maybe<&2, U32>, +f: Nat, inst: W.Wasm.Instance, i: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  match n:
    case None{}:
      W.Wasm.Outcome.out_of_memory{}
    case Some{+k}:
      Extended.run.alloced(Extended.invoke(f, inst, W.Wasm.name.alloc(), [k]), f, k, i)

def Extended.run.instance(ok: Bool, f: Nat, inst: W.Wasm.Instance, +i: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  match ok:
    case True{}:
      Extended.run.sized(W.Wasm.length32(i), f, inst, i)
    case False{}:
      W.Wasm.Outcome.unsupported{}

def Extended.run.made(f: Nat, made: W.Wasm.Made, i: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  match made:
    case W.Wasm.Made.instance{+inst}:
      Extended.run.instance(W.Wasm.run.is_host(inst), f, inst, i)
    case W.Wasm.Made.unsupported{}:
      W.Wasm.Outcome.unsupported{}
    case W.Wasm.Made.out_of_memory{}:
      W.Wasm.Outcome.out_of_memory{}
    case W.Wasm.Made.trap{}:
      W.Wasm.Outcome.trap{}

def Extended.run(f: Nat, w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, e: W.Wasm.Engine) -> W.Wasm.Outcome:
  match e:
    case W.Wasm.Engine{m, gs}:
      Extended.run.made(f, Extended.instantiate(w, m, gs), i)

