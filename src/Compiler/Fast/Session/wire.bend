import Base
import ../../../Book/impl.bend as B
import ../../../Shared/shared.bend as D
import ../../Cir/impl.bend as C
import ../State/impl.bend as S

type Batch is Data:
  Batch{fuel: Nat, edits: List<&2, S.Edit>}

type Trace is Data:
  Trace{ds: List<&2, B.Def>, batches: List<&2, Batch>}

type Context is Data:
  Context{batches: List<&2, Batch>, fuel: Nat, edits: List<&2, S.Edit>}

type Phase is Data:
  Phase.tag{ctx: Context, op: Nat, st: List<&2, B.Item>}
  Phase.fuel{batches: List<&2, Batch>}
  Phase.op{ctx: Context}
  Phase.bad{}

def edit(op: Nat, d: B.Def) -> S.Edit:
  match op:
    case 0n: S.Edit.insert{d}
    case 1n: S.Edit.replace{d}
    case _:
      match d:
        case B.Def{key, _, _, _}: S.Edit.delete{key}

def finish(ctx: Context, op: Nat, st: List<&2, B.Item>, ok: Bool) -> Phase:
  match ctx st ok:
    case Context{batches, fuel, edits} Con{B.Item.defs{Con{d, Nil{}}}, Nil{}} True{}:
      Phase.op{Context{batches, fuel, edit(op, d) <> edits}}
    case _ _ _: Phase.bad{}

# A payload byte of 255 is legal. Only inspect the separator after
# the grammar has rejected the tag at a token boundary.
def step(next: Maybe<List<&2, B.Item>>, ctx: Context, op: Nat, st: List<&2, B.Item>, tag: Word(8n), b: Word(8n)) -> Phase:
  match next:
    case Some{s}: Phase.tag{ctx, op, s}
    case None{}: finish(ctx, op, st, D.Byte.is_eq(tag, D.Byte.from_u32(255)) && D.Byte.is_eq(b, D.Byte.from_u32(0)))

def close(ctx: Context) -> List<&2, Batch>:
  match ctx:
    case Context{batches, fuel, edits}: Batch{fuel, List.reverse(&2, S.Edit, edits)} <> batches

def command(op: Nat, ctx: Context) -> Phase:
  match op:
    case 0n: Phase.fuel{close(ctx)}
    case 1n: Phase.tag{ctx, 0n, []}
    case 2n: Phase.tag{ctx, 1n, []}
    case 3n: Phase.tag{ctx, 2n, []}
    case _: Phase.bad{}

def start(r: Maybe<List<&2, B.Def>>, ctx: Context) -> Maybe<Trace>:
  match r:
    case Some{ds}: Some{Trace{ds, List.reverse(&2, Batch, close(ctx))}}
    case None{}: None{}

# The large, unchanged Book is the suffix. Decode it directly with
# Book.read instead of allocating a protocol state for every token.
def choose(last: Bool, a: Unit -> Maybe<Trace>, b: Unit -> Maybe<Trace>) -> Maybe<Trace>:
  match last:
    case True{}: a(Unit{})
    case False{}: b(Unit{})

def scan(xs: List<&2, Word(8n)>, phase: Phase) -> Maybe<Trace>:
  match xs phase:
    case Con{+b, Con{+v, tail}} Phase.tag{ctx, +op, +st}:
      scan(tail, step(B.Book.read.step(Some{st}, b, v), ctx, op, st, b, v))
    case Con{b, rest} Phase.fuel{batches}:
      scan(rest, Phase.op{Context{batches, Word.to_nat(8n, b), []}})
    case Con{+b, +rest} Phase.op{+ctx}:
      choose(D.Byte.is_eq(b, D.Byte.from_u32(4)), u => start(B.Book.read(rest), ctx), u => scan(rest, command(Word.to_nat(8n, b), ctx)))
    case _ _: None{}

def read(xs: List<&2, Word(8n)>) -> Maybe<Trace>:
  scan(xs, Phase.fuel{[]})

def frame(+bytes: List<&2, Word(8n)>, tail: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  C.Cir.word.bytes(C.Wasm.encode.len(Word(8n), bytes), List.append(&2, Word(8n), bytes, tail))
