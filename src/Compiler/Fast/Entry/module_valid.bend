import Base
import ../../../Wasm/impl.bend as W
import ./valid.bend as V
import ./install.bend as L
import ./host.bend as H
import ./isolated.bend as F
import ./schema.bend as ABI

# Validation of calls depends only on the target type. A replacement
# body does not change any signature, including the signature of run.
type Swap is Data:
  Swap{alloc: W.Wasm.Func, count: Nat, new: List<&2, W.Wasm.Instr>,
    old: List<&2, W.Wasm.Instr>, fs: List<&2, W.Wasm.Func>}

def left(s: Swap) -> List<&2, W.Wasm.Func>:
  match s:
    case Swap{a, n, x, _, fs}: H.table(a, n, x, fs)

def right(s: Swap) -> List<&2, W.Wasm.Func>:
  match s:
    case Swap{a, n, _, y, fs}: H.table(a, n, y, fs)

def target(z: Bool, r: Bool, a: W.Wasm.Func, n: Nat, x: List<&2, W.Wasm.Instr>,
  fs: List<&2, W.Wasm.Func>, i: U32) -> Maybe<&2, W.Wasm.Func>:
  W.Wasm.func.at.if(z, a, u => W.Wasm.func.at.if(r, W.Wasm.Func{1, n, x},
    v => W.Wasm.func.at(fs, i)))

def signature(+ts: List<&2, W.Wasm.Type>, f: Maybe<&2, W.Wasm.Func>) -> Maybe<&2, W.Wasm.Type>:
  Maybe.bind(&2, W.Wasm.Func, W.Wasm.Type, f, g => W.Wasm.func.type.of(ts, g))

def at(z: Bool, r: Bool, +ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +n: Nat,
  +x: List<&2, W.Wasm.Instr>, +y: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>, +i: U32) ->
  {signature(ts, target(z, r, a, n, x, fs, i)) == signature(ts, target(z, r, a, n, y, fs, i)) : Maybe<&2, W.Wasm.Type>}:
  match z r:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def lookup(s: Swap, +ts: List<&2, W.Wasm.Type>, +i: U32) ->
  {W.Wasm.func.type(ts, left(s), i) == W.Wasm.func.type(ts, right(s), i) : Maybe<&2, W.Wasm.Type>}:
  match s:
    case Swap{+a, +n, +x, +y, +fs}:
      at(U32.is_zero(i), U32.is_zero(U32.sub(i, 1)), ts, a, n, x, y, fs, U32.sub(U32.sub(i, 1), 1))

def test(-ok: Bool, -x: Maybe<&2, W.Wasm.Height>, -y: Maybe<&2, W.Wasm.Height>,
  eq: {x == y : Maybe<&2, W.Wasm.Height>}) ->
  {W.Wasm.valid.if(ok, u => x) == W.Wasm.valid.if(ok, u => y) : Maybe<&2, W.Wasm.Height>}:
  %eq : {W.Wasm.valid.if(ok, u => x) == W.Wasm.valid.if(ok, u => _) : Maybe<&2, W.Wasm.Height>}
  {==}

def call(t: Maybe<&2, W.Wasm.Type>, +h: Nat,
  -x: Nat -> Maybe<&2, W.Wasm.Height>, -y: Nat -> Maybe<&2, W.Wasm.Height>,
  eq: @g:Nat -> {x(g) == y(g) : Maybe<&2, W.Wasm.Height>}) ->
  {W.Wasm.valid.call(t, h, x) == W.Wasm.valid.call(t, h, y) : Maybe<&2, W.Wasm.Height>}:
  match t:
    case None{}: {==}
    case Some{W.Wasm.Type{+p, +q}}:
      +g = Nat.add(Nat.sub(h, p), q)
      test(Nat.is_ge(h, p), x(g), y(g), eq(g))

def block(t: Maybe<&2, W.Wasm.Type>, +h: Nat, +loop: Bool,
  -b1: Nat -> Nat -> Maybe<&2, W.Wasm.Height>, -b2: Nat -> Nat -> Maybe<&2, W.Wasm.Height>,
  -x: Nat -> Maybe<&2, W.Wasm.Height>, -y: Nat -> Maybe<&2, W.Wasm.Height>,
  eb: @p:Nat -> @a:Nat -> {b1(p, a) == b2(p, a) : Maybe<&2, W.Wasm.Height>},
  eq: @g:Nat -> {x(g) == y(g) : Maybe<&2, W.Wasm.Height>}) ->
  {W.Wasm.valid.block(t, h, loop, b1, x) == W.Wasm.valid.block(t, h, loop, b2, y) : Maybe<&2, W.Wasm.Height>}:
  match t:
    case None{}: {==}
    case Some{W.Wasm.Type{+p, +q}}:
      +a = Bool.pick(Nat, loop, p, q)
      +g = Nat.add(Nat.sub(h, p), q)
      %eb(p, a) :
        {W.Wasm.valid.if(Bool.and(Nat.is_ge(h, p), W.Wasm.valid.is_results(b1(p, a), q)), u => x(g)) ==
         W.Wasm.valid.if(Bool.and(Nat.is_ge(h, p), W.Wasm.valid.is_results(_, q)), u => y(g)) : Maybe<&2, W.Wasm.Height>}
      test(Bool.and(Nat.is_ge(h, p), W.Wasm.valid.is_results(b1(p, a), q)), x(g), y(g), eq(g))

def go(xs: List<&2, W.Wasm.Instr>, +h: Nat, +ls: List<&2, Nat>, +loc: U32,
  +ts: List<&2, W.Wasm.Type>, +s: Swap) ->
  {W.Wasm.valid.go(xs, h, ls, loc, ts, left(s), True{}) ==
    W.Wasm.valid.go(xs, h, ls, loc, ts, right(s), True{}) : Maybe<&2, W.Wasm.Height>}:
  match xs:
    case Nil{}: {==}
    case Con{x, +r}:
      match x:
        case W.Wasm.Instr.const{_}: go(r, 1n+h, ls, loc, ts, s)
        case W.Wasm.Instr.local_get{+i}:
          test(U32.is_lt(i, loc), W.Wasm.valid.go(r, 1n+h, ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, 1n+h, ls, loc, ts, right(s), True{}), go(r, 1n+h, ls, loc, ts, s))
        case W.Wasm.Instr.local_set{+i}:
          test(Bool.and(U32.is_lt(i, loc), Nat.is_ge(h, 1n)), W.Wasm.valid.go(r, Nat.sub(h, 1n), ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, Nat.sub(h, 1n), ls, loc, ts, right(s), True{}), go(r, Nat.sub(h, 1n), ls, loc, ts, s))
        case W.Wasm.Instr.local_tee{+i}:
          test(Bool.and(U32.is_lt(i, loc), Nat.is_ge(h, 1n)), W.Wasm.valid.go(r, h, ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, h, ls, loc, ts, right(s), True{}), go(r, h, ls, loc, ts, s))
        case W.Wasm.Instr.op{_}:
          test(Nat.is_ge(h, 2n), W.Wasm.valid.go(r, Nat.sub(h, 1n), ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, Nat.sub(h, 1n), ls, loc, ts, right(s), True{}), go(r, Nat.sub(h, 1n), ls, loc, ts, s))
        case W.Wasm.Instr.eqz{}:
          test(Nat.is_ge(h, 1n), W.Wasm.valid.go(r, h, ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, h, ls, loc, ts, right(s), True{}), go(r, h, ls, loc, ts, s))
        case W.Wasm.Instr.load{_}:
          test(Nat.is_ge(h, 1n), W.Wasm.valid.go(r, h, ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, h, ls, loc, ts, right(s), True{}), go(r, h, ls, loc, ts, s))
        case W.Wasm.Instr.load8_u{_}:
          test(Nat.is_ge(h, 1n), W.Wasm.valid.go(r, h, ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, h, ls, loc, ts, right(s), True{}), go(r, h, ls, loc, ts, s))
        case W.Wasm.Instr.store{_}:
          test(Nat.is_ge(h, 2n), W.Wasm.valid.go(r, Nat.sub(h, 2n), ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, Nat.sub(h, 2n), ls, loc, ts, right(s), True{}), go(r, Nat.sub(h, 2n), ls, loc, ts, s))
        case W.Wasm.Instr.store8{_}:
          test(Nat.is_ge(h, 2n), W.Wasm.valid.go(r, Nat.sub(h, 2n), ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, Nat.sub(h, 2n), ls, loc, ts, right(s), True{}), go(r, Nat.sub(h, 2n), ls, loc, ts, s))
        case W.Wasm.Instr.memory_size{}:
          test(True{}, W.Wasm.valid.go(r, 1n+h, ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, 1n+h, ls, loc, ts, right(s), True{}), go(r, 1n+h, ls, loc, ts, s))
        case W.Wasm.Instr.memory_grow{}:
          test(Nat.is_ge(h, 1n), W.Wasm.valid.go(r, h, ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, h, ls, loc, ts, right(s), True{}), go(r, h, ls, loc, ts, s))
        case W.Wasm.Instr.br_if{+i}:
          test(W.Wasm.valid.br_if(W.Wasm.valid.label(ls, i), h), W.Wasm.valid.go(r, Nat.sub(h, 1n), ls, loc, ts, left(s), True{}),
            W.Wasm.valid.go(r, Nat.sub(h, 1n), ls, loc, ts, right(s), True{}), go(r, Nat.sub(h, 1n), ls, loc, ts, s))
        case W.Wasm.Instr.block{+bt, +b}:
          block(W.Wasm.blocktype(ts, bt), h, False{},
            p => a => W.Wasm.valid.go(b, p, a <> ls, loc, ts, left(s), True{}),
            p => a => W.Wasm.valid.go(b, p, a <> ls, loc, ts, right(s), True{}),
            g => W.Wasm.valid.go(r, g, ls, loc, ts, left(s), True{}),
            g => W.Wasm.valid.go(r, g, ls, loc, ts, right(s), True{}),
            p => a => go(b, p, a <> ls, loc, ts, s), g => go(r, g, ls, loc, ts, s))
        case W.Wasm.Instr.loop{+bt, +b}:
          block(W.Wasm.blocktype(ts, bt), h, True{},
            p => a => W.Wasm.valid.go(b, p, a <> ls, loc, ts, left(s), True{}),
            p => a => W.Wasm.valid.go(b, p, a <> ls, loc, ts, right(s), True{}),
            g => W.Wasm.valid.go(r, g, ls, loc, ts, left(s), True{}),
            g => W.Wasm.valid.go(r, g, ls, loc, ts, right(s), True{}),
            p => a => go(b, p, a <> ls, loc, ts, s), g => go(r, g, ls, loc, ts, s))
        case W.Wasm.Instr.br{_}: {==}
        case W.Wasm.Instr.br_table{_, _}: {==}
        case W.Wasm.Instr.call{+i}:
          %lookup(s, ts, i) :
            {W.Wasm.valid.call(W.Wasm.func.type(ts, left(s), i), h, g => W.Wasm.valid.go(r, g, ls, loc, ts, left(s), True{})) ==
              W.Wasm.valid.call(_, h, g => W.Wasm.valid.go(r, g, ls, loc, ts, right(s), True{})) : Maybe<&2, W.Wasm.Height>}
          call(W.Wasm.func.type(ts, left(s), i), h,
            g => W.Wasm.valid.go(r, g, ls, loc, ts, left(s), True{}),
            g => W.Wasm.valid.go(r, g, ls, loc, ts, right(s), True{}),
            g => go(r, g, ls, loc, ts, s))

def of_type(t: Maybe<&2, W.Wasm.Type>, +n: Nat, +body: List<&2, W.Wasm.Instr>,
  +ts: List<&2, W.Wasm.Type>, +s: Swap) ->
  {W.Wasm.valid.func.of(t, n, body, ts, left(s), True{}) ==
    W.Wasm.valid.func.of(t, n, body, ts, right(s), True{}) : Bool}:
  match t:
    case None{}: {==}
    case Some{W.Wasm.Type{+p, +q}}:
      +loc = U32.from_nat(Nat.add(p, n))
      Equal.cong(Maybe<&2, W.Wasm.Height>, Bool, v => W.Wasm.valid.is_results(v, q),
        W.Wasm.valid.go(body, 0n, [q], loc, ts, left(s), True{}),
        W.Wasm.valid.go(body, 0n, [q], loc, ts, right(s), True{}), go(body, 0n, [q], loc, ts, s))

def func(f: W.Wasm.Func, +ts: List<&2, W.Wasm.Type>, +s: Swap) ->
  {W.Wasm.valid.func(ts, left(s), True{}, f) == W.Wasm.valid.func(ts, right(s), True{}, f) : Bool}:
  match f:
    case W.Wasm.Func{+i, +n, +b}: of_type(W.Wasm.type.at(ts, i), n, b, ts, s)

def both(-a: Bool, -b: Bool, -c: Bool, -d: Bool, x: {a == b : Bool}, y: {c == d : Bool}) ->
  {Bool.and(a, c) == Bool.and(b, d) : Bool}:
  %x : {Bool.and(a, c) == Bool.and(_, d) : Bool}
  %y : {Bool.and(a, c) == Bool.and(a, _) : Bool}
  {==}

def funcs(fs: List<&2, W.Wasm.Func>, +ts: List<&2, W.Wasm.Type>, +s: Swap) ->
  {W.Wasm.valid.funcs(ts, left(s), True{}, fs) == W.Wasm.valid.funcs(ts, right(s), True{}, fs) : Bool}:
  match fs:
    case Nil{}: {==}
    case Con{+f, +tail}:
      both(W.Wasm.valid.func(ts, left(s), True{}, f), W.Wasm.valid.func(ts, right(s), True{}, f),
        W.Wasm.valid.funcs(ts, left(s), True{}, tail), W.Wasm.valid.funcs(ts, right(s), True{}, tail),
        func(f, ts, s), funcs(tail, ts, s))

def run(+ts: List<&2, W.Wasm.Type>, +s: Swap, +n: Nat, +old: List<&2, W.Wasm.Instr>,
  +template: List<&2, Word(8n)>,
  +zero: {U32.is_lt(0, U32.from_nat(Nat.add(2n, n))) == True{} : Bool},
  one: {U32.is_lt(1, U32.from_nat(Nat.add(2n, n))) == True{} : Bool}) ->
  {W.Wasm.valid.func(H.types(ts), left(s), True{}, W.Wasm.Func{1, n, L.prefix(template, old)}) ==
    W.Wasm.valid.func(H.types(ts), right(s), True{}, W.Wasm.Func{1, n, old}) : Bool}:
  +loc = U32.from_nat(Nat.add(2n, n))
  +types = H.types(ts)
  +b = L.prefix(template, old)
  +x = W.Wasm.valid.go(b, 0n, [1n], loc, types, left(s), True{})
  +y = W.Wasm.valid.go(old, 0n, [1n], loc, types, left(s), True{})
  +z = W.Wasm.valid.go(old, 0n, [1n], loc, types, right(s), True{})
  Equal.cong(Maybe<&2, W.Wasm.Height>, Bool, v => W.Wasm.valid.is_results(v, 1n), x, z,
    Equal.trans(Maybe<&2, W.Wasm.Height>, x, y, z, V.prefix(template, old, loc, types, left(s), zero, one),
      go(old, 0n, [1n], loc, types, s)))

def table(+ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +n: Nat, +body: List<&2, W.Wasm.Instr>,
  +fs: List<&2, W.Wasm.Func>, +template: List<&2, Word(8n)>,
  +zero: {U32.is_lt(0, U32.from_nat(Nat.add(2n, n))) == True{} : Bool},
  one: {U32.is_lt(1, U32.from_nat(Nat.add(2n, n))) == True{} : Bool}) ->
  {W.Wasm.valid.funcs(H.types(ts), H.table(a, n, L.prefix(template, body), fs), True{}, H.table(a, n, L.prefix(template, body), fs)) ==
    W.Wasm.valid.funcs(H.types(ts), H.table(a, n, body, fs), True{}, H.table(a, n, body, fs)) : Bool}:
  +types = H.types(ts)
  +s : Swap = Swap{a, n, L.prefix(template, body), body, fs}
  +x : W.Wasm.Func = W.Wasm.Func{1, n, L.prefix(template, body)}
  +y : W.Wasm.Func = W.Wasm.Func{1, n, body}
  both(W.Wasm.valid.func(types, left(s), True{}, a), W.Wasm.valid.func(types, right(s), True{}, a),
    W.Wasm.valid.funcs(types, left(s), True{}, x <> fs), W.Wasm.valid.funcs(types, right(s), True{}, y <> fs),
    func(a, types, s),
    both(W.Wasm.valid.func(types, left(s), True{}, x), W.Wasm.valid.func(types, right(s), True{}, y),
      W.Wasm.valid.funcs(types, left(s), True{}, fs), W.Wasm.valid.funcs(types, right(s), True{}, fs),
      run(ts, s, n, body, template, zero, one), funcs(fs, types, s)))

def exports() -> List<&2, W.Wasm.Export>:
  [W.Wasm.Export.memory{W.Wasm.name.memory()}, W.Wasm.Export.func{W.Wasm.name.alloc(), 0},
   W.Wasm.Export.func{W.Wasm.name.run(), 1}]

def linked(+ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +n: Nat, +body: List<&2, W.Wasm.Instr>,
  +fs: List<&2, W.Wasm.Func>, +limits: W.Wasm.Limits, +seg: Maybe<&2, W.Wasm.Segment>,
  +template: List<&2, Word(8n)>,
  +zero: {U32.is_lt(0, U32.from_nat(Nat.add(2n, n))) == True{} : Bool},
  one: {U32.is_lt(1, U32.from_nat(Nat.add(2n, n))) == True{} : Bool}) ->
  {W.Wasm.valid.module(H.module(ts, a, n, L.prefix(template, body), fs, Some{limits}, seg)) ==
    W.Wasm.valid.module(H.module(ts, a, n, body, fs, Some{limits}, seg)) : Bool}:
  +types = H.types(ts)
  +x = H.table(a, n, L.prefix(template, body), fs)
  +y = H.table(a, n, body, fs)
  +count = U32.from_nat(2n+List.length(&2, W.Wasm.Func, fs))
  Equal.cong(Bool, Bool, f => W.Wasm.valid.memory(Some{limits}) && f &&
    W.Wasm.valid.exports(exports(), count, True{}) && W.Wasm.valid.data(seg, True{}),
    W.Wasm.valid.funcs(types, x, True{}, x), W.Wasm.valid.funcs(types, y, True{}, y),
    table(ts, a, n, body, fs, template, zero, one))

# Keep the schema symbolic during validation. The installer uses one
# fixed template, but validity does not depend on which one was chosen.
def replacement(ok: Bool, a: W.Wasm.Func, n: Nat, body: List<&2, W.Wasm.Instr>, fs: List<&2, W.Wasm.Func>,
  template: List<&2, Word(8n)>) -> List<&2, W.Wasm.Func>:
  match ok:
    case False{}: H.table(a, n, body, fs)
    case True{}: H.table(a, n, L.prefix(template, body), fs)

def installed(ok: Bool, +a: W.Wasm.Func, +n: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>) ->
  {L.functions(ok, H.table(a, n, body, fs)) == replacement(ok, a, n, body, fs, ABI.empty()) : List<&2, W.Wasm.Func>}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def enabled(ok: Bool, +template: List<&2, Word(8n)>, +ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +n: Nat, +body: List<&2, W.Wasm.Instr>,
  +fs: List<&2, W.Wasm.Func>, +limits: W.Wasm.Limits, +seg: Maybe<&2, W.Wasm.Segment>,
  +zero: {U32.is_lt(0, U32.from_nat(Nat.add(2n, n))) == True{} : Bool},
  one: {U32.is_lt(1, U32.from_nat(Nat.add(2n, n))) == True{} : Bool}) ->
  {W.Wasm.valid.module(W.Wasm.Module{H.types(ts), replacement(ok, a, n, body, fs, template), Some{limits}, exports(), seg}) ==
    W.Wasm.valid.module(H.module(ts, a, n, body, fs, Some{limits}, seg)) : Bool}:
  match ok:
    case False{}: {==}
    case True{}: linked(ts, a, n, body, fs, limits, seg, template, zero, one)

def module(+ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat, +body: List<&2, W.Wasm.Instr>,
  +fs: List<&2, W.Wasm.Func>, +limits: W.Wasm.Limits, +seg: Maybe<&2, W.Wasm.Segment>,
  +zero: {U32.is_lt(0, U32.from_nat(Nat.add(2n, count))) == True{} : Bool},
  one: {U32.is_lt(1, U32.from_nat(Nat.add(2n, count))) == True{} : Bool}) ->
  {W.Wasm.valid.module(L.install(H.module(ts, alloc, count, body, fs, Some{limits}, seg))) ==
    W.Wasm.valid.module(H.module(ts, alloc, count, body, fs, Some{limits}, seg)) : Bool}:
  +ok = F.funcs(H.table(alloc, count, body, fs))
  %Equal.sym(List<&2, W.Wasm.Func>, L.functions(ok, H.table(alloc, count, body, fs)),
    replacement(ok, alloc, count, body, fs, ABI.empty()), installed(ok, alloc, count, body, fs)) :
    {W.Wasm.valid.module(W.Wasm.Module{H.types(ts), _, Some{limits}, exports(), seg}) ==
      W.Wasm.valid.module(H.module(ts, alloc, count, body, fs, Some{limits}, seg)) : Bool}
  enabled(ok, ABI.empty(), ts, alloc, count, body, fs, limits, seg, zero, one)
