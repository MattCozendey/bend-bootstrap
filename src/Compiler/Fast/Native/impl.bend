import Base
import ../../../Wasm/impl.bend as W
import ../Packed/impl.bend as P

# Private writer. Column stride d is a power of two in bytes, 32..2^28.
# The header holds the last handle, history high water mark and free list.
# Handle zero is reserved. Start with zeroed metadata and columns.
# Columns 0..7 hold heads, next, start, length, row, shadow, saved row
# and previous shadow. Column 8 contains n + 1 absolute byte offsets.
# Column 9 gets n handles. Supply n < d/4 and monotone in-bounds offsets
# into immutable spelling bytes after the columns, without U32 wrap.
def get(i: U32) -> W.Wasm.Instr:
  W.Wasm.Instr.local_get{i}

def set(i: U32) -> W.Wasm.Instr:
  W.Wasm.Instr.local_set{i}

def tee(i: U32) -> W.Wasm.Instr:
  W.Wasm.Instr.local_tee{i}

def num(i: U32) -> W.Wasm.Instr:
  W.Wasm.Instr.const{i}

def op(o: W.Wasm.Op) -> W.Wasm.Instr:
  W.Wasm.Instr.op{o}

def load(i: U32) -> W.Wasm.Instr:
  W.Wasm.Instr.load{i}

def put(i: U32) -> W.Wasm.Instr:
  W.Wasm.Instr.store{i}

def stop(i: U32) -> W.Wasm.Instr:
  W.Wasm.Instr.br_if{i}

def block(xs: List<&2, W.Wasm.Instr>) -> W.Wasm.Instr:
  W.Wasm.Instr.block{W.Wasm.Blocktype.empty{}, xs}

def loop(xs: List<&2, W.Wasm.Instr>) -> W.Wasm.Instr:
  W.Wasm.Instr.loop{W.Wasm.Blocktype.empty{}, xs}

def result(xs: List<&2, W.Wasm.Instr>) -> W.Wasm.Instr:
  W.Wasm.Instr.block{W.Wasm.Blocktype.i32{}, xs}

# Column zero holds bucket heads. Slots zero of next, start and length
# serve as the three header words. No extra header page is necessary.
def col(+d: U32, i: U32) -> U32:
  U32.mul(d, i)

# The hot path consumes a byte offset in a prepared stream of handles.
def resolve(ids: U32, rows: U32, tail: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  P.read_code(ids, P.read_code(rows, tail))

def replace(ids: U32, rows: U32, tail: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  P.read_code(ids, get(0) <> P.write_code(rows, tail))

# Function 0. Return a handle, zero for a miss or all ones to decline.
# Arguments start, length, insert flag. Locals 3..9 are
# hash/bucket, candidate, remaining probes, other start, cursor, end and final word.
# The two right shifts fold high bytes into the low bucket bits. Hashes
# only choose chains. Compare four words per iteration while more than
# 16 bytes remain. The scalar tail leaves the last word to an overlapping
# load ending exactly at the input boundary, including for lengths 17..19.
def find_with(+d: U32, hash: W.Wasm.Instr) -> List<&2, W.Wasm.Instr>:
  [result([
    get(0), get(1), op(W.Wasm.Op.add{}), set(8),
    hash,
    get(3), get(1), op(W.Wasm.Op.add{}), tee(3),
    get(3), num(11), op(W.Wasm.Op.shr_u{}), op(W.Wasm.Op.add{}), tee(3),
    get(3), num(13), op(W.Wasm.Op.shr_u{}), op(W.Wasm.Op.add{}),
    num(2), op(W.Wasm.Op.shl{}), num(U32.sub(d, 4)), op(W.Wasm.Op.and{}), tee(3), load(0), set(4),
    num(32), set(5),
    block([
      loop([
        get(4), W.Wasm.Instr.eqz{}, stop(1),
        block([
          get(4), load(col(d, 3)), get(1), op(W.Wasm.Op.ne{}), stop(0),
          get(4), load(col(d, 2)), set(6),
          get(0), set(7),
          block([
            get(1), num(4), op(W.Wasm.Op.lt_u{}), stop(0),
            get(8), num(4), op(W.Wasm.Op.sub{}), set(9),
            block([
              get(1), num(16), op(W.Wasm.Op.le_u{}), stop(0),
              loop([
                get(7), load(0), get(6), load(0), op(W.Wasm.Op.ne{}), stop(3),
                get(7), load(4), get(6), load(4), op(W.Wasm.Op.ne{}), stop(3),
                get(7), load(8), get(6), load(8), op(W.Wasm.Op.ne{}), stop(3),
                get(7), load(12), get(6), load(12), op(W.Wasm.Op.ne{}), stop(3),
                get(6), num(16), op(W.Wasm.Op.add{}), set(6),
                get(7), num(16), op(W.Wasm.Op.add{}), tee(7),
                get(8), num(16), op(W.Wasm.Op.sub{}), op(W.Wasm.Op.lt_u{}), stop(0)
              ])
            ]),
            block([
              get(7), get(9), op(W.Wasm.Op.ge_u{}), stop(0),
              loop([
                get(7), load(0), get(6), load(0), op(W.Wasm.Op.ne{}), stop(3),
                get(6), num(4), op(W.Wasm.Op.add{}), set(6),
                get(7), num(4), op(W.Wasm.Op.add{}), tee(7), get(9), op(W.Wasm.Op.lt_u{}), stop(0)
              ])
            ]),
            get(9), load(0), get(6), get(9), get(7), op(W.Wasm.Op.sub{}), op(W.Wasm.Op.add{}),
            load(0), op(W.Wasm.Op.ne{}), stop(1),
            get(4), W.Wasm.Instr.br{4}
          ]),
          block([
            get(7), get(8), op(W.Wasm.Op.eq{}), stop(0),
            loop([
              get(7), W.Wasm.Instr.load8_u{0}, get(6), W.Wasm.Instr.load8_u{0},
              op(W.Wasm.Op.ne{}), stop(2),
              get(6), num(1), op(W.Wasm.Op.add{}), set(6),
              get(7), num(1), op(W.Wasm.Op.add{}), tee(7), get(8), op(W.Wasm.Op.ne{}), stop(0)
            ])
          ]),
          get(4), W.Wasm.Instr.br{3}
        ]),
        get(4), load(col(d, 1)), set(4),
        get(5), num(1), op(W.Wasm.Op.sub{}), tee(5), stop(0),
        num(4294967295), W.Wasm.Instr.br{2}
      ])
    ]),
    block([get(2), stop(0), num(0), W.Wasm.Instr.br{1}]),
    block([
      num(0), load(d), num(4), op(W.Wasm.Op.add{}), tee(4), num(d), op(W.Wasm.Op.lt_u{}), stop(0),
      num(4294967295), W.Wasm.Instr.br{1}
    ]),
    num(0), get(4), put(d),
    get(4), get(0), put(col(d, 2)),
    get(4), get(1), put(col(d, 3)),
    get(4), get(3), load(0), put(col(d, 1)),
    get(3), get(4), put(0), get(4)
  ])]

# Most compiler names share a namespace prefix. Mix three suffix words
# with shift-adds chosen for low collision depth on structured names.
# At 4..7 bytes those windows would coincide. Load both ends instead.
def find(+d: U32) -> List<&2, W.Wasm.Instr>:
  find_with(d,
    block([
      block([
        get(1), num(8), op(W.Wasm.Op.lt_u{}), stop(0),
        get(8), num(4), op(W.Wasm.Op.sub{}), set(7),
        get(1), num(4), op(W.Wasm.Op.sub{}), set(6),
        get(7), get(6), num(2), op(W.Wasm.Op.shr_u{}), op(W.Wasm.Op.sub{}), load(0), tee(3),
        get(3), num(8), op(W.Wasm.Op.shl{}), op(W.Wasm.Op.add{}),
        get(7), get(6), num(3), op(W.Wasm.Op.shr_u{}), op(W.Wasm.Op.sub{}), load(0),
        op(W.Wasm.Op.add{}), tee(3), get(3), num(4), op(W.Wasm.Op.shl{}), op(W.Wasm.Op.add{}),
        get(7), load(0), op(W.Wasm.Op.add{}), set(3),
        W.Wasm.Instr.br{1}
      ]),
      block([
        get(1), num(4), op(W.Wasm.Op.lt_u{}), stop(0),
        get(0), load(0), tee(3), get(3), num(5), op(W.Wasm.Op.shl{}), op(W.Wasm.Op.add{}),
        get(8), num(4), op(W.Wasm.Op.sub{}), load(0), op(W.Wasm.Op.add{}), set(3),
        W.Wasm.Instr.br{1}
      ]),
      get(1), W.Wasm.Instr.eqz{}, stop(0),
      block([
        get(1), num(3), op(W.Wasm.Op.ne{}), stop(0),
        get(0), W.Wasm.Instr.load8_u{1}, num(16), op(W.Wasm.Op.shl{}), set(3)
      ]),
      get(0), W.Wasm.Instr.load8_u{0}, num(8), op(W.Wasm.Op.shl{}),
      get(8), num(1), op(W.Wasm.Op.sub{}), W.Wasm.Instr.load8_u{0}, op(W.Wasm.Op.add{}), get(3), op(W.Wasm.Op.add{}), set(3)
    ]))

# If a private build exhausts the probe bound, the caller can retry
# with every byte participating. Never change the hash in a live epoch.
def thorough(+d: U32) -> List<&2, W.Wasm.Instr>:
  find_with(d, block([
    get(0), set(7),
    block([
      get(1), num(4), op(W.Wasm.Op.lt_u{}), stop(0),
      loop([
        get(3), get(3), num(5), op(W.Wasm.Op.shl{}), op(W.Wasm.Op.add{}),
        get(7), load(0), op(W.Wasm.Op.add{}), set(3),
        get(8), get(7), num(4), op(W.Wasm.Op.add{}), tee(7), op(W.Wasm.Op.sub{}),
        num(4), op(W.Wasm.Op.ge_u{}), stop(0)
      ])
    ]),
    get(7), get(8), op(W.Wasm.Op.eq{}), stop(0),
    loop([
      get(3), get(3), num(5), op(W.Wasm.Op.shl{}), op(W.Wasm.Op.add{}),
      get(7), W.Wasm.Instr.load8_u{0}, op(W.Wasm.Op.add{}), set(3),
      get(7), num(1), op(W.Wasm.Op.add{}), tee(7), get(8), op(W.Wasm.Op.ne{}), stop(0)
    ])
  ]))

# Function 1. A nonzero row pushes a binding. Zero pops it. Only issued
# handles are accepted. Allocation failure returns zero before any mutation.
def edit(+d: U32) -> List<&2, W.Wasm.Instr>:
  [result([
    block([
      get(0), W.Wasm.Instr.eqz{}, get(0), num(3), op(W.Wasm.Op.and{}), op(W.Wasm.Op.or{}),
      get(0), num(0), load(d), op(W.Wasm.Op.gt_u{}), op(W.Wasm.Op.or{}), W.Wasm.Instr.eqz{}, stop(0),
      num(0), W.Wasm.Instr.br{1}
    ]),
    block([
      block([
        get(1), W.Wasm.Instr.eqz{}, stop(0),
        get(0), load(col(d, 4)), tee(2), W.Wasm.Instr.eqz{}, stop(1),
        block([
          block([
            num(0), load(col(d, 3)), tee(3), W.Wasm.Instr.eqz{}, stop(0),
            num(0), get(3), load(col(d, 7)), put(col(d, 3)), W.Wasm.Instr.br{1}
          ]),
          block([
            num(0), load(col(d, 2)), num(4), op(W.Wasm.Op.add{}), tee(3), num(d), op(W.Wasm.Op.lt_u{}), stop(0),
            num(0), W.Wasm.Instr.br{4}
          ]),
          num(0), get(3), put(col(d, 2))
        ]),
        get(3), get(2), put(col(d, 6)),
        get(3), get(0), load(col(d, 5)), put(col(d, 7)),
        get(0), get(3), put(col(d, 5)), W.Wasm.Instr.br{1}
      ]),
      get(0), load(col(d, 5)), tee(3), W.Wasm.Instr.eqz{}, stop(0),
      get(3), load(col(d, 6)), set(1),
      get(0), get(3), load(col(d, 7)), put(col(d, 5)),
      get(3), num(0), load(col(d, 3)), put(col(d, 7)),
      num(0), get(3), put(col(d, 3))
    ]),
    get(0), get(1), put(col(d, 4)), get(0)
  ])]

# Function 2. Consume an exclusive end offset in the input span table.
# Reverse insertion gives first-definition priority. Discard a declined
# private build in full. No lookup may observe partially initialized rows.
def build(+d: U32) -> List<&2, W.Wasm.Instr>:
  [result([
    block([
      get(0), W.Wasm.Instr.eqz{}, stop(0),
      loop([
        get(0), num(4), op(W.Wasm.Op.sub{}), tee(0), load(col(d, 8)), tee(1),
        get(0), load(U32.add(col(d, 8), 4)), get(1), op(W.Wasm.Op.sub{}),
        num(1), W.Wasm.Instr.call{0}, set(2),
        block([
          get(2), num(4294967295), op(W.Wasm.Op.eq{}), stop(0),
          get(2), get(0), num(2), op(W.Wasm.Op.shr_u{}), num(1), op(W.Wasm.Op.add{}),
          W.Wasm.Instr.call{1}, W.Wasm.Instr.eqz{}, stop(0),
          get(0), get(2), put(col(d, 9)),
          get(0), stop(1), num(1), W.Wasm.Instr.br{3}
        ]),
        num(0), W.Wasm.Instr.br{2}
      ])
    ]), num(1)
  ])]

# The first local of replace holds a nonzero replacement row. Only use
# prepared, live handles in an exclusive writer epoch.
def read_batch(+d: U32) -> List<&2, W.Wasm.Instr>:
  [block([
    get(0), W.Wasm.Instr.eqz{}, stop(0),
    loop(get(1) <> get(0) <> num(4) <> op(W.Wasm.Op.sub{}) <> tee(0) <>
      resolve(col(d, 9), col(d, 4), [op(W.Wasm.Op.add{}), set(1), get(0), stop(0)]))
  ]), get(1)]

def replace_batch(+d: U32) -> List<&2, W.Wasm.Instr>:
  [block([
    get(1), W.Wasm.Instr.eqz{}, stop(0),
    loop(get(1) <> num(4) <> op(W.Wasm.Op.sub{}) <> tee(1) <>
      replace(col(d, 9), col(d, 4), [get(1), stop(0)]))
  ]), get(0)]

# Function type indices 0, 1 and 2 take one, two and three i32 arguments
# respectively. Each returns one i32. The first three functions use fixed
# call indices, so install the bundle at the start of the function table.
def lookup(full: Bool, d: U32) -> List<&2, W.Wasm.Instr>:
  match full:
    case False{}: find(d)
    case True{}: thorough(d)

def bundle(ok: Bool, full: Bool, +d: U32) -> Maybe<List<&2, W.Wasm.Func>>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Some{[W.Wasm.Func{2, 7n, lookup(full, d)}, W.Wasm.Func{1, 2n, edit(d)},
        W.Wasm.Func{0, 2n, build(d)}, W.Wasm.Func{0, 1n, read_batch(d)},
        W.Wasm.Func{1, 0n, replace_batch(d)}]}

def functions(+d: U32, full: Bool) -> Maybe<List<&2, W.Wasm.Func>>:
  bundle(U32.is_le(32, d) && U32.is_le(d, 268435456) &&
    U32.is_eq(U32.and(d, U32.sub(d, 1)), 0), full, d)
