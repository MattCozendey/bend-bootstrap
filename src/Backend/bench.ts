// Step 5 (Phase B) dual-workload runtime bake-off:
// Measures linear-memory RC-with-in-place-reuse vs Wasm GC, value-passing vs
// heap-frame calling, call_ref vs call_indirect vs br_table vs return_call_ref,
// v128 SIMD vs scalar hashing/equality, and session incremental linking + turn
// latency on both Bun (JavaScriptCore) and Node (V8).

// types

type BenchRow = {
  readonly group: string;
  readonly variant: string;
  readonly minMs: number;
  readonly medianMs: number;
  readonly maxMs: number;
  readonly spreadPct: number;
  readonly checksum: bigint;
};

type WasmExports = Record<string, unknown>;

// constants

const MAGIC_VERSION = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
const I32 = 0x7f;
const I64 = 0x7e;
const V128 = 0x7b;
const VOID = 0x40;
const REF_NULL = 0x63;
const WARMUP_RUNS = 3;
const MEASURE_RUNS = 7;

// functions

const getUleb = (n: number): readonly number[] => {
  const step = (v: number, acc: readonly number[]): readonly number[] => {
    const byte = v & 0x7f;
    const next = v >>> 7;
    return next === 0 ? [...acc, byte] : step(next, [...acc, byte | 0x80]);
  };
  return step(n >>> 0, []);
};

const getSleb = (n: number): readonly number[] => {
  const step = (v: number, acc: readonly number[]): readonly number[] => {
    const byte = v & 0x7f;
    const next = v >> 7;
    const done = (next === 0 && (byte & 0x40) === 0) || (next === -1 && (byte & 0x40) !== 0);
    return done ? [...acc, byte] : step(next, [...acc, byte | 0x80]);
  };
  return step(n | 0, []);
};

const getSleb64 = (n: bigint): readonly number[] => {
  const step = (v: bigint, acc: readonly number[]): readonly number[] => {
    const byte = Number(v & 0x7fn);
    const next = v >> 7n;
    const done = (next === 0n && (byte & 0x40) === 0) || (next === -1n && (byte & 0x40) !== 0);
    return done ? [...acc, byte] : step(next, [...acc, byte | 0x80]);
  };
  return step(BigInt.asIntN(64, n), []);
};

const getVec = (items: readonly (readonly number[])[]): readonly number[] => [
  ...getUleb(items.length),
  ...items.flat(),
];

const getSection = (id: number, body: readonly number[]): readonly number[] =>
  body.length === 0 ? [] : [id, ...getUleb(body.length), ...body];

const getFuncType = (
  params: readonly (number | readonly number[])[],
  results: readonly (number | readonly number[])[],
): readonly number[] => [
  0x60,
  ...getUleb(params.length),
  ...params.flat(),
  ...getUleb(results.length),
  ...results.flat(),
];

const getFuncBody = (
  locals: readonly (readonly [number, readonly number[]])[],
  code: readonly number[],
): readonly number[] => {
  const locBytes = getVec(locals.map(([count, typeBytes]) => [...getUleb(count), ...typeBytes]));
  const body = [...locBytes, ...code, 0x0b];
  return [...getUleb(body.length), ...body];
};

const getModule = (sections: readonly (readonly number[])[]): Uint8Array<ArrayBuffer> =>
  new Uint8Array([...MAGIC_VERSION, ...sections.flat()]);

const getMemorySection = (minPages: number): readonly number[] =>
  getSection(5, getVec([[0x00, ...getUleb(minPages)]]));

const getExportSection = (
  exportsList: readonly (readonly [string, number, number])[],
): readonly number[] =>
  getSection(
    7,
    getVec(
      exportsList.map(([name, kind, idx]) => {
        const bytes = Array.from(new TextEncoder().encode(name));
        return [...getUleb(bytes.length), ...bytes, kind, ...getUleb(idx)];
      }),
    ),
  );

const getInstance = (bytes: Uint8Array<ArrayBuffer>): WasmExports => {
  const mod = new WebAssembly.Module(bytes);
  return new WebAssembly.Instance(mod, {}).exports as WasmExports;
};

const getStats = (
  fn: () => bigint,
): { readonly minMs: number; readonly medianMs: number; readonly maxMs: number; readonly spreadPct: number; readonly checksum: bigint } => {
  const warmups = Array.from({ length: WARMUP_RUNS }, () => fn());
  const samples = Array.from({ length: MEASURE_RUNS }, () => {
    const t0 = performance.now();
    const checksum = fn();
    return { ms: performance.now() - t0, checksum };
  });
  const sorted = [...samples].sort((a, b) => a.ms - b.ms);
  const first = sorted[0] ?? { ms: 0, checksum: warmups[0] ?? 0n };
  const mid = sorted[Math.floor(sorted.length / 2)] ?? first;
  const last = sorted[sorted.length - 1] ?? mid;
  const spreadPct = mid.ms > 0 ? ((last.ms - first.ms) / mid.ms) * 100 : 0;
  return { minMs: first.ms, medianMs: mid.ms, maxMs: last.ms, spreadPct, checksum: mid.checksum };
};

// --- Exp 1: Batch Term Tree Rewrite (200k binary nodes x 40 passes) ---
// Node layout in linear memory (24 bytes): [0]: i64 (rc<<32 | val), [8]: i32 left, [12]: i32 right

const getLinearTreeModule = (): Uint8Array<ArrayBuffer> => {
  // Types: 0: (i32)->i32 build, 1: (i32, i32)->i64 rewrite_reuse, 2: (i32, i32)->i64 rewrite_alloc
  const types = getSection(
    1,
    getVec([
      getFuncType([I32], [I32]),
      getFuncType([I32, I32], [I64]),
      getFuncType([I32, I32], [I64]),
      getFuncType([I32], [I32]),
      getFuncType([I32], [I32]),
      getFuncType([I32], [I64]),
    ]),
  );
  // Globals: 0: heap_ptr (mut i32)
  const globals = getSection(6, getVec([[I32, 0x01, 0x41, ...getSleb(64), 0x0b]]));
  const funcs = getSection(3, getVec([[0], [1], [2], [3], [4], [5]]));
  const exportsSec = getExportSection([
    ["memory", 0x02, 0],
    ["build", 0x00, 0],
    ["run_reuse", 0x00, 1],
    ["run_alloc", 0x00, 2],
  ]);

  // func 0: build(depth) -> ptr (allocates 2^(depth+1)-1 nodes)
  const buildBody = getFuncBody(
    [
      [3, [I32]], // 1: ptr, 2: left, 3: right
    ],
    [
      // ptr = heap_ptr; heap_ptr += 24
      0x23, 0x00, 0x22, 0x01, 0x41, ...getSleb(24), 0x6a, 0x24, 0x00,
      // if depth == 0: store (1<<32 | 1), left=0, right=0
      0x20, 0x00, 0x45,
      0x04, VOID,
        0x20, 0x01, 0x42, ...getSleb64((1n << 32n) | 1n), 0x37, 0x03, 0x00,
        0x20, 0x01, 0x41, 0x00, 0x36, 0x02, 0x08,
        0x20, 0x01, 0x41, 0x00, 0x36, 0x02, 0x0c,
      0x05,
        0x20, 0x00, 0x41, 0x01, 0x6b, 0x10, 0x00, 0x21, 0x02,
        0x20, 0x00, 0x41, 0x01, 0x6b, 0x10, 0x00, 0x21, 0x03,
        0x20, 0x01, 0x42, ...getSleb64((1n << 32n) | 3n), 0x37, 0x03, 0x00,
        0x20, 0x01, 0x20, 0x02, 0x36, 0x02, 0x08,
        0x20, 0x01, 0x20, 0x03, 0x36, 0x02, 0x0c,
      0x0b,
      0x20, 0x01,
    ],
  );

  // func 3: step_reuse(ptr) -> ptr (checks rc == 1; mutates in place; else allocates)
  const stepReuseBody = getFuncBody(
    [
      [2, [I32]], // 1: left, 2: right
      [1, [I64]], // 3: hdr
    ],
    [
      0x20, 0x00, 0x45, 0x04, I32, 0x41, 0x00, 0x05,
        0x20, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03,
        0x20, 0x00, 0x28, 0x02, 0x08, 0x10, 0x03, 0x21, 0x01,
        0x20, 0x00, 0x28, 0x02, 0x0c, 0x10, 0x03, 0x21, 0x02,
        // if (hdr >>> 32) == 1 -> reuse in place!
        0x20, 0x03, 0x42, 0x20, 0x88, 0x42, 0x01, 0x51,
        0x04, I32,
          // hdr = (1<<32) | ((hdr + 1) & 0xffffffff)
          0x20, 0x00,
          0x20, 0x03, 0x42, 0x01, 0x7c, 0x42, ...getSleb64(0xffffffffn), 0x83,
          0x42, ...getSleb64(1n << 32n), 0x84,
          0x37, 0x03, 0x00,
          0x20, 0x00, 0x20, 0x01, 0x36, 0x02, 0x08,
          0x20, 0x00, 0x20, 0x02, 0x36, 0x02, 0x0c,
          0x20, 0x00,
        0x05,
          // fallback alloc
          0x23, 0x00, 0x22, 0x00, 0x41, ...getSleb(24), 0x6a, 0x24, 0x00,
          0x20, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00,
          0x20, 0x00, 0x20, 0x01, 0x36, 0x02, 0x08,
          0x20, 0x00, 0x20, 0x02, 0x36, 0x02, 0x0c,
          0x20, 0x00,
        0x0b,
      0x0b,
    ],
  );

  // func 4: step_alloc(ptr) -> ptr (always allocates a fresh node)
  const stepAllocBody = getFuncBody(
    [
      [3, [I32]], // 1: left, 2: right, 3: out
      [1, [I64]], // 4: hdr
    ],
    [
      0x20, 0x00, 0x45, 0x04, I32, 0x41, 0x00, 0x05,
        0x20, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04,
        0x20, 0x00, 0x28, 0x02, 0x08, 0x10, 0x04, 0x21, 0x01,
        0x20, 0x00, 0x28, 0x02, 0x0c, 0x10, 0x04, 0x21, 0x02,
        0x23, 0x00, 0x22, 0x03, 0x41, ...getSleb(24), 0x6a, 0x24, 0x00,
        0x20, 0x03,
        0x20, 0x04, 0x42, 0x01, 0x7c, 0x42, ...getSleb64(0xffffffffn), 0x83,
        0x42, ...getSleb64(1n << 32n), 0x84,
        0x37, 0x03, 0x00,
        0x20, 0x03, 0x20, 0x01, 0x36, 0x02, 0x08,
        0x20, 0x03, 0x20, 0x02, 0x36, 0x02, 0x0c,
        0x20, 0x03,
      0x0b,
    ],
  );

  // func 5: sum_tree(ptr) -> i64
  const sumTreeBody = getFuncBody(
    [],
    [
      0x20, 0x00, 0x45, 0x04, I64, 0x42, 0x00, 0x05,
        0x20, 0x00, 0x29, 0x03, 0x00, 0x42, ...getSleb64(0xffffffffn), 0x83,
        0x20, 0x00, 0x28, 0x02, 0x08, 0x10, 0x05, 0x7c,
        0x20, 0x00, 0x28, 0x02, 0x0c, 0x10, 0x05, 0x7c,
      0x0b,
    ],
  );

  // func 1: run_reuse(depth, passes) -> checksum (includes build, matching run_alloc & run_gc!)
  const runReuseBody = getFuncBody(
    [[2, [I32]]], // 2: root, 3: i
    [
      0x41, ...getSleb(64), 0x24, 0x00,
      0x20, 0x00, 0x10, 0x00, 0x21, 0x02,
      0x03, VOID,
        0x20, 0x03, 0x20, 0x01, 0x49,
        0x04, VOID,
          0x20, 0x02, 0x10, 0x03, 0x21, 0x02,
          0x20, 0x03, 0x41, 0x01, 0x6a, 0x21, 0x03,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x02, 0x10, 0x05,
    ],
  );

  // func 2: run_alloc(depth, passes) -> checksum (resets arena every 2 passes to stay in 512MB)
  const runAllocBody = getFuncBody(
    [[2, [I32]]], // 2: root, 3: i
    [
      0x41, ...getSleb(64), 0x24, 0x00,
      0x20, 0x00, 0x10, 0x00, 0x21, 0x02,
      0x03, VOID,
        0x20, 0x03, 0x20, 0x01, 0x49,
        0x04, VOID,
          // reset heap_ptr after copying out if > 128MB (ping-pong arena)
          0x23, 0x00, 0x41, ...getSleb(134217728), 0x4b,
          0x04, VOID,
            0x41, ...getSleb(64), 0x24, 0x00,
          0x0b,
          0x20, 0x02, 0x10, 0x04, 0x21, 0x02,
          0x20, 0x03, 0x41, 0x01, 0x6a, 0x21, 0x03,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x02, 0x10, 0x05,
    ],
  );

  return getModule([
    types,
    funcs,
    getMemorySection(4096), // 256MB
    globals,
    exportsSec,
    getSection(10, getVec([buildBody, runReuseBody, runAllocBody, stepReuseBody, stepAllocBody, sumTreeBody])),
  ]);
};

// Wasm GC binary tree rewrite module
const getGcTreeModule = (): Uint8Array<ArrayBuffer> => {
  // type 0: (struct (field (mut i64)) (field (ref null 0)) (field (ref null 0)))
  // type 1: (i32) -> (ref null 0)  build
  // type 2: ((ref null 0)) -> (ref null 0)  step_gc
  // type 3: ((ref null 0)) -> i64  sum_gc
  // type 4: (i32, i32) -> i64  run_gc
  const refNode = [REF_NULL, 0x00];
  const nodeStruct = [
    0x5f, 0x03,
    I64, 0x01,
    ...refNode, 0x00,
    ...refNode, 0x00,
  ];
  const types = getSection(
    1,
    getVec([
      nodeStruct,
      getFuncType([I32], [refNode]),
      getFuncType([refNode], [refNode]),
      getFuncType([refNode], [I64]),
      getFuncType([I32, I32], [I64]),
    ]),
  );
  const funcs = getSection(3, getVec([[1], [2], [3], [4]]));
  const exportsSec = getExportSection([["run_gc", 0x00, 3]]);

  // func 0: build(depth) -> (ref null 0)
  const buildBody = getFuncBody(
    [[1, refNode]], // 1: res
    [
      0x20, 0x00, 0x45,
      0x04, VOID,
        0x42, 0x01, 0xd0, 0x00, 0xd0, 0x00, 0xfb, 0x00, 0x00, 0x21, 0x01,
      0x05,
        0x42, 0x03,
        0x20, 0x00, 0x41, 0x01, 0x6b, 0x10, 0x00,
        0x20, 0x00, 0x41, 0x01, 0x6b, 0x10, 0x00,
        0xfb, 0x00, 0x00, 0x21, 0x01,
      0x0b,
      0x20, 0x01,
    ],
  );

  // func 1: step_gc(node) -> (ref null 0)
  const stepGcBody = getFuncBody(
    [[1, refNode]], // 1: res
    [
      0x20, 0x00, 0xd1,
      0x04, VOID,
        0xd0, 0x00, 0x21, 0x01,
      0x05,
        0x20, 0x00, 0xfb, 0x02, 0x00, 0x00, 0x42, 0x01, 0x7c,
        0x20, 0x00, 0xfb, 0x02, 0x00, 0x01, 0x10, 0x01,
        0x20, 0x00, 0xfb, 0x02, 0x00, 0x02, 0x10, 0x01,
        0xfb, 0x00, 0x00, 0x21, 0x01,
      0x0b,
      0x20, 0x01,
    ],
  );

  // func 2: sum_gc(node) -> i64
  const sumGcBody = getFuncBody(
    [],
    [
      0x20, 0x00, 0xd1,
      0x04, I64,
        0x42, 0x00,
      0x05,
        0x20, 0x00, 0xfb, 0x02, 0x00, 0x00,
        0x20, 0x00, 0xfb, 0x02, 0x00, 0x01, 0x10, 0x02, 0x7c,
        0x20, 0x00, 0xfb, 0x02, 0x00, 0x02, 0x10, 0x02, 0x7c,
      0x0b,
    ],
  );

  // func 3: run_gc(depth, passes) -> i64
  const runGcBody = getFuncBody(
    [
      [1, refNode], // 2: root
      [1, [I32]], // 3: i
    ],
    [
      0x20, 0x00, 0x10, 0x00, 0x21, 0x02,
      0x03, VOID,
        0x20, 0x03, 0x20, 0x01, 0x49,
        0x04, VOID,
          0x20, 0x02, 0x10, 0x01, 0x21, 0x02,
          0x20, 0x03, 0x41, 0x01, 0x6a, 0x21, 0x03,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x02, 0x10, 0x02,
    ],
  );

  return getModule([
    types,
    funcs,
    exportsSec,
    getSection(10, getVec([buildBody, stepGcBody, sumGcBody, runGcBody])),
  ]);
};

// --- Exp 2: Live Session Persistent 16-Way Radix Trie (100k updates, depth 4) ---

const getLinearTrieModule = (): Uint8Array<ArrayBuffer> => {
  // Node layout (72 bytes): [0]: i32 rc, [4]: i32 pad, [8..72]: 16 x i32 slots (or values at leaf)
  // func 0: update(node, key, val, shift) -> node
  // func 1: bench(updates) -> i64
  const types = getSection(
    1,
    getVec([
      getFuncType([I32, I32, I32, I32], [I32]),
      getFuncType([I32], [I64]),
    ]),
  );
  const globals = getSection(6, getVec([[I32, 0x01, 0x41, ...getSleb(64), 0x0b]]));
  const funcs = getSection(3, getVec([[0], [1]]));
  const exportsSec = getExportSection([
    ["memory", 0x02, 0],
    ["bench_linear_trie", 0x00, 1],
  ]);

  // func 0: update(node=0, key=1, val=2, shift=3) -> i32
  const updateBody = getFuncBody(
    [[3, [I32]]], // 4: slot, 5: child, 6: target
    [
      // if node == 0: allocate zeroed 72-byte node with rc=1
      0x20, 0x00, 0x45,
      0x04, VOID,
        0x23, 0x00, 0x22, 0x00, 0x41, ...getSleb(72), 0x6a, 0x24, 0x00,
        0x20, 0x00, 0x41, 0x01, 0x36, 0x02, 0x00,
      0x0b,
      // slot = (key >>> shift) & 15
      0x20, 0x01, 0x20, 0x03, 0x76, 0x41, 0x0f, 0x71, 0x21, 0x04,
      // if rc == 1 -> mutate in place (target = node); else copy 72 bytes
      0x20, 0x00, 0x28, 0x02, 0x00, 0x41, 0x01, 0x46,
      0x04, VOID,
        0x20, 0x00, 0x21, 0x06,
      0x05,
        0x23, 0x00, 0x22, 0x06, 0x41, ...getSleb(72), 0x6a, 0x24, 0x00,
        0x20, 0x06, 0x20, 0x00, 0x41, ...getSleb(72), 0xfc, 0x0a, 0x00, 0x00,
        0x20, 0x06, 0x41, 0x01, 0x36, 0x02, 0x00,
      0x0b,
      // if shift == 0: target[8 + slot*4] = val
      0x20, 0x03, 0x45,
      0x04, VOID,
        0x20, 0x06, 0x20, 0x04, 0x41, 0x02, 0x74, 0x6a, 0x20, 0x02, 0x36, 0x02, 0x08,
      0x05,
        0x20, 0x06, 0x20, 0x04, 0x41, 0x02, 0x74, 0x6a, 0x28, 0x02, 0x08,
        0x20, 0x01, 0x20, 0x02, 0x20, 0x03, 0x41, 0x04, 0x6b,
        0x10, 0x00, 0x21, 0x05,
        0x20, 0x06, 0x20, 0x04, 0x41, 0x02, 0x74, 0x6a, 0x20, 0x05, 0x36, 0x02, 0x08,
      0x0b,
      0x20, 0x06,
    ],
  );

  // func 1: bench(updates=0) -> i64
  const benchBody = getFuncBody(
    [
      [3, [I32]], // 1: root, 2: i, 3: key
      [1, [I64]], // 4: acc
    ],
    [
      0x41, ...getSleb(64), 0x24, 0x00,
      0x03, VOID,
        0x20, 0x02, 0x20, 0x00, 0x49,
        0x04, VOID,
          // key = (i * 2654435761) & 0xffff
          0x20, 0x02, 0x41, ...getSleb(-1640531527), 0x6c, 0x41, ...getSleb(0xffff), 0x71, 0x21, 0x03,
          0x20, 0x01, 0x20, 0x03, 0x20, 0x02, 0x41, 0x0c, 0x10, 0x00, 0x21, 0x01,
          0x20, 0x04, 0x20, 0x01, 0xad, 0x7c, 0x21, 0x04,
          0x20, 0x02, 0x41, 0x01, 0x6a, 0x21, 0x02,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x04,
    ],
  );

  return getModule([
    types,
    funcs,
    getMemorySection(1024),
    globals,
    exportsSec,
    getSection(10, getVec([updateBody, benchBody])),
  ]);
};

const getGcTrieModule = (): Uint8Array<ArrayBuffer> => {
  // rec group:
  // type 0: (array (mut (ref null 1)))  -- internal children
  // type 1: (struct (field (mut i32)) (field (ref null 0)))
  // For immutable persistent path-copying on Wasm GC (every edit copies the 16-slot array along path)
  const refArr = [REF_NULL, 0x00];
  const refNode = [REF_NULL, 0x01];
  const recGroup = [
    0x4e, 0x02,
    0x5e, ...refNode, 0x01,
    0x5f, 0x02, I32, 0x01, ...refArr, 0x00,
  ];
  const types = getSection(
    1,
    getVec([
      recGroup,
      getFuncType([refNode, I32, I32, I32], [refNode]),
      getFuncType([I32], [I64]),
    ]),
  );
  // Note: rec group defines types 0 and 1, so func types are 2 and 3!
  const funcs = getSection(3, getVec([[2], [3]]));
  const exportsSec = getExportSection([["bench_gc_trie", 0x00, 1]]);

  // func 0: update(node=0, key=1, val=2, shift=3) -> refNode
  const updateBody = getFuncBody(
    [
      [2, [I32]], // 4: slot, 5: j
      [2, refArr], // 6: old_arr, 7: new_arr
      [2, refNode], // 8: child, 9: res
    ],
    [
      // if shift == 0: res = struct.new(val, null)
      0x20, 0x03, 0x45,
      0x04, VOID,
        0x20, 0x02, 0xd0, 0x00, 0xfb, 0x00, 0x01, 0x21, 0x09,
      0x05,
        0x20, 0x01, 0x20, 0x03, 0x76, 0x41, 0x0f, 0x71, 0x21, 0x04,
        // new_arr = array.new_default 0 (len 16)
        0x41, 0x10, 0xfb, 0x07, 0x00, 0x21, 0x07,
        // if node != null: copy 16 slots from old_arr
        0x20, 0x00, 0xd1, 0x45,
        0x04, VOID,
          0x20, 0x00, 0xfb, 0x02, 0x01, 0x01, 0x21, 0x06,
          0x20, 0x06, 0xd1, 0x45,
          0x04, VOID,
            0x03, VOID,
              0x20, 0x05, 0x41, 0x10, 0x49,
              0x04, VOID,
                0x20, 0x07, 0x20, 0x05, 0x20, 0x06, 0x20, 0x05, 0xfb, 0x0b, 0x00, 0xfb, 0x0e, 0x00,
                0x20, 0x05, 0x41, 0x01, 0x6a, 0x21, 0x05,
                0x0c, 0x01,
              0x0b,
            0x0b,
            0x20, 0x06, 0x20, 0x04, 0xfb, 0x0b, 0x00, 0x21, 0x08,
          0x0b,
        0x0b,
        // recurse on child, store into new_arr[slot], res = struct.new(val, new_arr)
        0x20, 0x07, 0x20, 0x04,
        0x20, 0x08, 0x20, 0x01, 0x20, 0x02, 0x20, 0x03, 0x41, 0x04, 0x6b, 0x10, 0x00,
        0xfb, 0x0e, 0x00,
        0x20, 0x02, 0x20, 0x07, 0xfb, 0x00, 0x01, 0x21, 0x09,
      0x0b,
      0x20, 0x09,
    ],
  );

  // func 1: bench(updates=0) -> i64
  const benchBody = getFuncBody(
    [
      [1, refNode], // 1: root
      [2, [I32]], // 2: i, 3: key
      [1, [I64]], // 4: acc
    ],
    [
      0x03, VOID,
        0x20, 0x02, 0x20, 0x00, 0x49,
        0x04, VOID,
          0x20, 0x02, 0x41, ...getSleb(-1640531527), 0x6c, 0x41, ...getSleb(0xffff), 0x71, 0x21, 0x03,
          0x20, 0x01, 0x20, 0x03, 0x20, 0x02, 0x41, 0x0c, 0x10, 0x00, 0x21, 0x01,
          0x20, 0x04, 0x20, 0x01, 0xfb, 0x02, 0x01, 0x00, 0xad, 0x7c, 0x21, 0x04,
          0x20, 0x02, 0x41, 0x01, 0x6a, 0x21, 0x02,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x04,
    ],
  );

  return getModule([
    types,
    funcs,
    exportsSec,
    getSection(10, getVec([updateBody, benchBody])),
  ]);
};

// --- Exp 3: Calling Convention (Value-passing i64 args vs Heap-frame cell copying) ---

const getCallConvModule = (): Uint8Array<ArrayBuffer> => {
  const types = getSection(
    1,
    getVec([
      getFuncType([I64, I64, I64], [I64]), // 0: value-passing
      getFuncType([I32], [I32]), // 1: heap-frame passing (ptr -> result ptr)
      getFuncType([I32], [I64]), // 2: benchmark drivers
    ]),
  );
  const globals = getSection(6, getVec([[I32, 0x01, 0x41, ...getSleb(64), 0x0b]]));
  const funcs = getSection(3, getVec([[0], [1], [2], [2], [0], [2]]));
  const exportsSec = getExportSection([
    ["memory", 0x02, 0],
    ["bench_value_args", 0x00, 2],
    ["bench_heap_frames", 0x00, 3],
    ["bench_bump_stack_loop", 0x00, 5],
  ]);

  // func 0: eval_val(depth, a, b) -> i64
  const evalValBody = getFuncBody(
    [],
    [
      0x20, 0x00, 0x50,
      0x04, I64,
        0x20, 0x01, 0x20, 0x02, 0x7c,
      0x05,
        0x20, 0x00, 0x42, 0x01, 0x7d, 0x20, 0x01, 0x42, 0x01, 0x7c, 0x20, 0x02, 0x10, 0x00,
        0x20, 0x00, 0x42, 0x01, 0x7d, 0x20, 0x01, 0x20, 0x02, 0x42, 0x01, 0x7c, 0x10, 0x00,
        0x7c,
      0x0b,
    ],
  );

  // func 1: eval_heap(frame_ptr) -> res_ptr (copies args to child frames in linear memory)
  const evalHeapBody = getFuncBody(
    [
      [3, [I32]], // 1: c1, 2: c2, 3: out
      [3, [I64]], // 4: depth, 5: a, 6: b
    ],
    [
      0x20, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04,
      0x20, 0x00, 0x29, 0x03, 0x08, 0x21, 0x05,
      0x20, 0x00, 0x29, 0x03, 0x10, 0x21, 0x06,
      0x20, 0x04, 0x50,
      0x04, I32,
        0x23, 0x00, 0x22, 0x03, 0x41, 0x08, 0x6a, 0x24, 0x00,
        0x20, 0x03, 0x20, 0x05, 0x20, 0x06, 0x7c, 0x37, 0x03, 0x00,
        0x20, 0x03,
      0x05,
        0x23, 0x00, 0x22, 0x01, 0x41, ...getSleb(24), 0x6a, 0x24, 0x00,
        0x20, 0x01, 0x20, 0x04, 0x42, 0x01, 0x7d, 0x37, 0x03, 0x00,
        0x20, 0x01, 0x20, 0x05, 0x42, 0x01, 0x7c, 0x37, 0x03, 0x08,
        0x20, 0x01, 0x20, 0x06, 0x37, 0x03, 0x10,
        0x20, 0x01, 0x10, 0x01, 0x21, 0x01,
        0x23, 0x00, 0x22, 0x02, 0x41, ...getSleb(24), 0x6a, 0x24, 0x00,
        0x20, 0x02, 0x20, 0x04, 0x42, 0x01, 0x7d, 0x37, 0x03, 0x00,
        0x20, 0x02, 0x20, 0x05, 0x37, 0x03, 0x08,
        0x20, 0x02, 0x20, 0x06, 0x42, 0x01, 0x7c, 0x37, 0x03, 0x10,
        0x20, 0x02, 0x10, 0x01, 0x21, 0x02,
        0x23, 0x00, 0x22, 0x03, 0x41, 0x08, 0x6a, 0x24, 0x00,
        0x20, 0x03, 0x20, 0x01, 0x29, 0x03, 0x00, 0x20, 0x02, 0x29, 0x03, 0x00, 0x7c, 0x37, 0x03, 0x00,
        0x20, 0x03,
      0x0b,
    ],
  );

  // func 2: bench_value_args(rounds)
  const benchValBody = getFuncBody(
    [
      [1, [I32]], // 1: i
      [1, [I64]], // 2: acc
    ],
    [
      0x03, VOID,
        0x20, 0x01, 0x20, 0x00, 0x49,
        0x04, VOID,
          0x20, 0x02, 0x42, 0x12, 0x20, 0x01, 0xad, 0x42, 0x03, 0x10, 0x00, 0x7c, 0x21, 0x02,
          0x20, 0x01, 0x41, 0x01, 0x6a, 0x21, 0x01,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x02,
    ],
  );

  // func 3: bench_heap_frames(rounds)
  const benchHeapBody = getFuncBody(
    [
      [2, [I32]], // 1: i, 2: root
      [1, [I64]], // 3: acc
    ],
    [
      0x03, VOID,
        0x20, 0x01, 0x20, 0x00, 0x49,
        0x04, VOID,
          0x41, ...getSleb(64), 0x24, 0x00,
          0x41, ...getSleb(64), 0x22, 0x02, 0x41, ...getSleb(24), 0x6a, 0x24, 0x00,
          0x20, 0x02, 0x42, 0x12, 0x37, 0x03, 0x00,
          0x20, 0x02, 0x20, 0x01, 0xad, 0x37, 0x03, 0x08,
          0x20, 0x02, 0x42, 0x03, 0x37, 0x03, 0x10,
          0x20, 0x03, 0x20, 0x02, 0x10, 0x01, 0x29, 0x03, 0x00, 0x7c, 0x21, 0x03,
          0x20, 0x01, 0x41, 0x01, 0x6a, 0x21, 0x01,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x03,
    ],
  );

  // func 4: eval_bump(depth=0, a=1, b=2) -> i64 via single br_table loop + linear bump stack (0 Wasm calls!)
  // locals: 3=sp(i32), 4=tag(i32), 5=ret(i64)
  const evalBumpBody = getFuncBody(
    [
      [2, [I32]], // 3: sp, 4: tag
      [1, [I64]], // 5: ret
    ],
    [
      0x41, ...getSleb(64), 0x21, 0x03, // sp = 64
      0x41, 0x00, 0x21, 0x04, // tag = 0 (ENTER)
      0x02, VOID, // block $done
        0x03, VOID, // loop $dispatch
          0x02, VOID, // block $after_right
            0x02, VOID, // block $after_left
              0x02, VOID, // block $enter
                0x20, 0x04,
                0x0e, 0x03, 0x00, 0x01, 0x02, 0x04, // br_table 0->$enter, 1->$after_left, 2->$after_right, default->$done
              0x0b, // end $enter: depth == 0 ?
              0x20, 0x00, 0x50,
              0x04, VOID,
                0x20, 0x01, 0x20, 0x02, 0x7c, 0x21, 0x05, // ret = a + b
                0x20, 0x03, 0x41, ...getSleb(64), 0x46, 0x0d, 0x04, // if sp == 64 -> br $done
                0x20, 0x03, 0x41, ...getSleb(32), 0x6b, 0x22, 0x03, // sp -= 32
                0x28, 0x02, 0x00, 0x21, 0x04, // tag = mem32[sp]
                0x0c, 0x03, // br $dispatch
              0x05,
                // push frame (1, depth-1, a, b+1)
                0x20, 0x03, 0x41, 0x01, 0x36, 0x02, 0x00,
                0x20, 0x03, 0x20, 0x00, 0x42, 0x01, 0x7d, 0x37, 0x03, 0x08,
                0x20, 0x03, 0x20, 0x01, 0x37, 0x03, 0x10,
                0x20, 0x03, 0x20, 0x02, 0x42, 0x01, 0x7c, 0x37, 0x03, 0x18,
                0x20, 0x03, 0x41, ...getSleb(32), 0x6a, 0x21, 0x03,
                0x20, 0x00, 0x42, 0x01, 0x7d, 0x21, 0x00, // depth -= 1
                0x20, 0x01, 0x42, 0x01, 0x7c, 0x21, 0x01, // a += 1
                0x41, 0x00, 0x21, 0x04, // tag = 0
                0x0c, 0x03, // br $dispatch
              0x0b,
            0x0b, // end $after_left
            0x20, 0x03, 0x29, 0x03, 0x08, 0x21, 0x00, // depth = mem64[sp+8]
            0x20, 0x03, 0x29, 0x03, 0x10, 0x21, 0x01, // a = mem64[sp+16]
            0x20, 0x03, 0x29, 0x03, 0x18, 0x21, 0x02, // b = mem64[sp+24]
            0x20, 0x03, 0x41, 0x02, 0x36, 0x02, 0x00, // mem32[sp] = 2 (after_right)
            0x20, 0x03, 0x20, 0x05, 0x37, 0x03, 0x08, // mem64[sp+8] = ret
            0x20, 0x03, 0x41, ...getSleb(32), 0x6a, 0x21, 0x03, // sp += 32
            0x41, 0x00, 0x21, 0x04, // tag = 0
            0x0c, 0x01, // br $dispatch
          0x0b, // end $after_right
          0x20, 0x03, 0x29, 0x03, 0x08, 0x20, 0x05, 0x7c, 0x21, 0x05, // ret = mem64[sp+8] + ret
          0x20, 0x03, 0x41, ...getSleb(64), 0x46, 0x0d, 0x01, // if sp == 64 -> br $done
          0x20, 0x03, 0x41, ...getSleb(32), 0x6b, 0x22, 0x03, // sp -= 32
          0x28, 0x02, 0x00, 0x21, 0x04, // tag = mem32[sp]
          0x0c, 0x00, // br $dispatch
        0x0b, // end $dispatch
      0x0b, // end $done
      0x20, 0x05,
    ],
  );

  // func 5: bench_bump_stack_loop(rounds)
  const benchBumpBody = getFuncBody(
    [
      [1, [I32]], // 1: i
      [1, [I64]], // 2: acc
    ],
    [
      0x03, VOID,
        0x20, 0x01, 0x20, 0x00, 0x49,
        0x04, VOID,
          0x20, 0x02, 0x42, 0x12, 0x20, 0x01, 0xad, 0x42, 0x03, 0x10, 0x04, 0x7c, 0x21, 0x02,
          0x20, 0x01, 0x41, 0x01, 0x6a, 0x21, 0x01,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x02,
    ],
  );

  return getModule([
    types,
    funcs,
    getMemorySection(1024),
    globals,
    exportsSec,
    getSection(10, getVec([evalValBody, evalHeapBody, benchValBody, benchHeapBody, evalBumpBody, benchBumpBody])),
  ]);
};

// --- Exp 4: Dispatch (call_ref vs call_indirect vs br_table vs return_call_ref) ---

const getDispatchModule = (): Uint8Array<ArrayBuffer> => {
  // 16 distinct leaf handlers (indices 0..15) of type 0: (i64)->i64
  // 16 tail handlers (indices 16..31) of type 1: (i32, i64)->i64
  // drivers: 32=bench_call_ref, 33=bench_call_indirect, 34=bench_br_table, 35=bench_return_call_ref
  const types = getSection(
    1,
    getVec([
      getFuncType([I64], [I64]),
      getFuncType([I32, I64], [I64]),
      getFuncType([I32], [I64]),
    ]),
  );
  const funcTypeIndices = [
    ...Array.from({ length: 16 }, () => [0]),
    ...Array.from({ length: 16 }, () => [1]),
    [2],
    [2],
    [2],
    [2],
  ];
  const funcs = getSection(3, getVec(funcTypeIndices));
  // Table 0: 16 x (ref null 0) for call_ref & call_indirect; Table 1: 16 x (ref null 1) for return_call_ref
  const tables = getSection(
    4,
    getVec([
      [REF_NULL, 0x00, 0x00, ...getUleb(16)],
      [REF_NULL, 0x01, 0x00, ...getUleb(16)],
    ]),
  );
  // Active elem segments filling table 0 (funcs 0..15) and table 1 (funcs 16..31)
  const elems = getSection(
    9,
    getVec([
      // seg 0: active table 0, offset 0, ref null 0, exprs
      [
        0x06, 0x00, 0x41, 0x00, 0x0b, REF_NULL, 0x00,
        ...getVec(Array.from({ length: 16 }, (_, k) => [0xd2, ...getUleb(k), 0x0b])),
      ],
      // seg 1: active table 1, offset 0, ref null 1, exprs
      [
        0x06, 0x01, 0x41, 0x00, 0x0b, REF_NULL, 0x01,
        ...getVec(Array.from({ length: 16 }, (_, k) => [0xd2, ...getUleb(16 + k), 0x0b])),
      ],
    ]),
  );
  const exportsSec = getExportSection([
    ["bench_call_ref", 0x00, 32],
    ["bench_call_indirect", 0x00, 33],
    ["bench_br_table", 0x00, 34],
    ["bench_return_call_ref", 0x00, 35],
  ]);

  const leafBodies = Array.from({ length: 16 }, (_, k) =>
    getFuncBody([], [0x20, 0x00, 0x42, ...getSleb64(BigInt(k * 2 + 1)), 0x7c, 0x42, ...getSleb64(BigInt(k + 3)), 0x85]),
  );

  const tailBodies = Array.from({ length: 16 }, (_, k) =>
    getFuncBody(
      [[1, [I64]]], // 2: nextAcc
      [
        0x20, 0x01, 0x42, ...getSleb64(BigInt(k * 2 + 1)), 0x7c, 0x42, ...getSleb64(BigInt(k + 3)), 0x85, 0x21, 0x02,
        0x20, 0x00, 0x45,
        0x04, I64,
          0x20, 0x02,
        0x05,
          0x20, 0x00, 0x41, 0x01, 0x6b,
          0x20, 0x02,
          0x20, 0x02, 0xa7, 0x41, 0x0f, 0x71, 0x25, 0x01,
          0x15, 0x01, // return_call_ref 1
        0x0b,
      ],
    ),
  );

  const makeLoopDriver = (dispatchCode: readonly number[]): readonly number[] =>
    getFuncBody(
      [
        [1, [I32]], // 1: i
        [1, [I64]], // 2: acc
      ],
      [
        0x03, VOID,
          0x20, 0x01, 0x20, 0x00, 0x49,
          0x04, VOID,
            ...dispatchCode,
            0x20, 0x01, 0x41, 0x01, 0x6a, 0x21, 0x01,
            0x0c, 0x01,
          0x0b,
        0x0b,
        0x20, 0x02,
      ],
    );

  const benchCallRef = makeLoopDriver([
    0x20, 0x02,
    0x20, 0x02, 0xa7, 0x41, 0x0f, 0x71, 0x25, 0x00,
    0x14, 0x00, // call_ref 0
    0x21, 0x02,
  ]);

  const benchCallIndirect = makeLoopDriver([
    0x20, 0x02,
    0x20, 0x02, 0xa7, 0x41, 0x0f, 0x71,
    0x11, 0x00, 0x00, // call_indirect type 0 table 0
    0x21, 0x02,
  ]);

  // Nested 16-block br_table dispatch
  const brTableCode = [
    0x02, VOID, // outer done block (depth 17 from inner)
    ...Array.from({ length: 16 }, () => [0x02, VOID]).flat(),
    0x20, 0x02, 0xa7, 0x41, 0x0f, 0x71,
    0x0e, ...getUleb(15), ...Array.from({ length: 16 }, (_, k) => k),
    ...Array.from({ length: 16 }, (_, k) => [
      0x0b,
      0x20, 0x02, 0x42, ...getSleb64(BigInt(k * 2 + 1)), 0x7c, 0x42, ...getSleb64(BigInt(k + 3)), 0x85, 0x21, 0x02,
      0x0c, ...getUleb(15 - k),
    ]).flat(),
    0x0b,
  ];
  const benchBrTable = makeLoopDriver(brTableCode);

  const benchReturnCallRef = getFuncBody(
    [],
    [
      0x20, 0x00,
      0x42, 0x00,
      0x41, 0x00, 0x25, 0x01,
      0x15, 0x01,
    ],
  );

  return getModule([
    types,
    funcs,
    tables,
    exportsSec,
    elems,
    getSection(10, getVec([...leafBodies, ...tailBodies, benchCallRef, benchCallIndirect, benchBrTable, benchReturnCallRef])),
  ]);
};

// --- Exp 5: SIMD vs Scalar (Equality + Hashing) + Incremental Link + Session Turn ABI ---

const getSimdAndSessionModule = (): Uint8Array<ArrayBuffer> => {
  const types = getSection(
    1,
    getVec([
      getFuncType([I32, I32, I32], [I32]), // 0: eq(a, b, len) -> i32
      getFuncType([I32, I32], [I64]), // 1: hash(ptr, len) -> i64
      getFuncType([I32, I32, I32], [I32]), // 2: patch_units(src, dst, count) -> i32
      getFuncType([I32], [I32]), // 3: alloc(len) -> ptr
      getFuncType([I32, I32], [I32]), // 4: run(ptr, len) -> status (3 = effect)
    ]),
  );
  const funcs = getSection(3, getVec([[0], [0], [0], [1], [1], [1], [2], [3], [4]]));
  const exportsSec = getExportSection([
    ["memory", 0x02, 0],
    ["eq_simd", 0x00, 0],
    ["eq_i64", 0x00, 1],
    ["eq_byte", 0x00, 2],
    ["hash_simd", 0x00, 3],
    ["hash_i64", 0x00, 4],
    ["hash_byte", 0x00, 5],
    ["patch_units", 0x00, 6],
    ["alloc", 0x00, 7],
    ["run", 0x00, 8],
  ]);

  // func 0: eq_simd(a, b, len)
  const eqSimd = getFuncBody(
    [[1, [I32]]], // 3: i
    [
      0x03, VOID,
        0x20, 0x03, 0x20, 0x02, 0x49,
        0x04, VOID,
          0x20, 0x00, 0x20, 0x03, 0x6a, 0xfd, 0x00, 0x04, 0x00,
          0x20, 0x01, 0x20, 0x03, 0x6a, 0xfd, 0x00, 0x04, 0x00,
          0xfd, 0x23, // i8x16.eq
          0xfd, 0x63, // i8x16.all_true
          0x45,
          0x04, VOID, 0x41, 0x00, 0x0f, 0x0b,
          0x20, 0x03, 0x41, 0x10, 0x6a, 0x21, 0x03,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x41, 0x01,
    ],
  );

  // func 1: eq_i64(a, b, len)
  const eqI64 = getFuncBody(
    [[1, [I32]]],
    [
      0x03, VOID,
        0x20, 0x03, 0x20, 0x02, 0x49,
        0x04, VOID,
          0x20, 0x00, 0x20, 0x03, 0x6a, 0x29, 0x03, 0x00,
          0x20, 0x01, 0x20, 0x03, 0x6a, 0x29, 0x03, 0x00,
          0x52,
          0x04, VOID, 0x41, 0x00, 0x0f, 0x0b,
          0x20, 0x03, 0x41, 0x08, 0x6a, 0x21, 0x03,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x41, 0x01,
    ],
  );

  // func 2: eq_byte(a, b, len)
  const eqByte = getFuncBody(
    [[1, [I32]]],
    [
      0x03, VOID,
        0x20, 0x03, 0x20, 0x02, 0x49,
        0x04, VOID,
          0x20, 0x00, 0x20, 0x03, 0x6a, 0x2d, 0x00, 0x00,
          0x20, 0x01, 0x20, 0x03, 0x6a, 0x2d, 0x00, 0x00,
          0x47,
          0x04, VOID, 0x41, 0x00, 0x0f, 0x0b,
          0x20, 0x03, 0x41, 0x01, 0x6a, 0x21, 0x03,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x41, 0x01,
    ],
  );

  // func 3: hash_simd(ptr, len) -> i64
  const hashSimd = getFuncBody(
    [
      [1, [I32]], // 2: i
      [2, [V128]], // 3: acc, 4: mul
    ],
    [
      0x42, ...getSleb64(0x9e3779b97f4a7c15n), 0xfd, 0x12, 0x21, 0x04,
      0x42, ...getSleb64(0x517cc1b727220a95n), 0xfd, 0x12, 0x21, 0x03,
      0x03, VOID,
        0x20, 0x02, 0x20, 0x01, 0x49,
        0x04, VOID,
          0x20, 0x03,
          0x20, 0x00, 0x20, 0x02, 0x6a, 0xfd, 0x00, 0x04, 0x00,
          0xfd, 0x51, // v128.xor
          0x20, 0x04,
          0xfd, 0xd5, 0x01, // i64x2.mul
          0x21, 0x03,
          0x20, 0x02, 0x41, 0x10, 0x6a, 0x21, 0x02,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x03, 0xfd, 0x1d, 0x00,
      0x20, 0x03, 0xfd, 0x1d, 0x01,
      0x85,
    ],
  );

  // func 4: hash_i64(ptr, len) -> i64
  const hashI64 = getFuncBody(
    [
      [1, [I32]], // 2: i
      [1, [I64]], // 3: acc
    ],
    [
      0x42, ...getSleb64(0x517cc1b727220a95n), 0x21, 0x03,
      0x03, VOID,
        0x20, 0x02, 0x20, 0x01, 0x49,
        0x04, VOID,
          0x20, 0x03,
          0x20, 0x00, 0x20, 0x02, 0x6a, 0x29, 0x03, 0x00,
          0x85,
          0x42, ...getSleb64(0x9e3779b97f4a7c15n),
          0x7e,
          0x21, 0x03,
          0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x03,
    ],
  );

  // func 5: hash_byte(ptr, len) -> i64
  const hashByte = getFuncBody(
    [
      [1, [I32]], // 2: i
      [1, [I64]], // 3: acc
    ],
    [
      0x42, ...getSleb64(0x517cc1b727220a95n), 0x21, 0x03,
      0x03, VOID,
        0x20, 0x02, 0x20, 0x01, 0x49,
        0x04, VOID,
          0x20, 0x03,
          0x20, 0x00, 0x20, 0x02, 0x6a, 0x2d, 0x00, 0x00, 0xad,
          0x85,
          0x42, ...getSleb64(0x9e3779b97f4a7c15n),
          0x7e,
          0x21, 0x03,
          0x20, 0x02, 0x41, 0x01, 0x6a, 0x21, 0x02,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x03,
    ],
  );

  // func 6: patch_units(src=0, dst=1, edits=2) -> copies 1MB base module + patches `edits` 200B units
  const patchUnits = getFuncBody(
    [[1, [I32]]], // 3: i
    [
      // copy 1MB base module once
      0x20, 0x01, 0x20, 0x00, 0x41, ...getSleb(1048576), 0xfc, 0x0a, 0x00, 0x00,
      0x03, VOID,
        0x20, 0x03, 0x20, 0x02, 0x49,
        0x04, VOID,
          0x20, 0x01, 0x20, 0x03, 0x41, ...getSleb(16384), 0x6c, 0x6a,
          0x20, 0x00, 0x20, 0x03, 0x41, ...getSleb(256), 0x6c, 0x6a,
          0x41, ...getSleb(200),
          0xfc, 0x0a, 0x00, 0x00,
          0x20, 0x03, 0x41, 0x01, 0x6a, 0x21, 0x03,
          0x0c, 0x01,
        0x0b,
      0x0b,
      0x20, 0x01, 0x28, 0x02, 0x00,
    ],
  );

  // func 7: alloc(len) -> 1024 (fixed scratch buffer for session turn test)
  const allocBody = getFuncBody([], [0x41, ...getSleb(1024)]);

  // func 8: run(ptr, len) -> writes (ptr, len) to mem[0..8], returns status 3 (effect)
  const runBody = getFuncBody(
    [],
    [
      0x41, 0x00, 0x20, 0x00, 0x36, 0x02, 0x00,
      0x41, 0x04, 0x20, 0x01, 0x36, 0x02, 0x00,
      0x41, 0x03,
    ],
  );

  return getModule([
    types,
    funcs,
    getMemorySection(64), // 4MB
    exportsSec,
    getSection(10, getVec([eqSimd, eqI64, eqByte, hashSimd, hashI64, hashByte, patchUnits, allocBody, runBody])),
  ]);
};

const runAll = (): readonly BenchRow[] => {
  // Exp 1: Binary tree (depth 17 -> 262,143 nodes) x 40 passes = 10.5M node rewrites
  const linTree = getInstance(getLinearTreeModule());
  const gcTree = getInstance(getGcTreeModule());
  const linReuse = linTree.run_reuse as (d: number, p: number) => bigint;
  const linAlloc = linTree.run_alloc as (d: number, p: number) => bigint;
  const gcRun = gcTree.run_gc as (d: number, p: number) => bigint;

  // Exp 2: Persistent 16-way radix trie (100k updates)
  const linTrie = getInstance(getLinearTrieModule()).bench_linear_trie as (n: number) => bigint;
  const gcTrie = getInstance(getGcTrieModule()).bench_gc_trie as (n: number) => bigint;

  // Exp 3: Calling convention (depth 18 -> 524,287 calls x 8 rounds = 4.2M calls)
  const cc = getInstance(getCallConvModule());
  const ccVal = cc.bench_value_args as (r: number) => bigint;
  const ccHeap = cc.bench_heap_frames as (r: number) => bigint;
  const ccBump = cc.bench_bump_stack_loop as (r: number) => bigint;

  // Exp 4: Dispatch (10M dispatches across 16 targets)
  const disp = getInstance(getDispatchModule());
  const dCallRef = disp.bench_call_ref as (n: number) => bigint;
  const dCallInd = disp.bench_call_indirect as (n: number) => bigint;
  const dBrTable = disp.bench_br_table as (n: number) => bigint;
  const dTailRef = disp.bench_return_call_ref as (n: number) => bigint;

  // Exp 5: SIMD vs Scalar + Incremental Link + Session Turn ABI
  const simd = getInstance(getSimdAndSessionModule());
  const mem = new Uint8Array((simd.memory as WebAssembly.Memory).buffer);
  mem.fill(42, 65536, 65536 + 65536);
  mem.fill(42, 131072, 131072 + 65536);
  const eqSimd = simd.eq_simd as (a: number, b: number, n: number) => number;
  const eqI64 = simd.eq_i64 as (a: number, b: number, n: number) => number;
  const eqByte = simd.eq_byte as (a: number, b: number, n: number) => number;
  const hashSimd = simd.hash_simd as (p: number, n: number) => bigint;
  const hashI64 = simd.hash_i64 as (p: number, n: number) => bigint;
  const hashByte = simd.hash_byte as (p: number, n: number) => bigint;
  const patchUnits = simd.patch_units as (s: number, d: number, e: number) => number;
  const alloc = simd.alloc as (n: number) => number;
  const runTurn = simd.run as (p: number, n: number) => number;

  const runLoop = (iters: number, step: () => bigint): bigint =>
    Array.from({ length: iters }).reduce<bigint>((acc) => acc + step(), 0n);

  const runSessionTurns = (turns: number): bigint => {
    const payload = new Uint8Array(64).fill(7);
    const view = new DataView((simd.memory as WebAssembly.Memory).buffer);
    return Array.from({ length: turns }).reduce<bigint>((acc) => {
      const ptr = alloc(64) >>> 0;
      mem.set(payload, ptr);
      const status = runTurn(ptr, 64) >>> 0;
      const outLen = view.getUint32(4, true);
      return acc + BigInt(status + outLen);
    }, 0n);
  };

  const cases: readonly (readonly [string, string, () => bigint])[] = [
    ["1.BatchTree(10.5M rewrites)", "linear_rc_reuse", () => linReuse(17, 40)],
    ["1.BatchTree(10.5M rewrites)", "linear_alloc_free", () => linAlloc(17, 40)],
    ["1.BatchTree(10.5M rewrites)", "wasm_gc_struct", () => gcRun(17, 40)],
    ["2.SessionTrie(100k updates)", "linear_rc_reuse", () => linTrie(100_000)],
    ["2.SessionTrie(100k updates)", "wasm_gc_array", () => gcTrie(100_000)],
    ["3.CallConv(4.2M calls)", "value_args_i64", () => ccVal(8)],
    ["3.CallConv(4.2M calls)", "br_table_bump_stack", () => ccBump(8)],
    ["3.CallConv(4.2M calls)", "heap_frame_copy", () => ccHeap(8)],
    ["4.Dispatch(10M calls)", "br_table_loop", () => dBrTable(10_000_000)],
    ["4.Dispatch(10M calls)", "call_ref", () => dCallRef(10_000_000)],
    ["4.Dispatch(10M calls)", "call_indirect", () => dCallInd(10_000_000)],
    ["4.Dispatch(10M calls)", "return_call_ref", () => dTailRef(10_000_000)],
    ["5A.ByteEq(640MB)", "v128_simd", () => runLoop(10_000, () => BigInt(eqSimd(65536, 131072, 65536)))],
    ["5A.ByteEq(640MB)", "i64_scalar", () => runLoop(10_000, () => BigInt(eqI64(65536, 131072, 65536)))],
    ["5A.ByteEq(640MB)", "byte_loop", () => runLoop(10_000, () => BigInt(eqByte(65536, 131072, 65536)))],
    ["5B.Hash(640MB)", "v128_simd", () => runLoop(10_000, () => hashSimd(65536, 65536))],
    ["5B.Hash(640MB)", "i64_scalar", () => runLoop(10_000, () => hashI64(65536, 65536))],
    ["5B.Hash(640MB)", "byte_loop", () => runLoop(10_000, () => hashByte(65536, 65536))],
    ["5C.SessionLink(1k x 1MB+50)", "memory_copy_patch", () => runLoop(1_000, () => BigInt(patchUnits(65536, 1_572_864, 50)))],
    ["5D.SessionABI(200k turns)", "alloc_run_status3", () => runSessionTurns(200_000)],
  ];

  return cases.map(([group, variant, fn]) => {
    const res = getStats(fn);
    return { group, variant, ...res };
  });
};

// side effects

const runtime = typeof Bun !== "undefined" ? `Bun ${Bun.version} (JSC)` : `Node ${process.version} (V8)`;
console.log(`\n=== Step 5 Dual-Workload Runtime Bake-Off (7 runs, 3 warmups): ${runtime} ===`);
const rows = runAll();
for (const row of rows) {
  console.log(
    `${row.group.padEnd(28)} | ${row.variant.padEnd(18)} | med ${row.medianMs.toFixed(2).padStart(7)} ms (min ${row.minMs.toFixed(2).padStart(6)}, max ${row.maxMs.toFixed(2).padStart(6)}, spread ${row.spreadPct.toFixed(0).padStart(3)}%) | chk ${row.checksum}`,
  );
}
