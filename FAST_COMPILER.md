# Fast compiler plan

The goal is fast compilation at scale under the [existing four laws](src/Compiler/spec.bend). Prioritize edit-to-result latency and throughput. Clean self-compilation is a secondary benchmark. The measurements below cover retrieval and one closed term shape. The compiler’s own Book takes the general path.

## Compile a serialized Book

Run `bun run compile INPUT.book OUTPUT.wasm` to execute `src/main.wasm` once. Supply the binary Book produced by [Write.lean](src/Book/scripts/Write.lean). A text `.bendtt` is input to the writer.

Add `--profile` before the input to sample the same invocation under Bun. The host writes the compiled output, `OUTPUT.wasm.flamegraph.html` and `OUTPUT.wasm.cpuprofile`. Repeated profiles get numbered suffixes. The interactive chart shows CPU samples under the module’s run function. The raw profile includes host setup. Both exclude frontend and Book writing time. Helper names follow the current compiler’s function order. Other frames retain Wasm indices.

Without the flag the host skips the profiler import and the sampling process. No counters, hooks or profiling branches are added to the compiler or its emitted module. Measure throughput without profiling.

### Ordinary optimization fuel

Run `bun run compile --fuel 32 INPUT.book OUTPUT.wasm`. Add `--profile` to sample that same request. The optional budget ranges from 0 through 255. The host uses byte 1 of the opening `0b 00` token in memory. The reader ignores that payload. Without the flag the host preserves the input byte, which is zero for canonical Books.

The [probe](src/Compiler/Fast/Nil/impl.bend) checks the head for free. Each unit lets it move past one unrelated definition. It stops at the first `main` even if another definition with that name could be specialized. A literal empty-list result can bypass general code generation. An unsupported body or an exhausted search uses the entire original Book. This bounds optional discovery work only. Decoding, reference compilation and execution have separate costs.

[The reader proof](src/Book/Read.lean) shows that every budget decodes to the same Book. [The evaluation proof](src/Compiler/Fast/Nil/eval.bend) preserves the visible binding at each step. [trusted_fueled_service](src/Joining/Unified.lean) proves all four compiler guarantees on the emitted module for every budget. Different budgets can produce different correct binaries.

Run `bun tools/fast-compiler/fuel.ts empty.book echo.book` to check the depth boundary, duplicates, misses, output behavior and timing. With 32 helper definitions before `main`, the median of 11 warm runs for empty output fell from 64.62 ms at fuel 0 to 0.562 ms at fuel 32 (115×). For echo, which cannot use this specialization, the same comparison was 67.21 ms versus 68.17 ms. These local timings include input and output copies.

## Building and checking one module

Run `bun run selfhost WORK`. The [build](src/selfhost.ts) publishes only `src/main.wasm`. It has no imports and exports memory, alloc and run. Both commands below use the same binary.

1. Export [main.bend](src/main.bend). The [bootstrap script](src/Joining/scripts/SelfHost.lean) checks the entire Book, the required definitions and four compiler laws, all three routes, the deployment laws and the session replay specification.
2. The interpreter runs this same checked Book on `self.request`, byte 0xfe followed by its own pruned serialization. This internal build route compiles the service and installs the packed entry in Bend. Ordinary compilation of the unprefixed Book produces the service without that specialization.
3. The candidate runs on the same `self.request`. Publication requires byte-for-byte equality with the interpreter output. No external linker touches the binary.

[Unified](src/Joining/Unified.lean) proves the four compiler guarantees for ordinary outputs on pruned Books and relates session results to fresh replay. [Trusted](src/Joining/Trusted.lean) shares one proof across compiler bodies and entrypoints. The original statements keep their frozen snapshot. The current build pins the [current compile body](src/Joining/Generated/Current.lean) and checks the same law types. [SessionSpec](src/Joining/SessionSpec.lean) additionally pins the [decoder and replay definitions](src/Joining/Generated/Session.lean).

The [packed entry](src/Compiler/Fast/Entry/link.bend) recognizes the serialized empty program directly in Wasm memory, allowing unused token padding to vary. A hit writes the 154-byte module into the input span. Other shapes continue to the normal dispatcher. The deployment proofs cover the result, termination with sufficient fuel, memory and Wasm subset membership. [Unified](src/Joining/Unified.lean) connects those proofs to the self-build and the ordinary and session routes.

The [edit reducer](src/Compiler/Fast/Optimize/spec.bend) separately guarantees lookup preservation at every budget and stability after a full pass. The ordinary compiler ABI accepts a complete Book per invocation. The session ABI publishes multiple revisions in one call.

## Incremental compilations

`bun run incremental INPUT.session OUTPUT.frames` passes the session to the same compiler. Add `--profile` before the input to sample the whole session. The host prepends one byte, 0xff, to the file payload. Direct ABI users must prepend it themselves. Serialized Books from the writer begin with 0x0b and go directly to ordinary compilation.

Use [session.ts](tools/fast-compiler/session.ts) to pack a base Book and ordered batches. The transport code does no name resolution, merging or compilation.

```ts
const input = encodeSession(initialBook, [
  { fuel: 0, edits: [] },
  { fuel: 16, edits: [{ kind: "replace", definition: newMainBook }] },
]);
await Bun.write("input.session", input);
// After running bun run incremental input.session output.frames
const [before, after] = decodeSession(Buffer.from(await Bun.file("output.frames").arrayBuffer()), 2);
```

Each edit carries a serialized singleton Book. Insert shadows the old binding, replace changes the first match, and delete reads only the definition name and reveals the next binding. Replace and delete on absent names do nothing. Each batch publishes one complete Wasm module. Within a batch, intermediate states are private. Fuel is an unsigned byte per batch. Each reduction step consumes one edit. On exhaustion the remaining edits still apply in order. A budget at least as large as the batch reaches a fixed point. This budget only controls edit reduction.

The wire format puts small updates first and the unmodified Book last. Each batch begins with its fuel byte. Opcodes 1, 2 and 3 are insert, replace and delete. Each operand ends with the reserved pair `ff 00` on a token boundary. Opcode 0 starts another batch, and 4 ends the final batch and begins the base Book. On malformed input the Bend decoder returns no frames. Each output is a little-endian u32 length and that many Wasm bytes. Check the expected frame count.

The [demand index](src/Compiler/Fast/Session/demand.bend) specializes the exact-name projection of the general index to the only name needed for the first fast case. It shares the original list suffix at the first main, skips unrelated writes, pushes shadowing bindings and resumes the scan on deletion. [Journal](src/Compiler/Fast/Session/journal.bend) records pending writes newest first. Replacements take constant time in that journal, independent of the definition's position. A possible head deletion can force replay. On a miss the compiler materializes the ordered Book, generates the ordinary module and checkpoints that Book. Replaying many unrelated deep replacements can still be expensive.

[Equivalence](src/Compiler/Fast/Session/proof.bend) compares every emitted frame with folding the original edits and invoking the existing compiler on each full decoded revision. This is the decoded, in-size branch of Compiler.compile. Callers should keep each serialized revision below 2²⁶ bytes. The proof starts at the shared session decoder. A session retains its index within one invocation. Separate invocations do not yet share a root, and the current implementation buffers the trace and its framed outputs. A daemon will need a persistent ABI before it can stream individual edits without resending the base.

### Measuring incremental work

Run `bun tools/fast-compiler/incremental.ts empty.book echo.book 8192 512` with the serialized [empty](src/Compiler/tests/progs/empty.bend) and [echo](src/Compiler/tests/progs/echo.bend) programs. One resident Bun 1.4.5 instance handles all requests. Times include allocation, input and output copies, decoding, edits, compilation and framing. They exclude fixture construction, validation of the resulting bytes and module instantiation.

- With 8,192 unused helpers and a leading empty-output main, 512 helper replacements took 124.51 ms for the whole session including the base Book. Fresh compilation of all snapshots took 32.77 s. All bytes matched. The 263× gain applies to edits that leave the emitted program unchanged. The initial Book was 211,404 bytes and the complete request was 227,056 bytes.
- A burst of 32 replacements followed by changing main to echo took 125.74, 125.87 and 115.14 ms at fuel 0, 8 and 255. The output was identical.
- Eight mixed revisions including shadowing, deletion and changes to main took 188.19 ms fresh and 236.94 ms incremental. Echo still requires full code generation and the session frames each module.

The next fast case is identity (`main(i) = i`). A direct Wasm module can return the original input span. The proof needs to cover exact argument evaluation, the exported ABI, allocator bounds, fuel and the original four compiler laws. Use alternating identity and empty revisions as the first changing-output performance test.

## Ordinary compilation

Run `bun tools/fast-compiler/entry.ts ORIGINAL.wasm DIRECT.wasm src/main.wasm empty.book echo.book` with the original compiler, the previous direct single-module build and the current release. The harness rotates order, discards three warmups and reports 21-sample medians including allocation and copies. It checks mutations, reused instances and output bytes against the direct build.

| Workload | Original | Direct | Packed |
|---|---:|---:|---:|
| Empty, fresh instance | 58.89 ms | 1.38 ms | 1.49 ms |
| Empty, resident batch per call | 56.84 ms | 219.40 µs | 0.262 µs |
| Echo, resident | 57.89 ms | 63.52 ms | 59.85 ms |

The resident empty case is about 838× faster than the previous direct build. A separate run with 32,768 calls per batch on both specialized binaries measured 0.260 µs for the earlier linked prototype and 0.263 µs for the packed build. This gain depends on recognizing that exact program shape. A fresh instance still costs more than the direct build and echo still pays for general code generation.

## Current boundary

[Compiler.compile](src/Compiler/impl.bend) keeps the byte ABI, size handling and [Book decoder](src/Book/impl.bend). The compiler consumes an already serialized Book. No new source parser is needed.

1. Keep the existing halt cases for oversized and unreadable inputs.
2. For a small decoded Book, try [Fast.probe](src/Compiler/Fast/impl.bend) once. Keep the ordered definitions available for fallback.
3. On Some, return the candidate bytes. On None, invoke Compiler.reference inside the miss branch. Bend evaluates arguments eagerly, so moving that call outside the branch would pay for both backends.
4. A daemon may eventually hold only an indexed snapshot and materialize the ordered Book on a miss. Account for both representations while they coexist. Decline before exhausting the resources needed for fallback.

The ordinary fast path accepts the first visible `main` within budget whose body ignores its input and returns the empty byte list. [Fast.choose](src/Compiler/Fast/proof.bend) lifts a property of the reference result and the obligation for a successful candidate through the dispatch. [Compiler/proof.bend](src/Compiler/proof.bend) instantiates it for each law. [State](src/Compiler/Fast/State/impl.bend) models immutable edits. [Vector](src/Compiler/Fast/Vector/impl.bend) provides U32 storage operations in the Wasm memory model. The retrieval code below is available to callers. The bounded probe follows the source list directly and never constructs an index.

## Data layout comes first

The pinned frontend separates Book.tlds and Book.order. The kernel separates Book.lib and Book.defs. Preserve that separation in the compiler. The first occurrence wins lookup. Order also matters for reconstruction and the kernel's use of Book.index. Physical placement can change freely when the logical sequence is retained.

Use columns where passes read one field across many definitions, small records where consumers need all fields, and immutable arenas for variable-size data. The pinned Base Array is a tree. Measure the generated memory operations before claiming contiguous storage.

| Data | Initial physical design | Purpose |
|---|---|---|
| Snapshot | Epoch, root handles for pages, order and bindings, optional entry handle | Publish one coherent version |
| DefId | Monotonic U32 slot, generation before any reuse | Keep identity stable over replacement and compaction |
| Definition page | 256 slots, eight U32 occupancy words, U32 columns for name, body, type, flags and revisions | A single column costs 1 KiB per page |
| Order | Chunked sequence of live DefIds with subtree counts, optional flat scan view | Local edits and ordered fallback |
| Names | Immutable byte slabs, offsets, lengths and full hashes | One spelling per NameId, exact collision checks |
| Bindings | Head DefId and revision per NameId, next-shadowed DefId per occurrence | Expose the previous winner on deletion |
| Terms | Per-body arenas, tag, quantity and operand indices, side pools for long operands | Replace or retire a body in one operation |
| Resolution | Dense NameId per reference site, optional cached target and binding revision | Avoid hashing on subsequent visits |
| Graphs | Edge ranges in a flat array, reverse edges and small edit deltas | Linear traversal and local invalidation |
| Control flow | Function-local BlockIds and ValueIds, contiguous instructions and operand ranges | Cheap scans and scratch storage |
| Facts | Bitsets for common predicates, sparse records for constants, shapes and escapes | Avoid a large record for every definition |
| Code | Immutable function and data chunks, symbolic relocations and dependency manifests | Reuse across changes in final layout |
| Scratch | Per-phase bump arena, marks, queue and temporary bitsets | Release whole phases together |

A physical scan skips empty occupancy words and visits live lanes. An ordered scan follows the sequence. For sparse data compare a dense list of live IDs against occupancy traversal. Keep source position, DefId, NameId, worklist position and final Wasm index independent.

### Owned packed storage

The vector model covers lookup including misses, replacement including out-of-range no-op, append or refusal at capacity, and relocation preserving the live prefix. The [lowering](src/Compiler/Fast/Vector/lowering.bend) describes four Wasm steps for a word read and five for a write under its stack convention. The write takes the value from local zero. [Recognition](src/Compiler/Fast/Vector/recognize.bend) identifies wrapper syntax. A real substitution also needs the meanings of its reachable helpers and argument representations.

1. Give each span a byte base, word length, capacity and owner. Check logical and physical bounds with widened arithmetic before narrowing base + (i << 2). The current exclusive-end representation conservatively excludes a span ending exactly at 2³².
2. Reserve disjoint space through the allocator. Charge the image, input, byte cache, stack, heap, scratch, copies and output to peak memory.
3. Mutate only a uniquely owned page. Copy a shared page before a write. Publish new roots after successful allocation and filling. Retain old pages until their final reader leaves.
4. Pre-size clean builds where counts are available. Compare geometric growth with chunks for edits. Relocation needs room for both spans. Refusal must leave the old snapshot usable.
5. Lower accesses, copies and scans once their calling convention, ownership, memory use and evaluation behavior are established. The current subset already has the word instructions. Expand it only with measured justification, updated semantics, encoding, decoding, documentation and target coverage.

## Retrieval and indexing

Use one observable contract for the index. For every starting Book, supported edit sequence and query, the answer agrees with Eval.Book.get on the edited ordered Book. That includes misses and duplicate names. A hash never establishes identity.

For example, in f₁, g, f₂ a replacement of f changes f₁. Deleting f then exposes f₂. Insert prepends. Replace and delete on a missing name preserve the Book. Keeping only the winner would lose the information needed for a later delete.

### Persistent prototype

Choose a power-of-two bucket count aiming for at least 1.5 slots per definition, minimum two and maximum 30 routing bits. Use checked capacity arithmetic for physical allocation. Mix Img.hash seeded with 5381 by XOR shifts right 16, left 7 and right 9. Route by the low bits directly. Keep the depth fixed within a snapshot lineage.

The prototype uses a sparse binary tree of typed buckets. Build from the tail by prepending to preserve each bucket's order. An edit path-copies one spine, applies the State edit to the target bucket and shares untouched subtrees. Compare complete names at the leaf. An adversarial bucket can still hold every definition.

The proof strategy projects the ordered Book onto the query bucket. State's apply_as_book connects the bucket edit to the ordered edit. A different route leaves the query bucket unchanged. The argument requires no hash quality assumption. Keep the original order independently. [Construction](src/Compiler/Fast/Index/impl.bend) reverses the input once and drains it with a tail-recursive loop. The old recursive fill overflowed the default JS stack on the 20,868-entry workload. An update reads and rewrites the bucket in a single tree descent. The temporary reverse list and per-query path allocations remain costs to measure.

### Interning and prepared reads

1. Build the [pool](src/Compiler/Fast/Names/impl.bend) with a byte budget. A fresh pool has its own zero-based memory model. Its [slots](src/Compiler/Fast/Slots/impl.bend) use four bytes per distinct name for mixed hashes. Typed trie entries hold exact spellings and dense IDs. The pool rounds the directory depth up to a whole number of two-bit trie levels. The four-byte figure excludes trie nodes, spelling storage and overhead of the memory model.
2. Pool.intern returns an ID and the next pool. Use the new pool for subsequent insertions. Repeated names reuse the same ID even at capacity. A new name at capacity returns None. Preserve the last successful pool and grow or decline the optimized path. IDs are local to an append-only lineage.
3. For one query use Index.get. For repeated queries resolve a spelling to an ID once. Pool.resolve reads the packed hash and matches the ID in its bucket. The current Pool.get still performs this reverse lookup and a separate definition lookup on every call.
4. [Binding.prepare](src/Compiler/Fast/Binding/impl.bend) does both lookups once. Share the returned binding within that snapshot. Binding.read takes the saved result directly. An invalid ID yields no binding. A valid ID with no visible definition yields an absent binding that can later become present.
5. After an edit use Binding.refresh against the new root before using an affected binding. Refresh reuses the spelling and hash and searches the new index. It handles shadow exposure, deletion and insertion after a miss. Callers still own invalidation and must retain the correct pool lineage. No daemon cache is required.

The [interning laws](src/Compiler/Fast/Names/spec.bend) cover ID reuse, stability through successful extensions and index lookup across edits. The [binding laws](src/Compiler/Fast/Binding/spec.bend) connect successful bulk pool construction and ID lookup to the ordered Book, even if the target Book differs from the dictionary source. Refresh agrees with fresh preparation.

Run `bun tools/fast-compiler/names.ts INPUT` on an emitted .bendtt Book or one UTF-8 spelling per line. This times the actual Bend routines via the pinned JS backend using small placeholder bodies. It reports construction, ID lookup, preparation, repeated reads and refresh separately. Include preparation and interning in comparisons. A single-pass workload may prefer direct lookup.

On Bun 1.4.5 the 20,868-name input took 71.64 µs per named lookup and 0.78 µs per prepared read (medians over seven samples). Pool construction, ID lookup and preparation together cost 193.69 µs per entry. With a common index, preparing every name breaks even at three reads per name on this input and four on the 966-name input. These are estimates for uniform reuse in JS. Measure actual reuse before preparing an entire Book.

### Handles across edits

[Dense.Snapshot](src/Compiler/Fast/Dense/impl.bend) uses a fixed dictionary that can be smaller than the target Book. Convert each demanded ID to a handle once. A read follows 32 bits in a persistent binary tree and takes the first definition from the shadow stack. No spelling, hash, pool lookup or manual binding refresh is needed on that path. An edit only updates the stack of the targeted ID and copies its path. Untracked names stay in the caller's ordered Book. If the working set expands, rebuild this view from that Book. Keep handles with the dictionary that issued them.

The [read law](src/Compiler/Fast/Dense/spec.bend) covers arbitrary target Books and edit sequences for an ID obtained from a successfully built dictionary. It includes misses, deletion exposing a previous definition, and hash collisions. The tree and handle lists are typed allocations. That proof applies to Dense. The packed replacement needs its own proof of the same read obligation.

### Independent packed index

[Packed](src/Compiler/Fast/Packed/impl.bend) starts with a single early-exit scan and remembers the answer, including absence. The second distinct query or first edit builds the index. This threshold is provisional. The caller can build immediately for a batch. A cold answer carries the definition directly. After promotion, rows address a caller-owned definition arena.

Construction counts and reverses the input, then interns and binds each definition in one pass from the end so the first spelling wins. The directory doubles using saved hashes. Each distinct spelling occupies one byte range with a cumulative end offset. A hash match still needs length and exact byte equality. Exhausting the 32-probe budget declines the operation. Only a completed search can report absence.

A handle is a four-byte offset into separate columns. Zero is reserved. Indexed queries can reserve handles for absent names. A later insertion updates the same slot. Keep handles within the issuing snapshot lineage. Replacing a visible row leaves spellings and links alone. Shadowed rows use a separate stack arena with recycled slots. Persistent updates preserve prior roots. Callers that cache derived results must still invalidate dependencies on a changed row.

The [packed laws](src/Compiler/Fast/Packed/spec.bend) cover cold lookup, exact spelling comparison, visible row edits, preservation of disjoint rows and the in-bounds single-instruction Wasm read and write. Connecting directory growth, interning and history to ordered Book lookup across arbitrary edits remains open. Keep the entry point on fallback.

Run `PACKED=1 bun tools/fast-compiler/wasm.ts src/main.wasm` to measure the self-hosted model. With 128 synthetic names the median single scan took 0.20 ms and the build with one lookup took 133 ms. Build with 64 reads took 138 ms and build with 64 replacements and reads took 150 ms. Peak observed module memory was 2 pages for scanning and 45 for the indexed cases. The byte model implements memory through a tree.

Run `bun tools/fast-compiler/packed.ts INPUT` with a BendTT file or one spelling per line. It times the model in JS and separately runs the emitted column operations in native Wasm linear memory. The native loop excludes construction, history and snapshot publication. On 20,868 distinct spellings, the permuted loop took 0.59 ns per read and 0.61 ns per write.

A separate unverified Clang/Wasm experiment used contiguous input bytes and offsets, preallocated columns, the same hash and exact comparisons, and a private mutable snapshot. Median warm times over 20,868 names were 0.61 ms to rebuild the index, 0.79 ms to resolve all spellings and 0.011 ms to replace all rows by handle. Logical index contents occupied 1,640,523 bytes excluding input, handles at use sites and unused capacity. These figures exclude decoding, allocation and publishing persistent snapshots.

### Native indexing

[Native](src/Compiler/Fast/Native/impl.bend) emits Wasm instructions in Bend. One writer owns a fixed-capacity region for a batch of edits. It borrows immutable input spans, so no second copy of the spelling bytes is required. The harness uses a second copy to measure lookup from a different address. The tree remains a specification.

Most compiler names share long prefixes. At eight bytes and above, the default hash samples three four-byte windows near the end. At four through seven bytes it mixes the first and last words. Shorter names use byte loads. Exact comparisons check four words at a time while more than 16 bytes remain, then individual words, with an overlapping final load ending exactly at the boundary. If a build exhausts the probe bound, discard the private index and rebuild using the complete spelling hash. Never change hash strategy on a live snapshot.

Use `bun tools/fast-compiler/native.ts INPUT` with the same inputs as packed.ts. The harness assembles the generated functions and measures the index separately from input staging, Wasm instantiation, proof checking and compilation. Use a fresh epoch after switching compiler versions because bucket placement changed.

The following timings predate the new hash and comparison loop. Warm values are medians of 15 samples after six warmups.

| Input | First build including retries | Warm reset and build | Resolve all spellings | Read shuffled handles | Reserved index |
|---|---:|---:|---:|---:|---:|
| 21,237 compiler names | 1.38 ms | 0.16 ms | 0.47 ms | 0.009 ms | 1 MiB |
| 1,000,000 synthetic names | 121 ms | 58.6 ms | 87.8 ms | 1.60 ms | 32 MiB |

The synthetic workload uses `User/FamilyFFFF/FunctionNNNNNN` with zero-padded decimal ordinal N and family N modulo 151. It exhausted the sampled probe budget. Warm figures use the successful strategy. Reserved index bytes exclude input, the prepared handle stream and benchmark storage.

In a separate interleaved comparison with the previous module, the new sampled hash completed the million-name build without retrying. Warm medians in nanoseconds per key follow. Each module used its first successful hash strategy. The compiler input had 21,487 names. These numbers exclude compilation and staging.

| Input | Operation | Previous | Current |
|---|---|---:|---:|
| Compiler | Build | 10.10 | 10.41 |
| Compiler | Hit | 21.33 | 18.81 |
| Compiler | Changed prefix | 14.81 | 15.14 |
| Synthetic million | Build | 60.73 | 15.59 |
| Synthetic million | Hit | 115.46 | 21.27 |
| Synthetic million | Changed prefix | 101.80 | 25.18 |

The [native laws](src/Compiler/Fast/Native/spec.bend) establish the two-load read, replacement and immediate visibility through another prepared reference to the same slot. The bounds and separation assumptions belong to the caller.

### Optional retrieval profiling

Run `bun tools/fast-compiler/flamegraph.ts INPUT OUTPUT.html` with Node on PATH. Choose a new output name. The tool produces a standalone, zoomable flamegraph and a raw `OUTPUT.html.cpuprofile` for DevTools. Both benchmark commands use the same Wasm assembler. Only the profiling command starts the Node sampler. It copies the staged input into a private instance and removes the temporary files on exit.

The chart counts V8 samples inside repeated retrieval cycles. Each cycle builds the index, looks up each name once, reads prepared sites, edits a subset and replaces rows. Frame width depends on that mix, engine inlining and the machine. The raw profile includes startup. Use the ordinary benchmark for timing. When the incremental parser exists, sample it under the same host and keep invalidation reasons in an optional host trace.

### Retrieval proof boundary

The [retrieval laws](src/Compiler/Fast/Retrieval/spec.bend) quantify over an immutable body arena, a starting order of arena entries, a sequence of inserts, replacements and deletes, and a query. The proof evaluates the generated lookup in the Wasm semantics. It checks that each live spelling owns its handle and consumes the corresponding row and shadow links in order. It also checks that the requested handle has no surplus binding. A failed probe cannot certify a miss.

For a certified image, the decoded native result agrees with ordered Book lookup. A prepared site with the right handle and bounds returns that result in two steps. A live replacement followed by a read through another site takes five steps and needs only the input certificate. The new definition must already have an arena row with the same spelling.

The list-based certificate audit can take quadratic work. It stays out of generated code. The [writer laws](src/Compiler/Fast/Writer/spec.bend) give a second route to the same lookup result without auditing the final image. Start with an empty row and history for the query. Insert the source entries in reverse order, then apply edits in order. Each batch must write the right words for its handle and leave every surviving history link untouched. A popped link can be reused immediately. Both the trace and the proof of separation exist only in the proof.

The [native edit proofs](src/Compiler/Fast/Writer/paths.bend) give the exact stores for each branch of the generated Wasm body, including the free list and the two refusal paths. They assume the branch conditions and memory bounds. The [geometry proof](src/Compiler/Fast/Writer/geometry.bend) establishes disjoint four-byte words for aligned offsets in the eight index columns at each supported stride. The [ownership proof](src/Compiler/Fast/Writer/ownership.bend) connects the free list to the edited live chain under the layout invariant. Re-establish these properties at each rebuild.

The [build proof](src/Compiler/Fast/Build/spec.bend) follows the generated reverse loop given execution evidence for each lookup and edit. The [site proof](src/Compiler/Fast/Build/sites.bend) shows that the stored handle survives later disjoint stores. The [lookup proof](src/Compiler/Fast/Lookup/proof.bend) connects a bounded comparison trace to full spelling equality or rejection on the physical collision chain. The [combined result](src/Compiler/Fast/Build/result.bend) reads the actual returned memory and agrees with ordered lookup under the call, preparation and per-batch layout conditions. A failed build cannot establish a miss.

[Probe execution](src/Compiler/Fast/Lookup/probe.bend) follows generated Wasm for both sampled and full hashes, arbitrary key lengths and chains up to the 32nd probe. [Preparation](src/Compiler/Fast/Lookup/ready.bend) derives the result from geometry and a successful status. Zero is an ordinary miss. A refusal or exhausted fuel never establishes absence. [Singleton chains](src/Compiler/Fast/Lookup/resident.bend) exclude refusal given a completed probe.

The [fresh-bucket build](src/Compiler/Fast/Build/physical.bend) follows sampled insertion through the generated calls. [Ownership](src/Compiler/Fast/Ownership/build.bend) establishes the directory and history chains for valid handles from zeroed storage, disjoint staging and bounded writes. [Four-byte lookup](src/Compiler/Fast/Ownership/four.bend) and [arbitrary-length lookup](src/Compiler/Fast/Ownership/span.bend) connect the resulting memory to ordered Book lookup. The latter derives bucket correspondence and spelling preservation from the staged input across the five hash paths. It requires readable memory including three bytes of address slack, sample offsets, valid rows, fresh buckets, branch guards and sufficient fuel. This proof does not cover collision-bearing insertion or rebuilding in full-hash mode. Keep those routes behind the general certificate until they have direct construction proofs.

Run `bun tools/fast-compiler/retrieve.ts INPUT.bendtt src/main.wasm` to benchmark fresh self-hosted scans against native indexing and measure staging and edits separately. On 21,940 compiler names, staging, building and querying every definition took 6.38 ms with separate key copies, 3.42 ms with bulk conversion and 3.19 ms with prepared UTF-8 and offsets. Reusing a private instance with packed input took 0.96 ms. A push, all reads and a pop took 574 µs resolving spellings again and 8.95 µs using prepared handles. These medians include neither source parsing nor term processing. The reused instance must have no live readers.

Run `bun tools/fast-compiler/wasm.ts src/main.wasm` for an isolated Wasm comparison that includes setup. The benchmark compiles the retrieval routines with the supplied binary and measures one repeated spelling. On Bun 1.4.5, with 128 definitions and 255 reads, the medians were 27.24 ms for repeated indexed spelling lookup, 40.63 ms for building the whole dense view and reading its handle, 9.62 ms for building the index and resolving once, and 0.48 ms for one early-exit scan followed by reuse. This favors resolving a single cold demand once. Measure many distinct demands and edits before setting a crossover. These results say nothing about whole-compiler speed.

### Layout measurements

Names came from branch revision 16ec43e7 before vector proofs. The full-Book runs use the declared names of all four opaque definitions. An earlier extraction counted the opaque keyword instead. In a simulation, insert distinct names in Book order into an empty table, wrap by masking and count the initial probe. Uncapped linear probing exposes the tail.

| Names | Slots | Raw low bits, mean / p99 / max probes | Mixed, mean / p99 / max probes |
|---|---:|---:|---:|
| 966 executable | 2,048 | 6.19 / 74 / 91 | 1.39 / 6 / 15 |
| 20,868 full Book | 32,768 | 4.05 / 66 / 276 | 1.86 / 11 / 50 |

A second simulation counted candidate comparisons for one hit per distinct spelling. The existing trie uses five four-way levels. Direct buckets skip probing. The third variant seeds a tag table before linking any bindings, stopping on zero, an equal hash or the 32nd probe. Freeze that table before routing. Colliding names share a bucket.

| Routing | Executable mean / p99 / max | Full Book mean / p99 / max |
|---|---:|---:|
| Existing 1,024 buckets | 2.08 / 11 / 14 | 11.45 / 30 / 54 |
| Mixed direct | 1.22 / 3 / 4 | 1.32 / 3 / 7 |
| Mixed with probing | 1.00 / 1 / 1 | ≈1.00 / 1 / 2 |

An isolated Wasm prototype compared flat U32 heads, next links, cached full hashes and packed spelling bytes. Both layouts linked occurrences backwards. Probing also seeded a separate tag array. Queries visited every key in shuffled order with a second copy of its spelling. The prehashed run excluded query hashing while retaining full equality on hash matches.

| Keys | Layout | Build ns/key | Hit ns/key | Prehashed hit ns/key |
|---|---|---:|---:|---:|
| 966 | Direct | 8.00 | 42.60 | 26.53 |
| 966 | Probing | 13.98 | 44.56 | 28.97 |
| 20,868 | Direct | 16.65 | 103.49 | 73.01 |
| 20,868 | Probing | 38.48 | 106.66 | 76.13 |

These are medians from a shared runner using Clang 22 targeting Wasm32 at -O3 and Node 24.24.0. Four warm-up batches preceded 21 measured batches of at least 160,000 operations each. Layout order alternated. Allocation and input preparation were outside the timing. Hit times overlap on the larger set. Construction cost and saving four bytes per slot favor direct routing. The actual Bend implementation needs separate timings including edits and misses.

### What to test next in Bend

A static walk of the 966-name sample found 12,272 reference sites but only 4,115 distinct caller and target pairs. This suggests sharing resolution within a body. It gives no runtime frequency information.

Two exploratory Wasm32 microbenchmarks (Clang, Node, outside the verified compiler) inform the next implementation. Treat these as design leads only. Neither includes snapshot publication or compilation.

- Store a dense U32 binding column indexed by NameId. Reading it across those sites took 0.31 ns/site versus 0.41 for a 24-byte row and 0.74 for packed 10-bit values. Embedding the binding directly took 0.28 but required patching many sites per edit. Updating one mutable column entry took 0.44 ns versus 7.37 for patching sites under uniform synthetic edits. Test copy-on-write page costs before choosing a page size.
- For cold spelling lookup, sample up to 128 evenly spaced names and score six pairs of four-byte windows by bucket collisions. Compare candidates exactly, using a full hash table for buckets above four entries. With specialized equality and construction included, this took 220 µs versus 266 for full hashing and word equality on the reference trace, and 1.08 ms versus 1.29 on one pass over the full Book. Short synthetic base-36 keys regressed from 210 to 270 µs. Keep a simple short-key path and measure the dispatch overhead. The sample can only affect cost, never equality.

### Resolve on first use

A second Wasm run compared two ways to read and sum U32 body handles. The first hashes a spelling, searches a direct bucket, checks equality and reads binding and body columns. The second streams previously recorded NameIds through those columns. Preparation writes the NameIds once. These warm loops exclude term traversal, decoding and invalidation.

| Keys | Name lookup and read | Resolve and store ID | Subsequent read by ID |
|---|---:|---:|---:|
| 966 | 39.05 ns | 40.19 ns | 0.58 ns |
| 20,868 | 103.11 ns | 102.37 ns | 0.97 ns |

In both samples the second traversal already repays resolution. Fuse the first lookup with the consumer and record the ID there. Avoid a mandatory separate pass for single-use sites. The binding column lets shadowing change a target without rewriting every reference site. Invalidate derived facts that relied on the old winner.

## Building and editing a snapshot

1. Count definitions and name bytes. Reserve columns once. Intern each spelling, comparing full bytes on hash matches. Write NameIds in source order. Walk backwards with a cursor to link shadowed definitions without growing the call stack.
2. Allocate a fresh DefId on insert. Preserve identity on same-name replacement and bump affected body or type revisions. Delete advances the binding head. Publish slot, order and binding roots together.
3. Track comparisons per hit and miss, maximum bucket length, dead space, bytes copied and retained pages. Compare rebuilding at a batch boundary with a small secondary table for new spellings. Rehash all live entries before switching roots. Preserve IDs through rebuilds.
4. Retire a lineage before IDs or revisions wrap. A daemon can reconstruct from the ordered Book. One-shot compilation can decline an optimization before committing resources.

### Entry point and reachability

Resolve Program.name.main() using first-binding lookup. Give the winner worklist position zero. The sampled executable Book places main at position 953 of 966, counting from one. A missing entry can decline the fast case. Inserting or deleting a shadowing definition of main invalidates the cached root and its reachable set.

The [bootstrap pruner](src/Book/Prune.lean) already follows body references from main and checks closure before dropping definitions. Expect little benefit from repeating that traversal on the pruned compiler. On ordinary Books, index names once and defer body analysis, specialization and emission until reachable. Reuse the pruning argument where applicable. Reachability alone cannot justify identical output bytes when layout or compilation budgets change.

### Optimization budget

The [edit reducer](src/Compiler/Fast/Optimize/impl.bend) spends one unit per consumed edit, including misses. Only unpublished atomic batches are eligible. Do not use it when observers need intermediate handles, revisions, notifications or allocation order. A zero budget shares the original batch. Exhaustion preserves the untouched suffix. With one unit per edit, the reduced stack reaches a fixed point in a single traversal because each incoming edit can expose at most one reducible adjacency.

The [laws](src/Compiler/Fast/Optimize/spec.bend) cover the complete ordered Book, both indexed lookup paths and stability on any subsequent budget after a full pass. A unit can still compare a long name. Avoid the pass on unrelated edits when its overhead exceeds the savings.

This budget applies to edit batches. Future code optimizers need separate limits on rewrite work and code growth. Preserve the last proven-equivalent representation on exhaustion. Keep Wasm execution fuel and the dictionary probe limit independent. A prepared read stays two loads. Include any budget affecting emitted bytes in artifact identity.

### Incremental boundary

The compiler owns the meaning of an edit and the dependencies of its results. The daemon owns file watching, batching, scheduling, cancellation, persistence and memory limits. A fresh request begins with empty state and uses the same pipeline.

- Traverse references with an explicit queue and visited bitset. Record the spelling and binding revision even for a miss. An insertion can make a negative lookup stale.
- Keep reverse edges from dependencies to consumers. A caller using only a signature records its revision. An inliner records the body revision too. Track order-sensitive decisions separately.
- Reevaluate dirty facts on demand. Propagate only changed facts. A body replacement with the same exported signature can spare ordinary callers. A shadowing deletion must retarget readers.
- Compute strongly connected components with explicit stacks. Start with a fresh graph pass on topology changes. Treat recursive groups as units for mutually dependent summaries. Bound iteration and use conservative facts on exhaustion.
- Key artifacts by relevant revisions, compiler version, target, runtime ABI and options. Validate dependency manifests. A hash only selects candidates. Recompute anything that cannot be validated from untrusted disk data.
- Workers read immutable roots and produce isolated artifacts. Merge in deterministic logical order. Publish only against the request version that produced the result. Cancelled work drops private pages. Start single-threaded and add workers when task sizes justify coordination.

## First useful Some

[Recognition](src/Compiler/Fast/Nil/impl.bend) examines only the first definition, matching the quantity-one lambda and literal list constructor. The first definition wins even if a later one is also called `main`. Unrelated definitions, types and input size do not affect the recognizer cost. Ordinary compilation still decodes the complete Book before recognition.

[Emission](src/Compiler/Fast/Nil/emit.bend) returns 154 fixed bytes. The module reserves an input buffer and clears the output address and length on every run. The [execution proof](src/Compiler/Fast/Nil/wasm.bend) checks those exact bytes against Wasm decoding, allocation, stores and host output. The [Eval proof](src/Compiler/Fast/Nil/eval.bend) establishes the empty result for all inputs and its uniqueness. [Memory](src/Compiler/Fast/Nil/room.bend) and [fuel](src/Compiler/Fast/Nil/transfer.bend) cover sufficient space and arbitrary fuel. The four original compiler laws apply without any packed-index premises.

Run `bun tools/fast-compiler/hit.ts REFERENCE.wasm` with a pre-change binary. It builds an isolated successful path and times the [empty output fixture](src/Compiler/tests/progs/empty.bend) including decoding, instantiation and host copies. This probe omits the reference branch. Use the complete compiler benchmark above for deployed performance. Require evidence that indexing pays for its setup and that edit invalidation is correct before admitting classes that use the packed index.

[Cg.compile](src/Compiler/Codegen/impl.bend) constructs separate tries for name IDs, image references, reference counts and constants. The lookup property covers definitions. It does not establish the meaning of an image address or a constant eligibility flag.

Build an independent path from the decoded Book through emitted bytes. Share the ABI, data types and individually justified primitives. Keep the reference function compiler, image builder, runtime and encoder outside the successful path. Packed owns its hash, directory and exact spelling comparison. The earlier trie remains a comparison model.

For terms with references, start with a closed class that occurs in real workloads. Resolve each demanded name once per snapshot. Lower accepted terms directly to the new representation, plan space, and write the module with the new emitter. Refuse unsupported dependencies and insufficient reservations before emission. Measure the cost of recognition on misses too.

Use the reference in proofs. Where output bytes agree, transfer the four laws by equality. Where generated code differs, prove the four obligations for the accepted class, including the memory bound. Neither route requires executing the reference on a hit.

## General backend

| Stage | Design |
|---|---|
| Lowering | Traverse demanded terms with an explicit stack. Preserve scope, quantities, evaluation order, sharing and stuck behavior. Use block parameters, local value numbers and an origin map for reconstruction. |
| Closures | Collect free variables in stable order. Store code ID, arity, quantities and a capture range. Partial applications retain supplied arguments and remaining demand. Specialize known saturated calls. |
| Calls | Use loops for self-tail calls and group dispatch for mutual tail calls. Store continuations and live values for unbounded calls in linear memory. Allow direct calls within a fixed engine stack bound. |
| Decisions | Share case prefixes. Choose dense dispatch, balanced comparisons or short chains by branch density and cost. Preserve defaults on malformed terms. |
| Analysis | Propagate constructors, widths, constants and escape information. Bound specialization by work and output size. Keep a general entry for unknown arguments. |
| Storage | Unbox when representation and use permit. Keep small nonescaping aggregates in locals. Reuse dead cells with established ownership. Release on all exits, including bailouts. |
| Instructions | Start with the existing Cir encoder. Lower packed accesses, copies and scans with loop bounds. Reuse primitive proofs when their assumptions hold. |
| Link | Assign functions and data deterministically. Resolve relocations and variable-length widths, prefix-sum section lengths, write each section once and flatten to ABI bytes once. |

The current backend already has bounded direct calls, self-tail loops and a VM. Keep those mechanisms on the reference branch while the independent backend gains coverage. A runtime bailout needs an exact resumption point with live values, pending evaluation and ownership intact. Decline at compile time until the transition is justified.

Large match trees can recognize common workers. Establish the meanings of their helpers transitively, including aliases. User-defined names alone confer no behavior. Measure recognition time, module size and engine compilation cost alongside runtime.

## What every replacement must preserve

The laws apply to arbitrary program bytes, including unchecked programs. Preserve decoding behavior, engine quantifiers and the memory promise. Add properties for observable behavior needed by consumers. Keep layout details behind those properties.

| Law | Obligation |
|---|---|
| no_wrong_result | Every compiled result at any fuel on any engine is an Eval result for the same program and input. |
| no_other_failure | When Eval returns, for each page limit choose one fuel for all grow-answer sequences. The run produces the result or reports out of memory. |
| enough_memory | With Program.need covered and growth granted within the limit, some fuel produces the expected result. |
| in_subset | Every run at every fuel avoids unsupported behavior, even for programs without results. |

Track the allowance of 64 × (program size + largest term size) + 2²⁴ bytes and the Wasm32 limit of 4 GiB. Include image, bounded input byte cache, temporary copies, live heap and continuations. Store a spelling once in the image. Reclaim unreachable cells as required by the project. Engine call depth has a compiler-wide constant bound independent of program and input.

Measure self-hosting fit separately because the compiler's theoretical allowance may exceed the target. Track module size because engines can reject large modules earlier than the model. Use repository preflight and synthesis tools, local definition checks for feedback, and a fresh kernel verdict for the assembled Book. Follow the existing trust chain when changing the shipped executable.

## Measurement and retirement of the reference path

Freeze the baseline binary, input Book, pruning procedure, engine, machine and flags. Report repeated medians and dispersion. Separate process startup, module compilation and instantiation from execution. Include conversion in the end-to-end result.

| Workload | Record |
|---|---|
| Clean self-compilation | Wall time, peak pages, emitted bytes, stage times, fraction spent in generic evaluation |
| Storage | Bytes per live definition, allocations, hash bytes, construction time, physical and ordered scan throughput |
| Queries | Hit and miss latency, shadow depth, bucket tails, repeated reads and resolved-ID throughput |
| Edits | Median and tail latency for replacement, insertion, deletion and batches, copied pages, retained memory and rebuild pauses |
| Incremental | Invalidated sites, groups rebuilt, artifacts reused, bytes relinked and total request latency |

A stage costing 10% of the baseline can deliver at most about 1.11× overall by disappearing. A 100× clean-build target leaves 1% of current total time for everything. Reprofile after each change. Keep warm daemon results separate.

1. Establish owned packed storage, interning, scans and batched edits. Compare build plus reads against existing tries.
2. Resolve repeated references once and extend independent lowering and emission to terms with dependencies.
3. Expand metadata coverage and measure fallback frequency and cost.
4. Expand direct execution by recursive group. Introduce native storage operations, closures and general calls as their behavior and space usage are established.
5. Reuse immutable artifacts across requests. Add worker scheduling where measured costs justify it.
6. Remove the reference branch only after all cases are covered, the unchanged laws pass, the trusted binary self-hosts within the target, and measurements justify replacement. Retain the historical baseline for comparison.

## Fast-only Wasm instructions

[Target](src/Wasm/target.bend) selects the execution model. Baseline always uses the original i32 model. Fast tries the baseline decoder first and calls [Extended](src/Wasm/extended.bend) only on a decoding miss. [Preservation](src/Wasm/preserves.bend) proves that every supported original execution gives the same outcome on either target, at the same fuel and with the same memory growth decisions. This applies to the original compiler by its in-subset law. The distributed compiler still emits baseline instructions.

The fast model adds 24 instructions for operand-stack temporaries. Addresses, locals, function signatures and block interfaces remain i32.

- Integer operations include i64 constants, loads, stores, eqz, eq, ne, add, sub, and, or, xor, shl, shr_u, i32.wrap_i64 and i64.extend_i32_u.
- SIMD operations include v128 constants, loads, stores, and, or, xor, plus i8x16.splat, i8x16.eq and i8x16.bitmask. These can compare sixteen bytes and extract a candidate mask. There is no scalar i128 or floating-point support.

Run `bun src/Wasm/tests/limbs.ts WORK` for arithmetic and immediate decoding. Run `bun src/Wasm/tests/wide.ts WORK` to compare native modules with both targets. Append `--spec` inside the pinned OCaml environment for the reference interpreter. The kernel checks the preservation theorem. The opcode semantics are tested against engines, as in the baseline model.
