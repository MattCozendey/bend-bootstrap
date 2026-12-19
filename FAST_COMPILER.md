# Fast compiler plan

The goal is at least 100× faster clean self-compilation under the [existing four laws](src/Compiler/spec.bend). Measure incremental edits separately. The numbers below describe isolated layout experiments. No end-to-end speedup has been established.

## Current boundary

[Compiler.compile](src/Compiler/impl.bend) keeps the byte ABI, size handling and [Book decoder](src/Book/impl.bend). The compiler consumes an already serialized Book. No new source parser is needed.

1. Keep the existing halt cases for oversized and unreadable inputs.
2. For a small decoded Book, try [Fast.compile](src/Compiler/Fast/impl.bend) once. Keep the ordered definitions available for fallback.
3. On Some, return the candidate bytes. On None, invoke Compiler.reference inside the miss branch. Bend evaluates arguments eagerly, so moving that call outside the branch would pay for both backends.
4. A daemon may eventually hold only an indexed snapshot and materialize the ordered Book on a miss. Account for both representations while they coexist. Decline before exhausting the resources needed for fallback.

The branch currently returns None for every Book. [Fast.choose](src/Compiler/Fast/proof.bend) lifts a property of the reference result and the obligation for a successful candidate through the dispatch. [Compiler/proof.bend](src/Compiler/proof.bend) instantiates it for each law. [State](src/Compiler/Fast/State/impl.bend) models immutable edits. [Vector](src/Compiler/Fast/Vector/impl.bend) provides U32 storage operations in the Wasm memory model. The remaining designs are provisional.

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

The proof strategy projects the ordered Book onto the query bucket. State's apply_as_book connects the bucket edit to the ordered edit. A different route leaves the query bucket unchanged. The argument requires no hash quality assumption. Keep the original order independently. The tree allocates paths and its initial fill has one pending call per definition. Both costs motivate the packed version.

### Layout measurements

Names came from branch revision 16ec43e7 before vector proofs. In a simulation, insert distinct names in Book order into an empty table, wrap by masking and count the initial probe. Uncapped linear probing exposes the tail.

| Names | Slots | Raw low bits, mean / p99 / max probes | Mixed, mean / p99 / max probes |
|---|---:|---:|---:|
| 966 executable | 2,048 | 6.19 / 74 / 91 | 1.39 / 6 / 15 |
| 20,868 full Book | 32,768 | 4.05 / 66 / 276 | 1.86 / 11 / 50 |

A second simulation counted candidate comparisons for one hit per distinct spelling. The existing trie uses five four-way levels. Direct buckets skip probing. The third variant seeds a tag table before linking any bindings, stopping on zero, an equal hash or the 32nd probe. Freeze that table before routing. Colliding names share a bucket.

| Routing | Executable mean / p99 / max | Full Book mean / p99 / max |
|---|---:|---:|
| Existing 1,024 buckets | 2.08 / 11 / 14 | 11.45 / 30 / 54 |
| Mixed direct | 1.22 / 3 / 4 | 1.32 / 3 / 7 |
| Mixed with probing | 1.00 / 1 / 1 | ≈1.00 / 1 / 4 |

An isolated Wasm prototype compared flat U32 heads, next links, cached full hashes and packed spelling bytes. Both layouts linked occurrences backwards. Probing also seeded a separate tag array. Queries visited every key in shuffled order with a second copy of its spelling. The prehashed run excluded query hashing while retaining full equality on hash matches.

| Keys | Layout | Build ns/key | Hit ns/key | Prehashed hit ns/key |
|---|---|---:|---:|---:|
| 966 | Direct | 8.00 | 42.60 | 26.53 |
| 966 | Probing | 13.98 | 44.56 | 28.97 |
| 20,868 | Direct | 16.55 | 105.17 | 72.41 |
| 20,868 | Probing | 37.88 | 106.68 | 74.95 |

These are medians from a shared runner using Clang 22 targeting Wasm32 at -O3 and Node 24.24.0. Four warm-up batches preceded 21 measured batches of at least 160,000 operations each. Layout order alternated. Allocation and input preparation were outside the timing. Hit times overlap on the larger set. Construction cost and saving four bytes per slot favor direct routing. The actual Bend implementation needs separate timings including edits and misses.

### Resolve on first use

A second Wasm run compared two ways to read and sum U32 body handles. The first hashes a spelling, searches a direct bucket, checks equality and reads binding and body columns. The second streams previously recorded NameIds through those columns. Preparation writes the NameIds once. These warm loops exclude term traversal, decoding and invalidation.

| Keys | Name lookup and read | Resolve and store ID | Subsequent read by ID |
|---|---:|---:|---:|
| 966 | 39.05 ns | 40.19 ns | 0.58 ns |
| 20,868 | 101.95 ns | 101.89 ns | 0.97 ns |

In both samples the second traversal already repays resolution. Fuse the first lookup with the consumer and record the ID there. Avoid a mandatory separate pass for single-use sites. The binding column lets shadowing change a target without rewriting every reference site. Invalidate derived facts that relied on the old winner.

## Building and editing a snapshot

1. Count definitions and name bytes. Reserve columns once. Intern each spelling, comparing full bytes on hash matches. Write NameIds in source order. Walk backwards with a cursor to link shadowed definitions without growing the call stack.
2. Allocate a fresh DefId on insert. Preserve identity on same-name replacement and bump affected body or type revisions. Delete advances the binding head. Publish slot, order and binding roots together.
3. Track comparisons per hit and miss, maximum bucket length, dead space, bytes copied and retained pages. Compare rebuilding at a batch boundary with a small secondary table for new spellings. Rehash all live entries before switching roots. Preserve IDs through rebuilds.
4. Retire a lineage before IDs or revisions wrap. A daemon can reconstruct from the ordered Book. One-shot compilation can decline an optimization before committing resources.

### Entry point and reachability

Resolve Program.name.main() using first-binding lookup. Give the winner worklist position zero. The sampled executable Book places main at position 953 of 966, counting from one. A missing entry can decline the fast case. Inserting or deleting a shadowing definition of main invalidates the cached root and its reachable set.

The [bootstrap pruner](src/Book/Prune.lean) already follows body references from main and checks closure before dropping definitions. Expect little benefit from repeating that traversal on the pruned compiler. On ordinary Books, index names once and defer body analysis, specialization and emission until reachable. Reuse the pruning argument where applicable. Reachability alone cannot justify identical output bytes when layout or compilation budgets change.

### Incremental boundary

The compiler owns the meaning of an edit and the dependencies of its results. The daemon owns file watching, batching, scheduling, cancellation, persistence and memory limits. A fresh request begins with empty state and uses the same pipeline.

- Traverse references with an explicit queue and visited bitset. Record the spelling and binding revision even for a miss. An insertion can make a negative lookup stale.
- Keep reverse edges from dependencies to consumers. A caller using only a signature records its revision. An inliner records the body revision too. Track order-sensitive decisions separately.
- Reevaluate dirty facts on demand. Propagate only changed facts. A body replacement with the same exported signature can spare ordinary callers. A shadowing deletion must retarget readers.
- Compute strongly connected components with explicit stacks. Start with a fresh graph pass on topology changes. Treat recursive groups as units for mutually dependent summaries. Bound iteration and use conservative facts on exhaustion.
- Key artifacts by relevant revisions, compiler version, target, runtime ABI and options. Validate dependency manifests. A hash only selects candidates. Recompute anything that cannot be validated from untrusted disk data.
- Workers read immutable roots and produce isolated artifacts. Merge in deterministic logical order. Publish only against the request version that produced the result. Cancelled work drops private pages. Start single-threaded and add workers when task sizes justify coordination.

## First useful Some

[Cg.compile](src/Compiler/Codegen/impl.bend) constructs separate tries for name IDs, image references, reference counts and constants. The lookup property covers definitions. It does not establish the meaning of an image address or a constant eligibility flag.

Start with the smallest profitable image metadata consumer. Retain the existing function compiler and encoder. Enumerate names in exact image order, including known names and references without definitions. Compute offsets separately. Read NameId-indexed columns directly, preserving each table's missing-value convention. Avoid rebuilding tries from the columns.

Measure construction plus every read against the matching trie. If modeled storage costs more on the existing backend, prioritize native storage lowering first. The first successful candidate should serve a real workload. Keep unsupported inputs on the reference path.

For a byte-preserving builder, prove equal results through the unchanged consumers and transfer all four reference proofs together. Perform that comparison in the proof. Executing both compilers at runtime would spend the speedup. Later, different code generation can produce different bytes. Keep the dispatch proof and establish all four properties directly for those candidates.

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

The current backend already has bounded direct calls, self-tail loops and a VM. Reuse it while migrating one mechanism at a time. A runtime bailout needs an exact resumption point with live values, pending evaluation and ownership intact. Decline at compile time until the transition is justified.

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
2. Resolve references once. Move one image consumer to the new layout and transfer correctness through the existing encoder.
3. Migrate the other metadata consumers and measure fallback frequency and cost.
4. Expand direct execution by recursive group. Introduce native storage operations, closures and general calls as their behavior and space usage are established.
5. Reuse immutable artifacts across requests. Add worker scheduling where measured costs justify it.
6. Remove the reference branch only after all cases are covered, the unchanged laws pass, the trusted binary self-hosts within the target, and measurements justify replacement. Retain the historical baseline for comparison.
