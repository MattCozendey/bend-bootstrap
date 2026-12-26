An experiment on today's solver, with no proofs: 2026-12-24. TODO.md, "Item 2, the plan", has its results.

lazy.patch   on src/Solver/Terms (applies on the commit 1531dfd): a short lazy run before the strict one; the text of
             a type names only the values that it uses; two values are compared as they stand at each level, up to
             20,000 pairs. It breaks proofs of Terms/proofs, which nobody has changed for it.
scan.py      asks each def of a book alone, in the order of use, stops one that takes too long, and lists the defs
             that are at fault and not those that wait for them. child.ts is the process that it drives. Set the
             paths at the top of both to a work folder with MODULE.wasm, GROUP.bendtt and GROUP.book.
