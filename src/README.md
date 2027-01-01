# The folders of `src/`

Three programs start here. `front.bend` is the compiler with its own parser, and `server.bend` is the compile server. `main.bend` is the compiler that takes a book. It also imports the proofs of our laws, so its book is the one that the verdict checks.

| Folder | What it has |
| --- | --- |
| `Front` | the parser, and what turns source into a book |
| `Compiler` | from a book to a WASM module: the optimizer, the code generator, the runtime and the linker |
| `Incremental` | the engine that compiles only what an edit touched |
| `Session` | programs that work in turns with a host, and the compile server |
| `Solver` | our own checker and proof search, with its laws |
| `solver_contract` | the contract that the solver obeys. Only the owner changes its README |
| `Theory` | the kernel's typing rules as Bend types, and the proofs about them |
| `Wasm` | a model of WebAssembly, which the laws speak of. It is not a binary: those are in `bin/` |
| `Book`, `Eval`, `Program` | what a book is, what a term evaluates to, and what a program gives: the definitions in Bend, with the Lean files that tie them to the kernel |
| `Interpreter` | Lean only: a fast interpreter for Bend, proven equal to the kernel's evaluation |
| `Joining` | Lean only: the theorems that say what the Bend laws mean for the binaries that run |
| `Shared` | what several of the others use |

A `.lean` file next to these folders is the index of the folder with its name. `Bootstrap.lean` imports them all, and checks that no theorem rests on an extra axiom.

Inside a folder, `spec.bend` has the laws, `impl.bend` the code, and `proof.bend` or `proofs/` the proofs.

The full name of a def has the path of its file in it, so a `.bend` file that moves changes the book, the binaries and maybe the names in `frozen/laws.txt`.

Beside `src/`: `bin/` has the two binaries, `tools/` the scripts, and `frozen/` the promised laws, and the hashes of the promised Lean statements. `TODO.md` has the plan, the designs and the reference.
