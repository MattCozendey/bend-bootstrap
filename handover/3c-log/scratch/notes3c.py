HEAD='''Track 3c. The laws about the server and its log, one by one
===========================================================

Compared: main = 44b0df73, the branch = e1acaabf, now = merge/3c-log.
Part A: the ten WASM laws. Part B: the laws of SPIR-V. Part C: each definition below a law whose
text is not the one of main. Part D: what a pair of targets would owe. Not built.

How "the same or stronger" is meant. A law here says the same as on main when its text is the same,
and each definition below it is the same or unfolds to the same term. Where a definition moved to a
shared file, the old name is still there and calls the shared one with the operations of WASM. So
Bend itself sees the old sentence.
The product code below the laws (engine, server, linker, optimizer) is another one than on main. The
laws speak about the code that runs now. They are proven again for it.

What is checked at this moment (30 December, 20:55, commit ba0277ea)
  With the TypeScript checker, no failure: all ten WASM laws as uses of the shared statements (c3muses1,
  c3muses2, c3musers1, c3mfin2), and the SPIR-V laws the_log_is_the_truth, a_module_has_a_last_part and
  edit_advances_revision.
  With our own solver (c3morigsv3, a book below some roots): the SPIR-V law
  every_function_has_the_right_origin with fell and build.same, which the TypeScript checker cannot finish.
  The Lean kernel has judged nothing of this yet, and the whole book of this branch waits for GitHub.
  Read by the supervisor and accepted: decision 110 (laws 1 to 10, and the six open sentences of part B).
  "Same body" in part C is a comparison of the texts by a script.
  That Right of the branch means the same as Module.Right of main (laws 2 and 3) is proven, both ways:
  .cache/merge/old-texts/module.bend of track 4a, to_old and to_new, for all bytes. The TypeScript
  checker accepts both (t4old10.log).

One premise is in many laws: Requests.have_halt(before) == False. It is on main too. After a halt
there is no server to ask.
'''
notes['incremental_equals_fresh']='''Why it is the same: same text. Step, Book.steps, Books.same and the rules of the host are now in
shared files with the bodies of main. The WASM law is a use of the shared G.Incremental with
After, Fresh and Same (bytes are equal) of WASM: Incremental/Engine/proof.bend, incremental().
Attempts to break it:
  vacuous?            no. The only premise is that ds has the same defs as the book of the steps.
                      ds = that book always satisfies it.
  a server that lies? the law is about the engine and the bytes the host put together. An engine that
                      sends too little, or old code, gives other bytes than a fresh compile.
  empty edit          xs = [load ds, compile, edit [], compile]: the module must still be the fresh one.
  removed function    the book of the steps does not have it, so the fresh module does not. Old code
                      that stays behind makes the bytes different.
  renamed function    one def goes, one comes. Same argument.
  no target feature   ds = [] and a book with no main are inside the range. The fresh module is then
                      the one that ends at once, and the law asks for its bytes.
'''
notes['incremental_is_right']='''Why it is the same: main says Module.Right, the branch says Right of the shared T.Right. This change is
from the branch, not from this track (it belongs to the law `right` of the target). Track 3c did not
change the text. Each of the two claims gives the other one: old-texts/module.bend, to_old and to_new. The law is a use of G.Incremental.right: Targets/Wasm/proof.bend, incremental().
Attempts to break it:
  vacuous?            the premises are: p is a small book, and ds has the defs of the steps. Any book
                      that a user sends satisfies them.
  a server that lies? Right runs the bytes. Wrong bytes give a wrong trace or a wrong failure.
  empty edit, removed function, renamed function: as in law 1. p is the final book in each case.
  no target feature   a program that asks for nothing is a session of one turn, and Right covers it.
'''
notes['a_client_has_a_right_module']='''Why it is the same: as law 2. It is a use of G.Client.right: Targets/Wasm/proof.bend, client().
Attempts to break it:
  vacuous?            it asks that the replies are done and small. Law a_module_has_a_last_part says
                      that they get done. That each reply is small has no law of its own. It was so on
                      main, and it is not weaker here.
  a server that lies? the module is read from the bytes on the wire, with the client's own reader. A
                      reply M that comes too early gives a module with missing parts, and Right fails.
  edits after C       they are in `after`, and must not show. The law asks for the book at C.
  empty edit, removed function, renamed function: all are requests in `before`.
'''
notes['a_client_has_the_fresh_module']='''Why it is the same: same text. It is a use of G.Client.fresh with the operations of WASM:
Session/Server/proof.bend, fresh().
Attempts to break it: as law 3. This one asks for equal bytes, so a module that only works as well
as the fresh one is not enough.
'''
notes['a_module_has_a_last_part']='''Why it is the same: same text. It is a use of G.Client.finishes. The proof is now one proof for any
target (Session/Server/proofs/finish.bend, finishes). It asks a target for four small facts: only
a halt ends the session, N cuts the next part, C sends the patches of the compile, and a new
server gives the replies of its session. WASM (proofs/last.bend) and SPIR-V (proofs/spirv.bend)
give these.
Attempts to break it:
  vacuous?            it promises a number m, for any requests without a halt.
  a server that lies? one that says "last part" at once passes this law. It cannot pass law 4, which
                      asks for all the bytes when the last part is there. The two laws belong together.
  a server that stalls is refused: no m would do.
  empty edit, removed function, renamed function, empty book: all are in `before`.
'''
notes['the_server_tells_the_log']='''Why it is the same: same text. Tells names the shared reply and report types. Used and Known.replay
call the shared definitions, with the limits of WASM. It is a use of G.Server.tells:
Session/Server/proof.bend, tells(). tells.shared and tells.wasm say that the shared sentence for
WASM and the old sentence are one: each takes the other as it is.
Attempts to break it:
  vacuous?            the premises are no halt before, and only quiet requests after the compile.
  a server that lies? an invented log must be the real one up to order, AND give the exact object when
                      it is replayed, AND be the bytes of the reply. "Unknown" is allowed only when the
                      program does not have this side.
  the book was too large and was compiled again without the optimizer: Used says so, and the log
                      is then the one of the plain code.
  empty edit          the log of the same book again.
  removed function    it is not in the book, so only "unknown" is allowed.
  renamed function    the old name must be unknown. The new one must have its own log.
  no target feature   book []: each question is answered with "unknown".
'''
notes['an_untouched_group_is_not_optimized_again']='''Why it is the same: the text is that of main, but for two names: Sv.Reply.made is Sc.Reply.made (the
reply type is shared since the branch), and Bd.Known.of(n, ..) is Bui.Known.fresh(n, ..), which is
Bd.Known.of with the limits of WASM. This change is approved (question 16). Sv.Made is now the
shared report type Sc.Made, with the same five fields. Before, WASM had a second type with the same
fields. It is a use of G.Server.reuses: Session/Server/proof.bend, reuses().
Attempts to break it:
  vacuous?            with ks = [] it says nothing, as on main. With any group that uses no other defs
                      it says that no side of it is in the report.
  the group changes   Requests.keep asks each edit to keep the defs of the group. If one edit breaks
                      it, the law says nothing. That is its meaning.
  empty edit          edits = []: compile twice. The second report has no side of the group.
  another function removed or renamed: allowed, when the group keeps its defs and what our solver
                      says of the book. This last condition is on main too.
  a function of the group that is new: Work.is_new only counts sides that the first program had.
'''
notes['the_log_is_the_truth']='''Why it is the same: the text is that of main with the limits of WASM named (~Tune.limits()), which main
had fixed in the compiler. Out is the shared Wk.Out<Ob.Obj>. Approved (question 16). It is a use of
Logs.Truth, whose proof is one proof for any target (Targets/shared/proofs/log.bend).
Attempts to break it:
  vacuous?            no premise at all. It promises one log for each def, fuel, side and book.
  a log that lies     a log with one choice more, less or different is no longer the ordered one that
                      the replay takes: Dr.Blocks.replayed gives Some only when it uses exactly the log.
  "up to order"       the optimizer keeps the newest choice first. Only one list, which has the same
                      choices, is replayed. So a wrong order cannot hide a wrong choice.
  fuel 0, tree side   the log is None, and the plain code is the object.
  a def that is not in ds is allowed. That is wider than any use needs.
'''
notes['every_function_has_the_right_origin']='''Why it is the same: the text is that of main with the memory layout of WASM named (~Tune.layout()).
Approved (question 16). Tried is the shared type with the same three cases.
Attempts to break it:
  vacuous?            no premise. For each book and fuel it gives the list of the parts, and says that
                      the functions of the real module are those of the runtime and of the parts, each
                      with its slot.
  a function from nowhere: the list of the functions of the bytes must be equal to the one of the parts.
  removed function    a part is made from a def of ds. A name that ds does not have gives no part.
  renamed function    the part has the new name.
  book []             there are no parts, and the functions are those of the runtime.
'''
notes['edit_advances_revision']='''Why it is the same or stronger: main says it for the only engine there was. The shared D.Edit.advances
says it for any engine E, and the law of WASM is this sentence for the WASM engine. The statement
is in Demand/wasm_spec.bend now, and SPIR-V has the same line in Demand/spirv_spec.bend. The
quantifiers are those of main, in the same order. Approved with approve-3c.txt.
Attempts to break it:
  vacuous?            no premise. It holds for any state.
  a server that lies? it must count up by one, and keep exactly the edited load.
  empty edit          an edit with the same bytes also counts up. That is on main too.
  2^32 edits          the count wraps around (U32.inc). That is on main too.
'''
SPV='''
==========================================================================================
PART B. The laws of SPIR-V
==========================================================================================

Each text is the approved one (approve-3c.txt).

law the_log_is_the_truth (Targets/Spirv/spec.bend):
  Logs.Truth(~Tune.limits(), ~List<&2, Cd.Body>, ~C.Obj.of)
  The same sentence as for WASM, with the limits and the objects of SPIR-V. One proof for both.

law every_function_has_the_right_origin (Targets/Spirv/Build/spec.bend):
  Or.Origin(~Nt.Home, ~Origin.build, ~Origin.made, ~Origin.unique, ~Origin.placed, ~Origin.matches)
  main has no such law. Below it: Origin.build, Origin.source, Origin.made, Origin.unique,
  Origin.placed, Origin.fast_failed and Origin.matches, all in the same file.
  What it says: there is a list of homes, each once and closed. The bytes that Book.build gives are the
  bytes of the source of these homes. The case "plain" is allowed only when the fast build really
  failed, and the case "none" only when both failed.
  vacuous?            no premise.
  a lying builder     all the bytes must be equal to those of the source. A function more, or old code,
                      is refused. The case cannot be chosen freely, since the real build decides it.
  removed function    a home with no def gives no code. The witness may name such a home, which is
                      harmless: the law promises the bytes and not the shortest list.
  book []             the bytes are those of the runtime and the start.

law a_module_has_a_last_part (Targets/Spirv/spec.bend):
  G.Client.finishes(~E.Live)
  main has no such law. The same proof as for WASM. Attempts: see law 5.

law edit_advances_revision (Demand/spirv_spec.bend): see law 10.

STATED AS SHARED FORMS, NOT PROVEN FOR SPIR-V. They are not in a specification file yet, since an open
law stops the compile of the whole book:
  incremental_equals_fresh, incremental_is_right, a_client_has_the_fresh_module,
  a_client_has_a_right_module, the_server_tells_the_log, an_untouched_group_is_not_optimized_again.
'''
CNOTE='''First the text of main, then the text now, then the shared text that it calls.
Right and its parts (Module.Right and so on) are changed by the branch, not by this track.
They mean the same as on main: old-texts/module.bend proves it both ways.

Book.found, which is in the premise of law 7 (Requests.keep), has another text and the same meaning. On
main it is Known.found(Known.of(0n, ds)). Known.of(n, ds) is Known.of.in(n, ds, Defs.of(ds)), and this puts
is_found_whole(Known.work(Defs.of(ds)), ds) into the field that Known.found reads. That is the text now.
Known.work, Work.or, Trie.steps and Book.is_found_whole have the text of main. So the premise is not
stronger, and the law not weaker.
'''
PAIR='''
==========================================================================================
PART D. What a pair of targets would owe. Not built
==========================================================================================

A pair has a main side and a helper side, and one plan for both. It uses the same shared sentences.
For each one it owes:

  the_log_is_the_truth      nothing new per side. The plan uses the settings of the main side. So the
                            objects of the helper must be replayed with the settings of the plan, and
                            not with the helper's own settings.
  every_function_has_the_right_origin
                            one witness for each side. The origin must cover the functions of the
                            helper, its special entry included. The bytes to explain are those of the
                            helper inside the pair, not of a helper that is built alone.
  a_module_has_a_last_part  the four facts of finish.bend for the server of the pair. A patch of the
                            pair names its side, and its size must count that name.
  the_server_tells_the_log  that "it fits" means that both sides fit. When one side falls back to the
                            plain code, Used must say the same of the other one.
  an_untouched_group_is_not_optimized_again
                            the report must name work that is done for the helper alone. Else a server
                            could compile the helper again and not say so.
  incremental_equals_fresh, a_client_has_the_fresh_module
                            the relation "same" for each side, on the bytes of that side. Both sides
                            must be at the same book when the last part is sent.
  incremental_is_right, a_client_has_a_right_module
                            Right of the pair on the two programs that really run together.
  edit_advances_revision    one count for both sides.

Facts about the target that every use of the engine owes (so the pair owes them for each side):
  the homes that an object names have no runtime home; names(o, h) is true exactly for these homes;
  the start names what the runtime and the start functions name; one step of the linker keeps the
  program of its parts; and "fits" of a step is "fits" of a fresh build.
For pairs of pairs, claim no more than is proven.
'''
