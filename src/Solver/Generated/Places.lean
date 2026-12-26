-- Made by src/Solver/generate.ts from the `bend -o` output of src/Solver/Core/run_law.bend.
-- Do not edit it.

def theoryPlaces : List (String × List String) :=
  [("Shared_2f_shared_3a_", [
    "Byte.from__u32", "Byte.is__eq", "Byte.to__u32", "Name.is__eq", "Word.low", "Word.pad"]),
   ("Book_2f_impl_3a_", [
    "Book.read", "Book.read.all", "Book.read.ann", "Book.read.app", "Book.read.byte",
    "Book.read.def", "Book.read.defs", "Book.read.done", "Book.read.enu", "Book.read.eql",
    "Book.read.go", "Book.read.lab", "Book.read.lam", "Book.read.let", "Book.read.mat",
    "Book.read.min", "Book.read.names", "Book.read.prj", "Book.read.ref", "Book.read.rwt",
    "Book.read.sig", "Book.read.step", "Book.read.succ", "Book.read.token", "Book.read.token16",
    "Book.read.token24", "Book.read.token32", "Book.read.token8", "Book.read.tup", "Book.read.typ",
    "Book.read.var", "Def", "Def.arms", "Item", "Item.arms", "Item.bool", "Item.def", "Item.defs",
    "Item.name", "Item.names", "Item.nat", "Item.quan", "Item.term", "Quan", "Quan.Q0", "Quan.Q1",
    "Quan.Q2", "Quan.arms", "Term", "Term.All", "Term.Ann", "Term.App", "Term.Efq", "Term.Enu",
    "Term.Eql", "Term.Lab", "Term.Lam", "Term.Let", "Term.Mat", "Term.Min", "Term.Prj", "Term.Ref",
    "Term.Rfl", "Term.Rwt", "Term.Sig", "Term.Tup", "Term.Typ", "Term.Var", "Term.arms"]),
   ("Eval_2f_impl_3a_", [
    "Arg", "Arg.arms", "Book.get", "Book.get.if", "Env.sub", "Quan.fld", "Quan.live",
    "Quan.lives__as", "Quan.name", "Term.args", "Term.head", "Term.inst", "Term.lift",
    "Term.lift.at", "Term.shift", "Term.shift.at", "Term.subst", "Term.takes"]),
   ("Theory_2f_impl_3a_", [
    "Conv", "Conv.arms", "Ctx.get", "Def.Typed", "Def.Typed.arms", "Fits", "Fits.all", "Fits.arms",
    "Fits.conv", "Fits.enu", "Fits.trans", "Fits.typ", "Names.erase", "Names.erase.if", "Names.has",
    "Names.quans", "Names.within", "Par", "Par.all", "Par.ann", "Par.app", "Par.arms", "Par.beta",
    "Par.cast", "Par.delta", "Par.efq", "Par.enu", "Par.eql", "Par.hit", "Par.lab", "Par.lam",
    "Par.lett", "Par.mat", "Par.meet", "Par.min", "Par.miss", "Par.prj", "Par.ref", "Par.rfl",
    "Par.rwt", "Par.sig", "Par.split", "Par.tup", "Par.typ", "Par.unann", "Par.unlet", "Par.var",
    "Pars", "Pars.arms", "Pars.refl", "Pars.step", "Quan.is__eq", "Quan.lams__as", "Quan.lin",
    "Term.T1", "Term.T2", "Term.at__pair", "Term.is__closed", "Term.is__quan", "Term.kindof",
    "Term.qmin", "Term.qmin.pick", "Term.quan", "Term.up", "Typed", "Typed.all", "Typed.ann",
    "Typed.app", "Typed.arms", "Typed.conv", "Typed.data", "Typed.efq", "Typed.enu", "Typed.eql",
    "Typed.lab", "Typed.lam", "Typed.lett", "Typed.mat", "Typed.min", "Typed.prj", "Typed.ref",
    "Typed.rfl", "Typed.rwt", "Typed.sig", "Typed.tup", "Typed.typ", "Typed.var"]),
   ("Theory_2f_live_3a_", [
    "Arg.cmp", "Arg.cmp.of", "Arg.descend", "Arg.descend.pick", "Book.index", "Book.index.if",
    "Bool.or__else", "Cmp.then", "Cols.add", "Cols.at", "Def.is__live", "Guard", "Guard.arms",
    "Guard.at", "Guard.bind", "Guard.hit", "Guard.next", "Guard.pat", "Guard.tags", "Hit",
    "Hit.arms", "Hits.has", "Nat.when", "Next", "Next.arms", "Next.guard", "Next.rest", "Next.tag",
    "Pat", "Pat.arms", "Pat.cmp", "Pat.hole", "Pat.ins", "Pat.ins.if", "Pat.left", "Pat.of__hits",
    "Pat.of__tags", "Pat.pair", "Pat.right", "Pat.walk", "Pat.walk.cmp", "Pat.walk.fields",
    "Pat.walk.first", "Pat.walk.found", "Pat.walk.pair", "Pat.walk.then", "Pat.walk.visit",
    "Pat.walk.visited", "Path.is__eq", "Path.is__eq.if", "Path.reverse", "Piece", "Piece.arms",
    "Piece.field", "Piece.is", "Quan.allows", "Tags.at", "Term.called", "Term.called.at",
    "Term.called.head", "Term.called.own", "Term.live", "Term.node", "Term.tree", "Term.tree.app",
    "Term.uses", "Term.uses.var", "Walk", "Walk.arms", "Walk.cmp", "Walk.fields", "Walk.visit",
    "Walked", "Walked.arms", "Walked.bad", "Walked.bool", "Walked.cmp"]),
   ("Solver_2f_spec_3a_", [
    "Def.Good", "Defs.Good", "Defs.fill", "Defs.keep", "Defs.keep.if", "Proven", "Proven.arms",
    "World.body", "World.body.if"]),
   ("Solver_2f_Core_2f_impl_3a_", [
    "Bytes.four"]),
   ("Solver_2f_Core_2f_laws_3a_", [
    "Bytes.at", "Command.ask", "Command.book", "Command.book.if", "Commands.book", "Def.name",
    "Defs.Distinct", "Good", "Good.arms"]),
   ("Solver_2f_Core_2f_serve_3a_", [
    "Do", "End", "Live"]),
   ("Solver_2f_Core_2f_run__law_3a_", [
    "Answer.Claim", "Defs.bodies", "Found.Claim", "Goals.Proven", "Law.Run", "Law.Session",
    "Live.reply", "Live.said", "Session.reply", "Tagged.book", "Tagged.book.if"])]
