# Each position keeps the name of its home, even when compilation
# falls back to plain code or to the out-of-memory status.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as So
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_ok.bend as Jo
import ../../../../Compiler/Select/proofs/better.bend as Be
import ../../../../Compiler/Select/proofs/valid_all.bend as Va
import ../../../../Compiler/Drive/proofs/run_prog_has.bend as H
import ../../../../Compiler/Drive/proofs/prog_whole.bend as W
import ../../../shared/target.bend as T
import ../../../shared/origin.bend as Or
import ../../tuning.bend as Tune
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../../shared/build.bend as Tb
import ../../../shared/proofs/build.bend as Br
import ./walk_prog.bend as Wp
import ./status.bend as St
import ../impl.bend as C
import ../spec.bend as Sp
import ../program.bend as P

# Join leaves the runtime start in place. Recode preserves its number
# and the names of the other homes.
def selected(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +a: {Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()) == True{} : Bool},
  +b: {Fs.Parts.are_named(ps) == True{} : Bool}) ->
  {Sp.Origin.named(Ss.Prog.source(~memory, ~limits, Fs.Prog{st, ps})) == True{} : Bool}:
  +js = Sl.Home.joined(~limits, st)
  +qs = J.Parts.mid(~limits, ps)
  %Be.source(~memory, ~limits, Fs.Prog{st, ps}) : {Sp.Origin.named(_) == True{} : Bool}
  Va.all.named(memory, Sl.Home.recode(js), J.Parts.recode(qs),
    Be.home.of(js, Nt.Home.rt{}, Fs.Prog.start(),
      (%Jb.start.same(~limits, st, Fs.Prog.start(), a) : {Fs.Blocks.are_of(_, Nt.Home.rt{}, Fs.Prog.start()) == True{} : Bool}; a)),
    Be.parts.named(qs, Jo.parts.named(~limits, ps, b)))

def book.named(~memory: Rt.Layout, ~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  ok: Bp.Homes.are_ok(~limits, n, ds, hs)) ->
  {Sp.Origin.named(Ss.Prog.source(~memory, ~limits, Bp.Book.prog(~limits, n, ds, hs))) == True{} : Bool}:
  selected(~memory, ~limits, H.Start(~limits, ds), W.Parts.of(~limits, hs, n, ds),
    H.start.named(~limits, ds), H.parts.named(~limits, n, ds, hs, ok))

def status.named(~memory: Rt.Layout) ->
  {Sp.Origin.named(Ss.Status.source(~memory, False{})) == True{} : Bool}:
  +fs : List<&2, Nt.Fun> = [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(False{})}}}]
  +own = Nt.Fun.are_of(List.append(&2, Nt.Fun, Rt.Runtime.funs.of(memory), fs), Nt.Home.rt{}, 0n)
  K.and.i(True{} && own, True{}, K.and.i(True{}, own, {==}, Va.rt.names(memory, fs, {==})), {==})

def Witness(+n: Nat, +ds: List<&2, Bk.Def>, w: T.Bytes()) -> Type:
  Sigma<Or.Tried, c => Sigma<List<&2, Nt.Home>, hs =>
    Sp.Origin.made(c, n, ds, hs) & Sp.Origin.unique(c, n, ds, hs) &
      Sp.Origin.placed(c, n, ds, hs) & Sp.Origin.matches(c, n, ds, hs, w)>>

def as.bytes(-a: Maybe<&2, T.Bytes()>, -b: Maybe<&2, T.Bytes()>, e: {a == b : Maybe<&2, List<&2, Word(8n)>>}) ->
  {a == b : Maybe<&2, T.Bytes()>}:
  e

def program.at(+fs: List<&2, Nt.Fun>, +own: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +w: List<&2, Word(8n)>,
  same: {fs == own : List<&2, Nt.Fun>},
  prog: {C.Bodies.bytes(C.Book.bodies.of(fs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> P.Program.of(n, ds, most, w),
  e: {C.Bodies.bytes.of(Lk.Box{}, C.Book.bodies.of(own, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> P.Program.of(n, ds, most, w):
  +bs = C.Book.bodies.of(fs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))
  prog(Equal.trans(Maybe<&2, List<&2, Word(8n)>>, C.Bodies.bytes(bs, most), C.Bodies.bytes.of(Lk.Box{}, bs, most), Some{w},
    Wp.bodies.bytes.def(bs, most),
    (%Equal.sym(List<&2, Nt.Fun>, fs, own, same) :
      {C.Bodies.bytes.of(Lk.Box{}, C.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
     e)))

def program(+n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +w: List<&2, Word(8n)>,
  e: {C.Bodies.bytes.of(Lk.Box{}, C.Book.bodies.of(Bd.Own.funs(~Tune.layout(), Bd.Own{}), Bd.Defs.of(ds),
    Bd.Known.of(~Tune.limits(), n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> P.Program.of(n, ds, most, w):
  program.at(Rt.Runtime.funs(~Tune.layout()), Bd.Own.funs(~Tune.layout(), Bd.Own{}), n, ds, most, w,
    Br.own.is(~Tune.layout()), P.program.prog(n, ds, most, w), e)

def source.book(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) ->
  {Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs)) == Sp.Origin.source(Or.Tried.book{}, n, ds, hs) : Rup.Source}:
  So.source.same(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs)),
    Sp.Origin.source(Or.Tried.book{}, n, ds, hs), ({==}, ({==}, {==})))

def source.plain(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) ->
  {Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bp.Book.prog(~Tune.limits(), 0n, ds, hs)) == Sp.Origin.source(Or.Tried.plain{}, n, ds, hs) : Rup.Source}:
  So.source.same(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bp.Book.prog(~Tune.limits(), 0n, ds, hs)),
    Sp.Origin.source(Or.Tried.plain{}, n, ds, hs), ({==}, ({==}, {==})))

def source.status(+n: Nat, +ds: List<&2, Bk.Def>) ->
  {Ss.Status.source(~Tune.layout(), False{}) == Sp.Origin.source(Or.Tried.none{}, n, ds, Nil{}) : Rup.Source}:
  So.source.same(Ss.Status.source(~Tune.layout(), False{}),
    Sp.Origin.source(Or.Tried.none{}, n, ds, Nil{}), ({==}, ({==}, {==})))

def book(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, e: {C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == Some{w} : Maybe<&2, T.Bytes()>},
  h: P.Program.of(n, ds, C.Locals.few(), w)) -> Witness(n, ds, w):
  (+hs, (+ok, by)) = h
  +once = Bp.Homes.are_once(hs)
  +closed = Bp.Prog.is_closed(Bp.Book.prog(~Tune.limits(), n, ds, hs), Bd.Defs.of(ds))
  (Or.Tried.book{}, (hs, (K.and.r(once, closed, ok), (K.and.l(once, closed, ok),
    ((%source.book(n, ds, hs) : {Sp.Origin.named(_) == True{} : Bool}; book.named(~Tune.layout(), ~Tune.limits(), n, ds, hs, ok)), (e, (%source.book(n, ds, hs) : {Ls.Source.bytes(_, C.Locals.few()) == Some{w} : Maybe<&2, T.Bytes()>}; as.bytes(Ls.Source.bytes(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs)), C.Locals.few()), Some{w}, by))))))))

def plain(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, f: Sp.Origin.fast_failed(n, ds),
  e: {C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))) == Some{w} : Maybe<&2, T.Bytes()>}, h: P.Program.of(0n, ds, C.Locals.most(), w)) -> Witness(n, ds, w):
  (+hs, (+ok, by)) = h
  +once = Bp.Homes.are_once(hs)
  +closed = Bp.Prog.is_closed(Bp.Book.prog(~Tune.limits(), 0n, ds, hs), Bd.Defs.of(ds))
  (Or.Tried.plain{}, (hs, (K.and.r(once, closed, ok), (K.and.l(once, closed, ok),
    ((%source.plain(n, ds, hs) : {Sp.Origin.named(_) == True{} : Bool}; book.named(~Tune.layout(), ~Tune.limits(), 0n, ds, hs, ok)), (f, (e, (%source.plain(n, ds, hs) : {Ls.Source.bytes(_, C.Locals.most()) == Some{w} : Maybe<&2, T.Bytes()>}; as.bytes(Ls.Source.bytes(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bp.Book.prog(~Tune.limits(), 0n, ds, hs)), C.Locals.most()), Some{w}, by)))))))))

def box.same(+o: Bd.Own) -> {C.BoxFuns{Lk.Box{}, Bd.Own.funs(~Tune.layout(), o)} == C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}) : C.BoxFuns}:
  {==}

def fast.same(+b: Lk.Box, +rs: List<&2, Nt.Fun>, +defs: Nm.Trie<Bk.Def>, +kn: Bd.Known) ->
  {C.Bodies.bytes.of(b, C.Book.bodies.of(rs, defs, kn), C.Locals.few()) ==
    C.BoxFuns.fast(C.BoxFuns{b, rs}, defs, kn) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def plain.same(+b: Lk.Box, +rs: List<&2, Nt.Fun>, +defs: Nm.Trie<Bk.Def>, +kn: Bd.Known) ->
  {C.Bodies.bytes.of(b, C.Book.bodies.of(rs, defs, kn), C.Locals.most.of(b)) ==
    C.BoxFuns.plain(C.BoxFuns{b, rs}, defs, kn) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def status.same(+b: Lk.Box, +rs: List<&2, Nt.Fun>, +s: Nt.Wd) ->
  {C.Status.bytes.of(b, rs, s) == C.BoxFuns.status(C.BoxFuns{b, rs}, s) : List<&2, Word(8n)>}:
  {==}

def status(+n: Nat, +ds: List<&2, Bk.Def>, f: Sp.Origin.fast_failed(n, ds),
  e: {C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))) == None{} : Maybe<&2, T.Bytes()>}) -> Witness(n, ds, C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Nt.Status.memory())):
  (Or.Tried.none{}, (Nil{}, ({==}, ({==}, ((%source.status(n, ds) : {Sp.Origin.named(_) == True{} : Bool}; status.named(~Tune.layout())),
    (f, (e, (%source.status(n, ds) : {Ls.Source.bytes(_, C.Locals.few()) == Some{C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Nt.Status.memory())} : Maybe<&2, T.Bytes()>};
      %box.same(Bd.Own{}) : {Ls.Source.bytes(Ss.Status.source(~Tune.layout(), False{}), C.Locals.few()) ==
        Some{C.BoxFuns.status(_, Nt.Status.memory())} : Maybe<&2, T.Bytes()>};
      %status.same(Lk.Box{}, Bd.Own.funs(~Tune.layout(), Bd.Own{}), Nt.Status.memory()) :
        {Ls.Source.bytes(Ss.Status.source(~Tune.layout(), False{}), C.Locals.few()) == Some{_} : Maybe<&2, T.Bytes()>};
      %Br.own.is(~Tune.layout()) : {Ls.Source.bytes(Ss.Status.source(~Tune.layout(), False{}), C.Locals.few()) == Some{C.Status.bytes.of(Lk.Box{}, _, Nt.Status.memory())} : Maybe<&2, T.Bytes()>};
      %Br.status.big() : {Ls.Source.bytes(Ss.Status.source(~Tune.layout(), False{}), C.Locals.few()) == Some{C.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), _)} : Maybe<&2, T.Bytes()>};
      as.bytes(Ls.Source.bytes(Ss.Status.source(~Tune.layout(), False{}), C.Locals.few()), Some{C.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(False{}))}, P.program.status(False{}))))))))))

def fallback(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>,
  e: {C.Bodies.bytes.of(Lk.Box{}, C.Book.bodies.of(Bd.Own.funs(~Tune.layout(), Bd.Own{}), Bd.Defs.of(ds),
    Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), C.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> P.Program.of(0n, ds, C.Locals.most(), w):
  program(0n, ds, C.Locals.most(), w,
    (%Br.form.plain(~Tune.limits(), n, ds) :
      {C.Bodies.bytes.of(Lk.Box{}, C.Book.bodies.of(Bd.Own.funs(~Tune.layout(), Bd.Own{}), Bd.Defs.of(ds), _), C.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
     e))

# The box, the runtime and the limit stay variables here: with the concrete
# box the checker unfolds the machine.
def fast.of(+r: C.BoxFuns, +b: Lk.Box, +rs: List<&2, Nt.Fun>, +defs: Nm.Trie<Bk.Def>, +kn: Bd.Known, +w: List<&2, Word(8n)>,
  own: {r == C.BoxFuns{b, rs} : C.BoxFuns},
  e: {C.BoxFuns.fast(r, defs, kn) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {C.Bodies.bytes.of(b, C.Book.bodies.of(rs, defs, kn), C.Locals.few()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, C.Bodies.bytes.of(b, C.Book.bodies.of(rs, defs, kn), C.Locals.few()),
    C.BoxFuns.fast(C.BoxFuns{b, rs}, defs, kn), fast.same(b, rs, defs, kn)) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  %own : {C.BoxFuns.fast(_, defs, kn) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  e

def plain.of(+r: C.BoxFuns, +b: Lk.Box, +rs: List<&2, Nt.Fun>, +defs: Nm.Trie<Bk.Def>, +kn: Bd.Known, +most: U32, +w: List<&2, Word(8n)>,
  own: {r == C.BoxFuns{b, rs} : C.BoxFuns}, limit: {C.Locals.most.of(b) == most : U32},
  e: {C.BoxFuns.plain(r, defs, kn) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {C.Bodies.bytes.of(b, C.Book.bodies.of(rs, defs, kn), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}:
  %limit : {C.Bodies.bytes.of(b, C.Book.bodies.of(rs, defs, kn), _) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, C.Bodies.bytes.of(b, C.Book.bodies.of(rs, defs, kn), C.Locals.most.of(b)),
    C.BoxFuns.plain(C.BoxFuns{b, rs}, defs, kn), plain.same(b, rs, defs, kn)) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  %own : {C.BoxFuns.plain(_, defs, kn) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  e

def own.box() -> {C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}) == C.BoxFuns{Lk.Box{}, Bd.Own.funs(~Tune.layout(), Bd.Own{})} : C.BoxFuns}:
  Equal.sym(C.BoxFuns, C.BoxFuns{Lk.Box{}, Bd.Own.funs(~Tune.layout(), Bd.Own{})}, C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), box.same(Bd.Own{}))

def book.ok(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, +e: {C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Witness(n, ds, w):
  book(n, ds, w, as.bytes(C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Some{w}, e),
    program(n, ds, C.Locals.few(), w,
      fast.of(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Lk.Box{}, Bd.Own.funs(~Tune.layout(), Bd.Own{}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds), w, own.box(), e)))

def plain.ok(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, f: Sp.Origin.fast_failed(n, ds), +e: {C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Witness(n, ds, w):
  plain(n, ds, w, f, as.bytes(C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), Some{w}, e),
    fallback(n, ds, w,
      plain.of(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Lk.Box{}, Bd.Own.funs(~Tune.layout(), Bd.Own{}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds)), C.Locals.most(), w, own.box(), {==}, e)))

def status.ok(+n: Nat, +ds: List<&2, Bk.Def>, f: Sp.Origin.fast_failed(n, ds), e: {C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Witness(n, ds, C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Nt.Status.memory())):
  status(n, ds, f, as.bytes(C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), None{}, e))

# The three modules stay variables here, and the later two know that the first is missing.
def steps(-Q: List<&2, Word(8n)> -> Type, -A: Type, +m1: Maybe<&2, List<&2, Word(8n)>>, +m2: Maybe<&2, List<&2, Word(8n)>>, -q: List<&2, Word(8n)>,
  fell: ({m1 == None{} : Maybe<&2, List<&2, Word(8n)>>} -> A),
  h1: (@+w: List<&2, Word(8n)> -> {m1 == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> Unit -> Q(w)),
  h2: (@+w: List<&2, Word(8n)> -> {m2 == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> A -> Q(w)),
  hq: ({m2 == None{} : Maybe<&2, List<&2, Word(8n)>>} -> A -> Q(q))) ->
  Q(Bd.Module.first(m1, u => Bd.Module.first(m2, v => q))):
  Br.ladder.one(Q, Unit, Unit{}, m1, m1, Bd.Module.first(m2, v => q), {==}, h1,
    f => u => Br.ladder.one(Q, A, fell(f), m2, m2, q, {==}, h2, hq))

def fell(+n: Nat, +ds: List<&2, Bk.Def>, f: {C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Sp.Origin.fast_failed(n, ds):
  as.bytes(C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), None{}, f)

# m1, m2, q: the three modules of the build
def cases.of(+n: Nat, +ds: List<&2, Bk.Def>, +m1: Maybe<&2, List<&2, Word(8n)>>, +m2: Maybe<&2, List<&2, Word(8n)>>, -q: List<&2, Word(8n)>,
  fall: ({m1 == None{} : Maybe<&2, List<&2, Word(8n)>>} -> Sp.Origin.fast_failed(n, ds)),
  h1: (@+w: List<&2, Word(8n)> -> {m1 == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> Unit -> Witness(n, ds, w)),
  h2: (@+w: List<&2, Word(8n)> -> {m2 == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> Sp.Origin.fast_failed(n, ds) -> Witness(n, ds, w)),
  hq: ({m2 == None{} : Maybe<&2, List<&2, Word(8n)>>} -> Sp.Origin.fast_failed(n, ds) -> Witness(n, ds, q))) ->
  Witness(n, ds, Bd.Module.first(m1, u => Bd.Module.first(m2, v => q))):
  steps(w => Witness(n, ds, w), Sp.Origin.fast_failed(n, ds), m1, m2, q, fall, h1, h2, hq)

def cases(+n: Nat, +ds: List<&2, Bk.Def>) -> Witness(n, ds,
  Bd.Module.first(C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), v => C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Nt.Status.memory())))):
  cases.of(n, ds, C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Nt.Status.memory()), f => fell(n, ds, f),
    +w => e => u => book.ok(n, ds, w, e),
    +w => e => g => plain.ok(n, ds, w, g, e),
    e => g => status.ok(n, ds, g, e))

def built(+r: C.BoxFuns, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(C.BoxFuns.fast(r, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u =>
    Bd.Module.first(C.BoxFuns.plain(r, Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), v => C.BoxFuns.status(r, Nt.Status.memory()))) ==
    Tb.Book.build(~Tune.limits(), ~C.BoxFuns, ~C.BoxFuns.fast, ~C.BoxFuns.plain, ~C.BoxFuns.status, r, n, ds) : List<&2, Word(8n)>}:
  %Br.form.known(~Tune.limits(), n, ds) :
    {Bd.Module.first(C.BoxFuns.fast(r, Bd.Defs.of(ds), _), u =>
      Bd.Module.first(C.BoxFuns.plain(r, Bd.Defs.of(ds), Bd.Known.plain(_)), v => C.BoxFuns.status(r, Nt.Status.memory()))) ==
      Tb.Book.build(~Tune.limits(), ~C.BoxFuns, ~C.BoxFuns.fast, ~C.BoxFuns.plain, ~C.BoxFuns.status, r, n, ds) : List<&2, Word(8n)>}
  {==}

def build.same(+n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), v => C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Nt.Status.memory()))) == Sp.Origin.build(n, ds) : T.Bytes()}:
  built(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), n, ds)

def Sp.every_function_has_the_right_origin():
  +n => +ds =>
  %build.same(n, ds) : Witness(n, ds, _)
  cases(n, ds)
