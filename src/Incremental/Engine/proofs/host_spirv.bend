# The SPIR-V engine and its host
# ==============================
#
# After any edits and compiles the host has what the turns of the linker gave it (Held). After a compile it has the program of
# a fresh compile, moved (good). Of the linker this takes S6 to S8 (Targets/Spirv/Link/proofs/border_laws.bend).

import Base
import ../../../Shared/bittree.bend as Bt
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Session/Server/contract.bend as Sg
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/shared/proofs/turns.bend as Tu

import ../../../Targets/Spirv/edits.bend as E
import ../../../Targets/Spirv/tuning.bend as Tune
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Code/impl.bend as Cd
import ../../../Targets/Spirv/Link/impl.bend as Lk
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../../Targets/Spirv/Link/host.bend as J
import ../../../Targets/Spirv/Link/relocate.bend as Rl
import ../../../Targets/Spirv/Link/relocation.bend as Re
import ../../../Targets/Spirv/Link/proofs/border.bend as Bo
import ../../../Targets/Spirv/Link/proofs/border_laws.bend as Bw
import ../../../Targets/Spirv/Link/proofs/homes.bend as Ho
import ../spirv.bend as Es
import ../core.bend as Co
import ../steps.bend as Is
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./law_steps.bend as Ls
import ./group_work.bend as Gw
import ./session.bend as Se
import ./tab_fresh.bend as Fr
import ./facts_spirv.bend as Fs
import ./spirv_after.bend as Wf
import ./twin_spirv.bend as Ws
# the proofs of the laws that are used here
import ./turn_plain.bend as Tp
import ./turn_next.bend as Ne

def Book() -> Data: List<&2, Bk.Def>
def Seed() -> Data: Wf.Seed()
def Ops() -> Data: Wf.Ops()
def Turns() -> Data: Bo.Turns()
def O() -> Data: Bo.O()

# the runtime that the engine was opened with
def Rt(n: Seed()) -> Ed.Runtime:
  Op.Seed.runtime(Ed.Runtime, n)

def book(h: Ops()) -> Book():
  Op.book(Es.Obj(), Ed.Linked, h)

# What the host has
# -----------------

# the engine st went through some operations, whose book is ds, and the host h has the program of its turns
def Held(+st: Es.Engine(), +h: J.Host, +n: Seed(), +ds: Book()) -> Data:
  Sigma<&2, &2, Ops(), g => Sigma<&2, &2, Turns(), us => Sigma<&2, &2, J.Host, h0 =>
    K.P2({st == Wf.run(g, n) : Es.Engine()}, K.P2(Wf.Kept(n, g, us), K.P2({book(g) == ds : Book()}, {Bo.Host(us, Rt(n), h0) == h : J.Host})))>>>

def held.open(+rt: Ed.Runtime, +f: Nat, +h: J.Host) -> Held(Es.Engine.open(rt, f), h, Op.Seed{f, rt}, Nil{}):
  (Nil{}, (Nil{}, (h, ({==}, ({==}, ({==}, {==}))))))

def Move.book(m: Mv.Move, ds: Book()) -> Book():
  match m:
    case Mv.Move.load{es}: es
    case Mv.Move.edit{es}: Is.Book.steps([Is.Step.edit{es}], ds)

def move.book(m: Mv.Move, +g: Ops(), +ds: Book(), e: {book(g) == ds : Book()}) -> {book(Con{Op.Op.move{m}, g}) == Move.book(m, ds) : Book()}:
  match m:
    case Mv.Move.load{+es}: {==}
    case Mv.Move.edit{+es}:
      %e : {book(Con{Op.Op.move{Mv.Move.edit{es}}, g}) == Move.book(Mv.Move.edit{es}, _) : Book()}
      {==}

def held.move(+m: Mv.Move, +st: Es.Engine(), +h: J.Host, +n: Seed(), +ds: Book(), q: Held(st, h, n, ds)) -> Held(Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, st), h, n, Move.book(m, ds)):
  (+g, (+us, (+h0, (e, (kept, (eb, eh)))))) = q
  (Con{Op.Op.move{m}, g}, (us, (h0, (Equal.cong(Es.Engine(), Es.Engine(), x => Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, x), st, Wf.run(g, n), e),
    (La.a_move_keeps_the_turns(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, n, g, m, us, kept),
      (move.book(m, g, ds, eb), eh))))))

# A compile
# ---------

def Patches(c: Es.Compiled()) -> List<&2, Ed.Patch>:
  match c:
    case Co.Compiled{ps, _, _}:
      ps

# the host h after the compile c
def Next(c: Es.Compiled(), h: J.Host) -> J.Host:
  J.Host.applies(Patches(c), h)

def Tried() -> Data:
  Co.Compiled<Ed.Runtime, Es.Obj(), Ed.Linked, Ed.Patch>

# what the host had before the turns us, when it had h before the turns ts
def Before(us: Turns(), ts: Turns(), rt: Ed.Runtime, h: J.Host) -> J.Host:
  match us:
    case Nil{}:
      Bo.Host(ts, rt, h)
    case Con{_, _}:
      h

def before.is(us: Turns(), +ts: Turns(), +rt: Ed.Runtime, +h: J.Host, a: La.After(Ed.Runtime, Es.Obj(), us, ts)) -> {Bo.Host(us, rt, Before(us, ts, rt, h)) == Bo.Host(ts, rt, h) : J.Host}:
  match us:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      %a : {Bo.Host(Con{u, rest}, rt, h) == Bo.Host(_, rt, h) : J.Host}
      {==}

# the host after the turn t, which comes after ts or starts anew
def host.after(+t: Bo.Turn(), +us: Turns(), +ts: Turns(), +rt: Ed.Runtime, +h: J.Host, a: La.After(Ed.Runtime, Es.Obj(), us, ts)) ->
  {Bo.Host(Con{t, us}, rt, Before(us, ts, rt, h)) == J.Host.applies(Tu.Out.patches(Ed.Linked, Ed.Patch, Bo.Out(t, us, rt)), Bo.Host(ts, rt, h)) : J.Host}:
  %before.is(us, ts, rt, h, a) : {Bo.Host(Con{t, us}, rt, Before(us, ts, rt, h)) == J.Host.applies(Tu.Out.patches(Ed.Linked, Ed.Patch, Bo.Out(t, us, rt)), _) : J.Host}
  {==}

def end.engine(c: Tried()) -> {Gw.Tried.final(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~Es.Link.none, c) == Wf.Compiled.engine(Wf.end(c)) : Es.Engine()}:
  Wf.final.is(c)

def held.if(ok: Bool, +qs: List<&2, Ed.Patch>, +st: Es.Engine(), +n: Seed(), +ds: Book(), +g: Ops(), +la: Co.Last<Es.Obj(), Ed.Linked>, +t: Bo.Turn(), +us: Turns(), +ts: Turns(), +h0: J.Host,
  +e1: {st == Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la) : Es.Engine()}, +eb: {book(g) == ds : Book()}, a: La.After(Ed.Runtime, Es.Obj(), us, ts),
  eq: {qs == Tu.Out.patches(Ed.Linked, Ed.Patch, Bo.Out(t, us, Rt(n))) : List<&2, Ed.Patch>}, k: La.Unless(Bool.not(ok), Wf.Kept(n, Con{Op.Op.last{False{}, la}, g}, Con{t, us}))) ->
  Held(Wf.Compiled.engine(Wf.end(Co.Compiled{qs, st, ok})), Next(Wf.end(Co.Compiled{qs, st, ok}), Bo.Host(ts, Rt(n), h0)), n, ds):
  match ok:
    case True{}:
      (Con{Op.Op.last{False{}, la}, g}, (Con{t, us}, (Before(us, ts, Rt(n), h0),
        (Equal.cong(Es.Engine(), Es.Engine(), x => Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, x, False{}), st, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la), e1), (k, (eb,
          (%Equal.sym(List<&2, Ed.Patch>, qs, Tu.Out.patches(Ed.Linked, Ed.Patch, Bo.Out(t, us, Rt(n))), eq) : {Bo.Host(Con{t, us}, Rt(n), Before(us, ts, Rt(n), h0)) == J.Host.applies(_, Bo.Host(ts, Rt(n), h0)) : J.Host};
            host.after(t, us, ts, Rt(n), h0, a))))))))
    case False{}:
      +no = Co.Last.none(Es.Obj(), Ed.Linked, Es.Link.none(Co.Engine.runtime(Ed.Runtime, Es.Obj(), Ed.Linked, st)))
      (Con{Op.Op.last{True{}, no}, g}, (Nil{}, (Next(Wf.end(Co.Compiled{qs, st, False{}}), Bo.Host(ts, Rt(n), h0)),
        (Equal.cong(Es.Engine(), Es.Engine(), x => Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, x, True{}), Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, st, no), Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), no),
          (%Equal.sym(Es.Engine(), st, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la), e1) : {Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, _, no) == Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), no) : Es.Engine()};
            Se.with.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la, no))),
          (Gw.none.kept(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), Es.Link.none(Co.Engine.runtime(Ed.Runtime, Es.Obj(), Ed.Linked, st))), (eb, {==}))))))

# The linker of the engine and that of the border start from one empty program with two names
def linked.is(ts: Turns(), +rt: Ed.Runtime) ->
  {Tu.Turns.linked(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~Es.Link.none, ~Es.Link.step, ts, rt) == Tu.Turns.linked(~Ed.Runtime, ~Bo.O(), ~Ed.Linked, ~Ed.Patch, ~Bo.Link.none, ~Es.Link.step, ts, rt) : Ed.Linked}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Equal.cong(Ed.Linked, Ed.Linked, l => Tu.Out.linked(Ed.Linked, Ed.Patch, Tu.Turn.out(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~Es.Link.step, t, l)),
        Tu.Turns.linked(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~Es.Link.none, ~Es.Link.step, rest, rt), Tu.Turns.linked(~Ed.Runtime, ~Bo.O(), ~Ed.Linked, ~Ed.Patch, ~Bo.Link.none, ~Es.Link.step, rest, rt), linked.is(rest, rt))

def Out(t: Bo.Turn(), us: Turns(), rt: Ed.Runtime) -> Be.LinkOut<Ed.Linked, Ed.Patch>:
  Tu.Turns.out(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~Es.Link.none, ~Es.Link.step, t, us, rt)

def out.is(+t: Bo.Turn(), +us: Turns(), +rt: Ed.Runtime) -> {Out(t, us, rt) == Bo.Out(t, us, rt) : Be.LinkOut<Ed.Linked, Ed.Patch>}:
  Equal.cong(Ed.Linked, Be.LinkOut<Ed.Linked, Ed.Patch>, l => Tu.Turn.out(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~Es.Link.step, t, l),
    Tu.Turns.linked(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~Es.Link.none, ~Es.Link.step, us, rt), Tu.Turns.linked(~Ed.Runtime, ~Bo.O(), ~Ed.Linked, ~Ed.Patch, ~Bo.Link.none, ~Es.Link.step, us, rt), linked.is(us, rt))

def Right(ts: Turns(), +rt: Ed.Runtime) -> Data:
  Tu.Right(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, ts, rt)

def right.is(ts: Turns(), +rt: Ed.Runtime, h: Right(ts, rt)) -> Bo.Right(ts, rt):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +us}:
      (a, (f, r)) = h
      (a, ((%out.is(t, us, rt) : {Tu.Out.fits(Ed.Linked, Ed.Patch, _) == True{} : Bool}; f), right.is(us, rt, r)))

def Ends(c: Tried(), +n: Seed(), +h: Ops(), +ds: Book(), +ts: Turns()) -> Data:
  La.Ends(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, c, n, h, ds, ts)

def held.ends(c: Tried(), +n: Seed(), +h: Ops(), +ds: Book(), +ts: Turns(), +h0: J.Host, e: Ends(c, n, h, ds, ts)) -> Held(Wf.Compiled.engine(Wf.end(c)), Next(Wf.end(c), Bo.Host(ts, Rt(n), h0)), n, book(h)):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      (+g, (+la, (+t, (+us, (+e1, (+eb, (a, (eq, (_, (_, (_, (_, (_, (_, (_, k))))))))))))))) = e
      held.if(ok, qs, st, n, book(h), g, la, t, us, ts, h0, e1, eb, a, (%out.is(t, us, Rt(n)) : {qs == Tu.Out.patches(Ed.Linked, Ed.Patch, _) : List<&2, Ed.Patch>}; eq), k)

# a compile is a turn
def turned(+n: Seed(), +h: Ops(), +ds: Book(), +ts: Turns(), +same: Op.Same(Es.Obj(), Ed.Linked, ds, h), kept: Wf.Kept(n, h, ts)) -> Ends(Wf.try(Wf.run(h, n)), n, h, ds, ts):
  La.a_compile_is_a_turn(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step,
    ~Fs.names.in, ~Fs.obj.defs, ~Fs.names.found, ~Fs.none.start, n, h, ds, same, ts, kept)

# FACT: after a compile the host has the program of the turns again
def held.compile(+st: Es.Engine(), +h: J.Host, +n: Seed(), +ds: Book(), q: Held(st, h, n, ds)) -> Held(Wf.Compiled.engine(Es.Engine.compile(st)), Next(Es.Engine.compile(st), h), n, ds):
  (+g, (+us, (+h0, (+e, (kept, (+eb, eh)))))) = q
  %eb : Held(Wf.Compiled.engine(Es.Engine.compile(st)), Next(Es.Engine.compile(st), h), n, _)
  %eh : Held(Wf.Compiled.engine(Es.Engine.compile(st)), Next(Es.Engine.compile(st), _), n, book(g))
  %Equal.sym(Es.Engine(), st, Wf.run(g, n), e) : Held(Wf.Compiled.engine(Es.Engine.compile(_)), Next(Es.Engine.compile(_), Bo.Host(us, Rt(n), h0)), n, book(g))
  %Wf.compile.is(Wf.run(g, n)) : Held(Wf.Compiled.engine(_), Next(_, Bo.Host(us, Rt(n), h0)), n, book(g))
  held.ends(Wf.try(Wf.run(g, n)), n, g, book(g), us, h0, turned(n, g, book(g), us, Ls.same.refl(book(g)), kept))

# The program of a fresh compile
# ------------------------------

def Known.of(+f: Nat, +ds: Book()) -> Bd.Known:
  Bd.Known.of(~Tune.limits(), f, ds)

def Start.funs(o: Bd.Own, +kn: Bd.Known) -> O():
  C.Funs.bodies(Bd.Own.funs(~Tune.layout(), o), C.Funs.bodies(Bd.Start.funs(kn), Nil{}))

# its functions, for the defs t and what is known of them
def Funs(o: Bd.Own, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> O():
  C.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), t, kn)

# the edits that make it from nothing
def First(+o: Bd.Own, +f: Nat, +ds: Book()) -> List<&2, Be.Edit<O()>>:
  La.Book.edits(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, La.Start(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Runtime.with, Bo.Own(o), f, ds), Op.Fresh.book(~Tune.limits(), f, ds))

def Homes(+rt: Ed.Runtime, +f: Nat, +ds: Book()) -> G.Reg(O()):
  La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, rt, f, ds)

def first.homes(+rt: Ed.Runtime, +f: Nat, +ds: Book()) ->
  {Homes(rt, f, ds) == G.Reg.edits(O(), La.Book.edits(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, La.Start(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Runtime.with, rt, f, ds), Op.Fresh.book(~Tune.limits(), f, ds)), Nil{}) : G.Reg(O())}:
  {==}

def first.fresh(+o: Bd.Own, +f: Nat, +ds: Book(), +ts: Turns(), eh: {Tn.Turns.homes(Ed.Runtime, Es.Obj(), ts) == Homes(Bo.Own(o), f, ds) : G.Reg(O())}) -> Bo.Fresh(First(o, f, ds), ts):
  (La.a_fresh_program_is_new(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Fs.names.found, Bo.Own(o), f, ds),
    Equal.trans(G.Reg(O()), G.Reg.edits(O(), First(o, f, ds), Nil{}), Homes(Bo.Own(o), f, ds), Tu.Turns.homes(Ed.Runtime, O(), ts),
      Equal.sym(G.Reg(O()), Homes(Bo.Own(o), f, ds), G.Reg.edits(O(), First(o, f, ds), Nil{}), first.homes(Bo.Own(o), f, ds)),
      Equal.sym(G.Reg(O()), Tn.Turns.homes(Ed.Runtime, Es.Obj(), ts), Homes(Bo.Own(o), f, ds), eh)))

def funs.app(fs: List<&2, Nt.Fun>, +r: O()) -> {List.append(&2, Cd.Body, C.Funs.bodies(fs, Nil{}), r) == C.Funs.bodies(fs, r) : O()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(O(), O(), x => Con{Cd.Fun.body(f), x}, List.append(&2, Cd.Body, C.Funs.bodies(rest, Nil{}), r), C.Funs.bodies(rest, r), funs.app(rest, r))

# the functions that the program starts with
def start.is(+o: Bd.Own, +fs: List<&2, Nt.Fun>) ->
  {List.append(&2, Cd.Body, Ed.Runtime.rt(Ed.Runtime.with(Bo.Own(o), fs)), Ed.Runtime.start(Ed.Runtime.with(Bo.Own(o), fs))) == C.Funs.bodies(Bd.Own.funs(~Tune.layout(), o), C.Funs.bodies(fs, Nil{})) : O()}:
  funs.app(Bd.Own.funs(~Tune.layout(), o), C.Funs.bodies(fs, Nil{}))

def Whole(+b: Bd.Book, ss: List<&2, Nt.Home>) -> Wk.Walk<Bd.Book, O()>:
  Wk.Program.walk(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(st => h => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, st, h)), Bd.Book.defs(b), ss, b)

def walk.bodies(w: Wk.Walk<Bd.Book, O()>, +r: O()) -> {Rl.Objects.first(La.Walk.edits(Es.Obj(), Bd.Book, w), r) == C.Walk.bodies(w, r) : O()}:
  match w:
    case Wk.Walk{_, +hs, _, +ts, _}:
      Ho.fresh.bodies(ts, hs, r)

def funs.walk(+o: Bd.Own, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> {C.Walk.bodies(Whole(Bd.Book{t, kn}, C.Bodies.homes(Start.funs(o, kn))), Start.funs(o, kn)) == Funs(o, t, kn) : O()}:
  {==}

def first.walk(+o: Bd.Own, +f: Nat, +ds: Book()) ->
  {Bo.Bodies(First(o, f, ds), Ed.Runtime.with(Bo.Own(o), Bd.Start.funs(Known.of(f, ds)))) ==
    Rl.Objects.first(La.Walk.edits(Es.Obj(), Bd.Book, Whole(Bd.Book{Bd.Defs.of(ds), Known.of(f, ds)}, Ed.Runtime.homes(Ed.Runtime.with(Bo.Own(o), Bd.Start.funs(Known.of(f, ds)))))),
      List.append(&2, Cd.Body, Ed.Runtime.rt(Ed.Runtime.with(Bo.Own(o), Bd.Start.funs(Known.of(f, ds)))), Ed.Runtime.start(Ed.Runtime.with(Bo.Own(o), Bd.Start.funs(Known.of(f, ds)))))) : O()}:
  {==}

# FACT: these edits make the functions of a fresh compile, in its order
def first.funs(+o: Bd.Own, +f: Nat, +ds: Book()) -> {Bo.Bodies(First(o, f, ds), La.Start(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Runtime.with, Bo.Own(o), f, ds)) == Funs(o, Bd.Defs.of(ds), Known.of(f, ds)) : O()}:
  +kn = Known.of(f, ds)
  +rt = Ed.Runtime.with(Bo.Own(o), Bd.Start.funs(kn))
  +w = Whole(Bd.Book{Bd.Defs.of(ds), kn}, Ed.Runtime.homes(rt))
  +r = List.append(&2, Cd.Body, Ed.Runtime.rt(rt), Ed.Runtime.start(rt))
  Equal.trans(O(), Bo.Bodies(First(o, f, ds), rt), Rl.Objects.first(La.Walk.edits(Es.Obj(), Bd.Book, w), r), Funs(o, Bd.Defs.of(ds), kn), first.walk(o, f, ds),
    Equal.trans(O(), Rl.Objects.first(La.Walk.edits(Es.Obj(), Bd.Book, w), r), C.Walk.bodies(w, r), Funs(o, Bd.Defs.of(ds), kn), walk.bodies(w, r),
      (%Equal.sym(O(), r, Start.funs(o, kn), start.is(o, Bd.Start.funs(kn))) : {C.Walk.bodies(w, _) == Funs(o, Bd.Defs.of(ds), kn) : O()};
       %Equal.sym(List<&2, Nt.Home>, Ed.Runtime.homes(rt), C.Bodies.homes(Start.funs(o, kn)), Ho.start.homes(o, Bd.Start.funs(kn))) : {C.Walk.bodies(Whole(Bd.Book{Bd.Defs.of(ds), kn}, _), Start.funs(o, kn)) == Funs(o, Bd.Defs.of(ds), kn) : O()};
       funs.walk(o, Bd.Defs.of(ds), kn))))

# The plain program
# -----------------

def put.bodies(w: Wk.Walk<Bd.Book, O()>, -b: Bd.Book, +r: O()) -> {C.Walk.bodies(Ws.put(w, b), r) == C.Walk.bodies(w, r) : O()}:
  match w:
    case Wk.Walk{_, _, _, _, _}:
      {==}

def whole.is(+b: Bd.Book, +ss: List<&2, Nt.Home>) -> {Ws.Whole(b, ss) == Whole(b, ss) : Wk.Walk<Bd.Book, O()>}:
  {==}

# FACT: both have the same functions in the same order
def plain.walk(+x: Ws.Case, +ss: List<&2, Nt.Home>, +r: O()) -> {C.Walk.bodies(Whole(Ws.Mine(x), ss), r) == C.Walk.bodies(Whole(Ws.Theirs(x), ss), r) : O()}:
  %whole.is(Ws.Mine(x), ss) : {C.Walk.bodies(_, r) == C.Walk.bodies(Whole(Ws.Theirs(x), ss), r) : O()}
  %whole.is(Ws.Theirs(x), ss) : {C.Walk.bodies(Ws.Whole(Ws.Mine(x), ss), r) == C.Walk.bodies(_, r) : O()}
  %put.bodies(Ws.Whole(Ws.Theirs(x), ss), Ws.Mine(x), r) : {C.Walk.bodies(Ws.Whole(Ws.Mine(x), ss), r) == _ : O()}
  Equal.cong(Wk.Walk<Bd.Book, O()>, O(), w => C.Walk.bodies(w, r), Ws.Whole(Ws.Mine(x), ss), Ws.put(Ws.Whole(Ws.Theirs(x), ss), Ws.Mine(x)),
    Ws.whole.twin(x, ss))

# they start alike
def start.obj(r: Ed.Runtime, +fs: List<&2, Nt.Fun>) -> {Ed.Runtime.start(Ed.Runtime.with(r, fs)) == C.Obj.of(fs) : O()}:
  match r:
    case Ed.Runtime{_, _, _, _, _}:
      {==}

def plain.start(+n: Seed(), +h: Ops(), +ds: Book(), +same: Op.Same(Es.Obj(), Ed.Linked, ds, h)) ->
  {C.Obj.of(Bd.Start.funs(Bd.Known.plain(Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, n))))) == C.Obj.of(Bd.Start.funs(Known.of(0n, ds))) : O()}:
  +fs = Bd.Start.funs(Bd.Known.plain(Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, n))))
  +gs = Bd.Start.funs(Known.of(0n, ds))
  +r = Co.Engine.runtime(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, n))
  %start.obj(r, fs) : {_ == C.Obj.of(gs) : O()}
  %start.obj(Rt(n), gs) : {Ed.Runtime.start(Ed.Runtime.with(r, fs)) == _ : O()}
  Equal.cong(Ed.Runtime, O(), x => Ed.Runtime.start(x), Ed.Runtime.with(r, fs), Ed.Runtime.with(Rt(n), gs),
    La.the_plain_start(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.with, ~Es.Link.none, n, h, ds, same))

# FACT: the plain program of the engine is that of a fresh compile
def plain.funs(+o: Bd.Own, +n: Seed(), +h: Ops(), +ds: Book(), +same: Op.Same(Es.Obj(), Ed.Linked, ds, h)) ->
  {Funs(o, Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, n)), Bd.Known.plain(Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, n)))) == Funs(o, Bd.Defs.of(ds), Known.of(0n, ds)) : O()}:
  +t = Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, n))
  +kn = Bd.Known.plain(Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, n)))
  +k0 = Known.of(0n, ds)
  +rs = Bd.Own.funs(~Tune.layout(), o)
  +s = C.Funs.bodies(rs, C.Obj.of(Bd.Start.funs(k0)))
  %funs.walk(o, t, kn) : {_ == Funs(o, Bd.Defs.of(ds), k0) : O()}
  %funs.walk(o, Bd.Defs.of(ds), k0) : {C.Walk.bodies(Whole(Bd.Book{t, kn}, C.Bodies.homes(Start.funs(o, kn))), Start.funs(o, kn)) == _ : O()}
  %Equal.sym(O(), C.Obj.of(Bd.Start.funs(kn)), C.Obj.of(Bd.Start.funs(k0)), plain.start(n, h, ds, same)) :
    {C.Walk.bodies(Whole(Bd.Book{t, kn}, C.Bodies.homes(C.Funs.bodies(rs, _))), C.Funs.bodies(rs, _)) == C.Walk.bodies(Whole(Bd.Book{Bd.Defs.of(ds), k0}, C.Bodies.homes(s)), s) : O()}
  plain.walk(Ws.Case{n, h, ds, same}, C.Bodies.homes(s), s)

# The bytes
# ---------

def Bytes() -> Data: Re.Bytes()

def Fast(+bs: O()) -> Maybe<&2, Bytes()>:
  C.Bodies.bytes.of(Lk.Box{}, bs, C.Locals.few())

def Plain(+bs: O()) -> Maybe<&2, Bytes()>:
  C.Bodies.bytes.of(Lk.Box{}, bs, C.Locals.most.of(Lk.Box{}))

def Status(o: Bd.Own) -> Bytes():
  C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}), Nt.Status.memory())

# what the fresh build makes of its functions, and of those without the optimizer
def Made(fast: Maybe<&2, Bytes()>, plain: Maybe<&2, Bytes()>, status: Bytes()) -> Bytes():
  Maybe.default(&2, Bytes(), fast, Maybe.default(&2, Bytes(), plain, status))

def build.if(fast: Maybe<&2, Bytes()>, plain: Maybe<&2, Bytes()>, -status: Bytes()) -> {Bd.Module.first(fast, u => Bd.Module.first(plain, v => status)) == Made(fast, plain, status) : Bytes()}:
  match fast plain:
    case Some{_} _:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def build.open(+o: Bd.Own, +f: Nat, +ds: Book()) ->
  {Bd.Module.first(Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds))), u => Bd.Module.first(Plain(Funs(o, Bd.Defs.of(ds), Bd.Known.plain(Known.of(f, ds)))), v => Status(o))) == C.Book.build(Lk.Box{}, o, f, ds) : Bytes()}:
  {==}

def plain.known(+f: Nat, +ds: Book()) -> {Known.of(0n, ds) == Bd.Known.plain(Known.of(f, ds)) : Bd.Known}:
  {==}

def build.is(+o: Bd.Own, +f: Nat, +ds: Book()) ->
  {Made(Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds))), Plain(Funs(o, Bd.Defs.of(ds), Known.of(0n, ds))), Status(o)) == C.Book.build(Lk.Box{}, o, f, ds) : Bytes()}:
  %build.open(o, f, ds) : {Made(Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds))), Plain(Funs(o, Bd.Defs.of(ds), Known.of(0n, ds))), Status(o)) == _ : Bytes()}
  %plain.known(f, ds) : {Made(Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds))), Plain(Funs(o, Bd.Defs.of(ds), Known.of(0n, ds))), Status(o)) == Bd.Module.first(Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds))), u => Bd.Module.first(Plain(Funs(o, Bd.Defs.of(ds), _)), v => Status(o))) : Bytes()}
  Equal.sym(Bytes(), Bd.Module.first(Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds))), u => Bd.Module.first(Plain(Funs(o, Bd.Defs.of(ds), Known.of(0n, ds))), v => Status(o))),
    Made(Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds))), Plain(Funs(o, Bd.Defs.of(ds), Known.of(0n, ds))), Status(o)),
    build.if(Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds))), Plain(Funs(o, Bd.Defs.of(ds), Known.of(0n, ds))), Status(o)))

def made.some(m: Maybe<&2, Bytes()>, -p: Maybe<&2, Bytes()>, -s: Bytes(), e: {Maybe.is_some(&2, Bytes(), m) == True{} : Bool}) -> {m == Some{Made(m, p, s)} : Maybe<&2, Bytes()>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff({None{} == Some{Made(None{}, p, s)} : Maybe<&2, Bytes()>}, e)

def made.none(m: Maybe<&2, Bytes()>, +p: Maybe<&2, Bytes()>, +s: Bytes(), e: {Maybe.is_some(&2, Bytes(), m) == False{} : Bool}) -> {Maybe.default(&2, Bytes(), p, s) == Made(m, p, s) : Bytes()}:
  match m:
    case Some{+b}:
      K.ft({Maybe.default(&2, Bytes(), p, s) == Made(Some{b}, p, s) : Bytes()}, e)
    case None{}:
      {==}

# The host after a compile
# ------------------------

def Seeded(+o: Bd.Own, +f: Nat) -> Seed():
  Op.Seed{f, Bo.Own(o)}

def Same(+o: Bd.Own, +f: Nat, +ds: Book(), +a: Bytes()) -> Type:
  Re.Same(o, f, ds, a, E.Fresh(o, f, ds))

# the program fits
def good.true(+o: Bd.Own, +f: Nat, +ds: Book(), +a: Bytes(), +fits: {Maybe.is_some(&2, Bytes(), Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds)))) == True{} : Bool},
  m: Re.Moved(U32.from_nat(Lk.Bodies.top(Funs(o, Bd.Defs.of(ds), Known.of(f, ds)), 8n)), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Funs(o, Bd.Defs.of(ds), Known.of(f, ds))}, a)) -> Same(o, f, ds, a):
  +bs = Funs(o, Bd.Defs.of(ds), Known.of(f, ds))
  +p = Plain(Funs(o, Bd.Defs.of(ds), Known.of(0n, ds)))
  ({==}, Inr{Inl{((%build.is(o, f, ds) : {Fast(bs) == Some{_} : Maybe<&2, Bytes()>}; made.some(Fast(bs), p, Status(o), fits)), m)}})

# it does not
def good.false(+o: Bd.Own, +f: Nat, +ds: Book(), +h: Ops(), +host: J.Host, +same: Op.Same(Es.Obj(), Ed.Linked, ds, h), +fits: {Maybe.is_some(&2, Bytes(), Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds)))) == False{} : Bool}, s8: Bw.S8()) ->
  Same(o, f, ds, J.Host.bytes(J.Host.applies(Ed.Plain.patches(Bo.Own(o), Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, Seeded(o, f))), Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, Seeded(o, f)))), host))):
  +t = Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, Seeded(o, f)))
  +kn = Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(h, Seeded(o, f)))
  +fs = Funs(o, Bd.Defs.of(ds), Known.of(0n, ds))
  +m = Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds)))
  ({==}, Inl{Equal.trans(Bytes(), J.Host.bytes(J.Host.applies(Ed.Plain.patches(Bo.Own(o), t, kn), host)), Maybe.default(&2, Bytes(), Plain(Funs(o, t, Bd.Known.plain(kn))), Status(o)), E.Fresh(o, f, ds), s8(o, t, kn, host),
    (%Equal.sym(O(), Funs(o, t, Bd.Known.plain(kn)), fs, plain.funs(o, Seeded(o, f), h, ds, same)) : {Maybe.default(&2, Bytes(), Plain(_), Status(o)) == E.Fresh(o, f, ds) : Bytes()};
     %build.is(o, f, ds) : {Maybe.default(&2, Bytes(), Plain(fs), Status(o)) == _ : Bytes()};
     made.none(m, Plain(fs), Status(o), fits)))})

# the engine's own parts do not depend on its last program
def with.plain(st: Es.Engine(), -la: Co.Last<Es.Obj(), Ed.Linked>) ->
  {Ed.Plain.patches(Co.Engine.runtime(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, st, la)), Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, st, la)), Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, st, la))) ==
    Ed.Plain.patches(Co.Engine.runtime(Ed.Runtime, Es.Obj(), Ed.Linked, st), Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, st), Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, st)) : List<&2, Ed.Patch>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def false.patches(+qs: List<&2, Ed.Patch>, +st: Es.Engine(), +n: Seed(), +g: Ops(), +la: Co.Last<Es.Obj(), Ed.Linked>, e1: {st == Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la) : Es.Engine()}) ->
  {Patches(Wf.end(Co.Compiled{qs, st, False{}})) == Ed.Plain.patches(Rt(n), Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n)), Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n))) : List<&2, Ed.Patch>}:
  +r = Wf.run(g, n)
  %Equal.sym(Es.Engine(), st, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, r, la), e1) : {Patches(Wf.end(Co.Compiled{qs, _, False{}})) == Ed.Plain.patches(Rt(n), Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, r), Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, r)) : List<&2, Ed.Patch>}
  %Fr.runtime.ok(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n) :
    {Patches(Wf.end(Co.Compiled{qs, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, r, la), False{}})) == Ed.Plain.patches(_, Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, r), Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, r)) : List<&2, Ed.Patch>}
  with.plain(r, la)

def same.book(-ds: Book(), -g: Ops(), -h: Ops(), e: {book(g) == book(h) : Book()}, s: Op.Same(Es.Obj(), Ed.Linked, ds, h)) -> Op.Same(Es.Obj(), Ed.Linked, ds, g):
  %Equal.sym(Book(), book(g), book(h), e) : Is.Books.same(ds, _)
  s

def good.if(ok: Bool, +qs: List<&2, Ed.Patch>, +st: Es.Engine(), +o: Bd.Own, +f: Nat, +ds: Book(), +g: Ops(), +la: Co.Last<Es.Obj(), Ed.Linked>, +t: Bo.Turn(), +us: Turns(), +ts: Turns(), +h0: J.Host,
  e1: {st == Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, Seeded(o, f)), la) : Es.Engine()}, same: Op.Same(Es.Obj(), Ed.Linked, ds, g), a: La.After(Ed.Runtime, Es.Obj(), us, ts),
  eq: {qs == Tu.Out.patches(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))) : List<&2, Ed.Patch>}, eo: {ok == Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))) : Bool},
  asked: Bo.Asked(t, us, Bo.Own(o)), r: Bo.Right(us, Bo.Own(o)), fresh: Bo.Fresh(First(o, f, ds), Con{t, us}),
  +ef: {Bo.Bodies(First(o, f, ds), Tu.Turn.runtime(Ed.Runtime, O(), t)) == Funs(o, Bd.Defs.of(ds), Known.of(f, ds)) : O()},
  fits: {Maybe.is_some(&2, Bytes(), Fast(Funs(o, Bd.Defs.of(ds), Known.of(f, ds)))) == ok : Bool}, s7: Bw.S7(), s8: Bw.S8()) ->
  Same(o, f, ds, J.Host.bytes(Next(Wf.end(Co.Compiled{qs, st, ok}), Bo.Host(ts, Bo.Own(o), h0)))):
  match ok:
    case True{}:
      +b0 = Before(us, ts, Bo.Own(o), h0)
      %Equal.sym(List<&2, Ed.Patch>, qs, Tu.Out.patches(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))), eq) : Same(o, f, ds, J.Host.bytes(J.Host.applies(_, Bo.Host(ts, Bo.Own(o), h0))))
      %host.after(t, us, ts, Bo.Own(o), h0, a) : Same(o, f, ds, J.Host.bytes(_))
      good.true(o, f, ds, J.Host.bytes(Bo.Host(Con{t, us}, Bo.Own(o), b0)), fits,
        (%ef : Re.Moved(U32.from_nat(Lk.Bodies.top(_, 8n)), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), _}, J.Host.bytes(Bo.Host(Con{t, us}, Bo.Own(o), b0)));
         s7(o, t, us, First(o, f, ds), b0, (asked, (Equal.sym(Bool, True{}, Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))), eo), r)), fresh)))
    case False{}:
      %Equal.sym(List<&2, Ed.Patch>, Patches(Wf.end(Co.Compiled{qs, st, False{}})), Ed.Plain.patches(Rt(Seeded(o, f)), Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, Seeded(o, f))), Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, Seeded(o, f)))), false.patches(qs, st, Seeded(o, f), g, la, e1)) :
        Same(o, f, ds, J.Host.bytes(J.Host.applies(_, Bo.Host(ts, Bo.Own(o), h0))))
      good.false(o, f, ds, g, Bo.Host(ts, Bo.Own(o), h0), same, fits, s8)

def good.ends(c: Tried(), +o: Bd.Own, +f: Nat, +h: Ops(), +ds: Book(), +ts: Turns(), +h0: J.Host, +same: Op.Same(Es.Obj(), Ed.Linked, ds, h), e: Ends(c, Seeded(o, f), h, ds, ts), s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) ->
  Same(o, f, ds, J.Host.bytes(Next(Wf.end(c), Bo.Host(ts, Bo.Own(o), h0)))):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      (+g, (+la, (+t, (+us, (e1, (eb, (a, (eq, (eo0, (+asked, (r0, (_, (+er, (eh, _)))))))))))))) = e
      +eo = {(%out.is(t, us, Bo.Own(o)) : {ok == Tu.Out.fits(Ed.Linked, Ed.Patch, _) : Bool}; eo0) : {ok == Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))) : Bool}}
      +r = {right.is(us, Bo.Own(o), r0) : Bo.Right(us, Bo.Own(o))}
      +fe = First(o, f, ds)
      +fresh = {first.fresh(o, f, ds, Con{t, us}, eh) : Bo.Fresh(fe, Con{t, us})}
      +ef = {(%Equal.sym(Ed.Runtime, Tn.Turn.runtime(Ed.Runtime, Es.Obj(), t), La.Start(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Runtime.with, Bo.Own(o), f, ds), er) : {Bo.Bodies(fe, _) == Funs(o, Bd.Defs.of(ds), Known.of(f, ds)) : O()}; first.funs(o, f, ds)) :
        {Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, O(), t)) == Funs(o, Bd.Defs.of(ds), Known.of(f, ds)) : O()}}
      good.if(ok, qs, st, o, f, ds, g, la, t, us, ts, h0, e1, same.book(ds, g, h, eb, same), a, (%out.is(t, us, Bo.Own(o)) : {qs == Tu.Out.patches(Ed.Linked, Ed.Patch, _) : List<&2, Ed.Patch>}; eq), eo, asked, r, fresh, ef,
        (%ef : {Maybe.is_some(&2, Bytes(), Fast(_)) == ok : Bool};
         %Equal.sym(Bool, ok, Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))), eo) : {Maybe.is_some(&2, Bytes(), Fast(Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, O(), t)))) == _ : Bool};
         Equal.sym(Bool, Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))), Maybe.is_some(&2, Bytes(), Fast(Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, O(), t)))), s6(o, t, us, fe, r, asked, fresh))), s7, s8)

# FACT: after a compile the host has the program of a fresh compile of ds, moved. ds: any book with the defs of the engine
def good(+st: Es.Engine(), +h: J.Host, +o: Bd.Own, +f: Nat, +b: Book(), +ds: Book(), same: Is.Books.same(ds, b), q: Held(st, h, Seeded(o, f), b), s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) ->
  Same(o, f, ds, J.Host.bytes(Next(Es.Engine.compile(st), h))):
  (+g, (+us, (+h0, (+e, (kept, (+eb, eh)))))) = q
  +sm = {(%Equal.sym(Book(), book(g), b, eb) : Is.Books.same(ds, _); same) : Op.Same(Es.Obj(), Ed.Linked, ds, g)}
  %eh : Same(o, f, ds, J.Host.bytes(Next(Es.Engine.compile(st), _)))
  %Equal.sym(Es.Engine(), st, Wf.run(g, Seeded(o, f)), e) : Same(o, f, ds, J.Host.bytes(Next(Es.Engine.compile(_), Bo.Host(us, Bo.Own(o), h0))))
  %Wf.compile.is(Wf.run(g, Seeded(o, f))) : Same(o, f, ds, J.Host.bytes(Next(_, Bo.Host(us, Bo.Own(o), h0))))
  good.ends(Wf.try(Wf.run(g, Seeded(o, f))), o, f, g, ds, us, h0, sm, turned(Seeded(o, f), g, ds, us, sm, kept), s6, s7, s8)

# Any steps
# ---------

def compile.is(c: Es.Compiled(), +h: J.Host) -> {E.Compiled(c, h) == Sg.Session{Wf.Compiled.engine(c), Next(c, h)} : Sg.Session<Es.Engine(), J.Host>}:
  match c:
    case Co.Compiled{_, _, _}:
      {==}

def History(xs: List<&2, Is.Step>, s: Sg.Session<Es.Engine(), J.Host>) -> Bytes():
  Sg.History(~Es.Engine(), ~J.Host, ~Es.Engine.load, ~Es.Engine.edit, ~E.Compile, ~J.Host.bytes, xs, s)

def steps.good(xs: List<&2, Is.Step>, +st: Es.Engine(), +h: J.Host, +o: Bd.Own, +f: Nat, +b: Book(), +ds: Book(), same: Is.Books.same(ds, Is.Book.steps(xs, b)), q: Held(st, h, Seeded(o, f), b), s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) ->
  Same(o, f, ds, History(xs, Sg.Session{st, h})):
  match xs:
    case Nil{}:
      %Equal.sym(Sg.Session<Es.Engine(), J.Host>, E.Compiled(Es.Engine.compile(st), h), Sg.Session{Wf.Compiled.engine(Es.Engine.compile(st)), Next(Es.Engine.compile(st), h)}, compile.is(Es.Engine.compile(st), h)) :
        Same(o, f, ds, Sg.Session.bytes(~Es.Engine(), ~J.Host, ~J.Host.bytes, _))
      good(st, h, o, f, b, ds, same, q, s6, s7, s8)
    case Con{Is.Step.load{+es}, +rest}:
      steps.good(rest, Es.Engine.load(es, st), h, o, f, es, ds, same, held.move(Mv.Move.load{es}, st, h, Seeded(o, f), b, q), s6, s7, s8)
    case Con{Is.Step.edit{+es}, +rest}:
      steps.good(rest, Es.Engine.edit(es, st), h, o, f, Is.Book.steps([Is.Step.edit{es}], b), ds, same, held.move(Mv.Move.edit{es}, st, h, Seeded(o, f), b, q), s6, s7, s8)
    case Con{Is.Step.compile{}, +rest}:
      %Equal.sym(Sg.Session<Es.Engine(), J.Host>, E.Compiled(Es.Engine.compile(st), h), Sg.Session{Wf.Compiled.engine(Es.Engine.compile(st)), Next(Es.Engine.compile(st), h)}, compile.is(Es.Engine.compile(st), h)) :
        Same(o, f, ds, History(rest, _))
      steps.good(rest, Wf.Compiled.engine(Es.Engine.compile(st)), Next(Es.Engine.compile(st), h), o, f, b, ds, same, held.compile(st, h, Seeded(o, f), b, q), s6, s7, s8)

def none.host() -> J.Host:
  J.Host{Nil{}, Nil{}, Bt.BitTree.none{}, 0n}

# LAW, incremental equals fresh, when the linker does what the border says
def incremental(s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) -> Sg.Incremental(~E.After, ~E.Fresh, ~Re.Same):
  +o => +n => +xs => +ds => +eq =>
    steps.good(xs, Es.Engine.open(Bo.Own(o), n), none.host(), o, n, Nil{}, ds, eq, held.open(Bo.Own(o), n, none.host()), s6, s7, s8)
