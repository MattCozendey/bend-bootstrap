# Drive: the first step of a turn
# ===============================
#
# The first turn starts with the first block of the program's start, which gets the input. A
# later one calls the function that waited. K is there from the start on, and it held the
# same values.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as Li
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/proofs/whole.bend as WN
import ../../Code/spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ../../Build/proofs/whole.bend as Bw
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_nat.bend as W
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./step_enter.bend as En
import ./step_app.bend as Ap
import ./step_end.bend as Se
import ./turn_input.bend as Ti
import ./turn_last.bend as Tl
import ./run_prog_has.bend as Ph

# K holds w words at the start of its run
def first.held(+E: D.Env, -s: Cd.Step, +w: Nat, +c: Nat, +v: Nat, l: W.Le(v, Nat.add(c, w))) -> R.Held(R.Cx{E, s, w, 0n, Nil{}, False{}}, 0n, c, v):
  (True{}, (w, ({==}, l)))

# A function that waited
# ----------------------

def own.with(fd: Bool, +g: Cd.Val) -> {W.own(N.Val.with(fd, g)) == W.own(g) : Nat}:
  match fd:
    case True{}:
      WN.vwords(g, False{})
    case False{}:
      {==}

def call.run(+E: D.Env, +g: Cd.Val, +i: List<&2, Word(8n)>) -> R.Cx:
  R.Cx{E, Cd.Step.app(D.Env.defs(E), False{}, g, Ti.bytes(i), Nil{}), Nat.add(W.own(g), W.own(Ti.bytes(i))), 0n, Nil{}, False{}}

def call.begins(+p: Fs.Prog, +E: D.Env, has: S.Has(p, E), +f: Fl.Val, +g: Cd.Val, +i: List<&2, Word(8n)>, w: B.Waiting.raw(Some{f}, Some{g}, E, p)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(Some{f}, i)), p, call.run(E, g, i), 0n, 8n):
  (+d, (+t, h)) = w
  +a = Fs.Bytes.val(i)
  +y = Ti.bytes(i)
  +bs = Fs.Prog.blocks(p)
  Se.step.mk(bs, Fs.Turn.start(Some{f}, i), Fl.Step.app(bs, False{}, f, a, Nil{}), p, call.run(E, g, i), 0n, 8n, Equal.trans(Bool, Fl.Val.is_term(f), Ks.Val.is_term(g), True{}, V.val.term(E, f, g, d), t), {==},
    Ap.app.goes(p, call.run(E, g, i), has, f, a, False{}, Nil{}, g, y, Nil{}, 0n, 8n, Tl.within.ok(f, E, p, h), d, Ti.input(E, i), Ti.bytes.term(i), ({==}, {==}),
      (0n, ((False{}, ({==}, {==})), ({==}, first.held(E, Cd.Step.app(D.Env.defs(E), False{}, g, y, Nil{}), Nat.add(W.own(g), W.own(y)), 0n, Nat.add(W.own(g), Nat.add(W.own(y), 0n)),
        W.le.add(W.own(g), W.own(g), Nat.add(W.own(y), 0n), W.own(y), W.le.refl(W.own(g)), Li.eq.le(Nat.add(W.own(y), 0n), W.own(y), Kt.add.zero(W.own(y))))))))))

# The first turn
# --------------

# the function where a program starts
def start.fn() -> Nt.Fn:
  Nt.Fn.rt{Fs.Prog.start()}

# the template of its block
def start.tpl(+ds: List<&2, Bk.Def>) -> Dr.Tpl:
  Dr.Tpl{Fl.Way.run{}, Dr.Body.go{Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main()), [Dr.Sym.nam{0n}], Nil{}, 1n}, Dr.Tab.args(1n), True{}}

# the blocks for the calls of the defs come before it, and have other names
def find.skip(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Nat) -> {D.Spec.find(List.append(&2, D.Spec, B.Entries.specs(kd, ds), ts), Nt.Fn.rt{u}) == D.Spec.find(ts, Nt.Fn.rt{u}) : Maybe<&2, Dr.Tpl>}:
  match kd:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      find.skip(rest, ds, ts, u)

def gets.skip(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Nat) -> {D.Specs.gets(List.append(&2, D.Spec, B.Entries.specs(kd, ds), ts), Nt.Fn.rt{u}) == D.Specs.gets(ts, Nt.Fn.rt{u}) : D.Fit}:
  match kd:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      gets.skip(rest, ds, ts, u)

def gives.skip(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Nat) -> {N.Specs.gives(List.append(&2, D.Spec, B.Entries.specs(kd, ds), ts), Nt.Fn.rt{u}) == N.Specs.gives(ts, Nt.Fn.rt{u}) : Bool}:
  match kd:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      gives.skip(rest, ds, ts, u)

# the templates after those of the calls
def others(~limits: Cfg.Limits, n: Nat, +ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>) -> List<&2, D.Spec>:
  List.append(&2, D.Spec, B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds))

def start.spec(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> {D.Spec.at(B.Book.env(~limits, n, ds, hs), start.fn()) == Some{start.tpl(ds)} : Maybe<&2, Dr.Tpl>}:
  find.skip(Bw.Book.made(ds), ds, others(~limits, n, ds, hs), Fs.Prog.start())

def start.gets(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> {D.Fn.gets(B.Book.env(~limits, n, ds, hs), start.fn()) == D.Fit.of{False{}, [0n]} : D.Fit}:
  gets.skip(Bw.Book.made(ds), ds, others(~limits, n, ds, hs), Fs.Prog.start())

def start.gives(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> {N.Fn.gives(B.Book.env(~limits, n, ds, hs), start.fn()) == False{} : Bool}:
  %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(B.Book.env(~limits, n, ds, hs), start.fn()), Some{start.tpl(ds)}, start.spec(~limits, n, ds, hs)) :
    {N.Tpl.gives(_, z => N.Fn.said(start.fn(), y => N.Specs.gives(N.Env.specs(B.Book.env(~limits, n, ds, hs)), start.fn()))) == False{} : Bool}
  gives.skip(Bw.Book.made(ds), ds, others(~limits, n, ds, hs), Fs.Prog.start())

def start.run(+E: D.Env, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> R.Cx:
  R.Cx{E, Sp.Book.begin(ds, i), W.own(Ti.bytes(i)), 0n, Nil{}, False{}}

# the values of the first block, and of K there
def start.env(i: List<&2, Word(8n)>) -> Fl.Val:
  Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}

def start.list(i: List<&2, Word(8n)>) -> Cd.Val:
  Cd.Val.con{Ti.bytes(i), Cd.Val.nil{}}

def start.den(+E: D.Env, +i: List<&2, Word(8n)>) -> R.Is(D.Val.den(E, start.env(i)), start.list(i)):
  Vk.con.mk(D.Val.den(E, Fs.Bytes.val(i)), Some{Cd.Val.nil{}}, Ti.bytes(i), Cd.Val.nil{}, Ti.input(E, i), {==})

def when.mk(-ok: Bool, -v: Unit -> Maybe<&2, Cd.Step>, -s: Cd.Step, h: R.True(ok), g: {v(Unit{}) == Some{s} : Maybe<&2, Cd.Step>}) -> {D.Step.when(ok, v) == Some{s} : Maybe<&2, Cd.Step>}:
  %Equal.sym(Bool, ok, True{}, h) : {D.Step.when(_, v) == Some{s} : Maybe<&2, Cd.Step>}
  g

def start.pos(+E: D.Env, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> {D.Tpl.pos.if(D.Fit.of{False{}, [0n]}, start.tpl(ds), E, start.env(i), Nil{}) == Some{Sp.Book.begin(ds, i)} : Maybe<&2, Cd.Step>}:
  +b = {Dr.Body.go{Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main()), [Dr.Sym.nam{0n}], Nil{}, 1n} : Dr.Body}
  +l = {D.Fit.of{False{}, [0n]} : D.Fit}
  +ys = start.list(i)
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, start.env(i)), Some{ys}, start.den(E, i)) : {D.Tpl.pos.of(_, l, b, Dr.Tab.args(1n), D.Env.defs(E), start.env(i), Nil{}) == Some{Sp.Book.begin(ds, i)} : Maybe<&2, Cd.Step>}
  when.mk(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(False{}, Dr.Tab.args(1n), start.env(i))), u => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), Dr.Tab.args(1n), D.Rho.of(ys)), Nil{}), Sp.Book.begin(ds, i),
    K.and.i(D.Vals.fit(l, ys), True{}, K.and.i(Ks.Val.is_term(Ti.bytes(i)), True{}, Ti.bytes.term(i), {==}), {==}), {==})

# the word of the environment, and those of the input
def start.size(+i: List<&2, Word(8n)>) -> W.Le(Nat.add(W.one(Ti.bytes(i)), 0n), 1n+W.own(Ti.bytes(i))):
  Li.eq.le(Nat.add(W.one(Ti.bytes(i)), 0n), 1n+W.own(Ti.bytes(i)), Equal.trans(Nat, Nat.add(W.one(Ti.bytes(i)), 0n), W.one(Ti.bytes(i)), 1n+W.own(Ti.bytes(i)), Kt.add.zero(W.one(Ti.bytes(i))), W.one.term(Ti.bytes(i), Ti.bytes.term(i))))

def start.words(+E: D.Env, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> W.Le(D.Tpl.words(start.tpl(ds), E, start.env(i), Nil{}), 4n+W.own(Ti.bytes(i))):
  +b = {Dr.Body.go{Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main()), [Dr.Sym.nam{0n}], Nil{}, 1n} : Dr.Body}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, start.env(i)), Some{start.list(i)}, start.den(E, i)) : W.Le(D.Tpl.words.of(_, Fl.Way.run{}, b, Dr.Tab.args(1n), D.Env.defs(E), Nil{}), 4n+W.own(Ti.bytes(i)))
  W.le.trans(Nat.add(W.one(Ti.bytes(i)), 0n), 1n+W.own(Ti.bytes(i)), 4n+W.own(Ti.bytes(i)), start.size(i), W.le.more(3n, W.own(Ti.bytes(i))))

def start.place(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +i: List<&2, Word(8n)>) -> N.Place(D.Fn.gets(B.Book.env(~limits, n, ds, hs), start.fn()), start.tpl(ds), start.run(B.Book.env(~limits, n, ds, hs), ds, i), 0n, start.env(i), Nil{}):
  +E = B.Book.env(~limits, n, ds, hs)
  +w = W.own(Ti.bytes(i))
  ((%Equal.sym(D.Fit, D.Fn.gets(E, start.fn()), D.Fit.of{False{}, [0n]}, start.gets(~limits, n, ds, hs)) : {D.Tpl.pos.if(_, start.tpl(ds), E, start.env(i), Nil{}) == Some{Sp.Book.begin(ds, i)} : Maybe<&2, Cd.Step>}; start.pos(E, ds, i)),
    (first.held(E, Sp.Book.begin(ds, i), w, 4n, D.Tpl.words(start.tpl(ds), E, start.env(i), Nil{}), start.words(E, ds, i)),
      (start.list(i), (start.den(E, i), first.held(E, Sp.Book.begin(ds, i), w, 5n, R.Gives(start.list(i), Nil{}),
        W.le.trans(R.Gives(start.list(i), Nil{}), 1n+w, 5n+w, start.size(i), W.le.more(4n, w)))))))

def start.begins(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +i: List<&2, Word(8n)>) -> N.Begins(start.fn(), start.tpl(ds), start.run(B.Book.env(~limits, n, ds, hs), ds, i), 0n, start.env(i), Nil{}, Nil{}):
  +E = B.Book.env(~limits, n, ds, hs)
  (start.spec(~limits, n, ds, hs), ((%Equal.sym(Bool, N.Fn.gives(E, start.fn()), False{}, start.gives(~limits, n, ds, hs)) : N.Below(E, _, Nil{}, Nil{}); ({==}, {==})), (start.place(~limits, n, ds, hs, i), Unit{})))

def jump.begins(~limits: Cfg.Limits, +p: Fs.Prog, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, has: S.Has(p, B.Book.env(~limits, n, ds, hs)), +i: List<&2, Word(8n)>) ->
  S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(None{}, i)), p, start.run(B.Book.env(~limits, n, ds, hs), ds, i), 0n, 8n):
  +E = B.Book.env(~limits, n, ds, hs)
  +bs = Fs.Prog.blocks(p)
  Se.step.mk(bs, Fs.Turn.start(None{}, i), Fl.Step.enter(Fl.Block.find(bs, start.fn()), Fl.Way.run{}, start.env(i), Nil{}), p, start.run(E, ds, i), 0n, 8n, {==}, {==},
    En.enter.right(p, start.run(E, ds, i), start.fn(), start.tpl(ds), Fl.Way.run{}, start.env(i), Nil{}, Nil{}, 0n, 0n, 8n, En.found(p, E, has, start.fn(), start.tpl(ds), {==}, start.spec(~limits, n, ds, hs)), {==}, {==}, {==}, start.begins(~limits, n, ds, hs, i)))

# The law
# -------

def begins(~limits: Cfg.Limits, k: Maybe<&2, Fl.Val>, u: Maybe<&2, Cd.Val>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(~limits, n, ds, hs), h: B.Waiting(k, u, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs)), +i: List<&2, Word(8n)>) ->
  S.Step.right(Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)), Fs.Turn.start(k, i)), Bp.Book.prog(~limits, n, ds, hs), B.Turn.cx(B.Book.env(~limits, n, ds, hs), u, i), 0n, 8n):
  match k u:
    case Some{+f} Some{+g}:
      +p = Bp.Book.prog(~limits, n, ds, hs)
      +E = B.Book.env(~limits, n, ds, hs)
      +g2 = N.Val.with(Bw.Book.found(ds), g)
      %own.with(Bw.Book.found(ds), g) : S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(Some{f}, i)), p, R.Cx{E, Cd.Step.app(Bw.Book.made(ds), False{}, g2, Ti.bytes(i), Nil{}), Nat.add(_, W.own(Ti.bytes(i))), 0n, Nil{}, False{}}, 0n, 8n)
      call.begins(p, E, B.book.has(~limits, n, ds, hs, ok), f, g2, i, h)
    case None{} None{}:
      jump.begins(~limits, Bp.Book.prog(~limits, n, ds, hs), n, ds, hs, B.book.has(~limits, n, ds, hs, ok), i)
    case Some{+f} None{}:
      Empty.absurd(S.Step.right(Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)), Fs.Turn.start(Some{f}, i)), Bp.Book.prog(~limits, n, ds, hs), B.Turn.cx(B.Book.env(~limits, n, ds, hs), None{}, i), 0n, 8n), h)
    case None{} Some{+g}:
      Empty.absurd(S.Step.right(Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)), Fs.Turn.start(None{}, i)), Bp.Book.prog(~limits, n, ds, hs), B.Turn.cx(B.Book.env(~limits, n, ds, hs), Some{g}, i), 0n, 8n), h)

def B.turn.begins(limits, n, ds, hs, ok, js, k, u, w, h, i):
  begins(~limits, k, u, n, ds, hs, ok, h, i)
