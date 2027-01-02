# Drive: the first step of a turn
# ===============================
#
# The first turn starts with the first block of the program's start, which gets the input. A
# later one calls the function that waited. K is there from the start on, and it held the
# same values.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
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
import ./whole_prim.bend as Wp
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/kit.bend as K1
import ./code_sym.bend as Scode_s
import ./terms.bend as Te

# K holds w words at the start of its run
def first.held(+E: D.Env, -s: Cd.Step, +w: Nat, +c: Nat, +v: Nat, l: W.Le(v, Nat.add(c, w))) -> R.Held(R.Cx{E, s, w, 0n, Nil{}, False{}}, 0n, c, v):
  (True{}, (w, ({==}, l)))

# A function that waited
# ----------------------

def own.with(fd: Bool, +g: Cd.Val) -> {W.own(N.Val.with(fd, g)) == W.own(g) : Nat}:
  match fd:
    case True{}:
      Wp.vwords.all(g, False{})
    case False{}:
      {==}

def call.run(+E: D.Env, +g: Cd.Val, +i: List<&2, Word(8n)>) -> R.Cx:
  R.Cx{E, Cd.Step.app(D.Env.defs(E), False{}, g, Ti.bytes(i), Nil{}), Nat.add(W.own(g), W.own(Ti.bytes(i))), 0n, Nil{}, False{}}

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
    case Con{_, +rest}:
      find.skip(rest, ds, ts, u)

def gets.skip(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Nat) -> {D.Specs.gets(List.append(&2, D.Spec, B.Entries.specs(kd, ds), ts), Nt.Fn.rt{u}) == D.Specs.gets(ts, Nt.Fn.rt{u}) : D.Fit}:
  match kd:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      gets.skip(rest, ds, ts, u)

def gives.skip(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Nat) -> {N.Specs.gives(List.append(&2, D.Spec, B.Entries.specs(kd, ds), ts), Nt.Fn.rt{u}) == N.Specs.gives(ts, Nt.Fn.rt{u}) : Bool}:
  match kd:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      gives.skip(rest, ds, ts, u)

# the templates after those of the calls
def others(n: Nat, +ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>) -> List<&2, D.Spec>:
  B.append.specs(ds, hs, n)

def start.spec(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> {D.Spec.at(B.Book.env(n, ds, hs), start.fn()) == Some{start.tpl(ds)} : Maybe<&2, Dr.Tpl>}:
  find.skip(Bw.Book.made(ds), ds, others(n, ds, hs), Fs.Prog.start())

def start.run(+E: D.Env, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> R.Cx:
  R.Cx{E, Sp.Book.begin(ds, i), W.own(Ti.bytes(i)), 0n, Nil{}, False{}}

# the values of the first block, and of K there
def start.env(i: List<&2, Word(8n)>) -> Fl.Val:
  Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}

def start.list(i: List<&2, Word(8n)>) -> Cd.Val:
  Cd.Val.con{Ti.bytes(i), Cd.Val.nil{}}

def start.den(+E: D.Env, +i: List<&2, Word(8n)>) -> R.Is(D.Val.den(E, start.env(i)), start.list(i)):
  Scode_s.con.mk(D.Val.den(E, Fs.Bytes.val(i)), Some{Cd.Val.nil{}}, Ti.bytes(i), Cd.Val.nil{}, Ti.input(E, i), {==})

# the word of the environment, and those of the input
def start.size(+i: List<&2, Word(8n)>) -> W.Le(Nat.add(W.one(Ti.bytes(i)), 0n), 1n+W.own(Ti.bytes(i))):
  L.eq.le(Nat.add(W.one(Ti.bytes(i)), 0n), 1n+W.own(Ti.bytes(i)), (%W.one.term(Ti.bytes(i), Ti.bytes.term(i)) : {Nat.add(W.one(Ti.bytes(i)), 0n) == _ : Nat}; K1.add.zero(W.one(Ti.bytes(i)))))

# The law
# -------

def begins(k: Maybe<&2, Fl.Val>, u: Maybe<&2, Cd.Val>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs), h: B.Waiting(k, u, B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs)), +i: List<&2, Word(8n)>) ->
  S.Step.right(Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), Fs.Turn.start(k, i)), Bp.Book.prog(n, ds, hs), B.Turn.cx(B.Book.env(n, ds, hs), u, i), 0n, 8n):
  match k u:
    case Some{+f} Some{+g}:
      +p = Bp.Book.prog(n, ds, hs)
      +E = B.Book.env(n, ds, hs)
      +g2 = N.Val.with(Bw.Book.found(ds), g)
      %own.with(Bw.Book.found(ds), g) : S.Step.right(Te.step.blocks(p, k, i), p, R.Cx{E, Cd.Step.app(Bw.Book.made(ds), False{}, g2, Ti.bytes(i), Nil{}), Nat.add(_, W.own(Ti.bytes(i))), 0n, Nil{}, False{}}, 0n, 8n)
      {\{Tuple: +d => \{Tuple: t => h2 => (+a = Fs.Bytes.val(i); +y = Ti.bytes(i); +bs = Fs.Prog.blocks(p); Se.step.mk(bs, Fs.Turn.start(Some{f}, i), Fl.Step.app(bs, False{}, f, a, Nil{}), p, call.run(E, g2, i), 0n, 8n, (%t : {Fl.Val.is_term(f) == _ : Bool}; V.val.term(E, f, g2, d)), {==}, Ap.app.goes(p, call.run(E, g2, i), B.book.has(n, ds, hs, ok), f, a, False{}, Nil{}, g2, y, Nil{}, 0n, 8n, Tl.within.ok(f, E, p, h2), d, Ti.input(E, i), Ti.bytes.term(i), ({==}, {==}), (0n, ((False{}, ({==}, {==})), ({==}, first.held(E, Cd.Step.app(D.Env.defs(E), False{}, g2, y, Nil{}), Nat.add(W.own(g2), W.own(y)), 0n, Nat.add(W.own(g2), Nat.add(W.own(y), 0n)), L.le.sum(W.own(g2), W.own(g2), Nat.add(W.own(y), 0n), W.own(y), K1.le.refl(W.own(g2)), L.eq.le(Nat.add(W.own(y), 0n), W.own(y), K1.add.zero(W.own(y))))))))))); \{}}; \{}} : @w2: B.Waiting.raw(Some{f}, Some{g2}, E, p) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(Some{f}, i)), p, call.run(E, g2, i), 0n, 8n)}(h)
    case None{} None{}:
      +t4 = Bp.Book.prog(n, ds, hs)
      -t3 = Sp.Book.begin(ds, i)
      +t2 = B.Book.env(n, ds, hs)
      +t1: Dr.Body = Dr.Body.go{Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main()), [Dr.Sym.nam{0n}], Nil{}, 1n}
      +E = t2
      +bs2 = Fs.Prog.blocks(t4)
      Se.step.mk(bs2, Fs.Turn.start(None{}, i), Fl.Step.enter(Fl.Block.find(bs2, start.fn()), Fl.Way.run{}, start.env(i), Nil{}), t4, start.run(E, ds, i), 0n, 8n, {==}, {==}, En.enter.right(t4, start.run(E, ds, i), start.fn(), start.tpl(ds), Fl.Way.run{}, start.env(i), Nil{}, Nil{}, 0n, 0n, 8n, En.found(t4, E, B.book.has(n, ds, hs, ok), start.fn(), start.tpl(ds), {==}, start.spec(n, ds, hs)), {==}, {==}, {==}, (+E = t2; (start.spec(n, ds, hs), ((%Equal.sym(Bool, N.Fn.gives(E, start.fn()), False{}, (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(t2, start.fn()), Some{start.tpl(ds)}, start.spec(n, ds, hs)) : {N.Tpl.gives(_, z => N.Fn.said(start.fn(), y2 => N.Specs.gives(N.Env.specs(t2), start.fn()))) == False{} : Bool}; gives.skip(Bw.Book.made(ds), ds, others(n, ds, hs), Fs.Prog.start()))) : N.Below(E, _, Nil{}, Nil{}); ({==}, {==})), ((+E = t2; +w = W.own(Ti.bytes(i)); ((%Equal.sym(D.Fit, D.Fn.gets(E, start.fn()), D.Fit.of{False{}, [0n]}, gets.skip(Bw.Book.made(ds), ds, others(n, ds, hs), Fs.Prog.start())) : {D.Tpl.pos.if(_, start.tpl(ds), E, start.env(i), Nil{}) == Some{t3} : Maybe<&2, Cd.Step>}; (+b = {t1 : Dr.Body}; +l = {D.Fit.of{False{}, [0n]} : D.Fit}; +ys = start.list(i); %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, start.env(i)), Some{ys}, start.den(E, i)) : {D.Tpl.pos.of(_, l, b, Dr.Tab.args(1n), D.Env.defs(E), start.env(i), Nil{}) == Some{t3} : Maybe<&2, Cd.Step>}; %Equal.sym(Bool, Bool.and(D.Vals.fit(l, ys), D.Tab.fits(False{}, Dr.Tab.args(1n), start.env(i))), True{}, K1.and.i(D.Vals.fit(l, ys), True{}, K1.and.i(Ks.Val.is_term(Ti.bytes(i)), True{}, Ti.bytes.term(i), {==}), {==})) : {D.Step.when(_, u2 => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), Dr.Tab.args(1n), D.Rho.of(ys)), Nil{})) == Some{t3} : Maybe<&2, Cd.Step>}; {==})), (first.held(E, t3, w, 4n, D.Tpl.words(start.tpl(ds), E, start.env(i), Nil{}), (+b2 = {t1 : Dr.Body}; %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, start.env(i)), Some{start.list(i)}, start.den(E, i)) : W.Le(D.Tpl.words.of(_, Fl.Way.run{}, b2, Dr.Tab.args(1n), D.Env.defs(E), Nil{}), 4n+W.own(Ti.bytes(i))); K1.le.trans(Nat.add(W.one(Ti.bytes(i)), 0n), 1n+W.own(Ti.bytes(i)), 4n+W.own(Ti.bytes(i)), start.size(i), L.le.up(3n, W.own(Ti.bytes(i)))))), (start.list(i), (start.den(E, i), first.held(E, t3, w, 5n, R.Gives(start.list(i), Nil{}), K1.le.trans(R.Gives(start.list(i), Nil{}), 1n+w, 5n+w, start.size(i), L.le.up(4n, w)))))))), Unit{}))))))
    case Some{_} None{}:
      Empty.absurd(S.Step.right(Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), Fs.Turn.start(k, i)), Bp.Book.prog(n, ds, hs), B.Turn.cx(B.Book.env(n, ds, hs), u, i), 0n, 8n), h)
    case None{} Some{_}:
      Empty.absurd(S.Step.right(Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), Fs.Turn.start(k, i)), Bp.Book.prog(n, ds, hs), B.Turn.cx(B.Book.env(n, ds, hs), u, i), 0n, 8n), h)

def B.turn.begins(n, ds, hs, ok, js, k, u, w, h, i):
  begins(k, u, n, ds, hs, ok, h, i)
