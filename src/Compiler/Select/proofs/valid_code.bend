# selection: the code of a block is valid
# =======================================
#
# By the structure of the block's code, for any environment whose words are valid.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./find.bend as F
import ./valid.bend as V
import ./valid_env.bend as E
import ./valid_head.bend as H
import ../../Runtime/proofs/gc_spec.bend as Gc

# The program's functions, as fs
# ------------------------------

# fs is a variable: Bend does not unfold the functions of the runtime in each type
def call(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +u: Nat, +n: Nat, h: V.T(Nt.Call.is_valid(u, n, F.Prog.funs(y, st, ps), V.Depths(), Nt.Call.limit()))) -> V.T(Nt.Call.is_valid(u, n, fs, V.Depths(), Nt.Call.limit())):
  %fe : V.T(Nt.Call.is_valid(u, n, _, V.Depths(), Nt.Call.limit()))
  h

def is_in(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +f: Nt.Fn, +n: Nat, h: V.T(Nt.Fun.is_in(F.Prog.funs(y, st, ps), f, n))) -> V.T(Nt.Fun.is_in(fs, f, n)):
  %fe : V.T(Nt.Fun.is_in(_, f, n))
  h

def takes(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +n: Nat, h: V.T(Nt.Fun.any_takes(F.Prog.funs(y, st, ps), n))) -> V.T(Nt.Fun.any_takes(fs, n)):
  %fe : V.T(Nt.Fun.any_takes(_, n))
  h

# Small codes
# -----------

def give.ok(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, he: V.Exp.ok(e, n), +hk: V.Exp.ok(k, n)) ->
  V.Ins.ok(Sl.Ins.give(e, k), n, fs):
  (hk, ((he, (hk, Unit{})), takes(y, st, ps, fs, fe, 2n, {==})))

def code.ok(+e: Nt.Exp, +n: Nat, +he: V.Exp.ok(e, n)) -> V.Exp.ok(Sl.Exp.code(e), n):
  ({==}, (he, ({==}, (he, he))))

def words.ok(d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, hf: V.Exp.ok(f, n), hx: V.Exp.ok(x, n), hk: V.Exp.ok(k, n)) -> V.Exps.ok(Sl.Call.words(d, f, x, k), n):
  match d:
    case False{}:
      (hf, (hx, (hk, Unit{})))
    case True{}:
      (hf, (hx, (hk, ({==}, Unit{}))))

def words.take(d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}) ->
  V.T(Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, Sl.Call.words(d, f, x, k)))):
  match d:
    case False{}:
      takes(y, st, ps, fs, fe, 3n, {==})
    case True{}:
      takes(y, st, ps, fs, fe, 4n, {==})

# the call of a word that is no function without captured values
def App.any(+d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, k)}, Sl.Ins.stuck()}

def app.any(+d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>},
  +hf: V.Exp.ok(f, n), hx: V.Exp.ok(x, n), hk: V.Exp.ok(k, n)) -> V.Ins.ok(App.any(d, f, x, k), n, fs):
  ({==}, (hf, ({==}, ((code.ok(f, n, hf), (words.ok(d, f, x, k, n, hf, hx, hk), words.take(d, f, x, k, y, st, ps, fs, fe))), {==}))))

# which of the two calls Select writes
def App.view(+f: Nt.Exp, +d: Bool, +x: Nt.Exp, +k: Nt.Exp) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nt.Fn, g => {f == Nt.Exp.imm{Nt.Wd.fun{g}} : Nt.Exp}>, {Sl.Ins.app(d, f, x, k) == App.any(d, f, x, k) : Nt.Ins}>

def app.view.imm(w: Nt.Wd, +d: Bool, +x: Nt.Exp, +k: Nt.Exp) -> App.view(Nt.Exp.imm{w}, d, x, k):
  match w:
    case Nt.Wd.fun{+g}:
      Inl{(g, {==})}
    case Nt.Wd.ptr{_, _, _, _}:
      Inr{{==}}
    case Nt.Wd.ctor{_}:
      Inr{{==}}
    case Nt.Wd.odd{_}:
      Inr{{==}}
    case Nt.Wd.lab{_}:
      Inr{{==}}
    case Nt.Wd.rfl{}:
      Inr{{==}}
    case Nt.Wd.opq{}:
      Inr{{==}}
    case Nt.Wd.nil{}:
      Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}:
      Inr{{==}}
    case Nt.Wd.flat{_, _}:
      Inr{{==}}
    case Nt.Wd.nat{_}:
      Inr{{==}}
    case Nt.Wd.word{_, _}:
      Inr{{==}}
    case Nt.Wd.u32{_}:
      Inr{{==}}
    case Nt.Wd.exp{_}:
      Inr{{==}}
    case Nt.Wd.none{}:
      Inr{{==}}
    case Nt.Wd.hdr{_, _}:
      Inr{{==}}
    case Nt.Wd.fwd{_}:
      Inr{{==}}
    case Nt.Wd.adr{_}:
      Inr{{==}}
    case Nt.Wd.num{_}:
      Inr{{==}}
    case Nt.Wd.slot{_, _}:
      Inr{{==}}
    case Nt.Wd.raw{_}:
      Inr{{==}}

def app.view(f: Nt.Exp, +d: Bool, +x: Nt.Exp, +k: Nt.Exp) -> App.view(f, d, x, k):
  match f:
    case Nt.Exp.imm{+w}:
      app.view.imm(w, d, x, k)
    case Nt.Exp.loc{_}:
      Inr{{==}}
    case Nt.Exp.reg{_}:
      Inr{{==}}
    case Nt.Exp.load{_, _}:
      Inr{{==}}
    case Nt.Exp.field{_, _, _}:
      Inr{{==}}
    case Nt.Exp.byte{_, _}:
      Inr{{==}}
    case Nt.Exp.op{_, _, _}:
      Inr{{==}}
    case Nt.Exp.if{_, _, _, _, _}:
      Inr{{==}}

def app.of(+f: Nt.Exp, +d: Bool, +x: Nt.Exp, +k: Nt.Exp, view: App.view(f, d, x, k), +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>},
  +hf: V.Exp.ok(f, n), hx: V.Exp.ok(x, n), hk: V.Exp.ok(k, n)) -> V.Ins.ok(Sl.Ins.app(d, f, x, k), n, fs):
  match view:
    case Inl{(+g, e)}:
      %Equal.sym(Nt.Exp, f, Nt.Exp.imm{Nt.Wd.fun{g}}, e) : V.Ins.ok(Sl.Ins.app(d, _, x, k), n, fs)
      ({==}, (words.ok(d, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k, n, {==}, hx, hk), words.take(d, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k, y, st, ps, fs, fe)))
    case Inr{e}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d, f, x, k), App.any(d, f, x, k), e) : V.Ins.ok(_, n, fs)
      app.any(d, f, x, k, n, y, st, ps, fs, fe, hf, hx, hk)

def app.ok(+f: Nt.Exp, +d: Bool, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>},
  +hf: V.Exp.ok(f, n), hx: V.Exp.ok(x, n), hk: V.Exp.ok(k, n)) -> V.Ins.ok(Sl.Ins.app(d, f, x, k), n, fs):
  app.of(f, d, x, k, app.view(f, d, x, k), n, y, st, ps, fs, fe, hf, hx, hk)

def eval.ok(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +he: V.Exp.ok(e, n), +hk: V.Exp.ok(k, n)) ->
  V.Ins.ok(Sl.Ins.eval(e, k), n, fs):
  ({==}, (he, ({==}, (give.ok(e, k, n, y, st, ps, fs, fe, he, hk),
    ({==}, (he, ({==}, ((code.ok(e, n, he), ((he, (hk, Unit{})), takes(y, st, ps, fs, fe, 2n, {==}))), ((he, (hk, Unit{})), is_in(y, st, ps, fs, fe, Nt.Fn.rt{Sl.Rt.eval()}, 2n, {==}))))))))))

def first.ok(d: Bool) -> V.T(Nt.Test.is_valid(Sl.Test.first(d))):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

# Cells
# -----

# the first word of a cell of m words
def head.ok(+m: Nat, +f: Nt.Fn, +n: Nat, -x: Nat, e: {x == m : Nat}, h: Gc.Le(x, Nt.Cell.limit())) -> V.Exp.ok(Nt.Exp.imm{Nt.Wd.hdr{m, f}}, n):
  H.const.hdr(m, f, n, (%e : Gc.Le(_, Nt.Cell.limit()); h))

# the cell of a function or a thunk that captures a value
def hold.con(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +env: Sl.Env, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>,
  p: K.P2(V.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())),
  +he: E.Env.ok(env, n), hc: V.Ins.ok(c, 1n+n, fs)) -> V.Ins.ok(Sl.Hold.cell(Sl.Atom.exps(env, Con{a, rest}), w, t, f, c), n, fs):
  (+g, l) = p
  ((head.ok(2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f, n, Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)),
      Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, rest), List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)),
        Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Fl.Atom, rest), E.atoms.length(rest, env))), l),
    (E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), g), he), E.atoms.ok(rest, env, n, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), g), he))), hc)

# the cell of a function or a thunk
def hold.cell(as: List<&2, Fl.Atom>, +env: Sl.Env, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>,
  h: V.T(Fl.Atoms.hold(as, 1n)), +he: E.Env.ok(env, n), hw: V.T(Nt.Wd.is_const(w)), hc: V.Ins.ok(c, 1n+n, fs)) -> V.Ins.ok(Sl.Hold.cell(Sl.Atom.exps(env, as), w, t, f, c), n, fs):
  match as:
    case Nil{}:
      (hw, hc)
    case Con{+a, +rest}:
      hold.con(a, rest, env, w, t, f, c, n, fs, H.hold.con(a, rest, 1n, h), he, hc)

# the cell of a frame
def push.con(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +env: Sl.Env, +k: Nt.Exp, +f: Nt.Fn, +c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>,
  p: K.P2(V.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(2n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())),
  +he: E.Env.ok(env, n), hk: V.Exp.ok(k, n), hc: V.Ins.ok(c, 1n+n, fs)) ->
  V.Ins.ok(Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, Con{a, rest})), f}}, Con{k, Sl.Atom.exps(env, Con{a, rest})}}, c}, n, fs):
  (+g, l) = p
  ((head.ok(Nat.add(2n, List.length(&2, Fl.Atom, Con{a, rest})), f, n, Nat.add(2n, 1n+List.length(&2, Fl.Atom, rest)), {==}, l),
    (hk, (E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), g), he), E.atoms.ok(rest, env, n, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), g), he)))), hc)

def push.ok(as: List<&2, Fl.Atom>, +env: Sl.Env, +k: Nt.Exp, +f: Nt.Fn, +c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>,
  h: V.T(Fl.Atoms.hold(as, 2n)), +he: E.Env.ok(env, n), hk: V.Exp.ok(k, n), hc: V.Ins.ok(c, 1n+n, fs)) ->
  V.Ins.ok(Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, c}, n, fs):
  match as:
    case Nil{}:
      (({==}, (hk, Unit{})), hc)
    case Con{+a, +rest}:
      push.con(a, rest, env, k, f, c, n, fs, H.hold.con(a, rest, 2n, h), he, hk, hc)

# Constructors
# ------------

def ctor.ok(s: Nt.Special, es: List<&2, Nt.Exp>, +k: List<&2, Word(8n)>, +c: Nt.Ins, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>},
  h: V.Exps.ok(es, n), hc: V.Ins.ok(c, 1n+n, fs)) -> V.Ins.ok(Sl.Ctor.special(s, k, es, c), n, fs):
  match s es:
    case Nt.Special.succ{} Con{+x, Nil{}}:
      (+a, _) = h
      ({==}, (a, ({==}, (({==}, (a, {==})), ((a, Unit{}), (call(y, st, ps, fs, fe, Sl.Rt.box(Nt.Special.succ{}), 1n, {==}), hc))))))
    case Nt.Special.wcon{} Con{+x, Con{+z, Nil{}}}:
      (+a, (+b, _)) = h
      ({==}, (a, (b, (({==}, (a, b)), ((a, (b, Unit{})), (call(y, st, ps, fs, fe, Sl.Rt.box(Nt.Special.wcon{}), 2n, {==}), hc))))))
    case Nt.Special.u32{} Con{+x, Nil{}}:
      (+a, _) = h
      ({==}, (a, ({==}, (({==}, (a, {==})), ((a, Unit{}), (call(y, st, ps, fs, fe, Sl.Rt.box(Nt.Special.u32{}), 1n, {==}), hc))))))
    case Nt.Special.succ{} Nil{}:
      (h, hc)
    case Nt.Special.succ{} Con{_, Con{_, _}}:
      (h, hc)
    case Nt.Special.wcon{} Nil{}:
      (h, hc)
    case Nt.Special.wcon{} Con{_, Nil{}}:
      (h, hc)
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      (h, hc)
    case Nt.Special.u32{} Nil{}:
      (h, hc)
    case Nt.Special.u32{} Con{_, Con{_, _}}:
      (h, hc)
    case Nt.Special.none{} _:
      (h, hc)
    case Nt.Special.zero{} _:
      (h, hc)
    case Nt.Special.wnil{} _:
      (h, hc)

def ctor.leaf(b: Bool, +es: List<&2, Nt.Exp>, +k: List<&2, Word(8n)>, +c: Nt.Ins, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>},
  h: V.Exps.ok(es, n), hc: V.Ins.ok(c, 1n+n, fs)) -> V.Ins.ok(Sl.Ctor.ins(Sl.Tree.if(b, Sl.Tree.leaf{}), k, es, c), n, fs):
  match b:
    case True{}:
      ctor.ok(Nt.Special.of(k), es, k, c, n, y, st, ps, fs, fe, h, hc)
    case False{}:
      ctor.ok(Nt.Special.of(k), es, k, c, n, y, st, ps, fs, fe, h, hc)

def ctor.node(b: Bool, +es: List<&2, Nt.Exp>, +k: List<&2, Word(8n)>, +c: Nt.Ins, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>},
  e: {List.length(&2, Nt.Exp, es) == 2n : Nat}, h: V.Exps.ok(es, n), hc: V.Ins.ok(c, 1n+n, fs)) -> V.Ins.ok(Sl.Ctor.ins(Sl.Tree.if(b, Sl.Tree.node{}), k, es, c), n, fs):
  match b:
    case True{}:
      (h, ((%Equal.sym(Nat, List.length(&2, Nt.Exp, es), 2n, e) : V.T(Nt.Call.is_valid(Sl.Rt.node(), _, fs, V.Depths(), Nt.Call.limit())); call(y, st, ps, fs, fe, Sl.Rt.node(), 2n, {==})), hc))
    case False{}:
      ctor.ok(Nt.Special.of(k), es, k, c, n, y, st, ps, fs, fe, h, hc)

def ctor.ins(l: Nat, +es: List<&2, Nt.Exp>, +k: List<&2, Word(8n)>, +c: Nt.Ins, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>},
  e: {List.length(&2, Nt.Exp, es) == l : Nat}, h: V.Exps.ok(es, n), hc: V.Ins.ok(c, 1n+n, fs)) -> V.Ins.ok(Sl.Ctor.ins(Sl.Tree.of(k, l), k, es, c), n, fs):
  match l:
    case 0n:
      ctor.ok(Nt.Special.of(k), es, k, c, n, y, st, ps, fs, fe, h, hc)
    case 1n:
      ctor.leaf(Sd.Name.is_eq(k, Sl.Name.leaf()), es, k, c, n, y, st, ps, fs, fe, h, hc)
    case 2n:
      ctor.node(Sd.Name.is_eq(k, Sl.Name.node()), es, k, c, n, y, st, ps, fs, fe, e, h, hc)
    case 3n+_:
      ctor.ok(Nt.Special.of(k), es, k, c, n, y, st, ps, fs, fe, h, hc)

# Operations
# ----------

def prim.ok(grows: Bool, +l: Nat, +c: Nt.Ins, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, hl: V.T(Nat.is_lt(l, n)), hc: V.Ins.ok(c, n, fs)) -> V.Ins.ok(Sl.Prim.ins(grows, l, c), n, fs):
  match grows:
    case True{}:
      ({==}, (hl, ({==}, ((({==}, ({==}, ({==}, ({==}, Unit{})))), is_in(y, st, ps, fs, fe, Nt.Fn.rt{Sl.Rt.output()}, 4n, {==})), hc))))
    case False{}:
      hc

# Op.whole of the atom x, in the locals n and 1 + n
def whole.ok(+x: Fl.Atom, +env: Sl.Env, +c: Nt.Ins, +n: Nat, -fs: List<&2, Nt.Fun>, +h: V.T(Fl.Atom.fits(x)), +he: E.Env.ok(env, n), hc: V.Ins.ok(c, 2n+n, fs)) -> V.Ins.ok(Sl.Whole.ins(Sl.Atom.exp(env, x), n, c), n, fs):
  +a = E.atom.ok(x, env, n, h, he)
  +b = E.exp.more(Sl.Atom.exp(env, x), n, 1n+n, E.le.up(1n, n), a)
  ((({==}, (a, ({==}, (a, a)))), (({==}, (a, ({==}, (a, a)))), Unit{})), (({==}, (b, ({==}, (E.lt.one(n), b)))), hc))

def op.ok(o: Fl.Op, +env: Sl.Env, +c: Nt.Ins, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>},
  +h: V.T(Fl.Op.fits(o)), +he: E.Env.ok(env, n), hc: V.Ins.ok(c, 1n+n, fs)) -> V.Ins.ok(Sl.Op.ins(o, env, n, c), n, fs):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      ((E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), h), he), (E.atom.ok(b, env, n, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), h), he), Unit{})), hc)
    case Fl.Op.con{+a, +b}:
      ((E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), h), he), (E.atom.ok(b, env, n, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), h), he), Unit{})), (call(y, st, ps, fs, fe, Sl.Rt.cons(), 2n, {==}), hc))
    case Fl.Op.ctor{+k, +as}:
      ctor.ins(List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), Sl.Atom.exps(env, as), k, c, n, y, st, ps, fs, fe, {==}, E.atoms.ok(as, env, n, K.and.l(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), h), he), hc)
    case Fl.Op.fun{+f, +as}:
      hold.cell(as, env, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, n, fs, h, he, {==}, hc)
    case Fl.Op.exp{+f, +as}:
      hold.cell(as, env, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, n, fs, h, he, {==}, hc)
    case Fl.Op.prim{+p, +a, +b}:
      +t = Nt.Op.is_valid(Nt.Op.prim{p}) && Fl.Atom.fits(a)
      +g = K.and.l(t, Fl.Atom.fits(b), h)
      ((K.and.l(Nt.Op.is_valid(Nt.Op.prim{p}), Fl.Atom.fits(a), g),
          (E.atom.ok(a, env, n, K.and.r(Nt.Op.is_valid(Nt.Op.prim{p}), Fl.Atom.fits(a), g), he), E.atom.ok(b, env, n, K.and.r(t, Fl.Atom.fits(b), h), he))),
        prim.ok(Sl.Prim.grows(p), n, c, 1n+n, y, st, ps, fs, fe, E.lt.one(n), hc))
    case Fl.Op.pick{_, +a, +b, +x, +z}:
      +t1 = Fl.Atom.fits(a) && Fl.Atom.fits(b)
      +t2 = t1 && Fl.Atom.fits(x)
      +g2 = K.and.l(t2, Fl.Atom.fits(z), h)
      +g1 = K.and.l(t1, Fl.Atom.fits(x), g2)
      (({==}, (E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), g1), he), (E.atom.ok(b, env, n, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), g1), he),
          (E.atom.ok(x, env, n, K.and.r(t1, Fl.Atom.fits(x), g2), he), E.atom.ok(z, env, n, K.and.r(t2, Fl.Atom.fits(z), h), he))))), hc)
    case Fl.Op.whole{+x}:
      whole.ok(x, env, c, n, fs, h, he, E.ins.more(c, 1n+n, 2n+n, E.le.up(1n, 1n+n), fs, hc))

